import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s37863 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293443) (lf 846759199626461206) (lf 90117)) (node (lf 1318945) (lf 927843786880041018) (lf 1318945) (lf 1318945)) (node (lf 139100906021045) (lf 9298077849736501100602) (lf 139100906021045) (lf 139100906021045)) (node (lf 1810649) (lf 124806381682736) (lf 1810649) (lf 1810649))) (node (node (lf 1646725) (lf 3309875) (lf 7010591498306157215776) (lf 1646725)) (node (lf 15637749927) (lf 1080958476085461020) (lf 15637749927) (lf 15637749927)) (node (lf 1646665) (lf 7896134317226884448332) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 6493920523659648335884) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11879456911) (lf 3539291) (lf 7231970450385677025328) (lf 11879456911)) (node (lf 12819193999) (lf 86867056181278) (lf 12819193999) (lf 12819193999)) (node (lf 52232238784583) (lf 1022425976460066828) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114718439) (lf 6789077437138304417806) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805780629) (lf 229381) (lf 10805780629) (lf 10805780629)) (node (lf 9002857885867424759956) (lf 8486484153190006341676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308436063486509076) (lf 138001326243866) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16443547829) (lf 7674674278363839266836) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1138823) (lf 3162383) (lf 828750296124751898) (lf 1138823)) (node (lf 11208532131) (lf 688135) (lf 11208532131) (lf 11208532131)) (node (lf 139650796044446) (lf 8486529196882861523002) (lf 139650796044446) (lf 139650796044446)) (node (lf 1892579) (lf 1022431477239513148) (lf 1892579) (lf 1892579))) (node (node (lf 11476770955) (lf 3473723) (lf 7674737335355692335136) (lf 11476770955)) (node (lf 11611234467) (lf 14630469660) (lf 11611234467) (lf 11611234467)) (node (lf 14564270277) (lf 8043744299713359953998) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 792710503452590092) (lf 811051) (lf 811051))) (node (node (lf 12013707411) (lf 3359083) (lf 8560136028093227171896) (lf 12013707411)) (node (lf 11216124826914660876304) (lf 125354929586206) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 936862535504150670) (lf 1022424877082640398) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16175177961) (lf 7674566188674247294990) (lf 16175177961) (lf 16175177961))) (node (node (lf 85231410240267290920763402) (lf 1080950779503951879) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 93696104703966975552176150) (lf 138550545711156) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415255) (lf 1130507970812559392) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986683961) (lf 990906277163565076) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1220741) (lf 3293463) (lf 120958627545114) (lf 1220741)) (node (lf 125906229469349) (lf 16912449541) (lf 125906229469349) (lf 125906229469349)) (node (lf 55531042054213) (lf 126457662455886) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229092) (lf 1044959920871243838) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 774698310208405636) (lf 3293511) (lf 990888686051000356) (lf 774698310208405636)) (node (lf 90673421184014633310388236) (lf 1026933971449659420) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13893197963) (lf 1080989262411497556) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023323630321834) (lf 8560009903114404757516) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 98966248267908) (lf 3252619) (lf 120958896291900) (lf 98966248267908)) (node (lf 12148170915) (lf 1080950779504394270) (lf 12148170915) (lf 12148170915)) (node (lf 14027448525) (lf 1022425976996937748) (lf 14027448525) (lf 14027448525)) (node (lf 811059) (lf 5903633724897170210836) (lf 811059) (lf 811059))) (node (node (lf 10478020865789331144716) (lf 12080685108) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 101716906541208) (lf 16912449590) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311374549144) (lf 1022413883442593828) (lf 119311374549144) (lf 119311374549144)) (node (lf 14020088513050675347516) (lf 82469680529430) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 598023) (lf 3260709) (lf 118753564753946) (lf 598023)) (node (lf 15503515811) (lf 1144046255204073479) (lf 15503515811) (lf 15503515811)) (node (lf 56630687948871) (lf 139652339056726) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394310) (lf 124808529166416) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13892706443) (lf 3473749) (lf 8560081975002093977638) (lf 13892706443)) (node (lf 130303739076749) (lf 1135026961187029020) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 9298240003512342544486) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484325) (lf 846753702068322316) (lf 16980484325) (lf 16980484325))) (node (node (lf 963857191810515078) (lf 3383707) (lf 1044942872669569092) (lf 963857191810515078)) (node (lf 103916265447603) (lf 98967589650476) (lf 103916265447603) (lf 103916265447603)) (node (lf 6107586627) (lf 1022424877619511318) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 6936696429023057936404) (lf 1859763) (lf 1859763))) (node (node (lf 34636696870927) (lf 113254932594695) (lf 34636696870927) (lf 34636696870927)) (node (lf 1126004373065261226) (lf 1144039658134208566) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 139103053766861) (lf 1022431475763118118) (lf 139103053766861) (lf 139103053766861)) (node (lf 14093884496544902529086) (lf 990883187553255446) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 90119) (lf 3514795) (lf 990899680227917846) (lf 90119)) (node (lf 1297054836638056464) (lf 1026922978548154426) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 138551150198964) (lf 8412643141396086767674) (lf 138551150198964) (lf 138551150198964)) (node (lf 1810593) (lf 882806688678707256) (lf 1810593) (lf 1810593))) (node (node (lf 1384601) (lf 3506485) (lf 7231970441589584003104) (lf 1384601)) (node (lf 12416589993) (lf 1026919677798285340) (lf 12416589993) (lf 12416589993)) (node (lf 7047028807) (lf 1026932871938080844) (lf 7047028807) (lf 7047028807)) (node (lf 1049465172316979368) (lf 7674512144379207122956) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14026940557) (lf 3342687) (lf 990895283926171696) (lf 14026940557)) (node (lf 855780697633505422) (lf 1035914782559354910) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100949364644900102929465414) (lf 138003474382860) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2089199) (lf 990874390923231246) (lf 2089199) (lf 2089199))) (node (node (lf 14563942553) (lf 113254932381703) (lf 14563942553) (lf 14563942553)) (node (lf 34638441930803) (lf 12080037940) (lf 34638441930803) (lf 34638441930803)) (node (lf 52232775721031) (lf 124808529051674) (lf 52232775721031) (lf 52232775721031)) (node (lf 974951) (lf 8560117993903508357140) (lf 974951) (lf 974951)))) (node (node (node (lf 1335435) (lf 3293455) (lf 972865486348091418) (lf 1335435)) (node (lf 8338730055520019054755) (lf 14362001415) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 13690896460) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 124809335242812) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 909820592747806859) (lf 3277117) (lf 936836689732173856) (lf 909820592747806859)) (node (lf 1532075) (lf 16912449564) (lf 1532075) (lf 1532075)) (node (lf 15638143177) (lf 9298140911126400680014) (lf 15638143177) (lf 15638143177)) (node (lf 1941731) (lf 972854491231764492) (lf 1941731) (lf 1941731))) (node (node (lf 945853788350218387) (lf 3285391) (lf 882806688343162936) (lf 945853788350218387)) (node (lf 16174686377) (lf 139648580960286) (lf 16174686377) (lf 16174686377)) (node (lf 1071970524325265550) (lf 124804099981326) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175145137) (lf 6936768483318561112078) (lf 16175145137) (lf 16175145137))) (node (node (lf 18143888236565) (lf 1144001175697211422) (lf 18143888236565) (lf 18143888236565)) (node (lf 31339772813353) (lf 8855419039062914973748) (lf 31339772813353) (lf 31339772813353)) (node (lf 972895731106496662) (lf 1022425977802244128) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1693418338862694456) (lf 972858889681436692) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 122887) (lf 3391773) (lf 120958896013338) (lf 122887)) (node (lf 8412526037914533249156) (lf 17046683653) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 14362001492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 124809335308356) (lf 1892455) (lf 1892455))) (node (node (lf 918828891648401540) (lf 3490125) (lf 828752497698340900) (lf 918828891648401540)) (node (lf 103915728511147) (lf 117653516222492) (lf 103915728511147) (lf 103915728511147)) (node (lf 1679437) (lf 9371927891819419615318) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 990883186882166796) (lf 7584194637) (lf 7584194637))) (node (node (lf 84023517438318590189256710) (lf 3449251) (lf 990910678028714046) (lf 84023517438318590189256710)) (node (lf 837768498751226002) (lf 8855401012569777553438) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14027448465) (lf 138003474448404) (lf 14027448465) (lf 14027448465)) (node (lf 2056437) (lf 720657306387431444) (lf 2056437) (lf 2056437))) (node (node (lf 18144022454287) (lf 98964972666932) (lf 18144022454287) (lf 18144022454287)) (node (lf 33539064487963) (lf 1026932871938015286) (lf 33539064487963) (lf 33539064487963)) (node (lf 12765696389844703002650) (lf 1022424878559035428) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1711436585663037500) (lf 6789122477532624715798) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 598033) (lf 3227943) (lf 6125057710773940551712) (lf 598033)) (node (lf 3288670247) (lf 10603446300) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821735768226848774) (lf 138553095848026) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243941) (lf 124809066037336) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1140973581) (lf 3424599) (lf 990896382766727206) (lf 1140973581)) (node (lf 8707655931444491223180) (lf 1135032458745249820) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 1022399588180606988) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484269) (lf 990900779068473356) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825410071) (lf 3506559) (lf 8560226107782356140102) (lf 3825410071)) (node (lf 103915996995733) (lf 113261241024556) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430134419) (lf 124809334931478) (lf 14430134419) (lf 14430134419)) (node (lf 1024117) (lf 720657310548230164) (lf 1024117) (lf 1024117))) (node (node (lf 52228882882575) (lf 125351036895237) (lf 52228882882575) (lf 52228882882575)) (node (lf 33539064504365) (lf 113262180548666) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364451415) (lf 124805710594086) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114783983) (lf 990888685111476246) (lf 17114783983) (lf 17114783983))))) (node (node (node (node (lf 286731) (lf 3227913) (lf 8560181045397803286550) (lf 286731)) (node (lf 10805829777) (lf 13691297868) (lf 10805829777) (lf 10805829777)) (node (lf 34638576148511) (lf 981886979388637242) (lf 34638576148511) (lf 34638576148511)) (node (lf 1712289) (lf 1022435875017654328) (lf 1712289) (lf 1712289))) (node (node (lf 1138699) (lf 3178809) (lf 846764697184600096) (lf 1138699)) (node (lf 1400875) (lf 5637586972) (lf 1400875) (lf 1400875)) (node (lf 5973352521) (lf 8855419052257054507084) (lf 5973352521) (lf 5973352521)) (node (lf 893027) (lf 8559955859918876213260) (lf 893027) (lf 893027))) (node (node (lf 1204243) (lf 3424613) (lf 990899681972748336) (lf 1204243)) (node (lf 1071961176731336846) (lf 7896044219945569435678) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100949364644899552838074382) (lf 124804099424270) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856716849) (lf 846754799297970190) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 50029725442067) (lf 10603446279) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638441930775) (lf 112162266251316) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232641372183) (lf 15234482202) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800663) (lf 846758100114833428) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597603) (lf 3227925) (lf 120957285203994) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 14630469639) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 126457528238156) (lf 14161600707) (lf 14161600707)) (node (lf 107598678058756990325784612) (lf 1044959920737026108) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 42333143965709) (lf 3195205) (lf 8560262115688654241824) (lf 42333143965709)) (node (lf 1417261) (lf 981896874993221660) (lf 1417261) (lf 1417261)) (node (lf 6107553867) (lf 8855473096552094679118) (lf 6107553867) (lf 6107553867)) (node (lf 2056431) (lf 6493974566855176880140) (lf 2056431) (lf 2056431))) (node (node (lf 46732801187861) (lf 3457393) (lf 1044956072177893432) (lf 46732801187861)) (node (lf 1080961228892078224) (lf 8855355976573503766558) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 44535523155985) (lf 1022405086275698708) (lf 44535523155985) (lf 44535523155985)) (node (lf 974965) (lf 990895281644470286) (lf 974965) (lf 974965))) (node (node (lf 33537051025429) (lf 11543814188) (lf 33537051025429) (lf 33537051025429)) (node (lf 3825639465) (lf 13690830902) (lf 3825639465) (lf 3825639465)) (node (lf 1108003719927611542) (lf 1022435873407041568) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007707) (lf 747680004065935382) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1171591) (lf 3178785) (lf 104459913379866) (lf 1171591)) (node (lf 56628540153895) (lf 963883579015348302) (lf 56628540153895) (lf 56628540153895)) (node (lf 918844288368394372) (lf 16107044948) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563297027211302) (lf 1022435875957178438) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81605370651179753903570950) (lf 3178833) (lf 990899681167441956) (lf 81605370651179753903570950)) (node (lf 103915460059277) (lf 131948912214044) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124497688531386380) (lf 9298194958719975735382) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315693613) (lf 6936804511016068513804) (lf 7315693613) (lf 7315693613))) (node (node (lf 87421443301523) (lf 3375485) (lf 8560181070686570725444) (lf 87421443301523)) (node (lf 33538930286629) (lf 8486484145493424947230) (lf 33538930286629) (lf 33538930286629)) (node (lf 16174948497) (lf 137998775828502) (lf 16174948497) (lf 16174948497)) (node (lf 2056439) (lf 936830091722440724) (lf 2056439) (lf 2056439))) (node (node (lf 34636831121431) (lf 1035926879268028468) (lf 34636831121431) (lf 34636831121431)) (node (lf 94905178124558541550600218) (lf 981897974504865846) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733439179) (lf 138003474579492) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980484285) (lf 7674566193072293806102) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 79791760605869320014184452) (lf 3244331) (lf 6494001599448057430048) (lf 79791760605869320014184452)) (node (lf 3825541157) (lf 963857187447488540) (lf 3825541157) (lf 3825541157)) (node (lf 118211393151171) (lf 138553766936676) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584161893) (lf 127558584336488) (lf 7584161893) (lf 7584161893))) (node (node (lf 2214731789) (lf 3277145) (lf 990906278371524646) (lf 2214731789)) (node (lf 12819243179) (lf 7895981169550786134046) (lf 12819243179) (lf 12819243179)) (node (lf 8707854109071898132676) (lf 1022407284762116108) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523751535) (lf 972854491634925580) (lf 8523751535) (lf 8523751535))) (node (node (lf 5972893717) (lf 131950321729543) (lf 8560262142076933308496) (lf 5972893717)) (node (lf 134702859493557) (lf 125355869110316) (lf 134702859493557) (lf 134702859493557)) (node (lf 48933972369477) (lf 1044959918186889238) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389566565) (lf 990883187419037716) (lf 8389566565) (lf 8389566565))) (node (node (lf 105014166282391) (lf 131948911968263) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723570860077) (lf 125356808634426) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364451359) (lf 1022420481317765168) (lf 69825364451359) (lf 69825364451359)) (node (lf 17114833137) (lf 990893083158052886) (lf 17114833137) (lf 17114833137))))) (node (node (node (node (lf 548899) (lf 3195149) (lf 120956346155030) (lf 548899)) (node (lf 2885984291) (lf 13825064967) (lf 2885984291) (lf 2885984291)) (node (lf 12819325087) (lf 9371909862027747311674) (lf 12819325087) (lf 12819325087)) (node (lf 843875) (lf 138003474743352) (lf 843875) (lf 843875))) (node (node (lf 1812062219) (lf 3309881) (lf 7674728328156437577760) (lf 1812062219)) (node (lf 3959775267) (lf 13690830876) (lf 3959775267) (lf 3959775267)) (node (lf 14027399367) (lf 8855473095452583051340) (lf 14027399367) (lf 14027399367)) (node (lf 1007727) (lf 7010438364923710062604) (lf 1007727) (lf 1007727))) (node (node (lf 1812127763) (lf 3408231) (lf 1044956071641022512) (lf 1812127763)) (node (lf 62125695672337) (lf 113260301500446) (lf 62125695672337) (lf 62125695672337)) (node (lf 131405666967695) (lf 1022408384407977998) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488510795824) (lf 1044913185855062030) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 50029859659787) (lf 86870478979102) (lf 50029859659787) (lf 50029859659787)) (node (lf 30239992635415) (lf 119858847760436) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748167) (lf 1022408385615937568) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 990899680093700116) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 172037) (lf 3162391) (lf 120958090608666) (lf 172037)) (node (lf 99517413499043) (lf 15435874311) (lf 99517413499043) (lf 99517413499043)) (node (lf 46734412128323) (lf 13825114190) (lf 46734412128323) (lf 46734412128323)) (node (lf 134705812644037) (lf 124809335259198) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 81000834017446539126980612) (lf 3162439) (lf 990883188492779556) (lf 81000834017446539126980612)) (node (lf 33538393350157) (lf 1135019264605519900) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698520779) (lf 1080981565829988436) (lf 14698520779) (lf 14698520779)) (node (lf 1859755) (lf 7674566187574735667212) (lf 1859755) (lf 1859755))) (node (node (lf 99516071190675) (lf 3424627) (lf 990899682778054716) (lf 99516071190675)) (node (lf 3959873587) (lf 9371873817837565493278) (lf 3959873587) (lf 3959873587)) (node (lf 101553901283135817486237712) (lf 828743701940862996) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974947) (lf 990900779202691086) (lf 974947) (lf 974947))) (node (node (lf 33537319477261) (lf 1080958476085460999) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416614568) (lf 14630469686) (lf 12416614568) (lf 12416614568)) (node (lf 5973385241) (lf 124805307940896) (lf 5973385241) (lf 5973385241)) (node (lf 2056411) (lf 855766396733440022) (lf 2056411) (lf 2056411)))) (node (node (node (lf 57349) (lf 3326241) (lf 108857959956506) (lf 57349)) (node (lf 88859811120682653817520134) (lf 126452763508820) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026932878649892996) (lf 125358687682646) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 135805324288167) (lf 972891875365814352) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10671497359) (lf 3342673) (lf 1044956070835716132) (lf 10671497359)) (node (lf 130304812916909) (lf 1135024762163740700) (lf 130304812916909) (lf 130304812916909)) (node (lf 121509793849541) (lf 9372081016405773746266) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177957) (lf 7010609501709550452748) (lf 16175177957) (lf 16175177957))) (node (node (lf 711652314142883974) (lf 3473789) (lf 972885277960503364) (lf 711652314142883974)) (node (lf 93091568025198314593337380) (lf 8486529181489698734110) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107603027) (lf 1022418280549646358) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 1044916484389945364) (lf 2056419) (lf 2056419))) (node (node (lf 52231030448159) (lf 1089590) (lf 52231030448159) (lf 52231030448159)) (node (lf 105016045559979) (lf 1135024762163740726) (lf 105016045559979) (lf 105016045559979)) (node (lf 1126020867820241098) (lf 1022418281623388198) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2089087) (lf 8560009908611962896406) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1646727) (lf 3211569) (lf 7674638256163890004000) (lf 1646727)) (node (lf 7046897705) (lf 1134993975837704220) (lf 7046897705) (lf 7046897705)) (node (lf 8486430125394151096454) (lf 139653412798566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584161865) (lf 7674485122781442850828) (lf 7584161865) (lf 7584161865))) (node (node (lf 5436088337) (lf 3391835) (lf 7674674293757002055728) (lf 5436088337)) (node (lf 12819243151) (lf 98966650126366) (lf 12819243151) (lf 12819243151)) (node (lf 8707854107422429315212) (lf 1022418279878557708) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735119) (lf 990873291411587086) (lf 8523735119) (lf 8523735119))) (node (node (lf 10268893333) (lf 98959536390151) (lf 120960775340120) (lf 10268893333)) (node (lf 103915996881045) (lf 139649520484396) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308436063486623812) (lf 124805710135322) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852564533) (lf 990888684977258516) (lf 7852564533) (lf 7852564533))) (node (node (lf 104464343359638) (lf 12483338298) (lf 104464343359638) (lf 104464343359638)) (node (lf 68723570810909) (lf 139650460008506) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364353055) (lf 1022431476434206768) (lf 69825364353055) (lf 69825364353055)) (node (lf 17047716080) (lf 7305757412386998288406) (lf 17047716080) (lf 17047716080)))))) (node (node (node (node (node (lf 155653) (lf 3326211) (lf 990896381692985366) (lf 155653)) (node (lf 10625473221738958618640) (lf 102263507550266) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 139100906021037) (lf 927843783457488954) (lf 139100906021037) (lf 139100906021037)) (node (lf 14832836769) (lf 1044959919931719728) (lf 14832836769) (lf 14832836769))) (node (node (lf 1253521) (lf 3375413) (lf 7969822190140798730272) (lf 1253521)) (node (lf 11879653541) (lf 98959670804508) (lf 11879653541) (lf 11879653541)) (node (lf 4899528773) (lf 8486430127586663841868) (lf 4899528773) (lf 4899528773)) (node (lf 1080992019110461640) (lf 6789068428839538032652) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14026940559) (lf 3211615) (lf 7305757426680649449520) (lf 14026940559)) (node (lf 12819161231) (lf 963857187447685150) (lf 12819161231) (lf 12819161231)) (node (lf 44535523106831) (lf 1022431474018287628) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911055) (lf 6936651389728249266190) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416393365) (lf 1089564) (lf 12416393365) (lf 12416393365)) (node (lf 9002839869819446395028) (lf 8855419034664868462636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 138001460477978) (lf 1761367) (lf 1761367)) (node (lf 138554908639412) (lf 7969822183543728963604) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 1204359) (lf 3211535) (lf 846764694902669338) (lf 1204359)) (node (lf 12013838499) (lf 1106004) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 8855464078357723643962) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 972880880249536572) (lf 1859779) (lf 1859779))) (node (node (lf 13624254603) (lf 3506491) (lf 990900780410650656) (lf 13624254603)) (node (lf 12550774955) (lf 15301640220) (lf 12550774955) (lf 12550774955)) (node (lf 15638012101) (lf 8412679181188222074958) (lf 15638012101) (lf 15638012101)) (node (lf 614443) (lf 828739301008424972) (lf 614443) (lf 614443))) (node (node (lf 14161191059) (lf 3391851) (lf 990896383974686776) (lf 14161191059)) (node (lf 11879686313) (lf 126454441230366) (lf 11879686313) (lf 11879686313)) (node (lf 8781587041621250719886) (lf 1022431474152505358) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175177937) (lf 990879888481452046) (lf 16175177937) (lf 16175177937))) (node (node (lf 85232590831888008332066826) (lf 1134993975837704197) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 93696104730989123407757334) (lf 139650057355316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 882793494539173920) (lf 118211661586583) (lf 118211661586583)) (node (lf 7047159865) (lf 936830092662407188) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1351813) (lf 3326231) (lf 101161378447386) (lf 1351813)) (node (lf 125906229502117) (lf 16912523388) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 131955220676686) (lf 55531042086981) (lf 55531042086981)) (node (lf 8707908163813707907236) (lf 1022425980218163268) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 918813498284261508) (lf 3342663) (lf 8560081973902582349860) (lf 918813498284261508)) (node (lf 90673421238059478307651596) (lf 1035941170838618140) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698504387) (lf 1080990361923141716) (lf 14698504387) (lf 14698504387)) (node (lf 1941613) (lf 7231862344203410636812) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 3375481) (lf 1044956072446328892) (lf 1237015)) (node (lf 12148170899) (lf 1134993975838146590) (lf 12148170899) (lf 12148170899)) (node (lf 132505178595533) (lf 1022431474555158548) (lf 132505178595533) (lf 132505178595533)) (node (lf 679987) (lf 6789077440436839301140) (lf 679987) (lf 679987))) (node (node (lf 10478020867438799912972) (lf 12080701492) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1531963) (lf 17046683702) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 1022418281489170468) (lf 1794139) (lf 1794139)) (node (lf 1711436586065756220) (lf 1044917583901573142) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 335877) (lf 3309861) (lf 14764720154) (lf 335877)) (node (lf 1035920284480454790) (lf 810734797835190300) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98530627489893313900199942) (lf 125358956118106) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394278) (lf 1044959922079203408) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13892837519) (lf 3490133) (lf 990893084231794726) (lf 13892837519)) (node (lf 130304812884109) (lf 1144034160575987740) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724033677) (lf 127558583541864) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 8560136003903971360780) (lf 15906676941) (lf 15906676941))) (node (node (lf 1253401) (lf 3408255) (lf 7969930297422576746566) (lf 1253401)) (node (lf 101716973740197) (lf 11543167020) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107586579) (lf 1022425977131155478) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 7674566191972782178324) (lf 1728691) (lf 1728691))) (node (node (lf 52228882915343) (lf 8926167094) (lf 52228882915343) (lf 52228882915343)) (node (lf 1126003273486450858) (lf 1135033558256894006) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16980353229) (lf 1022435873809694758) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902398014) (lf 747680007824130070) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 286727) (lf 3383707) (lf 882787996645490710) (lf 286727)) (node (lf 1297054836638023696) (lf 1080966174076698682) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 138551150198956) (lf 9298086856935755857978) (lf 138551150198956) (lf 138551150198956)) (node (lf 1777873) (lf 1022424879901212728) (lf 1777873) (lf 1777873))) (node (node (lf 1646745) (lf 3359031) (lf 7674692299359418548256) (lf 1646745)) (node (lf 15637815465) (lf 1135006070465789980) (lf 15637815465) (lf 15637815465)) (node (lf 5436416069) (lf 1035940071327039564) (lf 5436416069) (lf 5436416069)) (node (lf 1080992019110232232) (lf 7969660049559096819724) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11879587985) (lf 3514795) (lf 846773493277622320) (lf 11879587985)) (node (lf 1071961176731369638) (lf 1134993975837900830) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100948774286038799349235726) (lf 124803965763596) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1958095) (lf 675618015739559950) (lf 1958095) (lf 1958095))) (node (node (lf 14564139161) (lf 5637373959) (lf 14564139161) (lf 14564139161)) (node (lf 31339772796967) (lf 1135006070465806388) (lf 31339772796967) (lf 31339772796967)) (node (lf 52232775720983) (lf 124809065988122) (lf 52232775720983) (lf 52232775720983)) (node (lf 974935) (lf 7674692292762348781588) (lf 974935) (lf 974935)))) (node (node (node (lf 1597579) (lf 3326223) (lf 120957016735770) (lf 1597579)) (node (lf 1351717) (lf 14362402902) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 117661435084876) (lf 13624713411) (lf 13624713411)) (node (lf 64328208785445) (lf 138003474776124) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1155085) (lf 3350935) (lf 8560226086891635212320) (lf 1155085)) (node (lf 1400971) (lf 17046683676) (lf 1400971) (lf 1400971)) (node (lf 1663051) (lf 9371927887421373104206) (lf 1663051) (lf 1663051)) (node (lf 1941707) (lf 120955674509324) (lf 1941707) (lf 1941707))) (node (node (lf 1220629) (lf 3375473) (lf 990906279579484216) (lf 1220629)) (node (lf 16174686353) (lf 7600977379558972555294) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 1044959917650018318) (lf 1712209) (lf 1712209)) (node (lf 132506789224625) (lf 7010591488410552565774) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 18143888236557) (lf 1144001175831429150) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825655861) (lf 8855473082258443518004) (lf 3825655861) (lf 3825655861)) (node (lf 1108004270019068054) (lf 936836690067718176) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1693417238545760312) (lf 120956211937300) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 188423) (lf 3440925) (lf 103360401735706) (lf 188423)) (node (lf 8412526040113556504708) (lf 17046741118) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904068) (lf 14630469716) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731273252903) (lf 124807723860036) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1171471) (lf 3408207) (lf 8560118002699601379364) (lf 1171471)) (node (lf 97318390292621) (lf 119852807913500) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 8486529212276024311894) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 6936768482219049484300) (lf 7584194605) (lf 7584194605))) (node (node (lf 84023517546404981246148614) (lf 3473785) (lf 120959030509630) (lf 84023517546404981246148614)) (node (lf 1482805) (lf 9298122870339612098590) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 124804502634516) (lf 16174948557) (lf 16174948557)) (node (lf 2007267) (lf 792714901499101204) (lf 2007267) (lf 2007267))) (node (node (lf 34636831121435) (lf 963869285229969460) (lf 34636831121435) (lf 34636831121435)) (node (lf 34638576115739) (lf 1135019264605519926) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765696389844702937114) (lf 1022425978070679588) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16980549853) (lf 6936696430122569564182) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 335897) (lf 3260711) (lf 6493992592248802672672) (lf 335897)) (node (lf 3825541159) (lf 918821190502694940) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821735768159698950) (lf 139652607492186) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274597) (lf 1044959922616074328) (lf 7047274597) (lf 7047274597))) (node (node (lf 2214731791) (lf 3490135) (lf 990899681301659686) (lf 2214731791)) (node (lf 8707709976289488486540) (lf 1080990361923141660) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793800333) (lf 124803965206540) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 990906276626694156) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972893719) (lf 3539327) (lf 972886377472131142) (lf 5972893719)) (node (lf 99517816152213) (lf 11543412780) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569923) (lf 138003474464790) (lf 14698569923) (lf 14698569923)) (node (lf 958565) (lf 8560009907512451268628) (lf 958565) (lf 958565))) (node (node (lf 52231030431767) (lf 125353251864630) (lf 52231030431767) (lf 52231030431767)) (node (lf 33539064504349) (lf 12482936890) (lf 33539064504349) (lf 33539064504349)) (node (lf 52232909938719) (lf 1044959919260631078) (lf 52232909938719) (lf 52232909938719)) (node (lf 17114783935) (lf 792716004097916950) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 548875) (lf 3260681) (lf 990906277297782806) (lf 548875)) (node (lf 88521290481808) (lf 13690830855) (lf 88521290481808) (lf 88521290481808)) (node (lf 69823216705591) (lf 1080966172667183162) (lf 69823216705591) (lf 69823216705591)) (node (lf 120960776274080) (lf 120958627897400) (lf 120960776274080) (lf 120960776274080))) (node (node (lf 1006739467) (lf 3211577) (lf 8560136014899087638560) (lf 1006739467)) (node (lf 3020251171) (lf 117653515976732) (lf 3020251171) (lf 3020251171)) (node (lf 7047094345) (lf 8486529206778466173004) (lf 7047094345) (lf 7047094345)) (node (lf 893003) (lf 5903633720499123699724) (lf 893003) (lf 893003))) (node (node (lf 1543675923) (lf 3457381) (lf 990906279042613296) (lf 1543675923)) (node (lf 1071961176328683662) (lf 8412553054010376405022) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 114912858300615) (lf 137998238957582) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129454063665) (lf 855761998686928910) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 32437539397643) (lf 10604306462) (lf 32437539397643) (lf 32437539397643)) (node (lf 31339772698647) (lf 113261777895476) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 16845094938) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800631) (lf 8560136008302017871892) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 855775192826560538) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 15301910628) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161633475) (lf 131955086458956) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 1022424880303865918) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 42334217805837) (lf 3227973) (lf 120957017243680) (lf 42334217805837)) (node (lf 26941055131685) (lf 1026932871938015260) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107521091) (lf 9298239990318203011150) (lf 6107521091) (lf 6107521091)) (node (lf 1958091) (lf 6789122472035066576908) (lf 1958091) (lf 1958091))) (node (node (lf 83417800140907063963435012) (lf 3482023) (lf 7674701321951836094524) (lf 83417800140907063963435012)) (node (lf 1466419) (lf 9298077834343338311710) (lf 1466419) (lf 1466419)) (node (lf 62127843434513) (lf 1022407285298987028) (lf 62127843434513) (lf 62127843434513)) (node (lf 958563) (lf 855762000834707470) (lf 958563) (lf 958563))) (node (node (lf 33537051025421) (lf 1026915279751708679) (lf 33537051025421) (lf 33537051025421)) (node (lf 3825639449) (lf 13825065014) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 120957017284640) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 792716001010728982) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1237127) (lf 3211553) (lf 120959432949786) (lf 1237127)) (node (lf 56628540137507) (lf 1080977167783411719) (lf 56628540137507) (lf 56628540137507)) (node (lf 8412634141899923931268) (lf 16912449620) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777095) (lf 124809335324742) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9961593089371192508422) (lf 3211601) (lf 990906278237306916) (lf 9961593089371192508422)) (node (lf 103915728511141) (lf 138546787287068) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124496039062568972) (lf 9372081014206750490710) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389501005) (lf 7231952416195958210572) (lf 8389501005) (lf 8389501005))) (node (node (lf 118207768879251) (lf 3391869) (lf 7969930296323065118788) (lf 118207768879251)) (node (lf 33538930286613) (lf 8855419026968287068190) (lf 33538930286613) (lf 33538930286613)) (node (lf 8855378520966094717072) (lf 1022405086409916438) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023651) (lf 972858889278275604) (lf 2023651) (lf 2023651))) (node (node (lf 52229017165847) (lf 1080962875541815348) (lf 52229017165847) (lf 52229017165847)) (node (lf 94905178115550791936065562) (lf 1026933971449659446) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126020867820241098) (lf 124805576376356) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16980353213) (lf 7969714098252183502870) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1187975) (lf 3440941) (lf 7010510433512864399392) (lf 1187975)) (node (lf 7046766629) (lf 981871586225405980) (lf 7046766629) (lf 7046766629)) (node (lf 127008023044291) (lf 139653278580836) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454227529) (lf 127558583386206) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3288473613) (lf 3293529) (lf 990910676418101286) (lf 3288473613)) (node (lf 11879669903) (lf 8412490003615593103390) (lf 11879669903) (lf 11879669903)) (node (lf 8117504253868195217548) (lf 1022408384273760268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211023) (lf 120955675066380) (lf 7584211023) (lf 7584211023))) (node (node (lf 3825475609) (lf 139646903238663) (lf 120960238469200) (lf 3825475609)) (node (lf 101716973625493) (lf 126455380754476) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972369429) (lf 124805307432986) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566549) (lf 6789194534027151147028) (lf 8389566549) (lf 8389566549))) (node (node (lf 105014166282383) (lf 138547391594550) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860061) (lf 126456320278586) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364418639) (lf 846773495223779376) (lf 69825364418639) (lf 69825364418639)) (node (lf 2089213) (lf 828744801116946454) (lf 2089213) (lf 2089213))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 1044956069896192022) (lf 77978150488493595035746308)) (node (lf 3422855203) (lf 13825531982) (lf 3422855203) (lf 3422855203)) (node (lf 17114325179) (lf 8412697184591615311930) (lf 17114325179) (lf 17114325179)) (node (lf 811075) (lf 1044959920468590648) (lf 811075) (lf 811075))) (node (node (lf 2885902347) (lf 3359035) (lf 7969876233336327274528) (lf 2885902347)) (node (lf 3959775243) (lf 13825064988) (lf 3959775243) (lf 3959775243)) (node (lf 14564270279) (lf 9298194953222417596492) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 990874390789013516) (lf 909387) (lf 909387))) (node (node (lf 3422740499) (lf 3424615) (lf 7674692312553558081592) (lf 3422740499)) (node (lf 1369121227708629008) (lf 10603888670) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 113813078204559) (lf 1022413881966198798) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194345) (lf 6789122473134578204686) (lf 16175194345) (lf 16175194345))) (node (node (lf 50031738740763) (lf 963857190736281630) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307581975) (lf 125356405981236) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748119) (lf 1022413883174158368) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783975) (lf 8560172037099036901396) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 303109) (lf 3211543) (lf 96763331870746) (lf 303109)) (node (lf 125905692565667) (lf 16107217008) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042021443) (lf 117661569302606) (lf 55531042021443) (lf 55531042021443)) (node (lf 134705812644005) (lf 138003474792510) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 81000834017453136398098436) (lf 3211591) (lf 6789194542823244169252) (lf 81000834017453136398098436)) (node (lf 33538124849165) (lf 113255335444508) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980235) (lf 1144031961552699476) (lf 13758980235) (lf 13758980235)) (node (lf 2056395) (lf 7969714092754625363980) (lf 2056395) (lf 2056395))) (node (node (lf 83572884127876) (lf 3473779) (lf 882808887366418492) (lf 83572884127876)) (node (lf 3691405347) (lf 963857187447930910) (lf 3691405347) (lf 3691405347)) (node (lf 12396716465226540220432) (lf 1022418280415428628) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 974931) (lf 990906276760911886) (lf 974931) (lf 974931))) (node (node (lf 33537050976269) (lf 1135001672419213319) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416614552) (lf 15301640246) (lf 12416614552) (lf 12416614552)) (node (lf 12691760790363645214744) (lf 137999447474208) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2056379) (lf 936831191234068502) (lf 2056379) (lf 2056379)))) (node (node (node (lf 139271) (lf 3178789) (lf 120960238354458) (lf 139271)) (node (lf 10847144912192706764806) (lf 131950321729620) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1630279) (lf 126458199326806) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 1022435876628267088) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 113810124972175) (lf 3375445) (lf 6789194543922755797030) (lf 113810124972175)) (node (lf 130304007577741) (lf 1144031961552699420) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 8855473108646722584676) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980517101) (lf 7674692288364302270476) (lf 16980517101) (lf 16980517101))) (node (node (lf 7895918115861830975622) (lf 3506557) (lf 8560262135479863541828) (lf 7895918115861830975622)) (node (lf 93091568025198314593337364) (lf 8855464062964560855070) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704933443) (lf 1022420479572934678) (lf 5704933443) (lf 5704933443)) (node (lf 2056403) (lf 6051252713483388846100) (lf 2056403) (lf 2056403))) (node (node (lf 17044242358287) (lf 442375) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399648939) (lf 1080983764853276726) (lf 103916399648939) (lf 103916399648939)) (node (lf 137453652033738) (lf 1022420480646676518) (lf 137453652033738) (lf 137453652033738)) (node (lf 69826975096895) (lf 990882088041611286) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 1187973) (lf 3244337) (lf 990888685782564896) (lf 1187973)) (node (lf 11342766245) (lf 1144001175226662940) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 138554572243056) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584161833) (lf 990869992742436876) (lf 7584161833) (lf 7584161833))) (node (node (lf 5436219409) (lf 3440987) (lf 990893084902883376) (lf 5436219409)) (node (lf 16040583345) (lf 837756396002263070) (lf 16040583345) (lf 16040583345)) (node (lf 8707854109071898083468) (lf 1022420478901846028) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194343) (lf 666610816484802574) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805780631) (lf 98965106622492) (lf 1044956074325377112) (lf 10805780631)) (node (lf 134702322458773) (lf 8043708252224643252268) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308436063486623764) (lf 124806381305882) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852433461) (lf 792714904586289172) (lf 7852433461) (lf 7852433461))) (node (node (lf 104464343359630) (lf 918836587491065914) (lf 104464343359630) (lf 104464343359630)) (node (lf 68723570745373) (lf 7600977394952135344186) (lf 68723570745373) (lf 68723570745373)) (node (lf 12913148743045081579550) (lf 120958091026480) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162371) (lf 7674692293861860409366) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 855766398881218582) (lf 286725)) (node (lf 10625473221738958618640) (lf 963872583764852794) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 139100905971885) (lf 7896134307331279798330) (lf 139100905971885) (lf 139100905971885)) (node (lf 1810641) (lf 846777891659677752) (lf 1810641) (lf 1810641))) (node (node (lf 1384593) (lf 3391797) (lf 990893083829141536) (lf 1384593)) (node (lf 12416524453) (lf 12080021532) (lf 12416524453) (lf 12416524453)) (node (lf 5436416071) (lf 8855365009061525962828) (lf 5436416071) (lf 5436416071)) (node (lf 1080992019110461608) (lf 6936642381429482881036) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10805715085) (lf 3277151) (lf 7674692308155511570480) (lf 10805715085)) (node (lf 16040386703) (lf 981871586225602590) (lf 16040386703) (lf 16040386703)) (node (lf 52232238784527) (lf 1022435872064864268) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958119) (lf 7010438366023221690382) (lf 1958119) (lf 1958119))) (node (node (lf 14563877013) (lf 229383) (lf 14563877013) (lf 14563877013)) (node (lf 9002857884217955877012) (lf 8855464070661142249516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587207) (lf 124807723647002) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 990893083023835156) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335431) (lf 3244303) (lf 855771894291628058) (lf 1335431)) (node (lf 12013854883) (lf 14362001413) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 9372080998813587701818) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 1022435875286089788) (lf 1859747) (lf 1859747))) (node (node (lf 11476787339) (lf 3522875) (lf 7969930276531855818784) (lf 11476787339)) (node (lf 11611234443) (lf 15435874332) (lf 11611234443) (lf 11611234443)) (node (lf 14564335817) (lf 9298122896727891165262) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133264657432618) (lf 846753699786342412) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12013723795) (lf 3457387) (lf 855785090578890808) (lf 12013723795)) (node (lf 11879686289) (lf 131951999451166) (lf 11879686289) (lf 11879686289)) (node (lf 1071971074416656526) (lf 120955809325070) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16175177905) (lf 720654012013346830) (lf 16175177905) (lf 16175177905))) (node (node (lf 85232590957989897477251090) (lf 1134993975837704199) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 93696104730988573316399126) (lf 7896134304032744914996) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116066455) (lf 1022424878290599968) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338862825560) (lf 8560226080294565445652) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1613957) (lf 3162395) (lf 936852081955274778) (lf 1613957)) (node (lf 6641602578041397330052) (lf 16912449543) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926090784102505085681668) (lf 138552290541646) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003056068993060733092) (lf 1022431477776384068) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7527046280383705464964) (lf 3440973) (lf 7231952429390097743908) (lf 7527046280383705464964)) (node (lf 90673421238057828838834188) (lf 1135020364117164060) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698504331) (lf 1144052852273938516) (lf 14698504331) (lf 14698504331)) (node (lf 7584194661) (lf 990882087370522636) (lf 7584194661) (lf 7584194661))) (node (node (lf 47832447049751) (lf 3408249) (lf 882809986878046270) (lf 47832447049751)) (node (lf 12550824099) (lf 8043744273325080887326) (lf 12550824099) (lf 12550824099)) (node (lf 14027448521) (lf 1022435872601735188) (lf 14027448521) (lf 14027448521)) (node (lf 111830139851395718072385586) (lf 6936651393026784149524) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302559) (lf 918833288956182580) (lf 1302559) (lf 1302559)) (node (lf 34638710399027) (lf 963882476215304246) (lf 34638710399027) (lf 34638710399027)) (node (lf 52232909905947) (lf 1022420480512458788) (lf 52232909905947) (lf 52232909905947)) (node (lf 1711436586065690684) (lf 6125039690877872898070) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 204817) (lf 3162407) (lf 127558113624090) (lf 204817)) (node (lf 1384489) (lf 86865042718748) (lf 1384489) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 126458467762266) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 120960775381080) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7600770206283894702214) (lf 3359063) (lf 8560118003799113007142) (lf 7600770206283894702214)) (node (lf 6936768500368374268044) (lf 1035953265466703900) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960662733) (lf 1022395190134030348) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906676909) (lf 990896381021896716) (lf 15906676909) (lf 15906676909))) (node (node (lf 1677910037) (lf 3441023) (lf 990906280519008326) (lf 1677910037)) (node (lf 101716973740181) (lf 102266124582956) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698602707) (lf 1022431474689376278) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056518695862450) (lf 7969714097152671875092) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52231030431771) (lf 117656670355510) (lf 52231030431771) (lf 52231030431771)) (node (lf 1126004372998078634) (lf 1144052852273938486) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 138553297944780) (lf 124809335062566) (lf 138553297944780) (lf 138553297944780)) (node (lf 14093884496544365527102) (lf 6789194535126662774806) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 548871) (lf 3178761) (lf 7674737329858134196246) (lf 548871)) (node (lf 1297054836503805968) (lf 1080966172666970119) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 138551150149804) (lf 9371873833230728282170) (lf 138551150149804) (lf 138551150149804)) (node (lf 14564335777) (lf 1022425979412856888) (lf 14564335777) (lf 14564335777))) (node (node (lf 1646761) (lf 3424567) (lf 7969840204539308245024) (lf 1646761)) (node (lf 15637881001) (lf 102258474139676) (lf 15637881001) (lf 15637881001)) (node (lf 5973286981) (lf 8486466156383682871372) (lf 5973286981) (lf 5973286981)) (node (lf 1080992018976014504) (lf 990873291277369356) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 14027071633) (lf 3375461) (lf 8560136023695180660784) (lf 14027071633)) (node (lf 1071953479747289230) (lf 1144001175226859550) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100949364581849158054887438) (lf 1044959917515800588) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1974385) (lf 720654007852548110) (lf 1974385) (lf 1974385))) (node (node (lf 32437673631771) (lf 138547391594524) (lf 32437673631771) (lf 32437673631771)) (node (lf 31339772796951) (lf 102266661453876) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106488855) (lf 15235514394) (lf 48934106488855) (lf 48934106488855)) (node (lf 974903) (lf 7969840197942238478356) (lf 974903) (lf 974903)))) (node (node (node (lf 1335443) (lf 3178773) (lf 87967238717466) (lf 1335443)) (node (lf 55528894341157) (lf 14630469637) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 119860458373196) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280644) (lf 124807186989116) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 42333143932939) (lf 3547567) (lf 990910676015448096) (lf 42333143932939)) (node (lf 12550758563) (lf 112155823800348) (lf 12550758563) (lf 12550758563)) (node (lf 5302231115) (lf 8486529207877977800782) (lf 5302231115) (lf 5302231115)) (node (lf 1941675) (lf 76972122390540) (lf 1941675) (lf 1941675))) (node (node (lf 46731190509587) (lf 3408241) (lf 990910677626060856) (lf 46731190509587)) (node (lf 132503030833321) (lf 7896125284738862252062) (lf 132503030833321) (lf 132503030833321)) (node (lf 44535523156041) (lf 1022399588717477908) (lf 44535523156041) (lf 44535523156041)) (node (lf 16174948529) (lf 990893082621181966) (lf 16174948529) (lf 16174948529))) (node (node (lf 33537319477275) (lf 94566925910060) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825655849) (lf 12482723894) (lf 3825655849) (lf 3825655849)) (node (lf 9076770979996205891734) (lf 1022431475360464928) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024123) (lf 1044956069761974292) (lf 1024123) (lf 1024123)))) (node (node (node (lf 319495) (lf 3490077) (lf 1044938474622779418) (lf 319495)) (node (lf 8412526040113757855876) (lf 17046683655) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125907840311491) (lf 15301640276) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798918) (lf 1044959921273897028) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 43432789811215) (lf 3440975) (lf 990895283120865316) (lf 43432789811215)) (node (lf 103915460059301) (lf 125351037141020) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124497688531386436) (lf 8855464093750886432854) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389501029) (lf 7674638245168773726220) (lf 8389501029) (lf 8389501029))) (node (node (lf 84023517546408279848181766) (lf 3187075) (lf 1044956072580546622) (lf 84023517546408279848181766)) (node (lf 31339638579237) (lf 9371909846634584522782) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178579089) (lf 1044959918052671508) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007251) (lf 828743699054936084) (lf 2007251) (lf 2007251))) (node (node (lf 52229017165851) (lf 981883683739484212) (lf 52229017165851) (lf 52229017165851)) (node (lf 94905178124558541550665770) (lf 113255335444534) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388194831515674) (lf 1022431475628900388) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16980549821) (lf 7010483406417541988374) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 598041) (lf 3309863) (lf 6936714450018637217824) (lf 598041)) (node (lf 7046766631) (lf 927828389891653660) (lf 7046766631) (lf 7046766631)) (node (lf 118211393167559) (lf 126459138850916) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584161895) (lf 15235514462) (lf 7584161895) (lf 7584161895))) (node (node (lf 3288473615) (lf 3178841) (lf 882796792738512934) (lf 3288473615)) (node (lf 8707709974640019669132) (lf 1135039055815114780) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 720652912837263372) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 936825694615896076) (lf 1957999) (lf 1957999))) (node (node (lf 2214797333) (lf 8925921287) (lf 120959567380550) (lf 2214797333)) (node (lf 103916265447589) (lf 117659287601196) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569875) (lf 124804636852246) (lf 14698569875) (lf 14698569875)) (node (lf 958549) (lf 7231862348601457147924) (lf 958549) (lf 958549))) (node (node (lf 52231030431759) (lf 126452763508790) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723570860085) (lf 117660227125306) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364451407) (lf 1022418282294476848) (lf 69825364451407) (lf 69825364451407)) (node (lf 17114718399) (lf 7010591492808599076886) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 286739) (lf 3293449) (lf 936831192174034966) (lf 286739)) (node (lf 1335331) (lf 13691314252) (lf 1335331) (lf 1335331)) (node (lf 69823216705567) (lf 8412679170193105797178) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859683) (lf 124809335210040) (lf 1859683) (lf 1859683))) (node (node (lf 1812045835) (lf 3227961) (lf 990896382364074016) (lf 1812045835)) (node (lf 3959791659) (lf 12482723868) (lf 3959791659) (lf 3959791659)) (node (lf 7047159881) (lf 8855464088253328293964) (lf 7047159881) (lf 7047159881)) (node (lf 892971) (lf 6124994649384040972300) (lf 892971) (lf 892971))) (node (node (lf 1812111379) (lf 3506533) (lf 8560226095687728234544) (lf 1812111379)) (node (lf 1450033) (lf 9297996769550045495326) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 720654012348891150) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510992464) (lf 120955808727054) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 50029725442059) (lf 918821194462494750) (lf 50029725442059) (lf 50029725442059)) (node (lf 65424767508519) (lf 12080283700) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151126) (lf 127558583386138) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 990896381558767636) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1089541) (lf 3293461) (lf 120957419438106) (lf 1089541)) (node (lf 88255274414894044227608580) (lf 15301640199) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8338874188302428700867) (lf 138552156323916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132933) (lf 1022431477373730878) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 80999653353768227677749252) (lf 3260741) (lf 1044956070567280672) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 1035940071326973980) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893214411) (lf 1026938369496236116) (lf 13893214411) (lf 13893214411)) (node (lf 1958059) (lf 6936696424625011425292) (lf 1958059) (lf 1958059))) (node (node (lf 83418980732527781374738436) (lf 3359091) (lf 990896384243122236) (lf 83418980732527781374738436)) (node (lf 3691421747) (lf 7896134291938117009438) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226540220488) (lf 1022408384810631188) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 958547) (lf 882783598598979598) (lf 958547) (lf 958547))) (node (node (lf 18143888187405) (lf 1035922479140667399) (lf 18143888187405) (lf 18143888187405)) (node (lf 11511025036863824265240) (lf 688182) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 5973401685) (lf 124809335013408) (lf 5973401685) (lf 5973401685)) (node (lf 2072827) (lf 828744798566563862) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1368199) (lf 3244321) (lf 107758448312346) (lf 1368199)) (node (lf 10846928731713944436742) (lf 117656670355540) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1026930679425286276) (lf 17046683732) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407277777063) (lf 124807858077766) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9961593097067841052678) (lf 3244369) (lf 972867685774458916) (lf 9961593097067841052678)) (node (lf 97318390243469) (lf 981902372551442460) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531337228) (lf 8486529214475047567450) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389500973) (lf 990893082486964236) (lf 8389500973) (lf 8389500973))) (node (node (lf 118208171548823) (lf 3416479) (lf 936856480941473860) (lf 118208171548823)) (node (lf 31339638464533) (lf 9298140884738121613342) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 1022407285433204758) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 120956211380244) (lf 2023635) (lf 2023635))) (node (node (lf 34636831121423) (lf 1135006071070359604) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178124557991190806554) (lf 981902372551442486) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 137453719216338) (lf 1044959919126413348) (lf 137453719216338) (lf 137453719216338)) (node (lf 139104664395965) (lf 990879889018322966) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1253511) (lf 3457325) (lf 990883188224344096) (lf 1253511)) (node (lf 3825606697) (lf 1026907583170199580) (lf 3825606697) (lf 3825606697)) (node (lf 127008023109831) (lf 131956831289446) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047258185) (lf 5903597691702104670220) (lf 7047258185) (lf 7047258185))) (node (node (lf 5435957261) (lf 3342681) (lf 6936804530807277813808) (lf 5435957261)) (node (lf 12819243175) (lf 9297933719155262193694) (lf 12819243175) (lf 12819243175)) (node (lf 8707800064226900869260) (lf 1022413881831981068) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735143) (lf 1044956069225103372) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972959257) (lf 86863432089607) (lf 1044956073788506192) (lf 5972959257)) (node (lf 134702591025317) (lf 131952938975276) (lf 134702591025317) (lf 134702591025317)) (node (lf 46734814781461) (lf 137999446966298) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566517) (lf 6936768486617095995412) (lf 8389566517) (lf 8389566517))) (node (node (lf 105014031999119) (lf 139646903238710) (lf 105014031999119) (lf 105014031999119)) (node (lf 33538661785629) (lf 131953878499386) (lf 33538661785629) (lf 33538661785629)) (node (lf 52232641437727) (lf 1130506872374657072) (lf 52232641437727) (lf 52232641437727)) (node (lf 2089201) (lf 8560117995003019984918) (lf 2089201) (lf 2089201))))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 1044917583902130198) (lf 1204357)) (node (lf 2886000675) (lf 688133) (lf 2886000675) (lf 2886000675)) (node (lf 140200551866527) (lf 9298140900131284402234) (lf 140200551866527) (lf 140200551866527)) (node (lf 811043) (lf 1022424880169648188) (lf 811043) (lf 811043))) (node (node (lf 5033385995) (lf 3391803) (lf 990899680899006496) (lf 5033385995)) (node (lf 10994520700901422022666) (lf 688156) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15638012103) (lf 963883575726997582) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 675616916227932172) (lf 909355) (lf 909355))) (node (node (lf 3422773267) (lf 3457383) (lf 990895284463042616) (lf 3422773267)) (node (lf 11216124826914660876304) (lf 117658348077086) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 131405532684431) (lf 1022420479036063758) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194321) (lf 7010483402019495477262) (lf 16175194321) (lf 16175194321))) (node (node (lf 50031738707987) (lf 981871589245796382) (lf 50031738707987) (lf 50031738707987)) (node (lf 93696104730989123407855654) (lf 126455917625396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 1022418281220735008) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783959) (lf 990900779605344276) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 565253) (lf 3227927) (lf 846777889042399258) (lf 565253)) (node (lf 125906229436579) (lf 16107044871) (lf 125906229436579) (lf 125906229436579)) (node (lf 46734412161093) (lf 119860592590926) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474179749) (lf 124807321206846) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112711552835723) (lf 3227975) (lf 6936768495413189017636) (lf 112711552835723)) (node (lf 90671650296583557193433100) (lf 963883575726948380) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893198019) (lf 1080983764853276756) (lf 13893198019) (lf 13893198019)) (node (lf 2056363) (lf 990879888347234316) (lf 2056363) (lf 2056363))) (node (node (lf 810731505810817156) (lf 3506547) (lf 990910677894496316) (lf 810731505810817156)) (node (lf 92484965266054652776169490) (lf 1026907583170641950) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12396716465226540187664) (lf 1022420479438716948) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974899) (lf 972855591146553358) (lf 974899) (lf 974899))) (node (node (lf 10478020867438799962132) (lf 1144008871808172039) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 101716906541208) (lf 15435874358) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564384969) (lf 1044959918857977888) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 972859988789903382) (lf 2072701) (lf 2072701)))) (node (node (node (lf 204807) (lf 3195173) (lf 114355518177306) (lf 204807)) (node (lf 11342766243) (lf 138547391594580) (lf 11342766243) (lf 11342766243)) (node (lf 47834058006599) (lf 131955757547606) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143297191) (lf 120960238510160) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13892722831) (lf 3391829) (lf 6936768496512700645414) (lf 13892722831)) (node (lf 103915460010125) (lf 1026940568519524380) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 9298194966416557129828) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177933) (lf 7969840193544191967244) (lf 16175177933) (lf 16175177933))) (node (node (lf 963853893275631750) (lf 3539325) (lf 120959433162820) (lf 963853893275631750)) (node (lf 93091568007182266614972436) (lf 9298185920734395400222) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5704933395) (lf 1130506870629826582) (lf 5704933395) (lf 5704933395)) (node (lf 2056371) (lf 6493974571253223391252) (lf 2056371) (lf 2056371))) (node (node (lf 34636696870935) (lf 112159112134710) (lf 34636696870935) (lf 34636696870935)) (node (lf 9224227824150620029098) (lf 1135026961187029046) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853197) (lf 1022424878693253158) (lf 14832853197) (lf 14832853197)) (node (lf 69826438225983) (lf 738672808569372694) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1253509) (lf 3260721) (lf 792721501656055840) (lf 1253509)) (node (lf 11879653543) (lf 11543085084) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489772093574) (lf 139654083887216) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789404901) (lf 666609712409772044) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9731956877) (lf 3473755) (lf 8560118009296671146032) (lf 9731956877)) (node (lf 16040468623) (lf 10603642910) (lf 16040468623) (lf 16040468623)) (node (lf 1695823) (lf 1022421578413490188) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 675618011176157198) (lf 16175194319) (lf 16175194319))) (node (node (lf 12416393367) (lf 8925921308) (lf 127558113624158) (lf 12416393367)) (node (lf 6936804533563976614036) (lf 8412679162496524402732) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974708232082422267924) (lf 124806918242330) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980549861) (lf 6936804515414115024916) (lf 16980549861) (lf 16980549861))) (node (node (lf 855771900802154638) (lf 927843786745823290) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 11658900734476825231388) (lf 8043699252721969889338) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 12913288357382309134366) (lf 124809335144496) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3195139) (lf 7969840199041750106134) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 8560145016600784257046) (lf 548869)) (node (lf 1297054836638056472) (lf 981886982274367546) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 103916332548268) (lf 8043708259921224646714) (lf 103916332548268) (lf 103916332548268)) (node (lf 14832771233) (lf 1022420481854636088) (lf 14832771233) (lf 14832771233))) (node (node (lf 1646737) (lf 3424565) (lf 828750298675085344) (lf 1646737)) (node (lf 15637749925) (lf 98961684070428) (lf 15637749925) (lf 15637749925)) (node (lf 5973286983) (lf 9298086866831360507980) (lf 5973286983) (lf 5973286983)) (node (lf 8855486620552901755048) (lf 7231790286609372577804) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11879456909) (lf 3318163) (lf 7969840213335401267248) (lf 11879456909)) (node (lf 16040583311) (lf 1026907583170396190) (lf 16040583311) (lf 16040583311)) (node (lf 52232104501263) (lf 124809334849548) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718415) (lf 7305586271203111387150) (lf 17114718415) (lf 17114718415))) (node (node (lf 12416458905) (lf 1105948) (lf 12416458905) (lf 12416458905)) (node (lf 9002857885867424645268) (lf 837768490630168628) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106587159) (lf 124807857881114) (lf 48934106587159) (lf 48934106587159)) (node (lf 1040503) (lf 828743701605318676) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1204363) (lf 3260687) (lf 936836688792256538) (lf 1204363)) (node (lf 12013887651) (lf 14362386518) (lf 12013887651) (lf 12013887651)) (node (lf 5570601027) (lf 113263388508236) (lf 5570601027) (lf 5570601027)) (node (lf 1876069) (lf 120958896332860) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3244349) (lf 990906277968871456) (lf 13624270987)) (node (lf 1400995) (lf 16107044892) (lf 1400995) (lf 1400995)) (node (lf 15638077641) (lf 9371909873022863589454) (lf 15638077641) (lf 15638077641)) (node (lf 1958125) (lf 936825693675929612) (lf 1958125) (lf 1958125))) (node (node (lf 14161207443) (lf 3539307) (lf 990899682509619256) (lf 14161207443)) (node (lf 16174686381) (lf 138549069316126) (lf 16174686381) (lf 16174686381)) (node (lf 1071971074416623758) (lf 124809334865934) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16175145169) (lf 6936723447322287325198) (lf 16175145169) (lf 16175145169))) (node (node (lf 85232590957989897477251082) (lf 1134993976576671774) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515577) (lf 963869282075836468) (lf 1515577) (lf 1515577)) (node (lf 1108004270019068102) (lf 891800693793931296) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1693418338862825528) (lf 990910675210141716) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1105927) (lf 3195163) (lf 972880879511109658) (lf 1105927)) (node (lf 8412490009117514285188) (lf 16912539772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 139651802185806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074083391570215076) (lf 1022435875822960708) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 918828891447050372) (lf 3457357) (lf 990893084097576996) (lf 918828891447050372)) (node (lf 90673421238059478307602444) (lf 1144027563506122780) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8043708269824413548682) (lf 9298140915524447191126) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389533805) (lf 7010510422517748121612) (lf 8389533805) (lf 8389533805))) (node (node (lf 84022336846697872777953286) (lf 3424633) (lf 990906279982137406) (lf 84022336846697872777953286)) (node (lf 12550824083) (lf 8412679154799943008286) (lf 12550824083) (lf 12550824083)) (node (lf 16174948559) (lf 124809334915092) (lf 16174948559) (lf 16174948559)) (node (lf 2023669) (lf 990874391325884436) (lf 2023669) (lf 2023669))) (node (node (lf 18144022454295) (lf 927840488210939956) (lf 18144022454295) (lf 18144022454295)) (node (lf 34638710399003) (lf 981896874993221686) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696389844703002698) (lf 1022421580024102948) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14020088513050675347516) (lf 6493974572352735019030) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 335889) (lf 3211559) (lf 127550328913946) (lf 335889)) (node (lf 2751782949) (lf 837756396002066460) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 131956025983066) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 124809335472216) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 3408215) (lf 990895283255083046) (lf 1187857)) (node (lf 8707709976289488486564) (lf 1080989262411497500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301325) (lf 1022398488668962828) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484301) (lf 990899679556829196) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214797335) (lf 3473791) (lf 936857580453101638) (lf 2214797335)) (node (lf 103915996995749) (lf 8412553061706957799468) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430134467) (lf 1022435872735952918) (lf 14430134467) (lf 14430134467)) (node (lf 2007157) (lf 990879888884105236) (lf 2007157) (lf 2007157))) (node (node (lf 34636696838159) (lf 119855693643830) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548349) (lf 112162668904506) (lf 1548349) (lf 1548349)) (node (lf 52232909938767) (lf 138003474595878) (lf 52232909938767) (lf 52232909938767)) (node (lf 115457101795695841518534718) (lf 6936768487716607623190) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 155659) (lf 3211529) (lf 891795195900248086) (lf 155659)) (node (lf 10805829785) (lf 1135009369605242938) (lf 10805829785) (lf 10805829785)) (node (lf 1564735) (lf 963872580610719802) (lf 1564735) (lf 1564735)) (node (lf 1777825) (lf 972878681226281016) (lf 1777825) (lf 1777825))) (node (node (lf 7379454317793767374980) (lf 3522871) (lf 990895282852429856) (lf 7379454317793767374980)) (node (lf 8560118009301034123428) (lf 442396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047028805) (lf 9298122895628379537484) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 666609716973174796) (lf 909421) (lf 909421))) (node (node (lf 14027202705) (lf 3391845) (lf 990896383437815856) (lf 14027202705)) (node (lf 1071961176731369614) (lf 102265185058846) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100949364644900102929465358) (lf 1022399588314824718) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856913489) (lf 792711602964217870) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 50029859676187) (lf 10603446277) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638441930791) (lf 7600896326860307644468) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232641470535) (lf 16846127130) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523800679) (lf 990895282047123476) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1597587) (lf 3195157) (lf 1044923081459761178) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 14630821978) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 125358016593996) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 138001326522428) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 24740957921293) (lf 3178821) (lf 972865486751203360) (lf 24740957921293)) (node (lf 12550758539) (lf 963882476215304220) (lf 12550758539) (lf 12550758539)) (node (lf 6107537483) (lf 8855464089352839921742) (lf 6107537483) (lf 6107537483)) (node (lf 1958115) (lf 1044912086343434252) (lf 1958115) (lf 1958115))) (node (node (lf 46731190542357) (lf 3441009) (lf 120958627856440) (lf 46731190542357)) (node (lf 132503030833297) (lf 8486421095098641645598) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843434573) (lf 124804502077460) (lf 62127843434573) (lf 62127843434573)) (node (lf 8892402629997261095088) (lf 828740403070435342) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15944730714125) (lf 837764097616855084) (lf 15944730714125) (lf 15944730714125)) (node (lf 3825655833) (lf 963872580610506806) (lf 3825655833) (lf 3825655833)) (node (lf 1108004270018969750) (lf 972865487086747680) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1040507) (lf 720658405899059222) (lf 1040507) (lf 1040507)))) (node (node (node (lf 581639) (lf 3522845) (lf 120959030247450) (lf 581639)) (node (lf 1368103) (lf 17046757502) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 15435874388) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798886) (lf 1022431477910601798) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9961376916589078724614) (lf 3457359) (lf 990896382632509476) (lf 9961376916589078724614)) (node (lf 95119232770189) (lf 126450682986524) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827885064449117683724) (lf 8855473100950141190230) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315693645) (lf 990888684440387596) (lf 7315693645) (lf 7315693645))) (node (node (lf 84023517546408279781031942) (lf 3219847) (lf 990900782826569796) (lf 84023517546408279781031942)) (node (lf 31339638579221) (lf 8412697169198452523038) (lf 31339638579221) (lf 31339638579221)) (node (lf 16174948553) (lf 124804636295190) (lf 16174948553) (lf 16174948553)) (node (lf 2007219) (lf 846758097832853524) (lf 2007219) (lf 2007219))) (node (node (lf 18144022421519) (lf 1026919680013271092) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550665754) (lf 963883575726948406) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825607806998102042) (lf 124809335046180) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980484317) (lf 7231844335302459260950) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 598057) (lf 3326247) (lf 990882088712699936) (lf 598057)) (node (lf 3288670245) (lf 86867055984668) (lf 3288670245) (lf 3288670245)) (node (lf 127008023060679) (lf 131956697071716) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243913) (lf 16846127198) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5435957263) (lf 3211609) (lf 8560181054193896308774) (lf 5435957263)) (node (lf 8707709976289488437388) (lf 94568603549726) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629901) (lf 1022405085738827788) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211047) (lf 990910674673270796) (lf 7584211047) (lf 7584211047))) (node (node (lf 3825410069) (lf 113258623778823) (lf 972891875030270032) (lf 3825410069)) (node (lf 103916265447573) (lf 119858310889516) (lf 103916265447573) (lf 103916265447573)) (node (lf 981902380672499858) (lf 137998776385558) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 958517) (lf 990882087907393556) (lf 958517) (lf 958517))) (node (node (lf 88521357582479) (lf 131950321729590) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064438813) (lf 119859250413626) (lf 33539064438813) (lf 33539064438813)) (node (lf 52232909873183) (lf 846773493613166640) (lf 52232909873183) (lf 52232909873183)) (node (lf 1148555360443678910) (lf 7674674279463350894614) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 548883) (lf 3326217) (lf 990910675344359446) (lf 548883)) (node (lf 2617548835) (lf 13825515598) (lf 2617548835) (lf 2617548835)) (node (lf 69823216672799) (lf 9298122885732774887482) (lf 69823216672799) (lf 69823216672799)) (node (lf 827491) (lf 120958628094008) (lf 827491) (lf 827491))) (node (node (lf 2885787659) (lf 3277113) (lf 855771896439357472) (lf 2885787659)) (node (lf 3020251147) (lf 1026922976333217820) (lf 3020251147) (lf 3020251147)) (node (lf 13490512069) (lf 9298185946023162839116) (lf 13490512069) (lf 13490512069)) (node (lf 909411) (lf 6936651388628737638412) (lf 909411) (lf 909411))) (node (node (lf 3422724115) (lf 3359079) (lf 120958090985520) (lf 3422724115)) (node (lf 62125695672361) (lf 112160789856286) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912858267791) (lf 1022405085873045518) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992432) (lf 78071634018318) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 50031738724379) (lf 927828393717252126) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307680295) (lf 117659824472116) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511405016791359471638) (lf 1022407286104293408) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986798647) (lf 8560145015501272629268) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 106501) (lf 3326229) (lf 846773490995822618) (lf 106501)) (node (lf 125905424130211) (lf 15436128358) (lf 125905424130211) (lf 125905424130211)) (node (lf 1613893) (lf 139651667968076) (lf 1613893) (lf 1613893)) (node (lf 130307766132901) (lf 120959030550590) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 81000833945388945089052676) (lf 3342661) (lf 1044923081460269088) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 1080976068271767580) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980291) (lf 1035945568885194836) (lf 13758980291) (lf 13758980291)) (node (lf 1859787) (lf 7231844329804901122060) (lf 1859787) (lf 1859787))) (node (node (lf 83418980840614172431630340) (lf 3391859) (lf 7969876248729490063420) (lf 83418980840614172431630340)) (node (lf 3959857203) (lf 9298086841542593069086) (lf 3959857203) (lf 3959857203)) (node (lf 12396576851988690042896) (lf 1022413882368851988) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958515) (lf 7969885230639977381902) (lf 958515) (lf 958515))) (node (node (lf 33537319477269) (lf 1080958477495304236) (lf 33537319477269) (lf 33537319477269)) (node (lf 101716906541208) (lf 14362001462) (lf 101716906541208) (lf 101716906541208)) (node (lf 5973385289) (lf 138003474546720) (lf 5973385289) (lf 5973385289)) (node (lf 2089211) (lf 846759197344481302) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1630343) (lf 3277089) (lf 120959567183898) (lf 1630343)) (node (lf 10847144904496058220550) (lf 125353251864660) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1026932878448541828) (lf 119861129461846) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805324288199) (lf 1044959921408114758) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9961593097067773902854) (lf 3260753) (lf 120957285679140) (lf 9961593097067773902854)) (node (lf 103915728511117) (lf 1026938369496236060) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 8855473103149164445786) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 828739303558807564) (lf 7315497005) (lf 7315497005))) (node (node (lf 118208171532435) (lf 3441021) (lf 8560226106682844512324) (lf 118208171532435)) (node (lf 33538661720085) (lf 9371927861033094037534) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839167571) (lf 1022408384944848918) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 81370168901652) (lf 2023603) (lf 2023603))) (node (node (lf 52229017165839) (lf 102263507337270) (lf 52229017165839) (lf 52229017165839)) (node (lf 105016045559987) (lf 1035945568885194806) (lf 105016045559987) (lf 105016045559987)) (node (lf 137453719216330) (lf 1022413883576811558) (lf 137453719216330) (lf 137453719216330)) (node (lf 9335178535360133824700) (lf 720658410059857942) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1384583) (lf 3178801) (lf 6936768493214165762080) (lf 1384583)) (node (lf 7046832169) (lf 1035914782559158300) (lf 7046832169) (lf 7046832169)) (node (lf 7896134315035445444742) (lf 138553901154406) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047258153) (lf 6936615359831718608908) (lf 7047258153) (lf 7047258153))) (node (node (lf 3288604689) (lf 3359067) (lf 7231952435987167510576) (lf 3288604689)) (node (lf 11879637135) (lf 810734797969588254) (lf 11879637135) (lf 11879637135)) (node (lf 8707854109071898132620) (lf 828739303894351884) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927759) (lf 5903624714399380570126) (lf 7449927759) (lf 7449927759))) (node (node (lf 5973155865) (lf 98964972404764) (lf 1044949469739335760) (lf 5973155865)) (node (lf 134702591025301) (lf 138550008840236) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 124805575901210) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564565) (lf 7674638249566820237332) (lf 7852564565) (lf 7852564565))) (node (node (lf 87971601760398) (lf 12482723845) (lf 87971601760398) (lf 87971601760398)) (node (lf 68723570810925) (lf 138550948364346) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364418591) (lf 1022424879364341808) (lf 69825364418591) (lf 69825364418591)) (node (lf 2072817) (lf 7231970436092025864214) (lf 2072817) (lf 2072817))))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 792721498568917018) (lf 1335429)) (node (lf 3422871587) (lf 1089620) (lf 3422871587) (lf 3422871587)) (node (lf 17114325151) (lf 9371927876426256826426) (lf 17114325151) (lf 17114325151)) (node (lf 1876195) (lf 1022425979681292348) (lf 1876195) (lf 1876195))) (node (node (lf 9597722763) (lf 3440955) (lf 882793494203629600) (lf 9597722763)) (node (lf 1417387) (lf 14362001436) (lf 1417387) (lf 1417387)) (node (lf 14027399365) (lf 1135020364117213262) (lf 14027399365) (lf 14027399365)) (node (lf 811083) (lf 720652908340920332) (lf 811083) (lf 811083))) (node (node (lf 10134659219) (lf 3539303) (lf 846777891324133432) (lf 10134659219)) (node (lf 1369155862660448272) (lf 119857371365406) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1071971074416656582) (lf 1130507969604599822) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16175194289) (lf 7305631307199385174030) (lf 16175194289) (lf 16175194289))) (node (node (lf 50031738707979) (lf 1035914784774340638) (lf 50031738707979) (lf 50031738707979)) (node (lf 93696104730989123407855638) (lf 131953475846196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 1022420480244023328) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 891794096388620308) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1155205) (lf 3277079) (lf 855785088431357978) (lf 1155205)) (node (lf 99517413531813) (lf 16107233392) (lf 99517413531813) (lf 99517413531813)) (node (lf 55530505183301) (lf 125358150811726) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229124) (lf 138001460740158) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 112711552868493) (lf 3260743) (lf 7674638258362913259556) (lf 112711552868493)) (node (lf 90673421238059478307651620) (lf 981897974504865820) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698537163) (lf 1035953265466703956) (lf 14698537163) (lf 14698537163)) (node (lf 1663147) (lf 720652912501719052) (lf 1663147) (lf 1663147))) (node (node (lf 98966046916740) (lf 3539315) (lf 972880879913992252) (lf 98966046916740)) (node (lf 12550840499) (lf 1035914782559600670) (lf 12550840499) (lf 12550840499)) (node (lf 12396716465226405969936) (lf 1022424877485293588) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 811091) (lf 120955809284110) (lf 811091) (lf 811091))) (node (node (lf 10478020867438799962124) (lf 98964972421172) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12416516248) (lf 16107044918) (lf 12416516248) (lf 12416516248)) (node (lf 14564384921) (lf 1022408385884373028) (lf 14564384921) (lf 14564384921)) (node (lf 1711436586065756268) (lf 120956345597974) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 335879) (lf 3227941) (lf 120960775290906) (lf 335879)) (node (lf 15503532199) (lf 1080990361923141639) (lf 15503532199) (lf 15503532199)) (node (lf 56630151028807) (lf 138552827412566) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805189808295) (lf 124809335406672) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 113810124955787) (lf 3424597) (lf 990888686185218086) (lf 113810124955787)) (node (lf 130304812884133) (lf 1035947767908483100) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510062301381) (lf 9298240002412830916708) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177901) (lf 990895281510252556) (lf 16175177901) (lf 16175177901))) (node (node (lf 963857191877664902) (lf 3359103) (lf 1044956072983199812) (lf 963857191877664902)) (node (lf 93091568025198314593222676) (lf 9298239963929923944478) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6107619411) (lf 1130507970141470742) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 6789122476433113088020) (lf 1859795) (lf 1859795))) (node (node (lf 52228882915351) (lf 113258623778870) (lf 52228882915351) (lf 52228882915351)) (node (lf 1126004373065261234) (lf 1035953265466703926) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16980353243) (lf 1022425978204897318) (lf 16980353243) (lf 16980353243)) (node (lf 14093884496544902529118) (lf 7305658333195195957270) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1384581) (lf 3309873) (lf 6936804522011184791584) (lf 1384581)) (node (lf 12416524455) (lf 1026915279751708700) (lf 12416524455) (lf 12416524455)) (node (lf 8486466157489704943750) (lf 139654889193596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608659625) (lf 5903624713299868942348) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10805715087) (lf 3490139) (lf 7010609521500759752752) (lf 10805715087)) (node (lf 11476983951) (lf 918821190502891550) (lf 11476983951) (lf 11476983951)) (node (lf 44535523139655) (lf 1022424876948422668) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974511) (lf 5903633721598635327502) (lf 1974511) (lf 1974511))) (node (node (lf 14563877015) (lf 102263507337244) (lf 14563877015) (lf 14563877015)) (node (lf 9002857885867424759972) (lf 9298122878036193493036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308434414017740820) (lf 124807186710554) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549813) (lf 7231952420594004721684) (lf 16980549813) (lf 16980549813))) (node (node (lf 104464276177038) (lf 927843783054671879) (lf 104464276177038) (lf 104464276177038)) (node (lf 103916399665325) (lf 8412634134196832010298) (lf 103916399665325) (lf 103916399665325)) (node (lf 14832836817) (lf 138003474677808) (lf 14832836817) (lf 14832836817)) (node (lf 3227907) (lf 990895282181341206) (lf 3227907) (lf 3227907)))))))
set_option maxRecDepth 524288 in
private def p37863 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2332489c93312254b5e58792d5882e2eb2969c6f50c994b4610588d71252215a408c941102201c242cc8d9040a22ac42c52cf8a7a4a9e9538070a55301c4954822ea59b24444a48956a59723b441cc94d107124de4aa89370e894b260388811128221ec18f52c7840a32a6654883c91df23bc417c94f105d4b1603880b52572203a961c855041920a643f890710514b060898148a3b71edc8ed520f82fe056240cd20f10314afe2a8808e911b252444652bd8ef224e64a489390e8922164aa8884904325344104ca992822152652cca9194a331a654c5e90be632a295ad2b517ed4aee46992b9929e206295bc1890216023a95ac41317814ace086808ea56310dc2bc52af8bd217b465152ad91b615ea955c07104624aa642e880e902701c440988f0a54f20444a088d490bf250442f52a58206023a951c18b011d32962f68ca4a5430a541f883d0a53f0c9c94ec6ff061d4a6e0b481770b294a668c487730d261efa94bc3d1114a173a94ac26f045d4a4e1a383452491229645288ad12014a463d9841312bd4a3e14a8299045d23a64a488e8a38f1ecc0cb91c6a51b22b4452491d92662472910c7b308264882945c7b3067210441e652898d561a9c28f860b0b514a1e8da8950a50b023419852258c324892941c78f0dea1f7a940c10101c949fe35b875f0bb149f6230864ca483202c920527b85120f0293cc0b30886134a93bc4b509e14616251808ea3071eec8c183e3230a49d61a28347249521164a68844a4e7215c938c81300e1460e3dd86bf055a0abc8c148959282225244cc907113149be2af8594a4db196c344526b8de21f7a492c9250d49254e3dd85d50ec60f92402c80512a549a62978718a4cf0aa436052658f760aa420d87090fde1d5c1f2526381c61492930c7bb0552106c38483dd0eae1fba47bc96111ed49063d885cb0b921a6c92051b18f7613148d8925e8fcb1ebc3f2525f8f760abc1f1495f8f261f8a405c7ad12be258c405880512a223e42e585c90d261cd43df525d8f7610743f745af8f76248a2d4c5af0eaa16a292dc6fd0d81496626084bd0065495e3d787bf24321f863d7878f0dea1f82328c6190ca14956310870308ea1e7c3325253896a48d23e4c6d30ee61f22490c28104f6190247fc80b12421a92404c80911fd49462f687af249e1efc4a8880b11ee257c8d3524f8bda12c437c87af0e621cd43ef91b30b8d49364aa88f8a49713142618032a49312ec25b8032a48f1f7c8d9d1b311f14916334864ea487489c4b252418e761f7a91fc6230c4a00ca91ec7910be61f7a463c933118d48ee365852f095a02cc26852398e2e48de4a98955125924ae8c3892aa46b1bac8fa52338de248c63d787e0a45f187c3be86e10c8148b607182a908320c3a915c2a9061d48a630f86e523e9486690c895ea44f252448d43bb87761a92912c4610ca1488e35288fd12662492910c3390799487e2ab85928fbf1ebc3ef521d8a561c5290dc8f7243325844a852178e0a098a409c929102548562148478870f010c13d822104910df61be874f070d030601f82d70181484e0b681150266081c908c82f241f253c42941a78aca17520d2c1a7001e0692906c12302421d92905c33f07b9482637f80c901821b74903c0a305561b02858c7570ec6169a855d0ab2162124c85250ab892a124485552058082060c04751e38cb612748f1465d8c42197436052038442091c12292018f020e028ffc221048d47f61c0837d0f020a1c34451fb80ae10bc25a8476a3f309f413d82e6a3ef125c24c84f0a3eb1eec15186c0a3e71c0c8f8c4b50d8141a6134826f20d1478e02a91e2a3df015413f808ea3db1c2421051eb84ea0ed28f4c7b9239a030c8f3c29f0dd6479625c86c0a397472c18d51e384c600c423d51e1830e084a8efc057093a023a8eec2d70661476e3dd8420a3b318843db879b0ec9475e1b683b6a3ab473406186eb05cd474e0828212a3a31ca41df808b0d15473e25387270d15473601f80c0a39721e442ec94f10b9007e02a801ea39309ec8e440018022000411786d10465472602a822104c5007e131801f011d22e64a688b88f8f1eb444d85cb079e23dc39b880b12a21f1a44dc7ad1136228c405880912a223fc2e485cb0e6a1a4c3e351c787a61d0c2e651c585460f8a8e1c22d07ea201a8e0c7af0f26105c3f351bfa37e1f1c4a8880b113624d41e686a10e8946fe3488695237b1d141e691bb9272252444f4873823e04fa2e9c7b90ba5201e22187770166185c3198911100e21cc46291b9a3321a8c26951b78e1614a28c7c5650f72463c2ed84c308f146d64b0889aa36720144b151b18ec6176a8c0d1810bb546be2388032a3331b5c8cc51ad83f20be40fb463f8c3e18fa8d5c83d128220928d4c22b062a0afa8d3c7af0df212c43ef873b0b8d46963d78415031a0fbc14a83d0a347066c1ea51a18f7215942e9c4bf0ba5467e3dc918ea33b1dd436a83f70f81466e4b1889d92aa22728ccc0b30589465e251868aa32b1ebc47b88f9101620144a889630f7e1a3c3ef51938cce1e9a8c8c821129a23428c7c4bf124715942ed43bb92aa248a1dcc3bb01120ee28c6c7690da61f028c5c34504c546263d885590b8d461e4b0895ea30b17643b183e2a30717648c0c56b0ada00ca8bfc42f08fd1a16041808906611a0e341808d0d09) (ReplayFast.packedGroup 6 0x52c995c83910054ca63be863ea64f150425a851ea64b18b4991c57911c62452990c6d30f7d4c7e90d87c2a61b1da436992c124361efa971c4bf0bbe176296cd28707a14b4e46788fca583157c25785c6a543116c32652998bba176294bc28b0d0d4a5625885c6a51f15e446f88faa4fb203c43f8320a42716a42d3856902b148262b285d8a407110c31651e985161a2a290c6b30a414776214847aa3af16d43d25189895e46228eac7b3252d47163dd91c4a37f1eb48df51c7895e471a8e8c7ad2531469e0d49212a34700fc90451818f7246028c7c04324053a9601f91e892c300fc8ea495f8f2a49f24aac28923a1253e02b918e900f1b5c403494d8bda469a4a4c7b32345251e30c930c92831eec96c493f836e3a9249ec04b258124ee30c92d2926b1ebc971493380764a3a498c7b3254124a601d9294924f05f41db49258f5e257a48bc28523ad243e08391dc87a31ecc1e8462d8c2e18b2099c0390265193630c864c846300ec1184233807608ca117c03b045d111e01e8446888b00f42224449807a112205cc037017102d601b80b4816f00dc05b40bb806e02ea0a5c04b029505260258148829f012c0a7414d809605320a3c04b028d04de01c8136819f012406740d38092034a068c04901a1035e02480d681ab012406a4257809a095a12cc04d04b109560268254889700f42254235807608d212dc04d04b504d601c813488cb013c2324467809e119a231c04f08c511ae027846a88d3013c23447e38f5e1f8a327c6190c9d21264aa884891bb255446e490b92aa243a40ac961102923964b0891691af2584472488b92c2222a45ac929116921ae494886a90c324a4430481d9252207243ec92910f9209e4948826917f24a446b48bd925222fa3ffc9410ffd22ce4a088b290d32504434483d928220f2418c941106122b64a088bc911f22b4447484f915a213a475c90b11d5238e48588e29193242c464484d92162132488c933124924264998930920f25244a348879292221a46fc94911bd23d64a48910915722ac48448b7915622da46cc8ab11e9230e45588d8916322ac461433d920e0cf243fc90710fd21b6483886c90c7241c43147fd929e1ff2440c94f1161211e4a788468ff725343fd4865929a21923a2c93f0e8921c649e8744902f24ec3a24815926a1d12352c9270d490cf6440833c853b21c414e4071902e01c2407c81500e12036407807090072034038401b9006006a400c80100351ffe3ff801a8ffb1ff400d531d88861b3c3bb84d301560bb41158632a48b1bbc30c924491f317c420a819b079e1d0c3d783d10d461cf434e87e712c6255447c85ce879b1ecc1e643d58f660f521e7c7b3079d0f4e3d983d28f7f1eb43df47c58f5a1f128c6c7ad23191f9e3d787e68b971ec42e545cf8f62173a2e3c7b10b8d17263d885c88b9b1ec42e6462f8c2e18ba318c6170c6118ce30b8632a3871b5c8e1530980ae4c22289c0570a254c1e0289306a5f7188c97d520f80a6483a940c0512501246e310891aa5ef150c97b52ed8dba4bb294fc29f253d485e02a92168183041c06049218c3e248290ac057242948b6385922ca47b1be491e49238f72248a0d3c7b9034d482e3dd920aa3ff09ec8ff51e38502478a8e7c28d239d098e02a826288f7015c23d447f80ae11fa23cc05708f111de02b847688fb015c23e517f80ae45fa3f7c7b70fdd091e0218246a31701548c545d78f72175a2eac7b90ba90f963dd83e48bb71ee42ed45d98f721762063c03f018d030e01f80c28453189411444358c4610d209fc041027d04ee020813a8ccb18843324873808221ca0adc05302b50576029815c82c3014c0b0415f80a6057a072c05101c9031601f80c4819300fc064413d808204f20acc05302b1050602081408c83187c32046458c3e1912331c6210cc519863108660848b010c122424d80860932124c0430491092e021824a88a701142294451808a114222bc04508ad1156022845488b3011422c43dd8f760f721efc7bb07bd0f863dd83e087c71eec1f1519d8f5a4672321c61f0c85191e30f86468faf1ed43eb530b80a24c2a981c7ad260500960218024a5bb1b7c96e527f8f7249fa3fdc7fb00354c6e05386c0a63301c4099882f101d10c623d862308621d92989c76502524c4a68ecd5b1a3a367c7128e1f039e140c2c68b34a62f1ae415782ad0eca4c562b3856900654c4e35c86b7015248fa988d0dd21ea0e4c7f344c7805e009c263530f8866131c013856ea61b1bd4327530b8206145498345138a264c262178478a60f029c072530580a2015418653038f621ecc60e53018da208b415f52ff80ae16a286bd17d21ae18a48ae52fd8982037c05452fb8936128421a52f9835206d475552f78dfa4bd625a8524804b01dc01282489f3f3e8c77d85031f3d3bde7868e75035e3bda979d02b1faa076c7914ee79f32414c0d78ee6a5e3461c48652ef8ee21b343e0c7ad0f8121d64998874a5db00fc022854b09f54bae2589188a5d306bc6b952e7a03e3d740d78eb0a5cb1bf42a385268f871eb43e142c985921b02971c55f0bd21722467c933119d4b862f487dea5bf3a9475a81af20453a960d481b51d4916662cc8764a5bb00fc0218327053e0ba28ddd1bb0e894b6e1338deaa5b30bcc17c83e4931b04c44c6491b8df6198a466c91b1292)) (q (ReplayFast.packedGroup 6 0x15cc3d454e58f3e1982a71c7a30af14de69bc84510852169aa70c91311f9245626988c991922452a6fc3351029537614a83cca9b705f4a6cc28d077d24ae37887870ce224ac91852778a8249da9a1c96712ca244c483862f0f4e08ac9a154d78eae0dfaa66d4cd12cd242e485892ca8b351644b254d58ce218bca6887a6a9a719c431654d192162512a67d187246153364848716a9971dd41f687c0a7771b949dd492b92561c52a44d48908a15326016802702a6510aa63d20d2961506e23d847723f6506aa62c127024a1d92a61c09f01fa4734061946d298312d43859492a97f22c441554bd81de02dc40d88ad0a06118aa5dc2a704c21c1418554b98aee52de089813689f713ec35584f289df13bc26e86c090b303e442c8536a96b0d1415683e2a96704cc1da8899106952462418425026a524422254b1830204eaa57c64b04ad52b6372864090df192c12b8469116221ba8f8c45508a21b8c8f854ab806e03d440146358946145436084e18c6a138422954a98ca6147423c54a78cae167423d54a581e200dc0258113101a20bca5054a38d5a1afc27b54a1836a04d2a4fc115035204d2a4ec7810c8d526e4588842a93315dc21284448a4f020c06145218a42149a42dc04f0096403a339c7010fdd19be026803b042e19bc12b886510b6200c3398230a92f051c00a8254a5eb1c1c97a54958d4e1acc27b54938dd64f8aa48c8b7106d4aae0c389168cdf00ec3378669255548e63639238a91f1224408548d8d561afc17344e98dd21dfc3eb44d789ae13a4360548b82e2044c2c6814aa913150423b548784460922a42c287005a48341bd94838c760922a40c63d0d1951fe099800f016951f62cf815ca8f718f422a547989be1142a3bc115035e04d2a3ac4790cfa154a12cc393042e0962a39c6e50d820b3c320547190c62102069c09301a551be31c8454a8db027c07e80e4a8d71ce43a09469a462466c1e65467814204240615465897e176a8d7d3152886169c0ab91aea8c70a0c1245239a4721efaa30c2170466096431386490d1146160229184802f49c4038883f1162052c00b8462a8bf038c210545d8aca16aaa2dc57911ba2512a2cc9070f4d515e2f4938aa8ab1a3c9185453902a250aa28c339237d3db604c80d0950f15dc543453b807200f401d8f6c8a6b14d4034853aa89f1bf4292544d8922398aa25c183070951266b2858b1cc1511e045808d077d50f6042943ca88b05f41df48ab8bfa22ac4215443a62a16aaa20c78f0fc2490c49d543f8eae1d8c2d5543d81060efaa1dc08b077d477624b91dca873241c4b25437842e08baa1ac2d5048d50ce6a683571ba950c61f78a84a85f50bc1f483eb14f950be5b283f515292df636686d516f950b61fc8a7ca85704fc1519422a85306140a0542785460f82a12c74f07c5508e1a383e2a8430414064541f82f6057aa0ec82f1075506e38186c0a83303f4064541783b63c72a0ac13106b5504e1399270a8231da43e1540f87f64cc2a06c557278d4cc63b99330a8171b3c3195409903a20caa03c2a907c9501625784d2a80704c42bf54018f0e1f8a9ffc96927e54aee95d80b8a7fb0cd41cf53f192022024946896927e14fee041813aa7f31c0c3cf84750cc14fde254868ca7eb08b43bc862ea7e7105c49253f1882a1f943f1869d0e7a0f529f7c61712714fb63b987c2a7d71e2449c53e98d2a1f029f3c29f05d54f9614f830ea7c70a7c3604b858d9a1b545c253e18ab217229efc70908361fba319c4430c654f761218384a7b7496436053d98f7e48643f153d7a62e0f8a9eac79f0ec94f4e2a084b526f71c0c9bd53d1886e4f3e37193cd8f0218fa9e5c69f0b8d4f2604f8032a69f1dd49a74aed831e2bb29e3c145278b16d42ca53c38b6a15e29e0c6d326654efe0bc8158a77b0cfc1f153bb848619029dcc33f07bd202e40587e2a76f0fe43ba87c2a76b20544a85273a4e6080a9d9c81110494ec60a2926ea75f1afc175489b91360f3a9d6c17f02bd4eae3338640a753061c1df53a7831a0f3a9d2c33f07014e8e3ce87eea7430b7c360539f82f605629a5c55726954e7612186e50c8d4e6e3718454a7331a4c3df5397866e0f4a9cac70b0d814e4e2ab8578a7230a8c1ee538f867e1d921a7c8df120e24e42bd834f0f514a9e2498279254e14e29c6c80912d21f8a9c5c7870ed24dda9c4c963270f20143df53858d9a1dc43df53838546482a9c0c0a123994dfe11c82e6a6fb15649b7529989724a629bdc4750a3d4de62168450a6ef46542e386930d361efc90c87dea6eb1dec49c536f8ee647448ca85c712c64dba9b9c8ad11a94dc68c385c726df1a6c3ef536d8cce116c330536b8cce4da62d987a4a6cf48643e053658e0a19829b1c22304894d86471895aa6bf10a423b535d8f824a1c1e7535b918e23829acc7010f36126c2548660a6af1c043cd86650cc20a0434652518d9a49429aac36502794d4e92685c6a6a3116c28f534f87f21f029a6c445116e01c29a5c5b50b254d264af87a5268f23944a1444f8dc6113c31f534585520c4a9a1c3a706fd4ca63709328a51f110c9475341900a251299fc17d02b14cf63b5866b0f4d4cee146868aa673203c4368254a66f23a447d53358cd6480e3679202a51f4a3c8c45333a4361f02998c6d50f814746926880523a14cbe370863ea65b) (q (ReplayFast.packedGroup 6 0x187c3118a8705d5566e0bc811f027555b62d686e90e9655643eb87f70c1255b46d85591836635caab9c41f0fdd55b630486210c3e1a0c6e2d56d1b3934ce6e28d3d06a234ca6e2c35306aa3712ab6c7a31b79558e044823f028150ee1a995908b5b16b4310861f051a50ec344547f89ce030aa25c3b928960efaa19c27304da36fa954c03d00763722855c493091e3912696c2172551347668e81b7035a34ba68ecd3d035235fa65bc61f0c4255b22d6c6e90e9655643eb86090fee16b25d3c0f101f2340a55ac82f28fd206655a866b156516b6374874b2ab21f5c35c88191a3a0b9c17682890b5a060c1df4a8789d6115a2d6c7610c3e188c3a583852b320f040c5817d0b5a13ac22945ad8ea61d7c2d6861f174e2a1c6a08d4d1a5a34fc6a28d330b1a18a4667866d19992a1e3af874b0ea616b43b08385150e38c470f8d5b1c3a38942c68577196d2a1e0db8aeb1c9a39aca198a86974f1d7c3a587530b5a1d841c28d9f1a6236a46cb8d532ac636c42c68357174d3476374874b2ab21f5c302955306e608ac1d395590c3e188468e82d5215656a45758aa3154a2a9c3b586c50f1253cc99e50ab9b3e36f46988cef03762baa68ec6e90d725564175955306e620643a587d70c3e188c2f1860108ae3474ac74021804201cc0614d1daaa60dccacd81752b4a03e43a9875f0b4e42ac35786b70a3e0d2c14286210c4a0efc131808302fa375c0619573013e07dc68e8cb12b5e06dc08a8aeb1b2932c635786b70a3e32c46a555af807249c44198133026e15dcad0558f8ea61d7c2d386af0d6e147c6988dad1b5236c4ab1958f1b712066374874b2ab21f5c35c8605103256bc17395b186e6554aad7c6e92ab21d2c3eb8605103256b60c195ab85120efaad1d5810275346602680491a31206631086231032511c23c51f9a3f2098a40cc6e90e9655643eb86af0d6e0ac4ad185e30c02149408080e105f2030c40c8d9f1b7a33bc6b981b315d52066acd817510322bacad4c93f1a7a06e467348199a9a39046868d95127e072c40c55a7870a0ee2ad1c6e90e9655643eb86b92b460baa855d0ab2b4a124c2488e6a9baf375c70182691bd5375e13b826d1bad56967108e631a8606dc57555a38d5e1adc29280fd013e178c0614d37a992023a658c6211a9a350c69b8d350e263504280864b196156866d281a91b09567e6d681a91b11206607880951031567604280830781566e7358d451b1606a45755599811602341e04ccf8c3e18846658671199d24ae362892aaab3556420283b8ab1f14042c48c9caab35564307958eab2f05ec0f88212ab1f563c3e987f71cce188430f86830f4639c2645c18102813226645866b191156560a492cba59616eaaa4c5892a915566aac958f8fa63852ab4c66d0ce22b92aacc4050562563c13c95952b2e05cc3d187f715d61f4caac82dd05ae55a46998d371a8a00ec3058d4309261c4c51e9570aad3560c6e78dfd0c160d54ab48e5eab2f1f4c6da4bab8cd62eaaacac4052b1e1f4ca149582ab272a6454e8443154556465ca8b9b08862e42ac7d5890fa639c2ac6c821019d206605a88190409562e1d58a8eab13187c31087f70d05561e242880cab0b127c4bd55538c3e1894aa955839c2a1e8c7335581804e030aabfc51708f155f63148da495d71884575957b8cda2a92abcc167029155de45a883eaaeb062c1e05573809e012c6b1557181ee49f265bc61f0c4232dc3358cb4aadf1d4c3af85aaaadb2a943358aa295d7187c3108aeb0cd62b9aab5c6210c4a098aab4c713173d559e35185ccaacb187c312828704914c9636784432649558e6d285771b6125ee30f862308a925de4bb897b011d558626f849f08a5557e1c98d52959f37546a683551c352b360c181408cd3187c3108ad1159e19a4566555d92c622741e7555b9b6a556668381ab1b19555e131830aaaab2044a995553850a0922734ce551cd216346b6555192024a341e7554f881e1fbaaa6c77d0fad552e378878724614eee3c093baa4db12749364813902616eaaa4c4910a02118c9b98536aa8f203c44c91eaaa8b1a9c356830e844b08941a45543870e54acaa0c6e50c7d51f60bf947caa7f05fca9ec59f2a77126c2e0526d850249b2a9cc42908a923c645a88f0aa6f197c13145a38b4616943b25535905e04caa99c855041554c63138454aa5f09fc131552d823e05e40ae552b84420912a94c1072399549e1248387050e198aa92c345055a0f72a91c647050e18faa90c6eb05d9534e3b594d2aa3f014c02881feaa3749d4a8d551d897217742eb551b855e0f9293ac76324e90abe35f82ad055e4602a8cc18707814dbe2ac85ed26dd545e3c99230a783250c3d452c1901225a491e4fd3a7824b024afc61912bd3ef62da8fd3039a3ef2a8ad21b0b99544e3df921b25295446383925caa1f4a8428f550d8f7e542e9a087a48cdf09cc337550988b614ac28f53498de618643369348aa0f05f40af550591ca2542a81c95912121c5293ad2750bb554062b285a6a9ff11d43cf85a6a5c31e4497052c390224b0aa7ec6e505d553ee2d786bf07c953e633887a4a3e718848f9496ba51a25ac91854f78972248aa7ac4bf0a3d53cea68862ea9e303cc18d80b5257221e2a77d4d10f4953b63d293470c9953ae4428944a9d348c434e83cca9cf221c483893906b6) (ReplayFast.packedGroup 6 0x5936b238ecaac97062cb22c4a90b8114e629c9644ac93008c00e849f2565591e26495d9820a030a29cc11f1eea40dc132802d005e09ac138827921ba42f488682630cb6440ca3d91010a7205fc0bd910720ee06a48c796468a7309e48868265005a09ac86e82630cb6440c0178271217a37c46fa8659298a5764a3d9101084a0d2c324811f1eea01bc03581110a72441c2bb8137105a22e4233918f8b12442a29cc02f04e242f413c910d1be237d4132802d04d643741318659298a51ec880863b074e047c092918f0562196c8818f75206e12a42e085392c9206a483b56498b06591cb22d64521e9591e08f8f7500de01ac1328111005a37c46fa826b04e209e486e90bd221a098c32d86590c92440ca6284252bb2119c1a59535aa6a22ea29cc023003a023c34692bb01fe04343868ecb1e5244142818538ac8b05f413283beac4358847945643820a4732b20c0e51e5158fe26484cb2c7b030c765563b824e00b4a628363290558e613190dcac6f072481b56358aee58ce2289100ac6310a424b8450ac5f03d426580b6ac5b025405b562b8f3a5792b14c48508c5589e0b381c7258e0522b12c8991081588e04980e901a1588618190feac3f126c23b561d90a60832b0dcdf11bea07140e79619a9863ca2b0bc09f2c2d2abe24584cb036a2ac442c85e7155d585e07e80c2ac2b047c0fa815aac271064a365611850e477a4d5c1cd206d26a64d589a9011d583e14683c0ac1b004c05b560b84d6099c87a83732179523e027948eac130074011808eac0f088c1a44375a41a04ea1b1c37506c61d92b02c4850a0214da55ad2b91569580e02581c724e558062758450a69b013c212934cabff0d8c12455fd851a1a22afdc1d32af157e63818662a93f05b4a4f55f78c7a114aa3dc4a328f554ae13d952aabeb140c06855f383b6033aaf8c1db1ed957be044815e87fb00e41fe55ed807205c424883fcabd707bca6155e9884a192c2324a7b8126132c05c4a7394da29cc2f68a7aabcf03f48e652bb807e04140474539891603bc2658093257614e228ac5150a321b02af2c7070fdd13a620284e8885b10b422b42fd8a36147436042f385e60bf436055e38902021c45794990992030aaf0c58d0291577e08a83550265577615b80b89ab70224045865b0d150b1e1358d5a857b0af434a82c6abb7127432d9308a903128ca4055d98c760e1aaebc04d2bab203cae9c8990769504e01d816b00961254a0955d182ce04640e392c7028d573e09a88ef91de16eaae6c27107220ed2ae5c1850275572613382170465571e14682850c81571645e9271000e118aae1c0f72aa948461029211026957061bb83c0ab7f00f42469270ab77127ca3c4e7d8132033a49fc93f1cfa06b474255b9ab7e06e40d68ceaab6f0b9c1768107018556ce71881ad1b2956266998a84a5af4b5c5fc8bc308222ca296bd2d70826381e20a8afc9a6734cc6e18e0706ae34eaab6c0eb1a4555663898dac8cd315dc3345433ab36354a96dcd3102e236c265fc66d197d42ae26580f50175380e0b28113028d356e1c783b4996f19b463648b38c4219c43358c990886330a454d0ab1c9a122c73148a7a8664b6c6ea4015802a08ba318c357286d16b63948682884f05d40b68d4487fb49c4419813484071ba4aac86b905621ef42d6956d2b12109c1fe82e7115218c44538cb71c06365413a80f7040635c4459834b06a621cc6a6420382e6188408c81c70406214441c8147072647246f548a98dd25564311861f0e961f5c22a82b11a3a56dcacd8d5b035a18144544d5b9b2a36146a78d7b091e012cad987130c0a3622454ce311be2356c71090ab0e26012cad943fdab761d84aac874b2b1255b42d682d506fe0ff468e95b72b7250a471887a31c490ff63b095590b5a1d2cadd82d506fe562431883fd065a2bac4548e30ab775624ab685ad0dd2556435c82eb2b821fdcadd55c1ab7256fe6bf81ab19f556ee37495590d720bb417582832b1216b457583fd1c355696021803f05d9109e240808b010e5624ab685ad0dd21d2caac87d70d720ac42138d1d2b6e05ccadd82eb2b4a56fc0d68d951af6361413c80f7007a568c273959b1b1257046a755bf82e61204043808100f238c46f88e1d04f203dc01e95bf018648fc273811f1c42356cae0c713009649f2adfc08b2b7b009c09d55bbaab255b42138d1d011656242d6874b0ec256e46bf81ab19f60b541bf8140ab7356dc68e87610e9606e40d68ceb1b2a0b541bf94290f46362aadbce07035a35f2213c08d2b1216b4213863107fb5564ac4956d0b5a0ac43de8cb70c3e18947188d9507fa0924454cdd506a22a121fece310ec2187c312874b06960dfc1fe94351152343440e80f12b6b025405a44278d725564240808d2b1255b42d686e90c3e189415887bd05ce08ac124834b0c62109c5758e311c0609d407b88b387fa22a443e831a884f1ef43f88427114f32dc71844278ec21ae41f186150c3e18843a58cb7084e3652318ccb71c35109e1a583fd15462a545528aab114e1e243b587b3078e0f243f088b312ce25949a18913120e24e436786310f4a15c42138444ab6756cc13a8df1035a35eaad9c1732b6a06b46f895b31c3956d60b98d7b1b0a56ce01e9570a8c7187c3129462aadb55b4374874b2ab218043eb55af8c3e188c54355a58d72)))) (q (q (ReplayFast.packedGroup 6 0x17fc884443d86c63f9c01784812a6e440c1d89101091a122c883910502fe167cb04854908ed0d8e7ba806302220074017814302ca5834881849d076244041b1848d0916441c882910b0c7641dc21e91df031652a4420886d115e3ca428b84790c92196c86e931104b522be0b2848d220e0074088848b220a442c24e863b20ee10f48ef94a9107e209c03488af09fa57c481b48af803a477c24e802f115d10f60e9848b220a01a40b2810302123ca476581b5012610f44298204887b06d403492b9105e02dc21e94a08c770624086960886c7583488183b1220212747ba8165009600e40318023005a00bc31d94a72836020c0738803102220e440d836328ea41dc95d810d01fe3b2c8828f2914f60ac41228247068648021b1c027004600740168df11bea592c98a83630779506e0b2804b0072018c00e802f23be52a441f941b24e152a60c49077031651d6088910b0286074cafd81470b06478c988541b831241dc24e80f901d644147948517115f16fc23b463bac1a440c1d89101093a3dd401691070aee5974313863b048a51d487a94a90c6e189c2bb849d02ca0444013802f1be237d4b39844b115e22dc41c883729724f9c16780c32836160c1d5814aace7009c26480c31d96132c8848605220952a62bb8165009600e403181110046039c401807124e20ff441c88b71066112ca5c966f20ee06d4765961b0756051aa3ac02d048a189c24e8165009600e40318111004651d403883fd116e112c26494a92cde59c6b349076acdf020c95d810d1d96132c8825669835240daa54c16500c6009c00e91df0186061c76594a520ed51d624e801d005e37c46fa80e723be061c83b80f101f203ac76591051e520b3c28b94a909ae51d231dd65d0c76189c7ba960d22060ec4880857702ca012c01c8063004e00741a58343048652e41c08833116a49c422580e70992477c06281871d9603c483b565dac1a440c1d89101093a3dd40b2804b028600e40318111005a09241a58343297220b4419883924e259748fe865b262259940a5565d803a039c8ef802d049212740178df11bea061c83b868901f203ac32b91051e520d8c28b856908ed58367ba802f2a6e583488380cd0751112607a9104819b16340b2804b0072018c0888027005a10942bb962129720d2c1248627089222bc44088b91072033440656218b1a012c0318111004e20b441988b9107249c4066c4632bc2039c27e80cd2ba30714b2055778286008c00e80e7011e062c0c490f5262241dc1c880eb2c4154de24183b1220114e62c8910a876300bca3d43a9a8f64402037c1650096018c01384a70946441488094ab2bc63b2a031c02d04ca01bc29c8fe72a6e43d41388279217a4434031849d0952128c8819107220255dc7ba965d06960ea41248627076155dea9b90f504f2443413890bd04d64374132802d1be237d4abb4063aa6e43d413c910d04e242f413590dd04ca00b46f88df500c655de32c948480c754dc87a826b21ba0994016806304c546ae8d58146876315dc212948b2aee1122031c02f2a6e43d413890bd04f24434a3d91011eea09ac86e85391fce196c8818063220e0ec4b2e4063805e54dc87a8271217a09e4886947b220209ac86e865b22061094b3486491eea14e47f3806700c659bc2e0818920ee40dc0d481c72ba20ea48d3566faa6e43d413c910d04e242f40168265049218dc12285391fce01bc03581110046160c233829f11620bac42190370292071c83b966d83124aeab34c02f2a6e43d413890bd04f24434a3d91011eea09ac86e85391fce0d2c1a191fd0cb6440cb2e91072c1b1804884560b859e13bc06146558caa1bfc34555378a723f9c132802f2a6e440c1dc834b06865834b058f752cda0e14a3d9668acdb582c7ba960d07720d2ca9b91030a723f9c132802f0f025954b34d1012cba59bab05d60d07720d0c132802d1be237d409183772c161d9486e86598cb2098ab2ec58d00de01aca5c857711dd58361dc9537220614e47f38265005a00bc886966904e609b485e90dd06e6098c7ba879f2c1a091cb2e91072ce61b7c375966d2ce159ce29c8fe72a6e440c1dc834b005a443413990bd04ca09b486e921706e63dd4b0682472cba441c14f82eb275241dcb0d85391fce01ac088802f1be237d4af0883b221220bc27794b92ce3115c880560d805a54dcb348265221a09b486e82630f3e0ee429c8273217a0dcc7ba874722063f9cb0691010c7e1b64b36966facb6441ab36c58d0aee19ec65c560da21a09cc85e83b9048609941df802d2a6e0994886826d21ba098c32483b90a7209cc85e83731eea0d2c8818fe700de01ac0338111005e022c041818b030e1144883907709921634b358ecb036a04cc416883311722074b068466acd7009c8e648f191e216eab34c265221a09b486e8263242e1982b31d10909d63b2ab2fc65b04c554de132965f2a6e3dd49d4966320ed599e7f396658b16442aa9bc265005a37c46fa8183241a0ef4b05953721b9598eb2e91070a723f9c03580672cc2214441c9662acbf597c1dc56638a723f9c088910b0b1657eab30c20d041606d4b0d8ecaacbf1d343a38df11bea0d8c3c090bd04ce09cc86e926d22195976132965b83160efab2ccca90415595e0d7962cacab128c22a5653893a11eab28c1af1d960414b27c4eb0185) (ReplayFast.packedGroup 6 0xb46f88df50c4e18a485e8249048e0d2c09981b51d964424a61960b1e52140c90b95e921b918e6031806f221a0bbc7ba8039290641dc07c948f10aa021c31c96611fcd18e6a41907705de3dd41d8820c88bb3b2c49e8f29038a530a1b1c4c908a10bbe7ba816d02e2524483b406f9eea008c177806f02da05c483b95d1220d01be17788af00de0d8c85e8f750072018c011801d0c72441c25495d120ee117404785c101ce03f408485831e524414b1b92c7127a3f9c2cf90372206026424293b32be9117601195d120ee12a4457803900c604440bf818b1fce43d41aa8133105a20cc41a882110722194430889928ea573488190ff0c762164abb927106063ca4b1b80d508ba24f242cc111026620b441c90772c36051a31dd0dd2622518231cc2ef00de3dd40318111005e153409a882d1066219445a863b099218e4880848d2932112c22291030c4e006424e926d0d12437432482568cab05ec0c393108c773dd403788af05de00bc2a6958100c6044407381092bda441231cc111005e153409a883711b222bc031802309c64414af6849101ce03e42dd918520ee05ecb33454d8aee440488484a32c010bbe7ba806f115e3b2c42c86550c76441c0b88d37022204d4419874700c600bc2a68a7b05de0ff4af695bf090e441488091030c7211dc346854308a50bbeb04910702e203c407a80e920ee4414794817b030e586417791029a6f018c0888481094e11241fe4a7b9d9621640378f750caa18ec88387470046007469b854d822205c409a8833115e018c01780e72bda56fc88291010c721a342a684528c7722bc03181110046007401784a928de440453d8fe702ca04d44168839294a023c2e080e70b060ff424591050c76442cafd9076a94b05940318189295241dc8818483294929ee25488af00c60444011801d02fe023c0738a7b07fa120ca9f910294f740dc04a801d0952008c0bf808f00da05b40b7907721ea18ecb3780ff2c96441479485830b3e440c21294bc8cab3dd46f88df50caa05940b8816f1fce441c87a8a7b29891956765885900de3dd40888023003a00bc09a960d01ce03c407a80e920ee441479484a70c76023c883817b030e0bbc88185170cae5862177cfe7094e20b441c80390222009c0178df11bea5784a4582ef038a4c4421280e50caa0bfcb19c63522015866011801d005e145ca648476ac1b3b2c42c806f02223dd44578063005e0ff4240960d099258642469632ac333dd40378ecb10b2583426488af0222018c1fe8481026a20b441c802f220e58cc2408111005e37c46fa84830916440c88294a70c76531483b910b1fce51d4afd85832c9510fe26484810c4e10fc2299100ac1b044409a8833103a583232bc65708f12166457806f1eea00e4031802f10b2441c0b885772202442425184510992137c88280f50922203495c960d816e025481b485980de0d8c85e8f7510b24422a3cd4c50b42170242cc4a9005e37c46fa94791fce05fc81b85c10c0654fc2d085ff20ee440ca62910b220a05b4a378501039a121488084cb10b151e60b280390222180c83b80f128f204cc1a5835521ea062cb075479809612a40318111005e20b4419883924e25834a5491030906121488094792209583630190770b82160cafd910a80df3dd403796712c1a3b2c0d79036ac1b009c0118105018657448838577220213ac88455d1895259b2a8cc10909ce519c4b0541b8aee58d4275910080df3dd40379670815f160cabc406f9eea01bc1d88fe706c642f488480af2c12506c3019106a837043488280e702ca012c01c8063022212449388833026e10f61a583552a3243d2057cf7506c601bc1d88fe7087a3b2c8848165009642f401c8063022200b40c48187220e43d41aa813710662184057822f286e006486e82ef2cbe440a177c4872c4102be03180af24e21244303910485cb0b9435682ee887b009c08291cd053e25821d8c023206e06a40d790771d9605ec95d406f810e120424e84a70952128c8819105220e44040b8806f1fce0ea4b38406f8952441c0b884a3220212748818425094e441424080870222009c2c6806f117220e4b1495e109fa140cae843a98072018c0138df11bea40dc0d78ecb2bd6030c79484c92c310d8e7ba803900c6009c0118df11bea0d8c7f39037087a0ea483b817b283658341d881af1d96442495d81052bd6030c2739651093a3ca426491052202440cb0cc0ef26995836017947b2a6f4404a50c5772923441ca41c60322110ec67ba83631fce506c45783a920ee05ec21e80630222009c011801d07620ff488080e7011e477c2539103220a524407a84c92c79506e6f88df502e205bc88390f52c7629ee2d0964a915f00b4a0d43a9805e0ea47ba83631fce40dc0d4816d087a018c0888023003a00b46f88df5115e29ec88284a7011e05fc0a891070aee506c1fe80f101d65864765541b809e0134881965f21b929ee1b18fe7206e3dd407c9211220e05fc2548a7aa42303e40d4816d02224842457cf75206e06a40b6843d0222021c04180e7115e441453d9107242315dc900d21123fb07348854a7b9eea05b41b18fe71be237d421e81251eea00e4031802d2a7e170488185830b42013ca62963b2216200ca4191fd0a0222e43248468915f039c81b81a902da018c08881031e5201241fe8577220e)) (q (ReplayFast.packedGroup 6 0x74017804f0092440c7948517020611dc0a9808e887b0334037910d0176441c24a82ef1eea018c08891010aee262c1fe41519eea004c81b907703520334037910d0176441c24a82ef00c604440138023003a042421e91010aee0ff4027804922063ca424c8517011e0544072443d821252a2066c0130176441c7ba802f019a15dc8809109087a41dc07c80f1220a3b2c24f941a887b039c013817b2c92593c22440cd81ce004c037910d0176441c011801d087a004c22e80cd2206004c81b806f221a02ec883849505de3dd4013802d093e440421285351d96578c45c88af294a119a457c0bb220e033441bd18f220514d607380f101d251dc83b8f29105a07bc07288b909fa463c231445d9be237d488280f901ea03bc83b8ecb2bd63ca2066c0e7002602ec8838f75004e00bc22580cd02a6055cb04849908da441407288ae889715dc8809109092e58c4a0d84df0893112476540cd802640dc1778f75022237c46fa80cd026a527ca3b83b120ee3b2caf5849913550336073801300de443405d9107004600740669101092e10f6047817d14f5033681b80bb220e3dd401780cd20ee484407591051e520d8e24c851708ed033641988b5117e004c073806f221a02ec8838495004e05ecb048499220a03d40778ecb1e52591c0f7946d089613f43388534802701bc88680bb220e0bbc7ba81111fce033400991010aee599409a883711b212542dd4013819a3f9c037910d0176441c1778f750222599421e9077002604d4416883906c624f2009c49529165994025801308b9522e025803900c6127c8828d3781f24b0a009d109092a00e4031802f2c6a506c26484df1d96441407894ab291e22e440d88d5016e14fc009866d08cd11768848495009600e40318111005e440c24b941b1d9603c43d1927121ea20cc099834b077110f6013843d1d960414a3a443d88ba440c24b80cd1fce012c037910d0176441c24a82ef1eea00e40318111005e1e8c87a81872c12039c07f880d07fa3ca495c843c8cab137c884445d819a3f9c025806f221a02ec883849505de3dd40318111004e00bc22e8655291620ec41c882f026a4424b278ecb2956441424f84df2c6919567ba806f221a0bbc05d91071fce012c066845d092a00e4031802d294a34dc76586551e5252a4882850301de11a44588070a953009ca304655805a01bc88694a5019a3f9c05d9107092a0bbc7ba8111295243749888655073643fc1db81f3069651b409984fd105a22e423454a99fce0c0c87f8391275243d269bc02d00de4434a5280cd1fce02ec88382ef1eea52a469b80f501d2441479496490606061c87f839121e934de025845d092a00e40318027100622e441c8469127a13f40e28d372c8152a60668fe7009601bc88680bb220e12541778f750072018c08893110caa59241db9105069603d498c54a58c92192cb1c4d3783d2442a22ec4950072018c088802f010e039c08280ff291e0ff47658f29103610f6b1a809301a7132405b40cd9fce01bc88680bb220e0bbc7ba803900c61174881858d2cd241dc06691011a6e039c08280ff021a523c7658f29220a209428180d2819b02ec883806f221a12541778f75007210940669621217a10f4a5c4d379a6e526688286072211518627180c29a6f01bc88680bb220e0bbc7ba8d3728c1520e7659475ac9e442269bc06f221a02ec69b9106a8c3012c24a8063004e4424b278ecb295620e449e8859838a084a22ecfe700de443405d9107092a0bbc7ba806310b2126424b9105220215dcb32845ca58f112c1a586270c52092485e445d809600e46f88df50b76204c47680f501de20e422e48599fce012c037910d0176441c24a82ef1eea00e40318023003a21642c1966920ee442c963883f24e2039c69b808ea58f0bbc7ba9461127921667f392c710b2442ca30c1df206d4b1e0178477009601bc88680bb220e12541778f750072018c0138023003a20fc93880e7011e4b1c88285171e5203a476580c32767139c88452c781f241dc69bc18714f71e8c87a49aba20a22be0778f2890b33f9c05d910705de044406dd665029102ee177806f221a3dd401c8063022200bc6f88df5290641dc05d91030936182c88280f90926036c1d881b51fce3b2c025961b1006208441c81490b0611dc27e80d51e52038ca6140db80de443430591050926520c83b80f90176440c24d82ef1eea00e4031802f115e11dc27e88591fce05fc81b960901b63ca4024963712eb4ecc7b648598072018c88580f910b122be07c859f1fce216488540dba0ee03e47ba803900c6036c88589ab12ea49ca42cc04b03a649ca31dc507221502ee05d860b220918e6084947e86c7074c88540bb8176018c037910d05de3dd401c948320ee03e4a478855038a40dc0d482048177013c031806f221a12241778f750072520c83b80f924e220cca47881b10aa00bc31c808b010605fc0c58fe721ea18ec880885906c602ea42cc1b51d96580488440bba90641dc07c82ef1eea0444016813306960d5485e8245056202ec765961b040918ee7ba8039009e01bc886848900c60bbc07c880d1102009c31d46399eea00e4027806f221a122403182ef290641dc07c880d1102009c31c96090942440431dc4252c7e111c027806300de443424482ef1eea00e407c92711066200c45c8111004e) (q (ReplayFast.packedGroup 6 0x42f428e851b09da220616786c080df036c81b804b00c60444066883f00de052206dc02f08ba3dd4090812301a6001c04280630222009c6f88df501ea03bc7658f2929864734b0b81c5056213240a488411076218c44080db21ba09ec14090bd221a4424b2791010c52111c00c823081b704446fa80ef1e5203d47658df108ba3dd40099077298607140a4883f117a2104431886d03e643fc0038085004e4734158808900c60e6c06d84fd2212593c880898b22061474b0590bd286e0d2c0a0498b884a58a206dc007010a009c8e6808d00c600bc14f825b12c21924143847901b511760099077000e02340318111005e11744c580f501de3b2c794946d038a07cc0a4910b21fe210441f886d117a463c86e839b04b60954324801908f2440c4d5c5012c51262e22e804b131620fc01c8063019a49c48808007011a00bc2498485221a440c23c867f2ca9117601c804b000e018c01789ab10c2117406692712202124c8868281050e0a3486e90bd21ea085c1aa82330c4e595222ec0ef1e5203d476580691356218445e801320ee001c04280272212593c880845d231e437222ec007010a009c8e682b109fa37c46fa845d217a0a1cb05910d0a3a57a4881445d800e02140318027042e47f411890f50c521172900c007010a009c6f88df5239a582c88451fd86aa50dc15891cca31f001c13f828121ea44343d19490935720fc4c5c93d115f07140099077000e14e6044808504251176146910c802740dc0b3804b0222071cabc883f107221440098167040d10f610b825485df135c06140dba206192c88640cd807a122c9384013800e02140318027005e06a40d58f751d964424090812328ea030c88084e7007a441407c80d324e1001e05d9077002640dc0039105019a441c21e81091d9606ac0c2845d05de3ca408f8fe70222036c2c185c081b703acb1340cd88ba02ec83b82ef1e5203ac00391050026047c7f38167206e071c0258063022200bc06d9103221256ec880803d091a56fc401883f1042033229ac4fd08ed036e05d907705de3ca40758013023e3f9c0b39037038e012c03181112bc220fcadf80db2201117605d907705de3ca40758007220a004c08f8fe702ce40dc0e3804b00c6044424c84a5093e440c88391012bc256fc41f42ef800e441408182ef1d964eccb0b42ef8026047c7f380bb20ee059c81b81c701e206ac1778204887b008c00e8185094a023a177c0db220200f4009811f1fce02ec83b81670096018c42a8857102256fc2409107030a582206dc007220a00bcadd9108800f02ec83b8013023e3f9c81b81230242018c013802f01a6054476580db007a440400380fd28e9001e06d800705de443401780130242048c06980bb20ee03e408f8fe7206e071c0168f29087a440c1d88503104a22b4a528464887b036c01e9101005e125c22880db007a44040318013206e047c7f380bb20ee00bc090812301a60544b3140db805e004c090812301a602ec83b80f9023e3f9c0b39037038e012c03188031042036c73e8f2881b7004c08f8fe7017641dc0b3804b005e048409180d301f2018c401843d220640dc0a88ecb0046007407e80db220e0614224c49b011d036e0888063002640dc08f8fe7017641dc01781210246034c0b3804b01f2200c0e3883901b510f6009811f1fce044405d907702ce40dc0e388390a7205221d8c0992be90bbe01780130242048c06980bb20ee03e408f8fe702ce40dc0e3804b00c604441d8880310720bbc0a491030b06578488381852c890ec6017803d00764404a3d90bc85df12740888063002640dc08f8fe7017641dc01781210246034c0a88ecb01f2059c0e38023005a208441c81470292160cb2f8477262213f490295f101fa3ca2069c4810926121488680d3220505460d5803701f2059cb0140d39be237d424584912202441ca3794a70ec903367b6814909fa160c23b40bb8c124422037c1df2215004e0318111004e008c00e8f75007201bc88682ef0176441c24a8013206e0334069817b02a244140869649011e440424c85772206013c9a683fd099206bcb1e41518026034c0bd80bb220e3dd40a8857722020ec4027804922063ca424b80ff2c110ec60138f75206e034c05d910702a215dc88091092ca20334037910d092a0bbc01c8063005e203495c83b1010e0414b1a8ecb099258b21d8cf750222009c009903701a602ec88381510aee4404884965105de01bc886849500c6033401c9271106604cc1a5880d257200b4b278ecb012a02d41588245217a0d5449390f482a3034c0668013206e01bc88680bb220e12541778f750072018c0888027005a37c46fa8151076206bc0438ecb22125764af5964f09923ca4880804924e220344198881258e04da0a8c01301a605ec066806f221a02ec883849505de3dd40318111004e008c00e83fd026a013c0248009001a20cc8818f29103a22d407f808f092e4404b17964d0889034e066903700de443405d910705de3dd483b80d3220a0544908910082a340dc0d48111240240dc0d4803900c610f424b9103291e21540a8443da21240dc0d4802f2c6a506c2648ecb012a02dc95c885302a347f410240d39eea004c81b907703520334037910d0176441c24a82ef0072018c088802f02a23b2c04a843d093e112440683fd2572034cb1a44498046) (ReplayFast.packedGroup 6 0x506c76580f52cae206c40f88111186013c29b85352205031624380c52205034605d88370176160c03680131fce047c7ba8039206e001c0448085011a018c088802f08ee13f406981351e52012404c83fd102206a4412907710b2034209ac0d3000e01b40098fe7023e3dd40318111026a0ff402690dd04fe0a0487a87a3221904d60098fe7023e3dd481b81a9034207bc83b40d3800e02ec2c180131fce0224069910501f203bc83b8f2903de057a069c02f000e023405d858308ee145c79480d3221a0e54069910d000e087c003808d005e02ec2c180131fce047c092828f115e463a069c02f00263f9c885903703c60264003808d0176160c23b84fd00da047c7ba8111050e0a3485e90f506aa04dc416882101ad02ee03680131fce047c7ba8007022204d488180c501764434143828d043a42f487a910706aa034c477813681a7001c05d910d0502437402681352206087488380c500da004c7f3811f1eea00e481b808d00c600bc225854d2c6a203476584c92572595a05dc00701a6441c1ca80bb22020ea40699107026a440c062806d00263f9c08f8f75007240dc003808d00c600bc85e8469089658d4264910909d63b2cb2b881b10622044aef804d21ea09fc86e4469817644041d480d3220e04d488180c500da004c7f3811f1eea0444ae7443f8db219021d4c0131fce047c7ba9037000e021401381af290502ee05d80d3220e001c1cac28514f502ee0699107000e087c85e8629026a440c0098fe7072a16940ab80d3220e047c7ba8577086e02ec3338b3d0c861a9c36c8663168219b459f40bba21640dc0e680bb20ed0e56069910700263f9c08f8f750aee10dc33381352206001c046802f072a463c3a387a321ea0a1485e86450c5232d21cac0d3220e001c10fc27f14f5034e09a821d220503160098fe7024a049c003808d005e034c88280c5221a125424791072202167ca4440c5805e004c7f38127024a034c882806900da047c7ba9037000e02140318111004e0a04143828d21ba42f487a8355043a441c32a81371066207443094372b920ac421f9657091a3b2c88084e301890876009953f1fcd04d60098fe7000e0224046802f1be237d409a8487090612248839101221a51bca3c413580da004c7f3811f1eea40dc0038085004e04d486e827b043a06a40d7907722123b2cb28951922024414a5083a8843b004c7f3811f1eea001c09a90dd04fe43d413d90bd06aa01b481b808d00c600bcaef882d106622e4430910b043a118c00c8425046654c4880421d809e001c042802709fa141c794882701c906860098fe7023e3dd481b8df11bea06bca618eca826b087487a863b1e5201b40098fe7023e3dd481b80071be237d409a8287217a0684aef81af2ce257ac76541a1800e04d414390bd042e004c7f3811f1eea087487a83550c763ca40428027009e209c072870b09fa116c0468063005e37c46fa882d106622e4432886108c60954ae48425071e189c88090ff08a60c0425a86350a3d04d6885821d21ea18ec7948007010a009c027882701ca1c2c27e824f00263f9c0448063221a0a3c325846911762304417886d04b60e3c0af90ff233e0c040d0813500263f9c08f8f75206e06bc9008eca826b41dc03680131fce047c7ba8007011a04440178df11bea04d48f89536843b18ec7948027000e0214027882701ca13f40318285051a42f4886821710dd06860098fe7009e18ec7948827004e001c0429037039a262c08f8f750352039427e806d00c604446f98def15ee44349fc864b10de2c242348b510022087410f838f072a22ec2e2882f108e04cc09a81a10ef646f257bc3a700263f9c027863b1e52209c0138007010a40dc08f8f750352039438584fd00da018c0178df11bea0a1c85e837d06aa577c57b882d10660e3c45c95c521fe118c07c8301084a58cc882498b80263f9caf78006904f01b40098fe7023e3dd401c903700c607140f79077035244249399077000e021401380f901e2209c882463b8c76004c7f3804f00da047c7ba803900c6262c00c84631172200c07580ef293241da4c5c04f00da004c7f3811f1eea00e481b8007010a018c01392c708d2118c3258425221a4404143828d217a43d44c59271101e20cc43195df23fa06bc765498b800e021401380ef01d2262a963c0131fce40dc04c804f00da047c7ba8039000e02140318111004e22ec45c87fd1006109407780e92202262e88294611d9501b60098fe7023e3dd481b8007011202140468063004e01b4032817102de441c87a827f2a7a0a1414690dd220642f4886864b042e17042c181572216262c79481e30132141c06894bf08d1262e07284fd10dd004e0098007011a160c044898b24231704883518f88ee57e423d498bacca004a457c7472b4d1176049845c80df03a4765401380de004c30890768cab001c046802f0aee58d432a9100904f51fc765445d81d202da037c01320ee4414037816b2921036e371864080df012c003808500c60444013802f08ba3dd40908123206e034c06d806f104e052441f883924e252ac01d8ecb239a558c85e4827800e021401381c503b65902037c0db005e11747ba81210246034c81b804b000e02140318111004e37c46fa84fd00de44044578149107e20e441392712b8a52acaf8803b22063b2c8e680c31e52))))) (q (q (q (ReplayFast.packedGroup 6 0x3c02b1fd021210e077c7e4563d83624082b1dc2a3067e0ffc1f1538387fe4e0ab1cc5590bde58de25885cea4d31bcc93456358bde4622b19c66d0e2d58a62a08524ac4f0abc93a83e2ac4317542eb87630d7e0f8a66fccdf0cd63382b0dc3e50d6a1afc3f796198eaa176a7bccf79207206bc76744ed89b613b436056158ab25802b06d041210a06ac76a560b9226231c98e54d58d8a5352b01c1b703723a42b00c4af0b9957fe90380c2abf306dc0dc8e8291170e7c4458942abef1b1433891fd12161c5aafac815121957ce25a9262abe310ac36055ef820e0322af6c42b08ad57a63739276a9c31ddc36286710ab2110c257862d29c2173210ec21d07c5579e11e80329d973b2c83b55e3a97e545c22855e188324ee281bd01f03663ac2765cecb035640daaefc4912bbb01c44618536abb31904322849708521b8c22855d3810e022c10955d18f1616d43d455cf8cce08ac32055cda0f63de40d49038ab8b3e1482081af1da957060c2813c88e7015c2398032ab7702342e055a78d66176aa87c66d2a1d4a160bf815a9c2f042c10946858d0a4a142e04e139c2e384c40a5577811a098a942c0872509449e8968f850aee449aab1c5590b995536175961727c954fe029805103f954f6b18863f093a5462087c10f066154e633f82830c8115be219856e92a7254c35f85d6aa6f0c2c9408312aa6342c4a91d20f0b6154863458640aa33548c345863eaa2f52fc04684a3048a1902a6ec4fb09ee011492451978f62156449b4921924219048cb8646a9af1b9416986410c8e47a625191e8a9a70efc1c154d1811209fc09d8382a99b040419840d18eda0342a64c0e303f552fe3239523048952f6193922ca9731b7437e84b525ee147c8d5918f09e9498e3859262a9670aa420c83e4a95f12d436e92f7235613da352c4af0d4a244494688fd238d4d4e970855f0bd24d4c4b154a99012172a655c5e31955529e3a394d6a6ff0a849bf54a5823e056a3b8c6cd0ee218baa50c4b90bad492e3b183432496176aa4cc5d50bae15b42628032a923512c1bf548b847208a2945c7c1250e4a2a920c5f1031e4902a44c6df29070a8c17354818ce251fea2c954aa8f30a343464cbd8de21b14aa586712999304e6098ad1032e32f28eac29f0dbe1b023f2c5f103361f943f1869d0d361cec8ea5477893a11da3bcc7790ce251aaa3ac6d10ef219c4a3594d127e951cea1c954aa6cf4d9c91852bf8a9e4afaa37c33707d64e9a1f4c33707d2537265fc671197d51ae1d5878d0f4d4f5e3dd93d6a1ff1b1c87f50f58d8e43d200bc487002d19562468654a8d309c4ae95461809e5712a1bc16f29654d263ca9348a86b187ca3953c78f324f1a98bc7bb262d10c602b843092d71e4c4b550bd8f0242f257bc49115ed29ee24a8a7aa7271dcc9c9431183b60c42a18c1192c4d50b60b395cca8370264af9540d80fa53229dfc11f277d4f9e34b946aa79b1e64a06528f8eee4a3a8d3c039234d440619c9100994f05ac653481f80a6207a9d9c16f2bbd0ec607783b0a73b03ccaee539b891e57a29c7c16b2bc1034e26180d28c63099c318535f830657029abc16b29714d3613694aea67b0fa4a18531187ee50b2963c78926794ace25085c09be305fc6f84b39850e2ce2270c4a709c1087e200821ea5470a14aff521582f25852908c2872901482e25195f6a4031e749ef51ff84ce50da8fec6c529a5257e37b895ea3f70a0ca1a4b858d8e2e124a3c78f128d24f60b2893c92771e3c49d490f8512243a8dec0ed063e563443b51ab813e579a8c7c4972a7145ae250897a8ce71e6c339510d8f024e72885c49726bd144e24c8512a20f125c90a5105808647fa881c70b01c60c4a4b5c41312d64882880c29508260f32797c1cf03a63cba87fd3892a2d20de1a18836a1eb4d9ca8b50dd836a3df285ec243273a13aca904ffda926136c1744ff982e2573a7fbc32727cd229645283d29fcf172c8d987e68d1f1a3c34a94689beb12e49044df385124a8a6f8c5a102b90dde0c1814106ee0dd26f7c45101b61152664c49101f6200a65ac109019132ae37387d6994f163408c814a96af1c2ca364017809e163400b95c5000620fc0a54b51809605ac4084b4d848a4f341234b3d85560c1498d4b398c7a092257bc5050a6d29ee13c81771021262e36f872e91e3464429b48ef8d6a1afc29444df89be3fdc2468ffd0916182c7fd48afa6ae1a0a437c3010d81137e26f8ff9090a3fec243860b1ff921662158450908f21f442b44df89be3fec2488ffd0c023ffa41bc3410065137eb1884df1ffd20c60188246904f1bf425a86dd0d81207e0bd92b28cab23c4222463b8f764e3a31ac4ad099915ae91b87188a9b4d3c19a93b48a6b188c310875f0ea6169c279c49908f111a62348b4d1672179c5ab446988d2329c2f78cc888d317d42f58caa889706041094311abe204648d5430986221ad418443a98c321bbc47f43958dc2553210fd20b0efe087635687d680db01b427841a1a73613da09ac4f309ee1b8ca9c40d38ad61762068c7950b6a4d22062c2a5015102ee79e916f0a0645aa036c6eb239a13ea031c52123ba58c48fd87030a49004e22896310856147a003c007011a022405d8583242202ec2c1806d00263f9c08f8f75007240dc003808d00c600bc06280d10caa58d488284c92212) (ReplayFast.packedGroup 6 0x1a7c8dd8948aee749d4a7d54558f5a24dc49c896312ae5152bb8c4110672066cb39576f8cda1932935c78724d55db649a91b325c15dae37892e0ae631ec43ef89652e62258abb4c5b50bd64182a5cc543297159761f782950d965972bb3c40f2a955c3e3b685572e1d5bfe2ab96feadfb205446d89432df95cce3739732aecb258c3f3457d8b6a155c3b688df120e15f4b6f91d6aabb063420a955d24614ab63b685570b6a2054956434d8ce21b143c3876d12ce2594bb08913120e18bc1a687a6912f22fc44b5763927223ec2e357618ce2185c3c387af0eda259c4b28913120e5b4c49c575f81c61c2c93186bf061d48269d186b324111e862ac81310eda0cdc0cb83eb0f421734351869f23760f4a35ac6b505d55d7636c863eaeb71b7c1745455a8aa1efa21ac44d08690ece3b685b907661ea2bacc6f90bf21f7ababc66b128d4dae9fc936b29fd5d5636f82ea91ff186447f57538cd64fd2328c6f50ca15d460ec9282a733493440293992ac55d3e4ad93b6aa8f09d4aa347a1866e1db447d89011012237c443928d0af60d6c1e987a10d4221c2ba6c3f30f8554863c585b50aae23a4483859326da475a998c3f12661545e12295172a412e165c287beae971c0436055ed853e56da492c965124910b6af6842d0bb518ce3678632ae931afc26184c52b4a00caba3c79d0ec9579eb8395e6ae8b0d9c3b256fbadf6248aba1c1a91f195d0638493a28c670e9c221876d11ea237c319920304561e8c1be812b0b0152960bc94a4ae7f15dca02573d87ca5cee3ab87eeaceb201499053d78f3e4f5a98ec8c71226185c36796752639491e9239188ae73552c9789668abeb1b3cafa8632ae6f110cb3e554d853e1b7c193954cae6b17b497557338bc21f5ab98c939279749349e5572f8dfa150c39747458f5e1d12b78c7b3113a5bc2b96c5e926f95cae07192f6ae531bc43639366a99f533c4a857278f721bfc8f35725a3664a5244fc89f2e491d169f3874512724a34b92c96529d159ee3f0967b12c54f9e35093e6ad5346cc9f053f183364fc4b5452678dfe499ab50c5f126f9475637f91d48acf16ac2d4875b0ebe15a42b380572d415c8e3db870924cd5c86a738956adeb5bd41f2561b883a586aa57c543295d5bc6b788936ae3f19f4397571d8f3a4972b50d6a10d81597e36e85432cbd5c6e2a19719896a13d2b8bc19b2c294eae115877d27555c569958148ae27107caf24e9f83763a7a85ec2a32179537e3c694deae231c04330570f8f16514c8eb53e38dd2080c9f1445989421162b86c79d2ae55c2e3708646ae1354f42d45707808a010c32355e7abce598ab82c79d0b4d4c8e3b68443264659a2b81c66727f155ce3849572a51f15649474e13866a384ab3bc5572ced3ad675a908b099642229e2c55727895c064ab89072ba1538e901844329c54fae30c93eaa3531b6439791a90c815bfe2da96fda3ae5b7c2bc527b82fa49eab3ec95111ee58542ac895711be2564463967d28095bee92596f98d6e1d923ccc3390ee61e62b7bc5410c255bd6151840cacbb59741e9524b8682492ab79c8370ec95bc6350874107991e662ab8798addf4244b76c60922815bae2f392eaadd30f941f0833f08195b9e2498810adcb06bc75e56e3888618d2b70c70b0a495b7e33384370c7d57ce2a095f2adbb0aa420c83e0adb70cfca5956d982de15eab6bc4ad12215b560ed8f3ea37f140432647998f3246fab37c1972cdd5b4e3d2857123f95b468da88f70ab2065cb4b56cf835215eab66c56523421804a7f56cb80aa015c33256c98d7e0ba2b63c25510d721ac41f56338dde58caa28c78d28a15b162f792eaad871e3419a94e6ad83038c29056bf8dde19b43c4864ead7b1e74a8056bb8a82147ab5cc6e50c855adeb5b86090c0a42a2b5bd1730c2242cab5ac6e30c7d5ace08a8132ad6300e401e857ead5f19b43c487a6ad5b1e049eb56ab881e19cab54c19b2c715a9e0419580ad4b483409f56a3897e175ab50c2ab054e00cab4fc52f0c695a7625f92628e1f110c3bb8617095e1b2448988c71222480c38784ccad371b4431648c991925012b4cc57911c621c247fc6f711fd475e3b691d6ad2f173435183d0aba31db4ae853c38aae4f0ab3dc76d2cf55a56379968aad271c2c25f86c0acd3110c8fe4f75acd23dd2b48c1972c295a3e385851ea3af1e2c8eb568d81160224346568b8a5e1c52b44c6f30ce21b14221852f23fa242e4858714ad0f06a48205685913e5a0e2e6869f127156de1219665005656dab40c559032e59ccb0a567fab3607e2b3ec1af0afd47a688693bb23d23ff2b3dc6190f12465aa45c341291559e6380879b0cc559de2da857aaceb0a4448856298e0e58a2b39c7b311f6240449c928d0d420f52a73c76d29cd59c62508450acdf156425885cca9170a84a455629896a58a27fec29f2be21bac14f861f221a090c7fe55f18c3e1b9488695f12cc959b625a886f2c51599e1278662acc75274b318640a78b1e2c9e25665a21a4eecb31c4a308a1325e36486c5192d59862a0965f896a13da9eec78127b959763a08910aca30984b2551e58dba4792b26c1d72101592e3cf891aac93141479642c381661b5c16156479f1e3b7c0da908e9f8f41f480f81df1f8d591636b8910ac8306ec8474f2f9e5e421c7e481e91e353cbe7978ff303ae)) (q (ReplayFast.packedGroup 6 0x185c49c855718be4f6ca7b863318694de6629876d0f1a090c9dd910d0cce128c8eb87a70f4a317c1d385b329ee529c9bc53db920e22343c6839d0f4e093c33393bb18e24b1ca408c772c9631ea1f4c963113a0fa44b28907111a104c3c6833917422aa41d5876f046351ac1cf839d04da08c299ac42908a536ae295872e9b4f1bc438a4da38df24cd268ac6fb2e3d33b6a2a85550bb5208e37e93da8e8b05acaca4587aa962594483896712121bc43c687150f4a51fc24883af0b7511ae026804b0749081e30e861b0ffa1ffc45d88531046206c235820701ae369c68a86052c6250646d58da32c5e33b2267c7152dbe133a118c965120e1ea44b1889d110e0faca3783590e8a0d6c1188587108224f2b39c6d32dad59161f9895eaabb0fc44af54f98ede51aa9f3c19727cd4eae3b594f8913f1b84209878d06720eac3b783eb113e221c4838359275651aa9f1c7b527c54f9e3d9876d0ab259ca9eac6f92f724f9c9ea8966a7cf5ee42f697249fcf0f5434e86a31fcd4f5639f9644a337130429248f9950a2e44b408b988463085c11847e591f2466c3f24cc78bee331a910c3c3081146a614f86ff064e0c2a50bc45b127525ae37f830c8d1f1a3c50b83e718a6257e3c68769244123ce336895e8d1f23cc1f3829512d61bc43478a1718a11a3e34788f3942e4f5450b88f30ede2e52347c8f30ed61d9c3c68a1707ce44044508875052a25ac37c86f50dda0ce4209868f189a313c61c867d0a8e46a2479c8f327cd08c6436886304ae4b1c11854cb953a065c62553e7942e1fdc5ca840516d60f9c50b829512d61bc462853d5880a2daa479c3e70f1a104c19c8745113e241c4468887142e0eaca35835b06b21ea41cf839d04da044c0b284950b0e085c2dd8ff911e623b4436883904ae052437a955c9d4b065cb004a17942e0f9c3b697ab08261e3419c8a41148a1d1444f868f2f2215742ad890717424f547528c7b0de2552cbc6896b12ce31c414d82991212532c9dd4ea5942e0f9c3b697ab0f1a0ce437f84130e8a156463487b90aae317cbc88ba1113e23d4a7b8c3527aa1b7c14f83272be231c4901940b2376199c1158c770aa31cbc17486210aa2481c75253d58786102a50bca170fee1db41f384130f1a0ce43a297910ab22e6463384050de25e2c5b74a17a7aa285c3fb876d07ce104c3c6833927ce1bc43a2979112d615645cc8295080a2dba9f3cc4318ce1564b784a1787ce4f9c202877f0f6a1db4209878d0672177c3a285550aae285c37c896b052a069c5b653e787ce104c3c683390bbe227c9f381a72f795a0e0cb9682a7ab12fc3b683e708261e3419c87d30e8a15542ec4a1796d2285c50d8c3b052a25ac2ec86f50d6e131426193d518815efe3b6878d06721ecc44389392ee2156455057bd8eda1e3419c87b3110e24e42ab97bb953e5dc45cb53ef97322e6c2ac93eeaecb17cc62b56f1ade21be42f69764af731be42f687e6af571e3491057718eda0ce4bb852218672104c34787c124425eaabdbced120fe06ac81e57b58f3e1c1433156998e2e1c5466487a48d031a043cf86fb08de1982545c61708865a621f4c4132f1e0fa454553d5906e4f52492c41712490cee30e833b102911363719249089a00ca445c78d07560cd444554fd854653f2ac6d59b0b5514364439794815b12b4297923b24d21c5426882770cce02c405694e50636116c43b958d0a195ece3dc924b2f515ec646f97b0889b113427856ff8eda5bfa96cc3f32e9a063496c43c9900a4e641e487c2af6306dcb3b53fd87564ff299bc5590f1a16d499b57af8b6a051480b55e78f02579ab69c9070eda185cb6957ad875604c41f58f7caf571a3c9b356858ab25152910c9510d3a46d49105673ace65a14bbb57958eda5e529f1c70b27c55b4eb69893886bb1db41d5813128d6573c1ae57a98c424f52a72c70529c95e9e3a385aaaf3348649c25771875604c41f5835aad871e342da85eb27615ab619f96acaacf008cbcc54cf86721ec40cd97712d0a559aa65c6670ff651fc3d287150e2e0ebc1d68cc8a8ab51543488697299e1efa445c88b2ba14db63b6844329dd24969b685f711d22492945c7ad0eda0eac1f694cb2516255c35096c2af4b1b1c3d6876d0f7e4ed44ac89571226241cb6950f58de243d2b33c7010f36599abd1d24b0f024762bd0c88706b15e7e3c096fcaf3b1beca9056a98be2063cb5487deacef1db4b3b579b8d8e1efabccc07502795e5e34f88f72ac54ed630b93b527095e561d5833507f25052bc9c7ad07560fe4b6156fd8b6a1db4b7e53d58aca4f52b99c4b90bc25ccc3a685d8af230eac20983390f0e1ecc44f93e72d855e3e1f79100af1b5d84aa5578b852a25aabc4c66d0f1a489c48396bf071e1e9a9b6c5f727991656256871526da1422104c78d0b6a57441c88594840f081c0328208aefb1864bbe578192b2255c48e89072f015e1ea628160af0b486491e578387121e9abc0d6af071e5afabbfd61705d14fa644e880527d20f32bbec66d2e1d1e661f98798a783537c9e05387a70e2512bbdc17d02b95de68e4830aaeef065cab3d56707a95b4e3b686712da55dd614a83f126624a1c1e654ef8ce253bc8fe5337828a17ac0c7926f266e1722b22c7b3052a4cd62569644a3771db499a49498be2104419c87b30ab2066cbb885cf0d46) (q (ReplayFast.packedGroup 6 0x2e8c3fc87b30eda31f463085b50aae1a3c63987810dc2177c27496fd16f21a7c34b8e650c16183c3428e5d1b6637ec38987a51296251444e88dd2d9e5972056c5510fea154447c83a504a25b34a7b8673081e1db419c970d07aa0fccba693e912b22544465892d118e46d467683cd164a2c5c58c86950d3a02b21eac5512e1a0ce412888f9074a19cc207977529ee1c043dc878d154e1b1cbd28a6914fa2a8c945829f2be22a121d2c2510aa223e43dc876d0f1a0ce4ba087092e1a103cbba83a507e65d34a28895712a21cfc8da979319da2c9457c8aef2f4a47a459043a58672094447c85512e82103cbba970d0f1a2a9c36397a5074a29a49458a84874b1c243dc8a7d23d22a8a128c5510fea3ad447c85510f3a15941e18a8b04a20ee45d0840916ea5eb42d9958c84a323e4a7b8c3518f6291c52185510aca0944b668c452d125e8c6384251986a31ec63b866d0dde1b245228a4111f215442b2876d0f1a5d04b86840f164e0634128936d0f4a31c44a5861f0f022474950895e84a319b4377861911f215443ce85650eda1e3419c87b30b6616e4b5e85ab08b6050c3268919123e489c44e8937111e24bc1ea855d0ab60e9438a871705360a643fd825119914de637097069db301fc021804100fa0efc1be4eb58aa21fcc5544551a6f24e9c76c88f90eda067419c83c318fe53dc1f9974d186e25644ab89510da6244c4638887236a5dc46768ba3165215442058b7901665dd420781a71246181430484ab098a07e426980c72b3610dc49f8eb48aa31bfc61b87b90eda1b7c193829f2be231cc901940b2376199c115855118f14f568c78660a74f1fdc76c5379833a2aaa948c76d06725d34bc0935ca4d3031c26289229fcf038c8db4ed9833a2aac63e8a4f149623e43b6878d06722a2c63f974d2f4a255c63988872ee22e8c3c097b318f25e24a7b977516f259942618922951723e44c0c5df034d23e63b68a8b11f2260455087f118d20fccba68951236a33b4b868b1e930323e463388f915422a2c3ce876d06721c24b8687ef163e1fcc207818d18d20fcc363935c91f315643b6878d06723b644c088f915165c345344ed995161e743c683390fe62aa49f3840f0e121fba676c33908224e9a5bac76d0f1a0eacbb894eb0f512a2e0ce8c6b114b1db40ce878d06722aac4c08c7f0fee22924c0c1970ab21eccba6895712a25e5c49c48a5833a31f43d98aab0f1a1e845d1833927ce104459488a50f662aac3d08ba3032e15643b68c37095e5854a7088fd11f624046398939251a1b8435086972cba0f4c5bc83e72bd922963bf81970bc657cc65584e9188e0f9c5bc966f052a22924afc7b70f3a1d942d890b102fe53140ac4949886e199c99448f98822533a44fcc73151630da347c61728a64eaa1f4c6c924d108c6a1e8552833b08c43fb83e90d1e0674209878d2a960ce463393e7154d1a3e118868f0e6b12fc2ef85d68d1f08c40ce84130f1a48c437c954b0b0f1fdc62143e984620674209954b073f1fdc628423188261e3419c83e90eda0e7c2c396850461161e1cf83e90eda104c3c6819d24621be43f092912a9631a463d8c77188a25242f485470b0e2c9a1cfc3e90eda104c3c683390d1e33b425f839e8d1f1ee40ce84130f1a48c437c87e12a961a3c3ec83c318f631dc6228621097e47545bb85d70bba151c5548c352d3a513c1f780b30842585c76c463387e629f22c3c46b18bd158e110830c88d711d4b6043e9953a5914629439f88261e340ce92310df23114b228a9a84632a84b228c68840f0c9c4c5419d873e258c44e819d0eda161a0cec39f07d20ce43c6841312ca22342358963113a241c46f868f04621dfc3198cab0ac6177c39a82952f1e0f5454c8aa127aa59ec4a49197033e067444f8cab13021b84b7f8609040d1cd653e93e716dd158e1cf83e912c62274347841306720e543fb85632f1e2dd4bc68b708c670e7c4b1889d0b0f2a74bc78b6a8ac353fc5524231873e258c44e856114fa08c45b04561a67a44021cfc3e912c62274926868f08260ce4374839f0ece1cd43b687d7153a5ddc2ef8c4a873f15841f486e912ca1a3c209878d06720e7c3bf84e91956177c3fb95ed0ac64f9c6168c6718c618cca40456395465e34553439f8ac20fa420983390ac61fdc1cf83ab12bd0e7e4b285610ac623e41f486e9120e2234443868f08261e3419c839f0f5257440a185b30b0e5eea47cc8870f1a0ce43d993ef2ee25efc44fc6171545161e2ef85652f4e1f5a2b1c56107d21ba44b1924d12ca241c44388df0d1e104c3c683390efa0e5465585df2dfe227c47c97bb27ce59ecb9a946b154a5c0c54d456187d21ba415883390f1a104c4b2888d08d6258c44e924d0d1e287454e8231172a1dfc27493792996312c1ea89351fce5ddc148869505360a6462485ed0aaa15842b1801b187218043fb8cab11b253fc62895b7197e161a9bcc3e905622a741188b950bbe13a2118c965120e2234209878d06720eac118495f97365e345cf489f9542227c5cc43e987d2257caae83f314fa0fa44af83ed07e61da44b1880512ca241c209878d06721ecc5428a9d2d0a4c845508a9927b6199c9dd8aa30c2e24e42ab9378a7b7475c9bcd4f7153d0fa61f48963113a2594483868f08261e3419c87b315525e3c5bb8c530eda4f9c634937918e2) (ReplayFast.packedGroup 6 0x3814a6f43a998d61ec45278a4b067e1dfc3ea8c37095e58ec9eb83e316f21fdc63c82910dae0ea463e47d58efe32aa33ec4d5052631fc69b8bf9074e094c19f877f06fe0e04115959b0cfa1a466558c368cfb23844898c55149e292c264878f18e61b849eb87f70c025c221afc58318aa156426a876d052631fc5278a4b1a6e2fe42bd857f0b6610dc2f18c37088610e463986e10efa4ca432387f70cce08ac63e835f074e094c9d2959b0bfb16a4a9e879f2d590d7e62a855915561ec43b68a4d149234dc5fc878d0f4e252c4a28943118e4934442833b2c2a46241af818f032a06445d1963b0ffa2de4481923b0bf9135662a876d15560a4c63f8d3717f21eec3c683e708020ee41298ba3066a04c4a0a88831112238c33e8c6b0f62156440a967709aa186430a8d3918c21f5463c879f2d4919f61f38c551a6e2fe41498c7f08022e8c3b68aab04a60cd4a0a888911c604c4b3b898118c1193e92f80c68a631c7c903452d8dba52cc3b09293192d13563c683b904a6384c5d1429385262aaa15ed7a112ad0a4e3de82930ff10a5e154939485271da469b8bf90d22209c61b86d3052631e4b1d8b7907f61f044ac89571226231c43a8907052e0af4639868f18a90af605986d90f0219f415e42978166199c14b8c730db21e0415ec63f0c8210dc11591b8852f199c059870d149a292433a8677052e18a426984d50d4612b41618c4701f64fe49678c6118aa0ebcae84297900e3152149c6911a6e2fe4149963b16f10a4e4138c370da634dc5fc86910ed2293c5258a4d14921e341fd87c112b2244c4638875123a14b462382930a6231ca149c2a901661c343dd861f0db21e0464b84ab09a6134421b848b293a18fc115823d0cce0af48cc882301f61a7414b8293022214f432688d5084a1ffa296c769104e30dc36983fb0f82256448982b11a6e2fe42988c730c3e1b6464b852d0146031a298d1bb18a914b64138c3707f602cc3488c550ed21b4c3e08959118e12b426885310a5a134c21b87ad12a223fc14886f7123a21d469b8bf9067e1c345268a490f1a110c6398781293a18fc1158667057a193432783e30a0209a41b68ed7075e4b22413c6ff1bf62de436a876907f634dc5fc86910f82254447b8959123a244c4ab833f0f760aa47138c7918aa388c62388270c3e52e2711cd3717f20aa437b8e6518e6187c49b8e2318d5399648387690f5a1e3433592c70f4a5a6c327857107164faa713c2a90dba0cfc3dd862123e624dc6238e2718d539662af85e72529389e62a8e23ad8a52cc5944dfb8d2234dcb1d8bf89b671dc496693849b5f031c8d58cb501461492348cba307f20cd412987690f1a1a446d78c368d231a44a8e8c6a8d230cd462a83f90f5a50542ac8883110e20544ab8691269d36be36987c112ae221ca0a8c549a6f06740568c549a2b48bca9586628fcb10543f246d18da25d4a64bc7bb24cd2dd63b9974c95ef1ee48f34a8b836a59024afc7b92d2524de3dc91e4923f151ca2748dd81de2bda465c0ed283522de03a940c914b1b6468a488b8f725ea23c7c777281519463c786508d431dcc990469f8dba5c6a347c777240518763638c968c371b449fa455d84464a8a2adc04d267115463b59342869f1dbc1a7454d8eea15322a1c03b2bad111e042868c87a71bfc1938ffc84a70eac5d142518f365c42104c8fb120224e494686a107a5064e2a1851e825b051444540ad832604b42ab8251015a1db45148a25153e5d341f98951236a33b458e841f0ce6316c44f81930eda5d344ab890712b2242448e83f3025a156c2ae878d0d8e5abc33686ef2d7e4a441d783ad2d32094c2a84193825a155c12880ad119504b60c9868f0eda1e3419c87b30412255c096893884135d343e183ed1509064e34780ad0f1a0ce446e812d8eda1a3c34887bf12ae237cb588951236a241c4748959118e187430d869f0c321a843c687b306724ed448f85b50d0a57448eb96770af20ebc1d6848f114a0fcc096945107a608241c88193035e165c00d88b1116e1194223850109a1247e3478251015a1db454f8c5b07e65aaca2848dd8eda1ecc9da893912ae5d343df86c3153e5e7c551488f8fea2a9a347c68f04a202b446585b50fe62aa45ba8ba08d1f1a3c12880ad119616d430b876d0fe631c444793bb221a199c21b945b23ad223e55483c316ee102c1f78e270c02388a347c68f0f660ce412888dd0fe623e4bbe888f18ed23e63f987f518f51a3e19c876d0f661e3440a88db04a2220c46e8579086e24dc4a287a50cce02b462f97bb0efe4cbc62c868f0fe2317246ec0ad0b6a232e3f98c5e914b229430086050c12396469b8dae914b3994305860f1cba34dc6d9489f8fea3172447c2510f361db43c683390f6624dcb8788e70cce5c4422d8597028a19cc20f8b2684a302b40ce82510aae31822a8c1930ff509462a88251015a1db40ce878d06721ecc6308aab186e16d45ba889f17461b643c096fd0c321a4434f8c790cfa4eec31f8b79086e02cc2bc935b09a51546452888f04a21b743b6819d0f1a0ce43d98aab16ea2e8c4658c7f276a5d342a88c7291971fdc12848a5815a0674630488f815a06742da8c608d2b1df4b7f4685809e012c2cb455192ae1e041eac8df120e5bfa1d2c77d0dc25bfa128c19d114a31ac19c878d015a31842da8aab16ea)))) (q (q (ReplayFast.packedGroup 6 0x308c65e9481125616dc2dc80fb2a8d24563bf8e2707ce325c2a18b13186a110c36786df0e961d248ea8327053e12aca4682eb045602ac48a878e96272c9c3a587492e4e53046348b131889389e3c385430ece1b341f993d9082a29a26d5c3f31539325e3bf8c53192e2c6a66dc77f18a5325e3c385430ece1b349ec8c3f882e2ed2611c78724d650e49d54bff895e1be4b9a931d11f90ad646384ad056a368a5f0c6a305692f2618a830e95e712ac35586cd08862bcc26686671b552dd699992ea8f8f0fcc3e3457f8ab2110c2bf4b678e9a1d1ca9185a696b71e44b964b138bda4fc257bc5592a252bce34792cd0f812b9e8df87148a87150c3c08c4c95cb1d9c3a6936a952f1d3494c4543952e1e1c713878117920aa42a18ae508321a843b3874b15ce0ac43df86c716425a848c94ae79546503c5b84ae59c4e1d9c3a783dd07ce1f0a2a1c7811c4e150c54b8bc912ae2b9457987050e8e2bdc5738c590bee548257bd6cd18c52bce3c3937d0be22b9e3a794b316412b963c08e27152e2f244a8918705521e1c3a78b5b0df248c42078c3f07b9174eb4e86050ba52a5e3c08747200e2a5a56ec9570f7d2b5eb0a8ab3a4361a8254bc78118e50f263c496850fc20f244b14a7fa6821a82438c6dd192d150e53f88710f022f8471387810fea31b42a18c6e94ff1e044388b67083631ca438c871081e389c3c08a7f152e2acc5f98b7507e625448c396d116252ace3f08963100a2dd45f84a7f881e389c3c0841915461e1c3b3874b14fe31b437a92570d8e1b4c59096a9232529fe36a925718d921c671387810ece1d3c4388af314fe2acc1ef83e70f8625448c387e118d92ace3b3874b1842495c36386d30daa308c5ff86ff15ed29fe713878115e62c4c4b1880526622dd4350874b0e922b945598add14fe53dcb9394c115ae2b9c0688ac095cb1e045724b138f0e1d9caa587e12462336c66a869d0df232b425f854724c62d6496c8ae495e71e1c71387810ece5a1457980ad0792258c3f08bde95e71e1c713937d0be21e043b38ffd16b22c4c92b93830daa2bca7fec7871c4e4df42f687810ece1d3c8c192570da652cc5ff95f3181121c63c0887118d92a5e7fe8a9690e3389c3c0874f10e22f241ef8c3f87ce52cc3c387670f8625448c3975916412f263c08b679ffa2fc2438c87116b71e0461f48718f021d34438946518c521c63a794070f022fc43c38e2726fa17c42ac86f50c321eb43c0876710e225644ab895116ce24749f588f707965854ab184ab17921c2caf985412a1e2d6a438c5590f5a1efc3e18693078a0f1c43888092ac52d9e2a385590f5a255c4a893eb11ee0f2cab184ab24c62c8257bcc1b15ee2d9a8c9cb7118de318cb938c2e97c3094c5f051838f0231b2803cbbb015a4f7c5f84ffd815a2eea7cbc7890d8e19b4a864eb58d8e5afca8287be9ccb093c3284e278f021dfc6384e238df217b43ef4a4d89622932661c66d28812f265ff80ad17912e063c3945924d52dee5bd8b8127f21c0ca9d8660998319c46314c15998219ac66149e998a219c462645438d8e1d9c3df95050a8520565d892991771150e3c486ef0cda193422d96bf0f02192438686830d8e18643d687670e9e1d343a387bf247225644ab89511226242448387150f4e475c3d280fb090a16cc2dc8543015a0e3c1c9838b200e5b4c40a85730b4e3e5c60a94b32949150e134804d0f020d2c2a1877113d2551a15ac2b509a5384e1a6926a9c1f1c1c28f4e058a3e37ee24d847a9a734b2413a82770f4d34b6085833098f3152c27d4a4d8df24d4a525c6f126a5292625f8fe6930320149c2495f8f0e1f7a153c2a712bd240e90c86a091c714bc2f7905c919320143e2488988da1482442c4752a79220e3b686c7270e475a434c56525c5209e1338d2c900f20f443494968fab024c067469196f22d942098b628cfb0b4ca9545fd8942011402881011be513560ef8ff087530d1c1f2435f8b3a14821aec6dd0a961cba149c68f08862322129c253052631fc69b8bf909aa177c5278a4b2305094e26a829318fe34dc5fc835d04a60cfc3bf821c84a70d745558c5509aa34dc5fc83b904a62e8c88e813107ea3e14a158b7886bb2aac62a8c6b0f621e341ae8c610b6a0d7c1dc825317460cd409892ad1a7250a4707435f98d62aac62a835d18c24cdc59484d51a6e57845fc435d89aa3154555829318fe34dc5fc835d025604c45d1833f0efe0e141c0822b050a0efc9d4818b02fa0d7c63983a90f1e1a421d4c3a912190d7e0958c55155604c45d1877f067e0e1463586e104862de41af87d5186e193c05986050fee3b6c63e85a90a5e54f423a8c4686bf2de4555813117461dfc19f81bb036206dc34884c90dae585432788fd1d76231cb9f435d98aa31ac2ac84d50eda0a4c63f8a4f149634dc5fc878d06be0d7419f877f100e0e9c33e83810af615fcacd85b30bc630dc2218c730dc21fdc2fe480798aa31ac2ac83a90eda236c4a1857f0faa10dc61b844318e6464c994435d98aa156455587b109aa1db41498c7f1a6e2fe43c683b904a62e8c19a83f516f21ba4403919729be251444188db0afe178c61b91c508861d3c1ae8c72900f293c52586170c3234e46398c79027e04843be93d686bf315463585590f6213543b6829318fe34dc5fc835f11b619f41d483b91746) (q (ReplayFast.packedGroup 6 0x3114472877f2be630d25f1c7872f061f82472c5430cd6171c3b3874d0e8e239250bc5c7023a17a42f685590a861dfc3b3874d0e8e302c60b95f318022f345f9866b11cb46ec992890d0b66239450b85a6979b1d9c3a693f929fe199c2d99324872f171c08e87870f5e150c3b38633179a15642f685e9276a4e144ab8907072e2fcc5f48ae517d90e5e2a1938512ae241c4ac891d12261b342e387870ece1d343a3866b24ae46ec49d97570f4a116c1cb85b30b4e2f125e6c63317dd225e36687870de219c45bd91fd0e2e1c549d5954b0ee21e9c220826f01f616e41c48537112e0ed25e2cbcf2be62f125bdd66916cf4b343504ac58efe31a2548d7992461171e3bf8c530fca171c08e874f18962fac2f894b31635171e2a186cd023a1d9c3a785c715222faca598b1b0bee17e492b8c4918725b346274a918a861b343c38767033a20045e686f926ce0fcc54848018e9a51922e3c5c717d61f960ce8bb48b8f1d3ca598c3f16350ebe338968a86f751043f0845b12ca169c4839368803b1c2c3c0874d0e8e5b2ca7f847527f216f42df866516ce0a0400e96090d1a4afc1b8c0dd0a410b063c0874b0e925304a5c411d8a8604742e38ac505821e1c40086f92be630e2162c4b510e10afe16280f3057d0b063c38ac506e21f7c37c82c126fa171c08e874d253257cc5e843718a865e6456242c1958a150c3b382c124d61bc4338976121fe0e245c042c18e9a171c94c82c1158a1e1c9be85430fca1d1c1b887df12ca3194633979d18ad0dc63a6811d0b8e4a64562878726fa0dea160c2c106e21d3408e85c725320674562878726fa57845f742c1823a1d342e39299158a1e1c9be82c11286461c3ef837b8df257cc61e42c18e9a171c94c8ac50f0e4df43b385430fca1e045f187a50f52199c160918f29ca3192160c3af0a8619dc33a86671846047456286cd0b8e13240e287870f5e1d9c64b8629058243541bd8fa90aea3072160c03d0b8e2b143c3937d0e9a047494c8a31075e13240e285bf19a22dec65e80fb01ea0b025bdc03d0b8e2b143c3937d0e9a047494c8a31075e0714ae180f105831d342e39299033a2b143c3937d0ece150c3f286cd0e8e4e149ec895912a2103c43a91870fbe1a7437c82c116f64e0c5f74cd19022215446a820b0a7e32f6305860f2151325e8ac860f0c16427c8aa80f925a214fa5f1cac50a861b343c387810ece1d343a385b30b4e463c5f187a3192e18b48b0890d24da461c876838f0fc5325e36687af0ae230769da838927b12f8e2a187670f4e44a42bb86291f0e0dec8644bd9983a06745ee4b0b91ee4dc257ad5f318892bb60ce8bc0958b1dfc08e874f17820674a598bf68ddb46cc71145c78efe171c3768bc092374bc48dd4801af321f7a376c5430b8e1e1c3a386ed0fca2ec45de86a112b2255c4a88913230e1a3c3ef87050cce1be4a908661176611d45db46ed976a171e2e3819d023a1d3ca598bea8b8f171c0ce877f17ee18cc08e45c7833a04743c385430ece1d3c2e386ed296606745f346ed8d9a110c350895912a2231c8c387df0d361be4266852b0c665a745f446338e9e52ca2e3c78726fa1b340ce8c2d0d424f644ac8951081e231c8c38bef0fbe4e0c34d8b6f24f22a821d1c19d17990476376877f164e18cc1d18c971236258c92693e12c764bac8c4811d0dda1e043bf818f158a52e455c433d867a200208ec91b192e0e8c37685430efe1d9c4b1924d27c215642e384b30d361a4c30b87870f5e259449c811d013a4bac8c488df2d62259c484891315ea2bb45af4af58ce2308c38a87170c5e16dc07d85370436235452287fe87471bb464b85430efe0e8c48d8c7b18d219c45f143a38dda1dfc48d83a318d1246e376877f164e4fcc5e043a38dda325c2a1877f0ece259c4b2891311be0e8c48d8af5161619ac5f14b0b9936334436e854b0bba12e42da8557256213c257ac44323764f0c668491b8746259c4898c970dda160c2a1877f1c4e46ec63b43a392ce244c4b286330dda325c3d785430c2e1dfc3a3979d152e246c1d18b3316961b3c221878f2d9a2cdcb1d82b515e9246e64b896712261bec3a38a970e9a150c3c08b0b08861a3c333891b0cc2463c5ec915d0c0245642d587a3225209fca224bd98e8e325c4b2979d0dda1dfc5ec4b0b8dda1dfc5e543a38e8e325c4b286490dda1dfc5858747192e259437d888d12ce244c2a1878108861a3c3c786670456246c330918f049e199c20b8787228a435c30486010606427c8ac8f35039e1e8c1d146338dda18cc3bf8bf697c72594483896712261a3c8eb8e269617389cbce8c768ddb150c37687e5af324a0a376c5430d9a1e1c3b393d90a861bb44ab93848ddb150cbcc8c970f0e4df43a387df0dda1be43f29521123e4fcc58f8b1d233e2c6248fcbb9176e467c5d947e59646105c5de46338f0e150c0ce86330fca4bbc4a891871c0e1f8a3f2c633033a0f0c64b87d90a861e043bf8747197a247c47a890708422c2c3f28bdd1ffa2f642da91d7184619ac5df979d17c53ff6a7b8bcb08861a3c8dd87f9228a199c5f186fb27a9389e61a94f718bd2c4e3a687470b4d247e65e89652801245625f891e8c67245458983f10c6532f620a8b2696271dfc48a8b7707de2aa248acc970a861dfc1a587671c4e24540ce8787164e29045228c7b082a) (ReplayFast.packedGroup 6 0x12c491c871512220acc137853323960862316c04d104d110622086750c5926061608b2e925b569c3f747c78f8e36ac9ae47c7831a2a723a4ca9117d624b46258747023a55cc58d819b0a86336c3a485ef0e1212c436687ef081e1f1c54e492d8e92150c66d86cd023a1e043a692990fea30a462889e90a5e1bcc38a898112591d263a687491896519461c47498e9204743a3957316351d2657285eb15e6066c61c8cdb023a150c3a395e5081e4c3454b874b0e922daca608c2895e72a445f54ae59872071408e87f519b6150c3c087670e9a312462889e9003a313c3c486ef270a3e5c4ac85b3123a4a84b824a9787e224c494392ee942f1e2c23086f7142d2a4608e874727bd0ebe37983ae931310dc44b491b893a11e23d5c6df1fed086613782b3043208ba3b8c6cd0e2e1c5407d877104de18b4220803b0d2257722dcc5b92db21eaa482c6cd15ed225e36e854b09721774278469196ce1a3a33bc3f3155518ce3c5934a8b8f30940568be4823b04742c0c2531785134e0568bb0858330a41608bb1015a2f9a160c11d186e0ad620d8672823b1d3416082b52532134c08e837b882e2ec208ec4d306f6150c366811d05821d3415a92990bee1d9c2c092570d2232322c0c58109a60474160874d056a4a642fc8c268b03134c08e82c10e9a0ad494c85f72d9a30aa269c74d058251943b387870b8e0dec2a184430d42255c46f89070b022564489878f0d1e19dc33a88c716f61b3408e82c10e9a0ad42fc834b09a612ac2ed44d38076134c26680f50a7a235442f92cf001608bc05989888b0316e43d4816f0b010dee08e82c10b8e150c1bd82b50bf217dc3bf8633053a311462f96cd18ed18ce15a877f082e2f021bdc11d05821d3415a92990bf217dc3bf8c87191e5b3464d837b082e2f2a2fdc787112d0a7648d87e0812f231c48986cd0c2e110c25696730d1e1e3c269821917c219dc04b822f10be0a721cbd21d24c50ad615a874d28ca0b0215ac3970efe150c08e85c705821d3494c82b50bf61a443198c4518824e1496691ba8d23150c3bf8c3518624e141bd83c5176118ce160877f0e9e18cc63b837b081e53ec95a46338b8e150c22186cf0df21ebc30b938512b2244c463967323761e3c5f08b732c762fcc0ce8bbc8bf718cc9c2895912261a442f98c5b237630aa15ac11d05821d3494c85c70a861dfc2fd8633056a1a4661d88e5184d0ad63bf811d0bf618cc2a182c10e9a4a649c28951230e1e1c37c85f32462289c5158c2b081e546c15a4633988a17cc62f45fb8efe0b043a692990f0e150c3a785fb186a309c9c286f912a2461c918840f29f62f9c0ce8bb08bf71dfc2e387870a8617ec3198691033a24143508bc0920b25448c392310df22eca348cbf715222fa22fdc2c10e9a4a643a7840f29f60ad620785c70a86110c367877f0fb21ebc30b92b5270a2dec4ac8913118e1e3c11585fb0d220ad45f486fb833a2eca2fdc5c70a861d9c3a587490bf606745478bbf07e61bec8ea832715e517ee5fa929f053e0c9c36f977e872f0e5c207877f15fa0674587938305525ba21cbcae5072e0b042e3811d0a862a5c57f8b090d9a160c2e187872d9a17ec595890508861a845bd88bf12b2254448988c7230e1a3c91886750d36134c26680f50a792c262a18aff0f0e2a4637c8a9095ff1dfc5934a97952e0b021cbc39715cb0b042e385430efe1d345938b1d0b6a2bd494c8b16872f0b042e385430efe1d3c3a68397081e2c9c572819d16462c3c1e283df07ce4bba572cb0915fe1a845724aff92b2244c8dd8ae5a5322bfa1e2c95912ae24744839757071e4b1a1cbcb2306f7150c33587870ece1d343a3837a858304741e285f10efe31a41e2811d0be22bb42e385f90bee0e5c3c382c115ca1bd462b8c3d003a3192576c41717712b969188963100a1a8461642c1823a0f142fc85f1187a04741e285f70be20e5c2a182c10e1612d42a0851f08b6319c3388c571772007420b944118c92b5e5e8819d180d0f161cb83c5163d23962da8af4878b0e5c57e85c7023a17a42f68559072e1e1c3d785430efe1d9c5938b19163a4e1400e93b512ae25445918907230e19ac5f14397878a0e5c1e4c19d17710f161e288e5072e067408e85ed17661e1c2e38543270a255c48387670f5e15649da819d15ca57cc1e483cb15ae2ec21e4c19d07922ef21e2c397033a04741e28aed16fe17b45e74b7f872e06741e28bd515db0e5c0ce811d0bd217cc5e843c591ca0e5c0ce85c7023a150c07183c525ee2bb42da85e9178e2bd622186a126c24e4a576c4fd11ca150c3668397033a171c3b38bc517aa1a84b9b8a92878b23942e385432be60f146158b7b18b90f16af984fd11ca0e5c2e3811d0f0e150c1a587670b6a17a41e28c67112f51cc9d543c58f5e1e1c5768557078a4bbc4ac895712a2244c48488df120e461c44b95d129c63242576c5572769285e33594ec91cb1dfc57683978efe0e5c6348397142e23945bf811d0bd217b43c0877f0e9a2bd420c82a9190e323c64d80e3245a440c9fc94ff08ea09f4254868d0e5614825bfc397023a17b43bf8c4516fe171c47283970ab2150c3bf8bcd18ed2dfe1cb811d0bd21dfc62f48e5872e285c2e3811d0bd2150c3bf866b11ca3294af095f307fe323c5bf8ad90d9e02cc14948e5823a17b42e385590efe))) (q (ReplayFast.packedGroup 6 0x487614587290d0d486e0b68132992f326c64b8e1d056206e405a520384d60e4c12a51e99c3637541a88e309a3703ac07b8d1aa307460c0e381c91a1d479e02880550625479638b92371289471670d838f1bd546fe4a0840aa37307cc10951998c42189413e8262998b33146ce51978ec252ca8c9c0ff0895460e6a981db1a2d45b6310862522c30a0413151599aae35c43258d62998b557c6cc45c78b8e33128a2c61f231d43fe87f8da8a25344a424a84931cb544a6a268e6aa203187c3119560a1ff36643258dbca1db132422b50d7811625ea86ac48f092a391a864cdc92b92377260bc183182d401e31086252a5d3ff672186291b95043e144810e9fef0dbc5664cbd997a36f233bcbf90cee31fa703c4a91f7934be70381b5035634ba7dec28b1301325e30f8625192d3cd66778d9b056e365a799cd4f1a22073c6b94e279b2e36741a88d9e9c0f4ba46984dc184e209d46e04a9189622a426d5c6af0d5218443974ce184ea03dc19044e389c6114a66dc6210c46167c23d4cd79b7e18a46ee4cd182f6084a65ed57d1b2d246e3108623123532ce13e83309937187c31282d3192f0a0c1234c919b7a55646cd4c8f8d6e187c3548623093e321e27b8456990b167c28f4c83894e260263ac4af0962309a621c4a5254930fe94192430ca13096837907b056e3af260ed6f507bd25de1fb83fb12ed305e1b783b69817157ca2b4c018da61da4336950326412f965b280b315292f8e8b98f3f0a0645b25f0c5410a412f763b48f96979f1e742b28bce92bf1be44af4bd18e021e6cb654bcd8936129428f4bc781a652625bfc0432c2114362868c7d178e2f345bf4bcf80a6015c2d84bcd924617e425f8c4296ff2dfc5924bcb866a0eaca734bc796fe143463e8c5d0bee2c925e2c7572a612dfe5fa8b7f2a3e28eca8d4b7f88322fd25b9cc330d423142511c6eb24ed1436511850d083a2fd2286c50d164a2efc8cf96a328ca1804304856d02c2317462881451f79143628687f318f514365928c43177e17d462e8aa729ee30cc51d8a3f15ba2e7c62885430a1a255a511ca232e822dcc59285f5113d2dce62195e5097e5862511cbf5125b586c3ab87631259287e50f8a23011d112602b844896cf248c35993a296a744e47c7857722792cbe3748403054650943eb4b2b8daa0fec3e04b098962396496985108fcf0724799469d8d3a1f9a581c55f2c6d2bfe25a96e095eb126423d47498f2a1d22579c01d0f721adc26296f295cb1ee4b7c85da95bb00743dc85650f3a5bea562c4c52bcd2a5e2ac93748a53130406f8528952317bc2e54a4192a21f124c0c6210c3e1a223c7c6a1259a1e3a4a5c3f12201251636387c091f31e4ca7448cd8cca198c217947690030a1c12342ad868a0ab41f2477f803a0e141c0828527511d2637b92248d0b157c2f4879126ed15eea11813e8a871b4c9a7443b90124ffa1c6d38d0b950dde32888cd0a210b0600e804300820e0a13dc01d00fe010c020807d29a5066658780ad15f9047658880ad1605046e00e837f06ee0e1208bc27b29a100761a587670a86047400e874915ca1e2c2ab85b505821ec408d86cd270a4ed44ac895712a2244c46f88e9120e23dc22085790af61ea43d293ab0876045c0b7866b03321fd4592433d8b2649bc232838d2936051a0ccd6eb0aae17ac2c993e108ca063ca9a411b8a861dfc548811b0ce231ea08dca9105821d2400e8ae5023a150c3bf87670696155c2da878b0f4a250c46b86851296244c3478945249a185c3d8970f14822c9c61a8c7b0bd64ec436294ef24de164c317843b0236116c10d81992c72173c62284ab0e0e5aea0ccc19903360cf2160c981158a1d3494c82c110021d2400e85b50f1604742a1877f0ece1fd447c936d15ea2a5a47cc11d0fea1d2400e85b50efe1d9c6418c871f2e3212160c749003a16d43c5811d0a861d3494c82c126da2bd447c4ac58a861d2400e85b5158a1b3408e878b0ece4e1c9d587f518cd26063a4801d0b6a155c3c5811d0a861d9c3a68af3142e2bd44c085f515ba23a448385930f4a4eac22d866704a22bfc3fa8cd695ff1fd494c8c9895bb150c57987670d9a2b724c0c5430e9200742da8af30ece2bd450b86cd15ca04743a6898125322b742da878b120e4eac3fa8b5295e704743fa87670a861d2400e85b5142e155c3c58ae50efe1d3463d968927562bcc4a1929911ae2d542fa93c717b92bce3bf82c119352b962a18749003a2b9408e87f515e610743b8867111052bce00e878b0e9216d408e85430ece19cc40a950b27092b963a3877f023a1d24579801d0b6a150c3b38ae504321c0492e4af3aa220862572cc77142e311254bcce1142e32ca548c7f5023927a65f980ad1779209e0568be8832712d40c948158ce219ac63a47718ee22efa33ac67517d9007600e8749023a1fd444f8bbf24021dc60568bf48ceb02b45db401d8e9204743bf801d043216e69008c5e84332fdc0568bc0803b00742a1874916f604743a68747102a02b49ef8bef25322f9a00ec5430ce21b143a4861706961d9c2ac938512b2255c48989090c5e086400e867111be241c2dc86ef1d6a01343b8401d823a1d243a38675015a2ecc5db8bbd2e26007233ac11d0e8e55cc08e874727be2fb45f9801d17d10ace137831b10f6217c408800b045d086648487ad0de6) (q (ReplayFast.packedGroup 6 0x9469f487d80a24f2241ac11f247d206630f86211031156eade91cc876f0f1c1cd8a8c870f0d2c439431f8c42188c57a42c782324aa40a4402582ce566c6b04019803200942ad95a082fb18246d240198032382c095827504e237dc9378dc8804b009472280191c1605bc0be8d6102260e1c67f83b7026620cc1638861063d0ede00c8e0b0c3e18941a5835506a6372470e82dd04950e1e0be8d610226012c0128e450032382c0b7812b0072187c31280f5058e04cc1a583551b9249bcab2824b1bee393445482b10e2649f2163c1130096391400c8e0b02de00e43108623105a20cc41c9271090222a42428e4308f6160c0a5839322da37720bec0251c8a0edc163883302fa0064705816f0072187c312887d1bee20d46e48d85022a04cc1a58353070e55941258e1d1bba393415882dd254233fc95c8686906b0b1c4198019106a382a43ec0191c1604ac9378dc9106b4ecc6c243b78032382c07d80f91bee4a4c6d242c7804a391443082c7063f03ec077831f1bee348417b8ddc858f00e40128e4502fa0064705816f24e201346ee80191c16187c16383871b920d544bc42c782561d84310874b23920e0a0bec481092212149438e46804b0064705816f025600e43b0874b076e361408a802506960e0c099926f105a20cc6fb882110fa05f4690804901da49c424088cb1ac23ef486a8e4c82fb040c6c281150032382c0b78025069604cc41a889902561d843a58383076e1884a1b91c91bba0b1c1c98e331ac207d40be8cd11b4905f66c281150032382c012834b02561d843a5838302de04cc417885324de05f2012cd85022a0064705816f004a04cc41788530c223694493817d9bee03dc0be4927803204ac9378d85022a382c0b78025026620cc430862124be466472690c90e5a19c45d54687812a03cc05a40259b0a006470583b702de04ac01c87530ebe1d843ac861f0c421894311874b06aa0d4c6e48e1d008649bc1249565004a092c1c382dd1bee023472682b11bba33fc079804d2b6a206c408948f21aa390cabf9312876f187c310826504f209d47268df70e56129c343401980321814724417d9c96073410240198032217401c90071bba013418f83b71bee09a42ad8da502da39148e7817d259118c607f91e0876f0edc6d2855b8c1239221dbc3b71a42156c67f8093003221748038ddd063e01340be92b9007205b464b81b51b92099c4088855040a07246c2455b876e348400c885d200e377418f804d02fa00e435786b90c3e18948fd81071b92099c2ad82d7121e361418980990c6236940b681c9102220940674631830e084c20c87f70815156e312861f23f637241448019105e04ac3b0874b1c3a0e141ab8d85022a06c40998165124e3582252c11524350ede8038ddd0032217418f855b02fa12946d2816d1b92099c17c8e3325160e6c1db8d608ab70a2400c92b90c3e1894aa9824723f60db41588cff1c3a06ecada8d84894b006442e90071bba0c7c0be8dc9042e099c17c8e33094a00e40f78d6102ca0e6c2ad44a5830e385a18fce450c3e189407d80ef01ea37dc6908cff244a47ec9178e1d1b920ac4318417d8902255200cd0071bba05f46b08165255a00e4026883b19062034073831f0032391218fc0fb01f237dc6d282892751006641d817d190635846ee886711760c7c2528499094e391c7218e4d0b1a4d34325801908cd0c7e6ee817d1ac205949568039009a20ec641880d02261d4c3b087590c421d2c18f8e472ade10c4721938f038a4a8c6fb80f725490c7e6ee817d1ac205949568039009a20ec641880d063e24f49518df701ee18346d24c839ac21884311848112aa320c72684891c8611e423d85170b06392c69081e91279320e1468c8292ab187c3108954863f4aa4725417d82fa0edc6fb417d863e38cc0be8ddd009a00e435786b90c42188c18a8269061a07d40af8159004e4874642808701ba03fc08184791b4a3914721816d2b0d32160be831f1c661ae43578315061a07d40af8159004e48746ee8269009a00e430f8621190a36940b691d2990b05f418f8e330d721abc18a830d03ea056401380e502be48746ee8269009a00e43a98c851c8e484c0b88517101a12447224c858d5e1adc3068c84a43b1d4c07380fb01ee03947228da50a2e183490951d3901a120486a95fd1c992556afe88a8876f0a24a22431f9bba21e41db8df704d2255472280fb063e473e30f86210e1a1c4c3418e4c92ab37741db8df704d2013401c8621239e393486a91d3101a03dc4aa51d382da25563088da4876f103c3a986af076e1fbc2c043b78512103c0be8ddd009a219c01c862112aa487472683b72cb609b47238171101a039c8e98e450e5a043c96693831c86192c12d841317e54b3635c86210c461264b048479220605628e9c0f901ea03bc6d28cff1a4207bc8e952b181ea2032956c26904da37dc92f8e4ca553160c31086230b1616447238dfb1c854a8e0e292a31a4204046c281c7254b47846d252a383d2392a950c04d04da2032949d25f1c9a1e8c3078e46a52300dcaea528b809a372495482172671487630f86210902435490e8e4ca1ab120486a8489250f336c721526f8ec21d2c64d838128c5499e0899318a4bf187c31085aca4870b748d5522f813e54a2912c09f01813ef630f86210d063ef4386831f1bed) (ReplayFast.packedGroup 6 0x2dc1c383b100d5054630f86251bae47ec453406b816e0544136820d070e0964035806704ca187c31290071a6a33cc4539553048e0d2c15881b508b9054610680b700d6019c132838704b2187c3128d4d02a2554c123834b06da0ac471881b708ae343422ecab52c39115e1c380b70763054430f862523f6401c6eb420d816e0e1cad88151a00e229a05bc0191502440489482590c3e188c05b8e5b041a2a1c6828d8b02a2566c6b3420d816e1174728825900322a048808e5b01f239ac30f8623084e351401c948f10aa115c275820d1a0902de00c861f0c4643b400c8a812202096440d8a81003244048948387016e117457a83b104b205d41d38c83190a2a345d5880d00e24ae44618ac11b0e440464395b112f63624043808d0a7e140c6bb8d110e1a1c4c6bd833105ee0ac43378d78990f350c2808d4a97570ec412c8175074e2a3403888c317553216ad7801899072a0400c910122520e1c22e83b104b205d430f8623007201c440888c310aa08345438bab803244046818d012c0a342a106c259036a083257ac3b104b205d41d380192202187c311845709d62e9c546880d00e24ae446185371a063624560c1ab2c592a3601c803b006e2a3467343b1a00e0ec21fec1a907f9206e07382c7174e027cb27445da28a006205bc0190c3e463c12c80191502440473180f902ea44a430f86231cae013c40d8d0d006e2bd4406807110224ae44618855040a07144bd8457010e132405b845d0a6e024469584fd01c9206e00c95af15010e1e00c8a810c3e188c40d838715822a1c68643fd822a0ff2560c0191502206c1c3861f0c46115c2758d050f4633e240dc6b90c3e1aa4310862504ca206c13b827904e609b46f68dc31bb2091c64d91f89037099431086251c3609ac1318dea870f09641c3801915024404894881b15ea096407880370032187c8c78ac11cad2bd612c81ab1b29206e12c881b15ea06ac6be4af580322a04880881b04b203c401b8387225245147068ac1809e4b0a40dc25901e200dc1c380190c3e188c3d18457231e1324728948f1b16206c0d58ac095030064ac28a8095870a348c24ac1816e02546c54a8d99e256c467c4a8184b20804309483580a620d24bcc8470635255607b80f119e9249e0ba81671acd232e2c688128763013c0268dde870f05d40b98e10858f03e4ab64259803209641638387076245ac86b80ff0426232c3a986af0d6e1d7c35c87610c4207cc0f783dd0b56477445486110a3e363472f8e531c7239b47148501078e301246ecd8b11ba3652465d0d701fe1d4c35786b70c3e1aa4311821303e618443f788cb1b56489464348dd8f4635f2465c6b70c3e1aa431187f9040646ac64345fd999e19b43358ccc8763182412c4387876209643048d2684b30ec400c861f0c46345cb2a95851b7a232c6cb82730076014402286210c4a36b424985fd22d636c412c8d9b1b8a03ec46e885f16a2354c08f923f013e3cd4a978d99070e47fa46ecd73103636d430f8623150e115c67784c9012a4e7212cd16b1b5a187c311825901ea33bc543861284b3232c17b81010bfa01446cc804d1b7a36b42498d9704e600ec46e880f10da249c6ce8d991b7a09cc30f918f2b3643fc12c8d52924f36f42498d9704e63664026803b11ba203c43682170512481424b934d1b5123768b58db102d650ca2fecdbd1b5a124c69888dd19de03d4493895502de05c46ce85fd1b6125564658d9705ee36640268dbd04e600ec30f8623101a4ae46b990ed2cad249e46e88cb0d5e1ae43548c910e5e3cd41748cef1a5e2a0246ed61709d636d2465cdbd119636748b587a31b61232e6de95851b5a187c31282852aa656c4123834b06da34c48b58db102e236d446584eb2c2d232e01c8d9f0562124c35c86a919de0bac07a81bb156a4a8417b8d989057145c88343b1803218841d884fd220e25ec24f817c89c7104c2c04453812646f21d8c3b109c6114a291c6af0d6e1492229c0192b0a006422982c7858e0062229c0cb0d5e1adc22985231cae187c310882a89c70ec406580190d5e1adc30f862108b6138c16395850a46398c415cac30cd62b02395c61f0c421cac94b44e387621adc22d86af019614ac2918a9a8897041422543b180320ec427195af1b69138e6b9861f0c4633bc69781b322d6367c6d88ff72caa37121d8c0cb00321abc35b83b1119645ac88088dd0a462554271959b115205f461d44e38032032c46588dd1056255435b91010d5e148c4938019220245ac4bc81af1a0a340c2718d0a92f30064880916b1a86352c6a284e38a06138a4aac8dd22d61d4c3af85a6924f34040d78d4091bb4404229c6af0d6e1884229482b8032232c8808d890196361c2818d870d6e006488086af0a4645ac6c587530ebe169c6c884e38b1230ea1d8c0cb00321abc35b862109c60ec4229c525220d0ec600c892709c6187c311860911ba128422984c91b1a078c7298e5f01de0ec441588c32c09237630f862308ae13247338d8d03c6394c72f88dd23220ec2493c61f0c462a1c73644e38c3e188c24f84e29197323c4bd417d82fa39842818e54915339a445485890b16358a454ce510b22359a163c61f0c4659520bec5050a0e393a012c49b19b50066724817d1b0a006469f959b1c9607340128d61058e20e442886051c8a03e410540258032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19600080651aa601a400c84370d6e1aa43088d6501de343c033961680cb019430880b6821f37f40768d26816f01a405b8019086e1adc35484f12c2e397c0778d26816f1824032409d85ae1032033c60909e1019603480010ebe1ae43b0861f0c4a01940338dad01de03ec68b8d9b05ee026c8fd922502520f8c05b8acd1b3e389c6628b8707e62a0a033c0011ae6046408780011ae601a401f80e7003210dc30f86250136345c8c180ed0132366c8fd84571b2e32f48cc806700ae0c7c24c956f03ee37cc6628b0680cf00640008da9084a016c033803d1b3243fc10b87fd10ce095a032c0690002019403380e7003210dc30f86a90c4a1d2c6b98119013a054c04d8d17230603b46cd91fb08ae365c65e8179040632d427387d70e5a243c198827d1b3233140a3886b087905e66b991830c3e07dc5ae4153813a043e0008069004e18e46da409d800201a43af87610c3e18946d680ef01f6345c6cd82f7013646ac8fd92250252080c04e80b78ec21d2c1bf81392b5502765668cc51c4e2e2a04dc03f0c4a188c43e4069813a0004034809b0c1a17fc6da409b81ea00043078dac80d31d4c3af85ab013a000405b809b021e054c0348d530c0e35a20a9cdb10c0e399a087c019086e1adc354860509f101a607980e90002019403480190c3e18843088d171b3636a422b82f7084a163487f8467191a332c45c844311da16ea04dc0b7013a03cc07480f50002006421b86b70d5213d46d68d651c9e348c6fc8e5b05ee1634087809b1cc1043e6f086b70ebe1ae43b081f31c6a0f946c485db07362ebc549819717a9026e034809a816f027407a80010ea61d843ac86210c461d2c18f9653086202dc6d6409b8136362205bc08d1cc618249d49582813b000467786091a0d026e2c580190c3e04640ef8745168e110c596400180d2006407880eb016e00045d38ce508ae0bdc6868cf301363404212864b013a33a46758119038e043c233949b2af1043e04d8d010b22342a04ec00101e202dc0758ce505ee33cc5d384571a1a026c680864b00a200643a9875f0d721d8430f862119d602740208179021e33ec1f18bf3078e33f40fa92150b4e342c62181cd05062d643148cf0821f000407880b701d6339417b8cf3174e115c686809b1a02192c00c861f0c42326c678862918d902760788001016e03ac67282f719e62e9c22b8d0d0136340432580190ea61abc35c87610c3e188404e8c9b19e218a417c8cfd07ca2fcc3f784e317bd02766758ce703520bdc67984571a1a1ae43b0874b19f60f8c04e8027021e33f40fa933f1a1649bc1bf8d33039a298a087c621078e072c5f98a670c96037c0878d00813b0bdc67984571a1a014431082f919fa0f1c0e5897f17e6299c91f864b02ae0c7c6804001816e03e430f8625007e47ec00082c7244a373404f8e211b12027441a82f91a8638d41ab81cb234d027607c80011aca02dc16382f71bc2489471086b90ec236241f181ad05f20edc71a400181d600043028d268137145c087400180a200fc04f923f016e0bdc22b86250c3e47ec02d87530ec2188412c800125020be44a0809b021e054c04e95731b7e372c6e385810c962fcc2098bbc82a7044400c86b70ebe18846a78d551aae358c8ac8639042e10949a68bf30bb2067c433410f8c42188c279409d8032026c314809f000202dc9408051007e48fc17b87530ebe1d8430f86210e9620d40ab8ae52ae60c7c2c0810f013a352c69a81531a81027604f92810ea655cc2c087610e961d7c57280190c520714028803f247e044417b861f0c4202741ab92251c5a376c70f8153a55e192c66a410f8182347204ec06500ce187c099882d1066211443095c9046635e46f48011255e068a04dc0b7013e0be412c8051007e48fc08882f708ae189430f91fb00ca019c6b88deb1b2a375472088351a9a06a4396845d026620b4419886510c210f48ff91c50562043a000c25900a200fc04f923f022202dc17b84570c4a187c8fd805b00ca01a40338019007a1d4c357861509fa145c1d881531cae35c46f58d951baa338c212883505f2073410b8d4d0fde39040d485810fb61f74396845d026620b441988b9108a1fec4308463013a026c00095c90b1e17a4488862b034a0f2c40b445d9a9a189430f91fb1baa0d5c567890f1c61054e31280b70c3e47ec22b809f00a200fc91f811104b213f428b83b108ba07340a9445d85ee00646bc8d771b0e4e6c10b88c110da4d320a9c625016e187c8fd8457013e014401f923f0222096427e851707621d843a587530ebe2b9417b8067003210dc35786b90c42117417c87ef07ca038c2c0815319ae18a47fe939b1b8e192c4608bf310da104c12d41538a2e014401f809f247e1d4c3af861f169e17a45a385a702a6150462183232831117631c8d68833f006401e861f0c42085c31487fd033e33521d8c7610e961d4c3af8ae5016e0bdc02d8019007a1ae430f86211bd2374c6c88d6d1caa39cc10b83b1084a18a4325939b16b2335445d81f50ffa0f940cf8c2088af129c39543b183960be471e4259816e027c028803f247e189430f91fb022218e412c4387884a118a12cc0b705ee01940338dcf1bca363410b81c705f238e41cd820dad8e051a05bc0f701f2346c4aa8df9013e18e46fe406b890a49c200cc01922d6006430f86232caa) (ReplayFast.packedGroup 6 0x15cc2b883bf1efd08be8ce83f707560cd4b90404380be069402e87690f0e1ebc03e804500fe08cc4ab890704ae0ef40218a5713d6273c1d583f706b61ea2021c257046625448c38957120e223411781a500ba1da402180450a86191432187470e9a1a9c36c86e3074227041198957120e069402e87690f0e15d428587a88aeb017402f83f700fe01f412b83bd046625644638957045e06943b487870f5e01142da835b13da27944f789dd27f2277c91d897c86b7221c1d5833529ce0d6c2bb8e0887431e1c4f18a591392296c33183ab066a49ac12787a9074216cc0a1858b0b5629522a1c23312ae241c02e8769034a1e1c33387a70a16270412bc23312ae241c4ac890900ba017c36a81a50ed21e1c021804500fe02041a5801d04f6095ca4e86450db21b8c333868b0f4e1e941d385b305821d8c2a18a03141627ec2da86f10e2a281429794ff13f9150e0bb8035033a278c4b689ef0b6e1bc438b84a78632551a12bca5713d602b4504423380ba017c36a8769046508be02e805f0daa1da49c4805d00be1b543b4822f04671f041f38ed900ba1da402f86d50f8201f403d807f010225da117c1a500ba017c3c387af12ae08cc1178a328467255c4838959123a069402e87e10ed21e1c3d38947071e2762117c61900860114333866d0c86191436c801d13de296c4e983f71795017e4d892dd14760a7c0d2805d0ed200fc02180450de21b1c02f82e92b4a0c541f3894512b2242438b86670ce2190c519405f8466017437586e514662dec508405d834a1e1c521805f045e1ebc03e807b00fe020425389c1143e28444d8825700ba28bc4c187a113f1129e521805f034a3b642008405094e26ba02fca43045e284402f85430bc64bb44ec94751475095e373803f008a095a2a1c5431db227022a1c543138210044fc4543834a06744ec405f80be28ca12bc4b90bc213e2117c22f00be28cc119844300fe01f41df807b04ae2764056854305620cc42ba83ab138209ec4fc4575807e010c02290c51da60adc87b4543834a110c01f8043015a150c37895f713620c5414f86e905d1150e505805d136d095e96e89b10466150c13d82568a87110c03f807d077e27040218045045a4314285c3ab13b1094e2bb915c845f29743b681a50f0e1ebc03e8041007e011403f89f304a609ec4ea83bd045e142c7698e8319ee15d42bb93c08a172974129827b045e01fc03e83bd13aa010402285430a16010402291270996182c895454394ba094c13d822f00fe01f41de89d50a86132c020898d0c0a3e022a1c041008a142e4c68f7e89cf17a47e944e5895e4d4a1acc3ab066a0d62271c04b265909ee19f827a894f06744d6446f8db2191a233c6172579118e36988c888bb3d9475d81af2051115e36387c48797078c0ed8fd6878f3c940ef8efe876f4094a0b8fcc876355442e443779ece5b9481542ff9d0a3d840d58f4e859705cc7c142b381c623bc881425f8f3a517212cc461243d06960d2823304af27e405689d884a727cc0568a0e846701f403d807f0102287a0d2c07d00f601fc0408a1f034a08cc3de825325ba4f7c930875704f61032129c773083648045138a3b0b6a3e5c3398a3684670694384841b055201f403d807f01024984339801f0616290c03d807f0fe2100c198405d88060172117c9f3075627520d2c25313e904063b98b8481b329fc8eb406183a606fa02fc77d26f1017614f86e92b49016e02a80510d7e1acc189405980b2266c2f9899680b317dc2fc8a50808f040c0d2400980923c2c0268fe305ee011c35680d92392040400482e501fa027c4b0400b92f2082a004c101008e0b8c74e86e90dca1bac158800b009a3f8c06c91c91fba012478582f71fd60164004805b00ba018402f89db147a0acca788a351472291450987970a8654149224101809a3f8c06c91c91fba012478582f71fd6040415b91ab1d39040600580d900923c2c0268fe30606011c353885b136a26e408089bd0fde1e748f1866d20390406026804f187d002e0268fe301b247247ee80491e160bdc7f580470d56002c004805b00be35bc6b6870d23aa1b7436d94191d3a0adc18e89bb10f621e442f92b9045e02d41a583f9081a400206cc04d1fc6012478582f71fd6011c355885b1ade35b432d901d01b2475436e86d9220a50647ee8e9d056e26cc314900b01bb125c99a40d990b601347f1865b203a012478582f71fd6011c51e8713202a040c24c85170aa6139480c404780923c2c0268fe310b635bc6b68047010e0404081901505fe0c0c18280d901ba401436095db26124074397867304662efc5308417134108ce11987131fd5011e0248f0b009a3f8c42d80471ade35b417f82f706060c1459e82fd1fd6401436080e50956576c217901d04ae0964397852b0932144c23b865f04c219cc12f89730c16510a12fc85b04be27844b7841308e60b1c4ff425f8092013c28588cf12ce257a12cc85b085e12ac023897114a6096412f917f04c219cc4f8803314c2104c50682c7868e52ca12fc049009a013c237970d14be298437b837684b325c42178047261211dc32f825f04c2023ca21818903f1095e38990150c0a4062119c04d1fc6012417b8f0a834b126428b8552834750a40cfc01d06e905e63da87bb0811054e1659380816f0d547c94069a7f22fca033c5ed1209)) (q (ReplayFast.packedGroup 6 0x73c78b407b852a1b5c03d49ad86024c2c360421d803a0cfc200821c9343131401949558682091a422c56510891e9e26189548b0b1e2c913890727d619342c287a4874f1dac47a89070c5e1e9c11583a706fd26360dd8eb290f702cc0988e8c90ef0a1c146838290bf0db4122401181da21ec43b885f104224a400880ce91470a2414282e4859f042416782efa40e0bba41ac03701e649c2403c04b194e121c99547a98722082c654881a8e770f8ca5a8761068e208a294c0f90f521e9429492a68d2f1a6c34b97628e6317c42e4420d8e621cec41a400f84d2201c41280cf001e0044106473d83f2517c0fb469d85060dfa1d8c19712d2228c1e7874307610f463a183ce87630ec41e8873d0d39260e0bb95d492ff12bca8a932092fb1fcc593497ba77625e427593ce92f3031c064802727f5127e24f855292df1dcc4b749778dae50124b9c20f0422023a4b8d20d2b8125be2ac96b092db07740b48391103658948f5496182d605c47a34035806a2b724aac03515e5112601a8448928f00d45e3452d806a14b2411c0351045250601a97b2889b00d42264937806a589a496c0352ee5159e01a856688e700d4239490f806a546a482c035249523b601a92be903f00d440f4837806a20da157c035055d233601a9274919700d48d748c9806a4c52460c035262d22ee01a92b6917300d492c48b3806a492244bc035247d21f601a918090f300d48f74867806a477a019c0350065023e01a808e90c305ac465485b89963a6a331d4f90cc6250a1e2c6cd0ed64e141e29256908b1edcba3432b806a1d741a383450546208a0fec2a90f7654dc189830b014e1c944a0876105e5007e37e85470712498c07186bf061e0c4c9728329065611b400f820f02aa07f241ad31f0b9120b63af87550eb61d34bc3481b82d2051a035c04f00d5205e3d88a968ffb179c58447fb8ec62f12316c03b0c591fc636796e2875f1b141d747dd8ed6285a3edc77315ed1f5e3b98b74822f007408b46698cd200623eac75b034508be297822e852f1eec14b47a18d6623323cbc76d278515fe3bb857e85271b3c149478f8ed23ad23c1c773273118563b586148aeb05942ba43b382060eca1c3c483070d12960d484a48cb30a0432c40a9898202a221ec26708791e0620e892c8e57178caf4471781d21f5231dc01d0c750dfe00e837e870b00741c24381803a0e02387c01d0f05002602580088db705b45574551803a1542368c7b32cb91a963b594e28d3f1c2cb36454d8f5a1532349c6e52b6d1a464bd91f08d0f1deca0a467d8f621e82337c6ab2e91198e3b794de8cbf1ec438746398ed65352315c7812cc5189e3c3947e8c2b1e1ca40401782d6005a2ffc8b300311786364969e8b2b0de433e458f84ea570a2bac113026501ae07c806a88cf119c1fd83f916c115ce1f98cec8ae3100c1ca454388020e52294c17502e61ea2281d00f0a064052285c541264e14845ab9494870700741c14509857206cc34344a7838e0522233d31115091106089938e87ef060c9aa43bd806e03d440743b38a2e03921d0c087010a1a2a1cec0e30e1610649a24389806a1c2c3cf84750cca3f9c294826124b24c540ab85b086b717cc2fc8b4486af122c2499150834706140d14351ac560c0c8db42bf963a2c5c15f8b25162e1b2429786f3165248f44b389090e2a199c46384ad0ff20ebc5909329086e133215fcb250d9214bc37982bf12121c543368b230f364f7c160cafd161e02b458d42bf964a1b244ac87f3164e0af63b487be84f7157c2f3951284af1bcc48488cf0a5e1652119c907111a1e341d594f9073a199cb33422f895a1bcc28441a582d605a489640e182d60522054c2ab01c202a205bc8a3251a20244ae85cd0d261f1204bc7732666558a040c6bf09e901fe2ab846680fb06d40d48ea080bf017c89083571f1101ee3d886a480cf1bf42a394f480bf0d4405b405d8ee617b45ba404595664622021c4431f3501063788716807f1b5c93c4035834a01743b4805f008600d44f1819d140609ec4e4919d07ee08b41d58335057900d6021805d00be1b540d287690f0e00d4020896d00f6275c1f88295266225644ab891310ea241c220807d008a277401f89ef0de219c49d587a7247205dc25340459226185c3d788e50d2246ec6d189e50cce27b49fc89de807f1da401f80450d3e277c033889713cd01f62208907052a1e1c3d78337045a4c041d996d3057e34e203dc0410086017c0d2805d0f0e00fc02282a904f626fc8ce822d12b21e3c48989dd0da2186c4f686710c421c144f789370d3e279c9b789de8083017c02e807d00f601fc040804112ee010413d805d00be0fec0d2819d12fd01060d287af00ba1e1c02f80430c2e08bc0ce876925de25644ab8913008208ccb6989390aaa155c2ac825704f6282c5028a07058227f437c8097253227ea160c03f008a1a7c4fd96cd23762fca12bc05d034a1e1c02186170f5e017c11789c084670e9c021805d034a4bbc4ab88df12b2244c3d7878700be185c11786d50ed200fc022874306660e2416090f526ce274c37c89c70d3e538c4e24041808601740d292ef12ae241c3d7878700be185c11786270ed21ef43d392c70f525744333804112720ccc11982c10f0627444e5888b27f227349b789c6846701f403f83be808301f4020804500fe) (q (ReplayFast.packedGroup 6 0x2f34450893f0b82062c05a413386960ac41698b0506da272c24189df140a15bc450893f040a044442992b9105e04cc7cc8fa121563a32075c7f308121fbc3db81a30c1e182c300870d086655cc14f80eb0d820b644ef88a1057d03ae14f93bb08b22824307860b0c021aac5578a0f06460bd417c847d2cb6285c0758a6306ae2814509893f25850a6e0c595bb2cb502d61a58a050706284c102833313ae214c1e692b910ba0a6c49980b51d8910ce3f984090f6e0b341698b05139608e49828433261e15b44d04901879624047df4a2794d2277c450ca6714ca18720e7c1cf078d187652181d3038e40ea23dc2f505f259e423d43cd8c3a0f34450928d12ba1f145708ab915d2197c56942c985b20b22139ca27146a42ec13990fc93bf2964853493fa5f23d540d58e8c85ff24fc17f89df1d3e3d22636c07d1e95310e75181b51e9930fe5348c21961e0fcc5934bdfac063b8c0da8f9297ab06a40d58e909797562c5424addab9a2b7438990a7148a27e25e3d19b01852f160dc8eaa975f423c75e81b320552eae7ea909503ba40aa5d3c3eb07f22fda036c0bd017e01b25c3c383170d2e2e1bc82e8970f30742044b85a16a3bd40dc914296eb01b40614a759f1606a482247dd94ee29d453887dd14d92d7685a9143036e3eb25acd0770e26422a5abc6ab275d1ad635386b495172d5c5458f6696af591c0dc81b71d192a2e5458ebc969f424c7b581bb1d812d1e338866d19252cb65418b09a16a41940d48fac941f4d6423b4a05940a283a56ecadd160f3dac76081af205d11f624d847c960b0b349d04afb835e3ae2531c3c714c642d257bc17f12d92bd633987092ef119763868683223111de3db967904a211dc32e4af38dd613da56ed2f91f592b3e362876b29e64eaa560c41525a92ad65b18d3716c92ace384830c910300a4052955685c30b844404aaf8d565b2250fc16d02e6287a54bca831f492a4e8548f210a0e42821aacf7721f20d5485f4a8d8cda19c466e4a89931e570a53fc6e1297d282601c803d006e3a1a241ca0914fd0d5e33c835722d2120c8ab4a8782ce05cc7fa4a0f941e3d040b48f5e950719c465b4a5f9506297a513ca35144d2a0e0b381731fca1c4c7fa4a81809a012c7e24a0981ee282253fca0901f603cc75c4a6794ce071c0e6901c94cf3f0c0e990669383077c7e841cf879627040e78a658e26291223dc521093611ea531c6710cda2d621abc48506ad284e509827104f24362530c3910736438a0f3c9dd03cd297e0b381731fdd29760948896839f073c78c4a5baae651b2522ca45038e073480a4a59a0f61c4c85a4a57a8da2956503957294a7075c77e4a518d161a0c143970a88f71c1c2928521097a11ea035c0f9040a215442b881100d60d5a522d05d03a63eea50bc04b142d276e38682be876f03dc07c911483cf0edc4ed8f0d03ce3eba521cfb3039a3faa51ec1c703a2074c8284a3b9fe607347da4a0582da281251bc3d70ec928d613b826f04ea28bc8654a27945e289a519c04f00964042517c2652a86279a513c27104f2430a50fcf730e263e2223bc42f08ed285e027804d1fbd284e86382732261015602a827d011d28464f8824101b90b2e4e482ca941f05bc0b681651f91283610b920293bb276c4ee81d503a23bf2437d1ed10dd282e141828906f9282650480f101f23b32504ceb101ea41e2075c0eb141203d40778e7494133ae40748f2081d703c407c80eb1cf1281e3fc87eb03f128160b981671e85280e02880fd011d27061e589c093ff2c3c2098b2893fb07dc4b681fa93f70a0c1448382857f0afc58c49f98ce22c824fac6c70ed247924f9c2ab26360c324f8c057092e023a4b6c7b702ba1faca624861809621820e7c1d7039e407245ac17f02b9111608c896c87fb05b4a4f83fd1066003445a844486a735cc6ce8d310702367c1a981b1150913d635486b709e927be0fa93be93db3aec0d9902893d727ac87d826f218d27ae13882752181279e4f389eb04ee09a487249eb93ce436c13690fc93cf09ac13c827521c1224e0bf8448912309e4b73401584e20e44a168891112620e442e8015028d2796b1283b48ff70d1c3fd493f85fe06e449f49e38c3219b433149e1a85e2a124efc1b1036639fa17fd2df05fd27767dc9025039e3c4a4edc9db03c2072c0ee8efe93b70edc0e481c71e0921d657d887514c90f2e1e383cb038e073478549d9952a29a40cd8aa0878f27641e583c693b33c347d781e92059275e19f8a949293465c14b44cd8d92242446384cd12921c524eac77b2805274e459923493a3157c2f585c8939f0a7c4e6c61f0dca1b0247cd1b5230e0ce420988f893970074ba249c982e205d40bb8f5e938f2c7459485e9163d20c631e8831241527161d58bbe879707241e549c19e1e407c0e78fb2937f185c11695f48eef1ddc3bd8a88937b42547ca81a9209d21ee221887b16e124060a192f3038e073c78a4875832e2c12388cef320c606bc7d542c381661b2c14a84af2d22065c47e8901118e21d494684d105861c4436849bb80aa0a04047458f82e6163a1d8c19707d652a41d845458a92151404749b994e617c42fc8abe936f17a42f68abc8c5344ec7c88577227d0aee15d862916e126d6071954480f70fbc03d49b38d5a1a9c8f349b1807a00ec01b8ec2935f065cbb646d79f82) (ReplayFast.packedGroup 6 0x2f7c5a7447d97aa11f47ac407d98da01f40d58e8088fb06d4757447b95522a6c54f847b154911de0d481b51d4d116635486b709e102d605a8380889f2d6484940b592aa0df2035c4452211017e38680b500be180430787f300d60614a14959b0b820074b1d84a909424d642278a231506295c85a81f714ce0b02035c60100be1edc0358a2322d6530210cc21918a501ae3f9860f0c0202d4386806b0cce12a40c585c10f3619cc0bf8a5b083e112213dc76904f5112648082ec80d7183c30080b500d611243f58a5b24c2107c16093ad12011126307860b0c0202d402f806b0b66509c22486b30fd201b452d84a103f617040bf81e70581112633987f30f6e1fbc3a3844915062d742194449aa82136ca1a43b78ec21d7c52e42a1854221f21a9c1b120550a6e3b08d1d06a5017e05a860b00be0614a9d829b2c2e14821a7cfd9216e077c81742bf93d2313a14dc6010c1e1c3405a805f030a17042549359069e2a0c1db90b50fe616cc15f844904560a6c05a87eb14b606142e0935915061fcc38784a90c1e01ac3db845906fe1d844b689fd14ce0bb222cc1850b8212a4099897108b2189412491e8876f0edca9681f8869f4eeca14405f80be182c12180b52c2e1c1c5e342ed96362c744418b2680bf017c3f687f30c1e1804386860b0266090c05a806b0f6e16cc061834f00560a94051961f139a4fdc5ae82511505017e14d805e857f1e2c3c48c5a80bf1c34339818b0fe602d403585b3057e296c3ab87850fd20e041768a830892017c22ccb9d17262e5c0688b94857f1c343078243057e02d2176c7b70fde1d1c1769540857f07ec06182bf004e4a140f343b7a94a0afca3681e685db11641db9434816b01ac38685b30c02182c30787f3016a1bacb3084fb29460bb425092110b8211dc0c28a8b086511ee3b4934888672aa45ee8aa4816b01ac3f980b5030a17049ac843288932b3c6388c59189a03646174433830a1704254860f0c0250a49dd8a83170a03aa05ac06b0fe6183c3008a8b016a199c075ca99153a2aa406c8a9e816b1804307806b151604cc121860b01d6282423e85272d4611ec219848313be11244498163114202d44c286790cf649ca293c7f30c1e182c30085b3069f2a6454d8a9d15522a7c350852f0f5a155c3c58957214e45cc72e905b1f420d3c2fa91a688fb03ac300806b0e1219cc3f787470eae0a6caa083811506450c8af913128763eb2075c6010c1e01ac54587090c161284b18801304a203aa007c393001d10ce2908e0f05f22d5a035c70d00d618840c5806b0c42187c3008a831ce10ffe3108db91b3a36a46a98d9921fe16441c98bd6879b2c8c5ee897c876f128442c4133811a04ca16cc07900ea170205acef522ea45f48af86db1f5901ae30786010f6e1c3403582d105c602d433384a9031617043cd867302fe0b648f98a5b083e0d5e4808b1b12fa220c58e42d98e1a02d40c5806b0f6e0b8c38092070486030a05ac06b05ae1fcc307860b0c021edc38680b5076e0b640d181852b363fdc3cd85c12a7604ec5038a83011a120401694c314c6197413181cf14be279c1ab8a8885b31fcc03580b5076e0b8c16882dd05ae0b641e6875705360e0a1e6c7f30e1e183c30586010f6e16cc1e687ed15ee13b45118a5b141e107c1ff43cd8c1e182c30085b32bca1fbc3398a5b0d662a0c0fd806d161212843ee85c102fe073a16cc7f300d602d41db82e305a20b7416b840905b21d5c3f58c1c85b3183c30586010f6e16cc16c817f079a1fb420e92532986283c1ffc1cf15062c243ee43cdabca19cc59681f914b6073c3ee42d985361fcc387860f0c1618042e084a126b209cc5418b0905b10ede17182d105ba1edc9dd94ad0c8610243a784ed0fda307205ac06b05c60b7405a42d98a761704a9d808d09020b649d6815d038a00b413189df076e0d5c9398a1f02da2a5a1abc04f009a43ba16cc53b140a277c45083b7040a21545198810816b090c30786010f6e585c05a80c30c86481c3f687010e0e07ec541917d20ca42d40e689da8487021c04185c0816b128422885c10056149a035c7f300d600743a393df081101ae3f9860b0c021c3405a87570fd61e6c0c5806b29462bcc27d83e5096e12846f78455048610220c5c4a90d1604ce04485c080d702d414d86010fd61fa43f9860f0c161d542ea879b0eae1edc2d9806b160a52b45c39429030a566c1ff85c1027607e416c8087179a009c08880e513ba0d5c3ee406b8eaa17543cd87570f6e1afc09983e5081257c422c818b030a566c1bc953b02762abc50989b10a42044417b8a1705b20d5cab48a8722ea299c0354357950658348a68a871dea406c53380f10f510b660fc9095205642cc7ea908503d60e4443a418b970e0b4c57a41338eaa17543cd87570f6e1aac35f84c707ca37c420495f12b960f94204813305d20e0c0c595aa826707e41698add01d502d630586010e1a02d437594a3292a2bccb3084fb0fde12dc2508af708aa17040448083083e4c1c099868b28f61e8417a82e88267183c305870d141e535c0e78b2316362c640688b1c816b1c2405a40eb953a2a7c55280d1153502d63db87f30e1a1fbc9ef8af7081202d425485c101124fdc14f95f0816b1fcc20487ef081e1edc0d1860f0c1618041f382b12776116407596a3026611ec2418aaf13be)))) (q (q (ReplayFast.packedGroup 6 0x206a031d1f700c5299e48283808aa319c42a84a6584d2439a323c6e50c8d298e0848cb52702135a52fd02d03ba3f5a52ed12f22fa1e8c8bc4447810e111a525c66d17e514c629895288e1f1c3c3b24723895e292a33ad42f267a2d821f5c3eb172501fe614807f185d15be33a8c4888cf119c5548b7707ea2e821f8c3f10ade2d941fd8bf687e32a5453e83f115511c7638e872294b31b7c92d492d883224b252bcd8f14ab36dc0d58d0894a72efc1d58b9e94872bf469b8b0e879316041e48bee908f338407b8846946f3e5482781af1dc925564aa8f691d7e06bc816495592aa3d5c0d58e8e92ab06d40d48eac86bf0d7c4aa4a358ee23142519d0192daa418a391c7230d81037606e88a5220d28be5d58a2f03a2071c8274a2f9f7e072c8014a27890a122c8a74a23944641ec0798ebc944703dc0788ece861b2f6466c425d84ba0c3250fc66b1b65285e5fa8d37177d284e5d983ab1725283e02880570a410cbe206832d865a0cbc0474a09882a2fda231c46312c5281e36e972e832711c40c94a05a49e1f0c4a888f7230e25324fec7732f562ee2343c3350d0d27a61c1840c93bf11c401949dd82f228dc20449db8a0a140478f42f185e20bec360456b8d8e15ac22b49d783c63c721a2c3450682101a146c28d2cb51b5e245862c879722e4b4743c787960f1c36b81d314a5270625a9306934346ac0ff44a78232129a440c4b51c1d21d64d08dbb1aea07946d043f790ea220438989c086571d8419542cb82da0b2a090c12107ed129e0b384a686b717b41ad485f82ca52da330c1050cc120c61438830886b12dc21a41938dfa064a142c28510bd1f563aa87d48e872f3c01a433d8e860cf2267c6c9099d27363d78bfe93971bbc6004941803a25024dbd003209e077c8a549a1934207340ec8d82934338fc0e58d9290bb352442e8db688f7481c23d498581ee03e4889497d880a46aa4b8d59b03ed25b67ce9057035e3ba2414c17f0a0a199218dc8290635255629085230b3109ce51782728007000cabc493f87220e3c7f04933ad464c1c2eb490b8ea61d4423dc47b239908a635f822911712406485862e916b22d44db8abf0be62b5245acadb15c6179c5634893a8da585c8d584b527c5220e21b8019060e0c042764847908e082a34fc69f20b5220685b907d0e2642a243ad01f205e1c4c813485d8352363a192caab154217a454f4323864a0c8c0474853a282418c0d690b286a7214c1a98f67035a3d521a9c853036e0d4a429cf8f211e06a482447e9a0c63eac0d490b28fbb3bcc83181ab21650d2671581ad1b1d089eb038349044e0b9a34fd0390e264192260c16d1f09031626080c4849b1b143658b70816b02d412646659df239ec0d78f148267199409981cd03a63efa332d02b1faa077c8594661ab0252c2283c50722c90aee88c82bb1d9d1976205840905ba0e0a323c23b0c8d0d3e533834e812f12bc04b45078a0e3cea322cc43035606a474144778c8a3d4423b90268c8b191423b81ab1d11191657d8f628c3b18747e342bba212430415d91108adf0fbc1f98b768a4f20dc1c244a1aaca56221dbc0bd076e11ee37582d10d8101f603e92e68893460c799443380a2530c04f83b685d71bac175437781920bfa1b3c1ad03523e4a1abc7570251090e16b95ee83cf24fc1bb41cfa0b63e840d490a68317567c6a1417f9f423bac0d7905a8267418c0e3901882470d9c9b1405f8c16079c3838133030a1fcc300824300be1edc2d9860f028204ec2ad801d005e048c09091d91bf6147c93286b70816068c32187eb086504ce305817f275a1fcc0bf81e700be1edc38686010c1e04cc93281cf0952062c4c0868d0ce60d5c371869e86af199c1ab9419081611ea0e7c05f0c02079c38387b70892499402f82430e1a04cc19886010c1e1fcc0bf81cf2832102c17f8a26839f499402f82430e1a04cc198860f02fe073c160447b85fe03aa1abc66706ad11261e684a0886719cc219417f82fe079c02f91ab079a18340848448879b46ac383852525ea1304063417f82fe183c0f3959b08f505fe3f9860b03ce183c02f85b30a4e05fc0ae802f024e04941e682ff0b824d6421944a189f6528c25a84a10d2210a428f45278c1e079c23dc0e303ed0f36383840d0816007420e973d23b21afc70242ed9dea06cc8a141e780be1804305860f05b204cc12181e7030a023c9ac84a909420f342ad870d066252943f981410276007401380e5039e0bb44298a830c860de432243cd83ce1fcc307870d2b3629520f3c05f03ce11ec8d583cc83cf4eb40f3447b8486183c02f83cd08934734013865c879b182c09982d90486079c0bf808f0942180427d87f30c1e017c293926508162a2a128cb8d172a02b45c441e780be090c38681330662183c2d987dd04a21fa43cd87eb0ade079c1e642518fba017c121870d0fe6183c2d9825114ae039493287090056102c3f7961f05fe0c0c332847a84a31fcc12886670fba183c300844884a31f7402f82430e1a04cc198860f0c1618042d981cf13b619848e6802b2c3e09441e64661a92a13ec88586610799214e53b8a7114de034453647dd8fe6183c3868a54801f05a400740818d5a02023d4d16b08b1068627d802b0976068236dc33f0c9d197645a81f68c872ebc3218edf03564122321c1ad178915be44080e489b7) (q (ReplayFast.packedGroup 6 0xfa63788bd718750c6e00e86e9053e101465586930fca0fa418d8c2b18ae273462c43e98de230f40cb89af1902538465143af8b021fdc50b807f0d4a177c2748ab52a3a1bec1f786f1247a5e2c4b388c724762ec219bc671159d01fe03f839f0fee1dc203fc58100fe0cdc1d78c4918ae59bc2f68bd8875f1bc44d783c8866f01fc19b83eb0b9d0cde64e8ba50ad63282161c3ef05850c6e37885f3247a259c4b188c7249a2c0c6258c2d095a14bc26687f118c501fe2ef86fb00fe101c33a9733072a0cdc624831b18550cde2f9914080ff54740e2807f0d490c6eb448c5880ff1e1c0ce86e905621bc43d985f3247a259c4b288c7119e24242e6833700fe1df45d886c9095a14bc1f484cf0a1e369c13b80ed06361c5a03fc07f075e2eea351c5b526d919f69a396ae8c0f315c0cb84b10bda1bc45b6926b12ce258c44e86d08ba717cc91e8963249a2c0c1e445cf8de22b5c0cb855f0bd24b844b1924d113a173c5c986a3272d17360ce8b88899b14bc266456b8f0e19f2269c7f718f9082639982088567566c17f40b7816e086214cca8d19bd02de14c80b70fea57cc159841f2ae619cc3c28bf317ea2f9c12787690b990aceaf983f3083e55cc33987550f0a174c15943a389a630a2159c3a30ed231741598c5a874755cc3c2841f0ce60e8a159c2b312890e8e1f983a3231a25644a8891d11ee2afc633824f18c90e8e3c5876907e630cc5d88c2d128a0ce45e340b78b020a6405b854707465a741e7c3cf17d90e8e14c80b70a8e5a743528c0b079102de05b8bf9016e0a646308677178657cc61b918d12a223dc0718c550f325a442078c6b2d3a5a8c30381fa816f02dc5fa8bd518b902de14c80b717da1b1c2b583a312c6201439b456b8f221c2caf987b9097e2924b4e831f0ad60fc45f58be7139e2dec5f8456b88c65a742958a4900ae12fc38580e30de21b1c4a2972912b2103c4848719062a26d418782a7055621f205bc6f1016e0fcc2b58bcf189115ae363879114925a7418f856b07e61dcc52088f9176915aeb4e852b1492015c1f986f12e52103c2b58315136a0a9c302894687471bc41d140b7816e0fcc5e686c707e61f1205bc791135e57cc20980b68e6f1efc231c77317d50f3e6058bee87474b845f742b392b22474127c6ef0cda5afc326824f08b60aca05bc3f3074631ac61b855f032e25fc05b8737079d0e8e1f9880b18ce30b4231923285330a643fa83a28b9b59d448c43a385320e8c2e68c7f0e722fda065c4610c32157c94a87fd170e23f40658291123a1d24189473998d2317c6528c4525822c0a2e6c3a30b9a1ce460f8c19181a19dc5ef473997de2fb45268be88b9b16041f985cd032e302c61d87c1176d17361d183c88827104c5dc42098e7e1ce43a082090b991f062f683390826226a1d1c21907462fe4a8e87c111e62fb45f48be7081e1e443b485f30da64f62479c6ff07ce55341f847c197da2f9c5c28be8887f17cc299423b847610fa1d1c3a318c21a960ce8bb687471604a8e83a30be60fcc29943a387e6309c369918d12b2255c4a8891311be23e41d187c11426155c35280d90f2e00745e98667086e5d723e0c3a30ee65c043e0453392be13fe90c9410853308643fc84ff17da227c1f9841f0ce6316c3778c5b18762894514829889ff1fe427f853317ea1b1c5f7827b17d114ce5fa841f2ae619cc3aa8bf325322fa44e58be689ff1fe451a845f0a66117c1f980ad11e613fa299c3f3176614cc5de48f3989e14ce3b488f32a0a251227fcc41187216d45ee445f8f3655ca14cc6190f5a1b1c3b4866d0f1225144fa895912ae247448489072d7e193438a96af0f4a09a422f853309fe05dc4078911102621b414c80ad04a910aeb32910d005600c4215887c97bf3964404895b2821272e29789ca97b346cc9354bd7935e30f25eacbbf18a2104c3cc4bcf8ee65eac5db4bcd92a223e45db480b8f22065c2f4880a978f254447b89570f5a157cb414bc5a6c259da5d7c60508ed2eae193929f23524754b0b91c9155d08ce19a823287a30f44b4b4a598abe179c5d592948b0b5abc1c58584854b12fc70742a1897e296415282a097572024ba74b878962488c72c4b85af0a46325b8cef30fa63b825aecb5d246123c607788f11ed9205e4b289632796205a4a4c4b512912d8620c8b5896bb103c5ac47758eea1a125acd51f121d095e364825684131ecc1044b03832e2c0a55fc55f1d491d2612787488c8b191455f4b4f8192473453184ef09da1b7405184f0965b2cb40d681b11ed52cb67ac81b7205d0d9e826836721252c2638595fe95f7098445c4af7a14e416c0d58eea95eb34746cf4af383ce1f4c17f4ae981c61c2c19193e484731024205834104720e0a570d6130cb92b765828382957f3d7c75981af2041003e076800e89731ee435586b3097257fa536d02303be3f2a4dbc9b714da425a55cca6f204a07ac7d74a97893a356c4dd44f5803210dc27a48159506205463748a391460b941b983c0951709d4a784a5f8d561acc39749b794da297a0eed063203207744db4a8982d605c40bb8f42950f125424891748fcf22a42538d6c87670ecc015836283ab3cf40e49060839707540e587e683ab41440ea8f1694db29b451e8fc103b23ee2537c1df03ca3f32536c1cb038e4012150c7b9097e0a8452c481b8722) (ReplayFast.packedGroup 6 0x55ca3e91ab2c2e280c1dc82dd0992099438c8607009d19563ba87f8809f3d9c851816f009e121428095dc8c0f00e401d8f5a8ba714042828f38891f276c549444f889e25f48b8848f22a50e8654b865b074106d60da8e8b03563d4a0dac1b503523aa229dc80b203d14de3fe893489bf15dc32a449389264294246909889271244245909a889f124424942cb859627244c643b190a2215c41c88bf0292137c29b8ffa86af2324465835700650916488908c844f423447c904682eb1dd43fc8175040626bc439815d02ae1f2c3e787d30f6a18144d085d30c12585c3a481fb081e106412282270b46148430383c904a228d463a82fb0bda14bc1d88be685f72fa469b8bb2848b041c17d95fe82eb26bc1dc88730eea1fe43e587cf0fa61ed430286011342174c3049617038a031c06495ef0e9207ec14d802b0052481c043808501ce578c90b8451048a1a3429d89e7083219d42278175128a251caaa49af9342174c304961703ed181e62384d30a5e30da2e9c5d30eea1fe43e996dc8ba71dd43fc86090ba61dd4300815d0b521fe430489af0f2a050409f860703ee1e7c045802f28be11e24d7c7750ff2182457949a18eea25224c6d08302de05cc7b244938916124c8ad497f8a0a3cda4bec48d092a455a4a4c5e30ff105d60ba8f6102e242324a3c491091644da4a2c04d00923c9a0bac17502da3e32227c44f1ec124d653a908a92235d0c8234007a26641147fd8007088a446a480cf451f6e06bc74b48ffab72367a47ec98d1ebd23e60d58edc91e73b6c82281ab211522de7a681ad1ebd226e24884e28e931ff43a4480b83623d72227d089211a15dc811844f182513be10184ee8e9329d43a447fd8ffa06b40db8f508ffb409c0d88f6286cf2cb41b347f1a10e06d476b47e587562eb23e0c3ab17611ece24888128f3340f47be81a920fd1e560a0813f285222da3bad70d02b913be15186e90d6a2d5c3604153820e054c2774771835e3e3a3a4d0a70fa6422a3a0c6ff2a99034e06997348e7f06bc7d347398dce252212cc79504b11cde14a87b311fd08261048bea8e672fa461c80ad17650576287815c8e572fdc69b8bc08ceb50bc33a8b8c8e472e9c5c683f317411bee36289008ad715ac63f431b863630b2379cb9507562ed218dcb6f17320c6c625427d987a14bc616415d816e5b7424480b704fa160437d8b610fa6083c37987232c86009c0ae841913411c8e37b8c8b0e211bde37b85ed0bd230ea37dc581016e122413e8b610fa61bcc1dc872310e61ccc39586fa8e6b41ec81c81ab1d9d1bee37d87dc8e6721cc379960d0e5746ac0fb472389121f4c1dc87190df61fa238cd0852d0e3e1237dca130bda161a37bd76518791bce20196dc8d4b1004af04695a06e06b40dc8ea084fb122413e80b68c8f3b4486e907e8c0f07e42e9c87315e5173e309942903cd09f63fb827d08062cbc3028a0f058e10649f195251171122605b8489065210743fa85cf270609f22e7c329091202dca888757083a30722e6c6fd23564bdc6d74329816e5b6c194427d8832038c916839d04fa34b40fd458797320eac5dc43298b0e122405b87f9083252f4916839d081a0ca48c583de8b0f122405b87f90a8e283c163839d15f6498a2b5c3f917451226244850fa4ca02da27fc6f30cda2b9a27bc3fb16dd13463b4979a899f152c36e84f6899b46349f68c288197179c3d886f70195122605b96db016e13342448c7f18be293462244cd816e122426683f917262e8c5cb924f0d09133605b8489099a311c5d18a5918c113365028b930eea30ea244c489081a133463484cd1732315c6358c3d16de5e148ce44cdaa3a46c4b108937018e1824ab382fe89130a8c24483e7099a31a4a8e9621126e15ec304802105fd13361f383f9138624dc5cc448989122d846344489891254742678c6b2a3a13fc26644cf8912547461e448996c231ac2448b6118ae48f44b18805231a30b2266d23d18ad12265b08c3c87eb2ebc0f343eb8e0a0c3a05bc0b70fe6018a1d7c8df2ced018e1d78bed075e2fe405b807f075e0fac03187f70e6a2fd45f7872317cd0fae1f595f30e1636bc5b28b8d17ce0fd45f2873516e217a45f743eb97da0fac3fb8bf90dd217a45fa8beb24d616d44b28c2311be241c34a8bf087d74f8c25f8bee875f02dc3f983ae87d32ee40568c4a875f160405b87f7016e01fc35283af032e5db43788a34841334dc5da407b895e01ec1f7820880c7007437384b50bc615043959661195625f40318be0875f1cd41e4431ba386318a03fc0b70fe601fa069c80912d2257a03fc0b700fe034c3fb8bf481a701fc5fc807f038a034c18d8c05181e17b45ec973486371e1c37892e112c6493418d833dae6a2faa18dc6f125c2258c9268965120e23a446f855f0bd2300c3b685b52ba218cc8eb89350f2e5cc494d8489084a19b40c8833c81a701fc069951d17dd034e05b807f01a62fb42f986f1247a259c463831b17ce14bc25686c909a245cc05586110fb9034e6018c0514022fec60385570b6a177c0699323128e3024014802d0dc21df41ca95e7027e101c5c78647026259c47d3431b918e177c6088bfd095a14bc26687f1183501fe05b87f3016e160403f831b0fee317218dc3af00fe161c2f987f7247a258c0ce924d16062f6a03fc3af00fe0c6c1f485d30c0d))) (q (ReplayFast.packedGroup 6 0xee41f5840d0dbe0edc010877502ba0bbc029815710e61fa438c82370a8e0cac3098c1d28fa0f6a177c04f077200843ba815d03ee07e417787dd2c1a08dc2a385ce85df1b7cb0b961324ee064c25a8a070dfa48a4b2a410982120bba1f5d6dd076d003e0079040876f1024391802122120edc010815d0b061dd4884904907d6450430883b92ebe08dc88e43eb838a07c40f98fff1e6204640768e7d104a20f4070860f22790ede20487232092013c386815d0b06190c1a9908f10e603dc7ff84a7108221fc0fb81f923560ac41818a6506390d7e88e904103663b52005c0f700150b8632395f905c100861db85df00410b2e2b285a907d616aa010c3b702ba248c26284c3233e0084027870d038a0d7c029815710e600cc304860107ea0ee417f895500fa1914165840d0812284c15882ad0a0a07d44238ef686bf248c2b286010c0a16a42d5835f14bd0fae3cf894e87b707d4972417982f20fac7594179835a06e4751402182f2585c01087d30812182420c81fa804305e4b0b802102ba18240fb8157076e0d5c491866f0d7e1acc2b1948c876f05e402787f70bc90ec645b81b72c790bc63f88f8685c323f483f417987b618243008179009e1c9c27a87f702ba53dc38d877507720b8443982ff0c8a2554206840924a608da170c04f0e4e1fdc38d86dd0eea07dc02882e10a5a1022170c15d0b5212740fc81f7090613242c181c505fe1e5409f81410ea21e7c017802d022202240b1847922c21a2427e97190d22517c31e82a308ce089c1d8820b05e241b401d8a812bbe422a0bcc6010c12013c3fb83db09ba13ac027871b0dba1dd40ae83b700a6055c1708179081a031405e889685c305743ba804f0dba1c6c1db8873077253dc17087990de618a4b95823685c31c8c1708466876f07dc0fc8051013e46ac07e83b705c247d4b09890b0c4a232a1dbc5a928be0a7c2b3891b076d0fae0d9902087b7013c36e86ff0c0a1cba1dbc7510d810b863dd82e129050c2618491a923550d7e3cf849d129d0b86ab282e086af53dc93442f1a0d241c4133906a809f057402781a7009e1dd42ef87f8818b0b4417186c0809f013c64580c484bb15a41a3812884a7283c4ef852083ff1d1c3a685aa82eb3b7c3b89048818b05d4062804f0eea1fe41ca815d0c1e18441dc8253231e16a40f7852105e207fa129c175018a013c3ba87f9072a0574307861104a61a0c12e86f308d6037a12ec3b9018a05d40ff425387720e540ae825327f20974379835e84bb0e5440a80da84a70ee406f86f303ff44747c281b12081037e1dc9127046e3eac129917880db13ec459806c81b73eb48bd857722bd0316027860f02ba036c2d480570eea1fe43e88179042218440ba83b907b611b44b98265018a571406f82d104060bf424c40dfab8a13f40e291ab08990316027860f02ba036c2d4805707b611b44b984750eea1fe43e887cd041e18440ba85810de60edcb30817f2a7a58c43418ee7089e037c07185a908e211b402b80c506ae1c2c14f832304b9037e0ae85a908ea11c427e805708b6101c0ff81f301be0ab41ab41ff838a07fc332840f07d621ec09888f11ea90ede0ae804f07b6183c06d85a900ae05e427691ab2c2e147428d83b689db013c3ba87f90fa205e410886110a46126657f8b0887d72e746618a52801f3efc78a9039001e40d21edc1c502ba160c0ba804f0c22183c10782110eea1fe43e687d101b616a41dc8345868a3fc489590411f0a44b402581a5127a046401c84910e8a20e48939107231e27c4a9c8265199243ea1a2c7750b0e1604509823701a61bca06dc15d009e1dd43fc87cd02f2083c307861100a607bc0f880db0a42148c23685a50b460fac5748407068a0f6c97e88ca889b44ac8208f85225a3cb401c817109220124077897487d70574027861103de036c290846d03e2014c108820f0eea1fe457484070e72032206dc3b902ea1dd406d82258e2208dcae240db8eea05d4027815d0ff207c40f781570fa21f340bc861101b60b4416e82d70406100c18483eb124208942d1868307720bc41afc81522610bc6509823717c5036e027815d03e21dd43fc87d102f20844307861102ea101c8e69381019212ec1f284f10ec242c42768705220d028e02b9631092e10a44f8910708aa113433f80da809f013c0ba815d0c16028c321835310e61e54ab781f903ee16a43a8879f2356585c28983072925028e027860b02ba05d43ba80a310e61e54ab781f903ee16a43a8879f0206126428b87f91056144c2a987d109f20c1c23d40a3809e182c0ba877503ce04240518654846f181c2c340a38fd2079c1dc87190b0e16042f68a132dee030c06480a327c5036e11b80da839f42540d58ee4809f05d43099429009e079a060c59d0b31013e0ba861328521dd4027835304860b5c06087f902f21ea437391ab09760bc40fd404f82ea184ca14804f07721c62027c04f02ea057430994292b9a05cc13a81cf01f219541a987cd0fd21ed43ba81c50b0e16042f68a1329920d7c158800a86bf101c8d583d706bd000e025885110aa20e40018810891f174c283404f8caa05d43ba804f0772057430994290fd21c6424781f723562cbc2c3945f0c0f284c2f68580891f055c0fa947d0a42123c509404f82ba05d430985bf0b7a50a41a987e9039e57340fc81fb01f6) (q (ReplayFast.packedGroup 6 0xb9c115816d0c3e18845528aa9143e2a8a0b6c6b90ebe1d4c2d5876107c602dc3b0874b0ebe1d4c57286af0c3e1aa4310816d0e5e20541ab416d8ebe1d4c2d586af0d6e187c31086230d06594c3fa851f11521604a36817c82a31d7c3a985ab0ec21d2c57286b907c6188431191ab0892148c0fb847f11522bc45388b4516220fbc0cb8d7e813700343a9875f0ec2187c312874b0136147457285e5099205448fd838524f656220a8c51d0b4a006421b86af0ec21aa43a5862902a20e040c5872f04e605b20c5c7610941054631485a500321abc354900729b61cbc0a8816d95d639ac6de8d4d07fa3652094c61f0c42305204dc00d0ea61d7c3b086210c461474094809b089216ac29181f708fe181a09bc61f0c422052006c00d00e313d435b875f0bb61792006c00d00e24894acd813680e3566c1258ff700e21d7c3a985ab0ac6159c35786a9026e05b452d946d0ff207e4194872f060617320b6c4c90ebe1d4c2d585630ace18a42d28019007a1abc3b087590c42188c3a584fd264e594c218808d2ad614ec40195dd11ba20e46d68d651cb6512425341378ebe1d4c2d586210c4609e2038c75f0ea61d843a58ae506b500363b0800d19360b5c20684f10ca900363a9875f0ec21d2c0068ae50bca13243b084270b4a1abc35c86a90c4219741f2840f026e1c3439787f50cce14c42c082b105ba159c0388ae109fa4c9c22d94411472159c3148019007a1294967927d06a901c63b0874b0ebe1d4c5728629084e169400c803d0a4645b448d8d190b4e01c40b688c3116a14fc0c541378ea64f7c3fc400d8c4a0a143a986af0ebe1d84354874b15ca17942648655001a536c397400da00e18a421385a500321d4c357861f0c421a0c3fc88a70fde511404683b9069604dc52d81f509fa10cc2c184a5009a00346f184df1a69129600c803d101a57744178dad1a8612946c441378c42187c34190070c52109c2d28019007a10dc3a9875f0c46148c68c8479101a169cac78cb1105e5dec2528111026e362a32ac7610ebe1d4c3108623025216ac04d827983ee0f1c291847f11522c72136c65504f209b46ec46559c3609ac6f5424b8c3e189416e8379049505b600c803d1b723804ab8816d0ca9196e02f8aa68cab05cc69d43fd8aee0ff2323c0190c3e564a31ec6b90ec21aa41c282e713c118a60008dad01f6366a303c8a914e112861c084a08ba71774ad145cf9c4a38c43348d3c8acf159c6e0826f1b85158e49385628b9b1d7c35b85db0b4a006401e87530d5e188431180650b5614ecb2992710a3e20fc45a85988b4b0064245848d1cb5109e21392da88671d64a838432826f15dc09b417d8c461884291847f02fa30ea2cccdb90fce36422b3cdc11bd90d6e4bc82030bc905f60be835b1a51158e6d8816b1aa514ee026804b1aad0a1616e82848a631d8430f8625100227a228ecaf51a3a35cc0d88d308a3756e447f959119dd144e6c68d07035e351a283c0130425008e011807502750d261a48db687df0fbc1fd8b1489f3023c340826289e327eca22838289db00b409d44eb80220c7226ec713164913060c7818d17dd11ae2358afc8933507442f447d83563b22238ceef0e7e417a235c46b07220e3c74a8fb103563f12235c45307263b1c83981ab2065119634a8eca82f305e4bdb445d95f20eac57e44539f9a3a640d58fb8889b1e343c38b0c880f56a46778d9f037634c21fac48508ca4dcc29e43eb832e2c7a010c02121590f6e1ed853b035a06dc7a543db9eea41da113c22713da06e40d68ea8876f47dc23c43b18112545a1abd5b31b790d1646083e4865f16f42d4432d8bc61b9cb304237846e447a195c7870b010bbe1d8879885371f045c8425d88320aa494e4237a10e06dc7c3422997420eac5e041b5836a11720aec47d160d02761719207018a10bc019402183563bba009c3b904ba057411481a7009e1dd404e801300a621cc0f887112b8a007c11b4013813a008412e860f02ba08a40d3804f0e5a1c7c3ba85a900ae1fdc1078c8b0e22571411b86f32cbe11b4009832f065a119c5a9409d809e008411487f7013a0c9c2338e2b0e4a119c714853084bb08a402780210e5a173c0ae8229034e00840278775235a21cc3f483530e32090c16b94af046d08a63048229009e008412e82ff15e60c9c206425d8452013c01087250e3e1fdc12e87bb02a6027414d425d809e0084392877502ba1024391832705361e641ab85cd0a6208dc7174153820e054a114c02110e646b2112c03d007643420a9c1532bfd008602787f70041028e0a0813f010659aa010c02102ba069c05141ff94c224fc7f840dfa23a44247988edf01bb09d422940bd817a05cc26040bda10a05bc7b340a38042013c3ba815d038a0edc1f5840d0dbe0ee4177860f0c22083c10881ff00a6055c43981ef03e23074156874f065642c4112840d05ba028c06e83b913d6037c379912f2256592422640a3817a028c03641ff85de084410786110c1e013c1dc83b707d6103415186df00421dd40ae85a9191607fc17487112b8a2dfc11b86fd131507fe0ae83b7009e0fac20682ef0c1e18441078211191609742d480570dbe0b740ff86fd065611b44c58c1d137607cc114852483ff0fac206815d00420bbc30781ff009e18441078211191616a41dc86df0b0607141a242ef809e) (ReplayFast.packedGroup 6 0x19cc2f28905059204a4139815d08164eec54142c980021fe42f287b9164619b41b3815d08161974171943d0e1257fa03ec03506b60e143fc87ed0fd6000400e85e50f7204dc4828ae50816174406282c900f90e163fc85e50f7210241c283b904e6117417743858fda04da1adc5e5121e0d5e20d87f8836b06d40ae87a30c89031600087b9018a0b742e896b90e1d04de1b3853705fe054c389813707b50d563ec87f885970d3c1e382f90c3a22841fb407d88ee01f40ae42858f4e176a0a9c00105fe14dc1b381530e260f6a125d2210a190706094895482f315dc0e0411baf361dcc58d407d8e2601f201ac5e50cce00d40bc811b01d505e6acd85a9093a0b2a08dc0350bca1ee43fc8179003a0a141aa910d04961c1c25f850f0a4a49942058001097e1ee448294650eaa579408d863710dd092e2f2824b020e01fa125c667023b566c932840b07e223cc16d811d02fb29b40e681d31f6d0476125817d2822255c4838b1b23ae04721aac0010d065a343cd837482f30004acd87b9028204fc0098acd01160224041802d004e15b434580c310fa51943cd8673260e52143d083c705ea2abc206845d02f10c7e1f9846285b7412cb7781ab1dc10a164bc910d088e5a342e940d5936e035455c8a3d1f7102864db8ab9147a076422940358bca0284083828503fa013c01a87f88577248c0fc86ab09860a6626281572bcd0a162f281070cce02dc07541078f021fe2050c5e50142041c3fc96bd050a24dc0fe42858bca0a143a18408850b00041f3849d0f3a17942b286670c762a645b3919f129e103c4ee876715521f0c14c8957050a2efa14cc6c90f7e256448496951535041e2f280a10aca1fe4b5e83a10532000417f85db2c2e12e435f810715650a662f2874324021022142c233173d09e691b969484e70bfc136d6170395092e5a48b5f1682036459841e183b22ae20e5c24b039607940ec81ed1e19072e12581cb205a0784792424b849609b44eb902484db07340eb8f128497072c84b40a18cce028407541fd953a2a3c0568a948143179405081fd05fe299ca1e944701924434a3c41fd8142092c3fc85e508164434341968d0f361c04000801d0f7207f443b8ae5077e174456e40a1849610243fc85e505fe0284177812908b9028600087b92b3a583cacc80c9018612e4b46933b0dca0284ba5424ba4ca1fe2121c5b5163908165348417151d080e53485f7153d07f646689050811062e2fc85f7157905f659b852f166505b68e08a8e82a32c9c1fc8af8826f0b6caf74129ac2e0f1c0af96a702c1043e50783ca802b059c00a40d5839a29ba04dc2e50575019637f81fc802b074400a40258f761cea00cc6990d2d00360b588068007121c4304001801a006421b86b70d52188431180251ce20354000845924ee152c1db812880030064000800d0006341c04d8065001a363440c81b31c523fdcac1409b801a399c00080191a8e15dc0a880658996184472f4003800219840018064804b003400c843701aa009422c809a81ab183c000409b8c42187c341870d001a0064733848d0006341c0128e5f099603d429f88d511a64ae404d962f012a363204dc00d0c42187c34180031a0e0064733848d000200f404d94b11916047c6c68d6903662d447148ff706f238541388dce8137003428940258c220002001c019001a399c24687f7000219846a3927f1b1a15dc08a800303623fe45658ad318161fd42c04003801a585c69380491cce00043308d4702e20064a1082b1091a1c3401e8e2904860b746fe810f1b9e09bc93e400180021fdc001860b0ea61d7c09b8064800700040068019086e1164310861f0fee1a0c72f8e6d1ce2000c2658d072c2e349c29185050bfe187c3108cad0cda32ba000c09b0c160002001c6210c3e2d1c64a866b193100060068019086e116404d86210c4636d472f800102da39c473680d51bf6126c01284790b0635a427e852302ce074c00182052c2e556a001c1670032122c0008857000622fc33d853c81ab003473686b71ce2006472f848b0d5e1aa4729851f084a14040be870d0fea1cbc29e83f50b022354468864b115a20846f289ab05ee17dc06a8d2682fb003472f85011ce2006421b84590b66187c310829902fa2d1c65f844317ba32b20bec019084a187c1fa866b195d05b600c800d1cbe122c000803d0c3e18847038683095237f438687f52bfa26042c08e1504ca0a0473681731bca01342c785f9259d054630f86211911026e04d87f50b02003435b875f02a2151c2ec8e6d0a6a1bda0a8c00d0c2504de094958d063d04a60068e6d0c42187c3418e711cce1d4c3af85a71ca616242fe409b801a188430f8683026e39c2032c6210c3e1a0c00680191cce39c46a3857700c9003630286010019019630f8621197e04a2006c609001a178c04d87f70fa60544acd80650c42187c341851b15d639ac6de8e731ae236542c5943082a3101c323409b8bbe178c1018019086e1abc3b086a90c4a0d6caf780c9010e02144c08b4d0e5e1f4c327851d0c7a173a038c1ef277d003630480710136566c04d800d0b4a006401e87530ebe1ae43b087590c3e1aa431086250e9601942b185ab02a205b42d691fb2b5a0dfc8fc853b04da200c41c8141027e022c088843111520ffc2cc95fb1ace35643d18d7082db00340a886b90d52))))) (q (q (q (ReplayFast.packedGroup 6 0x22c2284035807e1fd401a41bf898206f61f58b0e807f00fc2f281bd155606fc496812e837f2aa454e81bf15321a840eac951230e29a454d87872eb106fe54e8a9909fa1dcc3698565070a081492b41bd8bca00fc5558aa9031a2a74b4e8a99153e1a844a89187247a2a6a0c6ca9d04061e1c54c87730da608149ec412f952a34dc54740b1956217c4535403f807e004c19485e5128202c42c0812f07e24434395817987e62fcc5d683c517e104be01f8329006a179400989410162160439580c580021ee419584cd12a2461c8da969d05f61be4918840f17562ad436a812f177a2ec40628bac825f252c5f983c505762fc2058c92d065100fe01a803f01621792075c1d5050902c61f380b107e210843a040b187ce24da01fc0b1164e1794058803f006a50444a8918712b224744898b290f0e2c5c58d812f16321be491880eb148504be00087870f7213f425f86fd122a019c170845b0dea46ec326812f164102c601f85810bca02c461a8c530f0e467c62281790bf21be4256975912ce258c4678849031a42bc84f90a9099615dc0e1418d83520724288845b0b52566c4aa96171df505e63c38c53188a17e4bac89631092417482a9061099605e2097c6670db20bcc39740b1807e17942b285c30b02160c266895712a2221c8c380b1031a467c3c3975917d230e4487840f0fc231043cf82ae816300d401f85e5099a256c4268951230e255c48388870aca16043c387692eb2089c24981bd037e02c41aa837b0fc102c601c870d016602c48cf8c3914322da40978d39064e407a113c7872eb215942e18583044e467c61c8c410f3e0bec157c0010c76247cbca8b92844f5d443f041c18be21e1c3b49195248100fe01f822703822ca415081d5987e0546b1d81508383089c01f8035059207043c381d51876312461582af18bd07562fb87870bca07546228c532eb216d44b297b1215d07562fb83e707e624dc5f581d50f550abe4819758838300d401f822705920abc0e085f9187507062f282db2c7605740e042af825217dc15742c98dbe311c63f8c370ed24c84256895918c217d416483e70ad619dc88682a318aa582c63942c998fe0b6cb1d83f4855f17944aa82db2c760572113c03f044e2ca414282a196322c9c21f8b1c844f00fc2f282af05660a8411342b387ce24dc1f842afac2e031c06483c7004e020c0ad42a1854217e44af89550a6625940958c5f075e314a113cc4718aa318411385f503ab16d4b0b81d5215d0a865b48c27187630e405980618bee0182113cc47186e31545bc8c610b6a02cc2fa8ef0807f000401a85e50f720a8401f80350bca2454b0b82af0816090c11342af80021bf425f87b9055e1b0436c8b1b164e2c5c58e88e51641090e1218b1a850b2bbc1fd8b2680c316d4778403f800200d42f287b90542519448a961700ce018401f840b07e209de15982c8807f0004a32856d0dfa12fc27e87b90e1a0abc49b86c107ce103439286d90e42113c13b87870bee00fc6248c2b16da316405981cd074109de24189552b360de409d80090c3a0d3c4d8816304ee4b3c52290a880c3116c63f8c370ed20184990895711d2116c1fb81cd03be20b414243fd96da0fec62f403f800217dc6248c2b16da317c9f680b312b225444ad88c7230e21340df81d9052e48c436c869b007e3162030c7692642256c426895711d231545bc8c6107ee02cc3c585570b6a165c1fd806087ef31543198c6087eb315461b8c61174604c45e287c887df1b7c14f832717161eaa1edccd30bd6336216dc1290dbe255416d94a508120f1c4db837905f20c0417443cf969617a45aa404f809e271a1e5c6f708d10ede1f983ce8743110c75b40cb988a032c62f43858ac22a6a1adc67d063d0d5e3b4979b12ae241c3d686ef0cda16143c74355984e53fc618431f8f12092a178c001176e316c3cd86730c76103c1198b9685c32c649bd8b22859713046c942c982fa0b6a142ce931fa2132c7e7427395422a642728a9e84db09b456d85eb15c509b62f885f715a9097e2f88cc6809f17c42fb8c56806b00d45538035009e1794acd812b0ff22aa412f84d112ae237c54e9677153d00d6027803506aa566c09585e518fa097c63d8b7312ae237c628967718b90576acd8141027e020c013856d28ca03941e34035809e566c2f28035020e057405b424b8dde5dba01ac04f2b36179401a815d84be1fe201ac035009e092c59385e50f720572125c035009e04ac2f287b902ba046c4ab88df163608deb3b8b1c82bb0004acd83c729860b2c050413788ae0c7cbcd412daf361dcc62440eb881e243a027c04f154e013c09680010ff200742f281fd067e21141ab80ea825b013c0fe804f0ff2480409685e481d719ccabd80ea825b1fe43c0890f081e29a454e8a85151e04b454f40c5895a1cda03ec5b51f51013e02785e500fa041c51a407d8bca013c01a807d018a243c51a40c5964a1fe42f287eb018a28d41e1850d12a903162f282850aca04a203ec5e500262c9403e826d0772294c178824b05c101f63fc87ed0fd60ee452986450bca01f420482ee80fb0f0c03e850d046d01f620683d70189013e2f2807d020e013c2f280b70e861fe203ec5e50ff201f43a185e50ff201f45b385e5006a1fe403e87b90fda0574204813682bb48043fc407d806a0d6c1c2807d0ff2) (ReplayFast.packedGroup 6 0x3ac4478a9b0d8e17bc3ed40eb95762b442f786c72a26157c9008ac8810300043d887071102494c1e680eb14d21074b8e925d0ce61d5c8ee971901021b0c1ee82bd081a25644ab834b1212237c54e855912de223c0808aa481d72a744478a8f09a2256c47596c324022a7a064c06701922aa2069c5ed01a50326033812f000e019c0648a9d0ab21fe408e8a9b0bda4e2a065cb5b153d03260338aaa811717b437692ea80cf001c2ee808b00ce03161f48bee80cf022c00385dd18d2022c03380070bba2ee42ee87f50ed203ac4ab8907110e237c6258c672f2a2e6400e80c52402315a062c79723ae10dc33396b51981022e03380070116031410c8b27002610749c187f518f619cc63b8b770d9657ccb8687090195031603380c501925c3405b4101920e1b1c3b986ef2c661e3c5ee96af0cda4fac134804d0b6e1c541c5810681930314045806718421fd4a088b0f164a25440cb88f7236a0f4420786730e122c8c3f78bdd0f3a090a062c067018a004c20e850f0f3a0322062c08b00ce001c3fa8b252402046c4ab890711be1fd40628237163a04c48eb879715f2199c9e889f8818b0ad459d8b4116020d5c59f408b80ce022c10c8c5317824cdc2dc408b80ce001c08080c50fea063c2648a350d8e04dc4ac8951123a242447b91b5152204a49f095630d3612cc04582bf27a604b64138bb2818b0404062412997d615cc5da40c58fea063c2b78a35018a2742080d201031e0404548880912b61fd4094812d113d04a60c78a911012256c09487732f364cdc5df412998a21b1c13d4101820217ac61d888108b6063c44f8c490f06246418f82b518b504063fa8101187600040c787071102494c0ad845b07fa2df410687c512b2255c4a8891d11ee4f842e48cb90aaa092c17841018002063c4e8812910121c1c4ad92530202056e00084b50dc60a5a080d38502023132094c18f13a223ec4748bb3279a30e2062c80912b604da033c007018a019c2ee8c6880cf03142c0800700ce2c9caf9812912c649346299735188904a66228bc10f26388a033c0c50b02019c003818f0be2056c102812882b717c40c793d302b6258c92693e118a5056e2f8928318ed04a654893e1193d03162c080070bba056c06280070bba16040ad8067025225240af87870bba30f458f8bb90df2004c0bc923112c62014a08963b09ed05e6000840f058e21c445984d902f2318c1e28c652ca21ca4a5d4179803a08f4237415f987a17e429983f909ee58ec5cc415b800e1604094894902b61e1c17d8a0526de0fcc5f5415b838214b40ad8963100a4edca088af92c760a120adc7871c462c62094c581000e17743fc8129023a0312094c581000e1fe408e95f30382290a08ec0010589041e07d898281d75e6c9db8b2b175258ec5c140c5818a2fbc4fe8c4a8193007419f8344818b0fcc5f740a1831e1cc2045c66d17ba0c7cb19871501f65522033c0070bba0ca43fc8067011631a438684c901422d0c3c389a513462d2c1e785590b6a1db45268b0b22de42bc4a185288143080c0c78c5f00021e1c526976d0d360e3450482c51889022e386808b163e315c3b48787099217dc5168a31189616d48b790af0142255c4a88907230e257c29440a1a70a50449db8c6307ce0edc27b90bd1731022e0e08c0b1639019e1948b2918c231fc3b4808b12a223dc63585eb00cd022e595941116f219dcb1d856a80cf063c9f089d1197500d640b91c0800f00d421b800700ce1794b1896bd15521fd404582bd12b2255c46388df018a0a9405040c58f2e2a7a033c00700ce04ba050caad15a2178455d4067806a58c42f280070142031458985a900ce24dc2d7810702ae10b412f84c510b2032401984a304761032033caa90bca58c43fc8067153a24dc1f381d527d903162f280c50832243a062c0a1000e1e1c01a8437018a2b645698a790b6a1e5c2fb90af11b6461c46b87e303a24f12062c007031a02860038aaa81171b1c3698ab680cb29dc2f88ade800f00d403285e52c625af40038781016d001e03285e5006a58c4b5e825f08a2021c2519265000e022c0ad84090e46566417783670f460912045c40b06ed001e2f2926504be1144251808d0116021c21687f50f6e566c01f897b027603141a5815b0ada1fac20583f106625194050944708ca001c26e811c818b00040cf803e814304a40e580a102c2057c013808301c9019601a85e52c6201940628013065216a40ab872b019316bc216825f0d562b12062c0c9164e01962f280352c6201940758013065225042d490b12b3616043fc80c507ce0fc49ee817881d701940648a4280cb00d4b1885e500ca004c19481070b5e16a4216825f0db20a62032c0352c6217940648437089a2ca413b95010f3e1fe403380eb282225644a888c7123a461c58c85330df248c458b8b23081e1b4c31a80650a02399213bc0350192179459496310ff2019c07582a080f7065c03d42078dfe081a0dac0b312ed057632782fe82b710ac216415182a20a12064c001006a07143fc85e5085a1b6412f8451010e022c04684a3019259940ae83c1036a585c06184b9078e009c2ed856502b5032612f82b3019209dc206862b06f20db40da425f805600c4261887c809f07140278c6b0bd63182113c5f9187900fe09f8141005e00fa102c43b1781080e12f83da807f)) (q (ReplayFast.packedGroup 6 0xdd402b805104e6269c4cf86c708c2074c1b391670a5e26542ee8023056a3e7c0d8905886cf0dd402b805106ce162c1b84273930e0834028805706ea148402dc05b00fd083602b80530b520e141068273132e0dd402b80510c02074a139c375141d0836139860f04190dd6308837486ef0ddc51f4385838a01d4039805100a6084c1e3437786ea01d4039821306ea1fd41bb87bd130e015c02983290c1e16a21bac05100a608341ba437b883a01fa1bbc7f7148d0dd61e38992841b014c02881f680b7106c02d89b304190dc64bf916286cf015c0288053201a141478341d3891e2f8a0e3d63f1476074c0e3904285034fe4254925505021e7c38196cb0b7e15141b8808e85231fd4148435b80262a9a148c7f300cf0a440338a34868b007441b80808523117c033821905225c342878a9f06ae2a92148d70d0a1e2a3a127c24f244e24bc07183452c660a445e443458c321bbc336824f1232489c1dd892f09560e5a033d5f3068a019c009841d2a221d1c3399261245a10343fa94d71532223c5518b7b15390d565cb83ab176d019e3fa835b06aa0844033435b8e0e5c74287865a86ab1074a9f81c90a92019a1a2caa90e0e5c7424442c98e462aa439182c90e462a1219ac59d03450cc65cd83ab177502a60e880a880331dec2ac8793066a006218dd001038e42420afc15f0b424eb204bc6d3012d0c1e965814c85fb1244a5542f3892205dc40742f1937229cc57185ef158d0bbe2c5814c85c300ac2178b7485b7585c09491aa859f07e40fb8301060e0472162cdf105890b261f68a94858b166c04042c38a063c2a15ec01315090ad64cc87d713390a4e4ff841708222fe20afc15f241d09f624c893c84e7014c97f41e1895e197c148960a82c3057c0b04035a6a224ea00cc0190069018e031832883af1544aa541c9800e184a031c013043a018a0dcc1b91e2a3cfc0e68f22837306e40e481d720c506e685981e3205506de20f81f8831f1da4a86404f809e271a021c88d008505b65558aa10197032c54e40d5936e078406a415d803a5242075c6df01d5043e2b48261021d01f62098bee80871e349fe4007800e1fcc01fc03f000e177c55080070bbe00fc02183c8807f001c3f9803f00fa04ba034c6670cda01a201fc07d007e001c2f185df0f961f3c30287f70fa62aac54c95e102ba0a8c5538a9d151e2a1437883ab0ef6034c1398a9b056a116c23a835b15490576af08a9d0ab21ec4553815d0de2034c1398a9b110a5b020aec777151e2a1453e8aa30f260cd44df407d800e1fcc03e80070bc6010c0a9c3a317cd01f600387f702ba00fc021800700fa004c30284050dd2018c2f187b50b0228d419586f1248e17b417d873d2b360a7c1c4870b0d261a0c0a9407d82ba00fc0218063000e178c3e7860502da004c00e8ab5146a0cac05982c30de2491c2f6829317d22fc4442852128be01f20b6cbf918fa0b0c5bc415d8086082203ec1f903f6566cb0b8af280c310dc0da4043807e001c3528012807f001c3f9803f0fee001a01fc0070bc6177c01f8061008601842ef85e30f961f3c3e98a43098201f42f885f70bf230b45f78c671896315c61e84152a965ce44b18c63113a22148d2946f216216a45b78b99277e4f7203ed02d209606e40db8ead1eae585cacd83c680c32aac2ef85e30f961f3c3028b2909a630dc3da8c5518d61304a7088e32ed231cc6238c61110a16a429093bf02b62bca021c061153100fe01f80070bc6010c54c85df00c329a45538aa1153a17c43789189101225a40b64043955600fe003803f0bbe178c61b8c2d0bc62c5c6198c290be2063c37893e1101225a48e08bb0807f001c2f185df0b021f2c3e786050fa6057458f8c67189600fc151963b173215ec098806118ae01f416782c508da11d46318cc12c622944021407d987a09f42fc8fa280c317dc03e403fa96a2dbc0598061007e0c6a030cc4b18ce2c7c36d806118ae0b242d49631057a22142368475198229441a742bd987a09f42fc8eec82bb1f4c3e787cb057a0572149c67105250b3e44282c4857b0a8c25782bd164a2c6c37880d326a62c6458e963b0af60b14236963108ea22141678a8314a202ac26d42c585460ad685883e2807f52fcaf1803f0056031c17f415d858a2c9458d8aef056a034c05989c716320b3c2d490b102b90b3e58d8b2508ea2214541829316410b2619f815da77e0572162c4af057b17c40c785cb057720244b493f324d62efa15ac6f1089a491a003c605000d0426183827680030004084409d80020272060c00101810ace0008b4e855f00045d542a780020a9a152c00114c50a86000871c8533000423d429780022c12142c00113a509ee00089f284ef00044d6425f80022112122c001059d08f60008296847700043ea41a38002068a11bc001104508360009722840b00048ea420380022cf20eac0010c75074600092068397000428a41c1800257aa0cfc00106e9063600082fc82f300042d1415f800253120adc001298504de00094c682530004a49411d8002135a08dc0012419041e00091a281d700048fa40c980021b02040c0010ec9019e20c839d245a4e0c6594007800e019c04085dd154102060338aa900ce07f40648067000e0204075841d0ce62a744478a9b154a1b1c26887890fb6256448e890909fd03ae3fa8a690ed2) (q (ReplayFast.packedGroup 6 0x40e403a9030810b03d4042400f82c6079c0bd8fbf1eaa3aac0078113031211c401b84e309220216308905a80eb0b4c09194cd0fee46fa008c12b0156079c07f81c50026083c09580ab0696003c701883b105e4d5c7738841113220fc0b881bb02ea06bc03a80112b8901d68f5903900ea1e8c832401186da08bc8189065282603cc042400f825602ac0f381af001e03fc0088a37019e3efc1c8839b2b8a40d40c380e9a88e21e2067c12b0156003c0f3805581fe07bc668401183ce07cc1bb400f86ea04ac05581e7035e1994008800f02163efc02a9623019e11c43068314819f06bc09580ab03ce003c008810b1f7e033c0d7812b0156079c007801102163efc0c381bb02ea245c818866501d20dd449e883f28265364832410b83e20c1a067c1af06a101560d7812b01560dd4412883d127a01541a8847080ab04ac055860f03cd003e09580ab03ce004433281af2b8a003cacb8fbf019e209402a80dd8c1e11c2067c12b0156199404980e906ea033a02ac1af072640d4074804906ea02ac0958039107a29ec49e844100a9003e055812b2b8a05bc0f381bb02ea199404980e900920dd40d78039021604347bc817f04220d5c06e800f283e1c5c2c188250516204423884850b3e25b206ec12b015606bc0dd817506ae05fc0b7866501d201241ba8039063a2094410881111220374664848520ca3efc238896d0b3e478a18ec0ab0cca588c18ac82920c503760b780e900920dd40d780ab025600e441e8811112224f4242805586e24192008c12b0156199402a80ab02560dd40dd817503ce06bc0c380dd0426004c1a5836d20620044042d5ab207100460c380e9062a09bc15b8011063a184404240dd8156079c0c380e902160434ace8f7906960db4818826f056e004418e8085a9b21a7a02ac0ab025628dc0d783750cca079cae28391071e3efc81a817b00aa0214085810d04223de40ac80dd005a1a7c90b865924561fbc5214055825602ac0f381af2b8a0e447df817b071e40d40b7837501d2012401c8385207201542408717104a0eb4408438581d2012406e82750e2e209440884810cf226ec8324375815604ac1c2866501d20dd21c2c1c5025602ac0d7837783ce03fc10991e102f657147df8393072240d41818a3686eb07140d78d8f025602ac0f3866506ea11c4306871103d220a47df8307283e167c0af95c50a4200745094375825602ac0d78665012601240f38375038a0a2c19bc3371f7d0a2e09580ab03ce14e4ae98171035e00e40bd830702b2207c70b95c5005e05fc7bc82750f460a2c3d99065257215dc773845128f613249ce903086eb160c0e28145283e3efa19bc0ab025606bc19b866486e325b42c191e286af079c13a826f2b8a4aac81843518b16418a19bc1e920c50c66ace8212862f3a6c7678eab1dca111476a4135938204d2183d445010a4782175c34306fd0a2e0b8803909224ac2141c4c91061016e141805a80eb0a2c03a4281a24a07a479540bf850a0a7c37582eb05ce02fc11f805284f317e42fa8ada84c31b2413c86a084af04a40d342558922162c183403f807e184a119c55913a908b612a886d0779028e14094fe80830e7c0948b2f045a0104626870d153a0ee437986e10efa1ed409482330e32028cb0642338026322cae29643020a00a40e882130e0a0ec2116c323008231320bbc1290439010602087f318a9058625a823c80831b1462587870ed619c40b08041125e23d43178177172a08b45b5417788020cfc1d341618f0e1b1450e8a2116d60c5c18c8161172a100419f93b90aa25d9a0b0c6710ed61e1c378822d0c3618e419b86fb121a05dc24891872ed6204a00cc5f1003101663fa87f300b21e743cd8bf304322eb45fa835717d901663fa87f32ae62c3c3848beb04322fd43b486a112b2255c4a8890911ee08cc5c6801d0252058402c8257025901663d689f700b246845f980c50ab204020b0cbad0f6e017c5f681612f5d0166140925508ea53fc1a882610ad2016212bc2572c6a17d45f781a717d908ce4838bad0fca5abc5f9954f0465095e364890904ae292cb4a411d85a204721b3cc670be22c921a2c12909d10a0623a82808647150c094c6050c1218040e4405780ae04a2011c0230689072601181c8807f008c01f40078046001a16cc02309f10276011809c80db008c03642c3804621f215ac02312e50a16011832284e7008ca6e424b8046149a11bc023050900960118024845f008c561401f8046007a106c023071102ee011890e811f008c11b407f804623b203cc023106d01de01192ba80eb008c8c240738046232202dc0231175016601188b880af008c4594033804600ca029c023011d0146377866d0496542438a402380461fcc028820d14550146029805100ae0dd42908a1a80a701645278377247a259c467805100ae014c1ba85f30586261c009801d00461484106807f00b6100405d8cab0b1a08bc50a405980a2015c1ba8521041a0e1403a807300ee01e44d4805906ea0e1402b805100b602ec2da899880b7083416c402380a2015c1ba8521041a0e144c3807500e601dc03c837700460ca44cd8997134e26a491e8963100a5e6c3b989988047261c106838500a2015c1ba852104e6008c02d899a84e7261c106838500a2015c1ba852100b6265a011c377041a017c5e88987070a) (ReplayFast.packedGroup 6 0x44c01d80f905e5003635586a706f20a5c2064005808e004417c873504ea288c00793bf021a05a408c810301ca0c0c01581230726009c010800501820ecc27985830c92052c435825a800b003465380052d8d009e023800f14aa4efc08680110606048c1c9810301ca024401382f914461cd40b481190096190c0c2813d02660de40a38135022502e6023960d001e295403a8063277e1aac35381090172184c19a851e8213003c023960d00ea018c9df810d02d20424b51804f0fb9042627e8047021a046452a8011001e1f6406d87dd0266145c060859111560522060d0a303563ba2031c0850d56018c023800f0c86004c1b4801d0d4e295408486130182147a084c01103ea018c05cc5172511018e023800f0c86004c1bc8113002207d40868169023207140314075808e58343218011001e01d405c81c5002607d41bc810d022604640b4806382120dec031413584e200ec41d883f10724ae4428927109020a842a984c9273a082c75e4121a8d22102084c5830292210407cc86d0606283409140b9808e2954008800f021202e406dc6130fd6068a05cc011008e295403a81092c1a003c9df810d02d2046432187dd0266184c11d85d50796160c0a4845d10820c0c1bc886d0246283408940758022011c52a960d01b601d4321800f0172068c3f593bf021a05a40258af72cc213f4099845d08420de410e83d905f208f408987f9031a288c4f584bd00761c349679671144d036e02386430022003c00981f506f20434089816904e20a44023800f0c86004c1bc8113007600440fa810d0232012c1b4801d038a598452a80630b06052441f883901f22bdc3098185018204ec0179671144e49c4a5580da81f3072c1ec945e8173184c03ac51904ed01ae0c292b2808f004400780ff030246e2008c00f2b3601ac008800f00ea28bc0868119039e02e4010816b01f25834023881b1d7a20e4428820b05ee288a07cc27f182d02e6008806b001e02e41b7827f2ae902e6008806b00ea003c08681cf05ee1cd4b068445069650a2023c01105ee00440358075001e2954086804b2c1a05a408c8a2f039e206c41f883b257203e404a81ab10720bf457b80b9022600dc420887f07221cd45118c25273a003419084c921461c3402340b982060de42ca952b0026288c15882cd05be4c2cadf80b90542072c84e84c9093d03e613882750226165439a40f5892220fc41c927105fa036e07c8ebc80eb003c07f81810c1e084c009801d06d2021403a809b8ea21d6c2d54075830203fc109860f01c6060408580810f3e16a4a58802f005a55dc23c406b801e190c07f818100e2141c1a5807500220bdc0354075801e190c07f801104fe04848f0935f00260dcca254011801e04d400e814301fe060403a93b900e20044025811901ea0d941b991e10c22183c0e280b701b6160c2d4816b0292536441f8839150e52c4aec944b2b56511c017845504ca026c4d88cc9106a3baa07ac00f026a050c0388075277203fc30780f5029d01ae1af8011062e06cc0359134829f06042d480b7042503d603a80db06be003c0a1818101fe03d45bf87a305d903d603a800f028604d417594b080eb003c0a1818101fe04d41a5860f06f20dbc02a82130c220714042858300ea438c8748fe121e642e476490f103fe012c08c8169029e09c407a4075809a05bc03a90c71daa3fc4896912b04ce04640d2814f01eb20e417e4075809a09ac03a8fdb1d36405c809803b092203d44c1407584d601d477290032292451c01b80f5023205a444d416f83fe400c1c99122828705bc00781432b3604320a1c14303f105be00781350c860dbcb068379022609c41a593bf145e043403a816e826b003c09a8873077228bc009846b2c1904d609a800e82df003c77281ab2326425209ac18101fe141a091c47d20e9044e83781ab1d89043674d81ab1fa9042e3aa819e81bb1ee42ea8755026d036e77781b3227900460088e9a80eb04641c8816913ca206a008c1b31ffd003e00781e701fe015400880cf00ea07cc51b8391073657140c380e91d9206bc7b840758e22079c07f800f00aa033c00880750c2205fa067cf47035e3a6a03ac1e704260624238849123c257140b1804b072204641c981df0b1628dc0a483ad1072263ca558cc91d920bd4767401183ce015400780ff00223a347a38037036604640ba860f08e2258406791e10a725714308871102fe162c07a849109c609c413a8f6f00ea3de2067c1e700aa183c06781e700aa03fc00780111d1a183c23889611e8e04640e28147107e22fc38888390096083c308817f01ea095424894ab04ca27c44338f9901b6132c33d853e8023079c02a800f035e183c2388e9b002203740e280130e220d2c2c5827d0aee3b9c24b96310852463c371801d0c220ad40d095c7048201e41c140dd801e06bc0f380551d36004407f860f08e205c4ae986110e2205fc0ef82550aee3b9c09a96308023003c0d78ee903ce183c2388143194e20fc42188bd11b20044067c5a9010b143c031401188e206bc774858d0286121c0b881e72ba618442dd87110b5205fc2bb81df0a0226ac7738b350846142c228400f83ce03fc7558f55001e084c0f78fbf00220372007c1e71eaa3aac08581872b8a06ec0ba8085019e003a085c1e7031211c40bd83511f7d033e044827504e2)))) (q (q (ReplayFast.packedGroup 6 0x12203ccf1503d23efa024c0132b8a1c4422e847100ae01e402481e3283e3d54755858301260a2a040c6090e2101f66338b2518fa00645cf407980ae01e40ed80ce80f33aac19b8f5480eb004c18c407198fa14341b3403d85465d54038803d0ff101c635a80710fd61ad403882a32eaa0b94a7e83e3083a088c1a3833f290e1574a9382870112056429c813d05fe29a454281c7069e2a0c4e24071ae764e42037c2811fd901b60ba964306a501ae2c086f117ce5e2c5d8406380c603b403740639e5203cc73b405780061992029c1bf13b101363a6810a808f1dbc1ac403d8f7613ba01dc75527bd009e0b881b12d6500860018828802f060c451400d848a0a92005d3810565001637587b70fea58a4002806702b5001609496608007002c001815b1cde000c005815b000a38ec6c781e50f721eec0de400b800646ac00682d724860ac40e28013002e0154010885d1b6e37446ff836f04de38640b9800a8043021400191ab001a004c00b8005270613a404f961702aa055c01380210ec600ec039402789d21d5c3ce803b00ae1bfc3fc402180060034009801702aa055cb0b80212b36009c8d580550fd20b5cae694a1003a0714168924305621bac04085a706c20d0404e818d13d602f438c830514b60044005838f20e9009e8d584e9003a0b5c92196170dd6027c07e859b28fa16840118435010212dc97d83610532014c182828f0e3622bc3fc4021802e0154002959b1379005e001800d000a585ca5081f90042413c0429243219e46ac04f80fd2e1a160c16b910f04de400c08c914b1c7638dc1008013270613a4981801d069607141f382b10156083c00b802701021e143cf803b007a04ac1b781c32246212c427816912ba05244208863125208d410d876b25de24e42e2830c807b19747ca952f127a43a4420886323fd00ee016948b0276045c1df865c804f160c71d810b00e63e5410a893d28e224a2010c00503f2000c8d5800d002613a416b820f010a5c3401083bf04fe0c243fc4021800603f404f8013000a07e400691ab09d24e0c04280172e1a080492183e701560e0c09581c3109e2574a0892b50b8d005e3ab876300f216c42d5860d001f10a4170400d800646ac0029427001a056c3dc81bf1b1d003600780210006585c8d5800500aa003435d8016801b46acb0b86eb0026003414f801d013e0b6c02b84b70686009c0c0811b017e0234042879f04c6057416a830a804f004c1a1824b070208fc9d44021800646acb0b86b10d66003c0e08017841e004c37580bf23ee0cbc042400f800a59fc1a9400da6fe0bdca454005800a000cb0b80fd001a003c0f991ab002607d40db94a1038a1bac071830305f20c0444182cf291601b400b82e706a6214c1b9823f0272582424080210076012c013907480770134013908507260042013c1ad221244e488e803d0b1d00867ff81ad1fa9005e001800d001e07ccb0b81f5000a0b3c44182f90606004c0e291ab0562490c1128017009a00847ea901320123fa40d4848b1e8e163c1b78ff08043004c1a5802120f64274853906f091603ec316816902ca42141b78f668043004c1a5898502ce008486091130dae4442010c1a9009a0894009834b038a09a48e591ff21a643447b7848b06de163c8634017a172437c7f0907521d643c413780f70096059c066883f010a160c25340058006003c0f991ab002607d41a581c5069221746db8d6b05ae0dbc6ff8e19000a0e4c1818de6801f476c0ad400d8006363c0ad81f3205607d47df8167009646ac00981c52c2e46b41818883059e40e44c290352916414c036905b04d204440668085107e02ba002c16701ee09d40104003802e000c002800f13de3efc006902b0026190c1b7904102e60de481882711d5603c41a581c50416215444a83b507260c0c81a4017800a0034815800f0006004c321836f208205cc1bc903104e23aac078834b038a413c00b8021876a2254a9940178722566c7df40158bda01f2008c01117710036007800501fe01c400181f3209e0214009801d001a03748318bb901c65c34008cbb30bda2f0a006cfbf03020e441cd904101d240d2001c00f2326000c002800f0c8600341b7904106f240c41a5902b277e3efc755801105ee40e2008c2b7002a0c0c8274003800a003c321800d06de41041bc903106963aac8158d8f277e3efc0b3804b206a0e4c001905f0346004400b905b0a2e418c09990570b2204840a64017802e1214245905720a61674035401784e203c49484011842e3efc1c982712056059c025860b20b608b4242848b20ae414c2ce910a80073efc81a839304e23aac81580f102ce012c01b8011002e416c081843d10ca200c24085b701ca00ac05380a50005005e10b8271092208b2008ceab205603c47df8167009600dc27e801720ae145c82d9063026603d417740038096363c001905706c611e42c197b50ca6204c064848d09c2414a006c00f027e003c08880051d5640ac07893bf001a50a4007400d8266418c7df902b02ce417c2c5965901c1001600780470c863fdc023960d14aa190c008800f00ea1aac3568063277e043408c816901720be439a8a2304ea001457b80db001a08ec0d185d90042160c2ce87dd026603042808149090a518441f402187961f72006ca5504ea0be451193bf021a012c01087d1001a) (q (ReplayFast.packedGroup 6 0x199c4b28641110e08ac0234011800a004400a801b0b02067401d8bed124a082201dc0050022005414984210036160412b83c90be2014c82840158f6a001404586e10fee04a41ca83e7142e025c55a86cb002200544b38909118e16040ce877d00f6095c01d83c900d2369c29595f301c60834444812f00d60184a8c407b800a027a01dc00504ae0f2417d87b501161b843fb8129142e025c55a86cb002200544b1924d0b02067419e40158b020674935954b081e0a4c01d82fb247a005412b8bec807716043d7832b0e16093c5f9803b041a0f242f48bec802300143fb812901160e541f38a17012e2ad42c086f1175a04bc04e926b2a96105400d80b704ae0f24008807b2be62ec204ecbad052a1604378896712c6493444e91a5003602dc12b83c9032e471c3688bb1096257cc17d4097872a0f9c2c084e9014204bc00d8ac12a9625944b18887113a025c5c4946f1759025e2c0819d171a0eac3438208811700141048005013a1fdc50b85810116006c560954b12ce244c8fe8437125614ac2fd84210ce204a4b9c834d0aee054c128914d1f2a13ec1a284472d1a156a045c7f7000a285c04e86c50b021ebc19580a501160bec04b95f30ade1a8c0a9408b800a0cac2c0812f016e095c04583c8814b001410440a189d2014204fc0b7025d02765f88d371775025e3fb8a35000a0cac2c0820d2be6025c15f8153081e0a7204bc20d0e16093c15f40678fee025c3d78067057a004c5508aa71546156430b86710cc62a3a04bc0050b01019e3fb801b00ce025c6338b9918c60d34576954a812f006c2ac85f105760282033c00515422aac5428aa7154617c4709405f800a1fe202cc75525310146009812e808b091c27680b4800b499400280452e1a02dc54e4045800a49943f9821917d62ed400d84110ed20ce43fa8a350d8e1f1a002d26500a204b438380050fea28d43f9821900b203148e888e71232017c022815280bf4c9c22d8633063e15bc9e982be80b3499402880910259014693287f304321fd451a800509fa04a402881530a5e01648b994470461014636387db018a37d402840598a5e09848b986670c162972028c05f0ade16d48bc4005a4ca04a4002812d00a2006c02c80c50bce5c342b7405982524994002812d00a2006c3fa8a3500b219cc90480b70ade0344552405982524994002812d00a2107c00d40518bea17bc2b781a70189001693287f304321fd451a86c70ee604a438380972c56468420780c52f36256448e8909000a2eb402c878d02a612d49e98051057d001693287f304321fd4033801b0ee628d4bcd895111ee46d4056819b2e2e24c40a9800516c5025e93287f30fea019c00d856f0bd60314048c1292d45023606a801a8113004c5e5407383be078c784405da0821354897404b823e0b14a96403b8e0612fc15380a9058500e603985a680530594014403585121a72014c04b0072499a00dc2c100ba007400d8b1f2c760cfc5348035163600a4593877315de2cac4ab895912120d2c58b86d300762c7412f888b16522c8c046925680772c6c0148b270ee61eb44c78557011200ec8ec87f516460404592408d881e02ea02ecaf900522c9c01a8b1716361a844ab8afd110e5e54534401b80362c6c932819880372ca401a85c3005229a42f28a430f762bf40a887931636156401a8b1700522c9c36987730f5a26444c784e7012e1f2402e8b1d032a06444ac895712a259f458c8003123a0cec21c87ff0036209445880d7070e349479c854d127211d457c8333164600740bc865107323c22014c035162e2c6c04888f500522c8434789f9011900a601487f3148500a6048888714d22c6c04e8b1f005204a42b8409d8bbe0c8c1ca8afd15f211741f38686805300d458b8a6915de02cc3be809111be2c6c0bb8af9026208cc21b8a7f005200b4a5a80c7027e1f4c7464091812202745904091811a00d458b8b1b08861b3c47d88c5012229a42f08b1910d22c7c2ac8ea52c0250140da8b0f035e2bbc2bf86e908060784470409d8fe6027458f88fb12ca2ca44a68b19025229a401a8b171636027458f855911f63a94587877d0dc202444b287f70006221459288ef2a961fec20783e4813b29a404888c5006a2c5c3f985df10d20e543fb8b19164a48ec04e8a42812300d458b8b1b163a155c12180910fe6177c59487f7164a4c8c59086e10efa0f544b2923d2d462c6204ec40315dd024658d8243163a00d458b8b1f0122462494788fb1642237c48383a481231fcc027403596362bf40568b0f006a499459440359636547458f80350dc602440698161163102463ec8a42806b0244593951d163e2c6c3b98685163a2c849c2925112b22c649e9891d096a1504591870b0cd600d2048cb1b0fe62ca4a8e8b1f01a62c64196854111262bfa046c7f7164902262da8b29164e302c58f8791011a547458b932101b2255c33388df01121fe2046c5b516421b344729385031e2c5c4ab89f911be2c944c487968113155c2bc9677086e5d7400e8af9026229a202bc609041e0624777808914d21844775818100ae3a3408a803902f63a6c0c38ed50112058c77980ef0922012c282858b06220eb4b8a40898c1202240ef8ef2811318240bd8e9a810b0aac13d8203061d01d62f785f1188d012600986090c1e084c07f80e72ba614e403b80750282) (ReplayFast.packedGroup 6 0x740bc804880a3006c04f80508093001400d80ef00ea089c635402584da5a8c0304019a3b600643dd87b900360b2c003801b004a07940f181df1abe015468f4025800e006c6c181eb03da354402a8d1280331eec3dc87b700362a8455580530be2364a003c01b000e1eec3db842110e9001e01280190036001c0dc403f8baa069c41640258032006c30081b88033006c00c93bf00ce006c00c93bf000e04ca00cc15b0036012401282570032001c0f380b300a602d45504019804a00440568019000a1082012c02526160aa407a4025800200fc0e480ad004a010c15483e2807f006c002803f00cf1804099404982b604a40f38049000a02e202cc9c10205012600285d712664c2c04380830b8200fa012c74f02bd003617d80c50b02281404b4001801a001401280c9019e0002006c0252c760ee402c800d0092019c094912280cf01641dc801b03ca07ac7da404985460034b1d805907720094024801b00aa019c0f281d92041019e151800d2c7601641dc80250092015400d9081039a40fa024c01b0092019c037964d1e5501be0f681d91e35019e1d4939e809301bc0f681eb1e010096b1d83b900b200944398419003601248c981c68093106400d963b004a21cc1dc8059001a3cbc0c0804900a1009620c801b004a0034028c005155617c42fb8a9f0073095c5504025825258ec009801b0772016400680251e5a07a47f8809f0e310096b1d8013077201643dd815b2b890036b1d8059077204a4897400180020ab40064001ac760ee402c812912a6004c07580cd05461eec05e80ed0c1603040008109098e03340728085007222d4897400dac76003409482a30f76034c012810901fa0b1c11b9616804b0b741438b39049213ec07380f8801b0a8c1f082a301f603743dd800d044210640ad810c801b0a8c07d80dd0f76033400680db050e58ec12480e707c600948c596130219004603380af00a2006c044801110e6028a057c08903fa024609483528113004403396ed002207f4028801b0122022404fc17b0091024600881fd00a202446c08f1102b6027c0c0860902e9027e00880911e2203fc0288212812300440fe80510036077c024817b03023c0c6ae815b120102260f181e91f6d01460028050802b0d4c0f3811d05c6005202cc005065602242c086f3013e1da40488a1304ae0d542ab923d0b6a17cc4b2896311d2241c402859304b21e94350845b0176199c14d805926c9024604880898b021bcc04f858706565a84044405f815e017a087c20700bd04364b5805e821731e402f4109aeb6017a075c0eb00bd041e1f7805e8207133c02f410185b2017a07ec25d00bd03eebaa805e8017002c02f40f9855e017a07bd29d00bd03d6150805e81e3064c02f4025804a017a00fc01f00bd03be972805e81db0d7402f40e987a6017a073c8a500bd023e047805e81cb46a402f40e3acbe017a070c20500bd01fe03f805e81bb522402f40db9316017a06cd29f00bd035e083805e81ab1ca402f40d38e4e017a068c72500bd033e37f805e819b1b7c02f40c9864e017a063c54b00bd03062a3805e817f153c02f40bd8e5e017a044c08908b902ee5ce83ab177901363ad804c817305b403540278a1250240134039a39208843cf8473007102de11f82e880f301c40ea804280e728cc0398078816b17c483140b3800a2aaa057c547008102b600e815e81571c3402f40a9a026216c80440a78572025454540a5893a195a051c17d0636412a050c42125ae26f2008c0110591027e0088228813b0044244409780221caa046c0110651022e008823880fb0044233405f8022017a038c011081501ae0088aa880d303cc962406780221022030c18b04f22b1a027c01107e1011e09490628087004420640418146495423a810e8077566c2d4401983f2023200ad467000100463fb8129000a1604008801500c2006462e821d07862e7c1ad801b00e2105c9f981450086259200cc061002a0044002832b0b0204a4378806700321b843be839507ce01a402787df12ca01ac00d8417008e00ec0204047808e2a12035c0470579013e0278013064901a600285810de20184008832b00d248cc5ae8417003501a60948019072a0f9c3be86e100ce00142c08061002a259402382bd172e006c4928b94808f241c44394f92b9e011a00cc067002a00644b28069120e0cc462c95d11899006603380050b020184008832b2466103c20b801b16b20062034c06700c20054002858112ca241c03480130036105c4b289070c2a17ec3bc83550b6a2e52034c7791509019e0bb801080c30044002832b0b021fdc0948bbf00c200142c087f7177e00545db806717762e245478013003617dc7098bb480cf2e2400285810fee2efc00a8bb70dc21df45478013003617dc9358965176a04c42be40158022001419585810fee095c00a8bbf17721bc40338a8f0082004cb54801a80cf04a4030c3450802087c19f8323049a103c0eb8bba802b04a4008821d002a095c00cc01100ce010200ac257002200142c087af0fee04a4370877d0a8615c41ca83e70082005420b801b01120af4009877b154e2a842ac89e3154a1e7c1068705153634542f68667170100561958581002a006c00c807d00771bc491996a912ca161c5cc88870d0d006654280191541005604482bd00261dec55386272466))) (q (ReplayFast.packedGroup 5 0x6e00d807c803b04149c040178022002c00b801d05fe46ac0fd8006803b005c00cc2a900e1004600b82a900221afc35e800b00320aac094806c802f1afc35e80e080230f6414f8070801704a400880170016031c330400b802e004433080170302001400e808d009a004c00881050c1e007c35d86b3096e12d425d80230016566c2d480a5021d007e00b860f002e0074002808d002204140c0959b0ab6026c070401d802e112c0084017802e001a008c01f000e004c321836914ae007400880c70392012c012c00303ed007e00380130022038c0c0810b0206027435d84b709760134011860f0f3e441c01d4011800e004400bc00312e100460018013069607140558181003e0094008801700c63b7c7989109004e0dcc1df90cd04ca0adc2754027838a02ac06f4017838a02ac0148eab1e2a40e40498027002e004a014c01303663b3c73d80990052005e1b280172966013a014c1c50156009e1af8275237900967158d8f03663422008c6110026027400f81812b56009400180d101aa009c014833f06d60042014d5ab0422004c00e837f006a284431f80c90089009e04e800501de074c2d490b103e20f7c17d4025803a16f402d94a7026d007e0098369003e52cc038401f820e004a00dd3b9009d0066070804e800301ac00c80b30002032a00cc0091541000601c81fd000200640598a7d0ed21b5400d85ed1536017c5529257081e007a00dc0b30f0e4df454e40198166006c3c396a115390046008801d294e04dc1be400984ae001c5b0807a800f002401f8005000e03fc109818900aa00640ad8041003600240ef802504ae16a4094861100b258c400180a901622aaa012c007001218240124009800e002401380550a7205ec70b941f273e00b409281270552043400083e304c61e7c03c402783fa001c00493bf2ba605ec29c80770101002600d800902520772004c04700820064003800907ce00a40ad80ff232618c417c821300ae06cc01b80490572009c53e834b007a0042024c129222d00de0d98f87014e3dea004c0090053012400d4009800e00640ad91930102001c00c815b008203fc109805705f218c48c98047003601440948a8900120804308805d222e406413a8fab01e6025401b8029056201a424896b6805301c402183d706960e0c2ba8029106612542468491103a45dc8aa82832cad0146b768006808f001c307812922f1010602380070c1e04a40028611007e03fc02a8631126600942d4845b000a04a400d800320823efc82f82f1016607ac02080650f465102012c01b0006009201fc01b007e01260948072807f04a40038019283e4e7c01f812500a2) (q (ReplayFast.packedGroup 3 0x3a4936400d802e000c06c4009802604a400b800f005e0024b1d8031000a0334008800b06a60f9c42e808f0019003e0038017005600441078211001e030c00d81290031006e06680bf00fe0a1405b4019813a003c108802b0186000c0058711006200bc0108253002e58ec399400f8422027400b963b006200bc00280cd018e03c40948273001e000c0e982fa802f005c0388043067e52cc0034017801602440098007001608443bf875d01ae004c003800b0efe0d04107821100224ef4027809d02ea033c301943f03e2015407b831314160402009c013000d004635f86bd01c2006400b801d0022002c00d812902e9) (ReplayFast.packedGroup 2 0x10016005c0668009002658ec001812906a6079c0678007021e001404e80250c26055c146808b10ba074401940058252004c00b80032c76001400580a0800f000c00b8129019e002c42e8014800704a4003809d002e004c0088003001a07c4064810d0c1e184404d85a9021e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37863 : (runProg 6 (evenMask 217) (s37863,get4 s37863 0) p37863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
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
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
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
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h46 h60 h64 h77 h78 h87 h91 h96 h106 h111 h112 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37863 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3325,(R Z7254 u111 111),(R u1 Z4 1)⟩,⟨Z758,Z4380,Z758,Z758⟩,⟨Z1533,Z5530,Z1533,Z1533⟩,⟨(R u128 (R u112 Z2492 112) 128),(R Z6482 u111 111),(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩⟩,⟨⟨(R u68 Z167 68),Z3560,Z7435,(R u68 Z167 68)⟩,⟨(R u68 Z1006 68),(R Z4764 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1818,Z5654,Z1818,Z1818⟩,⟨Z2698,Z6736,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z366 68),Z3741,Z7644,(R u68 Z366 68)⟩,⟨(R u87 Z1169 87),(R (R Z4956 u91 91) u106 106),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1982,Z6002,Z1982,Z1982⟩,⟨(R u117 Z2843 117),Z6906,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1337,Z5167,Z1337,Z1337⟩,⟨(R Z2162 u46 46),(R Z6256 u77 77),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2981 121),Z7122,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3382,(R Z7296 u77 77),(R u65 Z24 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5572,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6546,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z207 65),Z3594,Z7468,(R u65 Z207 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1859 68),Z5717,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),(R Z6767 u77 77),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3801,Z7695,(R u65 Z421 65)⟩,⟨(R Z1208 u32 32),(R (R Z4985 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2025 u111 111),Z6070,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u128 Z2896 128),Z6940,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z620,Z4107,Z620,Z620⟩,⟨Z1365,(R (R Z5350 u32 32) u96 96),Z1365,Z1365⟩,⟨Z2225,Z6316,Z2225,Z2225⟩,⟨(R u60 Z3062 60),(R Z7159 u46 46),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3428,(R (R Z7349 u46 46) u77 77),(R u68 (R u65 Z63 65) 68)⟩,⟨Z905,(R (R Z4461 u32 32) u96 96),Z905,Z905⟩,⟨Z1726,(R (R Z5603 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2608,Z6594,Z2608,Z2608⟩⟩,⟨⟨(R Z275 u78 78),Z3649,(R Z7508 u46 46),(R Z275 u78 78)⟩,⟨Z1099,(R Z4853 u78 78),Z1099,Z1099⟩,⟨(R u117 Z1913 117),(R Z5775 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2752 117),Z6791,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3854,(R (R Z7763 u46 46) u111 111),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 Z1270 121),(R Z5017 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2058 112),Z6142,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2927 57),Z7038,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4262 u32 32) u96 96),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z5441 u32 32) u91 91) u96 96),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6354,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3180 u64 64),(R (R Z7185 u77 77) u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3493,(R (R Z7389 u77 77) u111 111),(R u4 Z147 4)⟩,⟨(R u87 Z956 87),Z4719,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1782,(R (R Z5624 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2660,(R Z6662 u111 111),Z2660,Z2660⟩⟩,⟨⟨(R u87 Z323 87),Z3712,Z7576,(R u87 Z323 87)⟩,⟨Z1121,(R Z4881 u78 78),Z1121,Z1121⟩,⟨Z1962,Z5864,Z1962,Z1962⟩,⟨(R u117 Z2784 117),(R Z6845 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z545 u91 91),Z3881,(R Z7815 u111 111),(R Z545 u91 91)⟩,⟨Z1315,(R (R Z5075 u32 32) u96 96),Z1315,Z1315⟩,⟨(R u57 Z2100 57),Z6202,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2943 121),Z7072,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z719,(R Z4327 u91 91),Z719,Z719⟩,⟨(R Z1497 u77 77),(R Z5498 u91 91),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2382,Z6426,Z2382,Z2382⟩,⟨(R Z3233 u64 64),(R Z7223 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3337,(R Z7268 u46 46),(R u1 Z8 1)⟩,⟨(R (R Z782 u32 32) u48 48),Z4398,(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5536,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u128 (R u112 Z2496 112) 128),Z6501,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩⟩,⟨⟨(R u68 Z171 68),Z3569,Z7445,(R u68 Z171 68)⟩,⟨(R u68 Z1013 68),(R Z4793 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1828 4),(R Z5666 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2716 u124 124),Z6742,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z373 68),Z3757,(R Z7648 u46 46),(R u68 Z373 68)⟩,⟨(R u87 Z1176 87),(R Z4961 u91 91),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1998,(R Z6016 u46 46),Z1998,Z1998⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z6913 u46 46),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4007 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1342,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1342,Z1342⟩,⟨Z2194,(R Z6270 u77 77),Z2194,Z2194⟩,⟨(R u60 (R u57 Z3001 57) 60),Z7126,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3388,(R Z7302 u77 77),(R u65 Z29 65)⟩,⟨Z859,(R (R Z4435 u32 32) u96 96),Z859,Z859⟩,⟨(R u65 Z1689 65),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,(R Z6554 u46 46),Z2576,Z2576⟩⟩,⟨⟨(R Z225 u77 77),Z3602,(R Z7476 u111 111),(R Z225 u77 77)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u68 Z1864 68),Z5730,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2738 117),(R Z6774 u77 77),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z436 u77 77),Z3823,(R Z7709 u111 111),(R Z436 u77 77)⟩,⟨(R u87 Z1215 87),(R (R Z4990 u32 32) u96 96),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R Z2029 u111 111),(R Z6090 u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u128 Z2903 128),Z6972,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z653,Z4118,Z653,Z653⟩,⟨Z1396,Z5393,Z1396,Z1396⟩,⟨(R Z2237 u111 111),Z6322,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7164 u111 111),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3452,(R (R Z7358 u46 46) u77 77),(R u4 (R u1 Z89 1) 4)⟩,⟨Z914,(R (R Z4465 u32 32) u96 96),Z914,Z914⟩,⟨Z1736,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1736,Z1736⟩,⟨Z2613,(R Z6614 u46 46),Z2613,Z2613⟩⟩,⟨⟨(R Z280 u78 78),Z3677,(R Z7519 u111 111),(R Z280 u78 78)⟩,⟨Z1104,(R (R Z4859 u78 78) u106 106),Z1104,Z1104⟩,⟨Z1924,Z5795,Z1924,Z1924⟩,⟨(R u53 Z2756 53),(R Z6814 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z515,Z3861,(R Z7787 u46 46),Z515⟩,⟨(R Z1282 u91 91),Z5025,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u112 Z2065 112),(R Z6156 u46 46),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2931 121),(R Z7053 u77 77),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z707,(R Z4274 u106 106),Z707,Z707⟩,⟨Z1453,(R Z5448 u91 91),Z1453,Z1453⟩,⟨(R Z2318 u46 46),Z6370,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7191,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3501,Z7398,(R u4 Z154 4)⟩,⟨(R u4 Z976 4),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1790,(R (R Z5630 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2667,(R Z6678 u111 111),Z2667,Z2667⟩⟩,⟨⟨(R u4 Z335 4),Z3719,(R Z7601 u46 46),(R u4 Z335 4)⟩,⟨Z1125,(R Z4892 u78 78),Z1125,Z1125⟩,⟨Z1966,Z5962,Z1966,Z1966⟩,⟨(R u117 Z2788 117),(R Z6865 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3885,Z7821,(R u4 Z554 4)⟩,⟨Z1320,(R (R Z5116 u32 32) u96 96),Z1320,Z1320⟩,⟨(R u121 Z2125 121),(R Z6218 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7079 u111 111),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨Z723,(R Z4345 u91 91),Z723,Z723⟩,⟨Z1505,(R (R Z5510 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2413,(R Z6438 u111 111),Z2413,Z2413⟩,⟨(R u128 Z3242 128),(R Z7234 u46 46),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3353,Z7276,(R u1 Z13 1)⟩,⟨(R u112 Z793 112),(R (R Z4422 u32 32) u96 96),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1565,(R Z5543 u106 106),Z1565,Z1565⟩,⟨(R u128 (R u112 Z2500 112) 128),Z6514,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩⟩,⟨⟨Z175,Z3581,(R Z7450 u111 111),Z175⟩,⟨Z1023,(R (R (R Z4803 u78 78) u91 91) u106 106),Z1023,Z1023⟩,⟨(R u4 Z1836 4),Z5683,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2722 53),Z6746,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z387,Z3778,(R Z7663 u46 46),Z387⟩,⟨(R u87 Z1180 87),Z4970,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2003,(R Z6038 u77 77),Z2003,Z2003⟩,⟨Z2869,(R Z6922 u77 77),Z2869,Z2869⟩⟩,⟨⟨Z606,(R (R Z4071 u32 32) u96 96),Z606,Z606⟩,⟨Z1347,(R (R Z5340 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2207,(R (R Z6282 u77 77) u111 111),Z2207,Z2207⟩,⟨(R u57 Z3011 57),(R Z7134 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3415,(R (R Z7316 u46 46) u77 77),(R u65 Z33 65)⟩,⟨Z887,(R (R Z4439 u32 32) u96 96),Z887,Z887⟩,⟨(R u65 Z1700 65),(R (R Z5593 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2584,Z6562,Z2584,Z2584⟩⟩,⟨⟨Z243,Z3633,Z7481,Z243⟩,⟨Z1076,(R Z4841 u78 78),Z1076,Z1076⟩,⟨(R u53 Z1885 53),Z5743,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2743 117),Z6781,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z459,Z3829,(R Z7728 u46 46),Z459⟩,⟨(R Z1234 u96 96),Z4998,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2034,Z6110,Z2034,Z2034⟩,⟨(R u57 Z2914 57),(R Z6997 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z658,(R (R Z4138 u32 32) u96 96),Z658,Z658⟩,⟨(R u60 Z1409 60),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨(R Z2241 u111 111),Z6330,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7175 u77 77),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3469,(R (R Z7367 u77 77) u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨Z926,Z4520,Z926,Z926⟩,⟨(R Z1760 u106 106),(R (R (R Z5613 u32 32) u96 96) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2639,Z6634,Z2639,Z2639⟩⟩,⟨⟨Z303,Z3689,(R Z7542 u46 46),Z303⟩,⟨Z1110,(R (R Z4864 u78 78) u106 106),Z1110,Z1110⟩,⟨(R Z1948 u46 46),Z5809,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2760 53),Z6829,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z520,Z3873,Z7801,Z520⟩,⟨Z1299,Z5031,Z1299,Z1299⟩,⟨(R u112 Z2076 112),(R Z6172 u77 77),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2935 121),(R Z7062 u77 77),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z711,Z4294,Z711,Z711⟩,⟨Z1471,(R Z5456 u91 91),Z1471,Z1471⟩,⟨Z2326,(R Z6388 u46 46),Z2326,Z2326⟩,⟨(R u128 Z3199 128),Z7196,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3521,Z7411,(R u4 Z158 4)⟩,⟨(R u4 Z984 4),(R Z4742 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1802,(R (R Z5641 u32 32) u96 96),Z1802,Z1802⟩,⟨(R u60 Z2677 60),(R Z6694 u46 46),(R u60 Z2677 60),(R u60 Z2677 60)⟩⟩,⟨⟨(R u4 Z345 4),Z3729,(R Z7619 u46 46),(R u4 Z345 4)⟩,⟨(R u87 Z1157 87),Z4912,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1971,Z5974,Z1971,Z1971⟩,⟨(R u53 Z2808 53),(R Z6875 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3959,Z7835,(R u4 Z561 4)⟩,⟨Z1327,(R (R Z5121 u32 32) u96 96),Z1327,Z1327⟩,⟨Z2138,Z6226,Z2138,Z2138⟩,⟨(R u57 Z2951 57),(R Z7103 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z737,(R Z4355 u91 91),Z737,Z737⟩,⟨Z1509,(R (R Z5515 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2417,Z6454,Z2417,Z2417⟩,⟨(R u128 Z3292 128),(R Z7244 u46 46),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3373,(R (R Z7287 u46 46) u111 111),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R (R Z4427 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u87 Z1593 87),Z5558,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6520 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z186 1),Z3586,Z7462,(R u1 Z186 1)⟩,⟨(R u53 Z1041 53),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1851 68),Z5698,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2727 53),Z6755,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3786,(R Z7683 u46 46),(R u1 Z398 1)⟩,⟨Z1198,(R (R Z4980 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2013,Z6050,Z2013,Z2013⟩,⟨(R Z2883 u64 64),(R Z6930 u77 77),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z614,(R Z4084 u106 106),Z614,Z614⟩,⟨Z1355,(R (R Z5344 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2217,Z6298,Z2217,Z2217⟩,⟨(R u57 Z3015 57),(R Z7148 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3422,(R (R Z7339 u46 46) u77 77),(R u4 (R u1 Z37 1) 4)⟩,⟨Z895,(R (R Z4451 u32 32) u96 96),Z895,Z895⟩,⟨Z1717,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1717,Z1717⟩,⟨Z2600,(R Z6586 u46 46),Z2600,Z2600⟩⟩,⟨⟨Z251,Z3642,(R Z7497 u46 46),Z251⟩,⟨Z1090,(R Z4847 u78 78),Z1090,Z1090⟩,⟨(R u117 Z1905 117),(R Z5757 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2748 117),Z6787,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z469,Z3837,(R Z7744 u46 46),Z469⟩,⟨(R u57 Z1248 57),Z5011,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2053,Z6125,Z2053,Z2053⟩,⟨(R u57 Z2920 57),(R Z7018 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z666,Z4175,Z666,Z666⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z5435 u32 32) u91 91) u96 96),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u60 Z2258 60),(R Z6338 u111 111),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7179 u77 77),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3475,(R (R Z7380 u77 77) u111 111),(R u4 Z143 4)⟩,⟨Z941,(R Z4570 u106 106),Z941,Z941⟩,⟨(R Z1764 u106 106),(R (R Z5619 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2648,Z6653,Z2648,Z2648⟩⟩,⟨⟨(R u87 Z315 87),Z3696,(R Z7562 u46 46),(R u87 Z315 87)⟩,⟨Z1117,(R Z4874 u78 78),Z1117,Z1117⟩,⟨Z1955,Z5837,Z1955,Z1955⟩,⟨(R u117 Z2780 117),Z6839,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z540 u91 91),Z3877,(R Z7809 u111 111),(R Z540 u91 91)⟩,⟨Z1310,Z5042,Z1310,Z1310⟩,⟨(R u57 Z2089 57),Z6190,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2939 121),(R Z7066 u77 77),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z715,(R (R (R Z4318 u32 32) u91 91) u96 96),Z715,Z715⟩,⟨Z1475,(R Z5479 u91 91),Z1475,Z1475⟩,⟨(R Z2346 u77 77),Z6406,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3211,Z7200,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3546,Z7428,(R u68 Z163 68)⟩,⟨(R u4 Z990 4),(R Z4749 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1814,(R (R Z5646 u32 32) u96 96),Z1814,Z1814⟩,⟨(R u60 Z2683 60),Z6725,(R u60 Z2683 60),(R u60 Z2683 60)⟩⟩,⟨⟨(R u4 Z352 4),Z3735,Z7637,(R u4 Z352 4)⟩,⟨(R u87 Z1163 87),(R (R Z4939 u32 32) u96 96),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1975,Z5986,Z1975,Z1975⟩,⟨(R u53 Z2820 53),(R Z6897 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z574 68),(R Z3987 u78 78),(R (R Z7843 u46 46) u111 111),(R u68 Z574 68)⟩,⟨Z1331,(R (R Z5126 u32 32) u96 96),Z1331,Z1331⟩,⟨(R Z2157 u46 46),(R Z6242 u77 77),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2955 57),(R Z7114 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R (R Z4370 u32 32) u96 96),(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨Z1519,(R (R Z5520 u32 32) u96 96),Z1519,Z1519⟩,⟨Z2421,Z6470,Z2421,Z2421⟩,⟨(R u128 (R (R Z3312 u96 96) u124 124) 128),Z7250,(R u128 (R (R Z3312 u96 96) u124 124) 128),(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,(R Z7261 u46 46),(R u1 Z5 1)⟩,⟨(R Z779 u32 32),(R Z4382 u106 106),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1535,(R Z5532 u106 106),Z1535,Z1535⟩,⟨(R u112 Z2493 112),Z6486,(R u112 Z2493 112),(R u112 Z2493 112)⟩⟩,⟨⟨(R u68 Z168 68),Z3563,Z7439,(R u68 Z168 68)⟩,⟨(R u68 Z1008 68),(R (R Z4784 u78 78) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),Z5658,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2713 u124 124),Z6737,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u68 Z367 68),Z3752,Z7645,(R u68 Z367 68)⟩,⟨(R u87 Z1172 87),(R Z4957 u91 91),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1984,Z6006,Z1984,Z1984⟩,⟨(R u117 Z2844 117),Z6907,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1338,Z5168,Z1338,Z1338⟩,⟨Z2189,(R Z6260 u77 77),Z2189,Z2189⟩,⟨(R (R Z2998 u106 106) u124 124),Z7123,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3384,(R Z7297 u77 77),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,Z5573,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6549,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z208 65),Z3595,(R Z7470 u46 46),(R u65 Z208 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1860 68),Z5719,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2735 53),(R Z6768 u77 77),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3803,(R Z7701 u46 46),(R u65 Z422 65)⟩,⟨(R u87 Z1209 87),(R (R Z4986 u32 32) u96 96),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2026,Z6078,Z2026,Z2026⟩,⟨(R u128 Z2899 128),(R Z6942 u46 46),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z621,Z4113,Z621,Z621⟩,⟨Z1366,(R (R Z5351 u32 32) u96 96),Z1366,Z1366⟩,⟨Z2230,Z6317,Z2230,Z2230⟩,⟨(R u60 Z3072 60),(R Z7160 u111 111),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3430,(R (R Z7350 u77 77) u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨Z908,(R (R Z4462 u32 32) u96 96),Z908,Z908⟩,⟨Z1729,(R (R Z5604 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2609,Z6602,Z2609,Z2609⟩⟩,⟨⟨(R Z276 u78 78),Z3651,Z7510,(R Z276 u78 78)⟩,⟨Z1100,(R Z4854 u78 78),Z1100,Z1100⟩,⟨(R u117 Z1914 117),(R Z5779 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2753,Z6798,Z2753,Z2753⟩⟩,⟨⟨Z493,Z3858,(R Z7764 u46 46),Z493⟩,⟨(R u121 Z1271 121),(R Z5019 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2059,Z6146,Z2059,Z2059⟩,⟨(R u57 Z2928 57),Z7042,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4264 u32 32) u96 96),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1447,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1447,Z1447⟩,⟨Z2295,Z6358,Z2295,Z2295⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7186 u77 77),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3495,(R (R (R Z7392 u46 46) u77 77) u111 111),(R u4 Z150 4)⟩,⟨(R Z967 u91 91),(R Z4735 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1787,(R (R Z5626 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2661,Z6666,Z2661,Z2661⟩⟩,⟨⟨(R u87 Z327 87),Z3713,(R Z7584 u46 46),(R u87 Z327 87)⟩,⟨Z1122,(R Z4882 u78 78),Z1122,Z1122⟩,⟨Z1963,Z5947,Z1963,Z1963⟩,⟨(R u117 Z2785 117),Z6846,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z546,Z3882,Z7818,Z546⟩,⟨Z1316,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1316,Z1316⟩,⟨(R u57 Z2102 57),Z6206,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2944 121),Z7076,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z720,(R (R Z4330 u91 91) u106 106),Z720,Z720⟩,⟨(R Z1498 u77 77),(R Z5501 u91 91),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u112 Z2388 112),Z6430,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R Z3234 u64 64),(R Z7224 u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3341,(R Z7269 u111 111),(R u1 Z10 1)⟩,⟨(R (R Z783 u32 32) u48 48),Z4406,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5540,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6502,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩⟩,⟨⟨(R u68 Z172 68),Z3572,Z7447,(R u68 Z172 68)⟩,⟨(R u68 Z1015 68),(R Z4797 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1831 4),(R Z5667 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2717 u124 124),Z6743,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z377 68),Z3763,(R Z7649 u111 111),(R u68 Z377 68)⟩,⟨(R u87 Z1177 87),(R Z4964 u91 91),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1999,(R Z6018 u111 111),Z1999,Z1999⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z6914 u111 111),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4011 u78 78) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1343,(R Z5325 u91 91),Z1343,Z1343⟩,⟨Z2196,(R Z6274 u77 77),Z2196,Z2196⟩,⟨(R u60 (R u57 Z3002 57) 60),Z7131,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3390,(R (R Z7303 u46 46) u77 77),(R u65 Z30 65)⟩,⟨Z864,(R (R Z4436 u32 32) u96 96),Z864,Z864⟩,⟨(R u65 Z1692 65),(R (R Z5589 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2580,(R Z6556 u46 46),Z2580,Z2580⟩⟩,⟨⟨Z228,Z3613,Z7477,Z228⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1871,Z5731,Z1871,Z1871⟩,⟨(R u117 Z2740 117),(R (R Z6775 u46 46) u77 77),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z440,Z3826,(R Z7719 u46 46),Z440⟩,⟨(R u87 Z1218 87),Z4991,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2030,Z6094,Z2030,Z2030⟩,⟨Z2904,Z6983,Z2904,Z2904⟩⟩,⟨⟨Z654,Z4120,Z654,Z654⟩,⟨(R u60 Z1398 60),Z5408,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R Z2238 u111 111),Z6325,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7167 u46 46) u111 111),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3454,(R (R Z7359 u77 77) u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨Z915,(R (R Z4466 u32 32) u96 96),Z915,Z915⟩,⟨Z1738,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1738,Z1738⟩,⟨Z2623,(R Z6618 u111 111),Z2623,Z2623⟩⟩,⟨⟨Z281,Z3682,Z7520,Z281⟩,⟨Z1105,(R (R Z4860 u78 78) u106 106),Z1105,Z1105⟩,⟨Z1937,Z5802,Z1937,Z1937⟩,⟨(R u53 Z2757 53),Z6819,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z517,Z3862,(R (R Z7791 u46 46) u111 111),Z517⟩,⟨Z1288,Z5027,Z1288,Z1288⟩,⟨(R u112 Z2070 112),(R Z6158 u111 111),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2932 121),(R Z7056 u77 77),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z708,Z4278,Z708,Z708⟩,⟨Z1459,(R Z5452 u91 91),Z1459,Z1459⟩,⟨(R Z2319 u46 46),Z6374,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u128 Z3196 128),Z7192,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3503,Z7399,(R u4 Z155 4)⟩,⟨(R u4 Z978 4),(R Z4739 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1791,(R (R Z5631 u32 32) u96 96),Z1791,Z1791⟩,⟨(R u60 Z2668 60),Z6682,(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨(R u4 Z339 4),Z3722,(R Z7608 u46 46),(R u4 Z339 4)⟩,⟨Z1126,(R Z4894 u78 78),Z1126,Z1126⟩,⟨Z1968,(R Z5966 u77 77),Z1968,Z1968⟩,⟨(R u117 Z2789 117),(R Z6870 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3886,(R Z7824 u111 111),(R u4 Z555 4)⟩,⟨Z1322,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1322,Z1322⟩,⟨(R u121 Z2126 121),(R Z6220 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u60 (R u57 Z2948 57) 60),Z7080,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨Z724,(R Z4346 u91 91),Z724,Z724⟩,⟨Z1506,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1506,Z1506⟩,⟨Z2414,Z6442,Z2414,Z2414⟩,⟨(R u128 Z3244 128),(R Z7235 u111 111),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3355,(R Z7279 u46 46),(R u1 Z14 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z4423 u32 32) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1566,(R Z5547 u106 106),Z1566,Z1566⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z6517 u46 46),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩⟩,⟨⟨(R u1 Z176 1),Z3582,Z7451,(R u1 Z176 1)⟩,⟨(R u53 Z1030 53),(R (R Z4804 u78 78) u91 91),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1837 4),Z5693,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2724 53),Z6749,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3780,(R Z7674 u46 46),(R u1 Z389 1)⟩,⟨(R u87 Z1181 87),Z4973,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2004,(R Z6040 u77 77),Z2004,Z2004⟩,⟨Z2878,(R Z6923 u77 77),Z2878,Z2878⟩⟩,⟨⟨Z607,(R (R Z4072 u32 32) u96 96),Z607,Z607⟩,⟨Z1349,(R (R Z5341 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2210,(R (R Z6284 u77 77) u111 111),Z2210,Z2210⟩,⟨(R u57 Z3012 57),Z7135,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,(R Z7323 u77 77),(R u65 Z34 65)⟩,⟨Z888,(R (R Z4446 u32 32) u96 96),Z888,Z888⟩,⟨(R u65 Z1703 65),(R (R Z5594 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,Z6570,Z2585,Z2585⟩⟩,⟨⟨Z248,Z3635,(R (R Z7483 u46 46) u111 111),Z248⟩,⟨Z1077,(R Z4843 u78 78),Z1077,Z1077⟩,⟨(R u53 Z1888 53),Z5748,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2744 117),Z6782,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z461,Z3830,Z7735,Z461⟩,⟨Z1235,Z5000,Z1235,Z1235⟩,⟨Z2040,Z6114,Z2040,Z2040⟩,⟨(R u57 Z2916 57),(R Z7006 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z660,Z4167,Z660,Z660⟩,⟨(R u60 Z1410 60),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2242,(R Z6333 u46 46),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7176 u77 77),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3470,(R (R Z7373 u46 46) u77 77),(R u68 (R u65 Z116 65) 68)⟩,⟨Z932,Z4539,Z932,Z932⟩,⟨Z1761,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1761,Z1761⟩,⟨Z2645,(R Z6638 u46 46),Z2645,Z2645⟩⟩,⟨⟨(R Z304 u23 23),Z3690,(R Z7553 u46 46),(R Z304 u23 23)⟩,⟨Z1113,(R (R Z4866 u78 78) u106 106),Z1113,Z1113⟩,⟨(R Z1949 u46 46),Z5816,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2761 53),Z6831,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z523,Z3874,Z7803,Z523⟩,⟨Z1300,Z5032,Z1300,Z1300⟩,⟨Z2079,Z6174,Z2079,Z2079⟩,⟨(R u121 Z2936 121),(R Z7063 u77 77),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z712,Z4298,Z712,Z712⟩,⟨Z1472,(R Z5458 u91 91),Z1472,Z1472⟩,⟨(R Z2342 u111 111),(R Z6390 u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u128 Z3200 128),Z7197,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3530,Z7414,(R u68 Z160 68)⟩,⟨(R u4 Z986 4),(R Z4743 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1805,(R (R Z5642 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2678,(R Z6702 u111 111),Z2678,Z2678⟩⟩,⟨⟨(R u4 Z346 4),Z3730,(R Z7623 u46 46),(R u4 Z346 4)⟩,⟨(R u87 Z1158 87),Z4915,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1972,Z5978,Z1972,Z1972⟩,⟨(R u53 Z2809 53),(R (R Z6878 u46 46) u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3971,(R (R Z7837 u46 46) u111 111),(R u4 Z563 4)⟩,⟨Z1328,(R (R Z5122 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2140,(R Z6234 u77 77),Z2140,Z2140⟩,⟨(R u57 Z2952 57),Z7107,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z739,(R Z4362 u91 91),Z739,Z739⟩,⟨Z1510,(R (R Z5516 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2418,Z6455,Z2418,Z2418⟩,⟨(R u128 (R u112 Z3293 112) 128),(R Z7245 u111 111),(R u128 (R u112 Z3293 112) 128),(R u128 (R u112 Z3293 112) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,(R Z7288 u46 46),(R u1 Z18 1)⟩,⟨(R u1 Z819 1),(R (R Z4428 u32 32) u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u87 Z1594 87),Z5560,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6526,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z192 1),Z3589,Z7463,(R u1 Z192 1)⟩,⟨(R u53 Z1043 53),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1853 68),Z5700,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),(R Z6760 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z401 1),Z3787,Z7691,(R u1 Z401 1)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R (R Z4981 u32 32) u96 96) u106 106),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2016,Z6054,Z2016,Z2016⟩,⟨(R u128 Z2890 128),Z6935,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z615,Z4088,Z615,Z615⟩,⟨Z1358,(R (R Z5346 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2219,Z6302,Z2219,Z2219⟩,⟨(R u121 Z3036 121),Z7150,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3424,(R (R Z7340 u77 77) u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨Z897,(R (R Z4454 u32 32) u96 96),Z897,Z897⟩,⟨Z1720,(R (R Z5599 u32 32) u96 96),Z1720,Z1720⟩,⟨Z2601,(R Z6588 u46 46),Z2601,Z2601⟩⟩,⟨⟨Z254,Z3644,Z7501,Z254⟩,⟨Z1093,(R (R Z4849 u78 78) u106 106),Z1093,Z1093⟩,⟨(R u117 Z1907 117),(R Z5760 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2749 117),Z6788,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3839,(R Z7745 u111 111),(R (R Z488 u78 78) u106 106)⟩,⟨(R u57 Z1250 57),(R Z5012 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2054 u48 48),Z6126,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u57 Z2921 57),(R Z7023 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z669,Z4183,Z669,Z669⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z5437 u32 32) u91 91) u96 96),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R Z2264 u48 48),(R Z6340 u111 111),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7182 u77 77),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3488,(R (R Z7384 u46 46) u77 77),(R u4 Z144 4)⟩,⟨(R Z942 u23 23),(R Z4574 u106 106),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1765,(R (R Z5620 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2649,Z6654,Z2649,Z2649⟩⟩,⟨⟨Z316,Z3707,Z7567,Z316⟩,⟨Z1118,(R Z4875 u78 78),Z1118,Z1118⟩,⟨Z1957,Z5853,Z1957,Z1957⟩,⟨(R u117 Z2781 117),Z6842,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z541,Z3878,Z7810,Z541⟩,⟨Z1311,Z5043,Z1311,Z1311⟩,⟨(R u57 Z2091 57),Z6194,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2940 121),Z7068,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z716,(R (R (R Z4319 u32 32) u91 91) u96 96),Z716,Z716⟩,⟨Z1478,(R Z5484 u91 91),Z1478,Z1478⟩,⟨(R (R Z2347 u77 77) u111 111),Z6410,(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨Z3230,(R Z7211 u46 46),Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3547,(R Z7430 u46 46),(R u68 Z164 68)⟩,⟨(R u68 Z999 68),(R Z4750 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1815,(R (R Z5648 u32 32) u96 96),Z1815,Z1815⟩,⟨(R u60 Z2684 60),(R Z6727 u46 46),(R u60 Z2684 60),(R u60 Z2684 60)⟩⟩,⟨⟨(R u4 Z353 4),Z3737,(R Z7639 u46 46),(R u4 Z353 4)⟩,⟨(R u87 Z1164 87),(R Z4952 u91 91),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1976,Z5990,Z1976,Z1976⟩,⟨(R u117 Z2833 117),(R Z6898 u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z3988 u78 78),(R Z7844 u46 46),(R u68 Z577 68)⟩,⟨Z1334,Z5140,Z1334,Z1334⟩,⟨(R Z2159 u46 46),(R Z6246 u77 77),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2956 57),(R Z7115 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z755 u77 77) u111 111),Z4374,(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨Z1520,Z5521,Z1520,Z1520⟩,⟨(R Z2423 u48 48),(R Z6477 u46 46),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3317,Z7251,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3331,(R Z7262 u111 111),(R u1 Z6 1)⟩,⟨(R Z780 u48 48),Z4386,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1544,Z5533,Z1544,Z1544⟩,⟨(R u128 (R u112 Z2494 112) 128),Z6493,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩⟩,⟨⟨(R u68 Z169 68),Z3564,(R Z7440 u46 46),(R u68 Z169 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1825 4),Z5659,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2714 u124 124),Z6738,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u68 Z371 68),Z3754,Z7646,(R u68 Z371 68)⟩,⟨(R u87 Z1174 87),(R Z4958 u91 91),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z1986,Z6010,Z1986,Z1986⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6908,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1339,Z5179,Z1339,Z1339⟩,⟨Z2191,(R Z6262 u77 77),Z2191,Z2191⟩,⟨Z2999,(R Z7124 u46 46),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3385,(R Z7298 u77 77),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R (R Z4433 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),Z5586,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6550,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3596,Z7474,(R u65 Z213 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1862 68),Z5723,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2736 53),(R Z6769 u77 77),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3806,(R Z7702 u111 111),(R u65 Z427 65)⟩,⟨(R u87 Z1211 87),(R (R Z4987 u32 32) u96 96),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R Z2027 u111 111),(R Z6085 u46 46),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u128 Z2900 128),(R Z6943 u111 111),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z622,Z4115,Z622,Z622⟩,⟨Z1367,Z5364,Z1367,Z1367⟩,⟨Z2235,Z6318,Z2235,Z2235⟩,⟨(R (R u60 Z3073 60) u64 64),Z7161,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3441,(R Z7356 u77 77),(R u68 (R u65 Z65 65) 68)⟩,⟨Z911,(R (R Z4463 u32 32) u96 96),Z911,Z911⟩,⟨Z1734,(R (R Z5606 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2610,Z6606,Z2610,Z2610⟩⟩,⟨⟨Z277,Z3674,Z7514,Z277⟩,⟨Z1101,(R Z4857 u78 78),Z1101,Z1101⟩,⟨(R u117 Z1917 117),(R Z5788 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2754 53),(R Z6802 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z512,Z3859,(R Z7773 u111 111),Z512⟩,⟨(R u121 Z1279 121),Z5021,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2061 112),Z6150,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2929 57),Z7043,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z705,Z4266,Z705,Z705⟩,⟨Z1448,(R Z5445 u91 91),Z1448,Z1448⟩,⟨Z2308,Z6362,Z2308,Z2308⟩,⟨(R (R Z3182 u46 46) u64 64),Z7189,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3498,(R (R Z7393 u46 46) u77 77),(R u4 Z152 4)⟩,⟨Z970,(R (R Z4736 u78 78) u91 91),Z970,Z970⟩,⟨Z1788,(R (R Z5627 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2665,(R Z6673 u46 46),Z2665,Z2665⟩⟩,⟨⟨Z329,Z3716,Z7586,Z329⟩,⟨Z1123,(R Z4889 u78 78),Z1123,Z1123⟩,⟨Z1964,Z5954,Z1964,Z1964⟩,⟨(R u117 Z2786 117),(R Z6852 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3883,(R Z7819 u46 46),(R u4 Z548 4)⟩,⟨Z1317,(R (R Z5102 u32 32) u96 96),Z1317,Z1317⟩,⟨(R u121 Z2121 121),Z6210,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2945 121),Z7077,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z721,(R Z4334 u91 91),Z721,Z721⟩,⟨(R Z1499 u77 77),(R Z5508 u91 91),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6434 u46 46),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R Z3235 u64 64),Z7227,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3351,Z7272,(R u1 Z11 1)⟩,⟨(R (R Z784 u32 32) u48 48),Z4407,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5541,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 Z2498 112),Z6506,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u68 Z173 68),Z3575,Z7448,(R u68 Z173 68)⟩,⟨(R u68 Z1016 68),(R (R Z4799 u78 78) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1833 4),Z5675,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2718 u124 124),(R Z6744 u46 46),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z378 68),Z3775,Z7650,(R u68 Z378 68)⟩,⟨(R u87 Z1178 87),(R Z4965 u91 91),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2000,Z6022,Z2000,Z2000⟩,⟨Z2859,(R Z6917 u77 77),Z2859,Z2859⟩⟩,⟨⟨Z602,(R Z4042 u78 78),Z602,Z602⟩,⟨Z1344,(R (R Z5327 u32 32) u96 96),Z1344,Z1344⟩,⟨Z2198,(R (R Z6278 u46 46) u77 77),Z2198,Z2198⟩,⟨(R u60 (R u57 Z3003 57) 60),Z7132,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3412,(R (R Z7304 u77 77) u111 111),(R u65 Z31 65)⟩,⟨Z882,(R (R Z4437 u32 32) u96 96),Z882,Z882⟩,⟨(R u65 Z1694 65),(R (R Z5590 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2581,(R Z6558 u111 111),Z2581,Z2581⟩⟩,⟨⟨Z237,Z3620,(R Z7479 u46 46),Z237⟩,⟨(R u117 Z1067 117),(R (R Z4839 u78 78) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1874 53),Z5738,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2741 117),(R (R Z6776 u77 77) u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z447,Z3827,(R Z7723 u46 46),Z447⟩,⟨Z1221,Z4993,Z1221,Z1221⟩,⟨Z2031,Z6102,Z2031,Z2031⟩,⟨(R u128 Z2905 128),(R Z6988 u46 46),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z655,(R Z4130 u91 91),Z655,Z655⟩,⟨(R u60 Z1403 60),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨Z2239,Z6326,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7168 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3456,(R Z7360 u77 77),(R u4 (R u1 Z91 1) 4)⟩,⟨Z916,(R (R Z4467 u32 32) u96 96),Z916,Z916⟩,⟨Z1744,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1744,Z1744⟩,⟨Z2634,Z6622,Z2634,Z2634⟩⟩,⟨⟨Z290,Z3683,(R Z7527 u46 46),Z290⟩,⟨Z1107,(R (R Z4862 u78 78) u106 106),Z1107,Z1107⟩,⟨(R Z1945 u46 46),Z5803,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2758 53),Z6823,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z518,Z3866,(R Z7792 u46 46),Z518⟩,⟨Z1290,Z5028,Z1290,Z1290⟩,⟨Z2072,Z6162,Z2072,Z2072⟩,⟨(R u121 Z2933 121),(R Z7057 u77 77),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z709,Z4282,Z709,Z709⟩,⟨Z1469,(R (R Z5454 u91 91) u106 106),Z1469,Z1469⟩,⟨(R Z2320 u46 46),Z6378,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 Z3197 128),Z7193,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3505,Z7401,(R u4 Z156 4)⟩,⟨(R u4 Z980 4),(R Z4740 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1796,(R (R Z5638 u32 32) u96 96),Z1796,Z1796⟩,⟨(R u60 Z2671 60),(R (R Z6690 u46 46) u111 111),(R u60 Z2671 60),(R u60 Z2671 60)⟩⟩,⟨⟨(R u4 Z340 4),Z3725,(R Z7609 u111 111),(R u4 Z340 4)⟩,⟨Z1127,(R Z4899 u78 78),Z1127,Z1127⟩,⟨Z1969,Z5969,Z1969,Z1969⟩,⟨Z2806,(R Z6871 u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z557 4),(R Z3915 u91 91),(R (R Z7827 u46 46) u111 111),(R u4 Z557 4)⟩,⟨Z1325,(R (R Z5118 u32 32) u96 96),Z1325,Z1325⟩,⟨(R u121 Z2128 121),(R Z6222 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u60 (R u57 Z2949 57) 60),Z7087,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨Z725,(R Z4350 u91 91),Z725,Z725⟩,⟨Z1507,(R (R Z5512 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2415,Z6450,Z2415,Z2415⟩,⟨(R u128 Z3246 128),Z7239,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3357,(R Z7280 u111 111),(R u1 Z15 1)⟩,⟨Z811,(R (R Z4424 u32 32) u96 96),Z811,Z811⟩,⟨Z1569,Z5553,Z1569,Z1569⟩,⟨Z2507,(R Z6518 u46 46),Z2507,Z2507⟩⟩,⟨⟨(R u1 Z180 1),Z3583,(R Z7457 u46 46),(R u1 Z180 1)⟩,⟨(R u53 Z1032 53),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1838 4),Z5694,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2725 53),Z6751,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3782,Z7676,(R u1 Z392 1)⟩,⟨Z1182,Z4977,Z1182,Z1182⟩,⟨Z2007,Z6041,Z2007,Z2007⟩,⟨(R Z2880 u64 64),(R (R Z6928 u46 46) u77 77),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z608,Z4076,Z608,Z608⟩,⟨Z1350,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1350,Z1350⟩,⟨Z2212,(R Z6286 u77 77),Z2212,Z2212⟩,⟨(R u57 Z3013 57),(R Z7141 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨Z35,Z3418,(R (R Z7328 u46 46) u77 77),Z35⟩,⟨Z890,(R (R Z4447 u32 32) u96 96),Z890,Z890⟩,⟨Z1706,(R (R Z5596 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2598,Z6578,Z2598,Z2598⟩⟩,⟨⟨Z249,Z3637,(R Z7484 u46 46),Z249⟩,⟨Z1082,(R Z4844 u78 78),Z1082,Z1082⟩,⟨(R u117 Z1900 117),(R Z5755 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2745 117),Z6783,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z462,Z3833,(R Z7737 u46 46),Z462⟩,⟨(R u57 Z1239 57),Z5003,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2051 u48 48),Z6118,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u57 Z2917 57),(R Z7013 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z663,Z4171,Z663,Z663⟩,⟨(R Z1415 u32 32),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u60 Z2245 60),(R Z6334 u46 46),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7177 u77 77),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3471,(R (R Z7374 u77 77) u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z938 u23 23),(R Z4554 u106 106),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1762 u106 106),(R (R (R Z5616 u32 32) u96 96) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2646,(R Z6642 u111 111),Z2646,Z2646⟩⟩,⟨⟨(R Z306 u23 23),Z3691,(R Z7558 u111 111),(R Z306 u23 23)⟩,⟨Z1114,(R Z4868 u78 78),Z1114,Z1114⟩,⟨(R Z1950 u46 46),Z5823,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2762 53),(R Z6835 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z526,Z3875,(R Z7805 u111 111),Z526⟩,⟨Z1302,Z5034,Z1302,Z1302⟩,⟨Z2083,Z6178,Z2083,Z2083⟩,⟨(R u121 Z2937 121),(R (R Z7064 u46 46) u77 77),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z713,Z4306,Z713,Z713⟩,⟨Z1473,(R Z5473 u91 91),Z1473,Z1473⟩,⟨(R (R Z2344 u77 77) u111 111),Z6394,(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨Z3203,(R Z7198 u46 46),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3531,(R Z7419 u46 46),(R u68 Z161 68)⟩,⟨(R u4 Z987 4),(R Z4745 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1808,(R (R Z5643 u32 32) u96 96),Z1808,Z1808⟩,⟨(R u60 Z2680 60),Z6716,(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨(R u4 Z347 4),Z3732,Z7633,(R u4 Z347 4)⟩,⟨(R u87 Z1160 87),Z4919,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1973,Z5982,Z1973,Z1973⟩,⟨(R u53 Z2817 53),(R Z6879 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z3975 u78 78),(R Z7838 u46 46),(R u4 Z564 4)⟩,⟨Z1329,(R (R Z5123 u32 32) u96 96),Z1329,Z1329⟩,⟨Z2145,(R Z6236 u77 77),Z2145,Z2145⟩,⟨(R u57 Z2953 57),Z7108,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z748,(R Z4366 u91 91),Z748,Z748⟩,⟨Z1517,(R (R Z5517 u32 32) u96 96),Z1517,Z1517⟩,⟨Z2419,Z6456,Z2419,Z2419⟩,⟨(R u128 (R u112 Z3298 112) 128),Z7246,(R u128 (R u112 Z3298 112) 128),(R u128 (R u112 Z3298 112) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,(R Z7290 u111 111),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1595,Z5564,Z1595,Z1595⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6538,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u1 Z193 1),Z3591,(R Z7464 u46 46),(R u1 Z193 1)⟩,⟨(R Z1044 u23 23),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u68 Z1854 68),(R Z5708 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),(R Z6761 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z404 1),Z3789,(R Z7693 u46 46),(R u1 Z404 1)⟩,⟨(R Z1205 u23 23),(R (R Z4982 u32 32) u96 96),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2022,Z6062,Z2022,Z2022⟩,⟨(R u128 Z2893 128),Z6937,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z618,Z4092,Z618,Z618⟩,⟨Z1363,(R (R Z5347 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2223,Z6306,Z2223,Z2223⟩,⟨(R u121 Z3037 121),(R Z7154 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3425,(R Z7343 u77 77),(R u4 (R u1 Z39 1) 4)⟩,⟨Z899,(R (R Z4455 u32 32) u96 96),Z899,Z899⟩,⟨Z1723,(R (R Z5600 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2602,(R Z6590 u111 111),Z2602,Z2602⟩⟩,⟨⟨Z264,Z3645,Z7502,Z264⟩,⟨Z1097,(R Z4850 u78 78),Z1097,Z1097⟩,⟨(R u117 Z1909 117),(R Z5764 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2750 117),(R Z6789 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3840,(R Z7759 u46 46),(R Z490 u106 106)⟩,⟨Z1256,(R Z5015 u106 106),Z1256,Z1256⟩,⟨(R Z2055 u48 48),Z6130,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2922 57),(R Z7028 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4187,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R Z5438 u32 32) u91 91) u96 96),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u112 Z2273 112),Z6342,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3158,(R Z7183 u77 77),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3489,(R (R Z7385 u77 77) u111 111),(R u4 Z145 4)⟩,⟨(R u87 Z944 87),(R Z4582 u106 106),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1770,(R (R Z5621 u32 32) u96 96),Z1770,Z1770⟩,⟨Z2658,(R Z6657 u46 46),Z2658,Z2658⟩⟩,⟨⟨(R u87 Z317 87),Z3708,Z7568,(R u87 Z317 87)⟩,⟨Z1119,(R Z4877 u78 78),Z1119,Z1119⟩,⟨Z1959,Z5855,Z1959,Z1959⟩,⟨(R u117 Z2782 117),Z6843,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z543 u91 91),Z3879,(R (R Z7812 u46 46) u111 111),(R Z543 u91 91)⟩,⟨Z1312,Z5045,Z1312,Z1312⟩,⟨(R u57 Z2093 57),Z6196,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2941 121),Z7070,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z717,(R Z4322 u91 91),Z717,Z717⟩,⟨Z1495,(R Z5486 u91 91),Z1495,Z1495⟩,⟨(R u112 Z2376 112),Z6418,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3231,(R Z7212 u111 111),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3548,(R Z7431 u111 111),(R u68 Z165 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1816,(R (R Z5649 u32 32) u96 96),Z1816,Z1816⟩,⟨Z2693,(R Z6732 u77 77),Z2693,Z2693⟩⟩,⟨⟨(R u68 Z361 68),Z3738,Z7641,(R u68 Z361 68)⟩,⟨(R u87 Z1165 87),(R (R (R Z4953 u32 32) u91 91) u96 96),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1977,Z5994,Z1977,Z1977⟩,⟨(R u117 Z2835 117),(R Z6901 u77 77),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z3990 u78 78) u91 91),(R (R Z7849 u46 46) u111 111),(R u68 Z580 68)⟩,⟨Z1335,Z5159,Z1335,Z1335⟩,⟨Z2160,(R Z6250 u77 77),Z2160,Z2160⟩,⟨(R u121 Z2977 121),Z7118,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z756 u111 111),Z4378,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1526 u32 32),Z5524,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R Z2426 u48 48),(R Z6478 u46 46),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3319,Z7252,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3333,Z7263,(R u1 Z7 1)⟩,⟨(R (R Z781 u32 32) u48 48),Z4390,(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5534,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 Z2495 112),Z6494,(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨(R u68 Z170 68),Z3566,(R Z7441 u111 111),(R u68 Z170 68)⟩,⟨(R u68 Z1012 68),(R (R Z4789 u78 78) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1827 4),Z5661,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2715,Z6740,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z372 68),Z3756,Z7647,(R u68 Z372 68)⟩,⟨(R u87 Z1175 87),(R Z4960 u91 91),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1995,(R Z6014 u46 46),Z1995,Z1995⟩,⟨(R u117 Z2846 117),Z6910,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1340,(R Z5313 u91 91),Z1340,Z1340⟩,⟨Z2193,(R Z6266 u77 77),Z2193,Z2193⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z7125 u111 111),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3386,(R Z7301 u77 77),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R (R Z4434 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1668 1),(R (R Z5587 u32 32) u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2560,(R Z6553 u46 46),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z214 65),Z3601,(R Z7475 u46 46),(R u65 Z214 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u68 Z1863 68),Z5724,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2737 117),(R Z6773 u77 77),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3809,(R Z7708 u46 46),(R u65 Z428 65)⟩,⟨(R u87 Z1212 87),(R (R Z4989 u32 32) u96 96),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R Z2028 u111 111),(R Z6086 u46 46),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u128 Z2902 128),Z6961,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z623,Z4116,Z623,Z623⟩,⟨Z1394,(R Z5373 u106 106),Z1394,Z1394⟩,⟨(R Z2236 u111 111),Z6321,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7163 u46 46),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3443,(R Z7357 u77 77),Z88⟩,⟨Z913,(R (R Z4464 u32 32) u96 96),Z913,Z913⟩,⟨Z1735,(R (R Z5607 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2611,Z6610,Z2611,Z2611⟩⟩,⟨⟨(R Z279 u78 78),Z3675,(R Z7518 u46 46),(R Z279 u78 78)⟩,⟨Z1102,(R Z4858 u78 78),Z1102,Z1102⟩,⟨Z1919,Z5794,Z1919,Z1919⟩,⟨(R u53 Z2755 53),Z6809,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z514,Z3860,(R Z7783 u46 46),Z514⟩,⟨(R u121 Z1280 121),Z5023,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2064 112),(R Z6154 u46 46),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2930 121),(R Z7049 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z706,Z4270,Z706,Z706⟩,⟨Z1450,(R Z5446 u91 91),Z1450,Z1450⟩,⟨(R Z2316 u46 46),Z6366,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3183 u46 46),Z7190,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3500,(R (R Z7395 u77 77) u111 111),(R u4 Z153 4)⟩,⟨(R u4 Z973 4),(R Z4737 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1789,(R (R Z5628 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2666,(R Z6674 u46 46),Z2666,Z2666⟩⟩,⟨⟨Z334,Z3718,(R Z7593 u46 46),Z334⟩,⟨Z1124,(R Z4890 u78 78),Z1124,Z1124⟩,⟨Z1965,Z5958,Z1965,Z1965⟩,⟨(R u117 Z2787 117),(R Z6859 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3884,(R Z7820 u111 111),(R u4 Z551 4)⟩,⟨Z1319,Z5109,Z1319,Z1319⟩,⟨(R u121 Z2123 121),Z6214,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2946,(R Z7078 u46 46),Z2946,Z2946⟩⟩,⟨⟨Z722,(R Z4338 u91 91),Z722,Z722⟩,⟨Z1500,(R (R Z5509 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2412,(R Z6436 u46 46),Z2412,Z2412⟩,⟨Z3237,Z7228,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3352,(R Z7275 u111 111),(R u1 Z12 1)⟩,⟨(R u112 Z791 112),Z4414,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1553,(R Z5542 u106 106),Z1553,Z1553⟩,⟨(R u128 (R u112 Z2499 112) 128),Z6513,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩⟩,⟨⟨(R u68 Z174 68),Z3579,(R Z7449 u46 46),(R u68 Z174 68)⟩,⟨Z1018,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z1018,Z1018⟩,⟨(R u4 Z1834 4),Z5678,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),(R Z6745 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3776,(R Z7656 u46 46),(R u68 Z379 68)⟩,⟨(R u87 Z1179 87),(R (R Z4966 u32 32) u96 96),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2001,Z6034,Z2001,Z2001⟩,⟨Z2865,(R Z6920 u77 77),Z2865,Z2865⟩⟩,⟨⟨Z603,(R (R Z4069 u32 32) u96 96),Z603,Z603⟩,⟨Z1346,Z5329,Z1346,Z1346⟩,⟨Z2200,(R (R Z6280 u46 46) u77 77),Z2200,Z2200⟩,⟨(R u57 Z3010 57),(R Z7133 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3413,(R Z7305 u77 77),(R u65 Z32 65)⟩,⟨Z885,(R (R Z4438 u32 32) u96 96),Z885,Z885⟩,⟨(R u65 Z1698 65),(R (R Z5592 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,(R Z6560 u111 111),Z2582,Z2582⟩⟩,⟨⟨Z242,Z3632,(R Z7480 u111 111),Z242⟩,⟨(R u117 Z1069 117),(R Z4840 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1879 53),Z5739,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2742 117),(R Z6777 u77 77),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z453,Z3828,(R (R Z7727 u46 46) u111 111),Z453⟩,⟨Z1224,Z4997,Z1224,Z1224⟩,⟨Z2033,(R Z6106 u77 77),Z2033,Z2033⟩,⟨Z2908,(R Z6989 u111 111),Z2908,Z2908⟩⟩,⟨⟨Z657,Z4134,Z657,Z657⟩,⟨(R u60 Z1404 60),(R Z5422 u91 91),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨(R Z2240 u111 111),Z6329,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7173 u77 77),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3458,(R (R Z7366 u46 46) u77 77),(R u4 (R u1 Z92 1) 4)⟩,⟨Z917,(R (R Z4468 u32 32) u96 96),Z917,Z917⟩,⟨Z1750,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1750,Z1750⟩,⟨Z2635,Z6630,Z2635,Z2635⟩⟩,⟨⟨(R Z302 u23 23),Z3684,(R Z7535 u46 46),(R Z302 u23 23)⟩,⟨Z1108,(R (R Z4863 u78 78) u106 106),Z1108,Z1108⟩,⟨Z1947,Z5807,Z1947,Z1947⟩,⟨(R u53 Z2759 53),(R Z6825 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z519,Z3868,(R Z7799 u46 46),Z519⟩,⟨Z1291,Z5030,Z1291,Z1291⟩,⟨(R u112 Z2073 112),(R Z6170 u77 77),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2934 121),(R Z7058 u77 77),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z710,Z4290,Z710,Z710⟩,⟨Z1470,(R Z5455 u91 91),Z1470,Z1470⟩,⟨Z2321,(R Z6386 u46 46),Z2321,Z2321⟩,⟨(R u128 Z3198 128),Z7194,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3506,(R Z7407 u46 46),(R u4 Z157 4)⟩,⟨(R u4 Z982 4),(R (R Z4741 u78 78) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1799,(R (R Z5639 u32 32) u96 96),Z1799,Z1799⟩,⟨Z2672,(R (R Z6692 u46 46) u111 111),Z2672,Z2672⟩⟩,⟨⟨(R u4 Z341 4),Z3726,Z7616,(R u4 Z341 4)⟩,⟨Z1128,(R (R Z4908 u32 32) u96 96),Z1128,Z1128⟩,⟨Z1970,Z5970,Z1970,Z1970⟩,⟨(R u53 Z2807 53),(R Z6874 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3931,(R Z7834 u111 111),(R u4 Z560 4)⟩,⟨Z1326,(R (R Z5119 u32 32) u96 96),Z1326,Z1326⟩,⟨(R Z2131 u106 106),(R Z6224 u111 111),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z7091 u46 46),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨Z736,(R Z4354 u91 91),Z736,Z736⟩,⟨Z1508,(R (R Z5513 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2416,Z6453,Z2416,Z2416⟩,⟨(R Z3263 u111 111),Z7242,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3359,(R Z7283 u46 46),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R (R Z4426 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1572,Z5557,Z1572,Z1572⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6519 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z181 1),Z3585,(R Z7458 u111 111),(R u1 Z181 1)⟩,⟨(R u53 Z1033 53),(R Z4820 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1848 68),Z5696,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2726 53),Z6754,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3784,(R (R Z7682 u46 46) u111 111),(R u1 Z395 1)⟩,⟨Z1195,(R (R Z4979 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2010,Z6042,Z2010,Z2010⟩,⟨(R Z2881 u64 64),(R (R Z6929 u77 77) u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z609,Z4080,Z609,Z609⟩,⟨Z1352,(R (R Z5343 u32 32) u96 96),Z1352,Z1352⟩,⟨Z2213,Z6294,Z2213,Z2213⟩,⟨(R u57 Z3014 57),Z7143,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3420,(R Z7333 u77 77),(R u4 (R u1 Z36 1) 4)⟩,⟨Z894,(R (R Z4450 u32 32) u96 96),Z894,Z894⟩,⟨Z1712,(R (R Z5597 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2599,(R Z6585 u46 46),Z2599,Z2599⟩⟩,⟨⟨Z250,Z3641,(R Z7486 u111 111),Z250⟩,⟨Z1088,(R Z4845 u78 78),Z1088,Z1088⟩,⟨(R u117 Z1903 117),(R Z5756 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2747 117),Z6785,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z464,Z3835,Z7743,Z464⟩,⟨(R u57 Z1242 57),Z5010,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2052 u48 48),Z6122,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2918 57),Z7017,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z664,Z4174,Z664,Z664⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5434 u32 32) u91 91) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u60 Z2256 60),(R Z6336 u46 46),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7178 u77 77),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3472,(R (R Z7379 u46 46) u77 77),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z940 u23 23),(R Z4566 u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1763 u106 106),(R (R Z5617 u32 32) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2647,Z6646,Z2647,Z2647⟩⟩,⟨⟨(R Z307 u23 23),Z3692,(R (R Z7561 u46 46) u111 111),(R Z307 u23 23)⟩,⟨Z1116,(R Z4870 u78 78),Z1116,Z1116⟩,⟨Z1954,Z5828,Z1954,Z1954⟩,⟨(R u53 Z2763 53),(R Z6836 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z532,Z3876,Z7806,Z532⟩,⟨Z1305,Z5035,Z1305,Z1305⟩,⟨(R u57 Z2086 57),Z6182,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2938 121),(R (R Z7065 u77 77) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z714,(R Z4314 u91 91),Z714,Z714⟩,⟨Z1474,(R Z5476 u91 91),Z1474,Z1474⟩,⟨(R (R Z2345 u77 77) u111 111),Z6402,(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨Z3209,(R Z7199 u111 111),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3545,Z7424,(R u68 Z162 68)⟩,⟨(R u4 Z989 4),(R Z4746 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1813,(R (R Z5645 u32 32) u96 96),Z1813,Z1813⟩,⟨(R u60 Z2681 60),Z6721,(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨(R u4 Z351 4),Z3733,Z7635,(R u4 Z351 4)⟩,⟨(R u87 Z1161 87),(R Z4937 u91 91),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1974,Z5985,Z1974,Z1974⟩,⟨(R u53 Z2818 53),Z6886,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z3986 u78 78),(R Z7840 u111 111),(R u4 Z566 4)⟩,⟨Z1330,(R (R Z5125 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2151,(R Z6238 u77 77),Z2151,Z2151⟩,⟨(R u57 Z2954 57),Z7112,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z753 u77 77) u111 111),(R (R Z4369 u32 32) u96 96),(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨Z1518,(R (R Z5519 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2420,Z6462,Z2420,Z2420⟩,⟨(R u128 (R u112 Z3304 112) 128),Z7249,(R u128 (R u112 Z3304 112) 128),(R u128 (R u112 Z3304 112) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,(R Z7295 u77 77),(R u65 Z22 65)⟩,⟨(R u1 Z825 1),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u87 Z1599 87),Z5565,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6542,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3593,(R Z7465 u111 111),(R u65 Z202 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u68 Z1857 68),(R Z5715 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2731 53),(R Z6764 u77 77),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3792,(R Z7694 u111 111),(R u65 Z415 65)⟩,⟨(R (R Z1207 u23 23) u32 32),(R (R Z4983 u32 32) u96 96),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R Z2024 u111 111),Z6068,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u128 Z2894 128),Z6939,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z619,Z4104,Z619,Z619⟩,⟨Z1364,(R (R Z5348 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2224,Z6310,Z2224,Z2224⟩,⟨(R u121 Z3039 121),(R Z7155 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3427,(R Z7344 u77 77),(R u68 (R u65 Z62 65) 68)⟩,⟨Z901,(R (R Z4456 u32 32) u96 96),Z901,Z901⟩,⟨Z1724,(R (R Z5602 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2607,(R Z6592 u111 111),Z2607,Z2607⟩⟩,⟨⟨Z270,Z3647,Z7506,Z270⟩,⟨Z1098,(R Z4851 u78 78),Z1098,Z1098⟩,⟨(R u117 Z1911 117),(R Z5774 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2751 117),(R Z6790 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3841,(R Z7760 u111 111),(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 Z1268 121),(R Z5016 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2056 u48 48),Z6138,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2926 57),(R (R Z7031 u46 46) u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4254 u91 91),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z5439 u32 32) u91 91) u96 96),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2275 112),Z6350,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7184 u46 46) u77 77),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3491,(R (R Z7388 u46 46) u77 77),(R u4 Z146 4)⟩,⟨(R u87 Z950 87),Z4695,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1771,(R (R Z5623 u32 32) u96 96),Z1771,Z1771⟩,⟨Z2659,(R Z6658 u46 46),Z2659,Z2659⟩⟩,⟨⟨Z322,Z3710,(R Z7574 u46 46),Z322⟩,⟨Z1120,(R Z4878 u78 78),Z1120,Z1120⟩,⟨Z1961,Z5858,Z1961,Z1961⟩,⟨(R u117 Z2783 117),(R Z6844 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z544 u91 91),Z3880,(R Z7813 u46 46),(R Z544 u91 91)⟩,⟨Z1314,Z5052,Z1314,Z1314⟩,⟨(R u57 Z2095 57),Z6200,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2942 121),Z7071,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z718,(R Z4326 u91 91),Z718,Z718⟩,⟨(R Z1496 u77 77),(R Z5494 u91 91),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u112 Z2377 112),Z6422,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3232 u64 64),Z7220,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3550,Z7434,(R u68 Z166 68)⟩,⟨(R u68 Z1004 68),(R Z4762 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1817,(R (R Z5652 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2696,Z6733,Z2696,Z2696⟩⟩,⟨⟨(R u68 Z365 68),Z3739,Z7643,(R u68 Z365 68)⟩,⟨(R u87 Z1167 87),(R Z4954 u91 91),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1978,Z5998,Z1978,Z1978⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6902,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z3994 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1336,Z5163,Z1336,Z1336⟩,⟨(R Z2161 u46 46),(R Z6254 u77 77),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2979 121),Z7120,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z757 u77 77) u111 111),Z4379,(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨Z1531,Z5526,Z1531,Z1531⟩,⟨(R u112 Z2491 112),(R Z6480 u46 46),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3321,(R Z7253 u46 46),Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37863 ok37863)
