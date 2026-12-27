import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s35752 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162439) (lf 7010555466210603302938) (lf 90117)) (node (lf 783718705347707014) (lf 1144026463994478620) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973352521) (lf 13690896460) (lf 5973352521) (lf 5973352521)) (node (lf 136905372803301) (lf 1022431477373730878) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1812062219) (lf 3391859) (lf 7969930276531855818784) (lf 1812062219)) (node (lf 792728653582860428) (lf 112155286749214) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893165199) (lf 8855446073854818779212) (lf 13893165199) (lf 13893165199)) (node (lf 13577312605488510992432) (lf 90169349013516) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812127763) (lf 1008901983103090734) (lf 127556100358206) (lf 1812127763)) (node (lf 12416606357) (lf 1144046255204073502) (lf 12416606357) (lf 12416606357)) (node (lf 119311441649815) (lf 1022401787203895308) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466164312) (lf 7969786151448175050766) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 33537051025429) (lf 1144039658604183652) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091053) (lf 9371972905825460846638) (lf 16980091053) (lf 16980091053)) (node (lf 15101305041) (lf 1022435873004388378) (lf 15101305041) (lf 15101305041)) (node (lf 3195157) (lf 118757188632596) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204363) (lf 3260753) (lf 104463939911706) (lf 1204363)) (node (lf 11342766245) (lf 1026938369496236060) (lf 11342766245) (lf 11342766245)) (node (lf 13893214411) (lf 139651802185806) (lf 13893214411) (lf 13893214411)) (node (lf 909411) (lf 1044959922079203408) (lf 909411) (lf 909411))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 7674674288259443916838) (lf 81000834017446539126980612)) (node (lf 97318524477583) (lf 688158) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901350691461164236816) (lf 8412724217184495861838) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974931) (lf 104463000387596) (lf 974931) (lf 974931))) (node (node (lf 10182981044251920580612) (lf 688133) (lf 14765719640) (lf 10182981044251920580612)) (node (lf 34638441930791) (lf 125355869110316) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526963769417) (lf 1022399588314824718) (lf 66526963769417) (lf 66526963769417)) (node (lf 1024123) (lf 127552879132686) (lf 1024123) (lf 1024123))) (node (node (lf 17044242358287) (lf 136347495153692) (lf 17044242358287) (lf 17044242358287)) (node (lf 17047216314) (lf 16107044918) (lf 17047216314) (lf 17047216314)) (node (lf 1876069) (lf 15235022880) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 6936696430122569564182) (lf 3408159) (lf 3408159)))) (node (node (node (lf 188423) (lf 3277145) (lf 7010510433512864399392) (lf 188423)) (node (lf 11745468587) (lf 1117019159478976540) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 125359358771296) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194605) (lf 78074720927756) (lf 7584194605) (lf 7584194605))) (node (node (lf 113811198713999) (lf 1089564) (lf 104465416306736) (lf 113811198713999)) (node (lf 8781505959783715618958) (lf 1144026463994478622) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8855378520966094717072) (lf 1117018059967332436) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8389599349) (lf 81373390077966) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677910037) (lf 16107233392) (lf 1677910037) (lf 1677910037)) (node (lf 16711622809) (lf 837765193840148526) (lf 16711622809) (lf 16711622809)) (node (lf 1810643) (lf 1022413882368851988) (lf 1810643) (lf 1810643)) (node (lf 2089087) (lf 6936696429023057936404) (lf 2089087) (lf 2089087))) (node (node (lf 87046200935750735069642768) (lf 5637586972) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 97926090784102505085681668) (lf 1144039658134208566) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563297027211302) (lf 1022425978204897318) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440941) (lf 96767089967126) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384583) (lf 3424615) (lf 7969840204539308245024) (lf 1384583)) (node (lf 33538124849165) (lf 1080958476085461022) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523139655) (lf 138554572243056) (lf 44535523139655) (lf 44535523139655)) (node (lf 8523735087) (lf 6493947545257412608012) (lf 8523735087) (lf 8523735087))) (node (node (lf 5436219409) (lf 245765) (lf 107764756545596) (lf 5436219409)) (node (lf 132503030833297) (lf 1117010363385823262) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544308436063486623812) (lf 8486529217773582450784) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147447) (lf 7674539167076483022862) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563877013) (lf 1026933971449659399) (lf 14563877013) (lf 14563877013)) (node (lf 105015911276699) (lf 927837186387722286) (lf 105015911276699) (lf 105015911276699)) (node (lf 2089185) (lf 1022431474689376278) (lf 2089185) (lf 2089185)) (node (lf 3178761) (lf 101165002326036) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 15033171996) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 8855355991966666555450) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498665) (lf 1022424879901212728) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309881) (lf 127553416003606) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 286731) (lf 3293511) (lf 7010591495007622332442) (lf 286731)) (node (lf 1035923583015338118) (lf 1080977167783411740) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399367) (lf 131955086458956) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803273) (lf 15235268670) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624254603) (lf 3539315) (lf 118757993938976) (lf 13624254603)) (node (lf 1433647) (lf 123151745204254) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 9371972922318135263308) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507191877809) (lf 7674638245168773726220) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161191059) (lf 123154362794038) (lf 108864805060676) (lf 14161191059)) (node (lf 12685090965) (lf 95669054717996) (lf 12685090965) (lf 12685090965)) (node (lf 16577650887) (lf 1022413881831981068) (lf 16577650887) (lf 16577650887)) (node (lf 136905775456441) (lf 7010609502809062080526) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 33537319477261) (lf 95660598870044) (lf 33537319477261) (lf 33537319477261)) (node (lf 34638576148511) (lf 927843783054671926) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101206689) (lf 1022407286104293408) (lf 15101206689) (lf 15101206689)) (node (lf 3162391) (lf 6125012669280108625942) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3424597) (lf 108861986488346) (lf 1597587)) (node (lf 11879653541) (lf 1135024762163740700) (lf 11879653541) (lf 11879653541)) (node (lf 13893198019) (lf 15435874388) (lf 13893198019) (lf 13893198019)) (node (lf 614443) (lf 14496325720) (lf 614443) (lf 614443))) (node (node (lf 112711552868493) (lf 3359103) (lf 7231979452087373643814) (lf 112711552868493)) (node (lf 131403519221903) (lf 15435874334) (lf 131403519221903) (lf 131403519221903)) (node (lf 132505178595529) (lf 9298194954321929224270) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023669) (lf 108861046964236) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 14362386518) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 139649520484396) (lf 34638307581975) (lf 34638307581975)) (node (lf 103972048137830297449857048) (lf 1022408384407977998) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1711436586065756268) (lf 7969669061156398088212) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10551816850933027127318) (lf 918828887084204060) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1597507) (lf 1144026463994478646) (lf 1597507) (lf 1597507)) (node (lf 107598382910851810972958756) (lf 1022420480512458788) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211553) (lf 7674566193072293806102) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1237127) (lf 3408225) (lf 7010555469509138186272) (lf 1237127)) (node (lf 11745452195) (lf 1135039055815114780) (lf 11745452195) (lf 11745452195)) (node (lf 112713566560397) (lf 138553498501216) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501005) (lf 6493920523659648335884) (lf 8389501005) (lf 8389501005))) (node (node (lf 927837190414786694) (lf 5637373957) (lf 118759067680816) (lf 927837190414786694)) (node (lf 62125695688749) (lf 1080977167783411742) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 1144040757645852756) (lf 1728595) (lf 1728595)) (node (lf 8389566549) (lf 6493929531958414721038) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214797333) (lf 16912523388) (lf 2214797333) (lf 2214797333)) (node (lf 34638710399003) (lf 113261375242286) (lf 34638710399003) (lf 34638710399003)) (node (lf 1728715) (lf 1022425976996937748) (lf 1728715) (lf 1728715)) (node (lf 1720444884832075838) (lf 990879888884105236) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 123156108083344) (lf 136347495350300) (lf 123156108083344) (lf 123156108083344)) (node (lf 125907840311491) (lf 113262180548666) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805324288199) (lf 15235072038) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522863) (lf 7010609507207108591638) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1384581) (lf 3342697) (lf 7305766425083811184672) (lf 1384581)) (node (lf 90673421238059478307602444) (lf 95661135872030) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12322920480632667160590) (lf 139654889193596) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175194319) (lf 7674539165976971395084) (lf 16175194319) (lf 16175194319))) (node (node (lf 14026940559) (lf 112159246352414) (lf 118759872987196) (lf 14026940559)) (node (lf 1080961229026295952) (lf 1080987063388209182) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12544308436063486509076) (lf 9150666047623862812768) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986798679) (lf 6493974567954688507918) (lf 7986798679) (lf 7986798679))) (node (node (lf 7969822190145161576596) (lf 125351037140999) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 855787295844155546) (lf 9298086850338686091310) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1761487) (lf 1044959918186889238) (lf 1761487) (lf 1761487)) (node (lf 3293449) (lf 990895282047123476) (lf 3293449) (lf 3293449))) (node (node (lf 11611185315) (lf 16643981340) (lf 11611185315) (lf 11611185315)) (node (lf 8486430125394151096454) (lf 1008908577555513402) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 124809335210040) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440955) (lf 7231844337501482516506) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548899) (lf 3457357) (lf 7674692296060883664922) (lf 548899)) (node (lf 3825541159) (lf 117653516222492) (lf 3825541159) (lf 3825541159)) (node (lf 14564270277) (lf 13825114190) (lf 14564270277) (lf 14564270277)) (node (lf 8855486620552901755048) (lf 15235317828) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476885643) (lf 3424633) (lf 91270471270436) (lf 11476885643)) (node (lf 34637904994319) (lf 12482723870) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192783) (lf 963883575726997582) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367650955440) (lf 990893082486964236) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12013756563) (lf 12482723845) (lf 114362497499206) (lf 12013756563)) (node (lf 12684927125) (lf 1026915279751790636) (lf 12684927125) (lf 12684927125)) (node (lf 1777753) (lf 1022424876948422668) (lf 1777753) (lf 1777753)) (node (lf 136905641107641) (lf 104463134605326) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10478020865789331144716) (lf 112155286552604) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 69823216705567) (lf 1135009369000722486) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709622460577) (lf 1022420480244023328) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293463) (lf 7231817313704694988822) (lf 3293463) (lf 3293463)))) (node (node (node (lf 172037) (lf 3359063) (lf 14765211674) (lf 172037)) (node (lf 15637815465) (lf 1080987063388209180) (lf 15637815465) (lf 15637815465)) (node (lf 1663115) (lf 17046683732) (lf 1663115) (lf 1663115)) (node (lf 1958059) (lf 1859804) (lf 1958059) (lf 1958059))) (node (node (lf 918828891648401540) (lf 3473791) (lf 108862791794726) (lf 918828891648401540)) (node (lf 105015105872015) (lf 17046683678) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178579145) (lf 9298276019115222040654) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023651) (lf 14765096972) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546404981246148614) (lf 15301640197) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 66524279136297) (lf 8855364991469339918380) (lf 66524279136297) (lf 66524279136297)) (node (lf 136904298930377) (lf 1022431474152505358) (lf 136904298930377) (lf 136904298930377)) (node (lf 14020088513050675347516) (lf 6789095454835348815892) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1318945) (lf 1135001672419213340) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 123151745450038) (lf 14161584323) (lf 14161584323)) (node (lf 1099005867797004452) (lf 124809335046180) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3195173) (lf 6789149499130388987926) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335889) (lf 3514795) (lf 7969786161343779700768) (lf 335889)) (node (lf 12550758539) (lf 1144052852273938460) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301325) (lf 136354743648356) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211047) (lf 7674512144379207122956) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731791) (lf 123154362794012) (lf 7674701319752812838968) (lf 2214731791)) (node (lf 11216124826914795094032) (lf 117653516222494) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1761491) (lf 1144050653250650196) (lf 1761491) (lf 1761491)) (node (lf 2040053) (lf 7305586271203111387150) (lf 2040053) (lf 2040053))) (node (node (lf 5972959257) (lf 17046741118) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124557991190806554) (lf 125356003328046) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 120960373571738) (lf 1044959918052671508) (lf 120960373571738) (lf 120960373571738)) (node (lf 17114718399) (lf 990882087907393556) (lf 17114718399) (lf 17114718399))) (node (node (lf 123156108083344) (lf 918836583665713180) (lf 123156108083344) (lf 123156108083344)) (node (lf 1026930679425286276) (lf 125356808634426) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394310) (lf 1022424879364341808) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195187) (lf 7969849206241004863510) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1646737) (lf 3285391) (lf 8560145022098342395936) (lf 1646737)) (node (lf 103915460059301) (lf 95663149137950) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448519) (lf 1026932871938080844) (lf 14027448519) (lf 14027448519)) (node (lf 16040911023) (lf 6936696424625011425292) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879587985) (lf 783720902088310828) (lf 107764890763326) (lf 11879587985)) (node (lf 11289668611578869858322) (lf 1080989262411497502) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12618104419557713788950) (lf 9372026978707803340900) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16712130791) (lf 7674566188674247294990) (lf 16712130791) (lf 16712130791))) (node (node (lf 10404098780955983101962) (lf 1144031962157006934) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 33539064438813) (lf 1080959575597416494) (lf 33539064438813) (lf 33539064438813)) (node (lf 139653010866382) (lf 1022408385213284378) (lf 139653010866382) (lf 139653010866382)) (node (lf 3244301) (lf 8560145015501272629268) (lf 3244301) (lf 3244301))) (node (node (lf 8412490009117514285188) (lf 112155823800348) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 8412679170193105797178) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 1022424880169648188) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195197) (lf 87971265249306) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 7231979445490303877146) (lf 1335429)) (node (lf 7046766629) (lf 131948912214044) (lf 7046766629) (lf 7046766629)) (node (lf 15638143177) (lf 126457662455886) (lf 15638143177) (lf 15638143177)) (node (lf 909421) (lf 1044959921408114758) (lf 909421) (lf 909421))) (node (node (lf 42333143965709) (lf 3187075) (lf 118758262374436) (lf 42333143965709)) (node (lf 97318524510375) (lf 1080966172666970142) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192777) (lf 1117005965339295822) (lf 62128917192777) (lf 62128917192777)) (node (lf 958563) (lf 7231979437793722482700) (lf 958563) (lf 958563))) (node (node (lf 46731190509587) (lf 13825064965) (lf 127556637229126) (lf 46731190509587)) (node (lf 1098979476094877844) (lf 113261241024556) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 66526963769431) (lf 124809334849548) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521802424) (lf 114358739402766) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 34636831121435) (lf 123151745007644) (lf 34636831121435) (lf 34636831121435)) (node (lf 69823216607263) (lf 14362001462) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876195) (lf 1022431475360464928) (lf 1876195) (lf 1876195)) (node (lf 3391773) (lf 84672461881366) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1220741) (lf 3490135) (lf 7010501426313609642016) (lf 1220741)) (node (lf 3959791659) (lf 1117018059967332380) (lf 3959791659) (lf 3959791659)) (node (lf 12248998395249496195084) (lf 131955757547606) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 130857051963562) (lf 6493893502061884063756) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 81604190059559036492267526) (lf 9059942428) (lf 127554489745446) (lf 81604190059559036492267526)) (node (lf 7010555477762724118670) (lf 1008918473160097822) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353737) (lf 1135030259721961556) (lf 132506252353737) (lf 132506252353737)) (node (lf 1859763) (lf 5903624714399380570126) (lf 1859763) (lf 1859763))) (node (node (lf 963853893275631750) (lf 15436128358) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11511308765289750265880) (lf 95663149203502) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1117015867454570648) (lf 15234875406) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16980541628) (lf 990876590349172756) (lf 16980541628) (lf 16980541628))) (node (node (lf 53328528793617) (lf 1116988373152940060) (lf 53328528793617) (lf 53328528793617)) (node (lf 1613893) (lf 1035945568885194806) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1022418281623388198) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 990883187553255446) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760605869320014184452) (lf 3457381) (lf 7969822190140798730272) (lf 79791760605869320014184452)) (node (lf 24741897609229) (lf 11543085086) (lf 24741897609229) (lf 24741897609229)) (node (lf 990906280989769868) (lf 136354877866086) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8523735143) (lf 6124994649384040972300) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473613) (lf 136347495137287) (lf 118759604551736) (lf 3288473613)) (node (lf 132503030849709) (lf 136347495596062) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728659) (lf 9298194958719975735382) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 6493947546356924235790) (lf 2023543) (lf 2023543))) (node (node (lf 12416393367) (lf 1026932874287022156) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648939) (lf 139649654702126) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218701) (lf 1022413882503069718) (lf 139103322218701) (lf 139103322218701)) (node (lf 3449251) (lf 990888684977258516) (lf 3449251) (lf 3449251))) (node (node (lf 11476967587) (lf 13690830876) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 138550948364346) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 124809335144496) (lf 1908841) (lf 1908841)) (node (lf 3178809) (lf 108861718052886) (lf 3178809) (lf 3178809)))) (node (node (node (lf 7379454317793767374980) (lf 3457393) (lf 107762877497376) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 1116988373152940062) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448463) (lf 8855401037858544992332) (lf 14027448463) (lf 14027448463)) (node (lf 9372026984762097385646) (lf 990879888347234316) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1204243) (lf 11543814188) (lf 114361960628286) (lf 1204243)) (node (lf 12550824099) (lf 1080990361923141662) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 9372063008604333998182) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 90169483231246) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236565) (lf 1144037459715145824) (lf 18143888236565) (lf 18143888236565)) (node (lf 1423171021246398492) (lf 8486511175887282241582) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 193520556769312) (lf 1022421579353014298) (lf 193520556769312) (lf 193520556769312)) (node (lf 3211535) (lf 990900779605344276) (lf 3211535) (lf 3211535))) (node (node (lf 88858040197222780681601030) (lf 1035940071326973980) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028807) (lf 9371972912422530613306) (lf 7047028807) (lf 7047028807)) (node (lf 136904835916005) (lf 124809335242812) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195205) (lf 6789149501329412243482) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 7674638252865355120666) (lf 286725)) (node (lf 8486285992611741450374) (lf 113255335444508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094345) (lf 117661435084876) (lf 7047094345) (lf 7047094345)) (node (lf 132506789388489) (lf 972881979761164350) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9597722763) (lf 3424627) (lf 990906277968871456) (lf 9597722763)) (node (lf 846773498580123788) (lf 113254932594718) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714383) (lf 8486529206778466173004) (lf 16040714383) (lf 16040714383)) (node (lf 13577312605488510795824) (lf 7010510422517748121612) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10134659219) (lf 1144009971790233646) (lf 7674737355146901635140) (lf 10134659219)) (node (lf 12685041829) (lf 1135043453861691422) (lf 12685041829) (lf 12685041829)) (node (lf 135804250415255) (lf 1022405085738827788) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543863466164280) (lf 990888684574605326) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 33537051025421) (lf 1144039658738401380) (lf 33537051025421) (lf 33537051025421)) (node (lf 138551150198956) (lf 9298194936729743179822) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101304993) (lf 124809334964250) (lf 15101304993) (lf 15101304993)) (node (lf 3227925) (lf 14765162516) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335435) (lf 3342673) (lf 990899680496353306) (lf 1335435)) (node (lf 11879653543) (lf 1035945568885194780) (lf 11879653543) (lf 11879653543)) (node (lf 13758980291) (lf 14362001492) (lf 13758980291) (lf 13758980291)) (node (lf 909355) (lf 15235416144) (lf 909355) (lf 909355))) (node (node (lf 81000834017453136398098436) (lf 3441021) (lf 990893084231794726) (lf 81000834017453136398098436)) (node (lf 131403519221927) (lf 14362001438) (lf 131403519221927) (lf 131403519221927)) (node (lf 123709085573325) (lf 8486511193479468286030) (lf 123709085573325) (lf 123709085573325)) (node (lf 974899) (lf 990899679556829196) (lf 974899) (lf 974899))) (node (node (lf 10182981046451145187332) (lf 1089620) (lf 15571058792) (lf 10182981046451145187332)) (node (lf 34638441930775) (lf 131952938975276) (lf 34638441930775) (lf 34638441930775)) (node (lf 103971162662587912732344344) (lf 1022401787338113038) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1040507) (lf 5682272796012252938260) (lf 1040507) (lf 1040507))) (node (node (lf 34636696870935) (lf 138546786844700) (lf 34636696870935) (lf 34636696870935)) (node (lf 139650796044462) (lf 16643981366) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731139018789) (lf 1022408385884373028) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490079) (lf 7010483406417541988374) (lf 3490079) (lf 3490079)))) (node (node (node (lf 319495) (lf 3342681) (lf 7969741125347505913888) (lf 319495)) (node (lf 11611234467) (lf 1135033558256893980) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301387) (lf 126458870415456) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389501029) (lf 5682263784414951669772) (lf 8389501029) (lf 8389501029))) (node (node (lf 783705509597364358) (lf 229383) (lf 107763951239216) (lf 783705509597364358)) (node (lf 8781505959233624260750) (lf 113255335444510) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8855446076609906966672) (lf 1144039658134208596) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8121131109) (lf 5682272792713718054926) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214797335) (lf 16643981317) (lf 2214797335) (lf 2214797335)) (node (lf 136351858360472) (lf 8412553062806469427246) (lf 136351858360472) (lf 136351858360472)) (node (lf 1810635) (lf 1022418280415428628) (lf 1810635) (lf 1810635)) (node (lf 1720444884832141422) (lf 7010483405318030360596) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10625756950164884619280) (lf 117653515976732) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 97926681079912863791333380) (lf 1117019159478976566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726957799) (lf 1022431475763118118) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457325) (lf 7674674279463350894614) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646727) (lf 3457383) (lf 990895282852429856) (lf 1646727)) (node (lf 90671650296583557193433100) (lf 1116987273641295902) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523106831) (lf 139654083887216) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 6789095450437302304780) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956877) (lf 1089566) (lf 108864268189756) (lf 9731956877)) (node (lf 797232803100295312) (lf 1135024762163740702) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544182333624451366932) (lf 8855464099248444571744) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8523800679) (lf 7969687072256372719630) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416458905) (lf 1144027564110495822) (lf 12416458905) (lf 12416458905)) (node (lf 105015911211163) (lf 8265069182209072152622) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101255887) (lf 972859989528608790) (lf 15101255887) (lf 15101255887)) (node (lf 3211529) (lf 7010609506107596963860) (lf 3211529) (lf 3211529))) (node (node (lf 10773096719422698307588) (lf 15301640220) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 118211393151171) (lf 9371864826031473524794) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642343) (lf 1022425979412856888) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326265) (lf 6493974574551758274586) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 548875) (lf 3342663) (lf 990893083426488346) (lf 548875)) (node (lf 1384489) (lf 1117005965339246620) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 136353133035596) (lf 14564270279) (lf 14564270279)) (node (lf 136905372803241) (lf 1022425980218163268) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403045515) (lf 3252619) (lf 14765260832) (lf 10403045515)) (node (lf 26941189349391) (lf 136347495350302) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843434573) (lf 9150621000632472748108) (lf 62127843434573) (lf 62127843434573)) (node (lf 132506789224625) (lf 990888684440387596) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403111059) (lf 138546787041287) (lf 8560226106682844512324) (lf 10403111059)) (node (lf 12416491669) (lf 8412499018511429255212) (lf 12416491669) (lf 12416491669)) (node (lf 14430036119) (lf 1022418279878557708) (lf 14430036119) (lf 14430036119)) (node (lf 136905775325369) (lf 103363622961166) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 33537050976269) (lf 3624124444) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216705591) (lf 102260219002934) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709890961617) (lf 1022408385615937568) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211543) (lf 6493947550754970746902) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3473749) (lf 990906277566218266) (lf 1597603)) (node (lf 12416524453) (lf 1144031961552699420) (lf 12416524453) (lf 12416524453)) (node (lf 1695947) (lf 16107044948) (lf 1695947) (lf 1695947)) (node (lf 109412288176133264657432618) (lf 15235481688) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 774698310208405636) (lf 3383707) (lf 7674701309857208188966) (lf 774698310208405636)) (node (lf 105015105904807) (lf 16107044894) (lf 105015105904807) (lf 105015105904807)) (node (lf 132506252353743) (lf 9371981930616901648462) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007267) (lf 990906276626694156) (lf 2007267) (lf 2007267))) (node (node (lf 47832447049751) (lf 15033171973) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855654) (lf 8855355984270085161004) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136904298930391) (lf 1022413881966198798) (lf 136904298930391) (lf 136904298930391)) (node (lf 14020088513050675347516) (lf 82473304375316) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10551816850933027127310) (lf 94563637493788) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4765294659) (lf 113255335444534) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 1022424878559035428) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244321) (lf 7969714098252183502870) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1368199) (lf 3440993) (lf 7231916398394055458848) (lf 1368199)) (node (lf 12550791339) (lf 1144046255204073500) (lf 12550791339) (lf 12550791339)) (node (lf 121509793849485) (lf 139653010145376) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389500973) (lf 6789068428839538032652) (lf 8389500973) (lf 8389500973))) (node (node (lf 927837190347636870) (lf 5637373959) (lf 14765391920) (lf 927837190347636870)) (node (lf 62125695688745) (lf 1117005965339246622) (lf 62125695688745) (lf 62125695688745)) (node (lf 5839167571) (lf 1117024657037197396) (lf 5839167571) (lf 5839167571)) (node (lf 7852564565) (lf 6936651389728249266190) (lf 7852564565) (lf 7852564565))) (node (node (lf 3825410069) (lf 16912449543) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665770) (lf 11677630510) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1728667) (lf 1022431474555158548) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902529086) (lf 87970862596116) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15033704600) (lf 138546787041308) (lf 15033704600) (lf 15033704600)) (node (lf 125907840344261) (lf 12482936890) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805324288167) (lf 1022418282294476848) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211569) (lf 990895282181341206) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1646725) (lf 3359083) (lf 7674701306558673305632) (lf 1646725)) (node (lf 97318390292645) (lf 837765192095219742) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858300615) (lf 8412643151291691417676) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194287) (lf 990876589812301836) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715085) (lf 113258757996574) (lf 14765490236) (lf 10805715085)) (node (lf 1080961228892078224) (lf 1135030259721961502) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1761367) (lf 9298240000213807661152) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 6936696425724523053070) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 136347495596039) (lf 1269787) (lf 1269787)) (node (lf 846779546229620890) (lf 9371873826633658515502) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 2089175) (lf 15234940950) (lf 2089175) (lf 2089175)) (node (lf 3326217) (lf 103364025614356) (lf 3326217) (lf 3326217))) (node (node (lf 15369281699) (lf 16912449564) (lf 15369281699) (lf 15369281699)) (node (lf 8486466154191170060422) (lf 1026922976333430842) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227529) (lf 1044959920468590648) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473723) (lf 7674566195271317061658) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 7969840201240773361690) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 123151745450012) (lf 7046766631) (lf 7046766631)) (node (lf 15638012101) (lf 117661569302606) (lf 15638012101) (lf 15638012101)) (node (lf 9150634525732254580904) (lf 1022431477910601798) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624369291) (lf 3449251) (lf 96768029491236) (lf 13624369291)) (node (lf 34637770711055) (lf 918836583665713182) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418185) (lf 1026933971449708622) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124760752) (lf 101164465455116) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14161240211) (lf 12483338298) (lf 990910678565584966) (lf 14161240211)) (node (lf 846777896962130068) (lf 102266124582956) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 53332287348821) (lf 1022425976460066828) (lf 53332287348821) (lf 53332287348821)) (node (lf 136904835801273) (lf 107761669537806) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10478020867438799912972) (lf 113254932398108) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 34638307647519) (lf 13690830902) (lf 34638307647519) (lf 34638307647519)) (node (lf 1013430876934635680) (lf 1022421579755667488) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3326231) (lf 7674539171474529533974) (lf 3326231) (lf 3326231)))) (node (node (node (lf 303109) (lf 3408215) (lf 127553684439066) (lf 303109)) (node (lf 15637881001) (lf 1135030259721961500) (lf 15637881001) (lf 15637881001)) (node (lf 1679437) (lf 123159664394326) (lf 1679437) (lf 1679437)) (node (lf 1859787) (lf 15571116136) (lf 1859787) (lf 1859787))) (node (node (lf 1171471) (lf 3506559) (lf 114360350015526) (lf 1171471)) (node (lf 131404458746023) (lf 927853678659469342) (lf 131404458746023) (lf 131404458746023)) (node (lf 132506252353741) (lf 1080981565829988436) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023635) (lf 127552744914956) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279848181766) (lf 15301910628) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 66524279136281) (lf 8412679162496524402732) (lf 66524279136281) (lf 66524279136281)) (node (lf 136904298930329) (lf 1022435872199081998) (lf 136904298930329) (lf 136904298930329)) (node (lf 1711436585663037500) (lf 6936669407425293664276) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 18144022470681) (lf 11677319196) (lf 18144022470681) (lf 18144022470681)) (node (lf 13624729795) (lf 131948912214070) (lf 13624729795) (lf 13624729795)) (node (lf 1044961022799544484) (lf 1044959919126413348) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3260709) (lf 7010510428015306260502) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598033) (lf 3375461) (lf 990888685782564896) (lf 598033)) (node (lf 6862972516324592599178) (lf 783720896249823262) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793800333) (lf 138553766936676) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523751535) (lf 990873291277369356) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473615) (lf 125353386082332) (lf 990896383974686776) (lf 3288473615)) (node (lf 11216124826914660876304) (lf 123151745450014) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134467) (lf 8855446079352376918102) (lf 14430134467) (lf 14430134467)) (node (lf 16980549861) (lf 990874390923231246) (lf 16980549861) (lf 16980549861))) (node (node (lf 5973155865) (lf 17046757502) (lf 5973155865) (lf 5973155865)) (node (lf 105016045559987) (lf 131953073193006) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101305037) (lf 15234924564) (lf 15101305037) (lf 15101305037)) (node (lf 140204243271870) (lf 6789149498030877360148) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2617548835) (lf 1008908577555300380) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878448541828) (lf 126456320278586) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266394278) (lf 1022425978875985968) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424567) (lf 990896381692985366) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1384601) (lf 3375473) (lf 104464342564896) (lf 1384601)) (node (lf 95119232770189) (lf 1008901980485435422) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967751) (lf 1035940071327039564) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718415) (lf 7010483400919983849484) (lf 17114718415) (lf 17114718415))) (node (node (lf 14027071633) (lf 94566925910060) (lf 990900782423916606) (lf 14027071633)) (node (lf 1532083) (lf 1117018059967332382) (lf 1532083) (lf 1532083)) (node (lf 103367511405016791359471638) (lf 9372063007504822370404) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130775) (lf 7969714093854136991758) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627475) (lf 1026943869403299936) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860077) (lf 1144009971320127534) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843297) (lf 1022413882771505178) (lf 1843297) (lf 1843297)) (node (lf 3260685) (lf 104463537258516) (lf 3260685) (lf 3260685))) (node (node (lf 1368103) (lf 963882476215304220) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 9298167921729048674362) (lf 4899528773) (lf 4899528773)) (node (lf 108807456308923179341512744) (lf 1022425979681292348) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3350935) (lf 7010501423015074758682) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 7674701303260138422298) (lf 1138823)) (node (lf 3825606697) (lf 136347495596060) (lf 3825606697) (lf 3825606697)) (node (lf 8560262142083443769540) (lf 131955220676686) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 893027) (lf 15235334214) (lf 893027) (lf 893027))) (node (node (lf 42334217805837) (lf 3219847) (lf 14765293604) (lf 42334217805837)) (node (lf 105015240155307) (lf 1135009369000722462) (lf 105015240155307) (lf 105015240155307)) (node (lf 101553310987325458780586000) (lf 8855401038958056620110) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958547) (lf 7969849200743446724620) (lf 958547) (lf 958547))) (node (node (lf 46731190542357) (lf 13825515598) (lf 118761215164496) (lf 46731190542357)) (node (lf 1098981675118133396) (lf 11543412780) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 53332287332425) (lf 1044959917515800588) (lf 53332287332425) (lf 53332287332425)) (node (lf 9187586568371679461560) (lf 990910674807488526) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 18144022421519) (lf 125351036698652) (lf 18144022421519) (lf 18144022421519)) (node (lf 140200551866543) (lf 15033172022) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892579) (lf 1022435873407041568) (lf 1892579) (lf 1892579)) (node (lf 3490077) (lf 6125039690877872898070) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1351813) (lf 3178841) (lf 7231862355198526914592) (lf 1351813)) (node (lf 3959808043) (lf 1135032458745249820) (lf 3959808043) (lf 3959808043)) (node (lf 12249124497688531386380) (lf 136353804124246) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584194661) (lf 7010402336126691033100) (lf 7584194661) (lf 7584194661))) (node (node (lf 81605370651179753903570950) (lf 95666571690012) (lf 101166881374256) (lf 81605370651179753903570950)) (node (lf 8781505959783715651750) (lf 1080976068271767582) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353681) (lf 1144037459110920276) (lf 132506252353681) (lf 132506252353681)) (node (lf 1728691) (lf 6493920524759159963662) (lf 1728691) (lf 1728691))) (node (node (lf 117657945956486) (lf 15436144742) (lf 117657945956486) (lf 117657945956486)) (node (lf 11511308765289750265880) (lf 1116988373153005614) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1117012018962432152) (lf 1022401787740766228) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 139104597278908) (lf 84672327663636) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 53328528777241) (lf 102258474139676) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734412161093) (lf 1135024762163740726) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273252903) (lf 1022420480646676518) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260711) (lf 91269531746326) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1106053) (lf 3506533) (lf 101165807632416) (lf 1106053)) (node (lf 33538393350181) (lf 918828887084204062) (lf 33538393350181) (lf 33538393350181)) (node (lf 990904631520952460) (lf 138553901154406) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449927759) (lf 7010438364923710062604) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957261) (lf 139646432673799) (lf 14765457464) (lf 5435957261)) (node (lf 132503030849705) (lf 138546787287070) (lf 132503030849705) (lf 132503030849705)) (node (lf 48933972369477) (lf 9150666042126304673878) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523817079) (lf 6936669404126758780942) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563877015) (lf 1035940073407561804) (lf 14563877015) (lf 14563877015)) (node (lf 103916399648923) (lf 7600977388355065577518) (lf 103916399648923) (lf 103916399648923)) (node (lf 138553499295948) (lf 1022420479572934678) (lf 138553499295948) (lf 138553499295948)) (node (lf 3514795) (lf 96766955749396) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 13825064988) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 139650460008506) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243941) (lf 1044959919931719728) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211577) (lf 114359276273686) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1138699) (lf 3482023) (lf 7674737335355692335136) (lf 1138699)) (node (lf 103915728511117) (lf 1135002771930857502) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198023) (lf 9298122895628379537484) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 87970325725196) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 1035922481221517356) (lf 990910678028714046) (lf 1543675923)) (node (lf 12550824083) (lf 1117019159478976542) (lf 12550824083) (lf 12550824083)) (node (lf 14564384967) (lf 1022395190134030348) (lf 14564384967) (lf 14564384967)) (node (lf 1144050661371723990) (lf 990883187016384526) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 18143888236557) (lf 1035953267547095140) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107373) (lf 8855446057362144362542) (lf 12685107373) (lf 12685107373)) (node (lf 193520556703776) (lf 1022425977399590938) (lf 193520556703776) (lf 193520556703776)) (node (lf 3244303) (lf 108861583835156) (lf 3244303) (lf 3244303))) (node (node (lf 88859811084653856798556166) (lf 1080976068271767580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416069) (lf 9372026955618059157562) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803303) (lf 1044959920737026108) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227973) (lf 7010510430214329516058) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90119) (lf 3227975) (lf 990888685379911706) (lf 90119)) (node (lf 1035920284480454790) (lf 963883575726948380) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047159881) (lf 123158993305676) (lf 7047159881) (lf 7047159881)) (node (lf 136904835899593) (lf 124809335259198) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403029131) (lf 3473779) (lf 114359947362336) (lf 10403029131)) (node (lf 846771849111306380) (lf 5637586974) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8781587041621250719886) (lf 8855464088253328293964) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192074449) (lf 990883186882166796) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403094675) (lf 1144009971924451374) (lf 7969885260326791331908) (lf 10403094675)) (node (lf 12685041813) (lf 1144050653250650142) (lf 12685041813) (lf 12685041813)) (node (lf 14430134471) (lf 1022407284762116108) (lf 14430134471) (lf 14430134471)) (node (lf 13872496543863466033208) (lf 96766553096206) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 18143888187405) (lf 1144040758250029158) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 9298276001523035996206) (lf 1564735) (lf 1564735)) (node (lf 15101272273) (lf 1044959918455324698) (lf 15101272273) (lf 15101272273)) (node (lf 3277077) (lf 127553281785876) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3375445) (lf 107762474844186) (lf 1597579)) (node (lf 12416524455) (lf 1080981565829988380) (lf 12416524455) (lf 12416524455)) (node (lf 1679563) (lf 15033172052) (lf 1679563) (lf 1679563)) (node (lf 811083) (lf 124809335472216) (lf 811083) (lf 811083))) (node (node (lf 112709673787531) (lf 3473789) (lf 101166210285606) (lf 112709673787531)) (node (lf 105015240155279) (lf 15033171998) (lf 105015240155279) (lf 105015240155279)) (node (lf 132505178595533) (lf 8855446074954330406990) (lf 132505178595533) (lf 132505178595533)) (node (lf 811059) (lf 107761535320076) (lf 811059) (lf 811059))) (node (node (lf 10268876947) (lf 1106004) (lf 10268876947) (lf 10268876947)) (node (lf 31339772698647) (lf 136350985551916) (lf 31339772698647) (lf 31339772698647)) (node (lf 103972048106303450790821912) (lf 1022405085873045518) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1007675) (lf 5903633724897170210836) (lf 1007675) (lf 1007675))) (node (node (lf 34636696870927) (lf 139646432690204) (lf 34636696870927) (lf 34636696870927)) (node (lf 17047216302) (lf 16912449590) (lf 17047216302) (lf 17047216302)) (node (lf 107598678076773038304280644) (lf 1022413883442593828) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522847) (lf 7231844335302459260950) (lf 3522847) (lf 3522847)))) (node (node (node (lf 581639) (lf 3318163) (lf 91270202834976) (lf 581639)) (node (lf 12550774955) (lf 1144040757645852700) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082829) (lf 131956428636256) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693645) (lf 5903624713299868942348) (lf 7315693645) (lf 7315693645))) (node (node (lf 927820697673220230) (lf 112159246352412) (lf 108863462883376) (lf 927820697673220230)) (node (lf 1450033) (lf 1008919572671741982) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906933904) (lf 1080990361923141716) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8121131093) (lf 5903633721598635327502) (lf 8121131093) (lf 8121131093))) (node (node (lf 3825410071) (lf 16644087928) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 9297996778346138517550) (lf 1531963) (lf 1531963)) (node (lf 1810587) (lf 1022420479438716948) (lf 1810587) (lf 1810587)) (node (lf 14093884496544902529086) (lf 7674566191972782178324) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10625756950164750401552) (lf 125351036895260) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 97926681115941660810297348) (lf 1135033558256894006) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777095) (lf 1022435873809694758) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359023) (lf 990893083158052886) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1187973) (lf 3506535) (lf 103364830920736) (lf 1187973)) (node (lf 90673421238059478307651596) (lf 1135001672419213342) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12322920481182758551622) (lf 138555109113976) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175194343) (lf 6936669403027247153164) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715087) (lf 245767) (lf 114361826410556) (lf 10805715087)) (node (lf 1080961229026328744) (lf 1144031961552699422) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12544308436063486623764) (lf 9298185957018279116896) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523800663) (lf 990876589946519566) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563942553) (lf 123154362794068) (lf 14563942553) (lf 14563942553)) (node (lf 855787295844221098) (lf 8412643134799017001006) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 17114603735) (lf 1022435872735952918) (lf 17114603735) (lf 17114603735)) (node (lf 3227913) (lf 7674692292762348781588) (lf 3227913) (lf 3227913))) (node (node (lf 88255274378863047984037892) (lf 15435874332) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023109831) (lf 8265069188806141919290) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243913) (lf 1022431476971077688) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359035) (lf 6936696432321592819738) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3375437) (lf 101165404979226) (lf 286739)) (node (lf 2751782949) (lf 1135020364117164060) (lf 2751782949) (lf 2751782949)) (node (lf 15638012103) (lf 138552156323916) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063176) (lf 1022431477776384068) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476787339) (lf 3375481) (lf 127554087092256) (lf 11476787339)) (node (lf 34637904994343) (lf 138546787041310) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523155985) (lf 9298194953222417596492) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507124957392) (lf 96766418878476) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12013723795) (lf 139646903238710) (lf 14765555780) (lf 12013723795)) (node (lf 16443187365) (lf 8855220876281263800364) (lf 16443187365) (lf 16443187365)) (node (lf 16577650839) (lf 1022420478901846028) (lf 16577650839) (lf 16577650839)) (node (lf 136905641238745) (lf 7969849201842958352398) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10478020867438799962132) (lf 102258473943068) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 34638576082975) (lf 963872580610506806) (lf 34638576082975) (lf 34638576082975)) (node (lf 123709890961569) (lf 1022413883174158368) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227927) (lf 6936669408524805292054) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 114359544709146) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 1026943867054456860) (lf 15637749925) (lf 15637749925)) (node (lf 13893197963) (lf 16643981396) (lf 13893197963) (lf 13893197963)) (node (lf 1958115) (lf 127558584336488) (lf 1958115) (lf 1958115))) (node (node (lf 918813498284261508) (lf 3408255) (lf 990896382766727206) (lf 918813498284261508)) (node (lf 96218744414351) (lf 16643981342) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178595473) (lf 9150666037728258162766) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007251) (lf 114358605185036) (lf 2007251) (lf 2007251))) (node (node (lf 84022336846697872777953286) (lf 15033475168) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730988573316399126) (lf 9150503889449974857772) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136903762043081) (lf 1022420479036063758) (lf 136903762043081) (lf 136903762043081)) (node (lf 1711436586065756220) (lf 5903651739295679725588) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10551816850933027094542) (lf 1008900880973791260) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 13356277955) (lf 1008919572671742006) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 1022425978070679588) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277089) (lf 990879889018322966) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1630343) (lf 3473761) (lf 7305703374689027883040) (lf 1630343)) (node (lf 11745452171) (lf 1135043453861691420) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301381) (lf 126459138850916) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 6936642381429482881036) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187857) (lf 9060384796) (lf 127555160834096) (lf 1187857)) (node (lf 62125695672361) (lf 1135020364117164062) (lf 62125695672361) (lf 62125695672361)) (node (lf 5704933443) (lf 1135039055815114836) (lf 5704933443) (lf 5704933443)) (node (lf 16980582645) (lf 7010438366023221690382) (lf 16980582645) (lf 16980582645))) (node (node (lf 5972893717) (lf 16912539772) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550665754) (lf 117659421818926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1663131) (lf 1022435872601735188) (lf 1663131) (lf 1663131)) (node (lf 17114783983) (lf 7010501419716539875348) (lf 17114783983) (lf 17114783983))) (node (node (lf 15033704592) (lf 139646432886812) (lf 15033704592) (lf 15033704592)) (node (lf 918844288368394372) (lf 117660227125306) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608413863) (lf 1022420481317765168) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244337) (lf 103364159832086) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1253521) (lf 3457387) (lf 7969849211738563002400) (lf 1253521)) (node (lf 103915728511147) (lf 11677319198) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448523) (lf 9371873843126332932172) (lf 14027448523) (lf 14027448523)) (node (lf 17114718439) (lf 84671790792716) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456909) (lf 123154362794014) (lf 127555966140476) (lf 11879456909)) (node (lf 1466419) (lf 1144037459110920222) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 9298194966416557129828) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 7010483402019495477262) (lf 7986667575) (lf 7986667575))) (node (node (lf 17044376608787) (lf 1026938369496236039) (lf 17044376608787) (lf 17044376608787)) (node (lf 855786745484361882) (lf 1026916379263664174) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2089167) (lf 1022405086678351898) (lf 2089167) (lf 2089167)) (node (lf 3178765) (lf 7231979442191768993812) (lf 3178765) (lf 3178765))) (node (node (lf 11611218085) (lf 17046683676) (lf 11611218085) (lf 11611218085)) (node (lf 8486466157489772093574) (lf 1135009369000935482) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454227497) (lf 15235219512) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506491) (lf 7969714100451206758426) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 990895282449776666) (lf 1138821)) (node (lf 3288670245) (lf 125351037141020) (lf 3288670245) (lf 3288670245)) (node (lf 14564335817) (lf 123159127523406) (lf 14564335817) (lf 14564335817)) (node (lf 9150666052579047833768) (lf 1022435875957178438) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7453250302387237781643) (lf 3473785) (lf 103365099356196) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 927843783054671902) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192781) (lf 1035941170838667342) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506722107568) (lf 990895281510252556) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 7748434236364146507923) (lf 12483354682) (lf 118760544075846) (lf 7748434236364146507923)) (node (lf 1098981675520901284) (lf 8264979109117012951084) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 66526426882133) (lf 1022431474018287628) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531563521933528) (lf 990900779202691086) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 18144022454295) (lf 5637390364) (lf 18144022454295) (lf 18144022454295)) (node (lf 69823216672815) (lf 13825065014) (lf 69823216672815) (lf 69823216672815)) (node (lf 827491) (lf 1022424878290599968) (lf 827491) (lf 827491)) (node (lf 3162395) (lf 7969687076654419230742) (lf 3162395) (lf 3162395)))) (node (node (node (lf 565253) (lf 3424599) (lf 6493992592248802672672) (lf 565253)) (node (lf 1400875) (lf 1035953265466703900) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 125358687682646) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859755) (lf 5682236762817187397644) (lf 1859755) (lf 1859755))) (node (node (lf 43432789811215) (lf 3539327) (lf 118758396592166) (lf 43432789811215)) (node (lf 131403384938639) (lf 112155823800350) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085556881) (lf 1026943867054456916) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023603) (lf 5534689832924518449166) (lf 2023603) (lf 2023603))) (node (node (lf 83573018345606) (lf 15301927012) (lf 83573018345606) (lf 83573018345606)) (node (lf 1405154423445192728) (lf 9298167914032467279916) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1117015867454570696) (lf 124809334865934) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104664395965) (lf 7010456383720266088468) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 18144022470673) (lf 1026916379263352860) (lf 18144022470673) (lf 18144022470673)) (node (lf 14161633475) (lf 138546787287094) (lf 14161633475) (lf 14161633475)) (node (lf 9003056068993060733092) (lf 15235055652) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309861) (lf 7305658333195195957270) (lf 3309861) (lf 3309861)))) (node (node (node (lf 335897) (lf 3391845) (lf 96767761055776) (lf 335897)) (node (lf 1417261) (lf 94561624227870) (lf 1417261) (lf 1417261)) (node (lf 990906280989769924) (lf 139653278580836) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7584211023) (lf 81373255860236) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957263) (lf 126452763508764) (lf 104465953177656) (lf 5435957263)) (node (lf 97318524526761) (lf 125351037141022) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 8486529212276024311894) (lf 14430134419) (lf 14430134419)) (node (lf 2072821) (lf 82472901722126) (lf 2072821) (lf 2072821))) (node (node (lf 10268893333) (lf 1008918475777507404) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559979) (lf 136351119769646) (lf 105016045559979) (lf 105016045559979)) (node (lf 16980386013) (lf 1022405086409916438) (lf 16980386013) (lf 16980386013)) (node (lf 3162371) (lf 990883187419037716) (lf 3162371) (lf 3162371))) (node (node (lf 3422855203) (lf 1080966172666970140) (lf 3422855203) (lf 3422855203)) (node (lf 1026932878649892996) (lf 131953878499386) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8781695141208057757862) (lf 1022431476434206768) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473719) (lf 104463671476246) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1646745) (lf 3408241) (lf 7674728328156437577760) (lf 1646745)) (node (lf 103915460059277) (lf 1035923578652311582) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858267791) (lf 1144026463994544204) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718383) (lf 7674566187574735667212) (lf 17114718383) (lf 17114718383))) (node (node (lf 14027202705) (lf 837764097616855084) (lf 108864402407486) (lf 14027202705)) (node (lf 1466531) (lf 1135032458745249822) (lf 1466531) (lf 1466531)) (node (lf 12618104419007622332438) (lf 9298240003512342544486) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114783975) (lf 990879888481452046) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550627467) (lf 1035951068658057312) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860061) (lf 8855401021365870575662) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332287299617) (lf 1022418280818081818) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326221) (lf 990899680093700116) (lf 3326221) (lf 3326221))) (node (node (lf 56628540153895) (lf 1008918473160097820) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436416071) (lf 9371954898024021098554) (lf 5436416071) (lf 5436416071)) (node (lf 108807751488355205353373736) (lf 1022431477239513148) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3547567) (lf 990882088310046746) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 7969849208440028119066) (lf 1204359)) (node (lf 7046832169) (lf 138546787287068) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 136353267253326) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 1022435876628267088) (lf 893003) (lf 893003))) (node (node (lf 80999653353768227677749252) (lf 3375485) (lf 990888686185218086) (lf 80999653353768227677749252)) (node (lf 97318524510351) (lf 13690830878) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901283135817486237712) (lf 9150548944137946316878) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958515) (lf 990896381021896716) (lf 958515) (lf 958515))) (node (node (lf 10182728842672787832836) (lf 13825064967) (lf 14765654096) (lf 10182728842672787832836)) (node (lf 1098981675520786580) (lf 117659287601196) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 66526963769429) (lf 15234859020) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531562716496056) (lf 118756785979406) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 34636831121431) (lf 126450682544156) (lf 34636831121431) (lf 34636831121431)) (node (lf 12819316910) (lf 15301640246) (lf 12819316910) (lf 12819316910)) (node (lf 1859779) (lf 124809335013408) (lf 1859779) (lf 1859779)) (node (lf 3522845) (lf 6493974572352735019030) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1613957) (lf 3211609) (lf 90170691190816) (lf 1613957)) (node (lf 3959775267) (lf 1144039658134208540) (lf 3959775267) (lf 3959775267)) (node (lf 12249124496039062568972) (lf 138552827412566) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389533805) (lf 7674485122781442850828) (lf 8389533805) (lf 8389533805))) (node (node (lf 81605370723237347941498886) (lf 9060139036) (lf 103365904662576) (lf 81605370723237347941498886)) (node (lf 8781442908838841073806) (lf 1117004865827602462) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8855446076609906966728) (lf 1035953265466703956) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1108019663920054450) (lf 7010429358823966933006) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 117657878806662) (lf 16107044869) (lf 117657878806662) (lf 117657878806662)) (node (lf 1405189058262794264) (lf 1135002771930923054) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9150593986187843141784) (lf 1022405086275698708) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16980345020) (lf 6493974571253223391252) (lf 16980345020) (lf 16980345020))) (node (node (lf 53328528777233) (lf 442396) (lf 53328528777233) (lf 53328528777233)) (node (lf 55531042054213) (lf 1035951066443415606) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 1022421580158320678) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309863) (lf 7674638250666331865110) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187975) (lf 3359079) (lf 7010609512704666730528) (lf 1187975)) (node (lf 26941055082509) (lf 1008900880973791262) (lf 26941055082509) (lf 26941055082509)) (node (lf 990906280989720716) (lf 139653412798566) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7449927727) (lf 82472767504396) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288604689) (lf 3624124421) (lf 990896384243122236) (lf 3288604689)) (node (lf 132503030849681) (lf 139646433132574) (lf 132503030849681) (lf 132503030849681)) (node (lf 64327403610181) (lf 9298239994716249522262) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147495) (lf 7010456380421731205134) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805780629) (lf 1080976069681348684) (lf 10805780629) (lf 10805780629)) (node (lf 103916399583387) (lf 8412634127599762243630) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843415) (lf 1022421579084578838) (lf 1843415) (lf 1843415)) (node (lf 3547567) (lf 7969822183543728963604) (lf 3547567) (lf 3547567))) (node (node (lf 12013854883) (lf 688156) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 7600977394952135344186) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 15235153968) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227961) (lf 118757322850326) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1006739467) (lf 3506545) (lf 7969885240535582031904) (lf 1006739467)) (node (lf 103915460010125) (lf 1144009971319816222) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893197967) (lf 9371909871923351961676) (lf 13893197967) (lf 13893197967)) (node (lf 62129454063665) (lf 7010501415318493364236) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812111379) (lf 11678031918) (lf 118760007204926) (lf 1812111379)) (node (lf 12685090995) (lf 1135033558256893982) (lf 12685090995) (lf 12685090995)) (node (lf 16577667287) (lf 1022398488668962828) (lf 16577667287) (lf 16577667287)) (node (lf 2039929) (lf 91268994875406) (lf 2039929) (lf 2039929))) (node (node (lf 33537319477275) (lf 1080989262411497479) (lf 33537319477275) (lf 33537319477275)) (node (lf 16980091067) (lf 9298167915131978907694) (lf 16980091067) (lf 16980091067)) (node (lf 1585320401054597152) (lf 1022431474957811738) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260687) (lf 990906277163565076) (lf 3260687) (lf 3260687))) (node (node (lf 88859811120682653817520134) (lf 1117004865827602460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286981) (lf 9298276008120105762874) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404841) (lf 15235252284) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260741) (lf 990883187821690906) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155659) (lf 3260743) (lf 96767358402586) (lf 155659)) (node (lf 1035923583082487942) (lf 1008919572671741980) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13490512069) (lf 125358016593996) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899561) (lf 1044959920871243838) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476770955) (lf 3506547) (lf 990910676015448096) (lf 11476770955)) (node (lf 846773498580074636) (lf 117653515976734) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1712209) (lf 9150611993433217990732) (lf 1712209) (lf 1712209)) (node (lf 132507192074417) (lf 91268860657676) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013707411) (lf 1089590) (lf 8560181070686570725444) (lf 12013707411)) (node (lf 12685090981) (lf 1144052852273938462) (lf 12685090981) (lf 12685090981)) (node (lf 14430134423) (lf 1022408384273760268) (lf 14430134423) (lf 14430134423)) (node (lf 136905775456473) (lf 101164599672846) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 33537319477269) (lf 94560953024540) (lf 33537319477269) (lf 33537319477269)) (node (lf 34638576148527) (lf 12482723894) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101272225) (lf 15234973722) (lf 15101272225) (lf 15101272225)) (node (lf 3293461) (lf 5903651740395191353366) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335443) (lf 3391829) (lf 990900780007997466) (lf 1335443)) (node (lf 15637749927) (lf 1117010363385823260) (lf 15637749927) (lf 15637749927)) (node (lf 13758980235) (lf 15301640276) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 1044959922616074328) (lf 811051) (lf 811051))) (node (node (lf 112711552835723) (lf 3506557) (lf 103365233573926) (lf 112711552835723)) (node (lf 131404458762415) (lf 15301640222) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912858316945) (lf 9298167932724164952142) (lf 114912858316945) (lf 114912858316945)) (node (lf 111830139851395718072385586) (lf 990900779068473356) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83572884127876) (lf 14362001413) (lf 83572884127876) (lf 83572884127876)) (node (lf 30239992635415) (lf 138550008840236) (lf 30239992635415) (lf 30239992635415)) (node (lf 103972048137830297584074776) (lf 1022407284896333838) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072701) (lf 6789077440436839301140) (lf 2072701) (lf 2072701))) (node (node (lf 34636696838159) (lf 11543085084) (lf 34636696838159) (lf 34636696838159)) (node (lf 139650796044462) (lf 17046683702) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076773038304280612) (lf 1022418281489170468) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178785) (lf 7305631311597431685142) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1171591) (lf 3375457) (lf 6789194540624220913696) (lf 1171591)) (node (lf 11611234443) (lf 1117024657037197340) (lf 11611234443) (lf 11611234443)) (node (lf 121509793849541) (lf 136354475212896) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315693613) (lf 6051198665889813790732) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600842263877932630150) (lf 113258757996572) (lf 114361021104176) (lf 7600842263877932630150)) (node (lf 26941189365801) (lf 1035941170838618142) (lf 26941189365801) (lf 26941189365801)) (node (lf 8855446076609772716176) (lf 1117019159478976596) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8389566565) (lf 6124994650483552600078) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972893719) (lf 16912449541) (lf 5972893719) (lf 5972893719)) (node (lf 34638710399019) (lf 112161863598126) (lf 34638710399019) (lf 34638710399019)) (node (lf 14832722075) (lf 1022421578950361108) (lf 14832722075) (lf 14832722075)) (node (lf 1720444884832141374) (lf 7969714097152671875092) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10805772432) (lf 131948911968284) (lf 10805772432) (lf 10805772432)) (node (lf 125907571876035) (lf 112162668904506) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407277777063) (lf 1044959919260631078) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457327) (lf 101165136543766) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1253509) (lf 3309929) (lf 7231979448788838760480) (lf 1253509)) (node (lf 90673421238057828838834188) (lf 1144008871808172062) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12322920481182758551566) (lf 139654620758136) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114734831) (lf 7010456379322219577356) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879456911) (lf 1105950) (lf 990910677894496316) (lf 11879456911)) (node (lf 1080961229026328720) (lf 1026943867054456862) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12544308434414017740820) (lf 8855473106447699329120) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523800631) (lf 84671925010446) (lf 8523800631) (lf 8523800631))) (node (node (lf 14564139161) (lf 125353251864660) (lf 14564139161) (lf 14564139161)) (node (lf 855787295844221082) (lf 8855364992568851546158) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 17114603727) (lf 124809334931478) (lf 17114603727) (lf 17114603727)) (node (lf 3260681) (lf 7969840197942238478356) (lf 3260681) (lf 3260681))) (node (node (lf 10773348923201055662084) (lf 16107044892) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 7896134315035445444742) (lf 8412643141396086767674) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500754985) (lf 1022435875017654328) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391803) (lf 7010483408616565243930) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548883) (lf 3440973) (lf 7010609509406131847194) (lf 548883)) (node (lf 3288670247) (lf 1144027563506122780) (lf 3288670247) (lf 3288670247)) (node (lf 14027399365) (lf 139651667968076) (lf 14027399365) (lf 14027399365)) (node (lf 9150666052579048063144) (lf 1044959921273897028) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624270987) (lf 3408249) (lf 7010510435711887654948) (lf 13624270987)) (node (lf 26941189316623) (lf 139646432886814) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434569) (lf 9371981929517390020684) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507124957360) (lf 7010591487311040937996) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 14161207443) (lf 139647037456438) (lf 8560226107782356140102) (lf 14161207443)) (node (lf 16443187349) (lf 11543167020) (lf 16443187349) (lf 16443187349)) (node (lf 9076770979996205891734) (lf 1022421578413490188) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641238713) (lf 990896381156114446) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10478020867438799962124) (lf 245788) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 69823216705583) (lf 1116994970222805046) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890896033) (lf 1022418281220735008) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277079) (lf 7010456384819777716246) (lf 3277079) (lf 3277079)))) (node (node (node (lf 106501) (lf 3539285) (lf 118757591285786) (lf 106501)) (node (lf 12416589993) (lf 1035951066443415580) (lf 12416589993) (lf 12416589993)) (node (lf 1663171) (lf 16912449620) (lf 1663171) (lf 1663171)) (node (lf 1958091) (lf 1802339) (lf 1958091) (lf 1958091))) (node (node (lf 918828891447050372) (lf 3441023) (lf 104464745218086) (lf 918828891447050372)) (node (lf 105015105904783) (lf 16912449566) (lf 105015105904783) (lf 105015105904783)) (node (lf 123709085556937) (lf 9298239990318203011150) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007219) (lf 118756651761676) (lf 2007219) (lf 2007219))) (node (node (lf 84023517438318590189256710) (lf 15033491552) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515577) (lf 8265069181109560524844) (lf 1515577) (lf 1515577)) (node (lf 136903762043033) (lf 1022425976594284558) (lf 136903762043033) (lf 136903762043033)) (node (lf 1711436586065690684) (lf 6493947549655459119124) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10551816850382935736334) (lf 1080958476085461020) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 13624713411) (lf 1144027563506122806) (lf 13624713411) (lf 13624713411)) (node (lf 1099005867797004484) (lf 1022431475628900388) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3178789) (lf 87970996813846) (lf 3178789) (lf 3178789)))) (node (node (node (lf 204817) (lf 3490145) (lf 7674638256163890004000) (lf 204817)) (node (lf 12550758563) (lf 1144050653250650140) (lf 12550758563) (lf 12550758563)) (node (lf 114912724033677) (lf 131956697071716) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 7231790286609372577804) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 117656804573212) (lf 103366441533496) (lf 1140973581)) (node (lf 11215841098488869093392) (lf 1144027563506122782) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5704933395) (lf 1144046255204073556) (lf 5704933395) (lf 5704933395)) (node (lf 16712114405) (lf 7231799294908138962958) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825475609) (lf 17046683653) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550600218) (lf 123156980039726) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14161633435) (lf 124809334915092) (lf 14161633435) (lf 14161633435)) (node (lf 17114783935) (lf 7231862348601457147924) (lf 17114783935) (lf 17114783935))) (node (node (lf 123156108083344) (lf 12482723868) (lf 123156108083344) (lf 123156108083344)) (node (lf 8412634141899923931268) (lf 123157785346106) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805189808295) (lf 1022421580829409328) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309873) (lf 7674701301061115166742) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384593) (lf 3506539) (lf 990896382364074016) (lf 1384593)) (node (lf 97318390292621) (lf 927837185984806942) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858300559) (lf 1008918473160163404) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 6493974566855176880140) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940557) (lf 125353386082334) (lf 990899682912272446) (lf 14026940557)) (node (lf 3959873587) (lf 1035953265466703902) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419557713788998) (lf 9371981942711529554020) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17114800375) (lf 7231844330904412749838) (lf 17114800375) (lf 17114800375))) (node (node (lf 32437673631771) (lf 1035945571099918422) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548349) (lf 1035923578652622894) (lf 1548349) (lf 1548349)) (node (lf 17114521807) (lf 1022407285701640218) (lf 17114521807) (lf 17114521807)) (node (lf 3195149) (lf 990896381558767636) (lf 3195149) (lf 3195149))) (node (node (lf 15369347237) (lf 927853678659469340) (lf 15369347237) (lf 15369347237)) (node (lf 8486466157489704943750) (lf 1144016568389894202) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738633) (lf 1022421581634715708) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522875) (lf 990879889286758426) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 103364428267546) (lf 1204357)) (node (lf 3825541157) (lf 126450682986524) (lf 3825541157) (lf 3825541157)) (node (lf 15638077641) (lf 125358150811726) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052578913616040) (lf 124809335324742) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1155085) (lf 3506553) (lf 990896382632509476) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 1008908577555300382) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843418129) (lf 1080977167783460942) (lf 62127843418129) (lf 62127843418129)) (node (lf 974965) (lf 103363488743436) (lf 974965) (lf 974965))) (node (node (lf 1220629) (lf 13690830853) (lf 14765572166) (lf 1220629)) (node (lf 1098981675520901268) (lf 112161729380396) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 48934106603545) (lf 1022435872064864268) (lf 48934106603545) (lf 48934106603545)) (node (lf 1121531563521933496) (lf 108861181181966) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 18144022454287) (lf 117653515780124) (lf 18144022454287) (lf 18144022454287)) (node (lf 69823216672799) (lf 688182) (lf 69823216672799) (lf 69823216672799)) (node (lf 843875) (lf 1022425977802244128) (lf 843875) (lf 843875)) (node (lf 3244315) (lf 990876590483390486) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1155205) (lf 3473751) (lf 6789140497428692369440) (lf 1155205)) (node (lf 3154485291) (lf 1080989262411497500) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531386436) (lf 126458199326806) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1663147) (lf 5903597691702104670220) (lf 1663147) (lf 1663147))) (node (node (lf 43433863667727) (lf 1105925) (lf 14765309990) (lf 43433863667727)) (node (lf 131404458745999) (lf 963882476215304222) (lf 131404458745999) (lf 131404458745999)) (node (lf 132505178579089) (lf 1080987063388209236) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859795) (lf 5682263785514463297550) (lf 1859795) (lf 1859795))) (node (node (lf 963853893275631750) (lf 15435874309) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1405189058262908952) (lf 11677384750) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1008925627905540248) (lf 1044959917650018318) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16980541660) (lf 7674539170375017906196) (lf 16980541660) (lf 16980541660))) (node (node (lf 53328528793629) (lf 1080959575597105180) (lf 53328528793629) (lf 53328528793629)) (node (lf 8338874188302428700867) (lf 139646433132598) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099004218327990436) (lf 1022413883576811558) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162407) (lf 7674593214670058078230) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598057) (lf 3424613) (lf 7010591498306157215776) (lf 598057)) (node (lf 26941055131661) (lf 837764092583575582) (lf 26941055131661) (lf 26941055131661)) (node (lf 936861435992506508) (lf 131956831289446) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584210991) (lf 5682272791614206427148) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214731789) (lf 126452897726492) (lf 114361557975096) (lf 2214731789)) (node (lf 97318524526737) (lf 131948912214046) (lf 97318524526737) (lf 97318524526737)) (node (lf 1728707) (lf 8855464093750886432854) (lf 1728707) (lf 1728707)) (node (lf 2007269) (lf 5903651735997144842254) (lf 2007269) (lf 2007269))) (node (node (lf 10805780631) (lf 1026932874152804428) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559963) (lf 138550143057966) (lf 105016045559963) (lf 105016045559963)) (node (lf 16980353229) (lf 1022408384944848918) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 91269397528596) (lf 3416479) (lf 3416479))) (node (node (lf 11208532131) (lf 1116994970222805020) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 136351925076026) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 1022435874480783408) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522871) (lf 107762206408726) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1646761) (lf 3441009) (lf 7969876233336327274528) (lf 1646761)) (node (lf 103915728511141) (lf 1080959575597105182) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040730831) (lf 8486466156383682871372) (lf 16040730831) (lf 16040730831)) (node (lf 16040714415) (lf 7969714092754625363980) (lf 16040714415) (lf 16040714415))) (node (node (lf 7674638256168252850316) (lf 11543085061) (lf 990906279982137406) (lf 7674638256168252850316)) (node (lf 1466515) (lf 1144039658134208542) (lf 1466515) (lf 1466515)) (node (lf 14564384979) (lf 9372026979807314968678) (lf 14564384979) (lf 14564384979)) (node (lf 17114783959) (lf 87970459942926) (lf 17114783959) (lf 17114783959))) (node (node (lf 102264984453258) (lf 1135030260460388448) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570745373) (lf 8412724199592309817390) (lf 68723570745373) (lf 68723570745373)) (node (lf 193520556769360) (lf 1022420479841370138) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162383) (lf 107762072190996) (lf 3162383) (lf 3162383))) (node (node (lf 56628540203047) (lf 1026932871938015260) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286983) (lf 8855464078357723643962) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404901) (lf 1022435875286089788) (lf 132506789404901) (lf 132506789404901)) (node (lf 3178821) (lf 90170288537626) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597575) (lf 3244369) (lf 990896381961420826) (lf 1597575)) (node (lf 7046897705) (lf 139646433132572) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 138552290541646) (lf 5302231115) (lf 5302231115)) (node (lf 892971) (lf 124809335406672) (lf 892971) (lf 892971))) (node (node (lf 81000833945388945089052676) (lf 3391869) (lf 96768163708966) (lf 81000833945388945089052676)) (node (lf 105015240155303) (lf 13825064990) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901350691461298454544) (lf 9298122896727891165262) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974947) (lf 8560145011103226118156) (lf 974947) (lf 974947))) (node (node (lf 83418980732527781374738436) (lf 13825531982) (lf 127557308317776) (lf 83418980732527781374738436)) (node (lf 31339772796951) (lf 123156845821996) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526426865737) (lf 1022398488803180558) (lf 66526426865737) (lf 66526426865737)) (node (lf 1121530463204868280) (lf 14765113358) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 34636831121423) (lf 131948911771676) (lf 34636831121423) (lf 34636831121423)) (node (lf 139650796044462) (lf 15435874358) (lf 139650796044462) (lf 139650796044462)) (node (lf 1859747) (lf 1044959918857977888) (lf 1859747) (lf 1859747)) (node (lf 3359007) (lf 6789122477532624715798) (lf 3359007) (lf 3359007)))) (node (node (node (lf 122887) (lf 3227993) (lf 6789149504627947126816) (lf 122887)) (node (lf 3959775243) (lf 1080990361923141660) (lf 3959775243) (lf 3959775243)) (node (lf 12249124497688531337228) (lf 139652339056726) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7584194637) (lf 990869992742436876) (lf 7584194637) (lf 7584194637))) (node (node (lf 96216999387275) (lf 229381) (lf 990896383437815856) (lf 96216999387275)) (node (lf 8781505959783715651726) (lf 1135019264605519902) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8265082710607389065360) (lf 1080989262411497556) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007157) (lf 990873291411587086) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 16107217008) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 102266258800686) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867454455960) (lf 1022408384810631188) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 139104597278908) (lf 6789122476433113088020) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 10625473221738958618640) (lf 112155286749212) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 55531042086981) (lf 1144037459110920246) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 1022424878693253158) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375405) (lf 990888685111476246) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253511) (lf 3408231) (lf 7674692299359418548256) (lf 1253511)) (node (lf 33538393350157) (lf 1026915279751708702) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 136355548954736) (lf 1695823) (lf 1695823)) (node (lf 8523735119) (lf 5903651734897633214476) (lf 8523735119) (lf 8523735119))) (node (node (lf 5436088337) (lf 3624124423) (lf 104466221613116) (lf 5436088337)) (node (lf 132503030833321) (lf 1080981565829988382) (lf 132503030833321) (lf 132503030833321)) (node (lf 48933972254741) (lf 9298276023513268551766) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 7231817309306648477710) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393365) (lf 1008919575289135182) (lf 12416393365) (lf 12416393365)) (node (lf 105015911276715) (lf 9371864819434403758126) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843407) (lf 1022425977131155478) (lf 1843407) (lf 1843407)) (node (lf 3383707) (lf 990893083023835156) (lf 3383707) (lf 3383707))) (node (node (lf 8338730055520019054755) (lf 14362001436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 8265060181606887161914) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498697) (lf 1022420481854636088) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277113) (lf 14765178902) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1812045835) (lf 3359091) (lf 108862389141536) (lf 1812045835)) (node (lf 846773498580123812) (lf 442398) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040714439) (lf 8412724216084984234060) (lf 16040714439) (lf 16040714439)) (node (lf 13577312605488510992464) (lf 7231862344203410636812) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3422724115) (lf 11678048302) (lf 14765506622) (lf 3422724115)) (node (lf 12416606373) (lf 1135039055815114782) (lf 12416606373) (lf 12416606373)) (node (lf 14564384919) (lf 1022399588180606988) (lf 14564384919) (lf 14564384919)) (node (lf 66527500640313) (lf 7674638246268285353998) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15944730714125) (lf 1117018059967332359) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021037) (lf 9298185929530488422446) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101305049) (lf 972862188551864346) (lf 15101305049) (lf 15101305049)) (node (lf 3326223) (lf 114359142055956) (lf 3326223) (lf 3326223))) (node (node (lf 127005338427555) (lf 1135019264605519900) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028805) (lf 113263388508236) (lf 7047028805) (lf 7047028805)) (node (lf 136904835915945) (lf 936853182742134846) (lf 136904835915945) (lf 136904835915945)) (node (lf 3342661) (lf 91269800181786) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p35752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x78a94bc6c70c86165418c831703c20dbc2d3872b252b215c44988a2a5270a7c1015291a4de49b438c528f90761e2644c8788a51b14cc03c526d82c649b2440c8a111021a9a168c0590eca222c3e682d0a517070493bd2770f1914a6294811f251320f43c0c89b0f0114a61fe8528a50f49c43b1483f907e222c942c7ab03894a0e07d812ea503056c09a51a38fba1f323b7d1a30edd49fe299927d897601e23e9c8930fa5220e44988830d4d49ee445883ea4f31e9c3bbc8990eed49de44587aaa4eb0e8415d526ba4d62f62939d23d0fd546fe37484ef237e16f240ec81d24e3226c3b7526f82ca49b60788078a4d70e2c5d25269882a1c52933c76f11361e2a932c3b909c1498e02c81e524c31ec43b1525f8a521d9e02c87671081496e92d8764a4bb20fc92dc88b103d260e1708078930326044c18078a4b303a403c525782ce01e292acc530c962c82929c2d90cd60afa928d2290aa218e426c84d7048e090c016524f836e15ea8f8c67523e1493637a866d0ea5492e392838b109d485e90b8752906b224c41a524990a2206a923c167045e491607a8078a4871fd43f75241832e40b291fc7d5247b21ec43151bb8e4a0e2c8dd523b87ca174291cc8a90fca1d1639187450d460d2a91bd157113948d603b82eaa4670f6470d5231a3be18e2917c8a1109120564558814a383165c8e0522d8dc619643a1522b81ce0312914c6330d6e1542913c3d90b794896326809b22a5488e04d83bf087948867b7818720dd487e2528484a43b104c03c51e7890e17643465129839a0dac89482f905f6479a3cac8990f29486e3d692198ece01620e6c637049e09440e647dd91161f723f0c8450fc11d7e3af87bea42f1ad41b252158ca61d0a436c86d0c5547fe21591fea42704ac05b81aca4231c843728746a41f135c01647578eae227a906c24b0c7110b621688348e931c8c3a4520b84a205d41b5520980e201d40e452078cbe1d22902c6692329213e37387468eb71d6c42751a980b246a419e5203821604f28f9c6530dce1d0a29cc51309e114d632591f30e850b9e29a80750a710b96173806f05c93ece095839303ee3eca900c6610e461b9c1ca8744a3ff19a431c442d912622ba214c42d085200b28fec7230e5247ee3e491f98e461b8c32c87448b83165c2e051f78b3619bc1f286f90bad47d621091948e6719243648732a3e71f2439751f187361d4a8f7c59b0b3e080a435c75f10d618aa8f6c7310c562274455886aa3d7449c13f82d90405479e21891e6a3d3024c0b991e7885e00b28f2c427084600b21dac093076a044c01651e38bb616fa8f0d1c5115d477e2ce859f005947763728742a3b72294408c87b102147662ac873ca3af1904245841f013610ea8eac68123a7227c4508874a3a344b443951cf8ca647363918744a397166436985b0a393092c15f51c78b3246523e4d1b311511d763ae87c8a38b224c43051c384760a528e0c3d90b8146fe431887b106d46f607682e8a3770bbc1a5428b8c3e18a4341828b08cd46e611d82ef06a146de26584ee8e871c8c3a151b5915222ac40651b3915622723e3c87b0f8d46c6391823b071e0a5c3a587c710f622c209bc0cb019200840368136a35f08043388204a35b012c1008671000946ae19d805923531f7c3b3c8710ecd0c761d683e88547012c2e382a304050c4e18986af0639469e07881d0815700dc13d80aaa34b1e048d1c89b0f51468606b81be820f042408386bca33f0bcc1b2519d8b121a4a8cdc4f709fa1af283ed07b20fa0fd4840507b87ee100483d51998072057c03c51818b9a10348c0519783ae07c2893c223044209fa23dc47b224e0fb41f58471075a1152893c4070812115223dc47b224d46561228638a32719bc8c8c4210c7145f6120917ca303012c8c0518f873a19d41d0518d84360cd28c5c17706c646262a68638a30f45bc05691858482460e2128638a303081401583ea8a0b142428286bca2ff058c0e3517d8ce20af28bdd08d0cfa42128bcc27b05d545de2cd86f50d7945d613e916ea2e709fc8b7517186ae05da8b7c03701551ec644d87b0800b0884002516d82c6073a002c04b03ae0812000c00b000a000402c83db0ec2200644c8800a2d712bc03c47a18fce22843d051698ebe22743985167871a02dc0d55165848a0a1413f836b010a03b405651638da61ce28b0c7230dce0e5c3a55155882e01e28a2d1450e6222743af87e510fe0d2c31386a6a28b186c30f86a70696220c44987e88f831c8c1c8915522891d661df86cb013616542d588570eb21f04407915fa26a18a421e515d80da14da8adc8130c561d6c43751598996144c277515791561f928aad13b0e89130e8a08576897b12f403884c2a2a7122420f843aa26b193489a515183de0a028a7c2f3063545362898576a29716642d751498f1a222c3bd5147884a15428a2c723072205bc1b88239069d450e2088714a28344b4423513f825606a289bc723226d44f6391816f226f44dc3af889d0e5a1a5c34e8747069a44ee456913991421f9a89bc7230fca22a41a686a30e8d44d604d8266a26712242bb513188261852897c3ad080e1b3c1e8512d915622a2895c75b116544a62a886bb06d507362a884d709b200b20e5c1cb00da0732893c3b307dd449620f83d908c9183e036807305d5183630680770c1d) (ReplayFast.packedGroup 6 0x21a643d887890af224c4484829912620a23ffc89310ad1fce3f987fe90cf1fcc43448438fe6210a411c7f31045202e3f9880a908b211443347cf908a1f3a3dec8450f791ed642287b485e3226c17847f991361fe23f8c89b0fe1004e44c80128f6f22643db46a791121a9a437c8870d4d1f4644286a68ed721fc353462b90de18aa178c7d105e101663b580588ed31da402c47638ec601623b0c76100b14b9e1df86450d9610f404b828503c216aa3f7c7ef0fea22d48e651e38ca2165c8f152078e46481a1a5c72506950d463928350869b1c941a647298e421ca2397c7210e5d169e2ca85a68b5316542d445ab8b2a16aa235c04d08d54b5e02392d6a1531674854528180924a02915c04724554a962cd92a4a4a7090492942a384460a8a8d6c221235946be02591ae815703b4055431d809a0c72901c049240547be32f91dca32f08848cb5181844e4602897c08522e9080602582008407012c101420580960812104c04b04110fae02683ea87df01341f743e9809a0fa21f3c04d07cd0fb602683ec840f012c10341f1807607c2057c037015d02b601b80ac83bf167c0ef43b78b3a0eda093c039024d031e02380c68197011c06545d78b36175a09cc049027104f6024813c8277012409d40c9808e0322061c0470185031602380c4816300dc0584135809204d22d8c5990b6116d62cc85b48bab166c2ea45d38b36174a2e8c59b0ba10f3e01e83ce879b00f41e643d3807a0f4a1e8c03d07a10f5601e83d48b6716642d945b78b3216da237c04708dd3a0602591ee8eab00f4897425b84be096c74040138eaa004a5bacb75025629da972c0c3011a4b8e0478638a5c314647ee52df98c22d5c1648b26a2571af408a912a89ab18d4128824f0d7a134c26a802ca5bb4194872857521d144ae31a912a8a53053401a8528a25718cc04a91de903711b42c084be8e971c8c32f84670e9644ac40d446f81d211bc96b52db848203a407782bd000a0a02235c46b07660fa296cc6ab0d621c5296bc08f01894b56023804b05794b4636786010e2948ee37986690b3617ec91d4ced8b2a165c67652bf883e122423352bb85c23a62946cf11051e42ba2d7c6cf228616ba939d00702f63a3238fcf6102f2403238ec71d0d521c7a917d08f0b2547b674e8f6f030a41ba8b4c16503a142a62058411076d423e298928ca04705e40c28e6a9fd3056c0ac87189f4b316c1ec8c3c9ddf3bbc7d281a11fd13dd67f78fad03423bd2751cf75204605fc7515039955e31247fcc1b713d53db633484a50d253a6633484ad0d2539f6334860909521a32478c8f311e20e1c47a48a98b2e197437588a891f723ec47988f111ea165c32e86eb03ee08ec93948638c861b1c11d838f10c5227e917889e915307dc2df48638cc21f963908f6c8ebf1d7c3f247318d8e190c395c7210e55153e2cd8ff880b72524390803d2546016c95b893311f2190c36389070a9e244c11c83730e621f4c4a8916923751f4e37792a68e630bbc95b88f906e608e401e92a312661b1c3218721070a4afa2a7c907007a4a8c49986c70c8619ac39087d5259e25441b78731113a22ac45487d30a9e0e5c471454f84960bcc1b688c100761b4401c831910c6153c38490391d3239f22a7c6390a9e1af2431d03925751f4e3ea895111c6458432c89390b361bc43e947d58dde47c23e1c87b0f851f4e33585fb0ba60a7c838405b92921c8401e92a3007200ec3ea86ab0b361ae402d893311fa244c49c86430d8e0c6c18c890706de0cbc1c382ef03ee1bac398832b0fa6228a02dc05b00d21f548f7859b00ca00dc01d88fd12724b3c1bd890705c623e40fb8db71a0e09746d147e782fe35b23eac949007a4a8c01c805b003200ec03491ed0e824b4449988fd12261654330823b071e0804483839f1ff21b9c177893903ee42a484785a30b7e217c43188a110f61f9c3ea91bb06560dbc1978312a5a347b4390803d254624cc47e86430d8e1984967890706de1b9c1ca92d0a59f00e401d86d1229d47b6967805b00d200641008ff90e4200f49518039007624cc47e89511272165432186c70dde199c953865d0da20bcc18d836f06f60d5447c8639046e10748f652d39fc63cf40bf8e6ea5a31cc444e88ab11521d2a967c951259b1bbc1ce92a68e5b1c843964ff98bf61bc49524f539ff23d4c0bc903ea59709b431c52c9a0e24b1e0f982c505294b167a592c39cf605fc7f852398cd246ce2558692a0e317ec7b8c6650d1d39f601c8037007639f27b6c72b1d3f46cc91c481990f6206274cc039006e3a642d18f711d3e06148384e99807200dc01e8f6d20ce061474c52c19cca39c40bf8fe49ccb05e40c28e64a57f0d2c8b4d1690fc94af639091fb0e5514a626f8528a57700e401b8d471a1e06146c9503980ca00e401d82f322fe0c627a6c72504760e1c1a54e7d9e9a40e40c28e7ca5731bbc1d052b7806e00ec95ac2d904820a02939c5bf24e60d2a959c6310d254ac63e387ea8f8b22ac3e252af841a371a943d28700b14ab614e82a506d94aae02c928701454aa633484ab0d194a9e3338752a54b19942e952a38b324a8a430c8611126205a951c6cf0c0216ba42cc87b10b14a86548929f872e2e1a94ec38b14fd4a6e32c85bc8ecb222c3b28058893f127c92dd25b00b14a660cf8a6d071e2a42930c05924c2)) (q (ReplayFast.packedGroup 6 0x1b0431c86bd0a0a0adc379907f1dee118c656540f8a8a14e49e081cb17420e5c83983a5281b092c9d2540b8a72318aa04c4cb09c9501e07580b0a80b055c09d540381ca0322a00c7810f154ffe07180b0a7fb19848e64eed83423bb29fdc6d506fa1ce229cc5610a7120861b682fb027914e662293c11742208409586ed0a7230aa410c56b187114e628988210a714fe663193ad18354fde1cd824b23e21ad41b653f58d821cb29f9c37727dd4fc626593aaa7df1b2497b436986ce0da435a86310ea54fb62898578a7d7191464d53e984960db2178c2f10ec54f9690c93e4a7cf1b6c3a353e5908214928bcc59522f14f8e3668714a7c3207405053df8c921cba9eec10b027120862bc8821108d4f6e1ce8752a7ab4f5463153d98db64eea9ebc06d024d4f569e88ba087cb19bc37c83e50ba14f4e20c8616a7a30e5c42753cf873219843a453cd8d921cb29e5c6d50e714f263668718a78f090414153c584820afa8b2c2410c71326e1df85aa965707bc18d495d8c92190c325895d165632140f7916496eb06ac0d4812b16ea02dc64d53c386b61af29e0c1b713cd1f7621486388f9b1f343ee833ca77f1b249dec64927754bee36b92faa7771ca43e48746a773209c45653b789aa0daa9dac6f90d794ece36b914aa763209c41953af8c961ca25b3d161275a19845b353ad8cbe45829d5c12b0a2a13c29d4c51509c14e9e09583d909e94e96179836aa74707bc2d8523fa47e0caa9d0c2f306cd2fee1c48bfaa2f3198c8bc4fd1832a06647e8539f8c361ca29cec13d240604341b3539b8d821b2466553998ed6227290dd21b037d4e5e3b2877aa72b01cc29f5393907213c29c8c12b0dda14e62658538a71f1b04974538d85de0d329c5c15b02754e261128206a70f01bc03981c8a46305d40b9836324614e1603881cea707058c1a148978eb6225a8d1d1a305a54e0603684c6a6ff05bc1a6537d85e60c5a9b4c15702694afe32f920709124da495f537b8f021d8a9bcc1ef0b6d4dde11c834ea6eb19dc31c5373899613829b8c6e50a261d1c8a08578a6df0d5c1d0536d882214f2445c39111154dae1228364a6d3067c2bd536785e61af29b2c89f0af14d8e12583a4a4b7496c24e5361915a1d5c394535f8c864d763638728a6b702340655359848a467a9abc08722dd4d560f4827e831f1e6c0c753538d921b942899351a68e15e29a7c6bd269b0ec41e6534b8f921d0a9a4c5190af110b621684f0a68f21244238757225a4d1639486190e8520ae1df86450d96132c270882b104a216441085a509de4d0e2ec83d70ba14d063e4872aa67f20b4453533d875a0f9a99dd2e909124ce694988a6a66f065427853358e5648dc1a653338c8a144c36584cb077e138421b9331902220aa96dc16f25b520e641c886ea65f156439b532d8cda1bd420584190ba14cae0ca8fd4a653093405f82bea64f0d4c1d05325a10a41fc2318ef6a647089c10053218d924ba298fc3c10fe6016298ec6d30e6d4c6e205840d0e294c66418888ca62f422483f84ed1f5d4c563ab88328b5f18142d743cb8796452a989c32f06294c4604580c2a61f1b3493684190e314c363ab888ea61708ac1a1530982164c1e0ac8134a60b08cc3085303857e0b0412482048f9f1f3c3b4530184960d9297fc08b01954bf62ee91b18c8a46c297dc1ef06294be67ea84ed21f94bde325872aa5eb04c4979c7890ec14bc6369914aa457022c91552ef8116031243fc6e9116222bc91e883510fe13bc2ec92ed8a221c72975c4e1105a216a974c6490e514b962ab87369113122444452db84760dd43959237069d4aae07480c8a53714742bb529781e60722949c75b0aed4a0e77b819d1da949fe10d91aaa4db1b3438b5227846218428f5c10b026946fe362851d0e0146e63b487cf05a546c61df85a4902f205c41a84eea30f039c0645179846e21b28b8c3ad07d523ee28a870091e323c447d5145805e4aaa89ec721252d0a2e331828a8a6b1c8429a51258e424512732c04725c90b5e16b92da9157165c8df48a1897249fa44dc04b23d5226601b91868b5f16642d748938dd2489a448c661236111ee026847a8eb319343ac488b86ea44f2444c65b2249206e221881a910f061c732488580824a0a43fc597253521ee025929290f308bc9364137809204da438c3872371213e391884e90bb02148b8485581da45e21a7c725069d16962ca85a4823b00c408e45bd8b2e16f20f2c03303c9078e01981e2878700d41e143c1806a0f021e2c0350789028601780a0813b00bc04e409f805e027a051c02f014504c60208130825f01040974133808204ca096c041025904860188120817300fc05c40bd807e02f205dc03f017507ee02181fa83fb010c0fe41f9808607e2091c0310245079e01981e6823f00c408f43dd808a0f721efc04507bd0f6e02283da87c301141f047478e461d1a2dfc5970b7d1e664508798904f22844134851914221523b5c8ab0ed520c6455885c904322ac418479f91561e7a3fec8710ff91eee43887ba8f6721c43d9477390e21dca3bec8710ef9201e4388820900b21c440347fb91161fea3dcc88b0f711e36445878c8f07222c3c147f5911620123ebc7f50fad1e963fa87a48f3b1fd43ce483990a220e2416c8511059204e42888128f4721443d1479b90a21e6a436c87b10d9) (q (ReplayFast.packedGroup 6 0x51a6077946883871d940e142cf8f9e0b3aa84c0ef097d541e304868ca4d31ac4355841724d14c6e35886ab2635541616c868eaa07041404291deaa0316642cd93a380ea01cc3084f13882e1a2c783c0f509893be6369873e92d7194c36d91cc92d31b5c9d145018082140476a47678ece148a2e7c3ad07a114060228f170a1614022dac7fd1081140628080431dfa011478b91811e4216d478e85cf00ea01dc20381391e26040c76086d109be25ac37f83431e0d173e2da8f1d008a3c5c0218efd23023c8409e85010052040c76086d10dae0f4478984df12d625a437f85a31e0e0c3477c45b5808a3c5c280815b08161b4429d450180863bf40228f171a7216d40ad8501081604e4014949f0b9e0faa2dac5b5008a142c78b54ff8f521e0408e45b580863bf40228f170b6a173ca7f41c38f56070aa7fcd3912ff527c09e45b59e3a010c77e80451e2e45c478994ff000a460477c85b51e42168c4b4896d0a2a25faa7fd18129fe056438e54ff82724604013871d29fb089410254fb8206055409c54f98b9a173c38a54f781da45baa7ac2f9049e0d92991c5d726461742a79c5b7045a452aa5ac6c3296953c607680f508ad52b628e86db295a15e2a77c6890c7153b60789168a9d70efca6154e98dce47329a5c65f2695539e33285fb0d1953969a08742a9c712cc34648938b2e224aa70c6bb0a82152c0e6836ca9bf1ca498687008bcb08642f254dd8d9a4b92a6dc15902755366418889ca9af07a458454d58a9644a2942c7652509534e2ec867ea9a317a438051938b36464aa67d12d2459533611482e2a9970364167809d24e21f2a98cc701263216f2a64d1cd0c460d2aa63c85710ed53162fb86650d19530e2d284372983204c42d514387aa104c8a154bf88260f52a5ec3d923de22c440c8464a97718042d8830b0e394d76329863f092a19fa43ac63d26ba21d289fc397227d4c4e45888af10b2215c2d3870303c24c4a5a0c12b1f5d21d631e88750e5e1ca41ba86c9168152e635a831490eb18f443a836f0e5d2c26179914f062a057c09348758c7a1cbc39483770d7e1a5c584863d0ca609148cf8385239a22c443488750bb21a041628b51296f07bc13f487590ea07bc5a848758b622d42428c85110e95086a1088aea96b17a42d254b382ca4a5aa58c3750e5d52be1ba89b2a95b45043a154aba3a21d0aa54d1d10cfd529e3648728a94b182c02d8078a9471c3438386bca94304e4a4fc10f021a1af2a4ec08301c645bc056942d0186526e210867722c91dfe405877ea93303940e3549789be525607d8120a92718bc22b5491889618e2a47c2f9049e0daaa46c15d024d07ee2dd81faa917037c40f849b08be50b2a44d1910799521e3db81f90512030aa42c63708b1520e20b84c729031a1431c547f830a047aa3ec0fd02f2047a41fc05700aa014441f8522a8f7162c34954798dae16daa3bc40d0b9a46441f4547590161e4a2f2c0430066074c2f281fb0f6e1ebc3b085eb03c951ce1e087f30ee951c620b841500ee01d41a1946f8da21c52a36c0f5098d51ae036853ca8d31144263546781de1312a32c12d001a07e2a31c2e9045e08c438e5461881a0fb2931c62f08b11e5607e87948bcb00cc2f285db24c5517e03b806f098951763898614a8b7042c940545981d645a2a2bc1270a7e51563688106a3ab18f48ea545387f21d92a28c07705d1513e36a873ea89b111431c544b842e00cc02081452431512627d85368fa348f43e8544782221af2a22c0fb023d510e2c58536a8830884100543f8b5a185aa1ec11d000e0272a1dc4eb0a6d50e60828126a86f16b41e8543581fa05fc08f543388e2142c1f35431810a02b23c3c7b50f0d50be1d691710bf20f423bcc07d0176027c93887788f2f01f405e4171820205c4097878d0f2d1e5603f809d02e21e543b6542d8106038c062542b8e4a1a7c3a2c86d0fd622c43a2469f8d3e1a94a14d1cd284f44ec1a55425810e03bc05651d5a3aa1ca2a11c0f122d9487601e921ca843215c381541f8c324732a0ec76b11191a8e351834aa837034c068904ea833020405d541781be0354774541588023882a09c15f0635504607382a51cc9503e3da8768a81b1da442285f4a81701d403b8342a77f01bc9df53f982b20d0a9dfc06d06854e1603a8342a2e3101c8b8521390ae22ba908c1d303c5459e13c81f099670a9407382e2995b0e3411d91670f420d3a64bc6e7277531e63a491410af52dd6604848918352dc61798b6786d64d8c1b34b31a7760e5c5d04b0d86ee2576325872e835f4fec0d7453982ca4e1429b41af8a8a14e465685830aa6157c2ae8c6318c2279c4ae8c3918561b242658ba10dca306c604841f0c920e5c9fc812b116222bc45688b3102220d43ab87a309ea1cb40c4817d0876118c0d7495d97420e5c373895d06de2c3459888ad0eae1cb43648c2a96630e5c9084b0d99664efc63c495da81a25724dbc6c9277525765d08b6711661e8c4568757072e2dd44db8b0d05e62574905872b01961b247758b71016e325a586c37703060bcc1b5920b048a032c0578b31161a02dc71b49b79412289490989b6995b502c6308c45039615042a185392782503c65685711b422e841cb9073074a0d549ba4cad8ad20dbc6d08ba1072e4f4483988ad11660e941a983550eae1d6c396857b0d7e) (ReplayFast.packedGroup 6 0x59de0938021002e07b48b7567581da5922b39d2712c8959c60778451286159be00f83d0acdb0abc31c566b832e390ab34c63104fd599e8cd82e6a2ab08c48aa40938126024431c44738b8a11cc1f4563781de58dab32c2f50059598e01581f0a883075ca20566188f203a425f51918cd24642b2fc1730059597637b92a6acb7570cb2cc0e71cc9595e20f8436acab1b3499756538d5a1acc38c561f88120fa2a35c15d038d44feae781012c3d0b06038946a85730b0431882b88f4b44fc3d288b522c1274e1b989d28f47229442c85aa83571e8c0d5565181ca4bbaadcd5b927ba15423d1c7a31165593e0ae8127287204242a8564d804a00a426b81770aa1592e0759649810a45bab23c6c129c922ae1ec85dd115551160a09444a88f142c09c4841a432210429341138226511ab22c07d019e027a0f2c2730c71004600881e4ac8701cc03781c6ac8351340565543aa86027ab1fc40b00f1574e04095d2abcf05ec01780df0286579a083c70b0e22041aa19c409286558f62c481c8ac77102423a83e6ac731204a165289823e4a2429243e187c2202c02c5637889e02b2b1ac573039558ce2c181caac6348643d681c0aaf703bcabd562f88f203a4062562d8b0e072ab15c07f2c0158a6205816509f6161c29b562782fe01fc06d92872c0158962c681c8ac4704c4b10d47507bd587e8a4812cac3b16b430954ffa9fe0712b0dc5cd040958660b38342ac2f05fcaff561588260f42b09c40d07d5584622980acac1f059c38984190a755506aa081beac1b03ac056560b89d604ea8d2c11d234a06fab04c0eb22dd581e1d684070799581622784beac07104429b560181b610d404f55ff80fe027aafec3f507b54a2e0a18195251604baafdc23300f157e60b280e5039d57de3f08790abeb180434755f38f520712af8c08301c602b2af7c1052b65514e0229452802f005c00e8078abdb005400d8078a8ab515409355eb820e049a186c30d05fe1af2a1ed271287957a603680710a7d579e020819524355796a4f9280abc70ebc1e755e1800e027aaefc4530799577637986f107d5576e1198612abb30c0418786bca8fb0524a3e55d7810e022431c55d58b5a0f3aa1bc413286d574e23180baaba3068414780b8ab9f0684a0c559580625652ae6c031029a1004aca55cb80fa10d405055c981c645baae3c03701d601e29f0c3fb01aa10d403e93e10939200e1f983ab07b60f043fc8802ab8b0e04a2755c3853a0aa431c55c189da04baadfc0fd023909a603980750b9a1852131c2630c3e09a2a1fc413287d56f62c181c88f7b1da43f0833483fb1ef40fe55bb823e4a2429155b98a0e043c09c55b788fa4b5aadac21706460cd2063c3ed07de01c401280c6ab670584093515d80e24572ad8c48125dd070e06e81c2ab5f101c240933ca2ab03d48aa55ad8542080c01180c6ab5700d41fe92189c87020405c4887910e390c0be8e4c931326944c6838f131156a635583810e715646ac8818902fa3402ad3c27f050a03b405655a589da35a2ad1c1270616058438d55a18116477aacfcd810aea35f2950d2a117b62e9cacec38915614a86950838b072229faacdc5751bcd55e60688d30aa27137ca8952af9a7a05346cd4cbd8bc632f2707c5e31899322e2ed8c8a9c1b383470783fb1c4136ceabc92af1b65566600681e2ab2f05440a48d4cab2b48643c2811eab27038c04180c2ab2335dc0bd8d0cab1f00ec01b8284ab1b0084093558b82c214faac4c0e101a634c2ac3c41107a156162cc859d2ad9560e0aa8103024d5606078957f82ba0742abec15d01d607429c2c59b0b3208cc9c28612aaf711440565413a8260d0aabcc2190426368aa07d40f03cd383620183ff1c1949860e99260aaef55dc0c3817d1a7555de6a281791aed55d60af9438aae716642ce83d28247048c3b1557181ae037c68a556f8eca1d8c3b8943d8f0250f2091c781024555b622983d2aad7039c15282e8aab7556c68681851a89556e0c3955aaad3006c02e80acaacf545c6c25565845e0d0aab1d53b024d558671085751c4d557e021803f1a51557604180c6a24f449c102555b831233f26dbcdb71bb6083c6e34db7843a084c6db552588165492aaccd4d0aea352aaabcd9902f235f2aaac5550e6d554e3459304aaa305e407e8528aa9f545c719554d9b8e376caa5c28f1a6d376633e8dd8998f055c0e34cc19982176c6635549825e4a3c2914c598bb63162aa3c5e30bd228d2a99c0cf2431545ea999516aa8b27644ee83bf13c5550e3b781c0aa831e9c3c4812caa7f103ca93553d9bd21bfc7124de19bca378421a8d0aa72b166c2cc8419272954ee01080aca72b4e543094d958b463652a99c59b2a66178c4f25539828604ba6afc0450082357aa9bc6b10d6e166c2ce850f08e20fa2a9ace331c561bfc6f655338b32166c51f85dd146d4f069e08aaaaa63166c2cf8204aa5f387c2ba8e24aa5b384426f8e2aaa5711e4a16552985c21a4aa93c5990b3a0f42a92c59b0b3a13ec1f55523a4e20272a90ce2b1c4615d46d0551f889a103c1e7551d85be08cc347551b8d561cdaa8cc3251aa9540e01c9502aa2f16642cd95159472291c2ed8a40aa2716642cd8a19142e176c50a5511881e03bc22784c6aa1f22b489c834ca95352a4916550d8b32166c03180610c21542e68c81851a9d)))) (q (q (ReplayFast.packedGroup 6 0xa1abc3c8af109d5e1687490ed0dfe433abc1c64519355e0605796bd01121542bbfd68b2dbe1a4abbec6f70d795dee18186bcaef301c41e64f6782f23d9ab82c03b00720c6a64dc32f077e1b143ff8829193646c40f086ff0626045c27452e7902221642ca86452e0a4b9abbbd4bf07aa103c346577595720efc57357739f06448426f910caee303ac8b656c985b25b22bb7c59b241918863918620ae4748a4b918550ae7b1294b9e96faaedb42247ee8195205d5dae1108202a99319ac8c246a78d5e0bb439f836f0695189e3f486268c43188435388832486189e45794c88c43189c31057698ca65352906c66b24195d9e87490e109be3daabb2c07d019e0282bb1c66b22c95d86208853eaebf088c171575d82ea05cc8ef545180e25142badc67523095d668458f83030a3ac2babc6d525c932b60b78cacaeab0d7431c57538bee1a42b91c4d709b25c8c31c56fb894a5beaba8cf0f1fa6066c837574f894a108422b574d881e0f5272fc18b1cbd5c46b4984192e215d2e1cd9300a5d756a48b2515b88220f5244ad15b2cad1a8628e86c52e2e17a497588590d4222543805749807a00ec2db52eb8d8a0efc9759716ae8f17641f2570789965c1aba2c4b30aa65d0e2128458ae831454b98c8fb2e621382b9fc66b07495cf6ae48484ae77575c0575739ac0e452a892c2ef0d924492b9bd6650d795c2e364872109965c2a352c6270d4a0d2a892c4cb22495cd6179836cae67168c1e14fcb82563f2ab98c5d90772452a2e8c6f10ba152d620f886ca24b1bb489244db8e02136ca5a572f82f21392b96c04b009a175a3ddc637050107e60fc87bb0f1d5cae36b9366903b207424d45bf8ca2178c36e85beae5349e40e0554380fe035c0bd9542ae4f00c401a84e6ae17165cb85572580da54eab91c24d049200b2b90c48b2cad0f2e36b83caae3f191c2d2486f89c220b4437571d8b2e196c436571b89a21af247dc6c511f5402e362900aa753132c9d4570d8caa5c32b8cc677085618e2b8bc3bf296923ee36f88faae2b037c945571380ea5c460398616ae1f18ec2f4867eae1b122c33f48518caa17a431d83bf091652d4428867eab4f07bcb7f80252b4d337628a8cdcae171ba444157098bb225a22e9c66d0dea174ab83c51509c95c1611a886cae0710441e641ff849207fc0ef5701804a00a40bb56ffa6f225a4b7ec41307995bee210845896571b5c59556f98df24a92b7bc09b0c9a0992b7ac07300da0b8ab79c41f08795bc67a1817f1ce55bbe7b48e95030a418ab76c64d10d95bae11782e2add3062c83156e7ad6250c2b72c24505e60dec1b5535986f64d627acd17f00de4e0a745cf59200a05fc7454449889218e29f4c39b27d15b8eaeb80acadc3569c0428284adbf03b405856dd8c5e1152b6dc6570d015b6637885d2875f0ebc1e656d78d9e17e42d856d580e201d40e3500b8dbe14543824f5fa0a63d640bc90049d233d7c805817f1d215b4e1128202ada303bcb2456cf85760ae433b92eead9b03c40e356cb84620baa677c5e319dd5b2614195f127895b1e07a82eaa41f0db435e811302ea483ab62c3cd29e753cc30a914aad870d0c18c56c181ce0baab5fd23d0b815af604280aea58f199434892c7254952e635494b8a6ab090c9aa56bb8496467ab5cd4db0276055418b56b78cd60b64347827f0bb207842d356b5884a48c2b59c2c50d29169e32186c70b4d5ac62129194ad5f504c18a516b896a45aab56c24504fd5086a10896aad571bbc3a952c98bba22a22a7d2c90a9d5aa620683e6ad4f1cacb52c7c927a1481621592048357198405b81ab239959ee01182432b4d4d069a091cca4fb12e493e523f8dd607dc91f85db115132f62f48cbca94b1824a5253618c7a4d82944c14d25114eae37693aa8fdf1b9c3f7564780da50e22dac3f70b695746202967aa6e71b249b9513f834244fa945c101251556d60a195b4a9ab1b6cb23408181025742a5dc6d1297552f632f94bc8d3f1504a6a46218c421a7a9f8c6ed27e15a661779698a9d3194ca7456a3829656faae9c0d52ba557060a395c0ab970354ae5564d885e5932908c20d242156b607395aca8ff0524a3f4779819e1de2a4bc147292d07ee10981fa83c7085c0f1545d84665172a17c413285d5a86208853aac3b08b4b0e569f88f24aaa239c40d08e5513e1be944ea87f08b4a1f55d588265752b0dc2272c35577e20895dea96b18eca5a48938cb6224a3cbc0cf0f2d459e1149166a8370354a0d541781c2505a442c141110921ee111887a90e31c944384855845e2152ae4c0832b915a760ae94388a0300fc28045cf880e173aaaec0e32ab95a6e2089526a6f31b5c9bc533d880e4cf2235c40908d546b60eb91ac863b101c18e51978076465a3f7c38b0fde46eab4cc23907160d2a9b0d36129d1599617b9664ab770534add460385b24f1a1e5c60307955a5e1c093caad2b186430f9428ad27106429f5257845e495ab48c4170d1608c430b45b5828e0eac27683c50b6a1492187c15f061e57aab47c5b107a15a3620080e10ec15a2e07780b0ad13102423883ecac3b104cb0e56878082051c3b25685a76607c2b41c07700e20b8c33582eaad031b3c2d847f588c603543b8876d0fea1ddc1ed800b01790ad612682b525c559fe074847925dd59f633b8484acf7087cb3cc1530ec9) (q (ReplayFast.packedGroup 6 0x1f7633487dca627051caa452938c9252d2921c5950c8a21b28ddc373099121b63928661047621b264dc51d19361c12198c3330662486a635d06f03123a724b5c48921ed252e36194d0923f124424a8c6a9133197ca564627a84200122eac6650ba9133e120866b05b20aea1a8c66b0579004e1a8801306de30bc264c6e1099113369bd812089931b049a0435186de08f40098381163508f6b4c9243116a492a009c35106de1b14bd8838b0dc20bbc4a3894b0c42189cb4a84cf099a215c264889918c2194c4b584db0fde22c4629823f047a21a4009896891330dbc36297b106a21b841c582ef0992189c42b942916ae19ac44c85470a3a1c042ec950491330d441b786c52f621b84177838b0c42132c3f6c55d18791d7eaeb889889930d141c1435186a21d7c362836f07161b8417786210c4e132c42b855f0a8e147438085d9070213243f78239123e269a264c6530cb25f3461c43518ebe0dbc370838106a2151c28e97572fa2194c32f8c1a86a31b54362838b0dc20bbc2aa86210992132c1a8865f0fde08e42ae8b1c8ebf1d7c1c0836f0cd21b54362838b0dc20bbc39b85550a8e147431086270996215c38085d90d1a121c3f689a713be08e41f287ef0cb227923f6c6e1123e188c8dd92930fd9247e17787ef2a1e5f4a3afc6d50d8a0dbc1c586e105de55542a3851d0c4e215c38085d907020dbc3af43519632246c48f8c1304721fbc1a886590c6610c4217931318315f4e11c8a588ebf5d5cbe8865f0ebe276abe8c38b0fde473411c88b316322c5c3ad91328ebf193c32f868f16322ffc162875eaf9b0f9462b57b18dc24d02bc8c65f23991d7e11c875f2f752da63308b68a6830bbc1c596950e565f349a0578784820af2bb7c62f0d1d063e0c787ecadef57c415e475f8ebe5bdaba0c26b0c715cc60c18e7a96d3197c5b453f189661a529dac5970fa222a2437c595077e21ba989d6652769471e1cb97869aff151c5cd492f8d8a5d0241cc23705925bda2a3c839125e0df437e81cb13c2151c1738c331afe145441990e92112209c3e0c1872e0d151e2b5892f10720df462587c1070a151c61997871549151e49791631882312c37087c1070a1b142a38c452f22136c45882ed10b25c5c36a9757262535fe6bf8aa49ac70914171492f925e312c6b18c489aff4fc46194d6390722a942b58c332f624fc2497cc490dc21f041c286c5125e301497488a3113a20d489691cd0cbe305455293f10ad230ca497c8390dc21f041c286c5084a5b2462291c72e6247e45a7976f1885151e41c892f125a1f0417986d50e760e945b3866b0a8e48c241cc9e12fa65f445e787c1070a2a942b5816f1ac61fa441c4d63954a0bbc39286e10d8a1bf41738c330996145409588831ac6480c6bf57d3afa22f3c3e08385189227841ba91250ad630cabe8c3a10f815f3e1ba89e0a6835a549a057cd913a188c8ab91baaf97153491857c98cee4baa989d31318fd5f1e2cd93b4af3f4bfc2a28f1eaf2347342b49788a627168464097910c764c4ab46c10d02795086332979e8027176400994210e0219fc340833306625a32be2c62f05795e1e9f888352f0d5f0e36b96feaf831994bc957078d8a5c1abdfc63d0e515ef6117919896130bcc18d810516114e662ca939926bd0f8e1f183b6af13194c32f8ca48bab17dc2ea5731872a4ff2b7fc5150d8a5cc29dac4d1276944c69bc96ff12d207bc898802500de08c4bc457bb86e25a621a8c38b05de15440b583510e8d136e26d896aaf7308e43f75739845659a4a8e45d5ae721752bdbc02702ed4d0e20f867f26861192b5fd6bf106d5ed697487c923dd5ece1ba9124af5b0ae41139302addb105c25f56c98ca64d823e0d7ad27f61f0297ec7250472380e20f96ec90e31b1497e4839a71a0dbc9e547c1954a2f3c3928b9b0dfa1f04173883918651f063e08aa486a344ec1a847c197361b845e78e0318960bbcbd6924b0ad2305432f87c1188a136c620916306de5e944f047c1979e380c6258b9b0dc25eb492588ad22720e2c17789e102de543c3e0835106de2c7c11a95a92d9221c45a756c98cd64614b644e039c062f3abd7c227040d16fe0fb85be9c0715ac39286fd05ce380c61957ad954a31245cd97af18965eb436293d1238f22b43ab91c6af5b5ebc6248c4b17362f3c362924b115a1d5cbd657afaf5e2f3c2b58c3318922a942658b9b27565ec641987570d8a471abd7c56b18661bf41738c490e42380abd6d79513c1380e5cd8aa510730bbc28a84cb0dc21b141c493ab1c0620e2bd5c6db2429477632991dc8c8f191c31557a98b36183471957a782de404aba0c4cb2e815836042960cae631dac412888d2e615e9632f950ead67026c1df864710b220443e191b1087e5bdc2ec84872d653e060bc8f80a8530e3c330823b28515e8e3308742af43024c0bb550f82de0e44a8791cc89b717a42ca86db0e461b1445888af10b2215c26d8882af3f17dc34751c7a5d2301421289e127e64d7c394872d163e310431e836f048a471c4b494b70d0e3112bcec64b29a91396451882909c9507ea0f8728af37145487e43c987920edabccc65f0e855e5ebc988a299c317a4670579586ea1cb2bc9c6df0a2a132c41a885709de4d0c47d579198fe17a4640578f86e64fbabc6c63b10d956b611195acaf1703940625789815a) (ReplayFast.packedGroup 6 0x214c41892c88b831184b7f841d181e0ddc04d846118621b04324872b114a204420f843d077248f41df8c550dae452c2ec88930aba30fa20ec5c10d821bf4b7b8bdb08c22ca41bb864b09661074318864f0cd619945ac8c5d03ee21ac3df86950bb222a442f875727e630c23dfc097046e0b14b3a82652e6a1efc1c287c5052921ae2a99262883b12cca718693083a1094259869329c608c4179920d0d56167c2cd859903e2184c03a84132aca115c18c958d29ed107611885d916520ddc325872116b20b8c39588a510b248f420e88a90c6e3174a7885f707725c7c62a441d8bb248f44548c5d0b36464c2fb86391842315420e91788b83118425996f717b64d642e0869305b20e922e0d6f717b65cfc9ac446192a62544b7b8bdb244a303c2308b2926b25b94b9f96b488c35bdc5ed9225181e312c36087210dc2192c9d788a5113a229c91e875b2d6e30848f3864f0cd619945ac8c5d046e07dc2cb886b0b82118494d8c30a3cf312c36093af23ce30c2b5bc8a310ae312c37084a50cd21a342ec91bf18614896625938f114a229c408875b2d6e2ca49128c21156206dc2b49349187d5ce675896bd2b92501c8188f1f2116065c55856b7a71e229442c843306f64d64b7282452dc207bc62a96b707495cce2ec89690d855cbe16c8280ae57107cb7fc55f18415bde009833118615ba6335824105b25bdc141569985be5ce2b4ac5992f5151763649794a7d70ffcb995331830a5ba23fac3f50fe902060698080a3631b94bc851318b325caa84cc6cb27d538be36591b09c531064a2e4cf180de185a64dc1492b29223e2ee8cf091031914b7c486f870e29b23f4c415097d1c06259845908ba498c211961529c5186e25986928a8f1b5439b434d80ea5a62198c34d0662132cb4a86c513be5e541ba889d22ae4dfc551434d8e02151c28e86fd2d2a0b9c19884cb0c360d34890476b83b6082239dc0b71e390d3661e96970aae2c7460189df01363abcb45911b0ada122460943318dc20bbc19896950dfa1c042a382e70a3a38a41a647018ac2186a1a6c6c50e4a4e6444188a32f2a277cbe189e286630cc4b4a86fd069a151c173851d1c510d362ca834d0a2a38a42bf8e2e869b30f4bd88c348663186c36286e105de1c94440888f19361c042ec933106621c9437082ef0d8a220441993ab0ed6209427083b92dfe1b548a58aa68663186c39282ef0d8a1b8444187e90ed6326c440888f0e02209427085a30dfa5a54382873b10de0b9c84c85d92662151cb7f883327561684bea83ff2e4e212c55586d52d2e199c8cb868f0e721a3485a80f504520dbc243832105c60d342be90fd054a5cbc19880d11e3921be362886f0bb244c433394e3181a1b5439b85810d1944c663091310daa4cbab7fc7250dc20bbc362888110664eac557533185de1b1439286e10ed6209430d8c9b09c20ee4440888f0e021764b4a8c3d0daa452c61a873b10de177461c8c03186e199c37a924d254a1a343479697096e0a7cbaf4c9b8a3a18962b08d7e8c375a54009861b099630fa30dd7d12f765a5436280130dc20bbc3928c3f13da303c28a8c9b0dae5bfc2cb861b0c4a31742fb896922962ca41dc809b09c24cc421e57d1afae1b1400986e105de1c944f6975718d24e64bca97d118a95f5eb4a8013187d5f56022804109e55f4645186d72f995eeeb4a86c500261b8437e82ef0e4a30fc63184cb0a2a1cec62a97bb05ce38a4be157bb80261c9417786e10d8a318cb4a8c3f0a2a132c39d8c5513da1b5cbdd8c692f2a228cbe6c82910ae24babddc7250d8a318c61f851509961cec62a97b18aaa4c72b4ac56b2d295076a0e935eaf0701a401d803900ce0d0c18956f9877e5be2ba9c8a510225be2b87c06d097d50762ee941c912b107c44a56f98912595aa63c63b0bd2252ca639554ad3301b4260569580260d144f68ab107420e242ae8547039659ee0db9072ab4f48dc7a6537f85de0e249bf55558caa124433f54d98ca219fa8f3c51d1146229c42b875b237e479c2bb541da61a46fa978d35f29b24b228ddc3b90bb24bc2898c6c510de17a46044f4d85de3d3264dcc5510de303a39dc595283a252a361cc550bd2318a26dc23b0695132632a84912e1d004e9259131115a44e400986c52375004e26486d509b6155426480130e75136eaaa84c90daa44c44569139115e215c00986e10a8e1cec28e87050aae136c36197bb162e326c5905555a26222b489c91bb93ba5eec58d5131ad2e1322381c6fd03de25a49bc95a7226259ec2ec96070c6209043819323065e52e2361c9e32f06276226dc4c90026458a264c4db099246ec1ba89a709b613241ba88ad0eae22bc42b86e113ba1b0c2ec896913c632e632194a68d8746fc47d8d7f0aba277a26dc8ad227222bc42b801307161b84177872513d65eec5938c2f0d8a32e4629859509b6220c63084cb187a15746178857189246fc36185d90bba316c2cd86652df2461434791830446090c1004cb9985e1b844b485d9237e23ec3f68cb8aa930eb41e74cb98a8e32e2361c6c3185e326c60655058cd65412a87c669090953462488682a96b194c33f4e038cbe380a8c2c59b0ce2461264dc645193550a63329752a6f71b84380937b0e09507e324864313ed4dee37f85790aee037c2018330911b223c4468757225a507a64dc8571935))) (q (ReplayFast.packedGroup 6 0x25b21bcc8490db65bfc3948d7f0a3a1f0436b86bf0d521984396888d239a46fc45888ad116617643e387570eb6529c30f863d06f24d442bb81b7090e4b1c51b4379adfe21243948d7f0cc21b6c39691cd115a1d5ca53863d0c3e4f3435f93af11661d6c457882911621f1c28e888d0e0a46fc10f85d90f821b5c35483790662517451b92c7254a121c0f9857d052a053c06e91a286f31afcb8f821f0bb21b5c3548af1258e4a9424381f30afa0a5414b814f01ba0b4c01f87cb23721fc41ff8379030e13a2396c8490cc21ca46bf851d2dfe1b6c3e085b90d7e0e549a88743268e22bc456857710ae1d5c8df8705294e087c201814f0c7a17cc19a88670fc51ca6394889d225a212436d97a3180e5caa394d6ff0d7e2264394836f0e59226636b96ff1092157444c93f31989226652f8b33238e2c42394d6ff26421f0436b86bf11324d64b7289c512b2255c394863d0f7e199464249c58dae5bfc42488990f821afc35596b10aba1994394863d19ae2bc48e38ba091331b5cb7f87c1109215742af89c50d7e1aa45f38bf1113219945fb49c586622712603d6ff0dae301c99086bf0d56305c12a87290c7a5e5260bc9e327e62c82603c6d70f82228c33886a90aba5e4c61a4899a3de5e4c4574849913221243124bd18c7a529a5a1c4570ab52126bd497390a3a5bfc3e088990cda1b5c36a86ab1091226636b97468f7f0d8c3df92308f834c045a1930d0cc21b6c44c8d7f2dfe1b5c36a86bf0d563a7c5e8973326421cb43948c070c7a495462796e526b209140b583852322473460b88af105215745538c350f8206aab99c89d225a48045ce4e9f8cc208ec1c783751d3e5172986d30d0dae315244cd30d0dae31545a186d72dfe313432e86dd11322f441c791cd115a1d5cbe848998dae2d0c6268899072a2e7244cd6ff0d7e1474b8b86d70daa1aac8fe89e3189e49549028c172e6622628d1d1a323192716a2e89c497ef1ca431e8bf6ae3f00c401a84e8a61b1894b8f930cafa351744f1571f8dae5c7a3dec5790aee053c06f87bca61b1474b7f86d70d7e5ce4986851d2dfe1b5c36a86ab17a2313c33388498af221243ab9321294e301cb589254ae731b5c55381b713c54c36b8b8c4c96a34c349904b438dae2d44b9c8b430dae5d1c35497bb8cea1d4ab9cc6d716865ce41cd8c5496875cacbdd8b42af87154c8a357bb870a5bfc36b86bf0d565eec62691fd0c7a1924bca57bb8c9647f462653018dae278a5a1d72b2dfe1abc5a197a926020dbc36d86bf26961cb2bd4c6d72e735c7c5e84b4396861b5c60b4b439686157c6bf572b8dae2d425a1c6d72e562d424dacb4328ba26d2b95d72b2f525ce2bd8c7c927995ea635f96ff0a3a5c5c36e86d70d565d1c32c8743115a1d5c99093af2f2b2c8462794c9180d5d1e1318bc0ae731b5c626572b8a3a1b5cb9588a70eb6278c2bc9733836e2a9ab95c6d716a21b5cb7f86bf0e5a5c7c1b786af2e962f42b8fc33117395c5e36e863d0bc6537ab7fc6d70daa314a662ca211336471c4e24cc1997e332c2ee8cc4997b32f466056b78d9e5adab74d12d23615b86300869484b3096421e53338912107c99956b78cce1bbc2d755fbaf56519624a84c2a6eb067c78f53518d92147436d9350a5a3102c1f5529b811605da923c6f30e3516be30095f525a216bc34692470e2d097e12f8eb0a4c3105cafd5225892218f42bb889f0e51479e36d8742971b1f249904b89971a2e2214cc22303b60a641004b8d87ca2e328bcc20d24c11ee63c687b928c9457e03e80b8a26b09ecb3a492f8866581a435c13b026a1bcca4f48318d9a1cda3e2d0c91eb6137c8614759a0f2422426f8f4a899b053407e84cc8e071e1409046e18842129422a426384c631a49e596f717b6098c1be8c688b8302bcb5e825106d516fe0fb8c5c88c30e948cf426384c627b220ec4a50cd21a32131c26316521074631863d0d821ca4451885708c230fc618973311f51186360841d18c618f43948c311146215c1318b29083a1b84b9991bf08c1098e20e8c630c7a1b04b7b8bdb06ee1cac45288a310d220a442b8c3105e6170436b892f187e098c610855d2f8e312c62e85e32aa9098e20e8c630c7a1b041bb872b1146215c41482630b8230c436b892f187e1664452923d2dee2f6c21085bf16b21b0e12593748b7f1b0432b85bf05923174ba391d48b831074631863d0d820ddc39588a31862215c37086c311f646fc61f84618aba312a131c727181e098c2308b290136156cb9c446184c6312c20e86c1181e4ba445188570dc230c4b9991be84c7107463186c1181e4ba44518857114a2164b7b8bdb0dc230c4b8b8c5505e6098c594837b0e05098e60786c125d2229442c8c312e2e315436b88a310ae20a43e188110c7a0ddc8eb8c2104c623ec2b18c3e84c7475c610809b0bb2178c62e83e5187e402cb83832f022e0c640f08263226a19f4314843a883b1b04b7b8bdb08c2107460786490b8231743e28b2906ee1cac452885910221f0c3ac883118aa38bc618483181361b5c2fb88308eb3026c2ec875918aa1b5c418d14b0b620ee40f0915e8eb3026c3ac85a32e5610f23acc75918611f16332859b12a625441bd96e5048a46543dfd6e103d247a22e0c41d2dee2f6c2dc85c116520decb7282452dc207840f7800518aa5ba42ee85a716b2) (q (ReplayFast.packedGroup 6 0x10341f44c178c8a305c7174897836e23ec44b93ec8dbb1b74a0e4c8d8966301e212855308a92fb613794f6948f291c7174be986ea27b25e2c38d25b51efe3df935897771a3434780f5097d0cce199823504c7098c5d34bb5816e3b525d8c5e90cae0b248ea4b91836e4d225c7c397174927161c789c497170e3c53d4b898a2a2cf61df9321267e4dca59dc5dd263121c636a8c3c866b21c419a4a47a52a4c824e2c395170d26d61ca96c892af44b490048b397d2004c5d848718be2085c2d347ed978a5f045dd45f38a3a35fa199c8b3046a0ccc2f98d7f06f21b543f6887118c217a44da47ed8fda21c645986d5155e4f445d247ed916608d419985f31afe0de436a86bf116222bc42c882912ae1fb443889c50bba26d24e2cc8d19b212cc2a984250a2a132c932845490e30efc43893a919b11fb611a83330be635fc45984eb0daa1fb24abc6a9046a17cc45785b9066635fc45986d512ad26d6457885711f61fb24abc7ed2f82316a459c3791166252e4e2922c916708d41bc86430db61afc9dd83791166228c9af48b386f2271445948dd87320e544c548b38be608d436d86a90e86193c32f88b32f2623749e8890b9546237e2b48a9e91bb2e642b48b9491672aa41cb8b9e8e8b08ec3a24867820a05da382c41f2485188e1ba89dc8be71b54617862315410cce19985f30c461b4636a8c2e8c4708d436d83790d7e190c9dd8397172d17ce19982350db60de435f851d0da2188c65c9351268e228c0db882910ae5c7c8df8705118617ca311c379046a14743e583330da2188c2b986d50d562e8443390391995219e4e58b3d036e1984a5647cb8db65eac909894a8da30ccc36a82350a3a0de49e888ad0eae32e4459875b1ff215e2311c333046a0de436a862327a2004c45687570da232e45ec46d1866608d431193d1115a1d5c00983790daa4d7c5f6462386660de431188ad0eae4d7c36886d517691b46199862311661d6c4568757115e0de465c823506f2215c36d91bf0be217bc35f851d0e0a20a436a971f12161ef2311c2350db648b43a187472f3218643278391046a1aa43688b8b0c46228ca5346d18daa2e42311cbd310ae5e4c8df85d917110cce368823506f21b5435f8a7f0db62a445578aa111c2239432194a70a3a4d449dd93470aee2294451889d070a037c42b912d26b246fc4a5870526f61d0c9e08a590bde17c419986230cbe301c92d46d1846a0de436a80130da222b43ab8a8d0c86529c55046d1846a004c36a8a8d046a1b6c00987430c321b44a5394b113291b4611a86bf114e1d6c45188570db62a1446e88df0a3a46fc2f98704846b0de443387cb136a4d7c44e912d22ae08d41ba8a46846b1b4455688670f960de49af889d225a1b449e88b8f0da2219c11a87cb136a0de49af889d225a06dc9e893cf0ae6255c36a86ab1676332e335824b0396422c8c1855a948f492c52386a2998b1b9451348498f921d223e5c8490f95305ea6096f897ef144ca044bd7871a0d3a11ac6d11092319c3688bf7046a2f5c6234bf186e64d025ebcbd70da2157c60e4bd78da22f5c4b6979097af255c36886ab084a2ab41c8839917ae48345aa42358da2311c3688c2d06f2219c11a88a526bd09662c18550846b1b446058bf710ce255c1bc86d104b2305c42c909903c20efc40886430e42165460e8b250cbe107c949843d17e208d404b972f16a9305e42c83791c5e17644ab86d10cd212ac592869105b22d549e78aac97e319842ca8c1725cd09662af837910ce190c1df885921321654390825917e1305e1bd886d17ad0966408841f04b2380a314c62904b1301e1bb96b297ef22b43ab837926be219a351c7490e8e188c35148498da22ab43688ba30da215846238c2d17ee0de42ca86bf109215ac61d4bf78da22fdc2b68c1c97ef15ac4ab866717ee1b446168561188e0de41738c3b0a26301c9998c0a980f117c5568c470d5610948c1920d13d2072c9ad8b55036e02dc7794bf78da22f5a5f8c6d118392c461df864516212cce2658b3297cf22c49e74b5dacd21a4a599c51309c11d16391865f083e1d12588c48911292c2eb5f84f495f7176c57d4a5f892e10fc06c8682948f1b441c88a8a8fc718ec1df87e326412716456875726bd26d636889e892db1b9c5d149578da22e8c368895712da0e5c556496d92ae219c35f86d12d92317a4b0c6530e91256644f93ec92af255c3688c1d0ada1f2a424c4cb0a2621224abc6d1155a1b444ab87cb0ac233a452381b70da2332c43387cb0ac233a41bc935f114e1d6c9f6856b19b5255e1bc88670c861b444ab8491185a27a4a53889f249d255e3e586d10ac2311a44cc5db1125223624894a7113e4532433c6d10daa3192424c72505de04ac37693928fe317b4a6547e3a3b65c823e5c6d118cd1f0671792950e551cb607e86d7829246921bcc6d10dae0de462847298dce4d022bec66b23050de61bc86d7184d0de6b7f88490db60de431e94a7113a44b490a437986f25bfc3e086d70d7e1aac62786650afa4c849d7872916ba2c2cb5889b48e535bfc2be86bf275e4c8436b86ab2f2917ce10f851d0aee100c3de457d8d7e212436d96ff0e5235fc28e88a310ae1c148df821f10525c7c453875b113a44b43e086d7189e19942dc86a926a21d0c2bb9793029e197c06f84030be6219c02c89610ad2) (ReplayFast.packedGroup 6 0x16fe2cd83e98b7e2e9a1e7d3850c12240c389859b0b3e08cc102862d0b321674349861b247212ec1e783e9175e24148cc890f176e2f040fb963e978316642ce93850c12240c316861b079e08cc34984bb0b36167c102871324720fa45d789052332509c6644bb78b3216749c28609120618b430d83cf04661a4c25d859b0b3e0814389923907d22ebc48291992d65243e6e28dbf1a7e137c61849058b3601244878985120a54dc0fb89711b8a355c2768dc0975f240c31682330d2618d496a8baf12a249f25d7c34127092dce316863505ba0af407486929207240c6254b6b8b32166c20b95529207240c31a862d0b36167c119820516d62dcc34582bd01d24e143048713175e54dc23c8570975f056400b930696e72dac9c287132a42508ca2e4b6ba70a1c4c2cd86b10b324c1499a947122da5482486cbdb070e2e9a481cc4b270a0d04389859b0b3e08cc10285d90b32240c5b595211b92105c982868b2b422f04487890d176e01e474c84b7175e305c5d44b6b8c5a16642cd9291260a2dac34980f322d92dae2cc859b260a4e141a0921f01e256a44a994a492074e141a0871312062dcc4828b6b2a422e04948c07122d92e0611986b10b32166c3559305252251725b5c905120616645c082330bb2166c8aa8417260a01e474c84b716d6305c5af56b3a84e2dcab1fd427176d56862cd85beaa9757b48b7552d8832531a3f3c7e729af06140bd8d3aa99708cc92154c784622c42a5ec5990b3e4bea6d5cdaf1a0a10d46d554ad836e2ac2a3fc9530c6a1ae4a81836b17d22f6a696cdf51be6118c696545d8c5a1a4a6f8cd0d1be210d46fa47c18c861f02a13d52d1aa550766818d8d04ba3622a04c28f1b154fb61138202a79f35bc6b9825d1a011f9e3f38d3ca757088c740539380d201941714da5842e086c6d2537b882e1a3a9bbc6b10d561c629b2c44f079d260e2cc859f007608a44c181f0a693368c2d18dbe99a333242ee8cd09b2b36546c453418c6a0a0416c82df1d0132ae3288655195537466a084df1ba137666ec8e2ca67f36d46ee825d1a394cd62cc859b263301c4037861087d3166c2ce83e899df166c6774cf98b32166c62a85db18b933ce5ac82c9165133be67785e90bb633e2677c5990b3633bc679530d8cfa3772980c5990b3e09dc97dc22903e14b9e22c83d2a5b7001ca3f52c78e32106491352b182165682952c6b10b32166c355860d044e499638c925b8832184292cc59b0b3a117c05b83d907de34ba92ad54b1b8d493eaf4924b882a131265dccbb188d490e20b8b10a46f18c4347523181ae05240c281be997735fc65d521f81e25baa909c41524b1479e81e8e7b04ba41528e0cd7f188d46fe84591210aea44728d2c7112335468e4448861112545e6304860b00f14496845818502f63e0ca1c9030a0171b04b8b4ff98cd201340238421243d3a3e20f94bc99eb3ab4816817f1efd33a632f91e699b717ec2e84cd9a3be08d435e84d729ae00b2492d5c31cc906ae1cc81aa9247248c492807892d70134b1f47a1835e25aa0c7c3710136063c66c41a98f4206a266cc37126ed19760ac93dc852b197414a47e58cc21f92657c64b06ee1caa654c38b22492f5ea67889c8c8f204c32343eb88120faa5dac6e5239918963748624967708d431984312e6d188626586e50c412cae2ca978c887f08ec5eb4439887e187421c4b118b361664309495792ae227257ed321252a42623f2c7e515fa1a74a134afda39a1a5c3f248ab871653a244bc63d0e55191e2ca87250472191a14ac3871e9a07dc958829490af08b40f847ed85f2093c1b647bfabae02aa3dece8f02f6415a36acfcd03363c2a368d1f105c9189632d91c08c470decb7282f3165655d497d45a5810a00b218fc37b063d13c611a803b00720c621bcc23500d200ec01c80672d850cce1988a7e863f08d417997050f7d08d631282350c46169419983790daa1aa42b0856d1afe0c7c33686d1159a5e4c42584f08da319b4bcb8cb8863f08d431183330ac235fc2d283790d7e0c7c2d282350c460ccc2b08d7f0daa0de42b686d11952177444b8a0c89e313c45064625846a188c2d2833306f21afc3de831f0c491ef611a86230b4a14541bc86d50d7e1aa459d87bd10ae1fb457e97c111551fb62d282350c461afc1bc851516761b5435487ed1157212c45586d520711fb626584eb106a4eac3f648ab846a188c6bf85a50a2a15e242bc56106651ef611a86230666189435f8379046a188c2d2851508be1b7c19986d50d52531c57f8b110cda5e4c4258a4909e306dc9f643bd8cb622aa18fc4cb0dbe1454390864319724e6445288a3114e2164414883510ae1d6c1de971f2faa13c447d900b0be20c7c3de4b1199ea2cec65745a58b4a15ac1994ac78b2a2c42438c5e90bba315a2d2c235066621c431185611afe169455145ef808645e22d2c2350c4614741bc8cb9114e1d6c2bc81b713bd0ef61de85ef0b491b76333868c8da32b3436e8ac68c472e5c5da8bcb0da20de432186bf05de2a841c48cd90c464cd266cc16f13b9335e91b873096771b7c1ec865b16752ed636a8c2f06661584199856b0ada335c9ac96e507364bfc9018bb499af0ccc2b582350d7e27745508c2518462c6c0db851926ca4eba3dfc7bf2dc92ed65a58aa118462e5c608812b1769332e1dc8c8c87d3))))) (q (q (q (ReplayFast.packedGroup 6 0x38442cd8d692b4a4a2c2759170930b2614708572f832e574ab95c04507ee4a12b94c0dd01ae3422b8fc151028635926e0c04500863702b8bd58d1c2d0aee90c88410f5a13ac0e094fb05755c560a89705829e379ab7fc03f282a38442cd81972df2070414487a70f5a1ddca0c845f063a3a0490c80331b5e574c6d64e8184163a046d956f9832e5ca4b35557981be55e2ad2cd851c4235a4b8a8e272b4a3862a9ec6b10d561c6ca9e8dd918bd4f3e9e78e10ad97040498956c384664662986d30d1c655afe31685990b361834a638692ad671a34aa756798b12381ab1fc5990b9e384aacec5990b365672ad0c3f72cf156763459226ab1b38942768d66aaa70dcc39544e78996139aa8fc67b0c2151ae075946aa98703aca6152bd8c861b1c95e55199c664c3471154c38b0e45a28a4d14911094d962cc859d081e4d92a3fc15727b951c6024810b0b4950762c294b2a82b38446d0952700e201d4ade8e30a79f16642ce9614a70b0414963d527255b01d409352a58d621adc024804d0a1d4a46228855aa4eb0584919c4150a79487e20a958aa43b040c8ef51e3ab1a45ba4ddc349065226ea705c15d2b793826228968a9c0f057494b4dbd808e36f21f5c59b0b3a0faa6efc5230be6149a2d2c59f0b3a00dc2d242a184460a847404dd180fe036404e4cc781e6331a45dc1f7117536fe32294c29a4301f404e4d1181d645fa679c1632d99334611782a519660e7498896e496e713fc09d488f8d721aac980831689e3020c05543e987162cfa1e7c0d101ba34aa1a2c22724850b0e35886ab254a1c5a15fcdbf057706540cb8d20835b2e9c0d682bb07262ac215dcb59035a0e1431686350b360afc00282bb297a0b6444742bf974e06b41c282bf26b256745ed42bf879e1ae43558319062a0fa40d683850c5a18d4161804b13020afc6de836d07050b0e1e786b90d560c6418a83e9035a0e14316863505760b0c023834487d32e9c0d68385079e1ac431686350d7216642cf86ab2b524fec5ed838709e2254c1318b590e2e1ffc42b82bb05860c6466880e70d621aac38b871902c245e21a2cdbd255a0e0a0d6cba704c60fa45ac81ad19e60d144a9888f13022dcc35886ab079e1c5c38c93010d7252940b08318911f0f3c2cc859b19ee18344474cf78d6216642cd86ab258e1c5a4c0c59b0b3e088c102479f9302363a0d6ccf71c0e34441d08cf71c0e344435c83cf09e218d431692d5068a0d5c558837b13da2ca40d68e090f3e18b431a86b90b32167c35587ff10ae4cd4a8082bd0632071cae495831bbe4f3a0d6c9ed1ba2166462a86c719ee18d43168ab11c0e312c0e581b71b3e1ffc15e80b30359382613183cf0d6218b4355879f0e321a4c30588a09c0f17643cf4ddfa83a06540bd8cfe9ba333cc6344dcf81ca51aa6dfcd55034234923cfc3cf0d6218b435587170d1e223a0d6c1cb19e60d141b783cf156231a44f68c4b0c8606dc3958d8f1b162274192879f035936f601c859f0b3a022c082802c9a2318b431a82bb0ffe381a67bc3e916b133ce1a295a906fa33dc688839f19e60b946e74d1184c633dc1a2837d2b520dbc1e786b10b32166c62e8c5516522f6c63186eb04720bbc1a587eb247a478c0f98d1119a249b2688c62d0c6a49d267bc34506fa56a41e786b10d7216642cf86ab04c61c5c98787190c16215c3ff831902c256cc00b8b73073e3822668d3352d95243e0b2858d234d1ffe2cd859f0b4f089c1024345868a0f3c35c86ab0b4e356cac183168b4f0f3c6ef86b90b361aac1928dbb000a0c521a2ccd107d20f3c31a86b90b32167c3558315062e07845ac8c55068a176442b95a918d2190ca3f85a70506180c3ff82c518c621dc3288680868b0f3c35c86ab062e27b43588263079e1aac38d81610c6a1ae41a28bdb28720daa1a2c34506e2243c4b14981aa32362a1f4c59b0b3e0a2410483e9074a36f21e7c3cf19ee2602447c88f1c6533de35886ab2d36549c38a940a99e733cc6314cef8b32173a5e0cbc11b2d223e67785990b36317c4478cf699f333e420284031c3933e6a0a8e2699a3166c62e4be98b321674a8f4bc19b1616ec6cf4bb788660f4a5d7cbb71c65261603a95268f47190c36387a326bd26064c2830913012dae2cd859f29f926064c28b6b175e0f3c358862d0b32166c2cf868d0d1e51c411780f5260208145e0816713024d2462e85bb17d225444b54bc1879e2daca138bc0999313b44204be99c16168c6d64bc18d621aac38a8bc0930b2dac5d783cf0d6218b4355898517d1330e6888d1709be33f25f4c68f0e2a55940af9427178316642cd8cd1198526160b38b6b175e0f3c358862d0b36167c2ce86ab0d1a1a3c39c9471045e03d4ab28205002e57b402d802d12d626145dbcdc90b76386a5d7cb6b19f2318a5b5c3cf1c6525c611796c6921f56a459449059c6638442d18db484c7098c63343cf879e243c185890492c72f6c5f48c68920b1aac39c8dfd0c6a31a4a3f89ed050a0ddc59447c18d961f021e7c3cf2a1a4cd41199501243a4e1418487131209240e6e88dd68b7f354caa88d86879f4e1438983cf16d616fc358862d0c661adc2cd8049008e01344c284850a1e258c91989708b7f166c2cf8233040a37242df8903121f16649c287130b3a5854482d4271861240e1e793850c1208cc8cc82dd16b1) (ReplayFast.packedGroup 6 0x50f4af94cf98f6e00044c2c5e50b32167c8b38b6b1b6d236600087b7061617965b58db28b9f05ec94540018f6e38440018be919f250542cc859d000238742e7956d02be345ca1c8d812bce560c6b245cf8002357c70a85cf282a38440018be91c3a037c71385990b3a565c6a6803128a61eac1e984531a86345a2e7ce1100062fa4a0a81b12a410006708800317d2505446c80011c22173c2cc859d0bca0f4c708800317d250542ba815108a6357468a45e5a82a00042ba87b71c22000c5f48cf91abe33bc0a8832f0b321674aac956d02be0f4c6b389851a2a10cc3b192711a6d000670885990b3a2edc708800317d2505446c80031c222fa467c87b70b9e357c0008cef282a05441978d751b5a261468e876300b249c44118d370bca3524aba8d7a8bcb2fa468f830b02be549c6b3943900e201dc25084631ade348c33d867d1ae60bac15082e904aa35c414485e49a3f117c6a58d3b0942118c33e8d1f245635026d6d5851c2135d60018e1117d233e43db8d5f19de50540a885990b3a00c43b287ab1a8655b468e4d43a82a06140e2400199de50540a8832f1c222fa401e85990b3a549c1e9806300ea114cab889850ec6016493888230936384c68a8d371ace35f40c2809f2c8a000469884ed2562358269bc17b2bfd26160188033005e261467e4cef96d6370250bc1791a85236606695792ae2020cb0845cf9c2216642e794151c22000c5f48e2101be55840a88cf90b32167470c804511b2346c0178cef0ec6016493888232a4e0f4c0388433013e591424d807b1a6e117c06248d99c22561400147b79c22000c2cc859d11b21edc50b956d1a35350e07e9594942f384400188d90f6e1ac4355871b282a2fa42cc859d07a6114c68b8d151a161bfc2ba8553188d236631a85990b36167c10588d9043a087c10c82131b96369c6dc81f12602449a46cc20b0b36167c6f58211040a371a3dbc7b7282a5c54708800317d233e446c8cef282a035c0178e110b32173c50b8e1899df5054708818502f635449c28d8491b3505470888d919de06140bd8d43270a35d2677ce1100062fa446c87b7282a035c017971519f233bc6f18a17808a4a1246cc7b7282a035c01786b10d561c6cb8a8e11000616642ce88d91b5a3534a9383d30b9e01d42198e152872514c6c0877102f6285a6d6ce110dfe311c2cc859d0aa60f4a6b3cd4b287235f246cc7b7282a035c01786b10d561c6cb8a8e1100062fa467c818519de359c37f88d92509359e6d68e148f6f5054b8a8e1100062fa467c85992ac21edcaac8d671bce36b42e78e149b5b087ca0a818501ae00bc708804528a61dc401787630f0216642ce83d30866027c003811c9acf5054708800317d255843db95592e2a15d46f2821f1abb15146ae4d5f99de38426aed415030a38440018be901ae567cb1f807f005e16642ce94530ee22edc04f47b7a82a035c01797151c22000c5f485990b3a549c1e985cf00ea10cca1c959f00fe05ec04f87710f6e514c70a85751c251ede3db821f2b35000e708953f000534ce25b9334942f027cb22807f1a6636f46c049859a0a0c2c68540039c2216642ce80030c664b9a3dbc21f043237941858dae8007505470893650006037c70f4003a79e000c71642bb9422285c1ec8a0280070aec2cc8e110d6e000c2e794152b2e4d949e78cf92a5e1ac47128d4f1c2e00c402289851b0651c4287958d0f6d26162cc8e110b9e385c9b282bb282a2614a978d5d2c16505470893652a5e4f3c67c80032b2e55cc21982bb1c3e16642e78e171abe01146a780311c4a18b42cf87b71bbe149c2b186fd285a545c69a869122ce5bfa6afc83b24f61ddca45972f1a691ede2cc859b14461edc5104d5d9ace563494542bb9c22000c2cc85cf279e4d94a0a82bb1a53360c0bc8d4e85771adc35894710a1e5c5c15d47b78bc2177442042bb9c3e18b46a781871bf244d43488dd91871000e4c294391b625054184800303f7360c0be8df8800736c41858e1126ca4f3c67c94152a5e18b40018691057607ecac1971e83f718b470893650d2203b418594152dfe1edc6d981fb1a4f020cae482d9018507ee69381fb1a511ede1179530857708bc2cd859f1b0a36046b78151043207ec1028d7083f700cc0fd40039b620c2c7089365279e33e4a0a952f0b36167c0018d851b0235bca8b81510066086419f82051ae207ee0219284800736c4184830b130a38449b293cf19f25054a97803d0c6a16642cd859f1bb6545c37e833f040a36cc6f4921d2e3e549c2e780711abe45cc15d82e905120a9400181c1032a06646ae40038f4e1eac3db87650066000c6d681fb1b454876024921c9bd336cc7089365282a0084041955f057604d4b8f42bb99f25054b7f8d331a4e00cc15d4ddb9c224d9467c9415007a167c2ce8e272b4a054402481032dfe00b40418d369b6338449b293cf19f25054a97803d0d6216642cd859f0b3a1aac38d97151b6237a4ab395170092040c6c2802d010634dcb7c96ff0512459c6ed976b24a937a670893650c5a1ae42cc859f0d5637a26d8d3cf1c224d9431686b90b32167c3558db11bd31a448b392c7062936c6a0a97151c224d949e78cf91b0605f470f8e2d1bd237e4a9e821f062202ac13d8db101060b940198d35051200fc9cb966aa58f02ac01092c6aacf559ca8b95a5a82a)) (q (ReplayFast.packedGroup 6 0x24a63328cda8fcb08ec3f24727920e1c9c49f4903839223f2393c727120633e2393c72700b5240e009894491f7485444bc7c92f7d200e329839726c11a8e8ab912d07221a8a310c8b110d252d20e4c8031446188447d92b70482240c0e48907127e244c4a488ab0f92225a401c6210702200a44bc95b006e00ec44b836f050918865118903039223e4483895b0c42252432588d512264b3c1b796a711c523563738bf08c4323e45118c4d122618841b888c08c43288c4838c4d12260bbc0e4838b1206256c47c97b90c42194c32f892911aa24fc91d891a92b71b2c36489331012252246ac1c90cb22024481897b1a12256c46a8037007a0efc04d8ea48c9b19349114d2b8de217ec38a4d2380ce01a41a14d09806e00f46844d1786fa244a689d12d19d13426212855708b5288e511894499f333e44894a23920633e45114cff80824bd267dcce90f924e3a67cc2f306f13356899914119d131de31e872e92473f9c7768fa283932544033806500d201ac0e48922911b18f444641c99182019c0328561039200e401b803d00d615ac29b892911c624b428981b720ee421c7a385451fda05fc26f8e76989b0df49674be99c9a3d040bd8f329787053c7ae4b5187b246da511c9130662241a481c06700ca01a4035892291f70dec967488f96a223ea40ec63d23f92026369974890070904ac747afac8a118c40e479f87560164405943b07b500462d1801127d5101e20395488f0f00bc01f953283c7078c3c396a28e3746bc9e282008dd72d641f5c391167d0f3e11a95ea869306540a1954083fb49dc0df41cfa382284a04cc26f26ad014e37593b480a31914a75400d97d200342c48050801b00340298001077218cc22a95f11c3e035469a405397d2160c028c1cb17d1013eac48d2b01aa3752006c3cf01b21ebc62681cf09e20fac0068dd31ab203646eb84ed00063634066957f01b2033c69580cd00020ee46a08903142205fc04c8d731006117c977400d839e313427883eb0f5e0f3c0678003019a00041dc85990b362dcc1a4800d130245b46aa8d251b36367c6c58bc11b2e0ca42768d9319aa0a946ca931106161f9c511400d86921ebc1e780cf0006033400682a122da3492006c349039e2dcc62684f107d61ebc001804f00a6014406680010e3645b46cd8d8b1782365c1d584ed07be588c404800d03f91c6e1a487af000603348b68d548693073c5b98c4d09e20fac3d78003019a26043cf83490d621aac38d888f1b1d0d261a48e070f65223e2cd8d9b1b3e2f0437f8bc286930d24447479f93021e7c63b91a689e31ac435b84f10a1d31de0ae888f0f671ae43558318839f1ebc1e780d901b6000c06686b90d5636646ea916d039e05743d94c4d819a1ebc8b48be9800636823d7c3cf0f5e161406d8e228f5f0f3c06d86b10d6e1ebc287856317d2388a3d7c3cf00061ebc6268cf919f631dc2c48d5499f716246cd4cf980020ee4319845b0b1e368263bc57301b2033c001804f00a600042cc859b0b1234946c68d9716e60a841d584ed17820f7c63b8cd510020efc41d8522989b0f3c06d80031b32160c70f47af879e033c06d859b0b3a0fac1f784811a6113c62049536879f0f3c0018d03189a34540708d090f5e13c42c18d1889e3000c2788d02989b000c68189bb8b12072a3d7c6b90d56058c3d944f1819a073a1e7c0031a0603347058d1886930574b1e400380a6000406b80d1079e000cab88cfb16e60a8468d8d0719f2344c1d585bb069233fcb3f8d010202065427887af07be51d4a9c47af99f2344c27584ed1a2e161420a81610a6d13c600180d7069233fc029957101a233ec1e782a11a0e2dcc68d8cf91a2616ecb3f8d01032a13c400083ab008e033435c86ab19fa1ebc2768d17082a495c3d9c88f06311ebeb1088848693035c00183cf2ae22dcc68d80d119f60a846838cf91a2616ec278804725620d22278c0010b32166c01d87b312f50d2600180d7079e034467d82a11a0e55c45b98d1b19f2344c2dd86350d72166c68087af1a1a0dac5e9834909e11ece2d18d048f5f000c06b83cf01a233ec1508d072ae22dcc68d8cf91a2616ec00085990b364c0468285a3189913c668782a52d3d000e1e780df0d7216642cf86ab006e459c691957909e2020c1508dc30f5e1ecc001921d06351ece2cf859922ce36bc90882552ce9000e06f8d231ac20f3cabc82a11b8613c46fa80cd0c6a1ae46be836b02fa000c4dd8e008007020c00147af81be348c2cf83cf0b32459c6d795790542370c0e98047006e020c8ef80f909e2013c06687af0f661e1469d8d611a72000c7004d3b806e51c490e9577023a352a69cc051019a0ca4a434d2381a254ac69c4d1f88e22fa267cc47517d3166c2ce961e96e7105cace498587560f6a0fcc1f902590f3e06e9729079e037ca958dd4813f49c43c092db013d23660ad8b728f6f0fd490c45e587f24862001c2a501850006708969b1c2216642ce96150f6e00040018e2704262dac6e2400380021edc4c2800280ab16642cf8db722ce36ca001c0010bca084c46c87b71c22000c5f4941519f2370c2ba805499f32dac3db405580aa014410585990b3e2dac69f8d071b6607c412a81851a3d179646c800100aa014410587b71c22000c5f494150b32167cab08d510bca07c418382551bf6061c67c8d1b1a3f) (q (ReplayFast.packedGroup 6 0x16a601980350bb616a27a0c495087116ae94a85aa9e6700bc01a96f28b5700cc01a86c70b5502f60d18145064602f4afb918c89c705642714dd181b2083c9438dd0802b00549094b81802a2e02776c01522f1336600a8cd89677005459d496b802a25aa75dc0152d6d1f7600a87dc9cef0054be54e61802a5c8a72bc01522d5393600a920e9c6b0054b5a4e2d802a49f2712c0152cc9387e00a92569c2f00548aa4e13802a538234fc0150d3d384600a93b689ab005426a4e03802a44aa1dac0150769380600a922e9beb00548474de9802a49ba43cc01510f1228600a88a0839b00540e64de7802a49426f1c015225110a600a84289bbf00548f44ddb802a47926ecc01523bd00b600a802c80f3005403c4727ad3a1c9c1ab81cb1bab15841d047279baa03ac07880f301ca36c46ec83a50742180c1b18727057a465ca1480049bb315840e54dd5846a37646ea8ddb0dde1c5c38a858722d9376e6ec83a122fe35926ecc23522fe0d5c0e581c70a664ae438c4dd5802a08d46ea91790682059418b8dd78d6a1c626eac05f038d374e0fb8dac8f9b05143e682d28f3f0fcc3cf4dc58c02215a6dbce9704ba42526d8c6672e7d36b631291e1236136561039389044e1c726c0c6b70d661ab44bf4d7b89ae13441f742038cea19b4101481f802a1054922449da506069c0cf8fae817b051409640a180fa033c3b8877b103e028405e82c909391ede02287b68b5f16bca204809829e202204fc0d7013d0d260808348802308640084d75808a5682668c4eb24b12ec60738cd08c531b045d845ef806617ba30fc61f0c5122ce6bf88b29a9b1b1c6a64bc58d922f126a1c6691a8535c6a89800097cb02445f243eb87320faa6b7c64b2aa526160ab95bc8d8b1b149d4411d82820472460c3f31309134e17988c080cb08d403243e389a60f8a6b3c0cf22bd359611a937c9abf08d49b34315846a0c5218dc23506350c5e11a83169abb057c0b0871c9ab3024c8c54d4d8e424e626a4c6e5266d350e210973c9a7f08d4b5c4d3baa4e522269cc235227934de39092929a6b1c8c7014b09846a2c22698c63f2e41349e00a8419046249ba0e1c21b0385047607d811c9a470ec4b0a4d1784f259d23dbc0df0f6d343e5578a9106e629624abc95725d1342600a975d245110fe0b7843e8e7f1b3439f4cf99fbe3c7c0cd908a99b73f7c0d08f1e99af065c7694c4d832a3f7a246c6a90d5a143a05ac41f091a02d42334bf197a21f248ee4be5802a093cb2f441d883a3db425284210cd216742cd80012c260ee4242974f29e2349a568d6f7155926d620e8f6d0462129433484212df6115407683b9000247d490682e28b5f005433580050de217eca829197046a16ba0f1c1612b16078c379853683c70584a2b41d383a6078a4bdc48308fa18e218cc2350631259e4b385f3188e144c570496795a62b4428c8ad892a3056409a813b0a1a527a4a4c0011a1e10d4700493fa30e120cb2c45fd8bfa3dc21edc46f01920314262808d0cd618e205dc01524c1002e3be88050176002c1ed493987560fcc1e24933805e033c3b0492d81ae037c756486180e201bc30a45bd8b7a2184232491b802a4554345860e922743cc787846321ed241e06b8d3691fb0fec201910691f300c40178e44879f05841e7433b8caa21a440c848b268504ce1088325067657dc09948f385220a3c85648f19e063bec1468f0e91c73dac0c28e96918308d41bd8314901305ec0cb91a08d7f0ff41e0469b848e029c14044e995da2a241c58a9689c74fe411a886a86f3053406f8575030e53fa197c23505ee0c6a0e4c147025d019e24a848b17c901961be914e80b713a434d84e2807b005403c925704621c5a01dc01501ea455492b871680731804b4040378766584a00cc17f2d45005600a81c911fa244c00c8d23007a005435f81c900b600dc4a888fd120e1bbc177838700720cbc91f89390cda4f6a01cc05b039223f400cc907003200f401c803b06260dbc66b8f4c80b70054489403d807600f4a3c8932802b1afc4a88015046a00e401d914f03920bcc1bc837b11fa23e4164803780b624fa00ac1c9046a00e401d914f06f64e4c0338065002a030c0e388090ace23f446088e3123602dc7748039006e38e40c28eba901301940338235007200ec8a781c703920dec9c988fd1182241c471892d072606dc824835712f51fbe72b819b1c690a567909101052642e2129c63708ad01ae2f990c8803300644a4405b80b6006600c88f500325e0a034d0bd1d1a098484940199a2e0df44b381c900320e749264019852a176439280650392006400a837d0702094c9c9836f12ce202401b803b00d201ac30986111062199c349881b0c724cfc47982ef11e10a560e483812726259c3f7893f12ce0e044da837d06de072447e88f905920a52511c18502f239824dac1c9003201a410085d2852b072447e89391226241c11d829492f700e401b92d292cf1afc4a849038aaa20c23f7c6670d1d1c9e11a914e8d7f1c9c1b786be8e4f240c39386610fde4f2c1be89132f72241a393c7270d7f1afc9e5894891eb1b3439c47278d7e1c9c4a447ef8d7e2522393c36f120619841c0837d11ea08ec3f788f28d7f1c9c35f86c90d8e5d244b347279206241c4da872692b71b24b6447e5871e1f9234bd7bf0d2e48524a2c4952239) (ReplayFast.packedGroup 6 0x429410790ba817306fc93c80b88fb7141c6c047d984460802096c217064656d43ec87db0f121ec4acc812c885b1b94216521d9342026c531488797d2062444352118df2143a775ceeb1fca06847d04e458302060c7224be9a5822fa28fec5292de13b367c78fe703363b72762cecd034a06640d18ec49d9b248c0cb81951d99002614780088a5305ec0bc8e5482670abc9ad400f828a04ca003c52909be001c00788be9f63083c10d8fb0a24f072c2c188309ec34474758843522193b067828463218936de76084631ef5096e10b821b212501a6034825b1b6d3d5e7b08ec11e763cac7ab8145224d1fae0098a4a86975a5c90e8bbf23fa484435a82ed0d5e279c4d388f5007208e41b782fd13c60d2c38b87eb0bb221644ee8e2f2eae276290ed21d13792efe4de86b50d721aec1868303243a5a5c8b18bbea43b27a490e91fca45f21dcaaa522393b6279c4f089df13ba22344f5521d86622772909c40f098d48468fe898f241f0e244de51fd85e6273a8ddd2f3025910de31f8869102210dc8dd867e905b1bc441651e982c603cc05d51e58482166431c51e1846a5dea8efc14709da149a00ac0470029476e08084012d9617cc48851d5829a05440a98f3ea38318cc3168484a36f00c4ab7518d8b5a598caea518b809a1034b61477581de103cb0243dd87e60eac23195cb07ba202c3ba4ddb81ea1a2c20b84c08547075c151804b082616b48cb97411bb6578a8bcc4ed01f64a227c5c1650a6d3b6676c8fe303363e2a8b5c22703bd457e28984c323b94556289946523b9453e26586ed274d450679a8fe7030a399a4e8d06f1ede05e480f41dd83ba08124dfc9bf14020e2c4e8513f870e273289ec1291eea06540cd8ee497731b9c37186e5177144ce2ba902ca257406480d84351ccd44a60738078a24f0c9489f51079ec23d2c79d8e551eae3cac0bd85aaa203416c86c857521ad063e0b781b7031d43ce210866f090942e6025822700f1423e0db8cac9ebb4384ba690e48387053c0e14f51916225825efc49509122822503ca3113ea122c5034bbf8d6a0bd442b926c89d313a41c88bbe97bb13b4488426184c2168c590406780ce2f7c2488bdc97eb401c816867d20652efe5df838917e93d3e78c8d671d5939fe01a8033005e39fa0d4c12b03513d0603b80730a6d3cce32f91cd236247e43738bb89d4b168c1ff940c9ce30abc23786389bbf1b949dd4d7b85ea07c25a3c4d12ef92cee7ed94052109271610d9284869f08ec1c7834e929f10bc59d49478af6227c3974813902610da4a1c6ef254e49349328716927b01d49c0492ba32e24ac0024937845a08cc18c49318c7e1254a6c4897912e4772495c5f72295249e06b817b06912486aeb9640923300bc06c9218922f0394ad84911828e149c94781c891ef036cb0b43e9938a0fa459b48bfac0210d4a3947b998120b245a341f98b321b3c35e4009841e1ee43bd80b9000e00240fc48b782c2580a43ec38f27f9216e114831490a71b3c38b482d8d9a17ec83894e72e5a49b438a841502ce00ea40ac417098d203e16496da8f47108c1db45ab864a0d222d4c9690872114c9d94439815e02c401093d683d300bc019803500623d4472384531e9d064e300868c80b7064449b894303d2251c40a85a9124e1bcc49580350062155c4908917117e064c4988439127a194431f8f41092a203c409882910fa016c28886cd29a61c5221cc03500021b34379971b11ea0c0c01c4193805e00cc01a80312132216c47a879b102620b41b78193087215d402d41e9902a16a4493892b0f4624f4429891703d222dc2d58930916f22fc379892b006a000401786cf254600e4b8d845311c2072c0db83031ce1214e7ae86491262214c799856912311e8e01a80330f4624c431e802f0062248445f88f7294e229c3cd8193036e238240ac5a9124e20546ef4853902222944884815806600d42b5894f245a1e8c45689310eae248447b93cc8b5324ac45b8931006635ec48b8f5d128e23d42d49099124116a649889170b5224f401a8001005e214c42d88151026222421c8919090e19a434997770f7e3a922d4c5a929823d026bdcd7b1eba377e41889469af700cc01a85570f46251a45bc8b7125635ec4a3908f129e3aec49e8ddf29ba245a6efcf41101a20544448ddea11f423c4904f41805e00d47a0508f8a26423c01a803100b535ee49580312172253c91688af105235ea488c649122142e6374856d12320f6449086c9099645649d897269bbf15b448c4d7b92421b245fb49118e5e23de45f837506ee244431188f696131bbc38c49038c0225a2417c40f01de130240ece5d1d5e13b4754479d810a05da0c8c943120624dc0c881e9917e0dbc01a800106ea0ddc45b8921122223dc36482f326b25b94905838502e62c2466c81e90dde377c4a783a5103a5d8c49e41919286240c49086c90322245c85c855f1231064649088bf0d9224dc01780350062154c2ae892709ce20bc414879d11460644398872b02d624c431e855f2f861b3c49e89190d6613646bd80390c020f64ad18f78a173192479991db0e55423ea6788248b57190c2d587309207251c48189428c7719acafa45a98c7616a2843c89323c247ba216c12b085a4582824c2c523a93dc630092a889eb20d4265970b064e13d26e9c3951ba53d7601980350f45)))) (q (q (ReplayFast.packedGroup 6 0x3b24033837f23e21ee2841d38b210544c64188539271619ec25e90831ac2488a841c7b7140e3914a168cd69f3b3b9c736904f1f313b660cb81951da93b2676c8f9d032e06547644f9d9dd206847ce4fa981ce00f2626cc4d211516ae2d590849de33ea477881a11fd540ae33d83832262357c179859b28193df67ad867d1f0916ae7ed902d216616ac86b4de5a686401a626cc4d206135868158f7d02f2420a161c00d1ac20b0c6e18d991afa16ac6f24d4baaae352a033c7b700ce05bc7738f9903363fc27bad0851efe05e48164f31a2f6415266bcf31227a335c7ba4e459c8a422aa0acf83211605e4818540daa3224dc308509d857e361a479cbf51f5a05e47bf48f191e623c484e90bea8035cd41c1517b9eb605e48034eab9efa3aac0bf902a9f5b45ec82a4ef59f5a069c77a53fda0d63ea40d18feaa7b7051481153cf9f6a288a9dbd69b0c714ed6b4d93a6884f109c22c4f919f222a1204ac42701292a165448a8d15062a1c4468a849e5f0e0c44392228b830bcc2e04e6b9cd63a540bd901481ef42e415880f69cd705f47354e49800a077418c4a239e5e288c0bd8e48a753264c24589909cd305e40c28e68a74f18cc22a445b8c66116a6bdc3171af60c4a9ccc35707054e5e4d382c913654276149909c822b1ae435b8114a727389418b538fabe2248a9c4c06300be14da9c2c31706261ae40f25023864a00227d3c185140d0cce1998aac9c1f01047074fa58f563e94b184f97808a01047d34f3980e201b429d4f31a27a3e5a101c1d70405397e02d921a9ca7264c4ca8997133222344d14ac5891e12645624e45a0463ce40bd8e5297d305fc0e94887910e2fa47228e5f1e593cbe5118f2e9cc7398c0c28f30a703263c9beca9106ea2aba7f7c6310c5a478414047e78fce3fbc681469b8d7a39d434d8e249fdf535c67e81791a01365e6cb8aee9cd706247354e799cf2060c7f75337ab223672479c8f311e14cc6a9291c0a607264424a8998a5cf2aa42ed8aa6a5630c44140529f843e40460a791a8850b18d41424c7f84de18e248fc91f1942247c2458c7e9ecb11540564f499eca05e48084c83a53e320c7a4529fadde06240c38e5299074cc473c45e38bd2178c6414f278cf64a7a62ccf2718b12f7e08997a0940f19ec5038bdf092227ba94fd5472a29443e20583ec9ceb09c431c4d97836e33825e0c17f1ce90f760008bc11a4a36646cb83dd1a05442e07b95eca1a3023c06550a3a1462c92855c391253d428e58796f7162542869588b249957194c655503f972612545cd4b1996920b2458c4fc38292486a7d2c3ff07f2440a79fcfa5183d285e0a48a169c9f00c401a802f1c9d38f671e8fc29da3443c1f9910a9c1f01147684c59a66e3c940a28f3e98a331647078c509fcb0a941ce4e3d81ba38f27e1ce3d01c2036473a4e47806200cc0178e469f6f0d8435e4fb594da0b2452c4afb892212545ff4aef95f62bcc2f18aee9f233e448688fcf064a42aa7c8cf911f860c847db4f9186460ca48504f8786460ca48514ec386460ca481f434986460d22491cec312452bee2f48afa9bb3086c107903e822b04546ec4c598bd2316276fc1a31fc93b1e0208ec691fb3b7c0cd8f908f6f4b9c55247ab81be07043d587ad0eca1edc47e4933806a037c4994eff80823ed276bc0dd1dfd3b1633a93029247248c7628ed7034e3e1a9b3d5c305c946861908f9a962f2c5c77f4f2782923c9a81bc215043640da58bc0e1162d413e03e819b234202e43d482c92a45400e06684c71c7924ce1fd92848f2f24cc3bb87969f6b01140218fb49d8f010c01f8ec69f7b413c80181951f794d96782900703423f029b0d0551e0a066c7e05343a0aa06547e04eb7893a3c44839819b1fa93ad675a8eb6824700c40914bc3a3aa2f0a7cacf95033a4072496c92d01b639ea670cce1188d4cde0a5814902823e7a98fc7850ee6585a894c0df218d34867568d211e313b3602391289d6b3b340cb81951d693b3679281a11d713b0e7628ecd033e067476152f5a31e59b41ce52f3864a0ce27abcf57223e0fe48884f5788060fd488c4e899e0a1de47464e3d9c7a035c06f8e889c7b39bc06d904e9c7338e477480cf1cdd38de71e8e371ead4b9e24a8491156538de06d80d51c6d3d5e73a80cf1de138f606b80df01a238f26dbcdb71ead4b8e7f88ef703423eba7eccf991fb63b54b978fd8a5b73c640cd8fda9e4f053c0a18f26a59f07c418c40e3808e038c03c4effa836505c77f4ce18bc63382963ca9107162ac2960c229045e0c6271cc0d701a238e295ccaad0bd22a9a95bcbb923994ac61648b548183030407b527da05a42140ca8fda9e47052493e4eb79d6e3cb40cd8f22a553093497182bca52b122c60a4b1781a63bc23dcc7b9162e122c58c47b98cf60b243dc848b16913b86770819b1f254a4e0ee800506354a3e37c8004a51705240df4ed1807e3b42943c0d301b238da941cfe103363c8293ec14d02823eaa794c14302a23ca293dc59f0d725a1418c45e5808a179293ccb1f05922d3a93bc07b2a4549be158839ca4cb03bc26352618a1604f205ec101017949661f48b58a4af1b3c8a55255808200c43b087890a6e13ac4425251910a5004a225245806a4c7a4b7c4ed12dd48fe1fd9626917f0fec1d588bea47718cc22b477f88c6574c3bf88c09b03) (q (ReplayFast.packedGroup 6 0x39c47324ed19da2432a86bc0d901b6431a471c8e320c942a68548167062d42a618b930b063542469628a5b8a524a5479d485394b60dc454943b1a3c20ec4429504f9cba06147954fb7842e084484847ef830a1fba429d587286e214a71cd2871c713e460c481871ca93b468278fde9cd305240a18f2a9cc7122c4ed4e4b9cc605ec0bc8e4a9bb331648838dd91c9e4034812821b126539468188f8302fe3ac25e0cbc11e6e39a47f54bc1978239a40bd8e5097832f047a242e98cf612f40e58fa480cf0ba4af78066964f0dc41ba8b2694473f6c859832521ad1b5636a906492871d3435e487ba5064232174c56105d119d63a78fb685d30b9c2b082e8884f3eb494193610cfa4b6a1eec1670a6d0ba633d8a2300ce0f748ae964907ba019c37782e90e1a19ec20c85372a02044c8ae8f41084e1d44b73879c884f1514042870d0e261bbc3a989430a961534318867503f246f47d3827f0b5a3d921eec6ef05d21c34033867b083214dca8081130e26516c7c5915d1e82152c2a294a307ba0d8443d842702ed21ee03382e908323e2c2b685451f490f762b692ef0a8a1bbc9268f911286077498e83dc8013415477b8f7d1f5e002482242f985f200b21eeceb71da10ba6033854522ba3d0443d842500ce0f7404286ef276a152c85486cf05d21d4491f80851eca5c04ac3523fad625922174c67b0ea619d417450a9a7121c5c089923f02ce00b485485369f4f02141ad817690f7019c7d383dd80ce0f742a2974287bb072c033945b22ba0f742b6854525de320c4a28a0725b50f76969806706ae072c2a5856d0a8a4574977823522ba3d04377871702ce14dc4b5932d056a167ca8c887b10620e0c12a83dd2a16281c71152dba5b64212969c6ef00ce19ec3a985450cea3d048ae82e985d244c291fc2f50d793e9e8ae94309f4b422c758911d1f4e3e0a7c8c7530a8a498a768c7b71f211eae3d596311f4a3b427bed05b1f5e0c948224ec5a49a3b12797c45d263a116421183d080cf15840334f21814e04543af4e5383b60802542c7a70f521ddc9389419120e3902033c0670cf6288e8ae856d2495261e33e8f208fab05e40c390168ebf09d431c430d94464b4a033c2e700ce53740338a8522ba3d04797816712d60b9c37786750ea60c34a048987084a4e2c3ea91690cf61d7c42a82eb22ca42747298f5fa6fa37f23afc30d150a45747a087b90ebd261e210967c861b3cbc0b3853708223d04542960f27160b9c3ea915d22d21bbc033923b08ba0f3ca6e867b2eb615041758383061a4c3c47989869e5f0b9c542915d1e82019c33d8f5f0f723cbc3afc6750ebd3cbe7a0867b00ce0b9c8ae8a851ebe53747974f5f99ee5d6c1754f2f950a0b9c3ea915d22d21bbc7a080670cf61ee41e7856d2eb63cba542d15d22d20b9c3778f410cf60ba43dc8a852c1e4e2c98783cf11e6263a542c2e700ce53747be95931e8219ec8ae82e90f72019c54287511ebe52449ab824507393d7e03384250ada0b9c3778f410cf6457417487b9079e45a49c4938b1f62394c7af8de71f692a167be856d2b260b9c3778f410cf6457417487b9079e45a49268f412716081c4918e53150a3eec7e38f53064642ba7bec2e700ce537417386ef00ce15b47be97430a8245747a0867b05d21ee46af839c9efb4574064867b1e820ba48b48e3d05ce1bbc3dc83cf249a1d4ca4984110a6e056c7d88e53040e4b0a479cfad17ea23cc0bc8f7c9bb341e473d90551fe2376491f542988ba521422c8281084650dc898541b8d561ae435b8e02a8135274ac982a50f713496a048d24a82f1f9c31c528781ba4a1a4c3c069130d4b0e88393432585020e023949d01060452a06c17f03023a5a9a1d10702f24a560c28e6c9fc33f847e0867d1fb53b5e1218280962f3b5c58b50d5a18e42cc86b8fdb1e32034c0a280089f8f0ca419290d49f773f547dd83211f8d420e94a8c049ac3576438b40678ac2019c1738d6111ea156a6b0c56d1ac2281c33d915d1de22514a0693429ac30b9c3779229079e15b433d915d1de250348418d60a81b161c29c53a99e3240b40d08fdaa00b122c5064fbf9e063efc0d0900499b7336c8185343a71649f2831c2a5230d39e684590eb02fa40c2735ce6b1cf2418a995c0ed007925164c8894513314c3e7d68bf5032a49f46f2867d1fc14c0e9548ff11f5e068c83952eb9d1a3acc33e8eaca5534aa4810819d1f314aa60cc932a8bd3266c98189a10bd2447a7c2cf851eb5019e033856105cd249623e89249f0b3e1433e8f7e9d9f065c788406780ce1bbc76781610afe0c2429b930f0ab53b3e03386ef1d9d413e0a18eb1209e3c7a911c23506121c5a89ec21b243544c688e8eefa19619f48914ecf9c620f3a47eceef11fa065c0ca8ece9faf09ecb6f4fb1a5c63b64773819b1f31019e033857f0b0a161c2b38fb1271631327d8d11d282a4ea2033c56d00cd3bc620a84c680cf45747a0867b2262150c033855b05d60ba433a92ea9c9f393c0ca8fb11e56397491f8fd6856b1af417e871680cf3d0433d84bd0f7245749c5806701920ad406247b98cf6166c2cc925b2a31019e377915d226214e42ad80670cf612f43dc8ee1931e3b267788ed91dc11ee6377915d226214e42ad80670cf612f47ba4067940e4e2c033942d019203143f382b58cea0ad495440678f6e) (ReplayFast.packedGroup 6 0x89c961879e81830ba437980a10ede1c4c11681e9044e082c21980c10a8a38f462c92c30599030637980a10e1a1dbc06082cb81160c32060ce3d0142089c219871309d6030496182ca818313ac05084331c7a123c3898c59044e13ec77f822d0bfe082c29786fd083203043f785aa8feb108496b448f9e9639ec7f892251f5d0b367638fb11c7a46f4004848f05991e7e11681e9044e082c037841925521e7cb0a802501860314157897a8f3f3bfc6f28c591c9e3764814902509221e7a3f7caa50932397a3c1c1790fdd17a618680850bd1016e37980a10e1a016c17484530ef316dc27b91e08ecb3ec44cc899309223b8202dc4ff0142016c38682e9089a16dc37984d123c1016e05084190bf215a43b2860708661c34389852f0de619ec27585e90032016c9548fb1026610942b58639056e19e23b2c6f30edd016e165805b003117a6186808b22150c36089817706b65c6a02dd04f008217e47ba830d1c962b1402d81c309222a7a165cc591c7a26644c98491210a3dfc75682cb1fb511d61aa83a0818338f496190b901824f3c76b93ec803342147a5905b1cf63fc447b87710f060062166cfb108e9028633d82cd0142463223ace391d122a143bc42cd89fe0b34a2c82e901421d9416695e9016209f4a1884fd079e14443fa88f308ea472c2f4476589fe0ba416694590fea13f428883cf0ec91fd62a28fa68ecb155c23ac5450ad223cc8ef42cd85d24bac05095e922d238f42a288088597493c91840a188ea507417486f30142156c26886cd0569028627f84750142516497540a188ea13ec7ab8fe105d257e437992231f0a13ac86b80a1218e3b048628f05001615149b2400b910a002c3c740a1a1ae11d427d8f570de6488c7c28fe102820104afc8433006213ac4c38bf5223e446423180a10eca0b2c16687f52ec92fd686b82e90de6488c7c28141006219f410e911128a61dc4b0b854517e9261e4c38f1888eb13fc23a479f808a1e7a626d2710f5248c252dcf7b030a3aa223ac475125f1514174447585d21bcc911852f0a5a19ec2758a5b1f5a3ebc23a88f9989a4b8a23ac67b1f5a51a447c8e6f1fc63cf4442878b0f1e49c43be8805125e033471c90032496113422f847520962304826492fac2e10cc77884bd01d2117cae78ee891f33fc473d80d911f239ec7a5908d110a050410e878b0f1e49542f2927107fe41fcb0b892f20f1296e37992230cf644a452d9265032a066c6268ee6a4cb19ec7cc8197189a3b5252dc2e90de6488c33d852d225251a452d524f8f4e1ea43c492712bc204ba894c8f31f0a493c06e9128a49f3f842758fa72615296e52d898e90133eb42758fa717ea05ec7f081fd828604040fe812e8b9f173c44284951011489644292672c2d477e4ca89a31332264c8a3c6c924490ba671882e89e5f560cbac4c4d88f24c72174c4ff05d1281e6238d7f18492516268914687633cbc22e42e985d2477c1d881612d2644c21d8d1df05d20ec40e595e9223a2514a1897590ad2281a4a2d415189a25121d8d1df09a2451c21284fd08b208d41d851df85d2469633d918d8ad2493a815d0ff1fbe069c78f4fef856e18e27d3c4ff261d3e5e0ad89229ef3311c6bf8ad2931b26844d2898d0026262a375c3f50dd52f0e0a48bc290df0e244374f2987ee477a2e7c0d70b9d016e37e805a901f190440748678116219a2d7c04b0b5d027e0c2809e9da30504a4a4d1981d64a0a65dc1111f4d297e0a48f28884708b48c643c988460f2219bc6b3079d080e11082028077105401d4335866a0cda266c03109991ebe31f8a5e8edf0584a2a45bd8cb616f2375c0db0f5d109e78f908b032e40c2174ce3105d20bf48d242e99c621bcc1e782e887c705ec68c42e985d2530c1f186f309ee13fc2b4942d0dd61dbca18911d00de1edc3dc84270e1a0ec23b7d3b507621c3489846eba28e3ec43db911c89f34aa47cb43b18d7a044c7d342e98ad20ba441883e308ba4ed4379852d285240ac35d83b106310f8e11a86f30a5e14b433d871709f203bca889265088a519c85c83e308be38c488690b7219600d4107949d206a11cc7bc44f98cf615a425e86f30a5e4a5c4188cbb0cf64c7429684c500ba1bac219876f278613e476846eb87061344212964d1fde1a6a1f5c6eb07d60e345ed5035abae40d290dc5690979409e297886a9da338e484597591da13de68138f8321b6432c78f91171ef24432247c48f2435409e022803f1e293de60a580d30f3d3a9e1c095c889cb1cbc36484e499775a6c22d49079ef232ec8134809a4ce241a3b7ce392062422c7c18f1f21b63ac4b0b876f101132ee0bf8ea69167311c4598cbaa63f2bec88e531d81d2492a985c8850f121e9c94552d3a0aa3bdc0698008a3570c8c1908fb8950b3e7454281be9f2f31647a5905b210a3ebc8398f9720fe00c410d80e106460fd48d547799dee1de473d504788321c1c29d503781b64c7a81ac75f22dd3cbe98e84111e5e456a643d037206a085c82345e38bc6321a962d42d2b2657c4ae484212f912efe31e976886270c4c5df8316a107108422a4afb95f6420a94ad67519054a1e3af96d09dcb52ac3414e3f9d7e38fc0bf8ee49917422c758817b2061321e6458c86a50754eca46523f883253cc30640a5814a38928ded3a9144543561c1827d0631288e51190d4a20f))) (q (ReplayFast.packedGroup 6 0x357c27c448f953e239c24745ab87222f62294c953091e308227cc30d0599123e334848f0d1d12662218692891f3a6477643e18cca17ec34843b1867e01e21a9cc31181e0efc32285970e4a196c2448c17112a0d4c2ec823b2a0a2d621a9cc0f0e4a30c459480a104722b1c62a430d97b6254c379836f070631a44818c550e6222748ab84d1129e2e9cbb18f4d16b10b36379800f059a1b3416192e52e360c341a98569174212f46228aab1812306c1cb87a0861b0b3436692e50586003c174cbd513ce31145558c090722063c1c08b22859b1bcc00782c309a2357c1b78c2b18c22f545d086c90e510b0e0078c62857f4ce49e642aba7e61cc459042a98c862f120fec6e32f49074e3218b2081c7008cbdb40a180721b3c9518303269d0066300966f1dd9003e00780a129da00642cc859b0cf60304b4a8d971b41006600c80a100020ee400793010cf6038c67b88552475070600083b91c1a367c7108d1b1b0a579c6b440e38b32166c33d8e2301c60704b4a40e39c4600041dc86b10b32166c355867b0a5a14bc0e892272662241448f40a39a16340467e8d0503a6341a050c5690ad602840518019001e038c13d83b1263d038e05180a1001e19ec41880e28143028c27e83cf001e243c27f801909d6155c2a285431fae028412a837f259607f471b82a912461edc5e08f7f1d5a1e5481642a9854e0e8a050c67b05ca4d9c14481a712461edc0504269a5ae570a0e8c0471f51028e2b480a28383338424a85e28147003c26881c104f653b400c84eb09fe13f427d83cf0146156c7d240a384f609dc12a82c506de10cc21297432596151432781fd1f62028c0e88ac519e907f6154918683a3391c71b8e0f091e40e473485ab0c7a31dc3b088a510d21a0410c85291fed0706007867b0706038c3798d5e81c7183caf492350a7d028e7d88e37091e39a42d580e30eda07041868d2101460fd42488e551cba002c72041a785360a9c31c40f78de614bc01d40198cf6003c20a85691e0d003e17480190d62003ca8c8415034e19eca34941d09fe151407b41a7a446562a07bc00d09d61f9c6c38da11ad606540fe40c18b32166c33d8f272d29003e00c86b90cf65404a869335083201e407b8019018256a433d969b0d56166c91f950108324cd471484ff03a2003c26380b10ad22bec6be8d15058605ec6cc4133a67e269a060c67b00321064a8093352a1a01e435c80c101ef57bc49b40c185d2156c007c0192d3619ec355859b247e13fc37e84192a024cd485c8e2909d607442b484c5247637b46e48d871ad650b415f800e814b4a3414682911df902867bf8f4f22923f6a00cc1cb0031016e02d80a10346069476a40a19dce069c7cc405b9e223f540d09020803324bc33d80a108320ba400c946900b6562cb49815b01063ec4060867b0142016c20c969300e6185437c82e90032562c0ad80831f625c4422980a50e6a1de2052c05b00320ba4af4867b01421064b4980730c2a112ca34958b02b6020c58b8167027e144427d856923be40d47ba85c705990066050841905d2016cac5867b2d2601cc0b3815b0c2a04cc1348019018249f40528495140d029693e80a5188e35fc63740a5892215a45ff40198cf61064b4980730c2a16e40ad8167027e57a4ac584330fea006422b943f1c8e029407b92a8814b38f42758f7909f20aac02080a51782392c248849909f6086c1f08a5a84d313ac7d88f7904d203062b480c084d33ec471e813f0cf610cc24780a526862f04134849121e62a7a099c05b234903de22380f70266032415b93b681ef47dc07b897a8b5739a43bb87891fb204bc44281011e7513e67e090071d1a3d6c2e790c689ef0fa4486925887bf0eac1f983de861b40a47bd96171d510b2e83c877f20fd0aae06e8f2b1f323974626961681c71e9c3d4878924e2038cb22924f1da9038e72a88851cb9029671e80a5091e06fc3d387a90f1249c40718f2b249e3952071c8851f3223dc72e405b85d21514050870d0a5e21ac02d86f30cf61dbc90d856901822bec93e40c18f6e3dd44c740a59c7a3f6c84281fd2059016e174854509fe0ba437980a10ede1c4c62c867b08320294a34852f0182005471c805b11f2379475a8ed90f063e7202dc67b014a028420c852f00b6030430880e3098a01741749469002a38e4379870d0ede113422187130a2213dc27d83b70aae110c8ef97c72586171ca0b83590d360e0a07bc2ab1ca5038e8fb84a721710306052867b0ad2517a052c0a10e1a14bc3798419018217a427f805b014219ec20c80c10c221bcc386876f0e2614bc37e80a51bca3ec427d80e309f25f1c2b4856b01ee175ca4986712c2a009406540a58182028420c852f0596038c58b82e90896114c379870d0ede1c4c62c805b0cf6184426897c70ad213ec3b283b71eea0294166c00903d245ea052c04b014a42e20f4c1e91b6d0b2e17486f30ede14442ab84eb086638f4247856920722a945509147153d03de1a980f7074d030627f80a10de61c343b780c1059a020c7d882ca859b021418642cb81821bcc050876f0e2631641138083162e002451184fb1b6e263c8bd81e982f23e648068ee720463ffa060c2e9018207a42a28fb083d3030437980a10e1a1dbc02d82cb1c7a089c11687130a5e49f427d81e91e96416c73d8ff1208a40f48f38be883d3) (q (ReplayFast.packedGroup 6 0xbd43b747958c7a19044d847838cee4792310c62112c11dfe07794308ef301c4678476f97422fec580476d8eda03740688f008edb41440698ef28ecb26941c989cc8e9726241cc89b28d3719ac73041d38c96074a2f1c5e30d362a6a351c6c127b11a6e1cc8b448bc70e445c5452f988230941df8c04890b38c424244a7894e308c28e8c3a8a53147466a44858e7a121217ac2f517a9129e28c85131859121624284a70a5230cc6258c4523ba22b43ab90eb1892123c311935f188114a62538bcf189227841ba90ea894f12148df85e31bc615c423b847121d6121c29496b1094e59248458eb1031214bc4f64529a37e59fc49e9121222e4f7429445e3a1d6422c4b185e3036e4df22f1d121211615d4297452999f23f7c2768aa2890b14a424285e3091e378c0b98aa518662e6c09e8fca8bc7178c24246918c86539231dc65f0d92539230ac2490af91216294848518962f3c552839107424372308c64929a914a687591bf0c22378c2b88529094a12a425696bd0c2a422c8908eb10312277c28c89e88c2b378c2a682f307621c7418a948303b237121d8c3410761184629490eb0c1318245938b1306ee2f62304c9cf134e0dcc4f545ff86820cfc25844b79dda1c52258c4b7096201e22f4c0752e1d14a629485e3a40a15c22ebc2191d49173e59f94af16ad14be4ee89eb13be1b248a686e5268d14a62b8842b0cd24aecbb185291bcd14b62898b3c8a534c441d18f1f211643fc1f59299156113e610e921889d30414bd044db894a4644b7d863104de1a4a247cc49163e0ddc4f040198c120062242cbcf2f9e3122198c0130662333a1ffca7114d20cc453543db8c5e1a4a1c5c669094a0e2c7b6433d98be27543f589c6861b29fc5688a90859b513434942c38c5a5afc34641fd81d20f6a0e8c66b2f5a1a3a07bc0f7033a066c78740f79fa6067c76940b382c25d82050c419082a1a52032c00107fe0fcc70c403d801e14b4379852f00ca00f4059856910620074093801b00ba56a48b79169009200042cc85570a8a028407b87e703fa233208cd09d117103de4b28973077e2552059c03d1062019401e81cb2b52000431686b90b32167c355852f0de614b40078557014203dc389860b10ae02cc0e883192872560c84e977515a503de34780f70d1902ce31686b90b32167c355852f0de614b42ec87130c16215c0e883190b3250e4ac18569213a0cf2050c0010b32028465b8ce3077e320201ec065000216642cd836f0166046401e897712ca25cc4ba86c90c860efc3958955113a3fe4896895f0cb615ac47681ad22c2242201ec03d05850afe84e8aa4823301940e58485245213fc08c801b003a05dc1ab80471d6e239a08cc52d0a5e02cc24280651a120c342b4856b035a0dbc28882cd0232173c15f448580ca072c01e83e18092011c2a2834ba13a239a01ec55b00ca02cc29695270a5e1bcc31986ab059a53c401e42cd8c5a1a3c3498d3329490b0e718806483fb18b435b86b90b321aac5dd85d90c16074484e8e0311d623bc60b88e883a3074400a86928167003c6228065001e02860e593c11b41019637981fd0d9a0f3cb8d830300ca07f436682cd25ca02cc4188fd7121e14bc379852d03a215acb8d83cf0586003c050915b05fa0bdc1a587170d0e1a2c94083a12f42248c54b8ab909d247f489541fd8ad607f4296852f01660b0c166838306de0b6413b82e1120200e44bb891512f2218c4b9438bacb61212166c2c305990ba61ac86bc858707f42b580b305860ba4418890f0a5e1bcc29686cd03a25c6c97285690142409c17e82f7074249b42ec86872f42248c19ecaa1153a2a7c60b8aa685d30b0c059852f0a5a0dbc174838305b20cf21a9c2db05ba01e219ec27705c200e44a6891511fe218c49a430d85c20e0a174c30d05850b8616f82e100f10b0e00786f301660b0c36694ed2e36318c9e08bd515560ba499383910aae41ba17ac38b17410b0e0078c2b06de003c63086c905862f543948ba0859b003c62240b38ad602cc61286f309a2357c1668569016614bc1b783a105ea2a845e589dd1822423c5a541fd8de613446af411995422f2c617888b13b902ce26886f31abe02cc37982cd07c21b342b4971b05da41c41b78119154a27846218bcf03fa305208ccc4b01671bcc2688d5f0a5e0b341f083a105ea0d4c05983eb02310bd6838866b0d1e1a4c30580152f59046616683e106a60e8405981cb20e2003c37986cd2e360f3c26886fd09d60bd4813834b23c20bf410481b718b2321c82b90411e863e8c19e8119064a57dc09840b38de61b34b8d82ed20e24b94297836f091e2a745488aa909124a743718597083e197c8fc874b116222b405992fd2272296426d925314d90d4e37984d11abe0b341f0852d0a5e1bcc36692e520e20dbc29489ed18ba2ac45ed81b706a632b462a863b16b10f861f08aa51892312c26886f306de13e46af8bce89f30e4489b816f13c10f8627c84d1059a1bcc1b78511057e0f842b48d5f0b9f173c9e688a5113a229c40c912d0d461d6c5e492bf178d173e5ec8c1f181a12242bb86a3108d0f8627c82cd057e13443798f6d1abe0dbc28883e1279a227445386a30eb615e40db89ce87c30dbc5ec8c1f207227ac1c18cad29922d5a15fc36f155e4f3444e912d0a220afc916848707c22aa227cc6f309a2) (ReplayFast.packedGroup 6 0x2efc5764611988e3ae455c8aeb15da19843084eb991d629ca75aceb51d723b7c7d04ee39dc6415a4aac955205d3b8e19290408fbb008c00d8021048e1f72770c6672dc603bca944edb8a864b2a76cd0af1f8e3f5276bc8610c1a02b42db80252df93b2e4b38eca9dab3714005d317001534a60e59090958f15143d047d5958e1f546948f4a98df259c6374ecb9b8a4222529ca7b14a629f4bce8a789d8f41cc7b9817920413b067c6819b1db539bea1895f105823adc7374eb9833a06647c64eb5a0ba3f240ca900e9d67114425e4eaf88a2542270ac3f307fa3852756cc5f15ae2c049a88afe9d533c247e481a1201d3a960ed85fc9d2b1a4c749c6950cca184a744d02b1b0935a62e5860c94bf3dd46b48a5e9c833b9c0bd8e409cdf46fc7bc4e6d820a1e72734c00f00cd1086759908d02f640ca1c5d74f084245c41c54d739ca62fca533d21d1579295e52b8a6714aa004c5314d419a8236340bc8d729cc311dc3f54aef95de317c5d08b0100262a6272fd2370501002e83e8f4b1dee3ebc992800b20fd25b64b682629cbb00c401a8f769cab1bcc36688f5007a1c62194c32921491fbe7f88faf210a345408087ee9ca7394cb988ff09ca705f40c48e6c9c9f416c806817b1d25392e12293568e3f1c7c82d4e47ace238a23eac7d503023fc2714c8e31c333e4473d818b1e9538364a9817b12a934a60be8f3a8fdf3ebc77b87ef1efa34a26eccf83206206048754d259a4a36326e2c5751f0240ba165cff105963bda6dfd10125a646f42ba8f1d21923f7450890b49b6f0294860909f05263c126cbd097217e097474e45fd840217f41044d859fbe42dc86d90cb14223c7a6becf9902f639726b4c3f707fa442262cd02f02f63aba004cb1718b23cc40048f749ac7488486e4d339f0e46ac7e2471b844a1c6a490c0ef124134a606a8cfe899f0ae426795c88edb1fd40dd876c9a13086c6844a5f87f60fd4882497994be25e2690d0a118bd338674a8ce1202925b636d896c9a3710041fa911292f33c8c4bc81471e4934261078f52935b26b46844d159a2a42041fe90749a2b10041fd907697874f148d682b882972f0c8ea814a9a0f341c83047f582a21fd20a5d0590296053c7a3452787ee0ff4881449b8802126c92e85269a17417480781791ec5256e6108c1b183e256c6084d099e92417a683cf67202534168d08f9e99eb56446c84cf18aea476a4d6c9ad02fa061c79b49ad9fd606047a2497592ea26b2293c4010a4d02660768099292133860bf8f6899ab11149434ccf9c0e05748d38692996f5bd48d34cb585ce1212656d22d18ad2d463748b50993b471430e922e977719942fb94c50da62eec207914a993312448af482d8cca20b24afc51312bd324685996892161321e28c900a99031b6c36088fa98df40bc7c0908889cb132c2724c558cc214d2628c2c9169531362988e1e88b312cc22c4b2d92ba4fd49ef8b2c984f0aac6134c418ce21742611c64917fd30161648b4c84cb1904164823704c92fee41486c497eb08ec1c7942a97e7419474b817b202d2fa611a8be897d73ac4875818b1f052fa61d887188c8f191c3264bcb8cd60b64a8286930bb2121c6df4b8d971a47ba312cce90f924fd21a7c38f069d13ce3678714864f132c1ec86e9114a228c91e88352e16224c31283270bb24bb4279487583de5b5a3f2c3750c7a473c3f288ad0eae21d25e3c6c90d8e2faa365c66f2db101463658050978b1bc4338833b8c7e0cea5c5c3d90b792d162ec85bc8fa3132c3e84b3f8d921b1c65a4449816245bc3f594910892022422a4b278496358a58ac16726d9220e37682ef11052c4e6948d9c95a755dc6c84ad18cd60b643494ac79ed641940bc901683d349e4622400983d20022562d27320a90d3e1a791b0952f1d5c63b4a85a3fa45021a7d13b069d1e863d090ea94e303b413c954a94b700fc3cb4a1181a64f6a4e9d1af2651271e317868c936308d418b89af8d6a1c5a4d6cafb1889261e4c3855093335e24a6a4989a562500205ed0ff1fbe436c86580bd2061261e31784252dc525fe648851d193923e67ee9089205e43f486c832311f125e652f8f231e8d25de108821b213d25d657d8b7492e708d44bf41a5834a3d0a4b2c001077248ea4b0ce130aa121c66288c4f10e2317a4afcc990a323242484c07500da131247bc90927f9069675c81a51e59068e47b8fed20da068c7d543ff87fe29e24aad1331fe1254e73d85751d5924be0ec92fa91df23bc497906c929b103c1d7492f91de3fb40d28ef28d1311bc344965a924f17ec9f6425fa1d6097c865491f87222f1a48ac1a70745205607a868b1029243e38787090d7924367f88ef7034a41ca0acc159294124264848199032a3f3a484d01b033a3e4a480c197032a3b2a47ccfdd124e3aba47bcfd11f2923be477901d032e3c32477c199033e3b8a476c1050059237646e88ed06ee0dd458a48ed966a0dc45f948eb81ee3bd4ba848e98e3a1c6436794be91bb28cc4e989ac9173144c513486390c6286a3fac1470fe9225628e88638a322842404c1e50fd703bc3f5968a8feb054c7cf47ef806a00cc81d476d8eda414477990591f564f6c82147eba6ae51323dbd1211fbe13b488b437393aa29241b989ae8f4f422c0c48eb08f43422c0c38f828ecb26cc46e87648f3f1b9437389c28edf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13a628082d30fea393c1aa83a5051215f427489531c1a3bdc81e932520f61e5a274d45f2d8e18e4159874c82db3ec4981976d036e57241d287f51cf6416c81e907f056e0ac4017821707ee1d647be816c8597141427590912b9238242298fb11eea13a406f82ca8a0f14342838d5e8843108437f8aac89cb02f41c182f3072a0dbc11a87bb022e560cb3387cf12ce422481c8a590c962a842728aa28f9f281c253976c82db25540db927d02da3ebc98b892d19fd1eee05985430ae202f41c18395212257247048f750cda3bf417386c305ca3cc40f48ecb1b8a0e94486466d8ab602ce05e8383072a0dbca0a8c8b08ee02cc4a244778cda5052059c9b501650e563e7856b046a0e542a28736872b11dcac18235060a1f3c8cd80bd06de0e0c9cc835d2872151403687bb25de3adc7bc90ff237e24242f491830c9e0e523f2d1bf15490e562be8a53072a098a3e7c4772bde151450384a722411eee05e838308ee57bc5038aeb237d1db687c857521f9190681f8ba088ef151411a87370c821db405e823507060bccbac95c9226a5924b688f0100de3b1486581e908ee46fa320c2350e6e1db405e838306ba5d64ae491352c925b4486587bb06de39648df8c47163e07a46258c49188a19048e4867713311eee1798235151e466c741476d817a4e64bab854b2f025d623acc0e9220d1d367d8876c8167560cae489451cc23ec455c91bf0166420a38dc6870c7119b621c8c8a8c2311e425e4329a4fa1004bb643239f760c8c194452799f23612274cf750a0a466c76a4499893218e223bd19b0581110e200852685a7316484442cd9eea25546e28f4b0eb234542669088848f2a2475c88f8848718c42744207829e3152096c95f12fd038e53f886f152102f60e5812d04f609d405e82070702038c2a1856b0c721d443a6866d12e6090a103c12d04f609d405e80e306f6081c736949d2b063ec411a856b0ada091c55291bf124224243a695ea840f08d4a0a8cbb05a6044c3a6918881c70b3477040bd8396038c05e8381025a09d41bd836f040e0c142a082352b06527435e8fb10db211dc2b4844288ef2a3c2b897190f9d081e0718381025a0dec1b7949d040e15a41d08ec71dce110e5588a9f155a1894557420781c604b413a837b0ae25c641d184f71d8d038e2a280bd839604b413d837b01c60c2410380bc848f0cdc1608986817b560c1d080bc840f038c096837b1cd9038e0968381282a021413d90cb04ea0dec1b7823501c605dca4e8cbb021615348c490d5040e0e8457682472f8e15a433c93bf0e365b3a123c57108ee46fc7378b1508a9081ebb1866507465b4c75b80a507fd04b60e58207088604b411a8611060a150435e874d1db5081e0e58443025a0dec1c082350c220c1418887bb0a825df435e917729f61d3c10382438a8a4c0c5558aad155e2a945548c871545081e33382072ec618e412182470bfa3a644918e87158918463088443839604b41bd82352eb20c14645810505a75e842a58942840f041433397a0825b072c09682d304da081c1c0837b06de1f94184830510ce560c221855b2b06393c2a1891508ae4c0c0598ab911f238347d789671d5a41cc84283230ad212445414443846a2a2c221844d122a18e49bc930308ee5a442b884212f8e2bba545d46d097a5c64a2848678a8a04b23f2c12d0c231514848412d83960b4c13b837b19165d64184886719160954797854d122a04b2169c1cb0702081c1698ef306f6424418283110502090430847cfab061482308d091046a150435e95830db214861d1930315562ac45488a6d155e0e3c3f242d38a8a072cbac831106f6219c18482551e5e0e84096ceb70259081e16985211a5256041bd82d305b214847798d290612393c182826d05be08d41d185410a86560c35e8a8f25964c0c27e86f90d0e23e410384210dfe0c8454545218a8a072c169826d05b20e041bd836f2eb2219c1828520825b436c84d8fdf211643fc0a1812c8a43072cbac8105046a0e8c5478f2f0a9a5e8475b919b0c210b4e786867b06f609540e58c8b158a424418483110a86393c1408e5f2b065d8c12d92b3048e105c1d18e992b164c0c2808e3911f22a944708aad05a61fd429087ce9e1b072c1bd85452eb20c4408282810c625e82784cda11bfa061c6a94f0780020ee4b5e96d1274d360631692910d2525de4bb8d809d970b9c7654ee7921a067c0cc8ee680133ec40044f018cce1fac3df86929dfb19a43df8f6c928b25142b842cd8cce0b3277ad6d10efe0914a264e83a37e281a1cac39514fd3966a2d82c1001e3adc55546298c522ba255ccab9188d2efe68e8da102f6361a546cfb515551db65628e4f177e1db49694321951a0c8c1908e591f1205ec7cd4a8d951a0c94741904102f63fea779c1cb19153ba631c897b21a13b7e0e58fb09d732a2c28c8a869d33032c49f8e99018531560a281531f552a3e8ff8570951b3e8c72d817b1f1d29565348a8f151a315452a47bd8f7a4022743c0a514d911b6334863908da1a4a5dfcd7d1c8228447ff817b1d0d21c62cc859b0c1a21c4719418baab6340c6c8818b1a792bae23684772ea92b9e81c81b714da2ab45548aa725e229fa539c7a721d51846a7791bf24c6184252ed50b1b391e5e10b87968c53311c5398aeb14ba18a45734aed988e3adc55ccae915d6) (ReplayFast.packedGroup 6 0xee42b0808502c61ac431686330d5617a429985310b0a4cac7b2869300de1ee41d0876f1c0917a6358862d0b32166c35587150b261c6420b8b730efe186c982457d82c615f41f1857f0bd1060eac88cf51a06060c6b645e98fce1aac358871906160c2447a84d319e915f60b185450adf2974293c6b10d5657bc23ed5750e31058e2c392d90d561ac438c81630b1211f2269c2850c1111f6316917f2d9a026634993348027004c05982350132560c4a88d64813302cc009958301321f54197c10b0f39026604c9583110d02662a295831905004e23e801309a602cc333832f013239e2197c0130cce1a4c009847d09a602cc333832f1cf1134e05986670a4e3bd41798667046a1a4cb3a8d1705be504c2694527810a199c0bb8e6d0a9a0bdc18d8d1710121a4a282c279299913a633597632e7502f600e805f024d004e00980b316e202f204cc0ed01325b8a05ec01308fa527405e432f81de1144b71401388fa004c04280b3065e50e40368e4b015a467c6d89182865f151419744cf814214f2197c0b30f41004e23e8085016608d42a281772e025274736801d05ee0cbc9c9822b196a5f1c94983a1002609e494a4013899e004a23ec0b31ae6151423e44e586e20ddc54d401391e223ac5348a6b14fa004c53c447d816629ca1cac905267e2c82059c1cb016621c41ca80b30d7211f4980958325824fe418c447d81660e5423e95a90c5a1ae42cc859f02da1a3c42b84e888fb0e5405986b908fa4c0427280ab00424c1c274d583063111f61ca80b309ca360423e44e5872a02cc27295830fcd139605983950a8a11f623e94712b062c4a23ed58314b90e56059839510e111b62a287e6889709ec704416d8c5a05b4347442180c601845884395872a02cc358862d254e11b4225868d2a5a08c4a9084212b52546c6598545213a3de2210c0b30c5a1a34161807104620e54210847704f644d41c193f705c511de00083b90c662d0a225c0b3089602cc2368b730d620e54953842108ee11f41bd8e0888fb02cc3588395254e11dc1ab8bbe88ef0e0ca82839c87c70f8c6ce446d81661ac41ca92a70c5a1a3c3498345082e490c116846d06fa18b431a839d057a5d5cb30446d884211b42b68eae88db02cc31a828127322efa210ce3101650e560598421072a0c240c2cda11aa605e40c28d87226a34721f1c3e31b050e56059842126021ae418c86b10c5a1adc1ca868d058654b4206850f0ae2470420e95f11b7a2efa1cac0b3084226041b78395089756a4a8d8e090a8a2efa210c0b30c5a0dbc3478693068a532c921822d072a56a41be951b2146382499f439592da06b42cc859b1ad637b46e4832517462e7c5d28b9d0d821964348416da9961a4a059c1cb016502f61d08923061902ce1ca816d017a3a9c0599583212102ce0b680bd1d4e0df40598395046a424464583052cce0b4c2b5854312ce4bd498142078cce081a05ec16d2eae02f2166caad0be62a8205ec0b30ad60e5405e82cd015e02c4010806d02723ec405882c1087231ba166c395046a424418295832cce3ec44b382d2848f4084839817b1d4105b60598395017a08d41c182f327d205b4ac182470ade1bdcbbe919b0a8257ac03a806d0192335c7bc8c8b237e3c04a33424782da560c05980bd07060e5416695c91916091c2a093030e9e357a190c66705664d6c77442cd82da560c18880b3072a02f41c182f327d208d41668fb1048e3c0417283210a82382422991770b6e18343148ae71f5a2aaa190c0bd01660e0c179839527d23c04172816d2b063ec41848321280249343b58e88864302f4059816d0e9e1d441e787eb0fc90b360b69583061202cc1ca80bd07060bcc9f48fb1048e02bc7eb80b100460944037820106da149c3a785411abd091e0b69583061202cc1ca80bd07060bcc9f482351916393c2a096671abe45dc3a79401048e1dac190416d816615ac0598395017a0e0c17993e9046a0b340b68951027604f418c806d004245d484842cdab9242420b6d0911f623c041728a8d1e6102ce059975702d90b2e98181d1864229fa0b6c16d01660df41ca80bd046a0b2c18483052b06599c28284390ad25f1c16983a111664c0c52b81d1059a254c533809b0be62ad2166d2ab0c2207f4344866b26f50746ac1930308720b4c0e889531c1a026c9928ab283a3560c98184391c9e0b4c2f484bd024e009c0e88f13084107460e882090e990b2e05982cb06fa0e5405e90912b9238240578fd701625cec280802500462c5c798807100de57a41e688b3277e46bc68482cc856711f415942cb872a02f423b416d81660e5405e82350ae25d5c0b689732b06254435a8319212202bc7eb80b12e760094011808708da01c4037866f2d8a07c20b6c0bd072a02ccbab847705ce15c41be816d08720b4c4b38fb1260625ec15783a2856719a423c8207acb61a4a0b6d0912b9238247d88f751d963de2059c395017a08d41c182f301661394275919b0a0a19b42838a0705960c241888541242205b427495c91c12114c8809479040e0acca00863104961dac04c8ae712ee1fba159d101040e112c1aa83a52922069c1598dbe89d302f41ca80b3046a0e0c17984e5233614143368507140e0b2c18483110a8205b435e86d92422393c2a185690afa0d541d28fef09d115f61c1836f2802092c3b5832114a9)) (q (ReplayFast.packedGroup 6 0x17645b98233260a48e42598e2d11ae4a9446788c7118a1ba41ec841f0b7902ee077815f017a02ea3ddc8d3119a0efc46247b99c2a000200dc6b10d56006c38c47b1800200d43b1928524e236646b6962b1a051e5e6c88d771ab6065400083b91b2237c468695431aed00761b5860880370074aba801a841b36241068d8a8d2336d41068dc88037006c47a801d0d2218d435c836b06160a1400083b90c66115c00b85610c120e846f889bf1bdd1d666c881511bed1a4600e815f0d621aac38a809923c6007435886ab0e2a1ffc18581fb04aa560c006856f0c5336d42f78dc88bd3154cab140998c5a03b404c4119a156263a00ec573003a04622dfcdf71bf635c46a2401da5b218b42cc859b0b7e51c42f48d170d26007498245e980361ae418d45bf8dfa15cc6d080010b7e38aa2bec5e91b4a08546d3456fae3e15ba293c6292e0a366a15fc045007e34ba0fdc00107f60ff470e4123ab2e4aba00dc6b10d561c64184801a800f0fec0034119800238ac1fe80170dfa00047158e231aa6001c68e401b8d561ac438c834102461c541198593002e18b400d855d0a8a536c0fd95071d9a04620fdc6b10d561c542cc859b003a489a08cc1192835048e35586b10e321c5400b862d0b32166c349930507e24c6c6778309060e1ffc00083b91c56509c7118ddd1aa6053407086910245020e00083b9284e4cfc4d5404f835e267a00ed31b07e2005c37e8001077238aca138e1b1aa645e46b54017809e005c15f85270eb2149c15f8083002e007420e95ef03f5149e00b82bf02c2020c20a801d08db00f429b42bf81060afc0c586ff2ce237e46ce81871a9d0afe00b801d0106105401e82bf07ba297407786b9162644bc18c42bf88da007420e8083802e0074293803d010657bcac182bf0d621aac38b866d0ad615f2293c0170d621aac15f87170106149c1848759abde060a293c08329f61ac435582bf0e2e0c2c316868d0b36167400b92d102c2007431a86b90cda0c24293812722ba0dac01091730afa1d4c033856d176242749be8d2d159115f631a86b906d60e849818f5e8107005c00e8083007a3c22041c57d0d621aac15f8717002e007400083b90c66020c042854522ba3d92041c62d0d1a1bfc6a58855261a020c9988f410eb1020ea6d80828eb3215431686350b36167ca16820529b60af484e879714ee4f0469242bf857e005c389801d00020ee4319875908ae1ec472a803d0ab6149c99b47b1802e0afc0b08419003a14da3cbc59b19a62dec6528ae919a2339a3acc01702c21064389801d0d6218b435c85990b361aac05e8537265600f434983150e9b08b492d42bf8afa005c38986b90b32167c15f44f1845a0c5200bc04f0d621aac38c80172aea13c49bb46e1a6be309a278c01709e20c240c144f1802e13c418481fb83f63672344c8dd1bf913c600b815f0d621aac38a86890cda13c2344c45101de55a405d466d8d560c2439c44f1aa421ac435587150466005c185815f0dfa18d435c9583017a0c24093836b004203e434480ed23164664a5283f10e9a4274ab59302802f013c00b42bf926e0c6415f8316809f00740e540178cda013c52e8b1328e213c43bf80ef24d21e8400083b90b321ac435587150b361c6498286e1046618b43ac875310ba0d0400b4759803a15c2336c04f14ba2c4c7838001077202143198f650d6218b435587152a524cd2027c01d009e11b420ed2912b52382215fc27d03e1013e2a29521009e0074000859929ba14ba027c7e72a421aac35887190e2a00742ad82bf0ad615a4a1686ff0fce548435586b10e32006c027866c857f1f9c00e841d0ada536ca1682be883b166c2ce9613003a15c48e0841d0106540409d462982a605446c745e99b4a372a008c7b10ff200422b7cd9b028e35521f1c0430082355a0b1c6b90b32167c42b8318803b058c00e85e90afe15bc1f145e98bd2149c314466f9b8608346d746298d561ac438c86290bd300740b1857d88da297200ec01d00020ee42f4866f0afe1614af793a70af919be2f485270d561ac438c85e90c53007431a86b906120daa2f4c5e90afe38c22f4c1630bd218a42c08635003a1ae41b586ab0d621c642b9801b009f350435586b10e32166438a859b0c5a18d435c836b00361a4c982931b19de0fc499a86fd0b3e5b9418395c922de53f402780210d224c1c000803512f201644218d6b1c563ca470d401b8c5a02ac07688550036541c1d845e982c615142f4457dadca10e200ec6ab1c621ac42bf87190e2a08cc2c0801d0afa058c2b986fd0c5a19bc05e958302be049c1858309004203e447a868901da5ef48c584b707e21d3484e956b2d563ad40d690ab1b2605f46bc474da6fa37dc6ad8bdd1be51a2631686350d264cd48b9466f803a15f40b186ff0cde03b413d8689070519be00e81630dfe1ac43558e310afe1c542c0857d0c5a1a4c33793350d111bfe56995771ada060469e4689acaa56a4058466f8d1219ba348c215041e368a344c6b10d5638c42bf87150c5a1604349950d2a0200742be81630c660e0c790813b0aca158ca16866c8cdf38c42bf801d0afa058caf885610cdb1ac435587150c5a166c1d097ad09ee364c6bc81791a8d18a6358862d0b32166c35587150b261c6420b823316e603bc982861b2ad24664589401d8afa15143ce801d0002) (q (ReplayFast.packedGroup 6 0x7143d88de1042e36aa0e0c03b002e060c2b780bb035a18d435c836b0ae61e5c04c89810036098413f401b802a18b4346801b2a2e0702130c0150b32166c306860312ca3f9413087651292276213fd09d270106b631a86b906d615cc3cb830b09a5026600a862d0c6a16642cd86930506183404c40bb8c6a005c35c836b0076060c00a86b10d6e1aac70181ad0ac2157c8319303131900ee05d9583007501566d08e2b1b6a372400181510bdd00ee05d9503002e1ae42cc859f0076459c18a80170176540c00a862d00aa1a34aa78da11bfa05f46c34055802e02eca81803b01da057c2cc859f22ce15bc006863503f600542cd860d23c6095444d8628807718d435c836b002a18b42cc859b0d260154306830b2a3209fcae4909d0076545c1b98dfa807700542cd85990c1a298457884e5007502ee00b80bb0d7251c437f85990b3e058c0d64285802a083631696b2838b0a1410681c50f5a201c250866e850b000401a8059250a208c2508d98835b0054000862d0b32166c349860d2a2e54647138d5109be286205dc0170176169407c86b90b32167c0b1801500020ee431685990b361a4c3069519035a509c115c0150b32166c66041ad802a166c2cc862d0d2618346fd8e271b3e38841bc8d508177005c31a86b90dfe0dac08a86b90b32167c05d8163a2ce0c6a05dc0150c5a16642cd869302c618342df80a7013354641b940178a8a005400b809901760c24293930103f6560c4c081ad058601c403a822a84c31ac4316856720c61d4a115c3e3001a15cc093855f0042031484e8001006a36845df8688835b026405d80150b36166430693012b0626046d981c1177e545a05dc30900a902664b280150c5a166c2ce855f0a8a15741f787e702c60074b5989650fce058c98081fb002a00041dc85990b365afc306807101320b649a080c91c6e509c34880ba82c7005431685990b361a4c30682a0802f005400b830900aa09ec07691e300ea01cc16182ea80ab005431685990b361a4c30695192a6a317a00bc0170c5a1ae402a930104f60264a7188550631026600a96bf00ea55940b140558866048c0fd8573002a00041dc862d0b32166c349860d2a32317ca9a830716d6015404c804312fa4d246e34099802a166c2cc862d0d261834a8c85bd000200d402c88230942388a00bc0150c5a16642cd8fd72be21a4c2b085450aba18340d6951918be54d400b94db2139005e2cc859b15f22bfc4a58af0802b08ac00a801700020ee404c85830b124e9c32c422b813208ac2c4801484570afc11580150b1a072a115c6ab0d621c6435886ab0e2a00545c0807122fd02660e58014807700046d485a31bf5006e00d821f042636e200dcdeb0422371a00ac09900761ae418b8015008e012400d95ef0695005600a86b10d5600ec38b801b083233dc04c86b9062e0c540b089828077006c01d830b0e26005c00083b90b320e52041c285045500ee71880150b32167c04c86b90636459c2cd94fd0d56006c117871302ce005c00083b90d6218cc04194f108ae00ec4b582608107026435587390106156a130c59b175e235a115c0010b3237f47198d1d04c236d200ac099003600041dc86b90fca08ac9d3845b082a03bc00a8317062a0584b3b40158fca00041dc822b274e116c077801b082a18b431a85990b36059c3898b6b0d1e0cfc1d88941126a24ec00a92d50bb6553447f422b81321b1c31a87e50456114414186b10d7216642cf86ab0e2e215c18a46c7813218d43f2822b08a20a0c00d87130d8d08ae04c801b0d7208ac18a86b10c5a16642cd86ab0d261d3438b422b8fca259400d80170b36167c0b3871328ba0cfca8c94fd0eb208ac0548a3f12d62eba3acc01700020ee42cc8905146d0a86a8c82a08d8f08ac12e46898d2258c232cc0010b321eea328c65929510e5648289e28133026471842bf802e00041dc93a70f9d0a860008599143228dc1df89fa8133006c04c803d8a5600f204cc09900360c240b086b10d5615fc29b84190e2d026635886ab01321c5c2ec80170d7216642cf82a110ae278cad48d3913d50a8604c87b284bb18d41408001077216641ca40bb9b42354c6c380fd19350266041859b0b3a006c01e92d10e260c1c00b8001077216645b58baf120a28d2041c57f0037006c9bb401d857e0a846e0401b8106057ca1c808300362dac18586b10d561c545b9801701320c2405d8739050a18d435c801c8177000401a8df71aee1d646868da91b9a36ec1fe825d0086374204cc0bb25b1006e0419575002e006c04c95210ca218d435c836b0d561ce4041830b050a19b600083b90c66115c4fa88dd1be1194618480828133020c00d95210d621aac38a80990bb20c2c0af80170c6a1ae42cc859b0cda28cc51688d1145e1b1c25b8a310ca20c241b590490c6a09fc34447e5802e1f3a041c0831c6117fe0018001006a0ee467787b90ec645143c08cc319fa51f468040bd8006363406c8d0281071aac2ff87392b52006c05e841d002e1ac435583070e2a2dcc04147cf80021664aa245ff8036156c05e80170d6218b431a85990b36167c355871524d22dcc98294fd0bfe372446b92d5117622f2115c0010772167c11596848b7b000c6cc80e11b1902f6a90801b002e00041dc94271425006e9bb801b0682121c00b86b10b32166c355871524d2) (ReplayFast.packedGroup 6 0x357c17996e5126e02c4057806d10c2008409a85c90b960d0c00440078016001a0e2c98f072e26f20b6cacd09162afa003c5450ae615842ae855f02da221c37e81c5041a1bf41308963074242ac75090fd21f243c40038f7284ff1e7c3a142618a8a2dc2106cf6b21d2419480b955121c106b6329865f141105b60b681ac83df1abc6eb41ad86de15142ec9091046a1c6435a86d90de20c640a58383074207bc0d693a30275052e2a2804f2dca1e5465582610e8608340a589dc84c329445078a2b148a273450f83270e5d05b6000854102d906b68489303035907162ec81c50bf20982135c3a5280109863ea81ac84bb2fe43e08bee845708ac4ff41c19582070456e41ad835a2642005c543001508ae50e814b149108364f789f3210e27e20a5c63f116222b443487570cfe4c848024133916222b4408875727be2bfc4d18acd23ae2992005d5f10bb215142b0855d0abe04cc005814b0bf207140fdc1631f6107163ea818a82c704ecb92813c82971514af885d90faa06b409189dd13d61b243248a47147a377c510400b800215842ae855f026615042a295f10dfa15cc7eb81630016181c2fc86cf0c0a16dc0c883ed04fa0c0c058890f00da21ac724814b1c1e2c5c7d892d312ee00248de96310926267a0e0caf70f822c1a0c1cad50e622b6a005c0011fae15042a295f100161bc42e285c7030606b44b98fb0835b26544cd89a3133e1f8c4c94183800225cc0c1418580021c3c4a84183800205b4004400babe2140458b85d927464c64056802500420fbc09c8fb10016060c0c2818b932e26744c990871349061672e8a5f1e62070c38f4183800205b617e890e82c700043af973a826715042a281330faa27620a2d6692dca0e845e14133800257c47eb81450c0e17e436786050b6e0fb413e8303016202bcb9d890f00da008c01091af026a04ca0a2c001028a1bc411a86bd05fa1c620a2c0011fae57c498c80b1015a5b8c011867906f6463c2d382b8826700247d8899082470e1477341158fb217f2060c66117e902f60bc872c81771474afd40b9ad1a34fa051c2991d4900560a280148133155cba1408388822532032c26b125d01561798cd8809b1bb427a404b81a202e200ec0330bad006e3748b0a802f4a5473c401584224bca008cc71257a31ca000ce310002017c00a805d2c4a0044000401587c20002008d2a5002a1084026804b0092166c7158d6b175e25bc70d400380221d8a000c01d0036000400b942300061ae47038316803b005c00d80012846000c35c8315297a56a400d85990b3e1ae400180170002508c04c83148003019400d80a3002a007400b921f000601540418001297a005490f80010b32167c8b380150b360304a9a8a4118be180c9d589b91b9207dc4e440a380ca01541424099a2ce11da041c01d0006006c00a86b90d560c2c04c4065802a000c00d86b90b32167c35585450306459c04c8314803b000c355873900061ae418b801b0006005c00e80650146347c02a800d0246156c2a2843316d6372404194bd04aa36842ff82131c65003607a800c8147005c20e40658036000c02a8285003b1ae42cc859f02c6062a001c0170396006c00b8015016601540018309017a487c9808001802a00041dc85992a6a241451c400d882a387a001c0170006005405985570f9d000e00d80bd08960154001854500020ee431a86b928024b0405d927a8007151402a801b2602005c00a80b3030a0b6474080bd08964d0416f82551a3e019400e8001006a000c40f813f02b6059c0068115014649dc3b140038246156c2198da1000617fc8a280a2817b005c00a80b3041a015600d8017002a531c03a91a70b36166400d80150d5602f439c94c700ea01c45b9952d0c1a005c31a86b92a4204cc2a2836b00aa478c0c1866c80ab54840fd80550306278202ac5990b3e459c16c93ab04aa0152099c0150a8a1bfc0e740bd80360054a63807516e654b400b80b3234e54844f0401b802e006c05e81ad026502f600d8017017a04ce3558738817b56a42cc80150b36183431686931c1200542cc80b32b52167c42b81328037006c05e80171c0e05b400d80bd002e00540e092092b150706316868f002a546462f953506165dc412e416d803602f400b80150c5a16642cd8ccf0c1902f605e80150c5a070400a862d0d7216642cd860d0d2605b42789242817b005c00d81c50cf60054059862d017a1a4c0b68311243e0d1468f857d1b821ee42938015000200d42cc859b13d627a44f289e326be37746d08e2b1bda229400195ab10b20b443ef92f10669071600a80b30b32166c30680bc8037006c00a862d03831a3c43841ad802a02cc05ec0150c5a1a3caa7401b802e00549ca862d0036005c00a862d0b32166c30686932486347c20e93870179006e347801a817b02f400a859b0b321834091862d0d26490c116820b068a19ec00080350f7237046ee933f2371005e2c08016830b00540c2954e802f15fc00b401b802a00041dc942700365a5205dc22f002a1ac435b86b90d564fe46598e02803700542cc859b197a08aa00bc5550b06006c00b95830aba1ae4a6d8316813308bca09401b8a8a006a01dd5650629006e2b7800d0076005c0fd8573002a00041dc86350d7216642cd859f03060dac3cb80bb013206b44c083e30036183433d81c110ae)))) (q (q (ReplayFast.packedGroup 6 0xe8485583908023000495182351a56010c0c1976304ba13dc0088395158100465ff80112f623cca0c1c18310a62a4c5408ab5158232a455b4183846a34ac1d083830c120e5448f83908087000437e82351a56064495182c32ec613dc12e804315620aac45687570e66060a155d2b723f2198453a425d92c60dd42e78bcd17a62f246e98b86808713dc6ca83a70c920e4412e871900861b644db82aa84bb0c24a6d800a80871bf438e85d904ba05bc80d8fe71ff640748048401036a010a1c8ceb52b06342a161d2a3058618241c842c387420e0c3048eb52b06058c44342ab8556227489691f91e663252155c72b0e621a745e397a5192509ae2af8545254608d4b728d2b16e20b0c54e96e506de08d4695826b04965cd41c282ab072b31b463e8c8f1752322463a914f262a1cc2161c36f25460b0c1c8caa1153e1b845538a59083e0dce45288110c990b0e1b792a304d6092cb9a838505860aae15586e10f923cca155cc11183247ec15542c3986230fc62e8ba718420aac26583d90cb604ac451804d003509ae00083a504d60b0c95989232dea21aa198c6311b625cd2193c0012dca35649ac43038ca6212463b404380860844808430180020c0448741fb83f635ca15cd18704d30004073826884f35b94172422ba6de3ada0d3cc77064e2274896921523ba1b9c543400784560ae40d3822b000e09e462f811718c615ac6308303114620a46159707187109e6ac181170a8a15742af8373035e0cc466682792ed90cc63a08c5f27360cc21b9cc5f15fe2b5c55d8adf06e64c82003c22b034e001c19e4373913a44b445188292e0e47bc561434b95c247bc565433dab0615142b0855d0abe0d2c1428ac1160a2b94567833d15b90d2eac1834b06e50de6764906311ed0dce1428b0315b62b8c0b6851522350d2e3299583050a09843a188ad0eae31dcbdf935f1ca61b042d48af2850b0a84987422b8456069c0038284845708ac5d08c61068b2aacb52830398564c84604422b800e069c1158285ab0615142b0871d06122dc44b183a11d6a2ac2115c007034e560c2ae87410a8a157c38e830916e20e849818285155d069e0d3822b0573279c2b0855f0aba0c0c15c8a4f1456280450f8a0f067b1454245911a85730a6432981c5239a22b43ab82b9149a287451491c713950cc636d8ba10ede0cc49de8be08457069c1158c5f0a8a15842ae855f00121f545808aff15920dbc312422b800e08aa011c0b12dbe01bc011422b8a8a08aa19ac6c913b9069e00381a6864f31dc44e912d23ba4f445cc4285850a22b43ab97bf0d922a82142ca9f23de2a8a0d3c5610aba157c0d38285009e267c52589fb149228644ea8a250d9219241c88dde850b00040d385450e3a08d44a88285060726544d189a513161b240e296c8850b0a14150cfb120c64c0a142d4db261d069e00085430a8a1c7411a8951034e0e84115876f00160b2a115c8f3041b1f547eb9090834f5b945b8814511e60024555414580020b9412581a72801002e9c78a84800f001c0a2800a83cb314458d418b980a2c72005c5d90ac215740c5800b05420a64115418b8316150c2af85610a8215140f2820c84f3337462f420d800208d46b983050d7a000436c958307064de430687792e2635a42e181272596008429080c52f0d079621c93790ef25c4c2f4418b8002157c2ae85610a821764099804f1abe002c36c822a829710e46b94133800215042a295830bb2357c17996e5087235cc184814b0266098a0a5d30306da0a141258fb505ca2b12099ce530db20e143a388ad0eae2cb437d85cb026649f40d78ba5041a3df40958d7c826704cc55f4145800e08c4ac1855d0bb215842af81ef028a08d438c86d90de215140a5818b03a30e84981414b8a8a2d9c1b7814a828b00042a285610abe150c11a82310e321bc40f781d11ae657c421c831504f207940a2867884630004384830e83a315142b08231046a0c2438c86f10612560c1d0838326064de49d19319024e17a40138e4f0b4e0742165cadf17422bfc56b97b3153108c6000855f0ac215042a2855d0dfa15cc6af96e50de21c2421c819128c208c2161d35b04d508c6b7286fd2b06393c6b982d302a60c4422182c304625b0430782e50a0238dc7d881270512009c2d38fb70ec221043bb881d262e359c72042c385a6110c72781530dfa38f412d82cb04965cd416182b11dfe46a2161ce3d05a6393c0a985011f620b0a165ce4f074a365416542df8002069a161ce7f1c9e0b4c562825b088621040e19316844f089c72440078aba001a15fd1d32e1908ae329855f0e8622b4115875705735efc36486c114350a8662f89fb149228644478a2485331b6c6624023abe202bc05882b90046274a142cc5f15be2bfc56b888f1575098636d86e515c1083663d848b193d07eeb7285c080134244af881fa800f001c0044135955a145455140098bb215cc2a285610abe002400581ad026a098408c874904560e8419e902120e643c47b990fd0c7a1a8caa84135801606b41b7813502320e0c3a49379115a08ac3ab941f0e5d04d600081ad0a82013c6af86d90e8622b454b822a8017293c5288a2b1402223c50f40098002150c2a085450faa42447eb95f11e6200241c1827d0ebe4de411a8ed72e26170c2e3867129420e84052892307fd002600090912be2) (q (ReplayFast.packedGroup 6 0x52720d3c00122c9060e00094a282df0004a3b416d800251320b1c0011cc90516000919a826700048ca40e38002356205ac0010c71013e00086bc809b18f4a5a40078aa6001a005c54b002100261c497b2800f15842ae80070012002c02689ed05320ee42af80b501c62b4408c83830c12013c8748a29149a145450e40e3853202d43a580e31452293450e8a0d0d8a4ee48d840e38532038c36086a327ce0f8432488af17f627ca071c2990e4627f44eb8a271342282c4dc8649083e46c411d80b711622244382971d046a07cc51c85d5148102d60d680b50e8501360038009001627b4b0383b90abe04640718929009a28a450e89a3141a0514521404dac0e0ee408c80e31252277c4f289db13ba0f646d691f9115e01344de40e3835a1d2405ac8b1115a20443ab80b501c627fc5068d311491038e07194a6816b27c450c8d311405002e2ae800b016a00242af81331452293450e8a0d1346132c28a865f07c504ce2af829907fe277205ac00913d9002e004855d0016157c2a280b5026627aa0a2d1b1115e20d48a789ca826707143cf96e5009f0e5402740b58a8a28ac50f8a51134a283c05a83310325002e00380090015038e31e864913f5013e19a93ba801715741dc85450abe013c071813313fe28a40058a0c8267069c1b78b7081c7013c50f8a511402283c6988811114a4c82005c00b23b902be318868c801315840044043abe20e42005d1b51a610026004800b026602bc56880e30aba157c2a1937d1562097402140e38016001c0048545026602bc568937d07460514568890301c652fc5428d0b1fae1a520a2d4bb07a652fc0148d5d024d02be2ae855f26fa0e845588145015e49ac0b690f8828b0bd41654133801602c62a296e4815f069c142400b8a8a001c0058383016202bc44340b18706052a005c545001202c400585450266001a005c5450012002c9be83830faa10e45f9400b8a8a0024003800b016315742af816f1561002e2a0855f0a8602c400096070dfa15ccac1843916e2357c18486f10e3a064420994bf079a181c0a28025005200ac10281271dfe01b409f80c514460b4c7278ac525a610040e14009801207442a2855d0abe150c135818315a20e8c1f58a8502c6002a0c1c0010c120e0c71484e9030509aeac1826b15a20e8c49195f105864d6c8c3898884d718241c1826a81634244057c0af01620094bbc41d18012001c2ae854503a25b9411a85430a82151419882ab05d20f4c01280af21210ba600094c52efe18e437d82e91c510aae0008d5f0df653141e983d500524ab20e8c545000e0024099c33103265dda004c133000e00241dc855d0abe31846068c69187a307c32985ab1a6246d45da4133800e00241dc81af0abe30346348c1f0ca634c4406912d0555002609981d10aba151400441d18a8a560c0e841338266001a142c345174104ce2ae85450abe06bc142800902660cf2142c1af0a8a157414280090772045c6008c0f18061b2427393b923b90a160d7855f0a8a157400486fd2b060a141508fb124fa3794194976d260652fc11885f92be2125c24587f5070a0644727891d12b649fa0fac39729d100460008674800f15842ae801103ea001a1ffc9d926424d2c4ed41f593da15142af81f513d50f8e21689ca83eb07d436d86c107c20f8c990935f275e27dc9bc89a887c7228c44e8835225a33a45028993099614548448d49205d0f864f88a032f321f2497441f593d24a8ca0f89dd0d9207140fa8c97138507d60e286c91bbd02d651e8a0111b6273405a94e7148902d609583bf0b2a107c32486c90996196c1ec914f003620dc41981f510b2204440c8d37104e4264717843d016a139c9b9861f0bbe05348db43a793d2273cb7b89bc872b192c32489a8869f07143a3434ba2c2272a008c55d00210aae8b08ba485534d646d8831e80872c0c56c97b1069500460038011008504d609a8aa084c329641bb8aae83f717644474043800215142af854300862ac40b79763155a09741b781fb26f9097612e83a3072a2b8c2f1979b15b5097600091950c9e0f84557416f82de0dbc0fd8d0e82df09840b78aaf0c4a2a7a0b7cb0314c62b2c56c864b0c75010e00083a700865d8c12e816f06de0b0c154416f87d64de40b786db05562da48e688b1183e2d5c6068bd90e0a314a155c3e10c321a8a0b7c2ab17fa2e1466f8cb102de0d3a155cc1d0cbe0aaa12ec96326f2319c63486c104ba1924395889d22ae2d6421f8bda80870e0c304804318ce30c461f8bdb0a2a5e9a1f0d4d50c4a308a155cb551876302c616839905562ed21d3c001241a0e94b9a935b1246560c00443958c4a2b0c5378e9f15290aae3e48732841b480c75b40118aba000400392a3002208342a2855f0a860aacbb194e719da0e545838acd27022afc57a8a9b14f6178c3228744872b0fac1d182a92be24d6c8c382c305020c4454242a987460aa41c8c16312450b0eaf8935b230e0a0a155c55f0a8a4a8c15583830c12010c63442ab95b62c1c5668abf15ea299454d841f0cbe191a154c3a307d6248ca7d8a8484d70e8475a420d800e0044000855f0a82151411a82f316e209ac184890f041a1a52135cd2b155e31a461e8c2f174a3cfc62d8c1f099621fc9d64011800e15142af854304d6004212ecc8917c631d41548b5e83070e8c1f583908087) (ReplayFast.packedGroup 6 0x185633382e888cf197c05b84668c1f443ca3087148c1b2b44a8282d305b241c416b84171035181e2c185ce8b8f114c68c45c5829e03744e2459f923e303a1f1c66507c5166e3b690728a0741cc767902089b7072c009440d811a1082170c0e52afd09ae4ba88f683e70d141d241c385ca000a0dcc03d0b3d06ae1be8b7082934da4a0286f70385043e13585032715040e205857f28910316af4803d22b900762b983ab006a011410c805910161fcc9f5849509120074afe86fd09d60b9a019c1ad1ae5000e00184db20a9000e0d580c5219205240d882e102d6040c0dc817d158a45ec0d690bd2b661404188830903c6008484990bb00e20fc42088419015a45bc0198217218643342198255000503160dc81b1219603142a28ac4818b432c28880c505c2043c803917b02fa560c85e8fc10166171c8638cf109d613b486285110b8a00a42cd8543081a11fcaee849700da07ca2e2c54306121c7423f93d7092d11fe2e2847f28c1171e05484170b370c2438e45818e1658622a9c305009d14163c087a9251511b6236853e83fb11e40fe44e3807a14fa26dc2e10395126e10f85e487a3042c9b442e1a1960b842bf90c885c30b848658511040d0ece01283b31ec90b862c190ca856308d412e425b88e24cf20dcc98f018b432c06281b10a8a3792062c1b1018a560c86585451e61031606281aba00e043e2a290ca8207037c06b80d1218e3a34a958f04818b2364081850b218a143427580c5032e066478290c1260e096c0d581971e0a43241fb8045022e432c08781b90aea0ac450b410fa1920fdc86580fd022e0524add810f05631f1408690c684b742ec1058977043e096c0eb8205056243342e39322821f037c018972a821b11e42c0840f03f9040e09e80c591b243240a481b10052008407c810302163cc4803819703323c1486082e1018a120c23c8481218e43142ba8045021a536c09d8f5b219201d403680c305620abc4bb95cd1a761f12086d0c90802117c0818f5b01f200a4275850d0ac656ec0e18d7f0f8a311c24d86cf176d03160859007032e3c140d881031e623d6c087810d01f2008401488d921920314038806d01d2431c2ba8401027613ac28695bb21961f1410383d103f2281a170c0cd01be031423c90c68293050c0a48fc10357560c7ad40a9aaf63824a34859b1d5d018e07d944b0e05018605990e6803f5b3434a40198aba154c25994e708f6006426d8d42803312cc00c8593003e18042128c0700c2348c12c40618966158400c842500c2539c2c9801f2c962b4405480630ba902a634384e280c7186c32784b329ce007c00c859300c2592c56897af02d615840d681b1074a018c4788b590f4a2d32031cba7172a2cdc5dc81aa8033018400f860b0c0212cc2998713084a301c2a98d23003215440c180a92bde32ec6bd4061803e18042a98700800f001c2c9401fa7e212cc4e3855308b21a34335801f007303b4282401f89664fc434689c70aa61164076801f046a018401c845500c645fca5c4063815609ec01296832d1d018638a8c4d0e2d007e9f884b3138e154c22c845500c6007c030968107a1018602f806100c629c201cd3f10966271c2a9845908aa164c299853105c2018400f958714e200e2170d3f10966154c2c985330a620b844e3845908aa03b46fa82292d020f4401294f68bff0e3c89f45fda58e0e5c1c48bda8ba300140eb91af0ba10c7633b8671063917be238961e8bd304ac97044579fd2115a035c99500d626822acc1c30279119e233881917cd0f5637983d48197081c2c9408fa6b6023c06543e3a65e47642ac861b0da60f8c38045978b2e1ba43e888928bc71b04a6f45dfa5660af22ebc2252d9d175654f8a6d14fe2aa45518dd31561173e2bf82068b9308d4b5742df85be1a4a01dd6f525f600ea2e1c1ef062d170656882d308de494a2dfc8ab14fd16f621c8718811f023c05a42078aaa081a2dbd4391ac916ae20e83a48b53391c3ea401b9482272450d8a271416196c0fb83d90996006a2d3c6e91715169651389fd14362e34505443f856e10fa2cfc6f3046a1c6417e83d48b3b03a4977409f813e20f2103c581000d000600082068567000415945078002141a2cdc0010fb9166600094808b1b000438d457d8002248224cc00109310e2e000838a8adf0004547432180020c82121c0010485004e00080128a4f0004baa452180021d7a0acc00102b111260008448856b000415a451d8002504227ac001121d13a6000897289cb000430a44db8002136a271c00118fd134e00087ea894300048ff4497800240d2249c001220d122e000892488ef000466a445b8002358222bc0012941112e0008e74888700045ef44418002138a21fc0011ce110f60008b4685470004151443980022542216c001127d1086000897a883b0004361441380025d020fec00103f90cde000833683c700040f143cf80020f3a1ffc0012dc50f8e00087be87c30004b2d43d580025c6a1cac00110d50e4600091f4868b0004906433d80025322049c00101250cc6000975a86530004726430f8002526a17ac0012e310ba6000918285a70004bb142cb80025ac2161c001061d0aae0009190853300046af42858002570a135c0012bc9044e000811284bb0004af541078002041a0f9c00128a9074600094ee83870004a4f41ad8002))) (q (ReplayFast.packedGroup 6 0x1d5c99089dc80a327a4060898f04fe0a2c0288a1d1192232c12b81f51381095e275912d0af615746124051818227ac4ed80c10516014415d86cf04fe14ac20f8e6304ad0aee4f587e313c5014615d89db0516030420f8e6306760d1c51d805114850d1e36487e3146a1b8c47d433b8516263c37e89db1cc618fc2d0833b26420afc452889d114e17644088819225a1d6cb2b92bf07720d1a19dc0c10576276c1458e630c7e2784521851d245a176445888112cae0ee492b42bb851609fc379898f0182276c731841f0caa119c4d9867106762294458932106950a2e14589ec84ff263c4ed828b0182107c73189ed08ce26cc13f837f145109fe73189db051627b420f865504fe22c4456881910d21d5c232804d26420f5c2ec8c41057510de14c83a086ff107c8f78e8f08ce22c45218bc51365095e379865506fe20644348465009a0f5c2ec825686ff2294458869685170304219828b0c0e156a15fc63f057e4c821a3cc4724ae28b2145ce63086619ec2b084bd223903064ed8e6301820d1c1bf89e30ac2278420f8655086e21344ee85f30aed030606089e90516276c26486071df210ea264c28b22c627844ed84c9142a14a451e44c98d42132450f8d1310e510ee4f1837f90a22772145c28b068f03044f4428b8182398c219867b051612f41a3800f223617cc4ee428b8c0e0a2a1a3c9e1112a0b9c88d428b81820a2c219867b0ac212f44f08e6905f3072c8df428ba89e0e9a060c6cd01821cda12bd247047f134421c850e8183030430389e08183276c20f86551cc603044f1823f13da10dc341423f8ae61b3439c8e6905f217642fc89e5234615ac4ef40c18ae61b344ed80c10e7239a417c85d9182e2772060c9db083e195473189ed04ae273c1bf8239047608fc060828b068e3d421bfc7230c7e18aa060c9ed083e18fc4e780c1047208fc341828b883e18fc408886908764d743f8862884af1c8c2ca841f0caa18fc341881110d22cac145843b0c520dfc12b89a685171b0c4d3841f0caa2064434869b051626ca361c63f0d8626f437391f30c7222c412b881122a51b0e69a8683916219fe8f989bc8c5718ac4ee427b84f64d5c42a96eb0cd61122236c1650b0e11b226cc4d900590c7e165831e80ab482c02a427f8ca609fa2bdcc81092a18fc329884710e622742bb857b0d0619fc990840502a2037410e93e48d7b163c10346b9870223d230dc4b300323a4c30d467986fa06bc39f46518c0e1534748451d8922194225bc67900ea12da249c51d09261a4a35bc6c10a324cea358c95917a11aae13a816c8c33281c30c88628d3f3f9c0c08f428d3b044c3ce462b8b2a0efc409862a8d3721a4408863f08761a0c04b82c5278d124e07484928d233c64a01813725fe49f2301c1b911e913ee49486f10bf608d4695871709f63d048ae834112d50ba69598675246d01e633582f3046a092c09982d90c065ab49aa807905d250b4027928f05791a2631880e902c5044674e90f71226365c78793e121dd011e02381108c4b011c31242a9808e0aa2006c047001919e60238be88ceb011c8f4466f808e2582336c0470d3512de02384b68763011c1d84485808e1212258c04709610d4e02383528cb3011c9c9464d808e2f92323c047103d19160238d268c27011c48d45d3808e3bb202ac04700a916a6023894e863f011c18f4527808e3aea26ac0471ced10a60238e568653011c19443e1808e38b21e5c0471c490f2602395c6876b011c70b438b808e384a1b4c0471c210c8602384d485d3011c1da4229808e38020e7c0471be907360238de8838f011c43c4129808e228208ac047039902960238de68147011c6f14079808e10a2016c047005901ae0238078807700ec7618ee2807734147d1401b8076199c035803b014612cc049965d0fa6109400d89de81470bcc051803b0cce01ac9fd803b0cce1a4c1bd87d3084a0d1405a852707c2071a051c2350879024e3e980b280d70d54174403b85e608d4035843d007501ae1798235087a011c3338f6d0d1e1a4c20b806b01464a9c9268369242e1acca30967f0126576c1e48be481470bcc11a8091012b1d3c0274093808e105c1798317062a08b4b0e84b10c264de43d1812503d600b4269809304a20252048c0470d3d01ae023806a8077011c01d806b8dde1a7c14c403b808e0bccba5866700d6523cb72836b022a5bd401d86372aca174c18a822905c612c4a78961d0d1901ae03580470cce38d2035c667242e0da495386b3249a1f4c179974b01224d64a7b94f505e60e2c023803b2dea0f2cab283ed062e0f24476401b8cce02d41a280a302664fec27583550a4e0c840e38321249a199c275861b1eda02cc0e581cf13660b9c035892311de04a428c801a80d7029403541c786aa0944b7a80ab2d9a04ecab289230b5212cc91981c68b535b3412996a1000e071e4b388f880bf16a43d0405d9c8a320c1ab88ea808f011c02f805d038d01261e78316808f19142a288e7008e012467c4645808e01247d888e68c77199c05a46398ca63b9231ad1dd195918ce3218c968987130c3a144c588be13122efc66b0bbd1836335860c8c5b1924ba994a68c531954a6845f78dde4f2217cc6ef27c5044608882f902ed174e2fb85d28c4b08d4712804e80a3176c028437586ea569ca58461f9a42070a30cc5f31171) (q (ReplayFast.packedGroup 6 0x1147e6819525ba2a9201ad065008a3f340208161019e049caf783cf21d600a40108d7309fa411c2bf81032bbe55ec17390ed1eae438437e810701a200d494f90ce819f033c06cc57f21d5033e4f090eb20ca03440b080451f9a050c02095ef0206405c8718195015214dc45b817b07e2106487090e521da00d400e90950616433c10f913d0692033caf390bd21be0c9474b8039053e429a054c4fd079d027e0da83ce813b4cf48b88755285e53e43654069a81a405a025c0a92819011646c804b008a01a474b80db198e4392022c0451d2e01a602580d921d5011604f90cf21d2054c0a780fd202e012c0ab804521c6142c034944729f600a407c8f6b2866439404e82a3086a43841a580dd2b29027601790cf21d2054cbb3834b2b5e0374b038f0b0ec610ccb394045829e405c017809f219e43a40a980fd008a0fdc04e92190f0a560cadf8f6a813b053c80b807f01fa027c867804b02ae086c10f958301ba42f4876809d076a43920a7c3d1009503f602595831ed6405c6ec940d01b303ac4c2409f80961104037917e813b4384bb388be8097027ca6d814f013e480c04f94fb20ca03f42b988d925ba43a487580d9013a405c0cb8f0b2a56069474b88c30095053e04e898e81fb236404e80d681bb433c10b81be813f4194068809d09d613fc285850d21d2438c0a8804507ee560c7b5803101ba433c07e8e97029e171485e90eb013e061c41f8766830f061cbb341bf84d2425204fcf6b21d20fdc219809f2ece113422390e50dd63c2c142842c813f054404f8522829f43a41fb804520ca05442b992dd21d6012c0d2814f1e1610cc226964521c25d9c3b887fb04e1012e83290e921d64b748678f6b02a2000c025821b12320434b3f87852ece50d480b414fa19e3dac01890e9102a03d48769785043e1da49f288452ece5d3490985a10cf617d207ec0dd219e560c7b5803109fe43a428590e307ee011483281510a1a13ac068809d029e15cc96e952b21d63c2c2289671202e03f40cb913d217a205487697852ba24a243bd97672832117c3ba414f9ed643a41fb84eb21d6053cbb38453030f23a41038a06829f56ec07e8545202d037627f809d20ca037496e9309202e263c0cb93071e160084b1740dd813a13fc06bc18721d5034606f80d701a2439474b952b1e150276ac18ac70fa901f6ac187d480d3100415d943321c9012e7859065219e000c02581970daa405c03490a7051e042c94090e9005e3c2c280821b20ca053c06e91eb24c201d403690e307ee0a2c1688a5b0ae64b7433d84c480d3042c94090e920ca000c03e8097005e086c06e91eb24c2438c6ba828b0ee215cc96e9645013a10cc12a8069127a189c8cb404b80fa025c001814f01ba06fc02587a905120a3c93890a7013a5104034437fa2c6156a06cc3fd080a0fdc15d90e121da438c226840708e217bc40a94210979033e0808041032a037c8dd4059828e13b487090ed07f200bc02080d9217a0dfc49c85b50fee1fcc40083df118216e42dd85e708be429c067805886ff010487690e109da051c06c90bd0a220fe401783d7075a200441d85252f0a17c43b080d706fe41921d6c0d9217a0fe401783df118216e42dd85dd0bc2117c85393e5019f56b40678f0a81b30fe401780d9043a1d8c3b093e50ff2200449c85dd07bd0dfe28881c70836508c2c790ea84d3433c108821b043e429c85e826921d90d2e02285012b5e438a1a3c0db019e439419dc1fd1e150c468328195131d0bae17b831485770fdc1fe90e3075a4382151d037286909c61d583f3078107660ec827110ad0a2e02283f70b8909fe13f859102ca138a13fc4150b223e2a134d43700520a8a12bc5871f15088e2c189e083675704a3a81b283b7163c70341b58a6e1bcc29f41b389da0f7a0cdc0ef00d506261d684732c3617340ed846b0169061e10389e082f71054a2141778446073209dd2c105d503de01f81cb027603dc7398e6d26b2591cb2440f7954a00fcac1813b01ee066c5cd812b18661bcc0bb81798a960a620bbc1051cda05dc0458e3a81ef2a9472d81ad0a8a03da09dc03f2b06072c09d8041154a27842a2907302f200bc475967f21ee57bc18490d3036a1bf487d84010622404410b909682f3025c63590dc827715147e9403f839600fa055c141006201041fb8cc8807f05ec50386fd154a27847f381b50366061cac18f35150a27440be8031035a342c76e803f02f2236402194db027604f4477842508a601cc03680270042406424b80ab09be0ff48d790011a12497a0c3c9e1154a3f9c0da86fd12463e3c0d68e67150a00bc0c4900f06121ef412b818707e207f40f188f70802068a12bc21706223fca0c3c041202105ee55281cb13c2061c542958302f641ca0d2d69f08f209a20bdc19502f6396a0c3c1cb154a06b40c389e1124605f40bc968d29b604ec09e8d0b00da00848ba8318830f560cabe892282f32a942b581f513c2072c5038257154a248c27f88ef0a1a27440bc81a504fe30942ad84df08a6419a0bccaa513c2061c0bc81971d79061e4f08aa5039627445038257124613fc477850d1e6a061c13fc6cd0b79061e612855b09be114c80c417d8d3e05f40c38f3484af072c4f08a850ad62a940facc4b072e2e6a060d39713cd014606089eb13b60a2c02881f50db619543a141f5915a) (ReplayFast.packedGroup 6 0x15cc0228fcd005e3dac07d814100ae018c83286d500be00d2031d6350039015e243801521d200bc7b5976709be43ac226837f1eb9012e00e8573002a012c871805700b3072c96e4057802a43a40228fcd0ae600bc23c942d03fa3a5c20784172ece0162025c01d0ae600540178f6b008a3f34240804b00ae018c83292dd2cfe03a420484bf21d6405c22681952ece4942031c01d090215cc0729639122e5e2cadb8e972806405c0468063081207f2031d0e500c60c7405a4063802a01147e6802f1ed605048709767086a0a8a02bc04b090215cc00a90e9008a3f340178f6b01f6050427585132b5e438408f87850ee61ff402b90e525ba58e4bc58e9700f6580202bc0e9081258ec25f83a908661afa025c015009601a496e401d802a43a401780451f9a027c02b84ed21c601c4031801d00d300bc7b59639122e01a2025c02f00be59fc2c48409009501c600a90e9008a3f3427690e309d610041fe809c80c7027c02b84eb002a011403f8f0b21d23f3427690e3010200bc7b581410062010403890cf00c6425405e81a1202e58cc5f5960d2c96345c2198273000611ec8c9821b267a497c8709785248a0ea4b5440bd805e3dac0228fcd0282015c0408f0b013e13ac00a807f00e2433c031909521d213b4871803100822a9430385891bb22fac075960d2c96345c139800308f6464c10d8a11267a497c85383b32dba05bcbc2407f805e011436a87a10b9e2a92038c0bd013d015e04f801521d201147e6802f1ed603ec0a0805700e2148c41e8781024101c603f809f00ae005487480451f9a00bc7b580fb21d601c448886070be501c602280bd00e21b5205ec02f1ed643ac2c197710a8a01a203fc09f00ae005487480451f9a00bc7b581410062010405e8767108201fc2f940bd802a43a40228fcd005e3dac0a080dd21c25d9c291883d0f02525a02bc01521d201147e6802f1ed603ec0a0805708020ff420283f721ca438487690e300be19d486780bd02621e443c587e10f023b4428f8338817b01147e683250312429a04fd0eb0446005406b409d819e4392040c01521d201147e684ed21c613ac01797670a2a01fc04e8c46802b036400a4075ac6643aa038c02f003b06b44714015808a3f3400a81cb20ca065405e4015810243940228fcd005e3dac00a807100ea01dc1f884110816106487190eb01be221427582e7013e4824040802f20ca036c87690e321c243940228fcd005e3dac0a080310082038485385d1212a086400e87aa81c300c402082131f85037e87690e5008a3f340178f6b028200c43c5878f0f02027c2f2849b043a433c85e9423023a036e2a287d4813f037cade9064802b020487280451f9a00bc7b580fb028200c4020809f02ca3e2c29f84eb0dfa04bc3c8878f0fc2036c8678015214e05dc00180e1043648641fa962921c5036e0228fcd005e3dac0a080310082071c389800321da038420184f8813f027c05ec103202d027e0409065005e3dac87280df0179020620a80810096405c0228fcd283a0c42025d017005e3dac0258dd8810300bc04f941d0101027ea59805e81034194068967f008a1b540228fcd005e3dac07d86d6806b141408f402f806a00bcb3c90e4805f027c01a80451f9a036c80b80f3019a03c407280eb00063c2c74b81a1005e03f487481470802042422f846321c64cf487080810f161e3c938877d0f0e572c1638e428103027c06d901701e6033401a80f10006039478580eb1d2e00bc07e90e90802042422f807108c6438c1f3802b008a3f340d0806f020207240838e4301020a2410090a6820f00d407980eb1d2e027c06d9017019a03c400180e51e1600bc07e90e90802042422f846321c64cf4870843500e20f9c1d480451f9a06843bd87fb0d7e041c2898aa4821301147e681a10202573c3bd878d2d0e570410e820f21c643b48c090a681fb00d40798071013e095a079d0eb1c1600d206dd69d0069027e01a969d006a041c04f90e30a1200d4054c15d0561027e0228fcd202e040404f90e1015243a41fe84eb006a05741eb83ab091a036c26e85f321d6054412e81c9122206cc36c86f30dee1e2c3c787f9100a230432d80f30786168455e87392afa4a5cac08b03160a094c14181d329c903ce01a848903b6439206dc09f21c20eac0228fcd020202a487483fd028e13ac01a815103924c4c0d9878b0f1e1e4c3fc880510861afc1e288c10a4a10cc2ee845f091243b487280f32dd9027e01a80db0b0e00d406d841102ba027a06dc035020e042407e8e97006a3094b3c90e921ca100406d410981fa3a5c01780451f9a43a40a384eb006a0574020969d202e04040a785730a36036c079840f00d60d1c10587610f1207240d0833a81b715cc0228fcd006a5a7480b8101005e43a40a384eb02ba010487280db291a00a401081090c4a1bcc0a881c90f1e4864105834301b9054601a80451f9a0684abf80e51e15053e01a969d202e01147e6814f03423c2c08382e10069053e01a8aa5020f160c87540fd806a171c87540cf84b6438201ac03500ff181c87540358206405c067803521d241940228fcd21d6278496e80fd1d2e01fc27584ed0c32438cb4486f1058608d438c407f832a050c03f8170819f033c081c54521d5033e01a90171ae643ac10380cf01fb4a4407cd6971c11033e83290eb040e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a4401a8aaf15421b2452c8d0f047235bc452889d1a6e455c3528561005d042633586011ee20424afa811d0d19014e5528099152202ec5508035155e1b24536805314b204446b785270aba3dc444e8ab109ee2a8cb748a9e80a702ec5508035155e1b24390887512d22aa42ec855d14fe2a8c17784cb00a504465558a6d01322a445508035155e1b240308a9d14b2343c6b788a50f8620e44c740bb86662a8204ccaa5046a0bcc04c8097154200d455786c90ac204a204cc3d50ac22a8c5508035155e1b2409040978aba2a8a01ac035027e2a9201ac5730396018454e8aa1131e239447080351562025c04c8aab017618fc24a8653155a1bcc2688569053210dc53f8a9f097a2a4437385fd23e6107c8358639098618846ff88b1037606f410e851b25fa21b416740998c06004a04bc035156215cc0e58061153a2a844c78aa30ae2144c8aa8aab0cd2004c35c8a592efe39f404d88310a8a29fc0d585fd07423a6c0f18a84806b15ac5508aa30a2615cc0308a9d0ada2a7c01a8489155612f4033911a80c3018404c8135154a053c5588aaf15421b242128097153e15a455184cb0a26044437284a5024e04bc5998835077213bcba783d7035a543a04bc135029e2ac455780611542117c2b884d1012e054465c8623154d054632f889d225a1d0c36c8298812f053c4c78ab10cbe2abc52c8261012e14d20a7c061026a2a94550856d153e053c557856b1546223400d8aaa829f018404cc557289d025e3738a7e80c304d45508a9100c2025c04c814f155e2a8c5558333154a2a8428985270ada2a9c54f8cb9114620d45a884fb1551053ea6e8332813315ac04bcaa1012e2abc3648ab115224e043948a7e812f155c418830c80c304d45528aa100c22ac40a78aa30dca2fc48ee8aaf116222bc3e1883522b20f5c21285570e7a0dbc8af84872b8a026452c8097258a09945368c992cfa2a7a0a7caa100c22ac4548823514fe0c342fe88ab07aa22b489c875717a22abc39c85570d4e0e04be94061954204d42b5814f00c2155cae24061829e2a94551851300ce2a4452c898f06e2263c2ab94dd00c1053e5528aa30a26019c55786c917a2228c4148bf7022e053c687898f03960e0c87385451a0d053e557888d153e18f4548830f14da263c1ba8a7e82830ddc4c74135826a158455841358aba050409a81478abe2a7a0a0c55d15461d045508aaf0d92050400c812882832abc3a08aa10d9215740888aa2826b2a8c55084cb2caa2ab409a814115561f2cbd58aa7115e1b4cbe64141acaa2ab499786d3154e0ef41f18aa8806b00d409fc5550a8d00d654f8aa1154a00d4558856b15464ccc553852722c602cc4c74035953e2a94244841f15421d042948571155a1bcc47a86cd105a00f401a823f15521c541eb86e3168904c6265888907b2144c40b412f914622bc9a2412995622abc0948aa5112e4d4c55581b10026263a094cab1155e1b940908aad0a2a2a9c3218b8926be178c54e88a3257220a45558ccb0d8904860888ab10dca13ac5578121155a049c55086c50772323454e813503f6132c27083b92765049e4128829225a228c9a2412189d618049518f71023e0ee499e8a9f0a2224a45508aa926e64ec45a8411f803e1c72088cab1155e225c55541078c0e394207ec39918c5039603785d681ab157cb2840cd80a2276205ec22f05ba041c094822880b3452c02c40ab8c0e004a025d7731ec23002023c01f0e3a1574a0285fb2ca6160c023801d07b6593c2a882270e4e59442ef804b11e22ce2023c01f0e3a180400c94bf0b0600741ed964f2ee50076303801c806f2a9c5578aa10f822a72017c5fd14fd00762ae801f0e3a50142fd96cd02ba089c0f783170c020c640ec858d006e3bfc13b80f100321a1c1ff813f0dfa064433d8831070656dc2a6973501fa15342b986511d5602f44838d1b01aa118c24f8211005e007200fc55f0c0e041c00f80190aba15cc08f806f097603c407580e50d2a06142fd804703ba13d42a58e5101f9011e07896e10d2a1c3c38491430bf651842ec92b307b6039407588310cf6177c09080ab019a152c39384f5076e1f4c17f8047050204440ba860907d20fac0e040cd9d5602f44838ea308c62d845ad83bf16c902ae0c280e501d603c406686fd11e21c9c74580ab005e3ff2090c18501ca03c406686fd131e26cc47887271f7e02ac7dc8efb03423ff2055c20f051e3c6c78a8ebf01563b4a08fd17f020d007e00f8107819612ec083401f82be08c419f83e1003d047625c80191bb60d4c299871c821357d40c980f5020f12e41d8410387160a62080cce12c1239e207eccdb131d03ee8368fa309da41a2079c6ef09e5039e1df83bb281d030617280c100050386064866902c5037e1db802c81bb135c1db40db8d5e26ba06cc235096d035e392888281a3062c61c40cf82fa342a04ec483013902f60228e3e813f162c35e409d81ce122a040c521270901fe6bd8601136101ee75b898e80eb0c8c76c407183de1abc35a86450e2d012e699804a80d34d5c2244063a04206047b940599af6049c01392fb05d501160d6804480af10fcb4f404ba15a34cc7e9832521a501167288dcf191500d6379803d0e3100be742817f1ea9007610882171ffa3fd414f82772ebd005600a807501a2419200ac015003a15cc02c804b003a) (ReplayFast.packedGroup 6 0x467c179836b019608d40058110800f020c01c82f3000a001c1b58631015e064c03282310629001e0418039017a4fec00282352bde001caba8b09022102f617982350de6013c1b4833708f900e605e80832bde00e205ec03901060bcc0848005046a0d9c1b58337079e046418a8065298a13f43a786fa8073001417980cb007246fc4f080bd2dca0dac735825129ed02f60028039237e032c4f082f3021229cc68b85c8812b0bcc11a83670a82025201cc08305e6042401c830b0b9100e617980390a8a0daa01cc00527f60bcc18a824b015e019401c85ad04a6032c2ad40838106199c179974b017a042418b80ff233e08d400540ff964e0d8c3e993be817b0bcc18d831702120014b7280bd06d5020e179831b062e042400280832dca0dac318824b017b0194b7a80bc81070bcc18d8317021200140419359233e5aecb7a863100ca02f60c983428107001404180bd019603fc092c5451d0503fe37983a505ba036205ec08305e608d40a2408385e60c5c084808301fe181cb0c80bd074904662c0804e81ff0d8c2b74083800a032c088400d84be269a002c00501060bcc90593fb01fe003425584bb0966162430380ad14e6276c4f489d913da277c4f586c12f6900360028083001a0bcc5b381118a8a072c24240b588de03a41a280e08107020c3a7808300360aa417986f50d66001407f919f274218dc088864d246e15842b696892dda0edc03784230b91020e11a82f300f30244027405991d600ba002c2f3046a10f402c82f302320dac002807903a25ab414181ed01de12c4a18407980b20bcc08c836b233e001407f862f0106359408280790749020ea8e834280b3001407f82f3016a016418a85c92aca08ccbb74059816a0bcc08c836b000a59fc8cf83a51b620bcc07f8235010624ac15e83b50212559402c40b58232467c6d880b48233092c1d28005023203fc1a185b727410466b2193a1000a47ac12586890231044617980f502122c9a002c2f3046a001419086f904960914036807301fe04449d0812528265bac91b961d05e608d419086370c9a142406e41258222001412586891aca05540ae81199d6e00ba088d363000b1184179836b00e603fc2e480050cd659fc15e854d03a10016179836b233e08d414f81d7000a508437c81f1022601e207fc0ff0682359409282f3062a04446ae80ff068235940928685064d04460398d5d0d0a18040f894f501c6523a07fc00d01fe0cfc305871c81ff0bcc11a83d507c20bcc11a811100d612a407f411185e608d425680ff8122013c3778570801b0bcc11a80ff062e0034088870b0e26013c91b854b06d5044617990a901ff0bcc11a8161023203fc08883e1028a49d2088c2f302c204640889237024308cc278411185e6058408c80ff082a048409381108243048423041278aca14fa090c2f3023a058408c80ff082a19ac125974b057a2d9c2ce84ab0a7d0476112822106290466084864681ff0f3c38380ff1b621a3a07fc2f326b2467cb5d83cf0e161c1c18a80ff246d04462c2853c821308bc42d40ff81ea533205dc6fd1eb102661c18014812f04644f6403380663ec2030c5d30d29014e0918502806b560ca0a402f9542018454e8035155e014c554802f0ada025a017c037005e00740308a9d15422a7c04c8527154e4ccc2b58aa28133014c5548035155e018454e8aa1012f2ac45eb932080a700dc017801d006a2abc0308a9d154224a4b0392a3154e0efc029862d153d014e017803700c224a4b0392a3154e17ec00e8aa1006a2abc54e83e50a5a2a8a01bc01d006a2abc0308a9d15422aac5e888a5102200dc2898aa300a62a9c44088de80a7014c0178aa1003a00dc2898aa30de6144436785f90e29014e0178aa1003a00dc2898aa30de6144401a8aaf15562f44452886900c22a7455489310bb213cc9734037954200d4557801d15562f44453875b00c22a7424a8576805f00742b98aa1006a2abc3648061153a0b34017933b153d00be2b68061153a00d45578aad15421b24558812919f6242a00ec035155e2a843648aa5003a014c0948096803b2a940a38aa5006e1574551805315621b940178aa700c22a8454e801d0cca1bc42fd882b0a22047a00ecaa50aba014c22f801d0ba9014e2b08aa4806f018454e8aa1005e2a9c01a8aaf155600dc3f18a9e806f00745368aab0cae018454e8aa1005e2a9c1df8aa5006a2abc36488e511c2159c558932112ae291c57e88a5114622742ec85eb0bda4b9c4088869105244b41f287af1546132c3728b3d09ce35348e7851703aa03fc1c782f0803b018454e8aa1005e2a9c1df8035155e1b2400e8a9f083e00dc5e58a59131e0dcc657403780c22a74550802f154e00d455787e31555007611a802f154e2a945508035155e1b240308a9d0ace2ac402982f3049600745558a4715fa4b9c0f086f103fe29fcb6483850651007655284ab15a2296401b82db05ba073c00e80ca806f00bc0308035155e1a542ec8141006d014e5528567156219dc548805301320b648d94099956200d45578061153a2a845559321113a44b42df405395222a8401a8aaf0d9202ea017caa5154200d455786c901322a44029802f153e159c2158ab10f0602ee52c88d514fd00be54880bb02122aac01a8aaf00c22a74550802f12d2176415f402f82122aac32a8061153a)) (q (ReplayFast.packedGroup 6 0x448203ac74f0dea1bbc37b86b52e964dac1b294f506ce480c1048075277e00540e593572aea001c70c80c08237006c37786b50d524fa41b380b3131e26cc095856d072602b47ea814900a5039e00d86ef0dee039c0e581a502961464844806702e9039e37781cb0026063a069c76b1f6502b60e792ff06d9026e05989e08037006c37b85611865006e37b86ef0d6a006c5a6974b0ae6034a00dc0ad0dee039c58e864b0dde30ec36086f5186e2e643548289046e020c08d836f25ee22943e1923d11524b242ec8c350b620784133801b1806026c4ef411b8dee039c0568b1d002a0ddc4ef40e78d6a0dec3a7936a81a702cc4ef40ad8dee05ea030c66b04822b442be92b48063018426740259ca2505407580ad004a57c42808dd9280e09f412a8fd7000640c47c18f1f213600c4069821503a2039c890814d099a1da4bb987b507a616840f340e7a82a3e0c6ec8e51280e09f484d8fd700060854af88f1f01a600c407580ad004a140412a9703221a074c20a80a10832447477791230b66168c65f8c850236039a0e9d41508da37620e8c3f1079a44341fe83fb223a09fc890419bacd20a1c5ae96990d1e105c0cd41cf84964d6a0b3c41902ce01aa046c253011a58ba02ac2f300a907260f983a0838f13643124091874210dc1bd8090838315242d441bfa6e205ea002c005171d06f6002848e8377001446e41b5800a43520d9c005280106c600293988357001496f41a5800a40e20d1c00519c906860028382833300145d24197800a2e0a0cac00516ad064e0028a4c83230014675418f800a27aa0c4c00518b5061e0028a50830b00145ec417f800a329a0bec00516f905ee0028c3c82ef00146344175800a31820b8c0050ab505be0028b3482db00145bf4115822a1fb4337836d085e10c417d802c82d339e434e8c8282c70014304414f800a31220a5c00518c904fe5e88131a62a4e42043d2b3010e2fb2022c04519ad03e6b3f96510b2503460028c2e818b011466d4099800a026204bc3a309ee091a041c2e501a101ce0db802e8077020c73c400b85fa07ba002c13f001600ec00286030ae100ee005856b0d9a1bbc22b91272eae04fc01780050076151c4f0809712ea12f40398c44812f002c09f803b0a8e15ac36686ef08ae449cbab802f0cce1f4c29385450926450c29788fc8077002c377856b0d9a5d5c00288310a8600ec416852727f618ec2a092cd0c1e450c027824d01ba0f2a01dd757001600bc01d9697012e279c6048b230cf2063c5ea4097827e0014bab84bd12ea002c418856b0d9a1bbc22b9127005e0334039c0670bee0b0c0a7400b827e281c0e59757005e001403982e7094e025c0db801312ea002a04bc13f019a276c4f489dd13be27644f393330dbe278c0988bbb13c901ce09f8a072eae00142b5809700e627b204bc13f01664f2a039c9db13d2277429489d88087283c52283d9145500ee9fd92a10ad60e1402186cd0dde449c3e994dd08ae1cdc2a2803a808704fc9e580b327f6263c90789ce807704fc00284bd04d600ba002c5470a8a15a407c8547000a15b42ab842b00e6025c0a5804300764e2c017813f018a072c0b18ef1124623dc20680c3083a17f42cf84951741058e09f8e7d05663e5c29b40438856151c2b680050e6a025c039813f0396263c08793028077151c2b680050e6a15a4039842b012e052c2ab802f036e04fc06281cb021e010c4918a8508f210340618421055a0acc18488f7007619020a5c13f154a07d409f803e80e704fc2b6842b012e01cc55281f5007d01ce0a58073005d052e215856d012e04fc0e580fba60600ba04bc5ab074101ce2a380050e6a03e41ca806d0aae15a409e8021015a009c039843903de1c74a7d813f039615b4848837d07020c641d0809703e2014c2cd86010c2103e6002813f039615b407c856905ce02cc4c7861906fa422481783a1033243f207cc5450a8d00162a385450ada06ac47a85470ad200142b68557027e0b9cac181cb01f2263c30c83a1034503e6b4b814a81731ad43858316800b23d4002813f0ad20b9a002c8f50009008ea12857c800b0014011813f0a8e072c07c8e28800b008c1898547027e15b42ab93bf2816131c00283a6804715a409f81cb00464b147148023027e151c0e5856d13c202e44c7854509022dc41d0809713be068c47b857501f5008e2a3813f039615b401183a502d213dc2a280cf0172058a0b4c56d074a151c2a293a0804704fc2a381cb0ada155c21597c90a8a008c0d583a08047008c714898f0172248a0b1c98f0a8a248a0afd3911379055e5e48b49070e2e520aac38705de08ec3ae87d7052e470c195832d01a6086c3e641539d6e4bfc981415183ca30aa0a7c54517824b14764414780a230020a0c69328f61af209ac66b05bd01be03b806f098104be9ff8ad10d2619a4aae4129889e20ba04cc609013103460688002824f18c410195ad050104969018168823305b43bf40ffab260a74a1682d901fd044604f8eb281ff0aac9ff40bd846a154a057c23505fa013a041c88708a226b2024c89f1721002e25e9080800f012400582f3000a001c959836b01960492024c0070142002c17980050d2a08d40248317126e5862024c161028a14ea005c005000e0bcc34a800b0e0e1c4c024400b801600e6179823507a9002e00280072566) (q (ReplayFast.packedGroup 6 0x6bc4a24103803a4f0400e85130af2212c41a9391174100760818c39021600740918c6302ea1b243728b3102ea192c3218b230c46313a091cba1020601ec5ea8103003a05d40048c388217158462241038aba3112079c6072eb1035e03a91f081a7181c051407785e60c52015c02b0ad61bbc3a986730fa6304c03b8067187101de01587d30ad630e4015856b0dde5eec5a6802b0ad61bbc3a986732f761f4c2b08c33092200bc03b80c7816e1a4203bc5610ea619cc48497bb005e4aac94b81530216014a015c0d30246040c37797bb249a365401581f7215e0e4c017402b824600ac1ec86ef0ea619cc5ca402b81a61bbcbdd924d1b2a01dc09180d7020615ac3a98673018e00ac858911503ee144c5d5402b8dde5eec081856b0ea619cc3e9802a818f12440ab85d90bb603cc5ce81f7192101de06986ef2f7649346ca812301ae040c2b587530ce61f4c0158c1b07b24454858851303ee2eca015d24d018e0fbc1f6802b00ee51441028db681a7034c01785610ad61bbc1c580670ea619cc31797bb0fa606bc2a892ff0a72067a069c02f0fa61bbc3a986730206048c2b58067249a443c069815f21e9048e06b86ef0ea619cc3e9924d0312315c60c888d1851035e2b586ef0ea619cc92680d7046a183a06bc561249a035c0818aa5024e048c87a41278ad6158492687d301ae339c03386ef0ea619cc65181032f762a9405b812321fa3c4427681371fa9048e1c98bbc81af040c2b586ef0ea619cc32797bb0fa649342b08123032205fc03383d901ae43d40b685d9112621948e2924910ee203c0b781270d021874234829302b1049e339828d052242c478b9593024d05b688c80f30bb6068a06bc56b0fa615840c880670dde1d4c33997bb249a031c1f783ed28c200ac06b871d2da6068c2ed829482b35ebc8584123820615ac37787530ce6193c31897bb0fa649342b0812321fe05642ec817d07b2445c06383ef221e3c7c015871d05265b4c85b4159a246518488b83d9194a18f40b6885f238a1d5c43b935f0e5e1a044078ca106de0b14a5b8b2e824715ac37787530ce65eec3e9924d0ac230940ac85d902fa0f640cb910f22ba43d42a28aa50a72032409141978dde51ba0bec5d9194a019c2ed80f31941056636481030dde1d4c33987d30ac2056465297bf114a48f40b6c8a91759056636487211126217c3ab935f0b2e5efc1768ce30a8207e2081c56b0dde1d4c33997bb249a15840d38067020605f45bc8b630c7a0564449885f0eae529c61241598bb2176c0798b76820715ac0d380670dde5eec926810302b2055c2ec85db01e605b44468b6c82b3065c4468b6e82af12442d38c9d1125040e37797bb020615ac0d380670ea619cc92682350c1e1c640ab815925f243d2081c6ef020506fe88b96892239069e37797bb0fa62d4a0c0d0dd1ede060480f4139910e01ea04ec09d0571042e08581390a8a24248df419f9d6e516c029415f98720f6460d4155846a036438b84150761053631b97c482931c4c00f413f849209340e341319dd6240476040e18532068206bc605078e495a066c587000d01ee03d89de800b0014066823505e603840e5813f053201d40fa8571007e10ac2d5400581ae0334002823505e603840e596e506de04c409fc0b30d66150422b804482630a6403a8b29186230fc5d3813127dd035e00280cd046a0bcc07081cb02ee01d402785590a820112002c0cd036e08d417980e101ae0012070c3d50165001600281bf01a1035e0db82f32dca08d406b8b0d113a44b49e8922d01c22e649a98b9681c308d4be38b9e81af2c6c9a89353164a0f5458e40cdadca0dbc066818f038a038432589dd01ae26f2070c9ab161e4f343e4884e81af1b24b5340cd831e0dbc4f096e5134e25744ee89ed114615ac41a815f13bd01ee0c78335031e01ec4f686e5019a26cc4e7887d115a1d5c06b8699273d035e06689b3139e01ec4f686e510fa22bc4ee84cb01ae26f2066c07b027e2784066814901c2046c4f440cd819a026433b842b034d04fe09f855f019b279c03d89ed031e273c4ed80cd23de22b43ab814d134e5e3c4ee414da3de22c491e918513ca421c44c814c827f046c1d3807b82aa01ec09f89e7023627a404c80e1831e0cf412089d909421adc4ed407b827e279c4c784eb0ac2072c0cf811b058203841ce807a833f263c09f89e70ac227844d98667023627a428c856d011e1cec4ed413f827e05562b089e0827f063c4c789bd027e27720a6d70913c505264f68163139e26f411e89a6823702640a4811b2599052612a89cf023626cc11d86fd0cf617fc4de89ed0dce480433088b1116a1f1c0aa854f03ee279208dc66b01320b6456882d300c241c42d782d72b6e5e1a089c01f0e260cfc298941d039a1a5202ac2352dca0dec089805481cf19ec30f40d3871a2f52060d08b26ea43fa04dd0bf033e3c0a03dc20d00a501d62b0801a8093181c815401b80922a9402486ef0e9e026c37a804918862e6c00d86f70d6a5d2c1b2939d01a62d3a024c07500361bbc02485191745012603a8049137a01ec049c1cb211101ee0db8a7e8093012437786f7058245a4033807527162e8433381330d6a1d3c9b580932b6e01ea024c075161e1bbc00d80e714fe2e8c4de8049161901d603a874f0a8a046a03ac6ef0dee01d405982e70c32) (ReplayFast.packedGroup 6 0x15742af85890b0e160c03a80252ca25a74a3f960d004e012c99e87b72056300c1ab8beb00a1016e116916a804f5b542c485870b060094b06969d009659341e64025adaa023403a85830b0e1624017855d0ac2157cb219405004a0574a4680a92c9e373cb66802700b60e940a682050b9644c2012d773004a051a03ac0370b06020c2af85870b12011c04880752daa501c025808da69a0ebc12c4083806e16242c1855d00f6009403ac15d2c9e5b340c840378abe161c2c480470b0615742b0807501065834b4e8beb13da359405d80368107157c2b0855d0b12160ca3f9651005e00c481540758b06593403a96d5079901d6b06969d0b0e1624030c583009500d6960893700a900c60d88357039e0e8a00ec24100c203b40e781d100ae07c41d081790121004601a8044800315840e5801d000215142a5856b002201ec11a801316121bbc057957502d100760418001805e01d4000801103e6072c00982351611000600e842503ca15b407f8079006250b40478001011a04340c94079a846079a00ec02f00ea15ac00e93bf22da004c03d401d83961bbc008856b0ada04dc1ce82350e2a07040af914303b6183c05b813f038603641618031027e007493780bf0272071c1e5830703bd00c60178fb100621bbc00882350b7900c6009802f0ad601d403d40118ad60b9c8ae86ef002205540b34011802207942b582e70dde04dc386803106aa0d7c03c40318ad60b9c7a0915d002203740b6816103aa057c198819510ae0c6419886ef0d76038403f401781fe1bbc22140118ad64574173856d0fd2005c018816101420f7409b8011039e0e6c7a081a100fd005e2b582e7026e0044377829b002e07040d740178ad60b9c2b6915d22d200bc3f4813700220e6c0e788d902b61bbc0a2871108b60ad41508545002e01ea0adc54b0541051611a8716802315ac8ae82e70ada03243f4802f22d204dc0a2803100aa056c386818903aa00447d841898a963ec20a2c56b05ce45747a082e301fe0c7c0ea411d813a0472031c0630029047623781908233032c74140e79976013a01ec03d0ae102c612281a681230dec04880b119e65b340ae8d6481630244b2181cb2daa188c303858903d2039c898409181620dec003801b048a467c17996e5074a024416a82a70b9215342094091848a0dec04881ad050502460a2837b000e006c122919f02321bec0484119adca0514901837b000e000c122919f00360e9401782f30c4619c48be811d0232062443d867d25b61614173411986f6001c00d82452dca12140658119050505161bd802f05e65b9411a81450a0e33e40d6967f14e6032c8df89e083f7516c11541f9805e50b4736892283ef02dc31241f38ad601ea0ced08b1fbe067487f40298aba01ea011ce791c8a1aac011401d805200720f8c3510039006e33d801a82ab055400e4149829200720cdc19b00390186030801c83db136c00e4031806200720e4c1c90039044e089801c819b033400e411b82360072043c087003904a633d812880df19ec03741e99d2a00720a0c1410039079e174801c83cb185400e41e38c76007200fc01f0039011e023801c800f001c00e40ab8156007208fc11f003902d605a801c83c35d1400e413b8cf604ea03fc07f0039036606c801c83bb186c00e41db89f600720ecc67b0c69075e306801c8033006400e41d5a59a00720e9c67b069907462e0801c826b04d400e41cf95a200720e6c45900390006000801c8387166400e41af8b1a00720d5c4990039069e2b7801c822319ec0884013802600720d1d2b30039065e493801c832b139400e41938cda00720c8c3db00390286050801c83173db400e41898cf64f4a0bfc67b2d8d05f6b70801c82f316bc00e41759b6200720b7c67b12e105b62e9801c82cf1b7400e415f8a4e00720acc3450039055e169801c82a757d400e4151a98a007209ec67b28c504de3e9801c825f467400e412b8c020072093c5fb0039048e345801c82171a1400e41038cd6007207fc667003903f6332801c81db0b6400e40e78cf6185a06bc4ab0039031e25d801c812b1a4c00e40558d2a0072014c0ff025d006e06b801b136601540398055003600a400e8b4b0d6215ac5a640558ac2006c5a74029832a006e2b0801b005600a40418751051215ac2b6805504f2000a02ac289003a02540d58055031502560178289003a0b2c25e8afb012a031c5ca4095803a2bec25e802f05120254609812b167649043484095803a2bec25e802f0512031a014c01b00561d44144801d154a00a40f4856b0ada0b2c60a8afb097a031a03ac005012900a614481c3003600ac01480830ea2007455281cb0ad604f42b682cb097a2bec1bc8fbc80530084013802900ea071a041c07502f1015658c888d02a1006e00e805500ea0a642b0856b00ce0a243ed80e70106006c0178003059207a42f48b0e80ab01d402a4047808e032a072c22f01c9028e076827a812b025405140dd8466059a05bc42f01b900de2d281928037006c368401d985600dc0818c39003a2f540ba89e7111615ac631401d820630e40ba86c9046a0bcc00e8b23275e227421e912d27a9007600e8b5302ea1b249ac8623070a0e6c6278ba10c66318a00ec103187200742b48c1a803b00749e0810318720a2422f80b72f3e198c00e85730ad6318c07e8c7916ea)))) (q (q (ReplayFast.packedGroup 6 0x5ec0b581d9115a1e640d2818c809f05ac453879b00e6063201dc015060a08d401986ef0a96013a00ac03b002a019c00d957500d5019e00a803b00ce00ec019c1cb00ed005601d806f2b0600540e58077006601ec03ec545211501ee01781a5036e06f46258b9b0c462cfc4014077805e4a841d0967b01ed01be01d82350dde0f3c58440678dde0b0a01dc1cb158e39e40b88e79001e00ea02fd3a102c5009e0e68026807f0f240d1915103d100f600281a0801f000c0e58545001e02cc02f400f8a8a00a4007806b0741003e014854500d600a424381cb007e00f42a28099001e019cac180fa80cf1c2c35a8003017206d4848400f846a15042a28003084a0f3c02790910faa0bf406d8453014e0204007847f03ed00f611a8545084a00f4017810f013a019a01ec5410a8a000c0c58055012a060c383810305e60f3c27b839f007a033a035c02f000a2dc2033c1c9124501960dc81a680bf016c001403f8a8a072c001803f00b701f4019403f805200bc2a281cb090e001495083a10b3600fa02bc02f03ea053c1818c4a809700e40b140478e12028c02a403982ae0e7a015c1ef0e3a0c640958065035d00a62b58487005215b4000801b005e00e435686b30a9615040238a0700565d0ca16805b00961d4422b8057037604c202dc487005200e42a0842508aa121c01480390a82135c35686b30002019c0238a070e2a5d0cabe86bb005650dc18d402b940e15042a58001003600ac3a881a100af1094052404b800605a473594fb03f1011e00080390a82019c24382f8808708d4005804e80730004014801b090e08d401c86ef009e0bdc02185450f3a5d0a021c03900021bbc2748235009e019c00581cb0067000c019802e80730004001802f00ce15b45038491036e04b404940298ada2bec000400da4062082001c18f001a00e403d804b06de010c4f080d30006157c0148091019a011a021c0430ae600e403d8741005202c4006c0390086277c372834f115a1d5c4d3864b0019012e021805700960d3c456875727de277202bc057134e00e403d8029012200640134057807201ec0218741005202c44d3403980861d0401c89e9074e02444d381c50c961a8a01cc0290072046a026c6f30531012e02186e71379010e4f680010053063c021807b003600a2021c18f0ad600a64f6863d0cfe22b43ab800da94e2772001c003058a00b4b3f85850c0e00a4021800d023e15340b9810b00be0564071824f1366065c478400d801a015c021858500961c72006c02d0052000c2c2800d048a181c251804d2b060dec162828302525dcc4ee404d805a00a400d858900ae010c2c2871d0bb200bcb3f8487093a276c0c789ed240e47440264057805e59fc2c48607261233e2021c02d00520244006d6d1005e000c162802d2cfe162430380c100860032001c02d2cfe1624303802f0052016c048800301ea01ac02b80c12b060d8409d406b80d6030202dc02d005200bcb3f85850b12181c02d811f02e6048c085905301c6026a02dc05b0ac600bcb3f85890c0e480c67c405b805a00a4b3f85850b12181c00180f5005e04f402d80c119f20a9c8f582cb03a5016e0b786130e39015e0168029012200bcb3f85891d6e000c0218361021205fa021c357005100b60168057005a16142c48607008601bc02d8d5d0e3a0cfc214877f14e5016e2c280430b1200b4037854d00b6017c20b808306c20484082854d0aba157c2a5920b06020a6403b86f107da547c0f585ad01bd020e6ea802c80bf070c08f405b86c6090a021c58900be162430380150f4e010c3bf402d8b1200b402f85892cfe016c017402d805e59fc2c4802d00b7560c75b402d8aba59fc2c2858901061dfc23b96d1010a58dc22280ef197612bc318854b011a023c0b980a10e3a11fc1db802d00b6049421440a1805e197475b408f876206d2046c02f1d6e024419740838b1203ca037c05f00af0d5c6ea4051abde164a021c607096a29cc020ce6d01225922018c1830b25009e03a8027006200bc2ae85cf00f6004467c832f1e5d009e03a85cf004e01d42e7855f285a00c42ae80f90081009e03a855f285a00c42ae80271e724bbc020cc8b00f500c6303802f0abe00940188027023e011c08580b5018213542134027804a422c017855d0abe15cc2c28533004e50b408e8eb12b7244940ce8fdf20c6050c0be805522b605240204031806200bc2ae855f008603440bd814b238e0662021c0431802302c60191c71725010e32480430d821a8c1cb8b992f6a2e52021cc3b183a2e3461640318062181c017855d0abe010c03a859300de031c97780c08087010c2b08262808700c4303802f0aba157c2b0811f008e049c2438589018e042c02b81bf07fe33e479780428063181c017855d0abe158428885870b0a00c42998027285a047475895b9224a06740c38a2b1402287c8318b3d02fa28f2018c5850b0e181c017855d0abe01440818031033e01bc915809480df0454008807a806316140288031023a04d2035c0990362001a018c58500a2073c2c3802f0ac200c404c40518b0e00bc0358051033d01ae2ae855f1e720322028c5850ac2161c01783a30063236400380311f610106001908b223a436c7ef910d04360104499404b8c0e0094017855d0abe164c0e9806f082e01ac074802799f24f742134025805e) (q (ReplayFast.packedGroup 5 0x66a005c01b002a18dc31880330056002c01c942300e20c5a01cc0090346079ca0e85c28017002431b8631089609b40d181e7283a002c18c40338c6e18c40158033034218c4004824f04960bcc9c38cb702a6079c96740338c6e18c4004802b00f200249c3807e8057002409781130b0e00aa00dc637001200cc00d80430122055c27b85610071010e0218631001200e402280f1025d011600a804503420d64125804b008618c4004812e80974b04171404580860114019801500be3384b198042808b03ac9ab4043808618c400480450093134c0434045802a00240558e44808700cc00d8637001202440ab84f7008315840094033806600e600481ec8067158401993630012158423a86370c6200541cf804b049a0a6c0a08100806718dc00480910071006e00a8063016618c400a80090c0e27440c09643025e03c41368b270341005600a86070396560c0179303002a0024014801b074a0a9415b82af035605c2014c0090001006e01795831dbd005600d946b0029006e01795830089005600a9583003600240f04015802a560c00dc02f0396011200ad583001f0024017807500890026004800f0c0e00bc0148561002a032c00d87a12eb206b40fd401b8012003c00a80cb2bde00a200ac0152d3a00a200ac0290036002400a8033005e15749018048802b03ac8bf801500770214b8083cb036a196200dc0090c0e003c00d403380120354014c0090023181c01780110aba5014062402588ba5d0c1e6401bae86009200ac3571a223592007c0090b1200bc004809f005a0042004c1cb0012003c059854500b5003e00a800f14e5005600480b3002a00243d096470081005673c800f81660026007802f0012072c008400f8396003c2a080150052150402640158012003c2a09583005e0054014801b1f6200f42b88483072205c2014c015017a1bbc019400f801200bc00a9091035a3ec446c87db001e1bbc021400f801200bc84881ad00a600541b783a1007a0e94122805705ea06dc0889085001e05c2004c015007600243a081cb26de15140179759035a0302004c0290ad60022014c1cb189652b403e4009801205dc00481a5005e006c0b5801506de06140cc817b071206a49bf40098012013c00a863d06de00bc0db8029128d013e004863d002a0dbc397889d22ae05ac5d38c3f009e019c1ae800d005e072ca568b4080cf18f41b7872f113a2e9c8ab8bdb25424e32027c16b06de0e141ab938d17b50026625801b17362a945e78c330012309201dc01500760d5c9ac8015061257bc01d965301c21bc4379958306ae045c1b7804f154a072c2a2819c809f006c0278c7702ee) (ReplayFast.packedGroup 4 0x14901819d005d00362a280048017181c002800b005a0142005c0050012002c00680190aba00bc901800f00ba23acb5e801d0749003e0028009035a320c1ad802d019600d429885330a963b340188054801b002c00280090122003c9df9649190606c41ae800d25de022c06180d701ca586408c400f8016003c00280911aca0d740d8800d000a0bcc004854d0abe0564056400d805e0174283800c801f002c0488d65000a06c4ae4964900da00bc8f588ea801708d4002800907424a84016855d1ac647b42a5854d034200ec0738521006603f437d40058022072c0048013001e0014005801500525b9427b839f00ca033a007c009000a005408181d70046073a002c02f00420684002800f002a041a007c02b0042002c0048039036608d40ba806900da0e5400d80190b9e003a00dc01b004100e600494070032072a019c009008d00ae010800b005606cc0198015020e02cc010402b80560054a0a402b801202aa010c00b274a005401088870396058c01540218016002402d96090112078c01093692b9200bc9d2816303924a847544033801203ac0ba80688057181c670401b807a00ba005c01b0c620024024800b002a424200dc00b0c6e18c4004813302ae006c13a8001012d006e00486370c62002c00d8015110e09bc13980810682))) (q (ReplayFast.packedGroup 3 0x1bec19440118aba072a007d62d0012072cb21801f270500360ae94990396181c017800507a240aa005c011001e0024008800d000a002c009c019006d00460068235000a002400b400f8396001a006c005001a002400780110a8a1534a358026802300340ae800924124e1c70391a7007e0262007c00d000a00242a281cb2c865b54b808589270600ec0128036801b0024006800b002500360048040800f001c1d08007000a0034082929b2b06151402c400d800e08d4002800b0012004c2a2854b001a4a846b191ed034209d407386f3034d00361d08007801200140068357000d0036006800905e608d4005801307aa) (q (ReplayFast.packedGroup 2 0x2c002800d06ae003cb4e8d64801b072c0058005001a0244004964b03c201d2006c01101e226ec00680050016002400c96cd2c865b54b068165164e047c0d783af00c1004600280090396004cb6a964303960024002801103ba00da008c00d001e002c1798319046a004400481cb0ac226ec0d181eb02a2) (ReplayFast.packedGroup 0 0x3001200140008006800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35752 : (runProg 6 (evenMask 217) (s35752,get4 s35752 0) p35752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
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
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h90 h91 h96 h106 h109 h111 h118 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s35752 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,Z7334,(R u1 Z4 1)⟩,⟨(R Z964 u91 91),(R Z4848 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1836 4),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2703,Z6578,Z2703,Z2703⟩⟩,⟨⟨(R u1 Z186 1),Z3835,Z7474,(R u1 Z186 1)⟩,⟨(R Z1125 u118 118),(R (R Z4954 u79 79) u91 91),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u111 Z2021 111),Z5689,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R Z2881 u64 64),(R (R Z6805 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4228,(R (R Z7796 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R u90 Z1317 90),(R Z5053 u79 79),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2224,Z5966,Z2224,Z2224⟩,⟨(R Z3073 u64 64),Z6977,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z658,Z4690,Z658,Z658⟩,⟨(R u90 Z1544 90),Z5302,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u111 Z2482 111),Z6274,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3413,(R (R Z7166 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3692,(R (R Z7369 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R Z4870 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1900 117),(R (R Z5607 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2726 53),Z6666,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z251,Z3875,Z7582,Z251⟩,⟨Z1161,(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106),Z1161,Z1161⟩,⟨Z2056,Z5732,Z2056,Z2056⟩,⟨(R u57 Z2921 57),(R (R Z6855 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z464 u26 26),(R (R (R Z4429 u32 32) u96 96) u106 106),(R (R (R Z7845 u46 46) u64 64) u128 128),(R Z464 u26 26)⟩,⟨Z1346,(R (R Z5121 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2259,Z6034,Z2259,Z2259⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7036 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z716,(R (R Z4748 u78 78) u79 79),Z716,Z716⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z5439 u32 32) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2560,(R (R Z6346 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3462,Z7192,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3729,Z7414,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4895 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1951,(R (R Z5632 u32 32) u96 96),Z1951,Z1951⟩,⟨(R u53 Z2757 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z317,(R (R (R Z3998 u32 32) u78 78) u96 96),(R (R Z7659 u64 64) u128 128),Z317⟩,⟨Z1180,(R Z5001 u79 79),Z1180,Z1180⟩,⟨Z2079,(R Z5776 u106 106),Z2079,Z2079⟩,⟨(R u57 Z2947 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4456 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u90 Z1436 90),(R Z5225 u106 106),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u111 (R u109 Z2322 109) 111),Z6122,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨Z3211,Z7072,Z3211,Z3211⟩⟩,⟨⟨Z780,(R (R (R Z4803 u78 78) u91 91) u106 106),Z780,Z780⟩,⟨Z1734,(R Z5498 u91 91),Z1734,Z1734⟩,⟨Z2639,Z6422,Z2639,Z2639⟩,⟨Z3530,(R (R Z7237 u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3787,Z7448,(R u68 Z162 68)⟩,⟨Z1093,(R Z4917 u79 79),Z1093,Z1093⟩,⟨Z1978,(R (R Z5648 u32 32) u96 96),Z1978,Z1978⟩,⟨(R u53 Z2821 53),Z6767,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4069 u32 32) u79 79) u96 96),(R (R Z7747 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1224,(R Z5026 u79 79),Z1224,Z1224⟩,⟨(R Z2157 u46 46),Z5838,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3003 57),Z6926,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4531,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1485,(R Z5258 u106 106),Z1485,Z1485⟩,⟨(R u111 (R u109 Z2430 109) 111),Z6210,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨Z3351,(R (R Z7127 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z864,(R (R (R Z4831 u32 32) u78 78) u96 96),Z864,Z864⟩,⟨Z1790,Z5528,Z1790,Z1790⟩,⟨Z2670,Z6502,Z2670,Z2670⟩,⟨Z3586,(R (R Z7292 u64 64) u128 128),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,Z7344,(R u1 Z13 1)⟩,⟨(R Z969 u91 91),(R Z4855 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1851 68),(R (R Z5594 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2709,(R (R Z6598 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z208 65),Z3841,(R (R Z7482 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1129,(R (R Z4959 u79 79) u91 91),Z1129,Z1129⟩,⟨Z2032,Z5697,Z2032,Z2032⟩,⟨Z2895,Z6823,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z422 65),(R Z4344 u91 91),(R (R Z7802 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R u90 Z1326 90),(R (R Z5060 u32 32) u96 96),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u111 Z2232 111),Z5982,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3087,Z6992,Z3087,Z3087⟩⟩,⟨⟨Z666,(R (R Z4734 u78 78) u79 79),Z666,Z666⟩,⟨Z1565,(R Z5420 u91 91),Z1565,Z1565⟩,⟨(R u111 Z2489 111),Z6294,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3422,Z7175,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R (R Z7382 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R Z4874 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2735 53),(R (R Z6685 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z270,Z3880,Z7597,Z270⟩,⟨Z1165,(R (R (R Z4986 u32 32) u79 79) u96 96),Z1165,Z1165⟩,⟨Z2062,Z5745,Z2062,Z2062⟩,⟨(R u121 Z2930 121),(R (R Z6868 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z493,(R (R Z4434 u32 32) u96 96),Z493,Z493⟩,⟨Z1358,(R (R Z5126 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2268,Z6050,Z2268,Z2268⟩,⟨(R (R Z3179 u46 46) u64 64),Z7048,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z728 u47 47),(R Z4756 u78 78),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1659,(R Z5453 u91 91),Z1659,Z1659⟩,⟨Z2583,Z6362,Z2583,Z2583⟩,⟨Z3470,Z7196,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3759,Z7425,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4899 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1957,(R (R Z5636 u32 32) u96 96),Z1957,Z1957⟩,⟨(R u53 Z2761 53),Z6736,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4009 u78 78) u106 106),(R (R Z7681 u64 64) u128 128),(R Z332 u79 79)⟩,⟨Z1186,(R Z5008 u79 79),Z1186,Z1186⟩,⟨Z2083,(R Z5782 u106 106),Z2083,Z2083⟩,⟨(R u57 Z2952 57),Z6905,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4462 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1450,(R (R Z5236 u32 32) u96 96),Z1450,Z1450⟩,⟨(R u111 (R u109 Z2332 109) 111),Z6142,(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7078 u46 46),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4810 u78 78) u91 91),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1744,(R (R Z5510 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2647,(R (R Z6446 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3543,Z7248,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3800,Z7454,(R u68 Z166 68)⟩,⟨Z1102,(R (R Z4922 u79 79) u91 91),Z1102,Z1102⟩,⟨(R Z2003 u47 47),(R (R Z5652 u32 32) u96 96),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2835 117),Z6773,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4076 u79 79),(R (R Z7762 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R Z1233 u96 96),(R Z5038 u79 79),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2162 u46 46),Z5847,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3013 57),Z6934,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z595,(R Z4567 u106 106),Z595,Z595⟩,⟨(R Z1497 u125 125),Z5266,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u111 (R u109 Z2438 109) 111),Z6226,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3357,(R Z7133 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u90 Z895 90),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1814,(R Z5544 u106 106),Z1814,Z1814⟩,⟨Z2677,(R Z6518 u46 46),Z2677,Z2677⟩,⟨Z3593,Z7299,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3675,Z7356,(R u1 Z17 1)⟩,⟨(R u4 Z978 4),(R (R Z4859 u78 78) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1859 68),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2715,(R (R Z6626 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z218 65),Z3860,(R (R Z7500 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1137,(R (R (R Z4966 u32 32) u79 79) u96 96),Z1137,Z1137⟩,⟨Z2038,(R Z5708 u106 106),Z2038,Z2038⟩,⟨(R Z2908 u118 118),(R Z6835 u46 46),(R Z2908 u118 118),(R Z2908 u118 118)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4369 u32 32) u96 96),(R (R Z7822 u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R u90 Z1331 90),(R Z5096 u91 91),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2242,Z5998,Z2242,Z2242⟩,⟨Z3094,(R (R Z7008 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4739 u78 78) u79 79),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1569,(R Z5429 u91 91),Z1569,Z1569⟩,⟨Z2498,Z6310,Z2498,Z2498⟩,⟨Z3428,Z7180,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3716,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4885 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2745 117),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3884,(R (R Z7617 u64 64) u128 128),(R Z280 u78 78)⟩,⟨Z1172,(R (R (R Z4990 u32 32) u79 79) u96 96),Z1172,Z1172⟩,⟨Z2068,Z5750,Z2068,Z2068⟩,⟨(R u121 Z2936 121),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z517,(R (R Z4445 u32 32) u96 96),Z517,Z517⟩,⟨Z1403,Z5144,Z1403,Z1403⟩,⟨Z2285,Z6078,Z2285,Z2285⟩,⟨(R Z3183 u46 46),Z7057,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z758,(R Z4766 u78 78),Z758,Z758⟩,⟨(R u65 Z1694 65),(R (R Z5466 u91 91) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2608 u118 118),(R Z6386 u46 46),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3489,Z7216,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3763,Z7429,(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),(R Z4903 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1965,(R (R Z5640 u32 32) u96 96),Z1965,Z1965⟩,⟨(R u53 Z2807 53),Z6742,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4024 u78 78),Z7699,(R u4 Z339 4)⟩,⟨(R Z1207 u32 32),(R (R Z5012 u79 79) u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5787 u106 106),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 (R u90 Z2976 90) 121),Z6910,(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4466 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1473,(R (R Z5241 u32 32) u96 96),Z1473,Z1473⟩,⟨(R (R u109 Z2346 109) u125 125),Z6162,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R u111 Z3257 111),(R Z7091 u46 46),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4814 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z1762 u106 106),(R (R Z5515 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2660,Z6462,Z2660,Z2660⟩,⟨Z3555,Z7260,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3823,Z7459,(R u68 Z170 68)⟩,⟨Z1107,(R (R Z4927 u79 79) u106 106),Z1107,Z1107⟩,⟨(R u111 Z2008 111),(R Z5666 u106 106),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2845 117),Z6783,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4122,(R (R Z7775 u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R Z1256 u26 26),(R Z5043 u79 79),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2212 u47 47),Z5859,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3027 121),Z6940,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z621 u45 45),Z4620,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1508,(R Z5273 u106 106),Z1508,Z1508⟩,⟨(R u111 (R Z2452 u79 79) 111),Z6242,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3375,Z7143,Z3375,Z3375⟩⟩,⟨⟨Z913,(R (R Z4839 u78 78) u106 106),Z913,Z913⟩,⟨Z1818,Z5553,Z1818,Z1818⟩,⟨Z2681,Z6538,Z2681,Z2681⟩,⟨Z3599,(R (R Z7306 u64 64) u128 128),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,Z7362,(R u65 Z22 65)⟩,⟨(R u4 Z986 4),(R (R Z4864 u78 78) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1864 68),(R (R Z5603 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2721 53),Z6646,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z243,Z3866,(R (R Z7560 u64 64) u128 128),Z243⟩,⟨Z1156,(R Z4975 u79 79),Z1156,Z1156⟩,⟨Z2047,(R Z5714 u106 106),Z2047,Z2047⟩,⟨(R u57 Z2916 57),Z6848,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z447,(R (R Z4425 u32 32) u96 96),(R (R Z7832 u64 64) u128 128),Z447⟩,⟨(R u90 Z1338 90),(R (R Z5116 u32 32) u96 96),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2248,(R Z6014 u46 46),Z2248,Z2248⟩,⟨(R Z3101 u128 128),(R (R Z7026 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z708,(R (R Z4744 u78 78) u79 79),Z708,Z708⟩,⟨Z1573,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1573,Z1573⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6326,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3452,(R (R Z7187 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3722,Z7402,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4891 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1946 u46 46),(R (R Z5621 u32 32) u96 96),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R (R u117 Z2752 117) u118 118) u125 125),Z6719,(R (R (R u117 Z2752 117) u118 118) u125 125),(R (R (R u117 Z2752 117) u118 118) u125 125)⟩⟩,⟨⟨Z302,(R (R Z3976 u78 78) u79 79),(R (R Z7632 u64 64) u128 128),Z302⟩,⟨Z1176,(R Z4995 u79 79),Z1176,Z1176⟩,⟨Z2073,(R Z5772 u106 106),Z2073,Z2073⟩,⟨(R u121 Z2943 121),Z6886,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4450 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1418 u26 26),(R (R Z5212 u91 91) u106 106),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2291 u106 106),(R (R Z6098 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R (R Z3206 u118 118) u125 125) u128 128),(R Z7064 u46 46),(R (R (R Z3206 u118 118) u125 125) u128 128),(R (R (R Z3206 u118 118) u125 125) u128 128)⟩⟩,⟨⟨Z767,(R Z4781 u78 78),Z767,Z767⟩,⟨Z1712,(R Z5476 u91 91),Z1712,Z1712⟩,⟨Z2613,Z6406,Z2613,Z2613⟩,⟨Z3501,(R Z7223 u46 46),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3780,Z7439,(R u4 Z158 4)⟩,⟨Z1082,(R (R (R Z4908 u32 32) u79 79) u96 96),Z1082,Z1082⟩,⟨(R Z1974 u118 118),(R (R Z5644 u32 32) u96 96),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u53 Z2817 53),Z6751,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4039 u78 78),(R (R Z7726 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1212,(R (R Z5018 u79 79) u106 106),Z1212,Z1212⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5809,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2999,Z6920,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z580 68),Z4492,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1478,(R (R Z5246 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2388,Z6186,Z2388,Z2388⟩,⟨Z3333,(R Z7114 u46 46),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,(R (R Z5519 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2666,(R Z6478 u46 46),Z2666,Z2666⟩,⟨Z3581,(R (R Z7277 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3829,(R (R Z7467 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1114,(R Z4934 u79 79),Z1114,Z1114⟩,⟨(R u111 Z2012 111),Z5676,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2857,(R Z6789 u46 46),Z2857,Z2857⟩⟩,⟨⟨Z387,(R (R Z4138 u32 32) u96 96),(R (R Z7786 u64 64) u128 128),Z387⟩,⟨(R u121 Z1279 121),(R Z5047 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,Z5867,Z2219,Z2219⟩,⟨(R u121 Z3039 121),(R (R Z6958 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z653,Z4672,Z653,Z653⟩,⟨(R (R Z1521 u26 26) u32 32),Z5293,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6258,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3384,(R Z7154 u46 46),Z3384,Z3384⟩⟩,⟨⟨Z938,(R Z4844 u78 78),Z938,Z938⟩,⟨(R u4 Z1828 4),Z5576,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2694,(R Z6554 u46 46),Z2694,Z2694⟩,⟨Z3633,Z7321,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,Z7337,(R u1 Z6 1)⟩,⟨Z966,(R (R Z4849 u78 78) u106 106),Z966,Z966⟩,⟨(R u4 Z1837 4),(R (R Z5589 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2704,Z6581,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z202 65),Z3837,(R Z7475 u46 46),(R u65 Z202 65)⟩,⟨(R Z1126 u118 118),(R (R Z4955 u79 79) u91 91),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u111 Z2023 111),Z5693,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R Z2883 u64 64),Z6809,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4250,Z7797,(R u65 Z415 65)⟩,⟨(R u90 Z1319 90),(R Z5054 u79 79),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2225,Z5970,Z2225,Z2225⟩,⟨(R Z3074 u64 64),(R Z6978 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z660,Z4692,Z660,Z660⟩,⟨(R (R Z1550 u78 78) u96 96),Z5305,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 Z2484 111),(R Z6278 u46 46),(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3415,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R Z7373 u46 46),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R Z4871 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1903 117),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2729 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z254,Z3876,(R Z7584 u46 46),Z254⟩,⟨Z1162,(R (R (R Z4982 u32 32) u79 79) u96 96),Z1162,Z1162⟩,⟨Z2058,Z5733,Z2058,Z2058⟩,⟨(R u57 Z2922 57),(R Z6859 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z466 u26 26),(R (R (R Z4430 u32 32) u96 96) u106 106),(R (R (R Z7851 u46 46) u64 64) u128 128),(R Z466 u26 26)⟩,⟨Z1347,(R (R Z5123 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2264,Z6038,Z2264,Z2264⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7037,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z717,(R (R Z4749 u78 78) u79 79),Z717,Z717⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R (R Z5440 u32 32) u91 91) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2576,Z6350,Z2576,Z2576⟩,⟨Z3465,Z7193,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3732,Z7418,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4896 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1952,(R (R Z5633 u32 32) u96 96),Z1952,Z1952⟩,⟨(R u53 Z2758 53),Z6732,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R (R Z3999 u32 32) u78 78) u96 96),(R (R Z7666 u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1181,(R (R Z5002 u79 79) u106 106),Z1181,Z1181⟩,⟨Z2080,(R Z5778 u106 106),Z2080,Z2080⟩,⟨(R u57 Z2948 57),Z6901,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4457 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5229,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u111 (R u109 Z2323 109) 111),Z6126,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7073,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4804 u78 78) u91 91),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1735,(R Z5500 u91 91),Z1735,Z1735⟩,⟨Z2644,Z6426,Z2644,Z2644⟩,⟨Z3531,Z7242,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3789,(R Z7449 u46 46),(R u68 Z163 68)⟩,⟨Z1097,(R Z4918 u79 79),Z1097,Z1097⟩,⟨Z1984,(R (R Z5649 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u53 Z2822 53),Z6768,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4070 u32 32) u79 79) u96 96),(R (R Z7753 u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R Z1229 u96 96),(R Z5027 u79 79),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2158 u46 46),Z5839,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z3010 57),Z6927,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4552,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1487,Z5261,Z1487,Z1487⟩,⟨(R u111 Z2432 111),Z6213,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3352,Z7128,Z3352,Z3352⟩⟩,⟨⟨(R Z885 u26 26),(R (R (R Z4832 u32 32) u78 78) u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1802,Z5531,Z1802,Z1802⟩,⟨Z2671,Z6506,Z2671,Z2671⟩,⟨Z3587,Z7295,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R Z7349 u46 46),(R u1 Z14 1)⟩,⟨Z970,(R Z4856 u78 78),Z970,Z970⟩,⟨(R u68 Z1853 68),(R (R Z5595 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2710,Z6602,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z212 65),Z3854,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1132,(R (R Z4963 u79 79) u91 91),Z1132,Z1132⟩,⟨Z2033,Z5699,Z2033,Z2033⟩,⟨Z2904,(R Z6825 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z424 65),(R Z4363 u91 91),Z7806,(R u65 Z424 65)⟩,⟨(R u90 Z1328 90),Z5067,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u111 Z2233 111),Z5986,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3088,(R (R Z7000 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z669,(R (R (R Z4736 u78 78) u79 79) u91 91),Z669,Z669⟩,⟨Z1566,(R (R Z5421 u91 91) u106 106),Z1566,Z1566⟩,⟨Z2491,Z6298,Z2491,Z2491⟩,⟨Z3424,Z7176,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,(R Z7384 u46 46),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R Z4875 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2736 53),(R (R Z6686 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3881,Z7599,(R Z275 u78 78)⟩,⟨Z1166,(R (R (R Z4987 u32 32) u79 79) u96 96),Z1166,Z1166⟩,⟨Z2064,Z5746,Z2064,Z2064⟩,⟨(R u121 Z2932 121),(R Z6870 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z512,(R (R Z4441 u32 32) u96 96),Z512,Z512⟩,⟨Z1363,Z5134,Z1363,Z1363⟩,⟨Z2274,Z6054,Z2274,Z2274⟩,⟨(R Z3180 u64 64),(R (R Z7052 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z729 u47 47),(R (R Z4758 u78 78) u106 106),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u1 Z1663 1),(R (R Z5454 u91 91) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z6370,Z2585,Z2585⟩,⟨Z3471,Z7197,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3760,Z7426,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4900 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1959,(R (R Z5637 u32 32) u96 96),Z1959,Z1959⟩,⟨(R u53 Z2762 53),Z6737,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4011 u78 78) u106 106),(R (R (R Z7684 u46 46) u64 64) u128 128),(R Z333 u79 79)⟩,⟨Z1189,(R Z5009 u79 79),Z1189,Z1189⟩,⟨(R u57 Z2086 57),(R Z5783 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2954 57),Z6907,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4463 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1469,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1469,Z1469⟩,⟨(R u111 (R u109 Z2334 109) 111),Z6146,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨(R Z3237 u47 47),(R (R Z7081 u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z4811 u78 78) u91 91),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1750,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1750,Z1750⟩,⟨Z2648,Z6450,Z2648,Z2648⟩,⟨Z3546,(R Z7253 u46 46),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3801,Z7455,(R u68 Z167 68)⟩,⟨Z1103,(R Z4923 u79 79),Z1103,Z1103⟩,⟨Z2004,Z5657,Z2004,Z2004⟩,⟨(R u117 Z2836 117),(R Z6775 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4080 u79 79),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R Z1234 u96 96),(R Z5040 u79 79),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2189,Z5848,Z2189,Z2189⟩,⟨(R u57 Z3014 57),Z6936,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z599,(R Z4579 u106 106),Z599,Z599⟩,⟨(R Z1498 u125 125),Z5267,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u111 (R u109 Z2439 109) 111),(R (R Z6230 u64 64) u128 128),(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨Z3359,(R (R Z7136 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u90 Z899 90),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1815,(R Z5545 u106 106),Z1815,Z1815⟩,⟨Z2678,Z6526,Z2678,Z2678⟩,⟨Z3594,Z7301,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,Z7357,(R u1 Z18 1)⟩,⟨(R u4 Z980 4),(R (R Z4861 u78 78) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1860 68),(R (R Z5599 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2716,Z6630,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z219 65),Z3861,(R (R Z7511 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1146,(R Z4967 u79 79),Z1146,Z1146⟩,⟨Z2042,(R Z5711 u106 106),Z2042,Z2042⟩,⟨(R (R Z2909 u118 118) u128 128),(R (R Z6838 u64 64) u128 128),(R (R Z2909 u118 118) u128 128),(R (R Z2909 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4370 u32 32) u96 96),(R Z7823 u46 46),(R u65 Z431 65)⟩,⟨(R u90 Z1335 90),(R (R Z5102 u32 32) u96 96),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2243,Z6002,Z2243,Z2243⟩,⟨Z3098,(R (R Z7015 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4740 u78 78) u79 79),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1570,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1570,Z1570⟩,⟨(R Z2506 u128 128),Z6314,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3430,Z7182,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3718,(R (R Z7397 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4887 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1924,(R (R Z5618 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u117 Z2747 117),(R (R Z6710 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z281,Z3885,(R (R Z7622 u64 64) u128 128),Z281⟩,⟨Z1173,(R Z4991 u79 79),Z1173,Z1173⟩,⟨Z2070,(R Z5757 u106 106),Z2070,Z2070⟩,⟨(R u121 Z2937 121),(R (R Z6883 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z518,(R (R Z4446 u32 32) u96 96),Z518,Z518⟩,⟨Z1404,Z5159,Z1404,Z1404⟩,⟨Z2287,Z6082,Z2287,Z2287⟩,⟨(R (R Z3184 u46 46) u64 64),Z7058,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z759,(R (R (R Z4771 u32 32) u78 78) u96 96),Z759,Z759⟩,⟨(R u65 Z1698 65),(R (R Z5469 u91 91) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2609 u118 118),Z6394,(R Z2609 u118 118),(R Z2609 u118 118)⟩,⟨Z3493,Z7218,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3775,(R Z7430 u46 46),(R u4 Z154 4)⟩,⟨Z1070,(R Z4904 u79 79),Z1070,Z1070⟩,⟨Z1968,(R (R Z5641 u32 32) u96 96),Z1968,Z1968⟩,⟨(R u53 Z2808 53),(R Z6744 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4028 u78 78),(R Z7701 u46 46),(R u4 Z340 4)⟩,⟨(R Z1208 u32 32),(R (R Z5014 u79 79) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2123 121),Z5798,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2977 121),(R Z6913 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4468 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1474,(R (R Z5243 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u109 Z2376 109),(R (R Z6166 u64 64) u128 128),(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7096,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4819 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u106 106),(R (R Z5516 u32 32) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2661,Z6466,Z2661,Z2661⟩,⟨Z3575,(R Z7261 u46 46),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3826,(R (R Z7460 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1108,(R Z4930 u79 79),Z1108,Z1108⟩,⟨Z2009,(R Z5667 u106 106),Z2009,Z2009⟩,⟨(R u117 Z2846 117),Z6784,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4130 u91 91),(R Z7778 u46 46),(R u68 Z378 68)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5044 u79 79),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2213,Z5861,Z2213,Z2213⟩,⟨(R u121 Z3028 121),Z6941,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u109 Z644 109),Z4652,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1509,(R Z5276 u106 106),Z1509,Z1509⟩,⟨Z2454,Z6246,Z2454,Z2454⟩,⟨Z3376,(R (R Z7144 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z917,(R Z4840 u78 78),Z917,Z917⟩,⟨(R u4 Z1822 4),Z5570,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2689,Z6542,Z2689,Z2689⟩,⟨Z3613,Z7311,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,Z7364,(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R (R Z4865 u78 78) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1865,(R (R Z5604 u32 32) u96 96),Z1865,Z1865⟩,⟨(R u53 Z2722 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z248,Z3868,(R (R (R Z7563 u46 46) u64 64) u128 128),Z248⟩,⟨Z1157,(R Z4977 u79 79),Z1157,Z1157⟩,⟨Z2052,Z5721,Z2052,Z2052⟩,⟨(R u57 Z2917 57),Z6851,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z453,(R (R Z4426 u32 32) u96 96),(R (R Z7836 u64 64) u128 128),Z453⟩,⟨(R u90 Z1339 90),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2253,Z6022,Z2253,Z2253⟩,⟨Z3102,(R Z7027 u46 46),Z3102,Z3102⟩⟩,⟨⟨Z710,(R (R Z4745 u78 78) u79 79),Z710,Z710⟩,⟨Z1594,(R (R (R Z5436 u32 32) u91 91) u96 96),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6330,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3456,Z7189,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3725,Z7403,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4892 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1948 u46 46),(R (R Z5622 u32 32) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2754 53),Z6722,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z303,(R Z3984 u78 78),(R (R Z7642 u64 64) u128 128),Z303⟩,⟨Z1177,(R Z4998 u79 79),Z1177,Z1177⟩,⟨Z2076,(R Z5773 u106 106),Z2076,Z2076⟩,⟨(R u121 Z2944 121),Z6889,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4452 u32 32) u96 96),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1419 u32 32),(R Z5219 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2292 u106 106),Z6106,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7067 u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z771,(R (R Z4799 u78 78) u91 91),Z771,Z771⟩,⟨Z1723,(R Z5479 u91 91),Z1723,Z1723⟩,⟨Z2623,Z6410,Z2623,Z2623⟩,⟨Z3503,(R (R Z7226 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3782,(R (R Z7443 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1087,(R Z4909 u79 79),Z1087,Z1087⟩,⟨(R Z1975 u118 118),(R (R Z5645 u32 32) u96 96),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u53 Z2818 53),Z6755,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4047 u78 78),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1215,(R (R Z5019 u79 79) u106 106),Z1215,Z1215⟩,⟨Z2138,Z5811,Z2138,Z2138⟩,⟨(R u57 Z3000 57),Z6922,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4494,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1479,Z5247,Z1479,Z1479⟩,⟨(R (R Z2400 u78 78) u106 106),Z6194,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3337,(R (R Z7117 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,(R (R Z5520 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2667,Z6486,Z2667,Z2667⟩,⟨Z3582,(R (R Z7282 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z175,Z3830,Z7468,Z175⟩,⟨Z1116,(R Z4935 u79 79),Z1116,Z1116⟩,⟨(R u111 Z2014 111),Z5678,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2859,(R (R Z6792 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z389 1),Z4170,(R Z7787 u46 46),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R Z5048 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2220 111),Z5954,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R Z3050 u91 91),(R Z6967 u46 46),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z654,Z4674,Z654,Z654⟩,⟨(R u90 Z1531 90),Z5294,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6266,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3385,(R (R Z7157 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z940,(R Z4845 u78 78),Z940,Z940⟩,⟨(R u4 Z1831 4),Z5583,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2697,Z6562,Z2697,Z2697⟩,⟨Z3635,Z7323,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3645,(R Z7339 u46 46),(R u1 Z8 1)⟩,⟨(R Z967 u91 91),(R Z4850 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1838 4),(R (R Z5591 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2706,(R Z6586 u46 46),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z206 65),Z3839,(R (R Z7478 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R Z1127 u118 118),(R (R (R Z4956 u79 79) u91 91) u106 106),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2026,Z5694,Z2026,Z2026⟩,⟨Z2891,(R Z6814 u46 46),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z418 65),Z4252,Z7798,(R u65 Z418 65)⟩,⟨(R u90 Z1320 90),(R Z5055 u79 79),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u111 Z2226 111),Z5974,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R Z3075 u64 64),(R (R Z6981 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z663,Z4708,Z663,Z663⟩,⟨Z1553,Z5310,Z1553,Z1553⟩,⟨(R u111 Z2485 111),Z6286,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3417,(R (R Z7172 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,(R (R Z7376 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R Z4872 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R (R Z5610 u32 32) u96 96) u106 106),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2731 53),(R Z6674 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z258,Z3877,(R (R Z7587 u64 64) u128 128),Z258⟩,⟨Z1163,(R (R (R Z4984 u32 32) u79 79) u96 96),Z1163,Z1163⟩,⟨Z2059,Z5734,Z2059,Z2059⟩,⟨(R u57 Z2927 57),(R (R Z6862 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u90 Z469 90),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1349,(R (R Z5124 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2266,Z6042,Z2266,Z2266⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7038,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z719,(R (R Z4750 u78 78) u79 79),Z719,Z719⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z5441 u32 32) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2581,Z6354,Z2581,Z2581⟩,⟨Z3467,Z7194,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3756,(R (R Z7422 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4897 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1954,(R (R Z5634 u32 32) u96 96),Z1954,Z1954⟩,⟨(R u53 Z2759 53),Z6733,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4004 u78 78),(R (R Z7672 u64 64) u128 128),(R Z329 u79 79)⟩,⟨Z1182,(R Z5005 u79 79),Z1182,Z1182⟩,⟨Z2081,(R Z5779 u106 106),Z2081,Z2081⟩,⟨(R u57 Z2949 57),Z6902,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4458 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1447,Z5233,Z1447,Z1447⟩,⟨(R u111 (R u109 Z2325 109) 111),Z6130,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R Z3233 u64 64),Z7076,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4807 u78 78) u91 91),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1736,(R Z5501 u91 91),Z1736,Z1736⟩,⟨Z2645,Z6430,Z2645,Z2645⟩,⟨Z3536,(R Z7244 u46 46),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3791,(R (R Z7452 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1100,(R Z4919 u79 79),Z1100,Z1100⟩,⟨(R Z1998 u47 47),(R (R Z5650 u32 32) u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2833 117),Z6769,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4071 u32 32) u79 79) u96 96),(R (R Z7758 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R Z1230 u96 96),(R Z5028 u79 79),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2159 u46 46),Z5841,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3011 57),(R Z6928 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4564 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1495 u125 125),Z5262,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u111 Z2433 111),Z6214,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3353,Z7131,Z3353,Z3353⟩⟩,⟨⟨Z887,(R (R (R Z4833 u32 32) u78 78) u96 96),Z887,Z887⟩,⟨Z1808,Z5535,Z1808,Z1808⟩,⟨Z2672,Z6510,Z2672,Z2672⟩,⟨Z3589,Z7297,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3671,(R (R Z7352 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),(R Z4857 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1854 68),(R (R Z5596 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2713,Z6606,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z213 65),Z3858,(R (R Z7488 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1134,(R (R Z4964 u79 79) u91 91),Z1134,Z1134⟩,⟨Z2034,Z5700,Z2034,Z2034⟩,⟨(R (R Z2906 u118 118) u128 128),(R (R Z6828 u64 64) u128 128),(R (R Z2906 u118 118) u128 128),(R (R Z2906 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4366 u91 91),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u90 Z1329 90),Z5069,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u111 Z2234 111),Z5990,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3092,Z7004,Z3092,Z3092⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4737 u78 78) u79 79),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1567,(R Z5422 u91 91),Z1567,Z1567⟩,⟨Z2493,Z6302,Z2493,Z2493⟩,⟨Z3425,Z7178,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R (R Z7387 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R Z4883 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1913 117),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2742 117),(R Z6694 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3882,(R Z7601 u46 46),(R Z276 u78 78)⟩,⟨Z1167,(R (R (R Z4988 u32 32) u79 79) u96 96),Z1167,Z1167⟩,⟨Z2066,Z5747,Z2066,Z2066⟩,⟨(R u121 Z2933 121),(R (R Z6873 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z514,(R (R Z4442 u32 32) u96 96),Z514,Z514⟩,⟨Z1367,Z5135,Z1367,Z1367⟩,⟨Z2276,Z6062,Z2276,Z2276⟩,⟨(R (R Z3181 u46 46) u64 64),Z7053,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z730 u47 47),(R Z4761 u78 78),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R u65 Z1689 65),(R Z5457 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,Z6374,Z2602,Z2602⟩,⟨Z3472,(R Z7198 u46 46),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3761,Z7427,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4901 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1961,(R (R Z5638 u32 32) u96 96),Z1961,Z1961⟩,⟨(R u53 Z2763 53),Z6738,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z334,(R (R Z4012 u78 78) u106 106),(R (R Z7687 u64 64) u128 128),Z334⟩,⟨Z1195,(R Z5010 u79 79),Z1195,Z1195⟩,⟨(R u57 Z2091 57),(R Z5784 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2973 121),Z6908,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4464 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1470,(R (R Z5238 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u111 (R u109 Z2336 109) 111),Z6150,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R u111 Z3254 111),Z7086,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z4812 u78 78) u91 91),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R Z1760 u106 106),(R (R Z5512 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2649,Z6454,Z2649,Z2649⟩,⟨Z3547,(R (R Z7256 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3806,Z7456,(R u68 Z168 68)⟩,⟨Z1104,(R (R (R Z4924 u32 32) u79 79) u96 96),Z1104,Z1104⟩,⟨(R u111 Z2005 111),Z5662,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2843 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4096 u79 79),(R (R Z7768 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1235,(R Z5041 u79 79),Z1235,Z1235⟩,⟨Z2198,Z5855,Z2198,Z2198⟩,⟨(R u57 Z3015 57),Z6937,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z600,Z4599,Z600,Z600⟩,⟨(R Z1499 u125 125),(R Z5271 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z6234,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨Z3372,Z7137,Z3372,Z3372⟩⟩,⟨⟨(R u90 Z901 90),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1816,(R Z5549 u106 106),Z1816,Z1816⟩,⟨Z2679,(R (R Z6530 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3595,Z7302,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R Z7358 u46 46),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R (R Z4862 u78 78) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1862 68),(R (R Z5601 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2717,Z6634,Z2717,Z2717⟩⟩,⟨⟨Z225,Z3862,(R (R Z7530 u64 64) u128 128),Z225⟩,⟨Z1151,(R Z4968 u79 79),Z1151,Z1151⟩,⟨Z2044,(R Z5712 u106 106),Z2044,Z2044⟩,⟨(R (R Z2911 u118 118) u128 128),(R Z6844 u46 46),(R (R Z2911 u118 118) u128 128),(R (R Z2911 u118 118) u128 128)⟩⟩,⟨⟨Z436,(R (R Z4372 u32 32) u96 96),(R (R Z7826 u64 64) u128 128),Z436⟩,⟨(R u90 Z1336 90),Z5108,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2245,Z6006,Z2245,Z2245⟩,⟨(R Z3099 u128 128),(R Z7018 u46 46),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z706,(R (R (R Z4741 u78 78) u79 79) u106 106),Z706,Z706⟩,⟨Z1571,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1571,Z1571⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6318,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3441,Z7183,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3719,Z7399,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R Z4889 u78 78),Z1023,Z1023⟩,⟨Z1937,(R (R Z5619 u32 32) u96 96),Z1937,Z1937⟩,⟨(R u117 Z2748 117),Z6715,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z290,Z3886,(R (R Z7626 u64 64) u128 128),Z290⟩,⟨Z1174,(R (R Z4992 u79 79) u106 106),Z1174,Z1174⟩,⟨Z2071,(R Z5768 u106 106),Z2071,Z2071⟩,⟨(R u121 Z2938 121),Z6884,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4448 u32 32) u96 96),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R (R Z1415 u26 26) u32 32),Z5176,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R Z2289 u106 106),(R Z6086 u46 46),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3203,Z7059,Z3203,Z3203⟩⟩,⟨⟨Z760,(R Z4778 u78 78),Z760,Z760⟩,⟨(R u65 Z1703 65),(R (R Z5471 u91 91) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2610,(R (R Z6398 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3495,Z7220,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3776,(R (R Z7433 u64 64) u128 128),(R u4 Z155 4)⟩,⟨Z1076,(R (R Z4906 u79 79) u91 91),Z1076,Z1076⟩,⟨(R Z1971 u118 118),(R (R Z5642 u32 32) u96 96),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u53 Z2809 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4030 u78 78),(R (R Z7704 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1209,(R (R Z5015 u79 79) u106 106),Z1209,Z1209⟩,⟨(R u121 Z2125 121),Z5802,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u90 Z2979 90) 121),(R (R Z6916 u64 64) u128 128),(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4488,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1475,(R (R Z5244 u32 32) u96 96),Z1475,Z1475⟩,⟨(R u109 Z2377 109),Z6174,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3317,(R Z7103 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z819 1),(R Z4822 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1764 u106 106),(R (R Z5517 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2662,Z6470,Z2662,Z2662⟩,⟨Z3577,(R (R Z7264 u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3827,Z7462,(R u68 Z172 68)⟩,⟨Z1110,(R Z4932 u79 79),Z1110,Z1110⟩,⟨Z2010,(R Z5671 u106 106),Z2010,Z2010⟩,⟨(R u117 Z2847 117),Z6787,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4134,(R (R Z7781 u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5045 u79 79),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2215 u47 47),Z5864,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3036 121),(R Z6942 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u109 Z645 109),Z4656,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1510,Z5281,Z1510,Z1510⟩,⟨Z2472,Z6250,Z2472,Z2472⟩,⟨Z3380,(R Z7148 u46 46),Z3380,Z3380⟩⟩,⟨⟨Z926,(R Z4842 u78 78),Z926,Z926⟩,⟨(R u4 Z1825 4),Z5571,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2692,Z6546,Z2692,Z2692⟩,⟨Z3620,(R Z7316 u46 46),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,Z7365,(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R (R Z4866 u78 78) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,(R (R Z5605 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u53 Z2724 53),Z6654,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z249,Z3873,(R Z7574 u46 46),Z249⟩,⟨Z1158,(R (R (R Z4979 u32 32) u79 79) u96 96),Z1158,Z1158⟩,⟨Z2053,Z5722,Z2053,Z2053⟩,⟨(R u57 Z2918 57),(R Z6852 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4427 u32 32) u96 96),(R (R (R Z7839 u46 46) u64 64) u128 128),(R Z461 u26 26)⟩,⟨(R u90 Z1340 90),(R (R Z5118 u32 32) u96 96),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2254,(R (R Z6026 u64 64) u128 128),Z2254,Z2254⟩,⟨(R Z3103 u128 128),(R (R Z7030 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z711,(R (R Z4746 u78 78) u79 79),Z711,Z711⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z5437 u32 32) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6334 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3458,Z7190,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3726,(R (R Z7410 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4893 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1949 u46 46),(R (R Z5623 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2755 53),Z6725,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z304,(R (R Z3992 u78 78) u91 91),(R (R Z7651 u64 64) u128 128),Z304⟩,⟨Z1178,(R Z4999 u79 79),Z1178,Z1178⟩,⟨Z2077,(R Z5774 u106 106),Z2077,Z2077⟩,⟨(R (R u121 Z2945 121) u125 125),Z6892,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4453 u32 32) u96 96),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5220 u91 91),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2293,Z6110,Z2293,Z2293⟩,⟨(R (R (R Z3208 u118 118) u125 125) u128 128),Z7070,(R (R (R Z3208 u118 118) u125 125) u128 128),(R (R (R Z3208 u118 118) u125 125) u128 128)⟩⟩,⟨⟨Z773,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z773,Z773⟩,⟨Z1726,(R Z5489 u91 91),Z1726,Z1726⟩,⟨Z2634,Z6414,Z2634,Z2634⟩,⟨Z3505,Z7232,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3784,Z7444,(R u68 Z160 68)⟩,⟨Z1088,(R Z4914 u79 79),Z1088,Z1088⟩,⟨(R Z1976 u118 118),(R (R Z5646 u32 32) u96 96),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u53 Z2819 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4061 u79 79) u91 91),(R Z7737 u46 46),(R u4 Z351 4)⟩,⟨Z1218,(R (R Z5020 u79 79) u106 106),Z1218,Z1218⟩,⟨Z2150,Z5812,Z2150,Z2150⟩,⟨(R u57 Z3001 57),Z6923,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4498,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1481,Z5252,Z1481,Z1481⟩,⟨(R u111 (R u109 Z2428 109) 111),Z6198,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨Z3339,Z7123,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z5521,Z1788,Z1788⟩,⟨Z2668,(R (R Z6490 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3583,(R (R Z7286 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3831,Z7469,(R u1 Z176 1)⟩,⟨Z1119,(R Z4936 u79 79),Z1119,Z1119⟩,⟨(R u111 Z2018 111),Z5679,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2878,Z6797,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4202 u32 32) u96 96),(R (R Z7790 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R u90 Z1315 90),(R Z5049 u79 79),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u111 Z2221 111),Z5958,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3052,(R (R Z6970 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z655,Z4679,Z655,Z655⟩,⟨(R u90 Z1533 90),Z5296,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6270,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3386,(R Z7159 u46 46),Z3386,Z3386⟩⟩,⟨⟨Z941,(R Z4846 u78 78),Z941,Z941⟩,⟨(R u4 Z1833 4),Z5584,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2699,(R (R Z6566 u64 64) u128 128),Z2699,Z2699⟩,⟨Z3637,(R Z7328 u46 46),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R (R Z7342 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R Z968 u91 91),(R Z4852 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1848 68),(R (R Z5592 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2707,Z6594,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z207 65),Z3840,(R Z7479 u46 46),(R u65 Z207 65)⟩,⟨(R Z1128 u118 118),(R (R Z4957 u79 79) u91 91),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2030,Z5695,Z2030,Z2030⟩,⟨Z2892,(R (R Z6817 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4318 u32 32) u91 91) u96 96),Z7801,(R u65 Z421 65)⟩,⟨(R u90 Z1325 90),(R Z5056 u79 79),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u111 Z2228 111),Z5978,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3086,(R (R Z6991 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z664,(R (R Z4733 u78 78) u79 79),Z664,Z664⟩,⟨Z1564,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1564,Z1564⟩,⟨(R u111 Z2487 111),(R (R Z6290 u64 64) u128 128),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3418,Z7173,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R Z7379 u46 46),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R Z4873 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),Z6682,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z264,Z3878,(R (R Z7596 u64 64) u128 128),Z264⟩,⟨Z1164,(R (R (R Z4985 u32 32) u79 79) u96 96),Z1164,Z1164⟩,⟨Z2060,Z5736,Z2060,Z2060⟩,⟨(R u57 Z2929 57),(R Z6865 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4433 u32 32) u96 96),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1355,(R (R Z5125 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2267,Z6046,Z2267,Z2267⟩,⟨Z3158,Z7042,Z3158,Z3158⟩⟩,⟨⟨Z722,(R (R (R Z4755 u32 32) u78 78) u96 96),Z722,Z722⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R (R Z5442 u32 32) u91 91) u96 96),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2582,Z6358,Z2582,Z2582⟩,⟨Z3469,Z7195,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3758,Z7423,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4898 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1955,(R (R Z5635 u32 32) u96 96),Z1955,Z1955⟩,⟨(R u53 Z2760 53),Z6734,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z330,(R Z4008 u78 78),(R (R Z7677 u64 64) u128 128),Z330⟩,⟨Z1183,(R Z5007 u79 79),Z1183,Z1183⟩,⟨Z2082,(R Z5780 u106 106),Z2082,Z2082⟩,⟨(R u57 Z2951 57),Z6904,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4461 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1449,(R (R Z5235 u32 32) u96 96),Z1449,Z1449⟩,⟨(R u109 Z2330 109),Z6134,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7077,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4809 u78 78) u91 91),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1741,(R (R Z5509 u32 32) u96 96),Z1741,Z1741⟩,⟨Z2646,Z6442,Z2646,Z2646⟩,⟨Z3540,(R (R Z7247 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3799,Z7453,(R u68 Z165 68)⟩,⟨Z1101,(R Z4920 u79 79),Z1101,Z1101⟩,⟨(R Z2001 u47 47),(R (R Z5651 u32 32) u96 96),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2834 117),Z6770,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4072 u32 32) u79 79) u96 96),(R Z7759 u46 46),(R u68 Z366 68)⟩,⟨(R Z1232 u96 96),(R Z5036 u79 79),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2161 u46 46),Z5843,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3012 57),(R (R Z6931 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4566 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1496 u125 125),Z5264,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u111 Z2435 111),(R Z6218 u46 46),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3355,Z7132,Z3355,Z3355⟩⟩,⟨⟨(R Z890 u26 26),(R (R (R Z4834 u32 32) u78 78) u96 96),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z1813,Z5536,Z1813,Z1813⟩,⟨Z2675,Z6514,Z2675,Z2675⟩,⟨Z3591,Z7298,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3674,Z7353,(R u1 Z16 1)⟩,⟨(R u4 Z976 4),(R Z4858 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1857 68),(R (R Z5597 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2714,Z6622,Z2714,Z2714⟩⟩,⟨⟨(R u65 Z214 65),Z3859,Z7492,(R u65 Z214 65)⟩,⟨Z1135,(R (R Z4965 u79 79) u91 91),Z1135,Z1135⟩,⟨Z2036,Z5701,Z2036,Z2036⟩,⟨(R (R Z2907 u118 118) u128 128),Z6830,(R (R Z2907 u118 118) u128 128),(R (R Z2907 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4368 u91 91),Z7821,(R u65 Z428 65)⟩,⟨(R u90 Z1330 90),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2239,Z5994,Z2239,Z2239⟩,⟨Z3093,(R Z7005 u46 46),Z3093,Z3093⟩⟩,⟨⟨(R Z676 u46 46),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1568,(R Z5428 u91 91),Z1568,Z1568⟩,⟨Z2495,Z6306,Z2495,Z2495⟩,⟨Z3427,Z7179,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3715,(R (R Z7391 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4884 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2744 117),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3883,(R (R Z7604 u64 64) u128 128),(R Z279 u78 78)⟩,⟨Z1169,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1169,Z1169⟩,⟨Z2067,Z5748,Z2067,Z2067⟩,⟨(R u121 Z2934 121),(R (R Z6877 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z515,(R (R Z4444 u32 32) u96 96),Z515,Z515⟩,⟨Z1394,Z5141,Z1394,Z1394⟩,⟨Z2278,Z6074,Z2278,Z2278⟩,⟨(R (R Z3182 u46 46) u64 64),Z7056,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z731 u47 47),(R Z4764 u78 78),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R u65 Z1692 65),(R Z5463 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2607 u118 118),Z6378,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3488,(R (R Z7201 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3762,Z7428,(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),(R Z4902 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1963,(R (R Z5639 u32 32) u96 96),Z1963,Z1963⟩,⟨Z2806,Z6740,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z335 4),(R Z4016 u78 78),(R (R Z7696 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R Z1203 u32 32),(R Z5011 u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2093 57),(R Z5785 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2974 121),Z6909,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4465 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1471,(R (R Z5240 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u109 Z2339 109),(R Z6154 u46 46),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R u111 Z3256 111),Z7087,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R (R Z4813 u32 32) u78 78) u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1761,(R (R Z5514 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2659,Z6458,Z2659,Z2659⟩,⟨Z3550,Z7259,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3808,(R Z7457 u46 46),(R u68 Z169 68)⟩,⟨Z1105,(R Z4926 u79 79),Z1105,Z1105⟩,⟨Z2007,(R Z5665 u106 106),Z2007,Z2007⟩,⟨(R u117 Z2844 117),Z6781,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4100 u79 79),(R Z7772 u46 46),(R u68 Z373 68)⟩,⟨(R u57 Z1248 57),(R Z5042 u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2210 u47 47),Z5856,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3026 121),Z6938,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z602,Z4604,Z602,Z602⟩,⟨Z1500,(R Z5272 u106 106),Z1500,Z1500⟩,⟨(R u111 Z2444 111),Z6238,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3373,(R Z7141 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u90 Z908 90),(R Z4838 u78 78),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1817,(R Z5550 u106 106),Z1817,Z1817⟩,⟨Z2680,Z6534,Z2680,Z2680⟩,⟨Z3596,(R Z7303 u46 46),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,(R (R Z7361 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),(R (R Z4863 u78 78) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1863 68),(R (R Z5602 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2718,(R Z6638 u46 46),Z2718,Z2718⟩⟩,⟨⟨Z228,Z3863,(R Z7535 u46 46),Z228⟩,⟨Z1155,(R Z4972 u79 79),Z1155,Z1155⟩,⟨Z2046,(R Z5713 u106 106),Z2046,Z2046⟩,⟨(R u57 Z2914 57),(R (R Z6847 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z440,(R (R Z4421 u32 32) u96 96),(R (R (R Z7829 u46 46) u64 64) u128 128),Z440⟩,⟨(R u90 Z1337 90),(R (R Z5115 u32 32) u96 96),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2246,Z6010,Z2246,Z2246⟩,⟨(R Z3100 u128 128),(R (R Z7021 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z707,(R (R Z4742 u78 78) u79 79),Z707,Z707⟩,⟨Z1572,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1572,Z1572⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6322,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3445,(R Z7184 u46 46),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3721,Z7400,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4890 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1945 u46 46),(R (R Z5620 u32 32) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2751 117),Z6716,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z301,(R (R Z3922 u32 32) u96 96),(R (R (R Z7629 u46 46) u64 64) u128 128),Z301⟩,⟨Z1175,(R Z4993 u79 79),Z1175,Z1175⟩,⟨Z2072,(R Z5770 u106 106),Z2072,Z2072⟩,⟨(R u121 Z2942 121),Z6885,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4449 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1417 u26 26) u32 32),(R (R (R Z5209 u32 32) u91 91) u96 96),(R (R Z1417 u26 26) u32 32),(R (R Z1417 u26 26) u32 32)⟩,⟨(R Z2290 u106 106),Z6094,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R (R Z3205 u118 118) u125 125) u128 128),Z7062,(R (R (R Z3205 u118 118) u125 125) u128 128),(R (R (R Z3205 u118 118) u125 125) u128 128)⟩⟩,⟨⟨Z762,(R Z4780 u78 78),Z762,Z762⟩,⟨Z1706,(R (R Z5472 u91 91) u106 106),Z1706,Z1706⟩,⟨(R Z2611 u118 118),Z6402,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3498,Z7221,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3778,Z7435,(R u4 Z157 4)⟩,⟨Z1079,(R Z4907 u79 79),Z1079,Z1079⟩,⟨(R Z1973 u118 118),(R (R Z5643 u32 32) u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u53 Z2810 53),Z6748,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4032 u78 78),(R (R Z7722 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1211,(R (R Z5017 u79 79) u106 106),Z1211,Z1211⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5803,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 (R u90 Z2981 90) 121),Z6917,(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4490,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1476,(R (R Z5245 u32 32) u96 96),Z1476,Z1476⟩,⟨(R u109 Z2382 109),Z6182,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3331,(R (R Z7106 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z840 65),(R Z4823 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R (R Z5518 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2665,Z6474,Z2665,Z2665⟩,⟨Z3579,(R (R Z7271 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3828,Z7463,(R u68 Z173 68)⟩,⟨Z1113,(R Z4933 u79 79),Z1113,Z1113⟩,⟨(R u111 Z2011 111),Z5675,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2848 117),Z6788,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z384,(R (R Z4137 u32 32) u96 96),(R Z7783 u46 46),Z384⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5046 u79 79),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u111 Z2216 111),Z5865,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z3037 121),(R (R Z6945 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4668,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1520,Z5292,Z1520,Z1520⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6254,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3382,(R (R Z7151 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z935,(R Z4843 u78 78),Z935,Z935⟩,⟨(R u4 Z1827 4),Z5573,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2693,Z6550,Z2693,Z2693⟩,⟨Z3632,(R (R Z7319 u64 64) u128 128),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3691,(R Z7366 u46 46),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),(R (R Z4867 u78 78) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),(R (R Z5606 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2725 53),(R Z6658 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z250,Z3874,(R (R Z7577 u64 64) u128 128),Z250⟩,⟨Z1160,(R (R (R Z4980 u32 32) u79 79) u96 96),Z1160,Z1160⟩,⟨Z2055,Z5723,Z2055,Z2055⟩,⟨(R u57 Z2920 57),Z6854,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z462,(R (R Z4428 u32 32) u96 96),(R (R Z7842 u64 64) u128 128),Z462⟩,⟨Z1344,(R (R Z5120 u32 32) u96 96),Z1344,Z1344⟩,⟨Z2256,Z6030,Z2256,Z2256⟩,⟨(R Z3104 u128 128),(R (R (R Z7033 u46 46) u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z713,(R (R Z4747 u78 78) u79 79),Z713,Z713⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z5438 u32 32) u91 91) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6342,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3460,Z7191,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3727,Z7412,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4894 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1950 u46 46),(R (R Z5624 u32 32) u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2756 53),(R Z6727 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z310,(R (R (R Z3997 u32 32) u78 78) u96 96),(R Z7656 u46 46),Z310⟩,⟨Z1179,(R Z5000 u79 79),Z1179,Z1179⟩,⟨Z2078,(R Z5775 u106 106),Z2078,Z2078⟩,⟨Z2946,(R Z6897 u46 46),Z2946,Z2946⟩⟩,⟨⟨Z546,(R (R Z4454 u32 32) u96 96),Z546,Z546⟩,⟨(R u90 Z1435 90),(R (R Z5222 u32 32) u96 96),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R Z2294 u106 106),Z6118,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z3209 u118 118) u125 125),Z7071,(R (R Z3209 u118 118) u125 125),(R (R Z3209 u118 118) u125 125)⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4801 u78 78) u91 91),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1729,(R Z5493 u91 91),Z1729,Z1729⟩,⟨Z2635,Z6418,Z2635,Z2635⟩,⟨Z3527,(R Z7234 u46 46),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3786,Z7447,(R u68 Z161 68)⟩,⟨Z1090,(R Z4915 u79 79),Z1090,Z1090⟩,⟨Z1977,(R (R Z5647 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u53 Z2820 53),Z6764,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4063 u79 79) u91 91),(R (R Z7740 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1221,(R Z5025 u79 79),Z1221,Z1221⟩,⟨Z2151,Z5814,Z2151,Z2151⟩,⟨(R u57 Z3002 57),Z6924,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4528,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1484,Z5257,Z1484,Z1484⟩,⟨(R u111 (R u109 Z2429 109) 111),Z6206,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨Z3341,(R Z7124 u46 46),Z3341,Z3341⟩⟩,⟨⟨Z859,(R (R (R Z4829 u32 32) u78 78) u96 96),Z859,Z859⟩,⟨Z1789,Z5525,Z1789,Z1789⟩,⟨Z2669,Z6494,Z2669,Z2669⟩,⟨Z3585,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3833,(R (R Z7473 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R Z1124 u118 118),(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u111 Z2020 111),Z5687,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R Z2880 u64 64),Z6798,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4204 u32 32) u96 96),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u1 Z395 1)⟩,⟨(R u90 Z1316 90),(R Z5052 u79 79),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u111 Z2222 111),Z5962,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3072,Z6976,Z3072,Z3072⟩⟩,⟨⟨Z657,Z4683,Z657,Z657⟩,⟨Z1535,Z5301,Z1535,Z1535⟩,⟨(R u111 Z2481 111),Z6273,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3390,(R (R Z7162 u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨Z956,(R Z4847 u78 78),Z956,Z956⟩,⟨(R u4 Z1834 4),(R (R Z5587 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2701,Z6577,Z2701,Z2701⟩,⟨Z3641,(R (R Z7331 u64 64) u128 128),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35752 ok35752)
