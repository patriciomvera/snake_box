import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s31471 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3359103) (lf 155659) (lf 155659)) (node (lf 417827) (lf 8855355991966666555450) (lf 417827) (lf 417827)) (node (lf 14430134467) (lf 1022425976996937748) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 999913476820959258) (lf 811091) (lf 811091))) (node (node (lf 9887797112474236461060) (lf 138546787287045) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 94905178115550791936065562) (lf 1026932871938080844) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117015867454455960) (lf 1044959919260631078) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905641238745) (lf 990900782826569796) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2214797333) (lf 1135009369000722460) (lf 2214797333) (lf 2214797333)) (node (lf 1630279) (lf 1026943867054456916) (lf 1630279) (lf 1630279)) (node (lf 134705812644005) (lf 6936696424625011425292) (lf 134705812644005) (lf 134705812644005)) (lf 3408159)) (node (node (lf 10625756950164750401552) (lf 1135043453861691420) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 130306960629901) (lf 9150612004428334268512) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941731) (lf 6936804515414115024916) (lf 1941731) (lf 1941731)) (lf 3424599))) (node (node (node (lf 7158066364012550996100) (lf 136347495137287) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93091568025198314593337380) (lf 1026922976333430842) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511405016791359471638) (lf 1022425977131155478) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1859795) (lf 122060555943968) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 138547391594586) (lf 5436088337) (lf 5436088337)) (node (lf 1423205656064065564) (lf 1144026463994593356) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 140202833862863) (lf 124809469427768) (lf 140202833862863) (lf 140202833862863)) (lf 2072701)) (node (node (lf 1269787) (lf 1008919572671741980) (lf 1269787) (lf 1269787)) (node (lf 5973286983) (lf 1135043453861691476) (lf 5973286983) (lf 5973286983)) (node (lf 135805324288167) (lf 990873291411587086) (lf 135805324288167) (lf 135805324288167)) (lf 3424565)) (node (node (lf 15369412773) (lf 8412643138097551884340) (lf 15369412773) (lf 15369412773)) (node (lf 131405666967695) (lf 9372063007504822370404) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177957) (lf 7010456384819777716246) (lf 16175177957) (lf 16175177957)) (lf 3408225))) (node (node (node (lf 1630343) (lf 1144013270325116980) (lf 1630343) (lf 1630343)) (node (lf 9002857885867424645268) (lf 1035930175722438714) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 1022420479841370138) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114405) (lf 13153894448) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013723795) (lf 1080990363466727526) (lf 12013723795) (lf 12013723795)) (node (lf 17114325179) (lf 1144027563506171982) (lf 17114325179) (lf 17114325179)) (node (lf 123710025212065) (lf 124809469542470) (lf 123710025212065) (lf 123710025212065)) (lf 14093884496544902529086)) (node (node (lf 33537319477275) (lf 1008923970718318620) (lf 33537319477275) (lf 33537319477275)) (node (lf 15638077641) (lf 9150621006130030886998) (lf 15638077641) (lf 15638077641)) (node (lf 108807751456828358694338600) (lf 999887087736193038) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3244349)) (node (node (lf 7046832169) (lf 9298122882434240004148) (lf 7046832169) (lf 7046832169)) (node (lf 62127843434513) (lf 1022407284762116108) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735119) (lf 990900779739562006) (lf 8523735119) (lf 8523735119)) (lf 3309929))) (node (node (node (lf 7379454317793767374980) (lf 1035940073541779532) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8120639529) (lf 8855473085556978401338) (lf 8120639529) (lf 8120639529)) (node (lf 103971162662587912732344344) (lf 138003608764448) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 974935) (lf 108864268189756) (lf 974935) (lf 974935))) (node (node (lf 810731505810817156) (lf 1026919677798285340) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 13356277955) (lf 9372026966613175435342) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 1802339) (lf 843875) (lf 843875)) (lf 3260681)) (node (node (lf 4228128791) (lf 1080987063388209180) (lf 4228128791) (lf 4228128791)) (node (lf 12249124497688531386436) (lf 1080989262411497562) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9150666052579047833768) (lf 127552879132686) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490125)) (node (node (lf 15839232140) (lf 9371972909123995729972) (lf 15839232140) (lf 15839232140)) (node (lf 123709085556881) (lf 1130491476929937422) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992432) (lf 122056125841434) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 12550824099) (lf 927843783457488954) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 124809334915092) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023669) (lf 122060555894810) (lf 2023669) (lf 2023669))) (node (node (lf 1171471) (lf 139646433132551) (lf 1171471) (lf 1171471)) (node (lf 105015911276699) (lf 1135019264605585484) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558312547386998810) (lf 124807723647024) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1121531563521933496) (lf 118760544075846) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5972959257) (lf 963882476215304220) (lf 5972959257) (lf 5972959257)) (node (lf 98531217821732469624815622) (lf 1135030259721961556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229092) (lf 990893082486964236) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244321)) (node (node (lf 2617548835) (lf 8264979113515059462196) (lf 2617548835) (lf 2617548835)) (node (lf 44535523106831) (lf 9150666047623862812768) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056431) (lf 990895282047123476) (lf 2056431) (lf 2056431)) (lf 3211609))) (node (node (node (lf 565253) (lf 138546786828295) (lf 565253) (lf 565253)) (node (lf 101716973740197) (lf 1135009369000935482) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 124809469149206) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 11006246948) (lf 2007157) (lf 2007157))) (node (node (lf 14026940559) (lf 139646433181703) (lf 14026940559) (lf 14026940559)) (node (lf 12685107381) (lf 9371972922318135263308) (lf 12685107381) (lf 12685107381)) (node (lf 139653010940118) (lf 16845832248) (lf 139653010940118) (lf 139653010940118)) (lf 1711436586065690684)) (node (node (lf 50031738724379) (lf 1135020364117164060) (lf 50031738724379) (lf 50031738724379)) (node (lf 7047028805) (lf 1026938369496268886) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394310) (lf 5903633721598635327502) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359031)) (node (node (lf 15503532199) (lf 98962086985780) (lf 15503532199) (lf 15503532199)) (node (lf 122609439662223) (lf 9372026979807314968678) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980484325) (lf 7010483406417541988374) (lf 16980484325) (lf 16980484325)) (lf 3375461))) (node (node (node (lf 1384583) (lf 963872580610506757) (lf 1384583) (lf 1384583)) (node (lf 4228325399) (lf 1144016568389943354) (lf 4228325399) (lf 4228325399)) (node (lf 9076798002144061472918) (lf 138003608715290) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443547829) (lf 14899970096) (lf 16443547829) (lf 16443547829))) (node (node (lf 7748434236364146507923) (lf 1135039056553410672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819341473) (lf 1008919572671840334) (lf 12819341473) (lf 12819341473)) (node (lf 123709890961617) (lf 124809335406672) (lf 123709890961617) (lf 123709890961617)) (lf 1148555360443547838)) (node (node (lf 18143888187405) (lf 1117010363385823260) (lf 18143888187405) (lf 18143888187405)) (node (lf 6107537483) (lf 9298239994716249522262) (lf 6107537483) (lf 6107537483)) (node (lf 136904835915977) (lf 9529851918) (lf 136904835915977) (lf 136904835915977)) (lf 3547567)) (node (node (lf 15637749927) (lf 1035926877187555380) (lf 15637749927) (lf 15637749927)) (node (lf 62128917192721) (lf 1022431474018287628) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974511) (lf 118757322850326) (lf 1974511) (lf 1974511)) (lf 3375473))) (node (node (node (lf 2885787659) (lf 1144026464598868044) (lf 2885787659) (lf 2885787659)) (node (lf 12416622745) (lf 9150666026733141884986) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509769) (lf 16845635616) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114783975) (lf 118759872987196) (lf 17114783975) (lf 17114783975))) (node (node (lf 188435) (lf 1135006070465789980) (lf 188435) (lf 188435)) (node (lf 55530505183301) (lf 117653784674388) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892579) (lf 2056414) (lf 1892579) (lf 1892579)) (lf 3244301)) (node (node (lf 4228079631) (lf 1035953265466703900) (lf 4228079631) (lf 4228079631)) (node (lf 114912724082829) (lf 1080990361923141722) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007725) (lf 7231817312605183361044) (lf 1007725) (lf 1007725)) (lf 3490127)) (node (node (lf 16040386703) (lf 9150666023434607001652) (lf 16040386703) (lf 16040386703)) (node (lf 8855446076609906966728) (lf 124809334865934) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367919587536) (lf 999900282681229338) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 102263641554972) (lf 1204359) (lf 1204359)) (node (lf 31339638579237) (lf 8486430117691059191866) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308434414017740820) (lf 16845537300) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007219) (lf 10737811488) (lf 2007219) (lf 2007219))) (node (node (lf 1140973581) (lf 1080981567373705302) (lf 1140973581) (lf 1140973581)) (node (lf 1126003273486450842) (lf 8412679180088710447180) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 138553499295948) (lf 15235514416) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121530463204868280) (lf 14765654096) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12416393367) (lf 1035940071326973980) (lf 12416393367) (lf 12416393367)) (node (lf 7896134315035445444742) (lf 1135032458745249876) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 990900779068473356) (lf 1892455) (lf 1892455)) (lf 3309861)) (node (node (lf 12013838499) (lf 9371783757939645825076) (lf 12013838499) (lf 12013838499)) (node (lf 114912858300615) (lf 9372063005305799114848) (lf 114912858300615) (lf 114912858300615)) (node (lf 1126030764565872842) (lf 990896381558767636) (lf 1126030764565872842) (lf 1126030764565872842)) (lf 3359067))) (node (node (node (lf 1613957) (lf 139646432673799) (lf 1613957) (lf 1613957)) (node (lf 103916265447573) (lf 8412679170193105797178) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881943) (lf 15234940950) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121131061) (lf 14765293604) (lf 8121131061) (lf 8121131061))) (node (node (lf 1204243) (lf 1035953267681312868) (lf 1204243) (lf 1204243)) (node (lf 2072765) (lf 9372062994310682837068) (lf 2072765) (lf 2072765)) (node (lf 1843297) (lf 1044959920737026108) (lf 1843297) (lf 1843297)) (lf 1139548161054703804)) (node (node (lf 102264984453258) (lf 123151745450012) (lf 102264984453258) (lf 102264984453258)) (node (lf 13490512069) (lf 1135024762163773526) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 82472901722126) (lf 1908841) (lf 1908841)) (lf 3227961)) (node (node (lf 2751782949) (lf 1116991671688134708) (lf 2751782949) (lf 2751782949)) (node (lf 8781587041621250719886) (lf 9298276037806919712880) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2072813) (lf 10066722838) (lf 2072813) (lf 2072813)) (lf 3506533))) (node (node (node (lf 1384581) (lf 1026922978548154426) (lf 1384581) (lf 1384581)) (node (lf 4228177943) (lf 9150593969139103825978) (lf 4228177943) (lf 4228177943)) (node (lf 66526426882133) (lf 16845586458) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147495) (lf 990895284463042616) (lf 8121147495) (lf 8121147495))) (node (node (lf 29139004497941) (lf 1144052852273938439) (lf 29139004497941) (lf 29139004497941)) (node (lf 12752224440) (lf 1135020364117262414) (lf 12752224440) (lf 12752224440)) (node (lf 1013431976714764496) (lf 15235416144) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3260675)) (node (node (lf 10477894764999764770828) (lf 125351037190172) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13893214411) (lf 9372081014206750490710) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899593) (lf 999903580410855438) (lf 136904835899593) (lf 136904835899593)) (lf 3293509)) (node (node (lf 3959775267) (lf 1144013269855060020) (lf 3959775267) (lf 3959775267)) (node (lf 123709085573325) (lf 138003608600588) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718415) (lf 127553416003606) (lf 17114718415) (lf 17114718415)) (lf 3482023))) (node (node (node (lf 10403045515) (lf 6040485895) (lf 10403045515) (lf 10403045515)) (node (lf 16711622825) (lf 9372062984415078187066) (lf 16711622825) (lf 16711622825)) (node (lf 136903762043033) (lf 1022420480512458788) (lf 136903762043033) (lf 136903762043033)) (node (lf 66528440164409) (lf 127555966140476) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 963853893275631750) (lf 102260219002908) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 97926681079912863791333380) (lf 1144031961552699476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930430971973) (lf 7010429357724455305228) (lf 59930430971973) (lf 59930430971973)) (lf 3195157)) (node (node (lf 1288063580033433614) (lf 1144039658134208540) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 130306155323589) (lf 1117024657037197402) (lf 130306155323589) (lf 130306155323589)) (node (lf 1007727) (lf 6789122476433113088020) (lf 1007727) (lf 1007727)) (lf 3375445)) (node (node (lf 15973466254) (lf 9372062981116543303732) (lf 15973466254) (lf 15973466254)) (node (lf 8855446076609906933904) (lf 15234875406) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507124957392) (lf 103364428267546) (lf 132507124957392) (lf 132507124957392)) (lf 3219847)))) (node (node (node (node (lf 1597579) (lf 125353386082332) (lf 1597579) (lf 1597579)) (node (lf 33538930286629) (lf 9371873833230728282170) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106587159) (lf 1130491477466808342) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023603) (lf 999903581618815008) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 126452897726554) (lf 2214731789) (lf 2214731789)) (node (lf 68723570860085) (lf 9298122895628379537484) (lf 68723570860085) (lf 68723570860085)) (node (lf 16913244364) (lf 1022420481854636088) (lf 16913244364) (lf 16913244364)) (node (lf 1007675) (lf 1818844) (lf 1007675) (lf 1007675))) (node (node (lf 14563877013) (lf 1144026463994478620) (lf 14563877013) (lf 14563877013)) (node (lf 8486466157489704943750) (lf 1144040757645852756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214755541699262988326) (lf 1044956069225103372) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3260721)) (node (node (lf 10773132748219717271556) (lf 8855355988668131672116) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 131405666967751) (lf 9371981942711529554020) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194637) (lf 14765162516) (lf 7584194637) (lf 7584194637)) (lf 3490139))) (node (node (node (lf 581639) (lf 1116991671687872519) (lf 581639) (lf 581639)) (node (lf 6936804533563976614036) (lf 9298122885732774887482) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976631447) (lf 124804904910874) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852564565) (lf 14765309990) (lf 7852564565) (lf 7852564565))) (node (node (lf 10403094675) (lf 1135032459349426276) (lf 10403094675) (lf 10403094675)) (node (lf 8523341883) (lf 1008919572671791182) (lf 8523341883) (lf 8523341883)) (node (lf 193520556703776) (lf 15235317828) (lf 193520556703776) (lf 193520556703776)) (lf 1720444884832141422)) (node (node (lf 102264984453258) (lf 136347495596060) (lf 102264984453258) (lf 102264984453258)) (node (lf 14027399365) (lf 9150593984532266614870) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243881) (lf 999883789201260558) (lf 62129454243881) (lf 62129454243881)) (lf 3440955)) (node (node (lf 3288670245) (lf 8412679166894570913844) (lf 3288670245) (lf 3288670245)) (node (lf 1712209) (lf 1022398488668962828) (lf 1712209) (lf 1712209)) (node (lf 8523751535) (lf 990896381692985366) (lf 8523751535) (lf 8523751535)) (lf 3457383))) (node (node (node (lf 1646737) (lf 927853682484691020) (lf 1646737) (lf 1646737)) (node (lf 11437512784544167936022) (lf 8855464078357723643962) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 66526426865737) (lf 1022431475360464928) (lf 66526426865737) (lf 66526426865737)) (node (lf 8523800663) (lf 14899675192) (lf 8523800663) (lf 8523800663))) (node (node (lf 83418980732527781374738436) (lf 98961684070428) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12617973920) (lf 9371972923417646891086) (lf 12617973920) (lf 12617973920)) (node (lf 1013431976446263456) (lf 1044959922616074328) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3383707)) (node (node (lf 2214813719) (lf 138546787336220) (lf 2214813719) (lf 2214813719)) (node (lf 13893197963) (lf 1117015860944044122) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063176) (lf 118756785979406) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342663)) (node (node (lf 15906349197) (lf 9371954894725486215220) (lf 15906349197) (lf 15906349197)) (node (lf 123709085573265) (lf 1130485979371716622) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856913489) (lf 999887088541499418) (lf 62129856913489) (lf 62129856913489)) (lf 3424627))) (node (node (node (lf 42333143965709) (lf 126452897726548) (lf 42333143965709) (lf 42333143965709)) (node (lf 34638710399003) (lf 9371873843126332932172) (lf 34638710399003) (lf 34638710399003)) (node (lf 1008925627905540248) (lf 1022424878693253158) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543863466164280) (lf 122060556189758) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1677910037) (lf 1026922976333217820) (lf 1677910037) (lf 1677910037)) (node (lf 8412634141899923931268) (lf 131948912263252) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280612) (lf 6936669403027247153164) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326229)) (node (node (lf 6509830173) (lf 1144040757645852700) (lf 6509830173) (lf 6509830173)) (node (lf 130306155323533) (lf 1144050653250650202) (lf 130306155323533) (lf 130306155323533)) (node (lf 811051) (lf 8560009907512451268628) (lf 811051) (lf 811051)) (lf 3490133)) (node (node (lf 1466419) (lf 7896125300132025040954) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 1022407285298987028) (lf 6107603027) (lf 6107603027)) (node (lf 958515) (lf 8560145018799807512602) (lf 958515) (lf 958515)) (lf 3441021))))) (node (node (node (node (node (lf 548875) (lf 3383707) (lf 548875) (lf 548875)) (node (lf 12550840499) (lf 9150503897146556252218) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 1022431474555158548) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 114359544709146) (lf 811059) (lf 811059))) (node (node (lf 13758472331) (lf 138547391594580) (lf 13758472331) (lf 13758472331)) (node (lf 94905178124557991190806554) (lf 1035940071327039564) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 50033349713947) (lf 15235072038) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905641107641) (lf 14765555780) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3825410069) (lf 1144016568389681180) (lf 3825410069) (lf 3825410069)) (node (lf 56630151028807) (lf 1035951066443415636) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108474179749) (lf 990879888347234316) (lf 128108474179749) (lf 128108474179749)) (lf 3490079)) (node (node (lf 15100813465) (lf 1144050653250650140) (lf 15100813465) (lf 15100813465)) (node (lf 8707854109071898132676) (lf 9298185957018279116896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056429) (lf 990893083023835156) (lf 2056429) (lf 2056429)) (lf 3473751))) (node (node (node (lf 106501) (lf 136348502523932) (lf 106501) (lf 106501)) (node (lf 93091568025198314593337364) (lf 1035930175722389562) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104419557713690646) (lf 1022431474689376278) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1859763) (lf 14765260832) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 138546787336199) (lf 5436219409) (lf 5436219409)) (node (lf 12685107381) (lf 8412724216084984234060) (lf 12685107381) (lf 12685107381)) (node (lf 140202699579599) (lf 138003608961080) (lf 140202699579599) (lf 140202699579599)) (lf 1711436586065756268)) (node (node (lf 3959660571) (lf 1026933971449659420) (lf 3959660571) (lf 3959660571)) (node (lf 7047028807) (lf 1144050653250650196) (lf 7047028807) (lf 7047028807)) (node (lf 128108608413863) (lf 999880490666328078) (lf 128108608413863) (lf 128108608413863)) (lf 3473717)) (node (node (lf 8412526037914533249156) (lf 8855364995867386429492) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 122609439695047) (lf 9372081021903331885156) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980517101) (lf 990876590483390486) (lf 16980517101) (lf 16980517101)) (lf 3440993))) (node (node (node (lf 79791760605869320014184452) (lf 1144013269854748679) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 4228325427) (lf 1080966172667232314) (lf 4228325427) (lf 4228325427)) (node (lf 8191327264458147414166) (lf 1022431474957811738) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114357) (lf 13288128560) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161207443) (lf 1144040757645852679) (lf 14161207443) (lf 14161207443)) (node (lf 2089151) (lf 8265105228598277226574) (lf 2089151) (lf 2089151)) (node (lf 123710025179345) (lf 1044959921408114758) (lf 123710025179345) (lf 123710025179345)) (lf 140203773386943)) (node (node (lf 15944730714125) (lf 1026938369496236060) (lf 15944730714125) (lf 15944730714125)) (node (lf 15638143177) (lf 9298194958719975735382) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404901) (lf 87970459942926) (lf 132506789404901) (lf 132506789404901)) (lf 3277117)) (node (node (lf 7046897705) (lf 9371909858729212428340) (lf 7046897705) (lf 7046897705)) (node (lf 62128917192781) (lf 1022418279878557708) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 108861718052886) (lf 16175194343) (lf 16175194343)) (lf 3342697))) (node (node (node (lf 1138699) (lf 1135019264605519877) (lf 1138699) (lf 1138699)) (node (lf 8120639513) (lf 9150620990736868098106) (lf 8120639513) (lf 8120639513)) (node (lf 103972048106303450790821912) (lf 1044959918857977888) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17114800375) (lf 990906279847919676) (lf 17114800375) (lf 17114800375))) (node (node (lf 98966046916740) (lf 1035926877187244060) (lf 98966046916740) (lf 98966046916740)) (node (lf 13624729795) (lf 9298276019115222040654) (lf 13624729795) (lf 13624729795)) (node (lf 811075) (lf 1859804) (lf 811075) (lf 811075)) (lf 3293449)) (node (node (lf 4228128783) (lf 1117015860944044060) (lf 4228128783) (lf 4228128783)) (node (lf 12249124497688531386380) (lf 1117018059967332442) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9150666052578913616040) (lf 990874391325884436) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3408207)) (node (node (lf 129754989887628) (lf 8855473082258443518004) (lf 129754989887628) (lf 129754989887628)) (node (lf 132505178579089) (lf 124804099604494) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510795824) (lf 10335158298) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 12550824083) (lf 7896134307331279798330) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486623812) (lf 124809469132820) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056437) (lf 14765211674) (lf 2056437) (lf 2056437))) (node (node (lf 13892722831) (lf 139647037456468) (lf 13892722831) (lf 13892722831)) (node (lf 1126004373065261234) (lf 1144026463994544204) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12765696388194831515674) (lf 124807857881136) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1121531563521802424) (lf 14765572166) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5973155865) (lf 112156226453532) (lf 5973155865) (lf 5973155865)) (node (lf 98531217821735768226848774) (lf 1144037459110920276) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8707908163813707907236) (lf 990895281510252556) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3277089)) (node (node (lf 2885984291) (lf 8486340042399976734772) (lf 2885984291) (lf 2885984291)) (node (lf 12322920481182758551622) (lf 9298240000213807661152) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1958091) (lf 8560136008302017871892) (lf 1958091) (lf 1958091)) (lf 3227993))) (node (node (node (lf 1155205) (lf 138547525812252) (lf 1155205) (lf 1155205)) (node (lf 103915996995749) (lf 1144016568389894202) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748119) (lf 138003608682518) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389599349) (lf 103365099356196) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805715085) (lf 139647037456474) (lf 10805715085) (lf 10805715085)) (node (lf 16980091067) (lf 9371981929517390020684) (lf 16980091067) (lf 16980091067)) (node (lf 139653010940110) (lf 972880880249536572) (lf 139653010940110) (lf 139653010940110)) (lf 14020088513050675347516)) (node (node (lf 6107389979) (lf 1144027563506122780) (lf 6107389979) (lf 6107389979)) (node (lf 5973352521) (lf 1035945568885227606) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394278) (lf 7010438366023221690382) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408183)) (node (node (lf 15503515811) (lf 1008905279020630068) (lf 15503515811) (lf 15503515811)) (node (lf 131406606491791) (lf 9298276032309361573990) (lf 131406606491791) (lf 131406606491791)) (node (lf 15906676941) (lf 990879889018322966) (lf 15906676941) (lf 15906676941)) (lf 3391845))) (node (node (node (lf 1646727) (lf 963872580610506759) (lf 1646727) (lf 1646727)) (node (lf 3825524759) (lf 8412724206189379584058) (lf 3825524759) (lf 3825524759)) (node (lf 9076798001593970114710) (lf 1044959918455324698) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135043461982748852) (lf 1802288) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1220629) (lf 1135043454465704056) (lf 1220629) (lf 1220629)) (node (lf 12819308705) (lf 1026933971449757774) (lf 12819308705) (lf 12819308705)) (node (lf 123709890961569) (lf 124809469624400) (lf 123709890961569) (lf 123709890961569)) (lf 1148555359906676926)) (node (node (lf 33537319477269) (lf 1135024762163740700) (lf 33537319477269) (lf 33537319477269)) (node (lf 6107553867) (lf 9372026971011221946454) (lf 6107553867) (lf 6107553867)) (node (lf 136904835915945) (lf 101164599672846) (lf 136904835915945) (lf 136904835915945)) (lf 3178821)) (node (node (lf 12416524453) (lf 1080962874132348980) (lf 12416524453) (lf 12416524453)) (node (lf 101553310987325458780586000) (lf 1022435872064864268) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718439) (lf 122060555862038) (lf 17114718439) (lf 17114718439)) (lf 3408241))) (node (node (node (lf 9597722763) (lf 1144027563506122759) (lf 9597722763) (lf 9597722763)) (node (lf 16711622837) (lf 9298239979323086733370) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930391) (lf 1022408385884373028) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114783959) (lf 1044956072446328892) (lf 17114783959) (lf 17114783959))) (node (node (lf 712727) (lf 1144013269854748700) (lf 712727) (lf 712727)) (node (lf 55531042054213) (lf 1008923970718318676) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859779) (lf 15571116136) (lf 1859779) (lf 1859779)) (lf 3260685)) (node (node (lf 4228046863) (lf 1080989262411497500) (lf 4228046863) (lf 4228046863)) (node (lf 112713566560397) (lf 1117019159478976602) (lf 112713566560397) (lf 112713566560397)) (node (lf 893003) (lf 990876590349172756) (lf 893003) (lf 893003)) (lf 3211601)) (node (node (lf 12752044174) (lf 9298239976024551850036) (lf 12752044174) (lf 12752044174)) (node (lf 8265082710607389065360) (lf 124809469083662) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507124990184) (lf 101165404979226) (lf 132507124990184) (lf 132507124990184)) (lf 3473785)))) (node (node (node (node (lf 1335431) (lf 112159246352412) (lf 1335431) (lf 1335431)) (node (lf 31339638579221) (lf 8855364999165921312826) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308436063486509076) (lf 1022401787874983958) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056439) (lf 8560118000500578123808) (lf 2056439) (lf 2056439))) (node (node (lf 2214731791) (lf 1117010363385823237) (lf 2214731791) (lf 2214731791)) (node (lf 1126004372998078618) (lf 8486466156383682871372) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15034196172) (lf 127558583386160) (lf 15034196172) (lf 15034196172)) (node (lf 1024123) (lf 14899871824) (lf 1024123) (lf 1024123))) (node (node (lf 14563877015) (lf 1080976068271767580) (lf 14563877015) (lf 14563877015)) (node (lf 8486430125394151096454) (lf 1144039658134208596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 114358605185036) (lf 57731273252903) (lf 57731273252903)) (lf 3309863)) (node (node (lf 12013854883) (lf 918833285667848244) (lf 12013854883) (lf 12013854883)) (node (lf 122609573945547) (lf 9372081019704308629600) (lf 122609573945547) (lf 122609573945547)) (node (lf 1941613) (lf 104463537258516) (lf 1941613) (lf 1941613)) (lf 3391835))) (node (node (node (lf 122887) (lf 1026919677798285319) (lf 122887) (lf 122887)) (node (lf 101716973625493) (lf 8486466146488078221370) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 16845553686) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566565) (lf 11140464678) (lf 8389566565) (lf 8389566565))) (node (node (lf 1543675923) (lf 1080989262411497479) (lf 1543675923) (lf 1543675923)) (node (lf 16980091061) (lf 9372081008709192351820) (lf 16980091061) (lf 16980091061)) (node (lf 53332287299617) (lf 15235252284) (lf 53332287299617) (lf 53332287299617)) (lf 1139548160517701820)) (node (node (lf 10403070090) (lf 125351037141020) (lf 10403070090) (lf 10403070090)) (node (lf 14027399367) (lf 1144031961552732246) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243941) (lf 5903651735997144842254) (lf 62129454243941) (lf 62129454243941)) (lf 3277113)) (node (node (lf 3288670247) (lf 1135006070466052148) (lf 3288670247) (lf 3288670247)) (node (lf 8781650092566125297806) (lf 9372063014101892137072) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941709) (lf 990895282181341206) (lf 1941709) (lf 1941709)) (lf 3359079))) (node (node (node (lf 1646725) (lf 1080966174076698682) (lf 1646725) (lf 1646725)) (node (lf 7986274327) (lf 9298167921729048674362) (lf 7986274327) (lf 7986274327)) (node (lf 66526963769431) (lf 124805307564064) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147479) (lf 103366441533496) (lf 8121147479) (lf 8121147479))) (node (node (lf 46731190542357) (lf 837768490630152220) (lf 46731190542357) (lf 46731190542357)) (node (lf 104466222612640) (lf 1144027563506221134) (lf 104466222612640) (lf 104466222612640)) (node (lf 8302034753247350751392) (lf 120960775381080) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3416479)) (node (node (lf 10478020867438799962132) (lf 126450683035676) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 13758980291) (lf 1026943867054456922) (lf 13758980291) (lf 13758980291)) (node (lf 136904835899561) (lf 104463134605326) (lf 136904835899561) (lf 136904835899561)) (lf 3342661)) (node (node (lf 3959775243) (lf 8855446060660679245876) (lf 3959775243) (lf 3959775243)) (node (lf 132505178595533) (lf 1044959917515800588) (lf 132505178595533) (lf 132505178595533)) (node (lf 2089199) (lf 6936696432321592819738) (lf 2089199) (lf 2089199)) (lf 3506545))) (node (node (node (lf 13624270987) (lf 9060434004) (lf 13624270987) (lf 13624270987)) (node (lf 16711622809) (lf 9372080998813587701818) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930377) (lf 1022431475628900388) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528305946681) (lf 114361960628286) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 117657945956486) (lf 963872580610506780) (lf 117657945956486) (lf 117657945956486)) (node (lf 97926681115941660810297348) (lf 123151745499220) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 59930430971941) (lf 990873291277369356) (lf 59930430971941) (lf 59930430971941)) (lf 3227925)) (node (node (lf 1318945) (lf 1080990361923141660) (lf 1318945) (lf 1318945)) (node (lf 114912724033677) (lf 1135039055815114842) (lf 114912724033677) (lf 114912724033677)) (node (lf 909387) (lf 7010483405318030360596) (lf 909387) (lf 909387)) (lf 3391829)) (node (node (lf 130854635749518) (lf 9372080995515052818484) (lf 130854635749518) (lf 130854635749518)) (node (lf 8855446076609772716176) (lf 16845488142) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132506990739664) (lf 7969849208440028119066) (lf 132506990739664) (lf 132506990739664)) (lf 3375485)))) (node (node (node (node (lf 1335443) (lf 126452897726492) (lf 1335443) (lf 1335443)) (node (lf 33538930286613) (lf 963872580610719802) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106488855) (lf 124804636475414) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056419) (lf 104464342564896) (lf 2056419) (lf 2056419))) (node (node (lf 3288473613) (lf 131950321729626) (lf 3288473613) (lf 3288473613)) (node (lf 68723570860061) (lf 9371909871923351961676) (lf 68723570860061) (lf 68723570860061)) (node (lf 138553499295948) (lf 1022425979412856888) (lf 138553499295948) (lf 138553499295948)) (node (lf 2072827) (lf 15571058792) (lf 2072827) (lf 2072827))) (node (node (lf 12416458905) (lf 113255335444508) (lf 12416458905) (lf 12416458905)) (node (lf 1646665) (lf 1117024657037197396) (lf 1646665) (lf 1646665)) (node (lf 108203214782563297027211302) (lf 14765096972) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3309873)) (node (node (lf 10773348921001831055364) (lf 9150503893848021368884) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912858267791) (lf 9298240002412830916708) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389501029) (lf 14899380244) (lf 8389501029) (lf 8389501029)) (lf 3539291))) (node (node (node (lf 1171591) (lf 1116991672695062580) (lf 1171591) (lf 1171591)) (node (lf 9002857885867424759972) (lf 9371909862027747311674) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 137999044444186) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852564533) (lf 12348489776) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013707411) (lf 1144039658604183652) (lf 12013707411) (lf 12013707411)) (node (lf 8523341883) (lf 1080977167783460942) (lf 8523341883) (lf 8523341883)) (node (lf 1585320401054597152) (lf 1022431477910601798) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 14093884496544902529086)) (node (node (lf 102264984453258) (lf 138546787287068) (lf 102264984453258) (lf 102264984453258)) (node (lf 14564270277) (lf 9298167937122211463254) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642341) (lf 84671925010446) (lf 66528037642341) (lf 66528037642341)) (lf 3473723)) (node (node (lf 3825541157) (lf 8486466143189543338036) (lf 3825541157) (lf 3825541157)) (node (lf 53331750412365) (lf 1022399588180606988) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211023) (lf 999903580947726358) (lf 7584211023) (lf 7584211023)) (lf 3506535))) (node (node (node (lf 1384601) (lf 963882476215304197) (lf 1384601) (lf 1384601)) (node (lf 1515577) (lf 9150611983537613340730) (lf 1515577) (lf 1515577)) (node (lf 66526426865689) (lf 1022435873407041568) (lf 66526426865689) (lf 66526426865689)) (node (lf 1040503) (lf 104466221613116) (lf 1040503) (lf 1040503))) (node (node (lf 83418980840614172431630340) (lf 963869282075574300) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1597507) (lf 9371981930616901648462) (lf 1597507) (lf 1597507)) (node (lf 1013430876934635680) (lf 14496325720) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3178761)) (node (node (lf 2214813711) (lf 139646433181724) (lf 2214813711) (lf 2214813711)) (node (lf 927853687049044106) (lf 1135030259721961562) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9150666052579048063144) (lf 122060555796494) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375437)) (node (node (lf 12617810060) (lf 8486529193584326639668) (lf 12617810060) (lf 12617810060)) (node (lf 123709085556937) (lf 1022401787338113038) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695761) (lf 87971265249306) (lf 62129722695761) (lf 62129722695761)) (lf 3473779))) (node (node (node (lf 9887580933094851559428) (lf 131950321729620) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 94905178124558541550665770) (lf 963882476215369804) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117015867454570648) (lf 1022425978204897318) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 13872496543863466033208) (lf 14765506622) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214797335) (lf 1035930175722176540) (lf 2214797335) (lf 2214797335)) (node (lf 1026930679425286276) (lf 136347495645268) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076771388835266596) (lf 990876589812301836) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375389)) (node (node (lf 6509830161) (lf 1117024657037197340) (lf 6509830161) (lf 6509830161)) (node (lf 130306960629957) (lf 1144052852273938522) (lf 130306960629957) (lf 130306960629957)) (node (lf 614443) (lf 87970862596116) (lf 614443) (lf 614443)) (lf 3539285)) (node (node (lf 434227) (lf 918836584605384762) (lf 434227) (lf 434227)) (node (lf 6107619411) (lf 124804502257684) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 104463939911706) (lf 974947) (lf 974947)) (lf 3473789))))) (node (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (node (lf 12148170915) (lf 9298077849736501100602) (lf 12148170915) (lf 12148170915)) (node (lf 48933972369477) (lf 1022435872601735188) (lf 48933972369477) (lf 48933972369477)) (node (lf 679987) (lf 999917874867535898) (lf 679987) (lf 679987))) (node (node (lf 13758505101) (lf 138546787287047) (lf 13758505101) (lf 13758505101)) (node (lf 105016045559963) (lf 1080976068271833164) (lf 105016045559963) (lf 105016045559963)) (node (lf 1558312547387064394) (lf 16845684774) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 136904835801273) (lf 14899773508) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5972893717) (lf 927853678659469340) (lf 5972893717) (lf 5972893717)) (node (lf 56630687948871) (lf 1080987063388209236) (lf 56630687948871) (lf 56630687948871)) (node (lf 134705543946405) (lf 87970325725196) (lf 134705543946405) (lf 134705543946405)) (lf 3522847)) (node (node (lf 15100813457) (lf 1144052852273938460) (lf 15100813457) (lf 15100813457)) (node (lf 8707800064226900869260) (lf 8855473106447699329120) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941707) (lf 999900282278576148) (lf 1941707) (lf 1941707)) (lf 3490135))) (node (node (node (lf 172037) (lf 138546786828293) (lf 172037) (lf 172037)) (node (lf 93091568007182266614972436) (lf 1080966172667183162) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104419007622332438) (lf 1022435872735952918) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1728691) (lf 14899478560) (lf 1728691) (lf 1728691))) (node (node (lf 9731956877) (lf 138547525812314) (lf 9731956877) (lf 9731956877)) (node (lf 1548475) (lf 9150593979034708475980) (lf 1548475) (lf 1548475)) (node (lf 1144037465621446862) (lf 1044959920468590648) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 14020088513050675347516)) (node (node (lf 6107144219) (lf 1080977167783411740) (lf 6107144219) (lf 6107144219)) (node (lf 5436416069) (lf 1144052852273938516) (lf 5436416069) (lf 5436416069)) (node (lf 131407143297191) (lf 81373390077966) (lf 131407143297191) (lf 131407143297191)) (lf 3506485)) (node (node (lf 1368103) (lf 9150512901047276126260) (lf 1368103) (lf 1368103)) (node (lf 113813078204559) (lf 9150666050922397696102) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177933) (lf 999883789738131478) (lf 16175177933) (lf 16175177933)) (lf 3490145))) (node (node (node (lf 1187975) (lf 918836587491065914) (lf 1187975) (lf 1187975)) (node (lf 3825623079) (lf 1116994970223067194) (lf 3825623079) (lf 3825623079)) (node (lf 9076798002144061571222) (lf 1022435873004388378) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549861) (lf 13959299120) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013756563) (lf 1135039055815114757) (lf 12013756563) (lf 12013756563)) (node (lf 17114325179) (lf 9150548944137946316878) (lf 17114325179) (lf 17114325179)) (node (lf 123710025179297) (lf 15235334214) (lf 123710025179297) (lf 123710025179297)) (lf 1148555360443678942)) (node (node (lf 33537051025429) (lf 1035945568885194780) (lf 33537051025429) (lf 33537051025429)) (node (lf 1663051) (lf 9371981935014948159574) (lf 1663051) (lf 1663051)) (node (lf 136904835916005) (lf 90169483231246) (lf 136904835916005) (lf 136904835916005)) (lf 3309885)) (node (node (lf 11342766245) (lf 1008905279020679220) (lf 11342766245) (lf 11342766245)) (node (lf 53331750395921) (lf 1022420478901846028) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114734831) (lf 114359276273686) (lf 17114734831) (lf 17114734831)) (lf 3457387))) (node (node (node (lf 1006739467) (lf 1135019265209892940) (lf 1006739467) (lf 1006739467)) (node (lf 11511308765289616048152) (lf 9298194943326812946490) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048137830297584074776) (lf 10738229280) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130791) (lf 114361826410556) (lf 16712130791) (lf 16712130791))) (node (node (lf 98966248267908) (lf 1080962874132037660) (lf 98966248267908) (lf 98966248267908)) (node (lf 1613893) (lf 9372062995410194464846) (lf 1613893) (lf 1613893)) (node (lf 811043) (lf 2056412) (lf 811043) (lf 811043)) (lf 3326217)) (node (node (lf 1812127759) (lf 1135030259721961500) (lf 1812127759) (lf 1812127759)) (node (lf 12249124496039062568972) (lf 1135032458745249882) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909421) (lf 5903651739295679725588) (lf 909421) (lf 909421)) (lf 3440975)) (node (node (lf 129754989887628) (lf 9150620987438333214772) (lf 129754989887628) (lf 129754989887628)) (node (lf 132506252353737) (lf 1022431474152505358) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074449) (lf 7969822186842263846938) (lf 132507192074449) (lf 132507192074449)) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 837768498751226002) (lf 927843783860142138) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12544182333624451366932) (lf 1044959918052671508) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007267) (lf 14899429402) (lf 2007267) (lf 2007267))) (node (node (lf 927820697673220230) (lf 1026938369496236039) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9224227824150620029082) (lf 963882476483821644) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696388194831515674) (lf 124808529051696) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9187586568371679461560) (lf 14899789894) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10268893333) (lf 1008918473160097820) (lf 10268893333) (lf 10268893333)) (node (lf 127007486189767) (lf 1080989262411497556) (lf 127007486189767) (lf 127007486189767)) (node (lf 9003056068993060733092) (lf 103363488743436) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3195173)) (node (node (lf 3422855203) (lf 8855274923874838855732) (lf 3422855203) (lf 3422855203)) (node (lf 12322920481182758551566) (lf 9372026976508780085344) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1859787) (lf 103364025614356) (lf 1859787) (lf 1859787)) (lf 3277145))) (node (node (node (lf 1220741) (lf 139646432673797) (lf 1220741) (lf 1220741)) (node (lf 99517816152213) (lf 963872580879171642) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881991) (lf 1044959918186889238) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121131109) (lf 104464611000356) (lf 8121131109) (lf 8121131109))) (node (node (lf 14026940557) (lf 1117015861816655968) (lf 14026940557) (lf 14026940557)) (node (lf 1548469) (lf 9372026965513663807564) (lf 1548469) (lf 1548469)) (node (lf 1144037465621446862) (lf 124809335242812) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 139104664527069)) (node (node (lf 50031738707987) (lf 117653516222492) (lf 50031738707987) (lf 50031738707987)) (node (lf 7047094345) (lf 1080981565830021206) (lf 7047094345) (lf 7047094345)) (node (lf 9076843046387410583718) (lf 990874390923231246) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424567)) (node (node (lf 1035920284480454790) (lf 1026919677798547508) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8781650092566125297862) (lf 9372063008604333998182) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941733) (lf 999887088273063958) (lf 1941733) (lf 1941733)) (lf 3424613))) (node (node (node (lf 1187973) (lf 102263507599418) (lf 1187973) (lf 1187973)) (node (lf 4228276263) (lf 8486511182484352008250) (lf 4228276263) (lf 4228276263)) (node (lf 1777753) (lf 10335576090) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 1818672) (lf 2023543) (lf 2023543))) (node (node (lf 29139004465171) (lf 1144050653720461432) (lf 29139004465171) (lf 29139004465171)) (node (lf 12685090977) (lf 1080977167783510094) (lf 12685090977) (lf 12685090977)) (node (lf 123709890896033) (lf 1044959922079203408) (lf 123709890896033) (lf 123709890896033)) (lf 9408965512754617893054)) (node (node (lf 33537319477261) (lf 1144031961552699420) (lf 33537319477261) (lf 33537319477261)) (node (lf 6107521091) (lf 9298276023513268551766) (lf 6107521091) (lf 6107521091)) (node (lf 136905372803301) (lf 103363622961166) (lf 136905372803301) (lf 136905372803301)) (lf 3195205)) (node (node (lf 15637749925) (lf 1116991671688183860) (lf 15637749925) (lf 15637749925)) (node (lf 101553901283135817486237712) (lf 124809334849548) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040911055) (lf 14765178902) (lf 16040911055) (lf 16040911055)) (lf 3441009))) (node (node (node (lf 10403029131) (lf 117656804573268) (lf 10403029131) (lf 10403029131)) (node (lf 136901614280873) (lf 9372026955618059157562) (lf 136901614280873) (lf 136901614280873)) (node (lf 123709622509721) (lf 124805575999524) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577781975) (lf 14765490236) (lf 16577781975) (lf 16577781975))) (node (node (lf 118207768879251) (lf 918836583665713180) (lf 118207768879251) (lf 118207768879251)) (node (lf 55531042086981) (lf 1080981565829988436) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 78074720927756) (lf 1859747) (lf 1859747)) (lf 3326221)) (node (node (lf 1288063580436119574) (lf 1117018059967332380) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 121509793849485) (lf 1135033558256894042) (lf 121509793849485) (lf 121509793849485)) (node (lf 892971) (lf 999883789603913748) (lf 892971) (lf 892971)) (lf 3244369)) (node (node (lf 15973466278) (lf 9372026952319524274228) (lf 15973466278) (lf 15973466278)) (node (lf 8855378520966094717072) (lf 138003608616974) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1085498367919587536) (lf 990895282449776666) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3539321)))) (node (node (node (node (lf 1204363) (lf 113258757996572) (lf 1204363) (lf 1204363)) (node (lf 33538661834773) (lf 9150512904345811009594) (lf 33538661834773) (lf 33538661834773)) (node (lf 1761367) (lf 1130488178931875862) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 990895282852429856) (lf 2023651) (lf 2023651))) (node (node (lf 3288473615) (lf 1144031961552699399) (lf 3288473615) (lf 3288473615)) (node (lf 1548349) (lf 8855401037858544992332) (lf 1548349) (lf 1548349)) (node (lf 16913268957) (lf 1859632) (lf 16913268957) (lf 16913268957)) (node (lf 1040507) (lf 14765719640) (lf 1040507) (lf 1040507))) (node (node (lf 10805780629) (lf 1117004865827602460) (lf 10805780629) (lf 10805780629)) (node (lf 8486466154191170060422) (lf 1080990361923141716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798918) (lf 990910674673270796) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211569)) (node (node (lf 1351717) (lf 7896125296833490157620) (lf 1351717) (lf 1351717)) (node (lf 114912858300559) (lf 8855473108646722584676) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194661) (lf 107762072190996) (lf 7584194661) (lf 7584194661)) (lf 3440987))) (node (node (node (lf 188423) (lf 1116991671687872517) (lf 188423) (lf 188423)) (node (lf 134702591025317) (lf 8855401027962940342330) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415255) (lf 1022405086678351898) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566549) (lf 101166210285606) (lf 8389566549) (lf 8389566549))) (node (node (lf 1812111379) (lf 1080989263955099748) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 963883575726997582) (lf 1564735) (lf 1564735)) (node (lf 193520556769360) (lf 16845865020) (lf 193520556769360) (lf 193520556769360)) (lf 9335178535360133824700)) (node (node (lf 12483518610) (lf 126450682986524) (lf 12483518610) (lf 12483518610)) (node (lf 14564270279) (lf 8486511197877514797142) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755045) (lf 7010456380421731205134) (lf 66527500755045) (lf 66527500755045)) (lf 3359035)) (node (node (lf 3825541159) (lf 1144013269855010868) (lf 3825541159) (lf 3825541159)) (node (lf 8781650092566125265038) (lf 9372081028500401651824) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 103364159832086) (lf 1957999) (lf 1957999)) (lf 3408231))) (node (node (node (lf 1253521) (lf 1135009369605242938) (lf 1253521) (lf 1253521)) (node (lf 11437512784544570687526) (lf 9371954898024021098554) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 66526963769429) (lf 137999447097376) (lf 66526963769429) (lf 66526963769429)) (node (lf 991351) (lf 7969849224932702535736) (lf 991351) (lf 991351))) (node (node (lf 46732801187861) (lf 918833285130780700) (lf 46732801187861) (lf 46732801187861)) (node (lf 12752224416) (lf 9150593980134220103758) (lf 12752224416) (lf 12752224416)) (node (lf 1013431976714764448) (lf 124809335472216) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3449251)) (node (node (lf 10478020867438799962124) (lf 131948912263196) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13758980235) (lf 1035951066443415642) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803273) (lf 107761669537806) (lf 136905372803273) (lf 136905372803273)) (lf 3162439)) (node (node (lf 12684927117) (lf 9150593965840568942644) (lf 12684927117) (lf 12684927117)) (node (lf 123709085573321) (lf 15234859020) (lf 123709085573321) (lf 123709085573321)) (node (lf 1958095) (lf 7010483408616565243930) (lf 1958095) (lf 1958095)) (lf 3359091))) (node (node (node (lf 13624369291) (lf 125353251864660) (lf 13624369291) (lf 13624369291)) (node (lf 1116994424494424216) (lf 927853679062138956) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136904298930329) (lf 15235055652) (lf 136904298930329) (lf 136904298930329)) (node (lf 66527500640313) (lf 8560262132181328658494) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 117657878806662) (lf 102260621656092) (lf 117657878806662) (lf 117657878806662)) (node (lf 125907840344261) (lf 125351037190228) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139018789) (lf 81373255860236) (lf 57731139018789) (lf 57731139018789)) (lf 3277077)) (node (node (lf 2214830105) (lf 1117019159478976540) (lf 2214830105) (lf 2214830105)) (node (lf 130306960662733) (lf 1144046255204073562) (lf 130306960662733) (lf 130306960662733)) (node (lf 909355) (lf 990879888884105236) (lf 909355) (lf 909355)) (lf 3424597)) (node (node (lf 167129056083984) (lf 7600977394952135344186) (lf 167129056083984) (lf 167129056083984)) (node (lf 1728595) (lf 1022401787740766228) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 990896381961420826) (lf 974965) (lf 974965)) (lf 3391869)))) (node (node (node (node (lf 1597587) (lf 131948911755269) (lf 1597587) (lf 1597587)) (node (lf 31339638464533) (lf 102260621869114) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713788998) (lf 137998776008726) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056403) (lf 114359947362336) (lf 2056403) (lf 2056403))) (node (node (lf 5435957261) (lf 136348368306266) (lf 5435957261) (lf 5435957261)) (node (lf 68723570810909) (lf 1080976068271882316) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025162959) (lf 1022431476971077688) (lf 123710025162959) (lf 123710025162959)) (node (lf 2089211) (lf 15571075176) (lf 2089211) (lf 2089211))) (node (node (lf 14563942553) (lf 963883575726948380) (lf 14563942553) (lf 14563942553)) (node (lf 4899528773) (lf 1135039055815114836) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777095) (lf 14899314700) (lf 131407277777095) (lf 131407277777095)) (lf 3375413)) (node (node (lf 12148088997) (lf 9371864822732938641460) (lf 12148088997) (lf 12148088997)) (node (lf 131406606508239) (lf 9372026978707803340900) (lf 131406606508239) (lf 131406606508239)) (node (lf 7315693645) (lf 127553281785876) (lf 7315693645) (lf 7315693645)) (lf 3318163))) (node (node (node (lf 1237127) (lf 1135006071070359604) (lf 1237127) (lf 1237127)) (node (lf 9002857885867424759956) (lf 1008908577555562554) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 1022418280818081818) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852433461) (lf 12616958000) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161191059) (lf 1144039658134208519) (lf 14161191059) (lf 14161191059)) (node (lf 1040447) (lf 1117005965339295822) (lf 1040447) (lf 1040447)) (node (lf 123710025212121) (lf 1022435875957178438) (lf 123710025212121) (lf 123710025212121)) (lf 1720444884832141374)) (node (node (lf 18143888236565) (lf 139646433132572) (lf 18143888236565) (lf 18143888236565)) (node (lf 15638012101) (lf 9371972927815693402198) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738601) (lf 7010483402019495477262) (lf 66527500738601) (lf 66527500738601)) (lf 3506491)) (node (node (lf 7046766629) (lf 8855401024664405458996) (lf 7046766629) (lf 7046766629)) (node (lf 62127843434573) (lf 1022401787203895308) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735143) (lf 8560145016600784257046) (lf 8523735143) (lf 8523735143)) (lf 3539303))) (node (node (node (lf 1646745) (lf 963882476215304199) (lf 1646745) (lf 1646745)) (node (lf 3825639465) (lf 9298185936127558189114) (lf 3825639465) (lf 3825639465)) (node (lf 66526963769417) (lf 124809335013408) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986798679) (lf 107764756545596) (lf 7986798679) (lf 7986798679))) (node (node (lf 810731505810817156) (lf 98962086723612) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4765294659) (lf 9150666037728258162766) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 15235481688) (lf 1859683) (lf 1859683)) (lf 3211529)) (node (node (lf 4228128795) (lf 1026943867054456860) (lf 4228128795) (lf 4228128795)) (node (lf 1679437) (lf 1144037459110920282) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 14765113358) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3391821)) (node (node (lf 15839232164) (lf 8855464075059188760628) (lf 15839232164) (lf 15839232164)) (node (lf 132505178579145) (lf 1130488178395004942) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129454063665) (lf 999889287564787738) (lf 62129454063665) (lf 62129454063665)) (lf 3506547))) (node (node (node (lf 81000833945388945089052676) (lf 136348368306260) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 94905178124558541550665754) (lf 112156226519116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117012018962432152) (lf 1022431475763118118) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 113643491687329514818043960) (lf 14899724350) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3825410071) (lf 1080966172666970140) (lf 3825410071) (lf 3825410071)) (node (lf 1026932878448541828) (lf 138546787336276) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307766132933) (lf 999883789067042828) (lf 130307766132933) (lf 130307766132933)) (lf 3490077)) (node (node (lf 53328528777241) (lf 1135039055815114780) (lf 53328528777241) (lf 53328528777241)) (node (lf 121509793800333) (lf 8486529217773582450784) (lf 121509793800333) (lf 121509793800333)) (node (lf 109412288176133264657432618) (lf 1044916484390125588) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359063)) (node (node (lf 3959857203) (lf 8265060181606887161914) (lf 3959857203) (lf 3959857203)) (node (lf 6107586627) (lf 1022418280415428628) (lf 6107586627) (lf 6107586627)) (node (lf 974931) (lf 107762474844186) (lf 974931) (lf 974931)) (lf 3506557))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148170899) (lf 9371864826031473524794) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369429) (lf 120956211978260) (lf 48933972369429) (lf 48933972369429)) (node (lf 111830139851395718072385586) (lf 118757591285786) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 918813498284261508) (lf 139646903238740) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103916399648923) (lf 1117004865827668044) (lf 103916399648923) (lf 103916399648923)) (node (lf 1558312547387064346) (lf 124806918242352) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1121531563521933528) (lf 127556503011396) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3825475609) (lf 112155823800348) (lf 3825475609) (lf 3825475609)) (node (lf 98530627489893313900199942) (lf 1117015860944044116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229124) (lf 9395634188) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211553)) (node (node (lf 123156108083344) (lf 837768492777685044) (lf 123156108083344) (lf 123156108083344)) (node (lf 1695823) (lf 9150621011627589025888) (lf 1695823) (lf 1695823)) (node (lf 1958115) (lf 101165002326036) (lf 1958115) (lf 1958115)) (lf 3178841))) (node (node (node (lf 303109) (lf 138547391594524) (lf 303109) (lf 303109)) (node (lf 93091568025196665124454420) (lf 1116994970223018042) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110882003) (lf 124809334931478) (lf 122610110882003) (lf 122610110882003)) (node (lf 9224480056518695862450) (lf 127554087092256) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805715087) (lf 139646903238746) (lf 10805715087) (lf 10805715087)) (node (lf 16980091067) (lf 9371954907919625748556) (lf 16980091067) (lf 16980091067)) (node (lf 123160269340878) (lf 15235219512) (lf 123160269340878) (lf 123160269340878)) (lf 1711436586065756220)) (node (node (lf 32437539397643) (lf 1117005965339246620) (lf 32437539397643) (lf 32437539397643)) (node (lf 5973286981) (lf 1008923970718351446) (lf 5973286981) (lf 5973286981)) (node (lf 135805189808295) (lf 5682272792713718054926) (lf 135805189808295) (lf 135805189808295)) (lf 3522869)) (node (node (lf 10847144904496058220550) (lf 9371873829932193398836) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 122609439694991) (lf 9298240003512342544486) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974509) (lf 84672461881366) (lf 1974509) (lf 1974509)) (lf 3514795))) (node (node (node (lf 1253511) (lf 102263507550266) (lf 1253511) (lf 1253511)) (node (lf 3825623063) (lf 1135009369000984634) (lf 3825623063) (lf 3825623063)) (node (lf 9076770979996205891734) (lf 124809334964250) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549813) (lf 14496235568) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161240211) (lf 1135039055815114759) (lf 14161240211) (lf 14161240211)) (node (lf 12819341497) (lf 9298122896727891165262) (lf 12819341497) (lf 12819341497)) (node (lf 123710025113761) (lf 1022435876628267088) (lf 123710025113761) (lf 123710025113761)) (lf 1148555360443678910)) (node (node (lf 33537051025421) (lf 1080981565829988380) (lf 33537051025421) (lf 33537051025421)) (node (lf 5302231115) (lf 9150666042126304673878) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 91268994875406) (lf 136905372803303) (lf 136905372803303)) (lf 3350935)) (node (node (lf 12416524455) (lf 1026919677798596660) (lf 12416524455) (lf 12416524455)) (node (lf 62128917192777) (lf 1022425976460066828) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194319) (lf 990910675344359446) (lf 16175194319) (lf 16175194319)) (lf 3285391))) (node (node (node (lf 1812045835) (lf 1144026464464650316) (lf 1812045835) (lf 1812045835)) (node (lf 12416622761) (lf 9371981919621785370682) (lf 12416622761) (lf 12416622761)) (node (lf 103972048137830297449857048) (lf 15235022880) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712130775) (lf 990910677894496316) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 1116991671687872540) (lf 1237015) (lf 1237015)) (node (lf 55530505150531) (lf 9372081009808703979598) (lf 55530505150531) (lf 55530505150531)) (node (lf 1876195) (lf 1859806) (lf 1876195) (lf 1876195)) (lf 3195149)) (node (node (lf 4228079639) (lf 1144037459110920220) (lf 4228079639) (lf 4228079639)) (node (lf 121510062301387) (lf 1144039658134208602) (lf 121510062301387) (lf 121510062301387)) (node (lf 893027) (lf 6936669407425293664276) (lf 893027) (lf 893027)) (lf 3457359)) (node (node (lf 12819161231) (lf 9371981916323250487348) (lf 12819161231) (lf 12819161231)) (node (lf 132506252353681) (lf 1022435872199081998) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856721) (lf 990893083426488346) (lf 132507057856721) (lf 132507057856721)) (lf 3424633)))) (node (node (node (node (lf 1138823) (lf 98965106622492) (lf 1138823) (lf 1138823)) (node (lf 1482805) (lf 8265069188806141919290) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486623764) (lf 15234924564) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007251) (lf 127553684439066) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 1035945571099918422) (lf 1187857) (lf 1187857)) (node (lf 1126004373065261210) (lf 8265105227498765598796) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 139103322218701) (lf 124809065988144) (lf 139103322218701) (lf 139103322218701)) (node (lf 1121531562716496056) (lf 118761215164496) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10805780631) (lf 1026932871938015260) (lf 10805780631) (lf 10805780631)) (node (lf 127008023109831) (lf 1117018059967332436) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074083391570215076) (lf 104463000387596) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227941)) (node (node (lf 11208532131) (lf 9150422829054728552500) (lf 11208532131) (lf 11208532131)) (node (lf 12322920480632667160590) (lf 9298276029010826690656) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056395) (lf 7969849205141493235732) (lf 2056395) (lf 2056395)) (lf 3342681))) (node (node (node (lf 1351813) (lf 139646903238684) (lf 1351813) (lf 1351813)) (node (lf 103916265447589) (lf 8265105217603160948794) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653084887) (lf 10067140630) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121131093) (lf 118758262374436) (lf 8121131093) (lf 8121131093))) (node (node (lf 14027071633) (lf 1117015861950873696) (lf 14027071633) (lf 14027071633)) (node (lf 16980091061) (lf 9298276018015710412876) (lf 16980091061) (lf 16980091061)) (node (lf 139652943757518) (lf 138003474776124) (lf 139652943757518) (lf 139652943757518)) (lf 1139548161054703836)) (node (node (lf 50031738707979) (lf 6040485916) (lf 50031738707979) (lf 50031738707979)) (node (lf 7047159881) (lf 1117010363385856086) (lf 7047159881) (lf 7047159881)) (node (lf 9076870067985174806694) (lf 999881590177972238) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522871)) (node (node (lf 1384489) (lf 1080962874132299828) (lf 1384489) (lf 1384489)) (node (lf 8191291231262545068174) (lf 9372081023002843512934) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980484301) (lf 87970996813846) (lf 16980484301) (lf 16980484301)) (lf 3457381))) (node (node (node (lf 1253509) (lf 102263641817146) (lf 1253509) (lf 1253509)) (node (lf 4228276247) (lf 8855446063959214129210) (lf 4228276247) (lf 4228276247)) (node (lf 53332287348821) (lf 15234973722) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523817079) (lf 15570108464) (lf 8523817079) (lf 8523817079))) (node (node (lf 46731190509587) (lf 1144052852273938437) (lf 46731190509587) (lf 46731190509587)) (node (lf 104466222612640) (lf 1117005965339344974) (lf 104466222612640) (lf 104466222612640)) (node (lf 123709622460577) (lf 13959454800) (lf 123709622460577) (lf 123709622460577)) (lf 3162371)) (node (node (lf 33537050976269) (lf 123151745499164) (lf 33537050976269) (lf 33537050976269)) (node (lf 6107521035) (lf 9372062999808240975958) (lf 6107521035) (lf 6107521035)) (node (lf 132506789388457) (lf 990896381156114446) (lf 132506789388457) (lf 132506789388457)) (lf 3227973)) (node (node (lf 15637881001) (lf 1135006070466101300) (lf 15637881001) (lf 15637881001)) (node (lf 101553901350691461164236816) (lf 138003474382860) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1958119) (lf 14899396630) (lf 1958119) (lf 1958119)) (lf 3457393))) (node (node (node (lf 13624254603) (lf 6040485893) (lf 13624254603) (lf 13624254603)) (node (lf 136901614280857) (lf 9298276008120105762874) (lf 136901614280857) (lf 136901614280857)) (node (lf 136903762043081) (lf 1022418281489170468) (lf 136903762043081) (lf 136903762043081)) (node (lf 2039929) (lf 14899707964) (lf 2039929) (lf 2039929))) (node (node (lf 83573018345606) (lf 927843783054671900) (lf 83573018345606) (lf 83573018345606)) (node (lf 97926090784102505085681668) (lf 1135024762163740756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 6789068428839538032652) (lf 1876069) (lf 1876069)) (lf 3178773)) (node (node (lf 1288063580436119566) (lf 1135032458745249820) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 121510062301381) (lf 1144040757645852762) (lf 121510062301381) (lf 121510062301381)) (node (lf 909411) (lf 84672327663636) (lf 909411) (lf 909411)) (lf 3342673)) (node (node (lf 15973269646) (lf 9298276004821570879540) (lf 15973269646) (lf 15973269646)) (node (lf 8855446076609906966672) (lf 1044959917650018318) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507124990160) (lf 999902481704517658) (lf 132507124990160) (lf 132507124990160)) (lf 3187075)))) (node (node (node (node (lf 1335435) (lf 117656804573212) (lf 1335435) (lf 1335435)) (node (lf 29140480991253) (lf 9298086856935755857978) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587207) (lf 1022405086409916438) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023635) (lf 103364830920736) (lf 2023635) (lf 2023635))) (node (node (lf 5435957263) (lf 125353386082394) (lf 5435957263) (lf 5435957263)) (node (lf 33539064504349) (lf 9150548943038434689100) (lf 33539064504349) (lf 33539064504349)) (node (lf 138553499295948) (lf 2056240) (lf 138553499295948) (lf 138553499295948)) (node (lf 1007707) (lf 14899937368) (lf 1007707) (lf 1007707))) (node (node (lf 12416393365) (lf 1135019264605519900) (lf 12416393365) (lf 12416393365)) (node (lf 8486466157489772093574) (lf 1135033558256894036) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798886) (lf 122060555780108) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244337)) (node (node (lf 55528894308389) (lf 8412634130898297126964) (lf 55528894308389) (lf 55528894308389)) (node (lf 122609573945543) (lf 9298194966416557129828) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389533805) (lf 114359142055956) (lf 8389533805) (lf 8389533805)) (lf 3473755))) (node (node (node (lf 319495) (lf 1116991672560844852) (lf 319495) (lf 319495)) (node (lf 134702591025301) (lf 9150548933142830039098) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976631495) (lf 1130491477735243802) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566517) (lf 103365233573926) (lf 8389566517) (lf 8389566517))) (node (node (lf 10134659219) (lf 1117018059967332359) (lf 10134659219) (lf 10134659219)) (node (lf 516155) (lf 113255738146894) (lf 516155) (lf 516155)) (node (lf 193520556769312) (lf 16845881406) (lf 193520556769312) (lf 193520556769312)) (lf 2089087)) (node (node (lf 12483518602) (lf 131948912214044) (lf 12483518602) (lf 12483518602)) (node (lf 15638012103) (lf 8855446079352376918102) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642343) (lf 990876589946519566) (lf 66528037642343) (lf 66528037642343)) (lf 3391803)) (node (node (lf 7046766631) (lf 963869282344288308) (lf 7046766631) (lf 7046766631)) (node (lf 8781650092016033906830) (lf 9372081032898448162936) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211047) (lf 7969849206241004863510) (lf 7584211047) (lf 7584211047)) (lf 3424615))) (node (node (node (lf 1384593) (lf 1144016568860000314) (lf 1384593) (lf 1384593)) (node (lf 11437512784544570687510) (lf 8486529196882861523002) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 53332287332377) (lf 1022420480244023328) (lf 53332287332377) (lf 53332287332377)) (node (lf 8523800679) (lf 14765457464) (lf 8523800679) (lf 8523800679))) (node (node (lf 83417800140907063963435012) (lf 927840484519739420) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12752191648) (lf 9298167932724164952142) (lf 12752191648) (lf 12752191648)) (node (lf 1013431976714698912) (lf 124809469689944) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3514795)) (node (node (lf 10478020865789331144716) (lf 136347495645212) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13893198019) (lf 1080987063388209242) (lf 13893198019) (lf 13893198019)) (node (lf 136905372803241) (lf 108861181181966) (lf 136905372803241) (lf 136905372803241)) (lf 3211591)) (node (node (lf 15906152589) (lf 9298167918430513791028) (lf 15906152589) (lf 15906152589)) (node (lf 132506252353743) (lf 1022399588314824718) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 990879889286758426) (lf 1974385) (lf 1974385)) (lf 3391859))) (node (node (node (lf 1155085) (lf 125351037140999) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 7896134317226884448332) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570696) (lf 124805710217254) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872496543863466164312) (lf 118760007204926) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1253401) (lf 1008908577555300380) (lf 1253401) (lf 1253401)) (node (lf 918844288368394372) (lf 126450683035732) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280644) (lf 990874390789013516) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293461)) (node (node (lf 2214830097) (lf 1135033558256893980) (lf 2214830097) (lf 2214830097)) (node (lf 121510062301325) (lf 1135043453861691482) (lf 121510062301325) (lf 121510062301325)) (node (lf 811083) (lf 999887088138846228) (lf 811083) (lf 811083)) (lf 3473749)) (node (node (lf 1369155862660448272) (lf 918836584202731578) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 5839167571) (lf 1022405086275698708) (lf 5839167571) (lf 5839167571)) (node (lf 958547) (lf 999903581216161818) (lf 958547) (lf 958547)) (lf 3416479)))) (node (node (node (node (lf 1597603) (lf 131948911755271) (lf 1597603) (lf 1597603)) (node (lf 33538661720085) (lf 1008908577555513402) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419557713788950) (lf 1130504671606538262) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056371) (lf 118757993938976) (lf 2056371) (lf 2056371))) (node (node (lf 3288604689) (lf 138546787336197) (lf 3288604689) (lf 3288604689)) (node (lf 1423171021246464028) (lf 1117004865827717196) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 140202833862871) (lf 1022435875017654328) (lf 140202833862871) (lf 140202833862871)) (lf 2056379)) (node (node (lf 14564139161) (lf 113255738097692) (lf 14564139161) (lf 14564139161)) (node (lf 5436416071) (lf 1144046255204073556) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777063) (lf 127552744914956) (lf 131407277777063) (lf 131407277777063)) (lf 3391797)) (node (node (lf 15369314469) (lf 927840485325258804) (lf 15369314469) (lf 15369314469)) (node (lf 122609573945487) (lf 9298276031209849946212) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389501005) (lf 5903651740395191353366) (lf 8389501005) (lf 8389501005)) (lf 3375457))) (node (node (node (lf 1368199) (lf 1144013269854748677) (lf 1368199) (lf 1368199)) (node (lf 9002857884217955877012) (lf 1026922976333479994) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068439) (lf 1130504671874973722) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980582645) (lf 12751192112) (lf 16980582645) (lf 16980582645))) (node (node (lf 10403111059) (lf 1144039658738401380) (lf 10403111059) (lf 10403111059)) (node (lf 1564859) (lf 1135020364117213262) (lf 1564859) (lf 1564859)) (node (lf 123710025212113) (lf 124809335324742) (lf 123710025212113) (lf 123710025212113)) (lf 1720444884832075838)) (node (node (lf 18143888236557) (lf 117653784674332) (lf 18143888236557) (lf 18143888236557)) (node (lf 14564335817) (lf 8855473100950141190230) (lf 14564335817) (lf 14564335817)) (node (lf 108807456308923179341512744) (lf 990879888481452046) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522875)) (node (node (lf 3825606697) (lf 9150548929844295155764) (lf 3825606697) (lf 3825606697)) (node (lf 62128917192783) (lf 1022405085738827788) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927759) (lf 104463671476246) (lf 7449927759) (lf 7449927759)) (lf 3178857))) (node (node (node (lf 1646761) (lf 112159246467148) (lf 1646761) (lf 1646761)) (node (lf 8120639541) (lf 9371972912422530613306) (lf 8120639541) (lf 8120639541)) (node (lf 66526963769369) (lf 124809469231136) (lf 66526963769369) (lf 66526963769369)) (node (lf 974951) (lf 990900782289698876) (lf 974951) (lf 974951))) (node (node (lf 83572884127876) (lf 1008905279020367900) (lf 83572884127876) (lf 83572884127876)) (node (lf 5570601027) (lf 9298239990318203011150) (lf 5570601027) (lf 5570601027)) (node (lf 827491) (lf 15235530972) (lf 827491) (lf 827491)) (lf 3227913)) (node (node (lf 2214780943) (lf 1035951066443415580) (lf 2214780943) (lf 2214780943)) (node (lf 44535388872717) (lf 1035953265466703962) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150634525732254580904) (lf 14899331086) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457357)) (node (node (lf 15839035532) (lf 9150611980239078457396) (lf 15839035532) (lf 15839035532)) (node (lf 132506252353741) (lf 1022405085873045518) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992464) (lf 120956614213658) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3539315))) (node (node (node (lf 9887797105876965343236) (lf 136347495596039) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 94905178124558541550600218) (lf 1008918473160163404) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9150593986187843141784) (lf 138003608813606) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 13872496542763149099064) (lf 127556100358206) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 5972893719) (lf 1116994970222805020) (lf 5972893719) (lf 5972893719)) (node (lf 1026932878649892996) (lf 139646433181780) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 130307766132901) (lf 84671790792716) (lf 130307766132901) (lf 130307766132901)) (lf 3522845)) (node (node (lf 53328528777233) (lf 1144046255204073500) (lf 53328528777233) (lf 53328528777233)) (node (lf 130305886822541) (lf 8855464099248444571744) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958125) (lf 9932505108) (lf 1958125) (lf 1958125)) (lf 3408215)) (node (node (lf 483379) (lf 8486421110491804434490) (lf 483379) (lf 483379)) (node (lf 6107586579) (lf 1022420479438716948) (lf 6107586579) (lf 6107586579)) (node (lf 974899) (lf 108861986488346) (lf 974899) (lf 974899)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p31471 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb1436347998f323a7c360483b8dae1e621adc7f30d450d562cf82918d2a0a4435187f30db21e444008ec885230d2c2e086950bea17dc35c83ef090906ae3fb879283270a941aa89ef0356064c120818f106e07142dc883b0522082c32d8353133627342cb85b91e7e1ae2148c3450d2a1a7c14886c1100a1b4c3c98f1d13990d560c98241031e20dc2d681ab038a1a7c41d82ab0c8a1ad47a889a506b63d0c105859913360d4e1aa835300413d4634f835906ae008410582bf05153d0e0c982410356071415586450b5a1a7c35a83450b721a5432d8f43051e0ad435d81e1100201dc1b686d913361d6c1de83629e870d1434a8121139a1224756c6b907df0fbc3c9435b8d3e0a4403a81e106da0d6c36ac01d0265064e36a85b90d2a064c4cd8599068e27347a186d90fe613744f78f350d7217d435144dd855616c40ee4193939a1b541a585b30b721a5434f81ab034a20ec41b84dd0b220d541a986c11002201436c86d30fe61e4c7a88ead0326082c0104ead8d3e3ab27a8c29505563c9c4f74f1d8242122226ec5b909ba139c27489df13ca195c2998f1c9e9f3ccc4034f4d8bfa1ae27a5c4eb09da00827a4c6590d713d1e3fd875f8fa21d7a754c48f0b5e1aca36acea90da93d163f986d91e87200436046d58b720a9415e869f0516196c147812103f21a540d581a50d76201c40586d50dae1cb4381825504b60b3c0b981f1011205ba7a0c6330d493cf62f08f398fea1fdc3e54ea9934a196c7544f319d421f22754cea913ca3cc44ef8f3d1e713c162d98f049e730ad479c88010db21fcc27481ab0b2a1a5434f85910b6227bc31986a29e7f0d2434a8f349e7b0ad479c88050da61e4c1a289cd0d2a3a944d84f3b824a239a798c2b51e623ce279ac8050da61e4c40086d90fe61a8c2fb84849d53195c75482b51e72201c36a87b71e693ce62dc8f378d2a1aea79acea9056a195c27085b90d2a069428b853313be1aec798cf35100a0d143698f3113993cd60d581c49d53195c28885b90d2a069441d8f3503f218643128ea90416016c02f80ef057a3cdc36a88070d753cde270872d0f6e096428d80eb060226fc2258447093a120279ac69f05160a5432b85b90d2a0aac4f785970d523c8e3f98f1f8db2200435c41c589ce16b478241ab8356174c4f8865b1e4627bc0e281c90b6a06940d485c913ca27a478f86b90da6201c3fa86d50f6e3cd278ccf1910013cd62cb86930b6a161c2bf84e10a2e14cc4ef85090c521a8a791c1ab0afe3c8a799c7e90f6d3c8e1588f0883573c8c4e681ab0baa174c4d289f106963cca78ecf1d0a2d3cce4f28f1f0da63cc63c98f2f9d4e26c2796c2b11dd53cae182851a9e531ee43e887829e4f1a5c24285f70d4d3c961fb841c8d731a5435c4f2390763c5a78ec6951e393c860bc88e69e3f195c34a85b5100a1ae278ec7b70daa201c35c4f1b8f223c6640187f29e2f173c0d64f158b9e3bda789c7330dc31f1c3704f1185c20c4a120c02f038a063c0d142398472184412040bd817a02ec3134f0f84060a2a786c02d0c860392785c427085e189a77ec523066e3bf2784c1c503b90e8e1d182e306213c1e1d1855a9e0b1a7c2c84f038b9a3c061a885909dfb00fc77e40dd8172037277fc0b9022e037277ec1ad003e0c5221bc43b086e189a77dc333072e0fc2713c041066e018270ece270bba387277cc0870b660772386c7f10e193bd601f8ef49def071401f818f03593bd60d6800d00c11d563f787549de71a743318eec9de30f6c03046ab8db21fcc3554eef8d261cd439e86d90dae1fcc3cc8487091217dc2b586aa9ddb174c16186c69dd71a6c2d486450d613ba6138827300c11b0634a865b057a1b02773cee70d561fcc36c87350faa09ec2bc86069dcf159c2b6860704f63b963ec87e90e713b8e05b80e29dc3015423c4edf90061cd276ec69503fe196c1418ec10d753b6e401879e87df1b4c40243e987d201641f74ed98c221ac276bc69f054a0a3a39bc6950e6e1cf436986d7100a1e6435c857309113b562d882b103c13b4e2d784929da3137c176863906ca13ec03b819503c53b3e22784b49d9b139c2834ec98d2a17041a586b90bfa121275bc26b04792e960958282972b3a843cf42b39d6e2e945d482b3172a2e9c31f8eb38d3616c43584b958d2a0af45ca87f30db220047624b958d2a2e54353863516292e567648633172a16b47594ecb8d3e0a42764c6950d46164c2cd8eb317290ace5d482bd17521a541598a611d921b643f982a7174e0a5435386370552278a764c80117523b1e34a8ec58cb61af2159c29505662e9c75e89729d871a5435e86bf0bea15943524ebd8d2a048c75e86d90fe61a9c2fa85f90d7a09f4760c8051d7f1fdc39b4ebd8d2a1cd4400827d0bfe1af2159c69505661cdc39e86d30dae20143cc86950d7a1afc2fe857312e6048c2468b689d771a6c3584eb797520af45d4864f0d2a3ada159cebb052a09f40fe82b313c53aee09189729d730eec25a4eb78d7a200436c879f12e605e425b845516293ad634d85b10d693ace14a8973053a278c758c1a103b93abe34a87910f261b6436987f3100a1a8c2b286b89d5b122409082909d5707fc1404ea9841206b2753c6971d4b0fe42424ea385c20cc432082fa9d43200c4004e9f8dae202a2adc2e3063115662ac805f0ab5) (ReplayFast.packedGroup 6 0x142a287c4e70a1d1ad634d86b48d671a6c35946af8d361aba7ecc03b1fb13f363498fcc9f931a4c7e44dab805e36aa283c5a10a0d3e3e2d38f8e9d4700c475146df852a0b62367c6cf000d07de02186df0fc21c5c0fb407380e616427efc401080600827eece171cca12cc7344467820a00a42334fdb8b7a145a7ecc0a9072a3f3a7ebc0a9015a07bc7eacef703bd3f4e1c882e306253f4630686150d0d3f3e039808c9f9b1a5c34c8a469f9719042a686869f931a5c34a8b7a9f13199c2e384e90a8e3e227e3c04108851a4633384450c1e1a2a347c68f0c121a427e2c13d029233ea7e1c11302221a2a7e0c471088536ae0248013034534fe6eb8dab02ca34fa7dfc00f002204ca7dec5c707a617ba355c6930d553dce75087a89e831a4c7a047f59ee61fd27ddc60f08561a2a400c80310021aea7dcc6330b361a9634986a49f6f198c7cf4fb58cc63a7a7d9c34b1d4d3ec60a18c348d4f1a4c3534faf9af634140a18dda9ba7171c1eb85ee9a03151c2e185ea99f30fec24347678fa21d9a39ac7351a02050c6e94735827a052467c46ab8d561cd2233c40908cd3eb613582ad04713b9677286069f57127426c4c7f808631fc0404fa98b8e0f5c2f44fa581aa209a7cfc5c50d8d3e762e285ea9f2f170c2954f938cce11ac34347b78b9217aa283c4e70a0d1d963db87e90ec9141e320854d0a0d12962528f8f805600bc0ef47af8fa21eba615c5bd0a2930663f086df008530567c78042894b162425285ee97db010c7c981988f5b1eb43f487f897bb04440304bd9982a2fb45ee843d02b22f6260ac15f02b6305421e8c4897c3318461b8be1087a059460c47d78fee1f5c30344a59f3e3e7461586130c1612943458ee90b1232a601d803f03dd119e23380d919471e24378c7f10de1321638a81f688cf0c9c2334c7f8dce1b72619c709030112962528c2b87ce0f8c7cb44a58d0a155c25284c31f4a00f46158c330496328a619c03f18fd12967cb83d3094a00fc01e8ca91866092c64244a58d3a018423884a49f4f044c0774fa588ea3e8e1f380608e5b1fa43964fa18c761f663f487d90c0d1c7e3fb871e8dcf1fc43734f9f8b1217aa7cec6130b12182c2aa85e91f370cfc3434f99815e01827cbc49119c912962528ce89f2b1dc42074f938e1a1b727c8c4670dc3010c370878c9f1f3e3c36f478b8f163e3e3f0876c8e1f1f8438741378152018209ac137002a04d27c6c5c903e13e2e75386350ad61a8a246c27f1e7612327bfc20b04120d4a74fc69d0ba63a7a7bcc69703fe04ac5d284871e771cfc3a4879a9e5f1a7433485cb0d8d3b1634c82b91d893b6e25c87919db61e4236cc6611ef11b4e7c58f8d052a273434b8f7f131e1b4c4f886d90b261aa43f988030f223cbc1a589a5094626fc1fd8f3a9e5f3cbc4e64f8d9efe263c36989f10b0615fc16087a58f4a1b1a3c0c7e90f013dfe7bf8f8b8b6227ba3b4c7a70ed13e0e3a4873e9eff16cc4cd86991f061fcc4018791139a0d247bf47b98fa21ee27c4c30f0a513e1e3d084b69f0b3b7c3f94f838d32164c35186330b5a277a7c0c6991eff04ac2444ed98d3e3b627b9c7f70f413cae2708f2a8da70af47b987930da620147634f739ee6064c4f78f4d052a3df479389cc9efb1a5415e8ec49ef7195c2de86b89ef303ac12c4f77860a14527b9c121032627bc4e688359eb220d20c9c69f057e0a9c147828b0c22082c35889e903263dcc2bf81f31eeb01c40994f738d3e0a9c15f8ed99db20a2a358c5a30d613dc61a883829edf0cf40304f6d87f612127b0c6e100851cc63f087309e773cec2434f5387f6107a79fc69f1ea53b462d285e8906f16e41ad46d9854a1b623d2c61905151b6636c89ef139a1a7c3d2857f0b2616cc2d3899b13d220dc79f8f60906f0afc34f86cb1eaa27c23d2c69f106e0afc14582090f4a077416881cb03453a962dc86b88f4b0afc0ee82d105aa067c08d82748db327343d28e99091e3a944cd89b10f220d2436c875b0f520a9c77589df0b3a16c476847c58b9217ba2bec7c50af93dae2e481ec9ed303ac6e74f678cd61b12746c3051d193d7e31a89b09eb71b4c3fa4f278d2e200440286d90da61fcc3c98f270ad61aa2752c697091e266c4d883491d493cd634b83490b3e3cd27a6c69f057e0a3a1adc6971eb20d6c41a435986b21e021adc7910d721b642fa835a9e27200c3c848358d2e122424385731e991e967b38f131eb6273434b89d511ce05e441c88351cfa0b2c7af8e4d1cb21e944054f6791ce27540bc8e249e270a9c78946bf8d2a1afa7b2c05900ba061a7b1c7a109713d867a989f09ebf0ad41608ec513e13c862e086be9e273c844f789d51e260a947ad4f139e2639f27aec5c50d953c4e3498839106a0b044f88ec51c4a200416586d91c9a39643cf8f129e433c844ea4f5b856a3d6a7acc6931002201436c86d30fe61e4c7ac47a59e261b5e36b87a49eb71a7c1458619057a27c42e986cc9e2706fc25c84b701460cac08580431e2609927acc489090e15ac2fb86a29eaf02fc07a4f558b721b0223dc4971d3111de23b805d08f53d4e16086ca88931a7c33582c10d91110e224861708853d462e3859086b31fa4403435786b20d5c0104f438d2a1a8c78c86bb8d2a195c2de86ba8a37138428d4f1d89d21734187866d0a5d3b261a88f049d3f)) (q (ReplayFast.packedGroup 6 0x151434350b58cd2172c36250b3857e0a2a858c3fb0cb242be3158f239d5e12142b585731e461a8a856c63d0fb1428e31a902f1d5e121440290a2a15709ac3444eab8ff20c04755435986b2107a854c7a10f3e3d6c75086a3214f159435c50a59d421214851c5730d714286180841ca13f14c41808528a13b151484c509b9076121a84cc5cf0a51425e298844d0ced425678c86a4a127035414e84110d4a1de43fe50918cca15143438689089a09c420e83010a5214b42bf8f17031e1422847c2e106213fe680983bb1ff21ff2846c6a51f0a09f2845c2ed08160d843af8776a1131e143ea50658c56194c82184511d4e0c043ca90650a51421e31683fb08a23fa2814c48f205142163ec8795090941ee319907aa10711cc2a48686a10305646df507f9e761e4a83ec2c31e5d41ee2cd9006a0f31ff435150778812366a822d045100941d614e86a4a0e718d4809507185de1d1c021506f8b521914357506d866a0cdc343506b8fde41a633b90678efa1f8a832c7750a6219da17ac5ab05ea3b32831cf3720c31f5c402505f852a1a9282ec83b0fa940b62d4902c9fd30bb47f4505b9eb61f9282cc0bf20af0444077505587b21362829c1851dd141460e7855ca09f18b429a86789f0f40bc7c3504d8b62405a825c62b08aa40bc3f2867aa09306ac7d9438f86960fec3da87bb03561da43c2848b071e0594212504783563a9a822c1ab0909410e1fd84511d4e1074820c7810f2940fe08b80e0a07b40c4244473f85761cfc3c9503b83fa09f281cc57f1d9940de05e80e09df3167477c4fe99fd230aa81ac1a1047540ce40281ab185540c678d86a4a03f05e4092901ea05f06ac7ad87f6a05b1914766502b8cce016c238868f1eda1a2a814c5af0d5d409e038808ca04b174c7b34e8d862e3a32811c2c30d97174c3655021826a04ac703501f890e40763c884b6a03713dc80cc40b0ef21ec280bc2b11d75405624986aea027167c35150118cd63bb2807c2a71dd540363159008a017114474b50098b3e3fdc803cf1b0d4540162d78ebaa00717447b3500188aa12d27ffc0af030d3ff60ad84b89ff710b423f4ff98dae12d27fbc3fb1feb0d242424ff38ba212843624ff19c1a05646e74fef9a8605846984fed82e60b5a7f5c34b09093fa62058fe78ea61e527f2c313003a03ba7edc0bf01dd3eee31784550ced3e2e0928f79869212227bbc4430882100c0774f6d8c82157277cc2ed09ed3b9e22986769dbb198c75ec5d10d893aae3c0841c875f162c1d74cf985c20c5263fc4510ced30ae1a48ea697c3008c63f448d8d3212325ecc6931dcd2e965ec8be090070adc7bc47f78d263e2a3f8c02b1df11fbe32e8f768f4b1a743d247e985363af23f3c69917491f8615c8edc8fbf13847ed47dd8c2e3eea3edc4e1185507962d381e48fa3169c0ef47cf8d2a33e23e3c6971ed91ece1658e108a33138428c427f8d3209fa27bc4df09ed035e01280d68a2b138428a419b804e066a0ccc02703310bc601482f085df00a417742f380520bca03fc02300fd01ee011807a80fb008c03e40818046020206dc02501b5069e01b81a681b3009406c47ab8d323aaa184c03906110c1e01c8306861700e418546bd8d2a1af228bc4e10a2d1d763fb875c8ee71fdc3b947a78fee1eaa371c8030dc51df640187b28e9f200c3be472990061ca2003c7c7000d1bae3e386ea8e331f1c38c47498fc21d3a379c7e10de51cbe3a4872e8e4f1d2439347058e921c1237fc7490dfd1e163d387848ef31e9c3bc47618f4e1d82381c7a70e051bf63d386fc8afb1f442be47c38fa21f3a3bac7e90fcd1c863f487208ea71fa43ba47478e8e1d4a3e0c7470f851e3e3a3878e8edf1d1c3b747598e8e1d623cec79d0f811d163ce87448e371e7438d47138f3a1c4a388c79d0e211d363f8874c8d9f1fbc36746078fbe181a3eac7dd0c0d1b963ed86068dc71f5430340438dca010a36ec6e300851b6e36e80428da31b6c02140078da2001a7f1c2ed0b3a18e41b2807703c6065427d473f8e7e1d244068f368f270aec095827d0c0a1a5413f857b0bfe15d479b88050fee1e4c2454f218d2a3c8213dc69904f50a0e34c828284fb1a6413e42818d320a02351c6930d451aa634986a889131a5c24444858d2e1212243c697090d122e34b848a89f3137c27c44fb89be13ea7e9c0411fa53f3e01d8fce9f4f00f47d34fb78d3a3eda7cfc69d1f3d3e5e2748f969f7b16947de44a58d3612927aec69d1eb91ac634d86b09e7f174c79f4f678d3a3d9a78bc03f1e2d3c460208f109eaf00f47ab4ea98d363aa27f0c5c11e913c3e34f8f0e9e0f010478343a380820e8a77fc02d1dfd3bf60e48efc81bb00b406e4eed8d3a3bb20d6c03f03590c5602083148633010418c431380820c4a188c04106210c5e02083168ab701042ad46c98d3a1b22363c69d0d8d1b2e34e86ca8d8b1a7436246cd8d3a1b32149c69f0525021e015808681c700b407140df805a037a297c4e90a5d3b8e0168ee281e300f407840f5807a03d2079c03d01e5023601d808c81c300b407040ef807a03ba072c02d01c9142627385088a1b139c286452d89d214b2295c4e90a5514a62748528834700bc0d142f980620be217bc03105ed0bf601882fc85f700c417d42ff80620bfa145c69f05150a3634f828c851f1a7c147450b89ce) (ReplayFast.packedGroup 6 0x1b0289bc1ff056e44da88cc7312266146c88c517386923e0288ccb7314d60adc1619118a2671cc428d902322662ed28b8c2bf1e9a0a2c105916f826601c40f8513396e61a5c58e913322b227aa87bc3ef09112cfe15e80eb0f9e43dc0b647318a362cfc2878a4312aa04d40918e0c8e2f1c5c3988264a06b192481a450f967e146c79f850f16e945b63518f190d79143e15e865b12aa2be424c86350d7a20147ad91170d461a9c4e585930b360a542878b60a2c30a6c09490fc967f2cfc15e865b2146457e8b0911ea2af0fe4857513b88d6459259fd13b167e29b415b81ff025643f414d897e8a1f19240d0850f06fa078a59fd13b167e455c58f83f90d2625fc09284870f2a20ec3fe915ea2d70f448a9c351217b173485e513f8b5619247664b3fa276456458f83f913da18dc349897f024a0354243879510761d4c8a987fd081e199489f844d167d45a62bb8484a2ab121c092897ea277146c89d9154a233448c88c5155a246453e09a8e0ca277146c79f51218cc61b2288cc1351bed200e03580208d8b174c36247bb949e114c53446d9a246121a28dc51b1f9244ec3dd8b73176a2d2415e865b01d60fec88c879510761cb43c0880b084a1b0418085750b6a16f44018ba714d645644f581fb225e1b6431881a5176219942975119a2aa1f3a3ddd13b0a363f2424a84bd22322dd459682bd0cb603ac3dd8b710d7a201c3c08af907ee44223ddc9552242272c0fd863722d2453c32d91250f7619945b451698ff2201c83a85650d8144962de9129100e1b02890c2bd22c62da42de86c1100a3afc8ac8a4303fe0a6c87251198a3644ec7e484950982448488c50918c824242890c65b057a448489251638cca44f2890c2bd0cb644844a383fb22c6239416990af12f5458e8998936a2332d2c1fd866112fe049424387950f3620ec7c187fd227e4464075866107f6049424387950f023d4c1698bb308a22c7a169c2a304d60afc169513b8a36125424e913b16ea2dcc56690b7100a3d6c8b18954a2cf0afc16a47bba2521f645b484df0f762d828b1d16315f14596333913ca0eb18dc83a51638c6a457635386a3222e0a542c9859b13963ac45b0513b892a127428d913b176a2b7c85b834b100a06ac2449155824a25f289dc495093a146c89d912322aa2b844928a1305363bbc3c95155a2460d2c244879b10763e0c40590b712fe446688c8a6ca277125424e851b097a44ec2fb83f922aa458c492915d024a3d628b1c495097a146c24e913b07f20d2c8b18495097a146c24e913b07f220ec40590b7163d4556333913d22aa20ec55d834b22c712248b0c125126d45563fe880b163e1b0485b8565124a41d44d1513b9f9244ec3ca883b0ffa202c8aa915722ba42dc8afd159227d45768ab8ae122b70af435e5159857e42e28abc65b0caa2eca8aac667227a2cfc89f86c1216e15bc4d181fb0c6e1f6289fc97f13da07ec31b829d227e1f628a9c9ed175245460fd8637225142de2e086c0967f17d432d865f12fe27b45d4829d0d4a166c5ce87bb8c8242da28dc495093e128428d8b7316922b7c075866107f60d2c24287950e5a1e042128301060a2e9c3348f2f0b9614bc15a82c1034a29ac0ff82588a372cfc596851b0f754536331913c8f77290c15b8955026a048c1618dfa8a3719840758acd05823cbc5b485bf060a453428d87bb0f0a10948a7c3f715f14536160914b834a45262e981eca28703ac884c451083d441e0ff9108967f3bcc59f91430d264444882913b0f2a1e048838a69144a28d48a3c0eb228b11447a951438cc219545a34b3fa20a0b04797913b21722cfa8a0c59f206144fe2b386a4a27b190c135868aa2771214243834b024a249259fcb3f0d261e5441d87810ffa44ec0fd86370fb244a42b3907512e544ee59f89a3137a278c89cc0eb060a109259fc65f0cc22cfa89bc79b10763e0c40587e70aea1b0289ac12b1006121c2ba8798a2670fe432d81fb0c7a41868979061090944c60d08508a0c315cc2bb90610d8144be32d879510761f64405856f0d8144b6336852aa257196c851512989c2197c3ec5127856e29b2892d11f224704ac09288fca243049488fcf590d79447615b81ff223704ac141857b1f01446615b81ff053609f288bc29d0c6e1a9a88ac1c51efe0a2a883c12b03fe441a889c7410de6035a888c62b0c6a2c6a887c6e30fe544360ff86d8a0971954825510b8c56404a884c1fb1319441e40184870af2417275bc6431d6d44161fd83f915d9440e07586611ea5440615b90ff83fe09f287eceef04f943ee08980f2a1f30adc0958dfaa1ef1c143cd50f5a1ea27ac14b8a6aa1eb0a7414d898c9b7b03ac6de50f380ae016c0c350f18afe1e92877c611051543b62e987a4a1d7046c0c3805704e943a678d8488a1cf01541f950e5824609f2871c203047943861428134a1bf043c07750dd8de21b6a86dc1a121b316b428750d780aa120286ac2c12171434e31a90131e3630aa868c1fd0501433e2ea8590a19b096c33d50cb8cb2113c35e8b95096d1fa615d87e8a193080c31342138ea61dd43ec840f042619ea1e6c32d038630541e650c79076202c35e50af8c9e42ba862c80521873d6c35150c18b3618cc35150a387f2428a85fc11b00c14276332909ca17b0c3c1d650a9a15212da85dc2a71d6542e61518f0ea16f))) (q (q (ReplayFast.packedGroup 6 0x193c91a84b6a54f0fec2454f5d85823d72952cee900c2155c347526385da498a85ec35107a642f278fcf1f0fc54a8e2e185470bd11eee2f881950f753e1e22a8f86a54317149414f238cb20fec7915141a2823fda2f9c3fb253117c62f9857f0be14a7e2d283df0bd14a7627087eea537186487852998d463c6c7f547918f22400294bc65308a64a56351905b0ced4a4e0fd86610dc53ff61df834b0b76165c35187fb0fe61ff43b38f130dae0e347fe8488a0d716ec270853720d54a4608880f28efb1df43f9528f8ff61f0c2ef512185824482946c30f0cda1102619cc1918654a2e2d681e0a51343147f052878a62177a942c53b0ced3c0e2748f02a0ef3a1483b8e96a5070b043635281900e1dd433b527fa48613e293ec6e900f51c5604d81f500f61b9c38a527ba48619da38fc71f0fc949e615885b10d6549de79b857504f5101e39087750fb2088c203867aa4eb1dd43e652738a8649c62e185e8a4df17147b3526d8dca1ebc27c526b893e42d2934d1c51e6d499e25090b4a4cb128476e52618f5e1e5a1b2d26106c9498e27b836124c31d843d8525f867a0bfa92ec1fb0dc5496e2a2868ca4b30c147f0880924af1d9c1c552558b7216641e185dea4a716bc8c44f318b72193c29d8f311e6d49460e6855ca49f186411d524d8b2e1aa291ed23d1011492e0d085ad03b949263d387caa3bf477c40352478a7613e49218678a48b14ec27b52438f4e1f928cbc7af232d49067508f36a47f0a6c354523d8f86178291dc1211d9548e62cb86a2a46f18dc14c86a4a46b2e5435c52338b2e48c631b86a2a45f16cc1c1522d878612d2898c5ad22613cc679885de9fbf18d435142b385662e12076c01b002a03b47ef522b817a4852914c0f1244f030c0608626a44b01ac05280870c06488e1a885d524154886204921f8166036a90ec57f0b160e121c0c38106da164290dc00505e148661048ecaa42f0c7416e80d924120bba90ac11501bd484e08881c704e913f617d82f70b563c021b8c4fd06e20be2908c14901b1483e2d0855e876b102416e82ee875f0ebc1da520d8b961b32376c2ef0e8e1bb2905c5b30b2148263a386f8a40f177474e5205817e3e9a79ec5971e79480e1918c18a40316140ee43798c8e1ad21b4c36906f216428ffc1bb004e00d407e8f60a3fb073c1a186850ac547ee28182faa3f3031431351f7816603628fac191034547ce28081a2a3e3140c2b151ef81ae000403d51ed8172037a8f5c46b01e147a605a814301b1479e1cb843d062147960368086a3c70b8467c854505f5180e03580a5011917ee2fd860323c33cdc760827a9e7b3cf43514f6f80623dba8efc7750cf1477631c863b0c5a26c28edc3fb07ee2bf28ecc65308a610728ebc62d0c9e19e43f587e30f5e3a8427b91d58aca3cda8e9c6970d2a2de28e8c6e30fc5473e0ff8bd8a39b17fc13d51cb865633328e4c7110db9471e82d86a69fbf3f7c22250938c6e424a67cc33119f147163ba8806a387196c8b651c1823203928dfc11d08f201640c351bd854e41348ddc6111d9546e61058ecaa36f3c6435351b5821e03ca8d9ce5b0596394a8d8c06d0265143e85d850e8a373b4c75d450f8a36143c5b94d3d82ca34f28d7c721044546b606a8222a3570a4c10580f4a11313848444e9f858a3a7c30c8292a35318ac35351a787ee450a8d2c44f096d468e2ce9174a3431bac37a519f86920d928cec0d5082146667b09198a337202c7be50ed858a43b28ccc78d08c5464e2cf86a8a31b02fc07851558bfa15cc242512383f6095a39ac80b0ffa1afc35e85650bea1a8a398c0eb04ad1b66327916c8a37146c39890bb22aa130424786d90f2e1e543af875323260ac441d880b0f363e0c3ca87530f2e1d7c09a91231dd6463451288fd140229641fc83490e69464e09a8b1f155a25fc1fc834905623bac5ce87358c721674176841106ca01dc0a78734a2ab42ec8c991552246124c24384890b5e17f41fc85732312289449b89af052e1cfa8c9d0bb092616bc8c482b1092616bc891879b1f061e543a98ebb0c5218fc8c991992336467c5278a2502f20fe48ce519f852e1e4a8cec79b0dfe1e543a980d5081e054c14b8a4f08aa29a28cdc83b10161e6c7c1918d11f9466641d880b0f363e0c8c6898ca17742ec30882bf21e1455658f83f922a9465e0ca84f8a32b1734336830f0a51464e5c68b1f13da2ecc1fc8455081e464606a897ea23307ec3ec46d9a232127436c518f824a121a8c6c2bb0d7e1af42ba85ff050543c6152828a9d6718d435347bb8a6213e228dc51b21de1eec88c84a30db31b640959105090d1b6651a83fb0db11eee28d879b1f061eec15b81ff025609f414a8eed0c123aca3ddc7950f021cb428d90ef21e2128c25085d1146a03ac33083fb083e11343dd86630c7e1a2c8a686c704b6441c15a8256a1e31e543c0851b21de43c424f8a25146a441433091431de629a2878d011094d43be16082a721de43c475d518b8ca21f628c4c647055e3aea8c3c56d0501461614d829911c9460e2b686a4a30304ac1405119a23204ac5128fb3142545fe4bd917d963645ee092917987f2121a8bbc5d3058a1b328bac2ed09f544ce0d0823ea233121c24483f906962aea143c2870c4d1cc63988b73226629ac15b81ff025644645da9137091215ec2b987e71d82) (ReplayFast.packedGroup 6 0x16bc35a431786660e5c18b5361867a4d8211bc23704694eae2ea86028a5b19b429653a9806a03fc60c53a78c8214220f4c1e900e54e96054839f204d4e8e2ea83b08a07140c0d153a1821630629cfc5a70bd94e76373937ea73702b41bb91e48e3315fc0ee470b8e321c2a1f9c0750b210e6605783f2862714741cc8312840b08140105399873e02a41f553978b8e0d449cac5a50b213e660878f98a72719ac7cf50c98d3e43229c8c34706c14e3e83a81fb221d4e3630786170d151f7622186670fba11029c5c4eb09d2188430a844127130ccc18948778b5221da293c52703c14e1e10182a31d6d4e160539026a7070a5c13e506b8cba114483553818b2e48da8fbc0f923ed03c621e80f08f1b3d843c68464a65b028461951f986224cb418a40c7818e47e29bfc065012201f29bec369010d4dee0539336a6f300e461953778752180a9bac0d91946118a9b9c75900854dc62608135058212a2980c0ad26014dbe1cf80a901194db6374807d06ba0bda9b5c4cb26d30474240536586864d929b3c20f01b54d9608e9322a6c7147c2e48560a6c3140c2af535f8a2206b2959d2b303014d7629181aca6b7050c9a45359867a0bea9abc33706294d5629281a2a6a70df40435351823e1a141a1847ca69f02ac043534d85c20cc417b534b813a0d7c03e534980ce01f29a3c66b09461b329a2c31f060d4d0e0e78060a68316141db533f86be485a99ec54d0b4217aa99dc06b014a021a99cc06d0fe14c6605c9318a40700e49014f0b8c86080c785533780160044030420d8322083299ac009001e0182999d33301bd08d605e80de845308d41148626a3df1b9c8f753339e1a02f2998c22903454cbe0e7855ea65b1734295532b846240fa037c06f0b214ca6218918ca3f70cf48fd4c41804a3102993c025020a0cac62053258b4e17ba8c6c11323194c8e01580ab00c10e861ca83a10b210bbe18e82dd060e0bbc3a687568d9b174436650038946400a7d4c5a11f5147c619e91f0a64313040c345018a02090298fc113086203c298ec0d91946118298dc3a71f9d4c6608c80dea62f0ea41884ee180b23b8298ac3a9204d4c4e19883a9211d4c4601483271ec108de11b92b4a61f191c32281a2a02f16c43069016978b2f140a68141177930b620d8c2ca61b01c47a5530b988a12cc6214c998966327a10cc21918de326410f8bfca613024c5f24c5b97ee041462d408186be027404053078436040c06b530589ce13a44ed89df0a6e2772638c10902023012620cf610dea03625e2cc41027e2f125f9c02f0056078a399c62309ce13b430681e103ba2fcc63842659ec219d43998264a607019c03d52e1814602545f24c71847a068a5ffc10d016e037a5fcd2e113c908666388bff04322fe2638c21b043a31c2980c377010d4bfe0c48beca5fb4bf40a5814117e94bf65ff813d18814bee04c80a1179147be37891eea5f30df417e52d999262f140a48bfe9927052c649417d82fa4b6297bc1dd25eb08cc96f52f3999a12cc66c4c93829a2ee263bcc77192606cc6404c77838206dc63b52c1866a4b02978cc5f19af332c2598cd6a5df30142598c02a5db04f405a8466a5d74aec6754f318b2a3cc295dc4e709d24aea974c11501c94b9e13e92e582a61bf439e52d38172038a95dd2bb25a64b8e29b853b12d14b8629989e8a5bf139c2768d5496ff2dfc5be853b17092dfe29a853716fd4b7676f871ca5b700540434c21807200d461052d9813e07da96bc6150c4213a42758447088a0e5c18952d599d6337433a8ca6a5a7139c27489730a6a25aa968c4e909da06b2967c57b09154b3627384ed039a068a965cfe7081d406e2ce82ed20354b2665c840919b94b1e1cf8602a58b0fec24352c389ce13ac17d52c189d213ac2168314a57f337466884b318cd0be61b7833905f14af60e785ea97e700b45f952bb89ce13a495cc96d12f614cc4ba52b5822e0392955c8051d7e09f2909cbcd02923022898c1ad03d941b612081ec9f3702b41f54d618c2a18341a08f9a9aaf1854306906c9aab072c0d14c299982335c20d8c2897e702e40368f4a97e3139c274805d00b6157245bc79b1f0609f243fc34b091121de32286b4907316e43278f36906719248984433806a10cc69846e18dc21182293c57f03e114962d68ecc8a0b0b8417d44338072355c95a843300ba03ca219c5271ab200e46ab80371a8e3bf46b080f5086600e46ab801d003602dc18a8d250a4a141432482fb1aaa102443f88770cea13d46a582351a89141621980371a8e484c6a5867510fe20e4204821d1aaa351428282fa8a4b00e46ab80371a8e149430486431d4619049558d551a8a102427a88768a4f00e46ab80371a8e3bf46b0843302260cd4078847d016e190c75186830c8234946aa8d4b0482351410e84f5106510ce01b8d470072355c5f98bf1116e044c219833501e20074913852706294ade91380ee916f22dc01c8d57256b10f46af52b38e0e1bc406b48b7806e351c01c8d57116e149c5f88bf3244e03d245bcd59006e351c01c8d5719f235549598ef71dfa35142868d6109ea21dc4468451116d4ace77e92b302221a3a959c0f11dfa006c34792b1838e06b2957c0b7021a03c2956c5230a4e1a1a8ecc3fb23b14aae0d18241039a14aa954c209051549163169244a507198c941523588aa)) (q (ReplayFast.packedGroup 6 0x523629891949fd30fe47f4543387ee50ca8c5c4e12315522e228948998fe51eea3d840aa90f14c42f64bd983fe18d45ec54858252122aa41c6350d2652061fb943697b30fdc5ec51eb8256048c4ad447588ea47aaa3fc2ed272151f606a88408e631984398547b8a620b947665479864e1e32a3bc6650a5151d6081840ea8e705946ad4bd98cc22f62a38c677080a4912a37c13d081d51b601f80410a5d473e32a91ce880f1954203546b86920d8a203c1fb080d51a62db85370ca2145aa33c7af289551962d58ecca8c702d406b546194ae20cc4c5545f804a00a4208545d8a6e194433c545b8256508aa1bc4e1286d516602a92da817b02f407154578ef21c92a2ac3bd27211766176863909be0d242cc87af0ebe15f477c85d906c1514e065840ea7eb137c9fa545188161de43ea544f9e26506263fc62f18fd09fe245857b04fd50163179404a86b18bca1a544d8af60a02a25c2ed248951260368138a88f04a4a0c54458dfe054a63fc65318fd510e02e805b0ac551062ca853b0bbd50fe1de85dea87b4914924d2490bbd4ed69da9418a8771ce424594398aee1f629fec3f9025250c4a0c53f9a7fa4fe478a81dca86f19743ec543589c219449f9543388a2103aa18c6990f2a1e6c3ec8f830af20a0a203c62f080d50be182838f253950b6017802b03b544ce091812b12b104ee00c813aa213194c884413b803a04ea063c0c70275446632491329c2b195488c4d0b9b12342c0a48e14a85711445a85429829e3852a13c11723d9509610182a91d95508e1fc834b091550865d88b9b0a6a2e9a1bfc53b17550dae1b5837f0b21507e1628292a83b1384371541b80da0e12a07c63905da503ca0cc3f92829505e3d7875f1fc5491e2ca9246a82b0d24245541380de021a394c2570e521f8aa08c6e30f51503e93084faa81b0cec17d540b8c72165429d83f905da0d2427b926109155026332852a8dab006436a450d80861dbc1e543318c82151484e85090a1a0cc417085ab05ed501e4c1894d280b194c228867aa8070464070540183da07ac2ea9026a7ff031c09953fd83c24cec0f553fb87f2122a9fcc1e1267607c28c8d19113d94fde00c808ca0cf19442db85370a2e419c33c53f58fca4fce34b83f90fad41ae317906aa07340e429450459e920fec82253f18c8e41329d6c48f2759465e29d862d0b2a20e4404919703b9493e304924e821b4a44079810d04794fbe24f9024a7db17242d385eb03ba14c40ca93eb8b3618cc27c50e9869243a48604ef187c23bc29f4c12510694f9e2d381dca7cb4f2c90c53e38a764f868ef8838a7bf18b43198b20a7bb168c7cf86091d7548f62dc8595107214ec91e53db944a24dc0948af8a7b3198c36353d78b4e1642246c12b0d7e1af42ba85730bfa12329eac33706214f4e35293d19e323df29e7c63b0a764f129e6c5b303c14f2e00b801b026540f61a4903ca793471441c5095a12a3cda7d1c3e51f454f1e0fe829721c94f1612f93c38caa19e2862c59721894c762cb931ca6eb04149ba47338b021cca821c6532085450e3309142a25f1a5489751258d2a4492785c69f1e1503b602780eca4b3170492c45fb8ade17ea8d3c661234d3fa631c8fe8a057017481553c18b721afa7ccc03d1f3101fe04d807ea6c707249b152bd8b4e4af2908c10124210ed619083b4a44303fc91051e3867a478a841c6652105459e1529166a09f19448275361839a4d82281c1cd0a050dc61a0837086270cdc18951f3839a47ca998c1cb266147c60e691f0a6bb07249ae52458b2a49129dfc58103c14a762df929ca4e7168493951e78666479a3efc6570fbd1f6e32b87daa77b04548f64433806610ca282c3310a094ede19d92c2a41b19a490650db8c92436a847c331211d3f4e1998fd2894b160c2524f1186623c42862d0c50d7d08161038204a63b425435f51158ba60b1488a51b78cb62c2a76cc10526391fbe7c187ff0d4d1e9609484888e774d342944569907612220f2d3b71612165c58281e5161617142b48a1f054a1b9616087a48ad31fbc39d8ed916024edc5848597160a079458585c5267a2c1c2c985eb0a862c0c328862b0ad2159c2b693b903fe1b9413d82b527262bac1fd8af28fdf4edc5848597160a3b64580859303ca2c2c2e285eb0a862c0c2cf8a7f1f7a2ae429885670aca1ee43f7901115d507969db8b090b2e2c140f291b7143e4ee40ff93bb0cb647829ddc2b51ed54ee614d8930a36f4edc76c8b010aca164c15281dd034226ac5848931053a18dc32d91b70d714ede76c8f2d16013b662cd8b09209a182476c8eed16153b662cd8b090b2624c4579904d0c7e2c1c8c489ab0ad615b43278ed9143e04a40fe829709124ed679d82809db3164c158856b0aca46f476c8121056a4ece2448fd587de3cda0f2cfd516124ecc580859503ca2c129d9cfd51e5a2c227eac5930b2e166c2cf8b05160229fc27393b316161a742e285eb0bde150c1b48fd4a3c315942b691e0a767166c5808597160a164c15e93b3160e15343db53b38cb615949d98f3683cb164c8c482b10d663bac58082410b3a079438c8a7f06ee17ba9d9c1a51012201c3dc872d276626ac0fd825f04a94ece0d2856527662c242cb859b160a2c0441985310a86145c58153b38b2646229d8c343090108de08b8236a75f0cac05186d0a75b) (q (ReplayFast.packedGroup 6 0x27145ab93cf16a509261248243297743c41058ed7054e52ec9e6808302652e4e0d583f9091615dc9f942498486092485c8b92a957137c88790c0a913097c0fd829d23590926a448495297a39eca6594ab1b3209245ff8dcca997455c4eb80d512c944be8978486a97b42e412154ad87f20af4a7386bca913090c24a894f2172271412f94ac93a7275ca8289d2a35f046c0c34b938c5e2e4c4b389d904be07ec88b80d5053a283e8d787f88487090c7968a0ea133114431794889bf33b349a69098941f37e432a8a0f296b18bca7e53dd8252121a93dc5d5292537e6a5a93dd24f6283c3378b5d16a6253c797853b0ab204d415b81231bf152ee2d893f8a96b49ec5ab546fa822512a9eec64f141e090c31782b927ba0a5415785fb29954f761218eeb27b9515e14b85faa7bb283c0ff9457057220e4a3888050b72193c93d862f16a64fcc2bc87e102524f72a2bd27b0c5e283c3278b5726e70fe40ff8699293d17ee12f82b903fe193c34c94c30bf6101a9a2d37326894f764b0895d257b51c441c527b8cde090c884c5a323120ac416a82d1023609d484fc1cb0e324af2821c72d04a939d629887b69b1f0ae4a664a0f941e3cbc5269043149e40445178d8f07ee138432a862f228628f43c1877f0f724fcc12694689b1f090c5078f2f149a410c5278537202228bc228866f08ee1adc73a85590b524624a7a88f704be03546c750438486283c35b862f0b464f749c99189052a28bca7a88f707ee114412f81fb01aa515a507ca55057a29545078a4f147a0fe441c88050356463c47b4a4b868e177c84f838a941f295432a82430b4646244c481fb147a283c52685bd286a53a2507c2430b46462451e898903f6195431783f9225e30ac4fe85c329c23ef45258a0f09be52f485b47ab8696410a121d4bb056e090a20fc65508a25014124841e8e9f16843db424fa8de1eaa123c5a10a861eda121d4bb0c5e294c3498655296a28f41fc82470b8a54049c9824f048628bc88484510efe1d3c0d587e31f6630ac33e8a0f13fa14c4768c3d31da1091e52994b5147a1954349824724f5542e75f8f5b230609eaa6dc29b29b65362a84c29b17b1430e86187e4a9c31684a70550786820faaa82c5b92189540e77b81ecaa0319547978a4d286a1dfc93d83f92726450c51754c782524b3e9678282a94707fc51e549f9d8a531c403856f0fb149ee1fc862f14a6293c2cb86a322d31fe43f987d91e2645a2593c53b24f64912123c62f03fe294c52785970d461fe43f987751e26091ca028a2f268e528a123c62f03fe28f452785970d461fcc78987fb0f721814122824728d229343348b271fd6527aa7fd2d301c6082c146504181d604947a99041090d53362e094cd1e6d53f615b81ff0d320fe4772c12b29f2122c3f3c57b0aee3b943f354fb8d261f5c3ec88050ff24752a7cc2b703fe04aca1854f78c9e3a92a7ac98921de27627a4c7cf07de3d22a79c5b91e9153c609491788ce304a41fc869701aa19c2a63c6970d72201ca638804a92b18bc1fb9494a9df13a42ac8ceaa9170fdca4554ed80da4d3aa44c6e30ee21f8ca4454eb8b824aaaa74c8051e6d4aae09182bb25563cda7cac62f07ee11443718f94842314ec2ca864f0c5e202440394710f5e1dd427c82110cf1539e1f78486a9cb103c7f38484a8e314ec26f864f0d2a18bc40488070f5e1dd4a3887d8a9c7168c35954e18a8617aaa2bc40f28ae088aa6fc3f901aa18bc0fe8129052e19c4245857b0aee3b9414054dd87f244d28ead1d50d45536e3f98ea11dbe49da84bc5c10d712e168ca909725192df62d381e096ab078430181f0966b14ec5be467183fa18bc3ca879b10761d4c3908f83081e088c14086710af21f52593c7f90fe63c4c59a85cb29422c9c5c29178966b1fe43c087fb0f722cd45aa54d985361a9aa50c65308a20fdc3c08775083a427c63f4cab8c5e0fdc228865319561f62821c3052085398e1de8e62a28b3c6c8bc4b85825628ba59bcedf23012cd659b946929422cd259bcb85166e19448a254d7814e02325aacb5728d22d52a6ac8071d8d534e30181e0a9a339a473886751ca514263228508a2eb168c357422b8456189a39dc5c30e753ab67568c2a9ee720e47b9944a8e77150c39d8ecc86cb167417685a30d361724a498345240207840ca807706ca45d217fd25f05fe0ce42f454cf9b323a542048e82a99b0fbc7d954cb931227140ff94c987f2181aa63c7d91cab06ac8b446078d2a181a6c7ce55256a363a920d2410fe553161f78feaa9871ce4a6146078bf6181c3ec8f832987201c93b54c18d7650d440245fb8af217eaa5fc3ef22f152f69f98804a977125473d54b98b921642a5bce691cba10246c654b5947a294c8ab8a54a7af17249eb54b386761202a58c337088552be222861d0c42164270fc69d0ba616426e4ce1f1ab2057c6e454ad81aa52ae72b92b51b3152a67118d990292346aa53ce1513ad52968038fb2a5bb4b749e354a3947a3ecc50754a188a2194c7a9549fa68e283aa4ecf3b22f1526e3348f96a9330d441c24aa386720bfa1f9c6a32182167c55140c787e6031a80ed01d22f11e461df87911f65497632a925ca92f172c29454958ca6474463f54938b62405c2c8549188aa18bca25853b20321ebc2fe87eb0ced406631782ed2032512aa47c19509b9) (ReplayFast.packedGroup 6 0x3ef43f1891f1d423c822fdc2571da601d422a8189057219540ff89a30e22272c2fd89238926538a388c129286117ee22a862f1f7a267c79094c5100e05cc3ba90cd05b1095e0c48eeb04ae17ec9f882b91072201c3ba85b1114a1c4446c93cf12651c460948710914b2bd49e789a88e230ae441c88051d7e062487f8297232e26b22fdc1891d524fc415c81ff257a18bc41c88070eea1c840c48eeb0caa1c4412f9489278a5174a02853129b625a48ca894284af062475492850bf62be489b82568bf7062475493f10c5e062477582b90caa07fc452825f0bf60a5c4b5891312aa0bb484394c11b1e475c4a38973291a248a942c1891d5219bca56884f8306213a93dc62d2509268e15c865503fe097c31882970cf61dd4a6149a18d3649ea491c2b903fe26842fd8297124a4af449149a193464af44d054c58b8248d2a56c5a323121ac40ee82d9213e2b5c9878017010e3b52a18c6990c5e0fe4a185033a0663cda9fed4c529454ece14185750af64eca4cbc62d0b3a13e23d2c34b0f4922964cc88e527fa272a1b2c6b10c523aa41b2890a8e2323844e393fd132d095e13b8af9150a4f6c7bc4189852a069c15882b903121c447624189852a0ae40ff865529861dd43968721295a097c31893c50446088412b8255036e062437b91f72a024f1a0cdc5d503e106260c4819a891b1e4c760848c8e23201475f90ff055a1c42406cf83101a1cf441d83fb1e6e15cc245471387be2292388c9cf025223a20d3c6550c5651ba0cdc7130e22069c827819aaa1b0f0c798541582525052a80cf83101a3b12a7fc30f089553ee2e38ed0a9eb169c3db54e9877e12d2a64c5a30f6d52b615682b1052a18bc15c865503fe532431794ad0bf6273aa73c9b7288e2652a6dc9231b1e2542a56c65528dd528e2e08f36a91318bc0ff94e6a8df07fc15c91e0a7c316142c585eaa49f4cec0f74ad780ae015413a48a58b4a1f12450c1471a09213ea1685a70b921f143db81dd1952493a426c0751142291c42682bd130e1954317946f1486169c6e98a0d0b823cdc40388050eea3d6c9e290130a62410c4fd484d857a291c4528a43109a213c2e48ad705b2060c2d3932503ba1edc927c1cd1f452b5e426884f04b609a41338fa30f8a17c42d085a50a6228fc4fd82ed23ad229615e946e9143195403a862f03fe0ae445088a515ae536c46e504387be17c2452c2b90caa273c12f9043114a20e48e28ac8a087273c12f865527c222965b982b903fe17242d38dd303c22b4430190b703de201c0d290429143195403a862f249e22840ff82b929b652242d38dd3123e170479b88051eb6404c48583df0f8922865b994a312b222944508183030a04d40918c4f18a2172499285a727ae0f5c7d18fcf1e1207baa51c8a511420b6413482671f46522e2e49324a49f0ae43179505057207fc95e862f16ca192427382b90caa493a564cb311592273a9f0c2b90c5e54140ff862f139e097c9f05489a9b62552a28c4df05da5142a38c2bd1f294f8632a82bd10724f8440385310a6e1cb45b682550cda06942e7852aa2d712748b5546f8c5e5412100c4e504021b8aa03c62f0cde23ac12f94068e53195412f81fb0e51490ea259243279d515e324943d8c5e522a891c25f2245490631784df28dd2d761fc865508a241024e2c3f9248101d603a82bf138a195403a82b50c5e0b0c5ae4ed3855e191c8c48ed31d6950ee0928e0a96bb29544b38b5d0d3207fc1fc8129286350c4a1d94c6a823032c11c52dd8c5e522293bcef907ee50424e9c123211927164e282bf00e927164e985b1231227126fcc1a121b60df40ed4b838cda37e2284c1950a11271632a8075056a18bc5c181ff24ee271412f829701aa4b7411154339dbe4f1a4e2d4fd138949dea7e894e970723dc4c48a3d03f60fe4092912e9593097ca0249d380ea0afc564865500ea0ad4317927714a6515c5c581ff13a620e4a388b8309ce1924156924f834220cc29893e104b640d411c924f0c3e48ac16c52778c5e01d415a865515921adca1981ff28792b2603a82bf15912d6e2e1866d0a8614a2564d4e916b62b2432a8075056a18bca5687f31d423b7c4a78a3d294649daa56d0130d4e243414d89fc9593195456494ad214604944b254e987f21a5432a862f2146294c0ff949e959301d415f8ac8a9ab3c648604ac9a9d23ef414a8655147a528c4a794eb159147868f094d4a9d328f45ad8495129e04d414d81231bd9539e12f94e181aa0a5c111545794a6515c4b254d5a12a15d4a535277853649da8a3c655228d52d632a94b49dcb07fc34b8ee4a99b030407a54bf8b4e17aaa53c6ab04f5443e66d910ea75f19dc2ef85e104c609849d75433a8662952a1ed50524820fe45ab5241a9f6159c2b792410d4550cea828a4e8e531ca4a024b278c5e0bb4593531d8b1607ba7cad1a70f025352603c53b28792cee2dc931c95af0a642fd43f3824a52fc35c4249824a4512121c62f286501d612182a50486092487786550c5e43c476b90b903f2048403a8b5b13ae1a5c1fc94ff092a259406a8c071f2a529c59d8795268e508c56b4075848643c41058ed7026601b403a83f3299715fc0f043f38486092487886191f3e3b5c09086232172071478283f296a7174c0f843f38c5e0fcc3fc87f30eea3c4c8bc8b52a97b15dc78993fa96a7))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6424785af20de0de467087d70dc61f9438e94072912270c22887e0a1ff0fe41fb8b3297072e0c86050e58ff61d7c8724b838a6a2e0a4e9c29b056e274a86bc05921ad0de61578378a1cb0eec9c84f9f8b2a14ec93d92751f2d0fb602a83ec9d6316b41568eb090530b0c7cf47eda022001ca5a895b0c5e1fb441450cd800e18bc3f6d0cd0e4f001c31785a323122744a4487270fda4f1429894c89053001ca5a895b0c5e20a4866cb7b21970a6ca6c87f31dbe41c60ff82b721c920a64148007296a256c03a84550e3e3b4c4e8471f8c5e195412f94890e3e19ea7cbc5bb077e177a414c007296a2dd42d894b5000e18bc7988aa112b646244e8948924861c9c5b387ed0c8a20a49e24f3185623aa2565c62f0caa22924d9c3f915961e5424586450aee26ca790cfb315c13b162d491889ceb1a644b894df13c1363e09483f90d3253643fc87f3297a1f625c1d05b1f752b2e2d4864508aa18bc3a9877510c527161728531205926ce22a83f90c5e4fcc43749a38caa097c14c91c70cf5265e33d825f13e51d1e3a386f901ad229615b8ee4910b1a8c8098597155922063178bb517464fd493d486f8dc61f943b88863a8f63eea426c9e128a22672414c5310a6e2e0c5b748258c5e14eca288aac8fc327b44f0874389be474493d4737893e49ba303c5bb077e51022fdc9092482250a2f1c66d29fd120e579845315d10ffe75f81ab259d0ff629894f485bf171c1d842578a623eea0d3c3bf0bc506261e185990bc504b62dc85de800f3b140ff86550572095c00381a707fa17ec3168189100e202c3ba86d7025a16cc8cb84830b920b7c39b8afd08aa0964a438fba85bf24ec9b98958825b07fc32a82b9100e1cb4096880b0dae1dd440487af04ae001c0d383fd0bf6062416f84830b4e17240f081dd267606540f781a504aa181c7dd83fe8c0f14c433a8259273d0b7e0d3800704ae0ae40ff950d257a218c16f45fb96ca1cdc4b7448396e61cdc4be43ff932e2a221fec1a704ae062415c865503fe492c1fe89cf0e6e23a21fec5ad031207740ca81a7000e095c32a81ff04be0ff44038ec487fb18c43908775044219ec14b845512750a862cf859b121d069e1fe81a7053618ac00382b90caa0a84241892f08aa19dc298883307fe2542241c1a7053618ac0c482b90caa120c8b6859b249624ca1ffc59b22d90ff60d38299053623740d382990536120c46c42a18fca1f8c7ad8ea123a909661dc84b4825f0ae4a82412d806e00d412c4007857217ec42680070c565412003c25703122294003862d0c5e492c437400784ae229410782b91072201475f88070eea20243e185b9031219540ff8699000e2214440893b02520a0c2b6857903a6074492587d916220ffc1fe93e30a761b3c9d74007857220e440285b904ae19540ff83f90e224fcc3038829104a0a842bc84e309ca1d0c3f0812f025a001a452c2b90caa07fc452863103fe0ae441c88051d7e1954452897329fa24ea4b9c129270522964d9871111d1213615c85fb04ae062413b884d114a18ac6558b3a914b095c57e45fb84ae268c4b989a3114a095c2fd825703120ae432a89c50c562b2c2cf916c938b16847628809048e1ee458b85bd138a39d428b49c59ba606942e494d303dd268e4d18257057219540ff862f0e2227144be862f0caa0ae40ff89a3138a1c44a6088a504ae091c4bb49a3914a095c0c48277109a268a565c25712e6172456549a384ae06244b985a115fa069c14d82991d622362452c9a304ae25cc4528d8e9347120c4d18257031209dc42689731b1f172456585fa99570a6c4974acb84ae2b2c0d3829b1392241a565ca8913930f7c99249a384ae062413b884d1149267e2d38dd2914b095c43788a50bf72c242fd893092e72c742fd8936914b18b412b81890572195445281a7053624dc2d38dd31236170479b88090f5e4fb2452c59d163a169c0ee8dd3032a2afc2e08f3710121ebc73a84f890df2c4449985fb8536069a241c6550c5e4dca1e3c6312789095e12b85fb10de0f1c452893109063b4c46c4483857220e44028ebf100e1dd439688090ece16e432a81ff0d32097c31893c528ba095433d8531126a0694229892d232a14b49d9949f12360c0424183bf0715229615c865510e10f1e15c886f1072201c3ba85fb04ae062445242df857220e440487af100e19540ff869909be18b491e93e31e6249143ec80a304c609841e382df20e122967758ed3114921be2fd8189057219540ff886f12e624dc2d186b123123bac30486291d8a2364499880704be1cb43ba8255278a413c0d285311f2e24d24b9c2b910e307fc39bc1290e6e4eca437c5fb04ae062415c865503fe24bc437887115e62be42d186b1231218a44d4825f052e268c72994c31cb6117422f82cb0eea385c71e93c502fe07040fb45fb84ae0ae432a81ff0c5e01d422a93730bf620e495e880710161d4c3ba86d70cee19ec298853704be25cc46e895112a6191c2d494e9287a247c8ca893e92e701d422a862f0caa0ae441c88070eea19ec12f86770a6e14c440586d70ea607fc95e937303121a64a748973106601d43a9866f16be2b2c8ca84771652432c121814b195525ce4e489c7133e16c4322943d232a26da2fdc6550c5e095c9b98189057217ec769807508aa18bc32a895511ba538c12f84930cf6) (ReplayFast.packedGroup 6 0x11544d18cdb0c5e1a643ec87d70ff21f94a6c86a31f76164c2cb85311f3a2392127c0cf0402049c317865503fe1a6413187f90fe61d4c3c087750fb244a476f85790ace15dc67082a108a231fc4d18cdb0a62132c3388c65049e238a131d01329b21a9c35182990b2e2354472825987be05fe2e29324819f18bc32a869903fe0804a5586a1024e1fb4337825900ea11dc22a83650af213842b384e309ca334c351849b0ff21fcc3fe835d0ea61e043ba8edf0dae517c207840b1f7619ec17283290a62098c13082f10ea21d2c3a6879d0a7e44fc06784210ce21b6c4b4817f079212ea067c943111a033a1b2c62f0d3252ac3ec87d70ff21f94a6c86a31f76164c2cb8531104a3e744b542598402049c3f6862f0caa07fc25882590af213842b385770d461fe43f987530f021dd476f945f19c20a842288421280a31fc66d840b04c6098426584c906523194667824f26590a8631782010d461fcc78981270fda19540ff82a11b1e0a6c8e782b51e5e2caa150cea7127d0966317869929561f643eb86e30ff21f943b894d90d46164c12c94950a62515c2cb82a10f7e25aa12cceb1128508063f6866f04020d94100812719c209642288cdb097a408a12cc201024e096427087ed0caa41f434c8b2b1376537c4a2425984021fb4337825906cb01d423b845519b5096610084e1024e1fb432a81ff19c209642288cdb097a42d49f88977024603ac626918d185d096627093f112962d0c79782b50e222cc2100c1270fda18bc32a866f03fe1a643ec87d70dc61e543f2877106ca01d423b84551f7619ec205825f0a12080412c88e929e22b2212cc62f0fae1f947dd853108aa1dfc3ec87a3159619c420f85c50b4609642f4441f8a86107a100c2e50a6219540ff86990e3e40b44dc82010a6a13d44dd87e11c5d14263f6836500ea115433784771da6125474a43658d3207fc32a862f0fae1dfc8a181ff0c5e1a6432a86e30e3a1f5c3f287d90f2a1fb442685fb06ca1424a4489b90c8a40a4a7345099286236c2d48eeb04be4f1414a85310a1208821b2c7ed024e1a640ff862f0caa1f643ca85fb0dc61c74442886f06ca522415b8ee5136d0d9615b8ee505620d92442c6990caa07fc31787d70fca1fb492093cf132a40a4440c6091dd921be4de9489128d213632a82b71dca2cc22fdc62f0caa07fc34c8647055e40a477586b10bf62134a238b2d24822ca2426c8a5151917ee2fd89468fc30904a4d47bf8b8a4a7a393c64720511c7e32a81ff0d32270412f867b0fca336c3eb46718cd24284a4b45438a6e14d44ee441f93b61d0c4f14201937a1d0c4dc41278fda001c87f841f0bae18bc003865503fe1a64393886f0a8652ac4d186710ff21fcc3a987750fb244a476f820128be103c205867b0cee15e427182e506520984298853f0f7e049c2d08ecd0c9223ac42180ce824f25c445e80cf8536033c14081270d9d19c680994d91231150e4378727083e18bc003865503fe1a644408671130a2acc3f0871f28a213844f98ba3175e150c419467190de1c9c20f87ed000e195433785a32312213426f84e119b6338423b84c9110a3bac939829516de279c55589790ce2511a442ce7516cd213620f85a3231221bc39387ed0c5e001c32a81ff0d321f5c37187e50e3a501ca448f2d109922063f68007129a2d4438f85a3232d21be20f87ed0c5e001c32a81ff0d3211444a6886f16a252aca6c8b3d0ff244a41238b4490df107c00387ed08a2253432a86990b4646244e194df16651f8620f80070c5e195434c845103fe1c9c5599451174616843eb90990fca19244cb47278c5e1f8439389a30caa1a640ff94ab083e001c4378d8f219921be4758eb112e11c9e39387e10fda001c32a866f03fe21bc23b8cdb130a18bc34c87d90f2a53c45bd47278fc2107c2d287ed0c5e001c32a866f03fe1a648c4886f08ee336c3ec87d70f2a1f94a0394f10e4d21be389841e8fc3107c22a871300e9107e3f6800721fe107a1bcc5af06f1107e31780070caa07fc34c87e10fb2107c3fc88808fc31f8403a84550cde1fb423b8cda8f8f06ac3e3441f8fc201d422a862f000e19540ff86990fae1f9433d825f083e2ed43a18884904b1924437441f8fc201d422a862f0caa1a640ff87d90f4626cca4a8007083e209459386450b5221ba593caa9245a2e7220fc1ff0c5e1a6432a86e30ee21f5c3f289b30fc201d42d7841f0c8a50f220fc4550c5e19543f2877f000e07fc34c8b270e8625c420f8b66964f1f943bf80070caa07fc5ba897f083f107c38849b38fc201d422a866f0fda11dc31780070caa07fc34c8b4b129a26cc5a8910f110126ce34c862f08aa1d0c59e89b3166521be22a862f0fae21ba4d9c5a90d3204a44d94acb8c8a16a484c424f8536093a442cb271745220635194d90b2e25fa210c039006a10823f0c7ed0c5e001c32a81ff0d3243fc3f086a11102221424c87f919c21f62440c62f0caa001c3f690ff0d3207fca5594b51666256c5b3845129b21c7c2d587f913a219243a9877528791f8600387ed0caa07fc34c87e115962dec5a8898508a2537c4408b279d6227ca565c7ed000e19545658b3316ea2a844ad8451164e1c7c5b38ec513a12b2e00387ed21fe2b2a8cbd18913851f8600387ed21fe18bc32a87e1114a2dea3f0c0070fda43fc317865503fe)) (q (ReplayFast.packedGroup 6 0x190c323915914de2c84a6e8b768bff0a6c09190950bfe4232351ca230c862dc453186a30c52541415c915914891f6e18085330fb5298e51186430c8e2dda3a3c59505da1d1c8394a238d46190c5118a6322562c6a531c6a31446049c8608a5b8fe63a847aa4a578a0a3a1a520c6592145288e31486470c86049c3518a2322b229ba511c69509be288c5908bb107f216e432d82b903fe418a511d4dd226e4fa449c4a21824250923fbc3bf1fbe1fd476746a391021a8a3d0c65d285d1d1e7a394548d47190c351915914e11a8e3218647176e1a8c3218bb30c8618a40938647176e165435287f31dbe41c44c147418ff64302351c29b1305049e09386490c862d8c3518a5b0c522c3ca7e81270c92190c304865b1dda2e82351c649024e190c5b181270c92190c5878a4121720b048958ba085e3196ca3741278c92049c4408b13000e45645104127824e193c52090a30c920bc21a6c6290c1e2e12178c0cf14c5049e52b8127216a0d34093864905e2435451f42f1869a0bc403a8127093e295c2e58a410c921a8c86a8a308d4718a43049065294215ac3fc86a2869b0bc403a8127093e295c2e58a410c9218243a0812b22f21e5441d94a10ffa0d323a0c609165252843fc8b0c85e3192451182f10e811bce2cb8fde869b16a44a142f187f21154520820f0c523e1c1a687f90fe61d4c789840f05e204f48bc434d9482115481787a1096a3e1c1fc820f0c523acc3fb87950ea6103c0a58101019e1bca178c3f9205e1fdc8bc8c2b090a1e843fc834d096a1d4c205840f064a02d4080874705e1288e86a812794821924093807508aa25c40bc84b70f4240bc5b341278c92295c5208629024e1fe43f987811e26288c5328ad922d62cf48a38b6694cb3ecc5b34a238c9229045118121155229945b34127a0e62aa435185930b2e2e742e1812694471924a128a2294cb506478d90728e9345147ef4741819e28fa379d0d307f23acc3fb829f0f2a1d043a986f30e92103c20580d7064a486a52bca6714ca192452b86091623174c3634a678c9229948ac82c31445299632482bd14ca298c520864914ca299c4028f5b161b16a44a84a678d762d7a532c64f21462902531d159147d298678c8eb294bb194483487de94af45645114a4d8ca2165c29b92948efb165ca34877d0d45290632486430c8e2e7c588915914811f3e7ea87ce9483033c52e4a338c9e477ca7b4a23819e297a508cb0d163614d458a49ff819e23d24dbc5370a662e7a47dc05d00b61574347488d8b8a4cf2108c21129ed1fb63f68a671efa23ec5118805035645ec52047ed948240445198a230fda293422783f71119262e61592610a7d1fb63f68a65148240445198a2311f604d40928e0d1c1612fc25084bd091e380c5088e0713fe11441de8a6314c2198c2d185c5136e3f2c17f8dfc911b407c47d47ed94461fb452686350d262c9c5a18b45056a31945338cd314660fdc22791a50f461e843a98f5b08161a8c860888d05ca159c52b8a6321b6194c109898a968b2d0c59387ed149a288c6678ce119a6299c5a28a63111a1fcc7898ea10d7e15cc6174ce194461fb45268e1b1466113c8df8e7699a7400c9c98a11077e2982632cb4314461fb46328a4c999f2d0c51187ed149a0b0c5338c65968a298c9e8888c989b3a847be4c2f9d4e2902593c7ed149a2c9c51187ed149a12e43d0902f14812d1631a84550c9e42a25a1c7ed164e29323f6cb430fda299a5a1ca411446213451983f7168627fc31a902f0efe1f945a28a112532164c2cb859b14c2295c1ef85c50bd214c42a68c7f14c52d1651184a11dba451c531484d968627fc511863514820fe43f68a6720061cdc5088a61109a4a623f6cb4313fe29043898a610b2e16e43f6835a9687288c83987f31e2630ac5204b2b866a0c52593c17911f52b2e0fb81bf038219e22fac59f0bfa17d48038ff48e6b3cd439a86bd107617f47fa4ac98c6e3ff241acf59106a447c35f883b0bea159483c49e781d637324eec341268521be09a886e93b7357c0af8dce938704d4a1d49bb869241124dccf13185526de17282ed0a0e295a4d9c54d0be1268e32786b8932f3ecc06a83f9259522f631f904c911b3f7c860859714ae29842a69461222e23ea442c1fb0c7a1f5a437c1251c1921362ca859714ae29943229028904b17dc35147ed824a23ea3f0c5a30b4a28123dfc62f0b2e430c63f41b183624bfa3cec0f301de199c91346af8c7e1aba3a8ce471afe1024720474b822a037238fc20b05250f4e1a883d307051c461fd8fea8dc74fac3d690c08cfb172492781e08833106433e4671869215f2246c2bb0919180627394ee8bf71a7ca5c45a98c6a53622bcc149285103b602380ec8a871964a51453f8c72468a284c69b2925139631c8ef889c718e49ef44bb8b4646220c8c19126611086713806100760eba109c6310425107e31b938e880f14c429a852917510fb602b85628793127c7b3436586824e62194c2c305a10a861fc91690d4a159c2b587d90f2a3a9a131c669292d049e1ef85ee819f049c06783f707f21fb431790cb127d093e02e83ec8403048c7034127824e033c1fb83f90fda24fc06783f707f218043f68699136e097c14b84070e7241c2093c7ed019e0fdc1fc93f11661033e09387ed0c5e195433781ff0402033c127807508ee) (q (ReplayFast.packedGroup 6 0x34e2dd8b8480ff0acc2f686a3024e137c323820f0c5208a40c68bb511a2233c2ca8fc916f601fc22c845b01a616ec1a58adb0f2e1ebc3e1857d09f217842ef8199037221aa069c647031a17b4351807f08a22d4422d8459089a0d4c258812704522ed42ca88cf11a20acc314860f0c122b9c24e928d08822ebc18086510b6e14543da8f330f721e9c3e687eb289613e42f085df209e06ec051850c80ff0d4c25885ed031a191c5bd83f91f92233c4688229176a0acc3518127041e18a44c2812520322acc1a68ae701a601fc3f58c7f24f62d44328916b175d01fe2ca84df0f5e13dc27c82eb00fd034e1fc85730b6e122c5d7879522d61dd463f8b5080ff1f0c09283f90bc2177c0dc80a307961db43b5870f18321b9c0cc817501a615f4207834f0ef601fc37f8150869b2dec1fc8fc90b2a233c46884df041e16ec1a58fb30a321e5c3ca867f0f5e1f0c2be875309ee13e42f085df03320d3417581bb10d70f048e445198fca06ac56d44058afe0eb21a9c5ed031a191c4538b7a831b049c86086a30caa06320ccc1b90317062c0cc434d88b651d433f418d86a630bc093859b056618a43fd87af09ee0bac9f580270d461fe43ba8c7f0f861fcc3d286930bda083c33b86791f761d0422d8405168a52ac0c6834d0a323cf42ef80a311520f2c435876d112a3062435c3cb10d61db48b588c3183122a633b845b1e262e0c7d988a89707177c051802717d921ae1e5886b182914661a683530ff21dd45c1434d8d461fe43ba8629056619dc3a0835318fe1fcc78982290bda2d2c5d4834d0a312e0e35180cf0c520acc33b874118fe17b45c18cd3069a45646c74cd3a2b21fb25c1c5bb22b2286228ccf2116e90d4e61781270b360acc31487fb0f5e13dc35187f90eea31fc3dc8693045217b43288353209e19dc03a840529562e0c2da85b70b7e2d2c5708351093a0f4428c83ac970718a434981270d461fe43ba82b30ff61ebc2cd865109ee19dc20294ab209e1ee4122851686a719445c1422984520d4c617c2b3024e43043fd87af09ca334a28cc301048a1462593c12305012c6624a8e98914f0fe459386a28c87166ca5243538bda049c308860d0c164e5c156822906a62b4c86087f31e2645e4090812b1d9628621a9c127045217b4156861106a63b2c86087f31e263ecc4ad8a490536048c6f84353824e08a42cd86290c8e1a8c2f682b3055a2c641ef85a521821fec3fc87f30f5e1dd478993eb09ee3ecc0ca82e5114e0d4c05c823904b6190a1a9cfbf279604cc1a9941a8c870acc3518629278508a611486470bda18a409386a305660ab458c8643026908a632385ed16f618a409386a305660ab458c86111d9629cc0958e0d1c1613041144b1980ea1d046178b7b07f22c62617c74100ea166c7ef87fb0ff21ebc3a9877527d63eec33f81950bfa096ca08840e964f01d43a08b19a03e261256dcfb316f528a61fc901a8f4b30bc272452987be1262159c12719c214a41598cd321d217b467085290566334c8698121284a28ac094893c8a531a8c2f687a50bda2bfa203c0eb08450ace0938ce10d4614d429d85310bda1824514852905662c7c5ba8b8d167a1fe43f987811e263ecc2e78ae1080e465418091d9169514a63518a290bda14a457f87a5819e45645244529824e338435185350a6217b43048adb16322c2c2e18529060243043fc87f30f023c4c8ec8af1232a2b041a584890242509451587a512792b6e351812719c2166c29a85ed0c1a033c7ef87f31e263ecc7178adb1432170c5934e2f8c1a182c9cb4a298a6238bc51486a3024e14ec2f68b1f22b237f2593d425164e3c12717cce1024e1a8c29a85ed16de2c6483d8e2f1f662b6a717c1270d4614d42f6853b1f7a2ea26fec0cf14d9363e0678a3a9ab7033c5394ce18bda191c35181270a760ff45da4cd38bda220454586a322b2333e0678a0682ab05dc03c815498cb193c9e4927a985f1eb48394b9f800e287a5c2c53b287d2d1629e81bb27d52d0e0038a4694433c4c85243ef9f660fbc84b474188aa01d2324c00714d517b63a086490bda3df440281ab144245e23a0c649168a1d042f686471efa20140d59179024a2402324c6470e822d148ac8a468c870a8c3248643284a169c1148185277a4f9c0f0819d00da021c1ef89c90be2162c2e1855f26c20d0c83b84c1070528a62e1929e869b12741a64741800e1a8a2f6c6a3000e1a8c514812722b21d042f68a248e835354a7b45eda2b228a42f68a1f16860a543a04b439686049a514c6470d4645640038a288bdb45642f64b5f8c9e53dc8e2927a8fc339e40b18d5a8bdb1a8c32781270c8e3df415e8007100e201440587751eb61b5c5af84551f2a2cf47dd927b14d628e429885350fda170c8ca8a17096a3ae41dc87e10bd92d7e3518f7d100a3d6c00381270c8e43045144b45824e4f448604b438b3618a49e94b3d8b363f7a511c07703c1213e14d89628e83213c11446a3824e288c351874094c747940f042298c92190c307860d0c1618242d3942d05b208a4133826914c61c647d183e50bd651b42af4b2989321342351c7af024e288c35182ad27d91eee3dd8a62964f04841a293fa96371afc35e857523992c568188fb2961b1984a7e4a238c86191c5118881176d299e2af85f094cb0fe4176841094c7169c38c85ee9447) (ReplayFast.packedGroup 6 0x428619093a0984f335420d8c26a1330fdc208507b89ce13ac97c5079a5aa2254834cceb1cea3342831c6150b0e418a832c4e70a09418e16486c6a0bf161c273858109d217bc2ac4fd59faa339a660cccb07123302827c03d017e146281ac0af205b04740c34fd59972319c961805900ba4c846714fb18156061a7cfc0b92586017406f4f9d8c2a18847cac03d0082111a401c03b10053e1e1bb849a96ff139c2748b7e9eff0ddc80b84969eb300ec7ac488189d213ac440451989da13ac01585189e830e1c1834c159e8216043db87c5039230527a0c6150c1a3be47a04d8b8c2a18346c5868897bf14d4299889497af2f7c0ac815b17ad3d067a086889e73178479c85089edb07340ee4c1782522dd25efcc1702ca2f7a7b3c903024a29227acc02d09da13ac03880b900413d1e2cb859b17393d0627484ed039206b279ecf2b13e6264414d88ea9e573cac14e829714e53cae4c282991205356e6ad8b249e4309ac96f81dc9e0b161c16381ec8a27144c65d4c7d98fa0cbc1968cc698fb472c66c42f989ce13ac17c4513999a144c63e4c83990633aa77cc4e909da4ac2773c41b0f19320e6418513198908c611892b498eb33ac65c84f518e932266448c8e9dcb303c9768c4e9d9f139c2748ecf20a1333e5458ccf15613a9e7538bf5829204fc5fa4ed38b020772767c5870b0217ba609d2c9181d2f6e6098bdb02be30d2753cfb117ed31b60dd81bf18d93a1e30a860d0d1531e663584f518f139e60fe8299044132265fd84091911329e63a8ca7043a303a2aec4e709d2016402b855c9ceb177464a4e6382f225fa717c0bf2619363e091897e9b17185427384e90c1a15640e4868b1aa30d0c2ae4ce1a1ae334e19f83f097532ea41ca4c7fa8fa20ba617d191163d30561a087ac97db260c4f880d516452ece4f9898501aa2c925d8c49f0d912ea603a8b0a9723193c1f74137867e04da5c7c59705212e2603a8394970f01dc0ab4a0f941e1a925c2c59f0c5614dc9479012970715542ab80609703388c0a4813f1b3247b47054b718afe4d025acc62b14992d1e3338480968b0d1c92c4b398b82268a583c2c315bb12843654adb8a8e51da56ac29d0a110c4600e8310954b00f4020844a94d33db43474a518b3619045ce49e9810e169c03749d595ae0b3a4bdc0d51b3525ce1ba8590915b18e4a28489596e2275445690ef14d225ec0948a51112a1e6c7c182b712e522b65288bb1115a29a48bf883b0ffa25ec88b90b913d122b68bf883b0ffa25ec14d88ac912b22544ea4a51858627524b9c97b27e227a40fe897293ab27545d9897b1d8e20140d5917c93ab0af45d949d382423b5a4b1c12510fd23460628132919f0b0c8a448c3a30e41d235ac5b1055646ec35a48af85722f62456d1110d4d22a615b910c914f056c6a8480d87f620341ff8283100a15d479b4895890e12241fd834b168e4d1c56e488186660c523f7c2c305ad17b60fe8637294d15a632c8f36872b0e545ac44f78cba17b21cac7ef1722196c27b8a51057207fc58383f90ad22e3c34c83951076258c7698129298e275424587390c7a50e2435c3f92159213e14b812921a11fbe2b48b8f0f9b2204826456989ee29443e689d5053218dc0fe896302521fbc27b8a51050215ec2b446ab8d560a022b4c56907291f364b184f714a204a414d82ad0d4204d424a8dec8f633e0c3ff86a88f5b13a4273855e8f4f167ca35476da0e61eb429f452b85724f021cac4f714a214ac5c7884f0a562e3c1ca8b890ffa13dc5288fb927022e0475889d48a57258c29593f113a914ae295873d09ee29443b6897316b11db627b82b714a114ae27b81ff14a114262cb86a4872b1ff427b8a5116b20e545c08f2d171e3ac44ea81fd053218dc8c1873d09ee29443b68280872b172428485850f8a1edc1a0852b171e12ec93c82b1209a3b541b381dd0a023e6c1ca81ee8a571ff43d8859b0a551dee2ce8f408a574fb4319905e8a1317243fe84f714a214245c78963024f166c319812685c714bc29582e327a91db609489628ed7073c13a470f9b6a057c6a645ed8b7e3caa27bc4f7170217b48078b8e8dcb18f406a82268d47038c96991b88bdb13dc5c085ad115e22b415285ed056a0af45c8911527f117b6152896316b204948ac89d50bda2e2433f8835172119fe2e286e48bdb18dc2cb950520ea2e443f982c11e2617b227bc2a509ed17b60928489090e0d2c1fd8ad5268e2ce227bcb59057e17b45c8828f024213dc323c83b233517b62f68aa50b3a0b048788619254243bc5c78aa522b227544b1829d20ea1fcc7898647268e2ce47fb8b588c8f2a945c4849715aa0fa473145ed92c613bc8ac89d50d3e22bc4568b0701aa17b430881f90c32188c7bf80bd1e0a191c5c890ef2542172c5c78b89170e156414e85331b15191e8ac89d50c76137c34f86950cb62d641fc87d90f2a3ecc9118ad48bdb45644ea8b070c760a2c765812105822e440fd8b5907f244ba2bec2a9284a080c88c94272069146603680208a1b431c24444f7a2f22c1a22dc7411722113c5a74459860247621a9c0cf14d50d3e0678a38836300dc0d8434d8ca23e7a159c609105108a609591810c0a121a0ccc3fb0256122a03fc88100fd049e14d86a480ff01fc2f681270c8e2c942cd862922b228ac49e818d83fe274a0a8c6531dcd)))) (q (q (ReplayFast.packedGroup 6 0x123c23b8e9690073b8c83b4315a16a49bc2ac42ef891e23d451488ec80f32eec18a88931776023c8168bbb00f2200c047858103ba188c3068709047a2fe203cc3150f8222044108003177601e46488cd5197e02546138be926760d7417784091812045415680e485df000c17783870c05208680b83151f0e01e2401cbbb062a224c04791ae862b2eec03c882117820c545b186210c46200c06482cb059a0a2c09a4bc180060b942c6858107064cec664809717d11cce00182e518250c564108bbb00f218843118b630076200c06490170c06125430a85870b1a160427484eb0996130409a94af075a0c5402f82a50e65208603c8bbb10422f040478015202e16042c6800305ca021c1c186150b0e139c274860d092a132c26089c90d16156496a889519d6332a410c07910422f064018b63a5c22f8c04b8c8c90434bd45dd8079011e005416687f0900700ac27684eb100501e65ea809b10422f045b187c11102322c60d809b191e106c17c8c53011e1c2404d809117c6023c00182e517f63224496814300f230e41778387204d1f0630a86210f82111a5b1cb6317a92f06410808f205a2eee17c8c6696c70274668482197aa208404d82f918a6224e2668ce290432f5404e82f918b233242608cca8f830ccc96b4709822a061a2a0c1152641144e32d81ff1019138e27484eb27110bf616e830685f3027c64a400399724edc65c84e709d64d6427180031df231da001c4e31faa000c17c811723da31140ac8bff18490be60019143197a144c7ea8cb919c60be466380a119b2139c2758c71180a0094901870905fa0df45b18bca8a2732e467182f91faa05cc95f40039972338c17c8fd50a823f545dd84e31972338c17c8c7d22861f04289810909ce13ac41080250db6010c37386f10eb20bf465c8ce305f2450c7ea84b31976335c258810900621854310835d06fa2f240a48c9900fa4dfc000800317ca484401d8e2f089e111c7a084a690433f545dd84b309c632e467182f918fa450c3e0810904b6139c27592ef25f2045c17e8c2310422f241ae86db0dce224a5ddccb909ce13ac8658cb919c60be47ea854119c632e417c8c7d09c6144c8a187c11faa042412d8bbb178220845ea86db00861b9c3b7889305f22f0c08b91ed189d2f0e60183cf0bba2fea5e0d07b19712eee6718cb905f231f427191430f823f5408484e709d6009460c870916c64be45ea4b639faa05240c04893827e4d22410c025004e008c5e08bb88f833be463d45db827a1f022a0c08f21b64bec03593528a2732e427385051faa32e467182f9199a0284979810918fa139c2758cc30072144c5e980230bb61b6c02186e70ede4b0c17e805906ba01f49bf83cb00c62fbc1c3808c8a2732e483d8ce289c732e467184e709d6150428984e325f22f4a3e0c0b51881138e65c8ce30a82144c30a860d0d1a3f5487482f918fa139c27582fd0a0a0d741be8bc717962f245e180390cea12cc0508395091e1f045ff8bb9004a208464984e28f832f1c01c8bcb0c2a18842238bbb0836224c3c645418a8207040e18c868a8306bc27484ed194a06d40d68c808a27144c7ea90e91972338c17c8c7d0a82176c7ea8099004632e4273850526f2330a2edcfd51972052409f8c0d1f3e312a2a0cfd5197215042ed8149027e2ff47cf8c3c8bb732e467182f90a82144c7ea8099004643a463e906526f2326a2a0c5131faa026401186150c1a1a348748cb919c60be463e84e709d62f842a08c0525860bf4282805d06ba32f48f69203188a1ba409f8be68a833f5404c80231972139c33a8821027e0534282839505f2139c27592c305fa01741ae848f1846138c01c8c2117fe3002271c4e709d2010c7c8876f0f820f3c1e585db16c615045b58bab09c652925b1c9b70a6618d458a8b629847300c8f68c42904319d44108fd497c3144c7ea809900461854306868d21d232e467182f918fa05248328be10cea20864108c3297c32f8465e45139faa43a465c8ce305f231f427392f318e64bbc2898c9f17c2141465e4be183863f540a48099197200e427384eb05fa2d061ae8be08a273f5465c8ce305f24bcc63992ef0292335c258809900461854306868d21d231f4018862109d212cc64e8675038632648a18cbb0072480c36d80430dd21bc43c78c23089e42a49618be50096017c71792d1088e144c5a04c238b0e16348fb84631846105401e8e2f0762129a8a1d065197132667ea81491972338c17c8099261632648328cba9933019c01184e709d6480c37490cb00f931ce7ea8099004643a465c8ce305f2139c27592c305fa141402e835d23da4c2c033813f00fa1ba46399203197a12cc65d4c7398e6070c64c512987c615727acc1cf1edd2f9e03e937f00ce2f9c7ac8c4497832f0497a8bc298e7070c0de8c9d25ea31ca88fc92d126a0c1448d5119988e04f46045115988e0504656510f86560f2c3c584608e17060438581f4a21b00e41908c3298f700e401b8c7aa1d304240838c9ea1b7028498450d180ea26aa616ccd9185a330a866c00711e52fe627384ed21e6068a4f1c4e9260a2fe45ef853b13c5432e1ae82fc9ceb13046734ceb9cea33aa5fcc4e917f24c125bfcb7f0729301e2ca8c06a18f001c46942198432203a856cc83111d42a627384eb05fa33241ae837d26fe2f22852c4cf2059) (ReplayFast.packedGroup 6 0x16cc04181de908f041405084b302964aca209c07f040e08fa206c4130bee103241ec73d1f0620ec3ff848b0ad61aa2413c5b103c12086004803d17b90cb631a903127f501462bf81e28063167c918400d8c6a2c52004c00900a20034895803080a707ec417404f8c6a167c8188c2a806300240288635001a196c7c7889b005f3a9478c9238805b16e415e90c480573b7c75082bb163500264108009065a2152005c07f21550026028804f005a00ac0058009005e00c4196942d00a622e4156882703be20f406a85b310ca0bb409881231ad117862dc85e08d5f168c3574053805e00c4029405180a2013c017803100a621d2422c13f027a33d23d2c63320250146028942d065a0a547dc888280a31fcc750800d1f1e21ec2958050809f1e94006804f1042001c423404f9042013c14a942c809f013c3d2862b005600bc43e8f8f10a6077c28485b30b5a1fec422946710a121f600680070f4b2274027887d225600323b6cea11671013e196804e80a32084423404f9106232c3b691590f4a01440278275107a00b47d28d86910f0fd485748679d722e5459c48578bfa3a92426c7f310833a84a7b482f89be3e82410c2a5285908a67c0857b0451200e2cf903c8fef05946d6404d9baa34f46d4400d801a3bcc02647db82561eee45b84868d8b165c3fb432d85620cb2026c04d105d014e32090d8809b014c443884101aa00b4015802f006236540ef85ad0b66013445d4053801a00b40178fac809b0bb4433400d801a1b14027804d00a2014c1618f2f1dea45223d1c3051e491db60678854801b00343b641f38c564a5a006ce9f00a2174c162800d0f4607cc79781ac8f4b20f412f88ca8f47002c7ba476d919a221c8ac884104be01440278275005a20bc63f8d850eda0a94016802b19de013c0268d81264205346b8476d805a31fc6c146c5910e233406788568c9718e480d44418b2e3d0a196c5b117e50bbe2ee832d03ed0ace8e0807f0469095e5c48930842f001c4c0405b842e23dc1598903088223fc02d89010c8a23c447c874111ea3fa412b88ec80b70bbc477805b11fa171c31486c5100a192c7ad853120263b4447646c58566240c22088ff0c9e456a325c21711ee0acc481844111fe193c40387751f7623c202dc2b31206110447f807f11a618a402d87ed0a6e141202dc05b11e60bbc47791950a620acc481844111fe01fc32588d288831b1422088fc8d8b23c431f890100b623cc17788ef0566240c7c487ed0cae0c52220c63f12020acc481864111f223c452d8b3c80b7085c47b805b089e23c202dc2b31206196417788ef0c52016c47e94f3100e20143ba8f5b0d8a23fc5af867711f214dc3f685cd08811b1631f8641120223c459e88f880b70acc481865905de23bc2e3805b11fe18fc32086c5120223c447c87ed07ee2cf47558ada80b7085c33784150eda240402d84771d291db615989030c523c8c47a44418566240c32c86090c8a240447894a10ff2201c8538fde85df18a417788ff0c7e190448088f1088223e2177c2ef0566240c03f88d30c52193c59c8729900e1dd412f867a8d8b0acc481863f0c82240447888f91ef63c6459e42ef8566240c2e082ef11fe18fc320890111e223e47a28b3c85df085c3a088f08567085c47b82b311fa23d447882ef11de0efc7d98f130f3e1b1480088fe8d8b18a431f86411202190c47c42ef91e223d410b88f705de23fc31f8901200623cc817844f0efe440a177c21711e20acc47e86290c121d0417788f90c8a24042cb8a4d1fbe1fb43fc86c50ba2128ca5088f285df085c4788741056623f447b88f507f2406417788ec869b097c82542178c12085c7768902842f18a41a688ff0c7e190448088f111f2085c47784418c8623d210bc34d11fe18fc480872911fa190447c88f100fe234c314860f0c12085c47a8a41218223cc3fd846b22d612743dc884d0fb6110210bc69511da0bb43b687a5202614c429987f90fda1d4c8ca88f30cb20fdc84c821729551ca61a688ff0c8223e431f89010b3623c4314899f11de23d47d9834b162a1e5c14a87af0ebe169c3dd8fe307be23b21a6c34d11e1192e314850584be28ca1a6c34d11f21914480864f06290d36337807f09de192c02d9278862b428c47a42ff948223d202dc05b0c7e23fc32288f911ea23c43a088f709260bbe1fc869709be01fc469862904ae240c17788f30ca6084c3ca87a3090e12dc0ac815d0e510bbe1fc8697200623bc7d98e150f29095e1fc864f16be0fbc51088fd11de1f8c12b94fa80b718fc47f88f10c8a23e424788f511da016c8438c2b11e620ec24e849f101623bc59c890280b723c432288f9091e23b417686ad0c7e23fc307860900b60bbc17f882114ae110217fc8f111f223b417685350a761fb447e85c305fe3a12177c05b0d5a18fc47f88f10c8a23e4314844d062a132417785350a761fb493888fc862b113402d863f11fe23c432288f90c1223dc23b83151206193c74e85350fda465447783ef11e90c5685a926f1d7a1fb447e834d11dd016e31f88ff11e2191447c86290c1e18242988821062a240c3278505089a0d0c17793b100b6044c33b855f08961f8c1878ea1212e23ba282c6450a622084478807f0c1e182422084450a0a200a440c59d24c5208631f88ff11e2191447c862911e60fdc228901b11da)) (q (ReplayFast.packedGroup 6 0x39745518e649c1f383c34848fb817a4ad4072866511f539e631f851b1d6938be15f81349c4f0f641ea80609c2b18e431e89e09c1f199c2218d870d0e0c3c82843bb87860eec4924921828e3472486c961121a0ef44904e0385da1e5c3ca875f0ea6467c0a78a649b5313047374d959bc6380c2ee8e0e9b0f199ca5886869b0b198c7db82c70d15360e99a93370271200627288010f5136060fd89869ae312141a48487024a23b2639c1fb13212ff67ec859097f715ac2fb848497db18dc14c82f0979336648e08e94975b05e491a4835857604ac41a4ba19eae36fa5ccc44d16b12b664358794955306140c18aa91706133c2f84aa9830a060c6398b8307ca17c24ecc3e707ca226c16b48a983fe22a409583ff0e55265e0df8c328feb12e43fa86a88a5b495c3cb44178ca63ccc3ba918b0a2a105c33b42438a5a4fc465e900f048643bc4e8899d13c226d44ec8bfb132e06545f289ec93b304944754997a1de090c4e8940b132d248e1538922932f22f44f8452da7e222f412190ef13e243bc12189d10a5a27623bbc34907861372296c9b50a5a23aa391c7412039090e1538eeb048514b61fc8741203d137609281791db6122222dc25f0caa19ea121c8bd21de090c589824321de116c5548ba104be07ec3188b670b620a9c8de89710242077406a9419032a1e54390822488b743bc1218ba10caa07ec3188b670d2e16c434d8cbd16261d044b883f9132e035456c840f1e061dc4a0e8b98848716c410790ef0d36090c5bc91d30e4632f45918ba913060e4426e88950b2a0fe40fd863b041e06541208777175a3c0c5728fb3069616ec1df89970f2e116c3d7876709f20e2c29883010a591dde26f8bdf0cbe49b2391d0ef156243bc5bc83490b620a9c59194170eee2fb45324243a91e195412f8bc321de090c3918be5163d1c8e87782a7163e1ac4a7191bd1daa4e6c9f28be70be1090e12186970caa097c0fd863b09be083c87783f910d62f243ca87a90e3a14fc11280d5185e24647de8fb31255090e32a825f21de256c26e81950e462bfc06a82428e4743bc15394e31ae1090e87782430b2a2dd41c8c2bf17f9090e12f81fb0c7643bc15382250e461c943d787790a7e13e41218aa10a6a14ec599848f16de2dd433683909ae32f0c5ba4d6980ba439a417c1fd105d1f7e29881a50fbd2c3e8ee89df0c7a2c3a69ec1cb03b533be059930699d702b4037937c99af008c04d8f609467029c98a427b853209ea1e6c0a10cf619dc51983cc8adf15cc2b790848ddb4d2c1af86ec9997139c32086268d7f426c29746bd8a5e1af435f883b22a922162d693a685df070417745778cb614bc41d869507f212142b985771e6e22144024cc38cca15143208688994b181413e452f90163b1a1c8c5a31d7601fc2748ca50b863bac99292010bd63b541a0836704823e6c1c8852e997b0a9c7544cb98b4617a2431c45510c5329634d85c30b46164264fc5a30bdd19c634b8670993b0b047db4c9b8cce11ac7e54c998cc61a2a64ac54d10650d5e105835699274a747a78fe086b303ac1ac86c0989f190423586670d0e1a2c2a8855304e6324c0208c4f1889324e333846b1eed323e2a69042989f313c82a4c8d8a9a3ea2645c69307f241747d94137804e00a431d84fa8013002409b4b8380122e0a210c009084132260048ef098ff00247d14c7d80123e62102c009040931ce00492a4989f0024829435780120d5a625c0091e9531160048e2680430024010406180120182621c69f026930f69878eba98733fbc0b581631b5d0a8634982a090d71a5c4354307823a0c1a613c039214117b614c85ec901b196440641b1804e06c2612c59d28fd034e2ca80d28c8718e43214b9f80ea2e7a3e7c6590f9d308e31a94a48cfb169c33e4c1b8c6a53f25f0c66117c1306630e82b290cb0ef44324c058d3e433a601c6371cf1300608781868b17043c99042e38b160b8a56ac63715a9299631c8a648f4316fc3d0477d8c561df25fec8bd22112f7631e8bdc97f71674a074bc18c5a2f025cac0f9172922e605a88b885fb0c7417e42a984060aa25d8c66b17612fe61618b5297e701fc8714bef80fe432211dc07f047508fe03f823e847b01fc11e4be780fe47ca5f2c2a527cd2f8e2ea8f00883f1a4c20f4be187f64102086c07f021913f696184fc89071d042414bdd83fa53825e9c63d23592f2e34b94de8e77168439d4bc98c6249725e3c6311c29176634b85d8978718b49234bc18c9e4f8a5ddc59928a92e5605980d696c702e47ba450180fe140213dcf5b1d7e07f491b856d04f52c6e14d907090ef0aac43b4b159b9a35740af8e2295b737340b28d5c94af056c6964a4d82b23732525c6090c1e111a519c109020e19ea514cc2b24c213924eecf1929e5233677b88cb8a8e53d245dc3ab074e164245cc145260d22de21890fa8223044407780f3087e489a3b4c7690fa52276035934e9137002477448939fb20fc41f585c9272911fe00489dc860f3d9423f42f385ba0c7417942f78046306436886e90eaa4dfc183835d05b60bda22bc03908ae113c9a247658a2a1d941c548838012185c343938d039e42fa43ec62b0c6a2bea43dc62b0c6e3d7a159c119056521d62dd87c30ece0ef45254865868e16ec1c5485583e207ac78a871890a736340a48d0c855301fc154823a90a3) (q (ReplayFast.packedGroup 6 0xb5c08985d719c243847f8839f14ad387605f91b088973874225868108e233943ce4eb99cf637340b58d5c9c3b199c75c844b0d0a0b5c2388187014e2b6c3409087084e3a62225c44b117a387275cc2c9117a112c23886671c3a1a0467292b721c234fa739c6151ff5144e15c851298e707fc6394c198b2e3e5a5c2c0f9243d04e6055813887673f8c1d9419d855a0672507c1151f61154e30b8c18833f154c0cf42f781220bda2ffc2bb0bfd1d0e31687428ecb16fc3b242ef81460bba3f0c637141d1b262db8b848897338c22584311d31112e364866708e23ffc3f0839f0736112c2018e728fc311c47ff866714ae1f8409a8683050a0b5a3f0ca57026a421c14284270fc139ce7ba905499a70aec75c46c98bae420466986672136421473986c8a10b10c458a4e73858242123f0c7e11c4136be6d78e72a13712ac74c5099827e2f32843c2870269421609a90849d733ae413e4cf3807233ca1dbc5890b1e0eda842ce0b1c46056c6ae5081867e0fc605783f0a0f70e545cf8ba899a702a466943b38b1a161c1d942878d3e0a1a832cdcd1cf6059c7054d27813a349a68bc6150c26482a4dbce93240e3932202c1df136e10124d0d24909f115fe301933b06a226820f6c57f03d9221668b8e09027e38820cfc19f1109417600b87f09fe33fc471250559fe2388a829ce231a3604fc7054139a5b6485205cc06d017204e2709c26b05b135e631f8eba843b384c10e8d7893af294c14b89d6997732ec8114e318996061a6e2c09b013a3912429c8531c2d21167d788451b8a35ba0d8ce571c62366471c810303611eee1fc87ba99eb05340a58cf4a09713241f45041917a1262002c0051c19347e7058d990286346a2bec57d24a20aa2387c70f1c2d32ee65d81351a3d32ee65d84c50582128468f93292796410461c50439b62058471f50419e5e409c02b85d3226132ee23b85d3197540c60fe90fc997740c468f4467800630cc233831d197540f608f8478a0634a0c09a501d812602646764ffb8c1a2fc434442098292341a010c20900413ba609e814b1be1387624a8fa097b738746ca8ffb027a3ba2150c63505412f5e5eb8bda9cff00ec912806b019137460a181451a1937160a48cfe8bbb37446d885dd1b8936be2ee8e7e9a3f36bc16190fb1a3d36be26291be95b72b6c7054d9d9c4639b40a08e0a9a3f36746ed8daf02ce386a689cd071a3e17746894d9d9b3a37ec0b08da69b3b05748404d979afe36742ee8d96a033056c6a94a7d94fa29d453d87a115053e867488e4b0bba3a6a7cdcf9b1f42406280dc8bd0935406669d815f1b4d3e860ad81591a6134fe69f8e229dd335fc2ee8d9c8fb70fec3ed4e6b9f42378a69fca4d1c152fd67358e1094af2fd47748a571a7d2ef65de8e22a0033664711813d1c153fee6ca8e1d027a365a7e2c54b00c139ae6bf813d1bc5387670e8e109a3334640a38e6a9d4f4edc1c14d9f9b3e0232679c0351b810e0e2c0858d07050326311862101910816102823c97eb3ba46d14bbd9f8a35ac09f8cf297733a9c5df8bf5177204f45de4fef91be259414c88f69fc74b047994d75802e068a685d22f010d340e2c281e08af3340c2bc8d749a07342c0a6814b19e515e62bc8d02921b175c7f143bb8bae24341dd83bf12093f8e97192b89fab48342e99502836308740d84fa98b2a18b493f927a9b3f005c8984b9783ae16424dbc58503bd0dfe4db837f172d176e08085da9a6718dc28444eda6aa47d42764c4b823e072c13a47f7866a3fea026c7f7009903260648c4a88cf00a40508fa8809b01342338d3302d6367a7dbc15902c237da385c09f0e153eb69aa801f031e47e2276c4ed0c4d3ea61928c329f4b35246f181651b613e8e7088d4902be36c27d0ce1102b236c261ccc391aa6386c0af8dbe84cb070c1324b35966a0e52693c6f50dd64d6a3fbc4670fee058c0b08d26833b067413382389f3f1b1c2544f9b9bb6350c0b28dae814b00ec0528060966b14dc59a441d87f6198420e4f398b2e18ac79c407380e607ba38bc71703e93e6613b829e84cb0cbc1324ecd887a03d21e9c5a507a516b62d686411d99223e20d888e9c6b1a7425446ed864a0b743764dd58b0216341c2422d80fe08b43134d359c6a06cc71d4d2fa4120bca10bc21712010d6632c83589a57114c8814d2987f21afa602d0f713450d5e15f90b3180a4aa41ab47f79b4237540af8d3488cf119c0b4815d02ce34a2233c04d02b605646954005800a1fdc0ac8d2e800b37643fb8d408003119c2048001000a1bb27c8ce911a360d7c7414f8f9a920e247214f87837606fc7144f77800e25fa18ac65b06293d7e1fd88a49e9f11ac7d549c58b321f0c3af8361138a177a7a5c63d2339144e095851288ff046c057847e9e87139c2d68590845701fc1154f41817246c2004c03b00110ec62c4858f07613cce2c6858707613c96053931707524fda78ac41b01664dd2781c11d08f1218e31788628fef056c3fb4f0187f2192a77ac0d5179115a69e38ec10ad123ee8e088fa9de30fdc33091389dd3039c69f815902be34da76dc13d1b3537766f48d6d043a3772768c4a9094e17449ec4ec79d8e23dc0928a3c9d8f048c095894e9d7b1e7c25b4c4f893a313a75ccec127813ad66cd813d1c493aae0bc917b024a51143cd4e9d82f2048c9728b269d0b) (ReplayFast.packedGroup 6 0x455602c8086a293033c3f65145819e2bda8a1c71113f544e600389f68f8f172c334880c87fb0ff464941f382a207cc3f2856b0f8d2b6656c8fb2a263098c3f64c0586963012893c3bf071943a615290e9051e53b45be4f859f0a46a222dc63108b500be3278631005d44660038a42a213124c93c50fd854a2f942a8d3e503450bd6320855105e926862ca89a0a1ef125473647d58c5618dc4df40538cc2014a2b3c7fd0c6e41d42b387d4a1d30a9416a50e78b9e51da871c5cf03e1437657480cf165d436e0678ace9f5314ec7d450d9819e2de2867c00715f543267968b66a18b4fc44d44f399c2e343409f8df0869f2d341a78aee84df01fc137454b9a3639b40a78d9886ff0dfca10430d8b9a0c342a49476835306a42a594089e33033c53d426f84de1a2a652c2ad1c252b9631a862b144d145655880cf1515142659c8f1923510f0657280cf15810c0e2cb862b0a6e19442848f390ff61fe43dc87c30eea51a428a85df28ba19dc0d983030782042c06786e0882f0a7414d898684ff04a4652827e848b517412284168d571a943f98f1302521224243857b0c0a1aaa85fc8bd04ad42a62e694089cab1864345441f8cc2107a435c807100a395443548758cca173c406c59910e91ede0fe880c89ef13dc94e81a50a6207b43db50a78b924cf2850c8051eb60a6c92642f18c6a0bc284dc6650c82496a84cc1a5119d299e53385ee8fb319840ff87d8a10f446462e508598ba42646235081a5fa315a836cd8d1c2e04f46f8501d892a400277ac63716751c5e0df87169d6b3ad47064df59dea39b26eac1ff22c136ee03f823d0c321a226dcc33f1e0536be6d78e3e9b5b36b46dd8e189a9f009486e88b8836b06d40df8e32812340740488d429a5b000c1728dd4845b4efc11681da889f113c6964d37944e114c50d4d2d94f6115454b48c99192353c6dc81651be923264648d3702ce34b2102cbf3027608127a1cf4320d93ede0df87149b5b36ec6d648a79f6e05744534fb79bee058c69c4dbb9b763edc6d240d7820a035a227c453089e2a1a830cddb1a8605a470d4dbb82ba05646dd42cf8d3e0afc85982cf03b6340ca658f430321417e0948dec9b0307fc6c04fef917a41ea4ebc637005926267f789d71fde0a6c14e8988a0ab1a3c345864124bd3f8e2548e989b5b37640b38dac921f245448388d50422243a7bbc05d04e93d467368f1f9c46053468d4ef59c46052c6cc4d739ae6225276dd0cd12913a7615e91269d033cac4c8829b13e537f687a88e512fa0a6447e4dcb815a47921f6c05907d9368e31a89b484cb042c13249ad8c6a18cc31b89ac9b230afc7c64d7d9e5623aa6adcd5b176d2f4e4808bd313011b6631586d88cf3193c78f8678905f1a6441748678b723d221f1c45510cd0bae1fb88ac84df09bc17543dd87c60f740304d739bfa2c7a6b2c5a71ea133c65cd8982995332a444a4ce19db648740634ca99eee23f260bce0d1a3a050c6cd4b5b84822d6c77b4bfb86d217ba5e9c00713092f2600388f694cf170c5334b9b973624f2533c8c314cd2e6e06789029707161c2c0905f0bd12d0e1fc9060912702a44494a519b9651cc70448c982d205ac6d148c7863e0c9474048c596ee2d0c5bd48c386860cfc2f847298c9e18c43948f7c82fb22f40be8851892a338a026cfbf00991a0e1fc94e4881b16f432b903286131aa45fd86a685e318dc4d542eb84da018213eca210f3d05f6779817c843b166c006417d82fa11c4a7a85a71a0217246548b830b4e17247eb87c482fb0a94175817d04fa0ab4184844d043a24dc3f48a24843b0a5445e840d04390bae0be82ad061222f458e897d0936113477a89ea84fb22f41848295089a2ed458f8aad12fe18d42cf86a50ff21fcc3a98f1316ea511c1fc8a6d081e0a8c617417d854a0ab43418309052a47040be82eb135e09f451242eb917a18d417882ea881b18d417842eb931a23f406a84951b3109f631b82f0843b28944c688fd01aa12545e4417d917a47041848b8b13d605f41648b1d12fa035424a8fe31b2105f645e897d163a27ac06a8a6b03fa23248e0866708de0a54226885102fa0b5c12d889b17a63f8c042871d1ae633c476f813f04f905f606a863d03fa22f446288c7052a0b1c46186890e7219043a987211736103411382eb032e13d410e817d1af9214645e8b1d12fa035431e81fd0cce0a54340868505ae230c39c8721044e0654428897d19c205e40918d6491870ad49e34683854a0c244bf866714da305c156897f163e22f45da8295185e27b434181730e4b07f40a986fb0dfe3b7c3ff88c28d0707f445e8bb5052a113474e8a5105ae096c3418bd30fc21c942cd8779173a1034172946494a322f45da82c720aa29443444e9d83fa22f45da8b8d0d0a0b5c82a856d1d39415615a907528661fca7fdc2b914853f8e15d8a6a9f5f3f8c71242dd85ba3eba7f1cd9b0292347241bc597106d3f3e7e78fe302ce05a46984fe39a7605ac6d34fcf9aa636fc0b28dfa9db7160c2c78384889724ac493800711dd0c2622582b109290b7676d8e0c84570b7418e8308841b08ac1064209841235fa7bac3511f9d1eee09587ba99c3310c9ff4481917a1252225cce308961204670834326d1338674c848108964ec408f82d721c210c469f4a5797fe52a2240cfa108960cfc240811d023e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18348d7868a822f0b7c66f88bd09ce1854306868709d21a2c08b8d6120a2073c16f80dd09363ef48948138822f045c06e800305ca16342c083852035045e1c182df01ba185431084e909d63dfc8278445022e4d5c7e841178c421854827844525e2161c2c683ad1852180c08b8ac287070374240908685bf0b7c16a8d87210e413c3e08dcb1ac237d400182e509ce1854306868709d21a2c82883d31b0a037425642df85aa361c843800305ca01b42c68d0b0c2a161c3068687264a157216ac8bd01ba1252149c2c70d8d0a1e6368c8682734e2c27188211852183430a868b11361ccc436411799822faa06ecce702720b5406e84bd05be421206ec6150c1a1a2c1438117052644f406e42878c2a183416a813900060b943108581029e361c5dc84bf050e410216ac3830f5a0b548e0931928490b563d682d505251eb63d684bd19c51eb63d682938706188c765860d0c2a1a2c16382928f5b04e43d689e300da4c0430a860d0d0e188c55b8eb72599278e15283838c1a338c30a84bd0d160e0c4f14ab78b0e16042f7855d0fe1278e09a813913c627a684092fd186a05145fb49e38c1a338c30a84bd13931a2c491cef91e0923460dc81b318d51eb630a858709ce13a4306868709b61a2c1a08dcb13924142209cbc522d62efc0a38c34870744f495a42df9b0e0b5630a860d2632075ea13868a8273000c17286150c1a130426284c71fa21a2c1c181cf02360b540eb80ab027253b499d8c451e66311c6648cd5181232fc5f4840907122adc0948a0883af131430686150d160b54260813503ae09ac97442d58c460b34165828a83af311c5e681431811068e0d1817f05bd068e16f869d0b8a0b541bf81a306da36720d1c09706fe17140eb81a302fd075e2e2869d01725124209932503ae33aa16fc2df06fe025c03f86b1092910de008804701bd0db6056837713d10b7e1bf8d9d05aa04d47a0869f244a025c101807f0f5a4e6c25484ab092610dc1b682de8f5b0dfc6fa467f9e1e04d216ac37f0d860dfc16a867f06fe3d4233fc9230269180602580490f59171e633860102f22dfa2b0c5c50abd147e910920907690dfe1568097812e329c80b851f09ce13a4659860113c60a741bf451f8b0e3b4c96694be812f02f404b91bd04cb125413241b5836a34d21ced06102c6057469d4265812e329c2e38c51141e36720d8cad705ad068e34f83691b95025e2e3806d017a315c87980ab054a025c80793cb0345025e24a80968347068c3f84097817a171c152806d012e0b04468828a812f02f434f85c718ae3d94a76867f073a0a942d98fb1023a3ba4879874b244a3bec219836b1cda3a446ae8e571b323a541958097004a086c1328e9b0ac247c428f81b0873b0e741b4467f817a171c62b82a529da1a7c33f8d7a9df73dc42554d059e8237d262bd1670179214616b90591871171e42880bd1dae214405e85c721e60b2490c81c5a996076c68181c5034525ce160929a8b8f214465386c28727171c2c883930bdd053e96c8bbf18ae053c5fb48519a0a25cc31180bd05160a9c4284d87a4263172682c973017a0a149df4973817a25cca5d84951a0925ce77d8f651a0a1b5405e869f058212ac4918495201e0bec24985af06a20e141ce89729247361c4914efb994e4b4c67a4ed5a01e0bea6c3c69f058235ee9cb84aa9247248c24b4d17815e3bea682cca723223d44653c2a501792c568368d05230635ea292d3250be2170c99741918c2214940c8455f8be2483c2f743f1a1ae40b21cec39d07e114862f785f10b86157a0ecc5210ab102f658a81d9017a04d48758844962b4ad40ec46c382823ce20ecc0bd1daa076405e8135092a347a0ecc1d900aa03920ecc0bd03b20ac438481352301076697482d8817b02f40ec857f17f1076658a81d9059a345c09a901c83b32c5405e869d03b202ac83182c9180248946c341d9962a345c05e869d026a0b5c36181d9092e40020ecc1d903aa04d48008377070217bc6534ee9815646ba58acb151a2f4ad405e8a0f0fdd31a67718f9a817b12ac05e869b202e49e424985d5070102f605e80ab180204d463482c9092a4192634c0bd141e2c5609a8c68817b3ba409a82b1203a3ba415884a9017a3b8c2558b1526764eac1d483a71a2e47042234b15892a2c52071c01501c53ba62558ee90d36405c93c922309253ba609a8ee89b0f04d424a88c89107199c221878b088a01046c388829eef193c934867a80df405c2d8871900dd376e86c8a4899ff073c7bb85629143199c31f8d7902fa1a2a0a0c1411142376a0a0c141029a33fa8c8c74b0a9546369cd8cf4a3171f74622868e9dd312546ce4ca78c02329c4f14d059dd205146ed4cf590a633d4682814f1af5461e24a8df4a30705046b74c69892a31466cc8e0b028a39b2608cc1118a204f46345181892a414a05ec60f0c3a185c31080bca2ff199c9c68446a2d33b8c4224e518cce03b2684ce511bce051c6844ce19d42425a143cd2d050e33823c5c6090c1e11121e0cd73077e0f0450c43cb86560f2c3c59168a2fb11c423780609f8b15247e249d593aa47928b5cbc518ad43c68b590f0a0bb063c82e516b832207728add01722b50d4e1a98b1ca1a343441ca40ed81ca038c8e080eca2d30cac232515b8b62532c6818590a06f045481b47a38cba1e8a75eca211d79) (ReplayFast.packedGroup 6 0x17a644a8a450b8f42842954219854a08647a6435386a622520d8c1b1204d1636639899113a20adc8b0458785462fca2c0c1252266291a2b8c8f30532236a2b7c64f0c563abc9f44569824a200a2aed11916e9156676f8b1a848b18ac91c87f90eea1a4c2db8537048a1df228cc125258a21fc244834914ed13b629b83c722b2273a275c2c30ba613a604481f089cf4f746b844e3824a4b1223eca4329d62b32233c46716d2290c35d8ec11635119e6ea8a350fda04942de87ce88af3bbc58d4413800e23c21e9c2b911fd0ece92683b32471086615f9159054a275410c43cfa49a1fcc75093c087670a6c572439d90f600b21c2d2390c6a18ac49c43838706229c6ec81691a810e0e4538e18863b2edca158b248527211499d829285f348e491982f78c6a236216fc2b712050b56314868a859f184472a42939f3603cca2c80f4850f0ad41ce422f95522762086d4cd0219024603b809084330a9416741a98b9e06a20a7cf350bea3a9209cc03305ed047618f845682331e2c70741178ae215ba06ec635191503262588722810716747014037857615a2001cbc9072900066718003008e00dc0228e3100063e740008601008200fc01e84e919ba30c4641888f198900de04180010006180401b40838002000c3008041007e00f430a862109d2020c55280c9099230a485640c98006020c3108615154a011c025800108fa1362041c0010006180425e84bf170641a47ce80010c02010401e84e709d2224445a88c117be30b2001d017000500de00085870b0217ac2e3803680f34cbc16c40378002161c2c085eb25d5000e24a8003097e339a001c22f202e39d408b8003006e160497b80dc800700dc03c904f13d20004001858709ce160427485ef0ab24aec8348cd9181a102449b4079806e01e428c80b10002000c172858709ce160427485ef01ba1564834808325be083c0648c130002139c2748a108193000427484e70b0e16042f78559196233646318ccd108e3032041c06d0002188c11f8ad70fe101e601b89e90192020c03c41179a5a126203cc0010b0e139c2c084e90bde156408c403780f200da06ec0010b0e139c2c084e90bde156483c40798002161c273858109d217bc2ac9069112a08c496a403789320d7414982d50962000400182e50b0e139c2c084e90bde1564834889525aa04e477c8c7700f200dc4598c79190101e600084e909ce161c2c085ef0ab241a406e80030052010c3b783cf19a1000608b8001023a004490a80790c46139c0a78eb71b56086208ec2df00020a1c08e814f015e0cfc03081170b0218543068f6d0d110b7e67182870002132c16f811d0c2a161c2c0860d0d1217bc2ae818685bf1a142c385810bd201e400182e509ce41a44b5826b25be31d2143c60d0c2a1a2c0a7c1170b023c8208bc6150c1a045c4918688822f045c1a18ce302fa000408e84cb08f1000600082d904d6000496f8ed2823341a408c40018002338a08cc00309ce24dc4b582ed12250006000817d0c2a18340a7811904620b7c143417d88d605f2143c47906861a220a7c001029e22f42648494829f0be430a860d0d12000417c814f0b0e139c2c084e9039a17bc6a8414f8686161c2c085ef050e03745f8814f05f2362c000807909d213ac258846b097a2cac63d80030052317c6508c0b0206119a17cc2df09d213ac000817d16561a1409c807900060b942738ef9190631d44b442df800208be25e8ce68273000c17286150c42186c273860d039608bc276400199c622f4000849481bb0be462c80a318a50006743800104e60ee403c861509ce1604274860d0d0e358429881cf20a2374c1ef8c7f10363e7440b88151026197418283470ec9000630686150d1604e425880011fa2161c273858109d20b7c82785ef01ba414216fc66f0962319c0018ee519b90a1e1438c6d037231ba16ac003064a0c9c663429398e2316a000c00319ba0c9c03c866f000633746688c0f00022f520eacafd157e2c5c3d08aee822f185430689c881bb355c18d80790cde000c1728cdd182633146078f15186101e606e811700f207549df81f7823a3ec20eac11700f203740be8db90b0e16042f78079022e037430a84e709d2183487982cd1aa21a2203cc11700f207541c281d500f20a4c08b80dd1efe4c6416f41d580f2045c08c8293067e03740a7c17d08f101e61498079029e27a49cd8cad18ba052c6044079822e0374149833f02fa0b5481e8d8703aa324400184e909d62cac65f831d08f2044c610807901ee000c0148e730bae30541c181f6870b4c6420942938526185430683850d1209ac271429399ce045c06e8581052605f46bc91868527037430a85870526053c1e98bb88527185430683850d12045c06e829301ba04d47da84a8852727a42c683b30525163630d92911cfd0a4e30a8587052612b21c2cce7070a045c08c83430d0a03742c3862309ce160427484e308f205f42f7823b039a3542271d1c1022d0e1608b80dd0c2a161c1c2814f177205f41e9d0e11f3d0e1608b868501ba16041e988a1070a125475343d3822e037430a8587094e12a41d986c703ce233a1c2c1170b0e160499d85ef0aba47940438015263e2f5a1c1c8d1050d045e08b8e8685bf445462e4117822e04e613592b4822f1854306868b022e04e402c80af1d9e3f4209cc0dd0c2a)) (q (ReplayFast.packedGroup 6 0x451c4c04201836200dc24c84d90942127c0ba8225052218d41008c230b2e1c4c1244291925a23c449c83fb0c56194c4524249928e2c3447e42259de606c2100c8ef161a24720d8c03722ce06c44c2893b29ba24020d8d167006e12640d881bb09b20fe410090af226a23fa100c201093a24ac7d9883b0ffa1c4c1c2897e8403240c4c1894d08a240820ddc93d082624e20d8d167006e126426c81bb03621c4c1fc820122ca127411288fd11ca37f415d812b206108962cb8291226a23ba100c3f9148244d447941b1837608044bf8c8f12e2166c11281b08403165c100894d044b459424e8d7d001a24aa100c9030c6a2c320ddc93d11e206ec3898936837704ac41b41b19f7a12ba028cc23125500de0d88051006e12640dd8afd148e3bcc0678b76837713640dd8ef3093e088c38982008447437451642018c6a16345228457148506ee50e8ef315f60a6c7c28b1a836300dc0bac4d9094205d20bbcef11e524a720bacef302e9014601b84d900a23bcc0bb84a1024a15743ca8781093e0d3c0d891db05863bb4797864d01d6109418287ed1756033c58b41b195c62b1c5ae8abe80a300dc26c8051036205fc24f84a11dda19340dd812510fe20ec3fe879b1f062c6c1d98895144a2d7451a41bb824a080460d81ba84032ad455e8a0907f64b14330862b29f106ee50a8b5d141506c626c8177894205d61608e9f0bd645640d840519de600de0ba824902ee2314100849902ee092401b81751f562b4426c8b770c9e425c40387750e5a1c84389850f16ee193c57e862f057a13b45b69159139e084406a83c703f6097c5b28531044a095411185ab032a069414a850b225a0df4028417784020494124803709b212742ba4175806e19bc1248201082a12c489d8f4f0bd22bf444f88a3139e2b4406a863d22ce160452382bb052e07f49e392e729d61ce40ba81770bfa1d4c3908f4b081e2f7437281bb28f117a601b8f4f0492080409285758c8e157643f9179157d14262ae889485432e1ca4c42498542080401b84990492136220bd23922b9092624e82490e2621f420b85090b2e16e41d985ff0fe621045224509912a2b34521829b0a1111f6016855d0bd1105e016850e84931c4c12442a1840200dc24c913b1e9e15d438982a1082e36042f68635005a196c23e45ed95f2275c4d442a1824a20dc6fe8eef0cb62c6c88382a08aeb136489d85ed0c4215d22f6d13b024a20dc2bac50f193617b2100c2010aea459c6ad457584022dec01b8b2522763d3c5738fb30f363e0c8b38a731d0241c2169c29b0d55080610082d30aea2bfc5bc865d16ea48e43fc87210d8e4b744e846c795fe45646ed465d8e2612622d4c7f90e424b722bac03709b2127424c820105a604942ba917910761ff491c85a90e26143c5364575824a0b4c560887f10761ff43899239163d080601b913b1e9e19740928201193615d48bc883b0ffa430488b89e084030494100863522f220ec3fe9239222e27b2100cb1f0b2e080232ed13b0cba165c2cd8b7519362d9a32ec9d120ea1fcc76f9167163629222f6c2a521fa09c416c45758402166c5894201824a2b044da887f1e3641d201bc499006e08021e6c7e30799119e1248467112a2be4a388b2c88cf21f42ba42498ade0d6c44a4213a27e2d9a100c4d91f920924100846715fa2cc45bb82130e262dca109c4510cb20fdca7b8b5f100e336c5b287530eea084c2d5943d00fe273a233c4d9049208042338713112a143c32444678b7204944338aef169a0fce32783f2840312bc233887d0aea08047de8b2c84033ef444a850f15f204d45218451040115d691c87f31d4253dca798b2e88cf0d6c2b7831d9f7a2252124c249063a2dec5f08b508493136425782d304922bfc59984671f7a2dd2233cb7908af48e43fc8781234d092626c8457095e092441d87fd1f7a143c58f85a914d9115e2cb82d3200e0922169c62b0c6a2c8a01bc49909b212bc7de8036849304948bc92c515e100de24c84d9095e0924169857508ae2dec5988b73139e291c2dc803688af15d422b84670b722d242898a6a8aeb000489e86132445119e09282bd0f9e2bbca6e8a3885a713647e482d30a1e119c5bd8afd1662273c2dc83f70cb218f40fd86c1224a201c5b6878100a642445b2446788ae16e42338aef13820fe432d81fb0acb21ac36044678b7204947a444579f922d4459289f323b607ec33081250c7a2e4c243877f0f2a014ca1b8ba321222eba124c49909b2092422b84670c2a2dd44e58b2d148600dc15d85750aca17b2233d163227a09ac32686290cba3fec233465d9d4a20147ad86df249918a657f8b331492163615b950888af163431490f508ae43d4882865b220e44d4150c2a11449115e536812508ad18a68b1913d1d3a19342338b1f183629b22c6c6290b1a0d6c740812508ae28ea2c6c59707f60d6c092848710761ff483a858c8c5344f430984af0c47000491146158b2e1852124c4d90a1e0b4c2cb82490c2b1854310c5b91e8a186e91c92330c6a26a230acaff13a22ccc87f829d01aa41d40fd841f0ff21f84a4184df04b62dbc84d8b668493186c1ad82d30c2a0924578435b8b2e0d6a30dc2d30b2e186c1adc5b9024a0d6a30dc3fb0c2a1fcc789918e8c2b48e49198da28c1b001c4ab4601800e24522facbab060a2d322f5c2c116a5) (ReplayFast.packedGroup 6 0x1cbc54d88bd152e2424547876f152a16e45d68a7a8edf22f454789090976025c0bc8e25060e113c74b472f917a2a5c8778f1913f100ae14c802b04f61fcc4028ec28c530fe475e40018b860002206c2bb0819186e615895688331ee43f587bd0e5e1ed4318825f06ee10643eb46158a6e1e82000c69b056249e49928001104d18262d18eed0f8a408c30484bf22e90d962d194c90586408c3e283651f1918064ba80cf126917a641d86d70f0a4b1425b81591ea516a624b8e0a8ae70a6c82f45719aee348c0ad8d6c8a5318ac94a4505a3d63d9a26cc4bd00a50f3e8b383ce88fb071ca0043cf80a612f409a90fb1fe10d6649b8a4112a904b68b3812c844b0fdc88183590efe15cc823412d9de611f426c805308d6132425e86a1194a16cc8e083cf0a0a04b46fe8d7d044a15c21e7c2b51d3a0b5c34289b6825b11ac282812d079e23f449b91070f762552282c13508d643ec2828c110bd1141609a88450c06001226cc71308fb1a8424c446796ee033c5234417a91616447ec8f8c87e72be452180cf11290f862988880873b436c50643778caa448a1bad1630fd90db6095863503fa0a64352832d0fe615ec59b4367917a255a17cd0cf143909be30088ec80fb4fc44c7405380a61f3403e4231a0fa1fb203ec05300fa123c2d188bd209a0ac432282d927ce2df484f8c3d002e4c048aa8524842723b461588f0842307f406a92e684030aac9f285b1237a077461e805714c501f6029848f00fa12fc10081350422084c476836d1215084e1098230842304d415886c3162a4c049f880e2840301f425f83b9117a123c9f88243201e2a8c108826f0402243c489420184864fc445e820112ae255449789510b720be2100c20120ee24da17cc2ed180d09be1538249a31a2c52108d2d3237901f624784d900fa0844118821311da241ca6e890a842722f4109895712aa23d449782bb1ee63cb44a842138492084c89b88fc84930d242dc82490c9e53dc756880511e206ac7c042498b7222f447f89390576196c8194231917a24644c1895b12fe24f4481812b28163cb44b84211917a123c9f88243201e143c487820112ae24bc46e821112a1080612188bd040230ac7fa8939126623642fb853b0a09080612185b90f3101f6247807d026a09bc1008249153a08c44fd4249917a092444a80071401092645e82f90b72280c1f989f6840309bc26c88bd049214241008231824608c2100c8bd148a2874a7b88090f5e512c1004249917a092444a82130f2a20ec3c0880b000e22f444a8a2506ce1704509849d234e28d21b3c8bd1346225217cc129046109be45e8d73049229248f5823084930494118c8bd209a0ac49f886451b2a33fc16c4213869230ac9ed848884033cb451f41b1a7e2273203ec8bd091e0862029c053006e12fc811405380a601f44ac8177806e126425f83d107c20ddc7128d1d027e0be20a0c84504621b0a096c94d127a2f644814053806e14a403e8037097e014c24c83d106ce0dd41bb812d028225544ad891f12ae0e143278ce10fe5050601b84bf00fa014c24c836706ea0ddc096836f028205dc43e84170ff21c841ce8af9112a4b744e5417796ea27445bc8aff0b52186a0a0c3d110fa0ee40a0887d22b211f20a0cb7515a62de42cb85bb24721fec3e185df0a6214ec109412d87b60f841dc826f028225544ad85970c361fec3e1812d0a62226c347414187c20f6c1378e5107a22114124813480a701f401b84bf09320f441f083db00a6255449f892f12b6247c2cb86352511014e1bb861508ce226c347853102822be45968053159905061dc85970b72177c3e58f5b0d52186c100814080a71a3c29885c107ee1a4c2c686c102ee290c4038b690362426c4e5805316c1185657f8b330c2a402c5bc461591362dd431481b10c2908068ac813480fb080401b84bf096212641ae83d107c20ddc7128e971a3a042404c81810e0e1b9c03e937f00c602346af436d82563832000c00106d9099600082648ecb000467541a38002068a1c9c00107251cce00090368e4700046b246df80022fea106c00104191b1e00092288d570004a09469180022e5a1abc00106ad01ce00080728cbb00045fe4647800223ea088c00102210dae000836a8c4f000445d46218002224a2a9c0010aa50ace00082b28bff00043ce40c78002031a2fdc0011d9117b600085fa8bd7000470f45e980022f8a2c8c00127ad07a600081e8846f000411b457d80024e5a2bac00117dd15760008f0a874300041d04235800208d228ec0012665142e000922689db00049124457800248aa209c00124150e06000838086d300041b443c7800216421d9c0010c4d0be67068e251f5e409c5ff89da8523165c0964201806e126425f886f06ee0802137c66704dd0926000869f11361a3c34887dd049214742c84249a0563f92100ce251f5e347409f814d1c1a39bc15192d283631a3c8b1857c82eb099c1348c7e806f126401b81b112b224bc100895909b2127c49f817511ea033c15b8bd912ae0a648a688dc8403080426c88f512b618344ad88f5057624bc31a8249095e459446e829903fa542c59d880512aa1aec2d292a312a509264ad892f0c6a00b47de8954844b277417c420189b2256c4978635005a1c4c28741b1806e06c4100893b09b2128424f892912963ecc3ca87811de6))) (q (q (ReplayFast.packedGroup 6 0x38a48fd801f0a05047e08f84bd0d0a4ec20aec08102e601747d18e6b1b6239349d28e4500e211bc21480b323ee1bc43838181096212cc723811f0d0a1fdca598e43267e390205bc1b703ce38ca040c05d02e63e8c07980b71c7605cc02e8e6b1f4603cc6d88e4d274a3914054807108de00ec01a9043085212cc2008e471a0e4c648708d7f040a38f467786f50dd647fc7b08e29036a070c0c78e4f0a06020472040f3992e008c063c4ed1a0d02de02e8db11c9a05cc7d18e6b00e211bc21493a51c8a02a401a904301ea30ca054c32b063e0c947238e431c8202661d4842d211d01767268173015201745ff8bf52362082202ec4e51c8e02a40b980f31bc601742598e45274a35240b18e3f20ae438416c405d89ca391c05b8415087a390c5ff8d7f004a02641908039007a10a40b9805d0dc21e3417d87408133028404c80931c8a341c9638d4880bb139405b8439087e03cc6f180a9192e057471d81b503863e1c727850101de0ecc345805d26c63fb414480c7041a161427f94430d222df217dc0531c950576054905681e7139405b843d1c861054054815b02ba352471f905701ea100c0ad8d491c8e0c8401c8c970196392c079817b09660bec2ed40f39c8e0c8472580b5019610a464b8ed901e60bee3a880c31c8903d60f381b481e70284012910c81870e7c25f83390c4102de07a80a989ca391c2148173003a005405880b7017e2fd46f1815b02ba352471f846f01520eac1cf83a91c8a390c259803901864a440798d7f1c8e325c02e81e7036a4c9c27e87508187391c1958387016e35fc058801d192e105421f849d1db2142c03a8751072a0f2c32090ca815302fc6f1815b1a9205cc05b8bf51afe030c06080b1002a00742728e47007a325c046805900aa02a472284b3065603cc20a843f1db2392c3a8805305f6332c17844e5916e3932237c08f014202341cf8e44885303ec0808db108072ffc6bf4401992e13b2145c133026a031414541cf839e3112136c2b90cb621c20ecc18503060182052cc2b0f2a1d4c4c5821f14c90106235866700823e4c3078f950d1e17c41f283e71135010645e8040809b167c4d686a4808311ac0208713094a2aa401b83e70bce1794355865d03de23340ef40418e26326c298846b03b21cdc136803d0cce010422383f5093a151c026885910c2217c32b82bd27f9013623587130e6e326c298826d007a199c020844707ea151c02682b5014a3fd43cb883b0f5e202c35d887909ca22c2052c89711322004439404d814a00f401d804c814b11ac0ec803d008245fc26080a484db21a444588ab145222fa052c03b007a0b2c7df88c8814700f47cd4037806e136a021c7ed143628743d08a08805310ac21484010806109c30e846f02fa11ac20a8387075a16141a88ebb09fa12447488e4b1d163a0c6e68cf3118e028c17e80290eae1d6437380a5035e010c07c80fd1b32395c1369402814b11c4237803b014a45f468d80a7170202022e7c5d50b9e3c423ccc4c11eca1b5424a8ed502691dfe6a3824b1a611df6235849f09a91dbe1ff877e8e7f025c706472f8a163e9a363d003094232ec20c456588d632ea20cc05309a90bc61ca8075031909967e186c683cb0aac754820082ef130425e817683b300f47e3418d926207644d5841916120a7417882651616063450f869f03ca2bcc0929075106e200c3f98b0514fe3c4c2be887f157110660c68a1f054e07641328b0b031a287c15e89ab117a403c85983951602184412f8bc10d622c12132c18d143e0b140ec8ef321de2c2449880971eba099458241d9831a456450f418d84ee10644d5818d160a0764585907b117a2c2429588051eb63ac458093b91f710766779841913560ab415b818d160a404477682c31d62233c575810d0cd22cd40ec8dbc831b1cbc58585650e7e07940c689308e7f18ac3198395111a2c02397c6b704ee41ec20c89ab00fe1cbc58185470cca42aa397c56512620a6c2de86570e7e2bca2b2cb09083212ec4d544198aca2c2420c82771fdd15962b2841916160aec0fe820f05e20a648f04565a36e106620c84171609145e334882888333bcc15b839503fa1a6477690110c9a19a45758b0309c216dc29b84192132145a132d0d1072a18ac350826520b62b52132c39500ea4344132825f241a51745814117822e1592246c12b07f20ffa181c48d0606080454c448d9212123454d872f152e193c4fc830315322a3453d8bcb27e22652397c303117a2a62246c3030e5e2a62181c77d13f20c0c14d890886071df44fc81ff056e1e6454b862b06062424846812515190c0e181859b1d622a42181c48d15360c0c7798a9686071e7454a87ad14ee16ec3be89f9132a0a642468a9b0ede12c442e885b060641f454947ad891a2a6c583876e8f3b123454d84178d3a0b0c20b477d891a2a6c3be8a95058243a23bec77d091a2a6c1608f2f15261e6454b879d04be42e44ca479da296419a3ccc48d1de62a6a3bec48d153618dc86a8994891b24243be89f90536123454645ed9b221f147ec85ec8efb1df454a878b857e43a23bec9091eaa20140d593e91519134e02984d28edf2424547876f153205e45468497024a1df44fc81350ae638246eb82c91da20dfa3bec76f092e3a64484876f0efa1e2c8ac82648f170b0476891208efb1dbc24b8fe28edf) (ReplayFast.packedGroup 6 0x24541d9830f08d611341db88e703fa25d43e689830cae255c34c83f9115a3cb44b643b79d8a255c4b6890d1e010ece2358895061e260431a83b32022260a1d9c3d308810dce1878373019e23f21b9c30f06e6033c1d543af922e1f3448c43ab80b641344804373889a0dcc5ac87ec86e711ac5cc8600861f11ac2268939061e24f424f8737126e1f3449d90b516b224d2187c46b12720c3c49d862b057a193c2268373126e169c6e9891b0b823cdc40388050eea3d6c33b85310be20f7c809890686e718ac2dc8c6500523ddc49985311066097c46c430f857a11ac49c8469089a413415892790c8a1324265893305b23194292893680130c3c0044357899604b21a8c7c50be21f7c0f64329857e4564188c85509da03ca0f9c62b03e500860849198801f003c010419f801e067a048c00f01210c2e00784d885f7003c20c41d9801e0762144c00f0d8d09f600784d282eb003c0ba4279801e0f3a029c00f00a504b6007812c84d3003c23f4253801e3f12128c00f22f909260078356845f003c713420d801e08ba0c3c00f155104ce0078f588227003c64440a3801e31fa030c00f2645011e0079364808b003c7b7403d801e018201dc00f1135004e1df87f4802309246fa400f9f7e011c022800f030e028a007c11300261304008800f007600f40998ada8027003c00881330025082626284cb1d31081e13e84b4836b193c8f041a78b3a06d2098c5c11809004e01d803d0026373c0b28e0c82273efc051c03b014503162cf90e51fbd02b660c876910c9022e2dd81a68043031401081308053193c94088388013022c01485e3022646549d885cd232a3c740e480290bc6044c34080ad00120edc07a40ad875a163c2ff4029a32a0d0c78e81c90cda1734a368207276201840be8029001202b45b881e0840f10ac30785cd040e0eb48a985850411081e7e0860f232a081c85e85e70413405423d42078c3a46542e694431ad208161a885ab078d00a63078029075d022e8ca83431e3a072433685cd28da11b4713806101160eba0dbc30f2139064e31e94808107064c4c788e7024626c44e6949d0da6068c4f780830d660a54473819320e2263a041c193131e239c09181b713be068c4f789cd040a0e5424789b113365064041879b1f0641c2102c193026a263c473812309621cfa0dbc1a31e5a27ba0dac3f90692422a0d1c9cd034627c40c9898f20220b0c4df812b056e03ac5d08dfa8347239c0c9898f0536068a0c9c19313de239c0da80971e7e27c47be880503564fa44e641b58326239c36981b505822b745d88f2f134a26fc4f2830520463a7c2f581771e0e3d5c0758dc0836b064c4f788e70da627c44e68125106e17b444a41a39e4e3df20c9c1930485067e26084d8831f1e5c40488570909060634e85d305862fe45aa86271faa07720b1c107013e265a0aecdf7059237620a6ce1b203237ea0a4c0a70e11045e31e83f90cb607ec08b413d800a2ffc2b8411f9bb237bc0a5814d1ada33f45ff84ed000903f686f91b50cd6142a07ac72f086a43ea077cef310520ca48118097034619a413382691eca3ffc2b040918cce067c4d98fcb08e20f72025c10f00932ffc0778207047900fe69780d88027004c01f8d4d01fa350c0a584371a4900fe00980f51a960b340258d42802703d46a580131a9a0b3408f8d428027011c02480450122003c04385b3007e351c01e8d310022004c14a813d01c2203c692821f1a8a30f441582991022094415f8d52827b024407a8d4b007e351c01e8d310022083c1288d53059610dc6928b950dee3e6c3a28f992891012e07a8d4b007a34c4008932b1a4a011c0258049008a058409e8d531a760a146c1409181fa350c6768047002202440708d250292203c08f8d4d043e35149458daa823f03d46a5803d1a620b1c0b08d52812303f407a8d4b007a02441638c38812303d46a5826b041e00f469880fd1a8603ec6768091007e351c6a6814d1046094c00f81b303b606540d08233103234945e191ef190903f607a8d4b007e0b2c0f540f5807e00f43bf40b78656042c36e408f89da1b0a00fc01f1c22023c6d880b7023e3e946f181671c7e0b2c71d80fd1c9a029c01a8c971eca0b24384902d09da030471e8d7f1c8e341c7228dc5065603d46a7411f9c9a392c08f801f1c22023c05b8135092a124c15390ef117a401425483f11495047e00f8e11011e36c45198d4902d638bc71f4103831e4d72060c39f0c41023e05b808f1c8a02bc600408f816e300404782c91c7e031c6f180a702d23522047c0c71bc62ffc6bf810f02e602dc71e80c10f6638ec08188b90dde1d5407791b500361054726843d0862390c7238039064243cc0c38f65011e029c08f8d4f06164d7c0da40c185a238f40638de3021e325c07780c1051a05740888e4c82bb38fc13c8bff1afe051402d411f870e3e3c72680f1087a0c42079c1db2996340c7a140c7817e437a05bc0b7003e384205bce4d0982392a054c37329d9020603f823480bb0e5c847401f82e6325c02e8e6b1f46007c2768b630411007e725817300ba3e8c64b80c700ba36c40b98e6b1f46393482180f3274a3914054807108de00d4214801f1c9e02dc61984b11682124a00fc05d1b6205cc7358fa31c9a2d8c6bf80b32086438471e8081274a39140ae811f1c8e1d44423820f043e)) (q (ReplayFast.packedGroup 6 0x18ac2cf8653202614a43fc85310f02108c1808305226108c612a83fb0346194c131835d0526285c075890109ce1e543c08425060a08c2149c255201a068e12a826301d629145378a150e2220ec3fe8415026a23fc09281a284c70d7413182928347404c8c98da70c6e0a5408681a28527291409a88ff024a2c1c2d4426384aa0be4183813504c60a4a183c2f9201a095217cc263160e28f2149c4151202294c075812517c212846d2844d236a0bea131c255026a0d74258849708a6105474a8e0b060e43ec5268e2284ab404451b8263145e286c12a8a3911e6408c04b837f00fe3bac3588a31292228d2131c25527de28e42e985b105862c1c1588b5484ab09549f78a370c560d7480987f31e262c1c516851911e5095612a9011146d095631590111dda28bc326910b0ff21ff43ba86d704aa05e447942559096212425b84b908be11741e183c51596007a103ca21079a081a126c8f511de3ecc478420d81aa0fe409286bf1ada0ad45ff92e91b5904be09a8d6682031d7c2cc8a2306c50146080805114f504060809011151501460808a8b0586105402886a1048627dc07582b71b7e2ffc8da8f5705260eba028c12f02022a2c7798a87151218ac10685970ca61054583818d089e2d6491c852915061fe429887810eea098c22c8050825f10540808a8b1de62a1c161820d1e5e2a0c29b8a7c820304bc543810122b244e2080c12f150e193c10685b9120e04044fb899304be0af45e08839150220148078f5b15aa2a22097c20d117a2a2409789d7132504be45e8a89041a45644fb812f117a2a243198eb11501085632086652106330c7c98331213a09c49a68fac841b08345428215151618241b24215841a22f45438a850b460952106c215150608345438651150a093417c8a8b05861cdc5838a7b14ea16fc18284f7071e00a217cc20d150e2a14003878b13ed0836542824d042a2a0c17c89f7193a2a2c2de86c110121ee415f820d06a10be617c8ef315150be610a8a8305761aec4028ebf15122c6c483424d849a0afc8748a84849b2a244fb8029092220d40958a8b1c1640447ab89e714f508565428215049a2a2c2d388cb150e09562f69138849b09343368828849b093428b8a8a849b232c5438001151229ec4c986311e4600a210aca85042a12ec5444215849a27dc03f82150cda1cec54090c10fe63c4c76f911d0051093610a866d11962a1c12692a1151509363368029110e15d210aca7b11962a1c315807f0052093454586690e762a042cd82150be629d2126d0b1150d085635088cb0cd23fcc0c684770922113c74a4141a26a181415d911a820308544c940298202091c0a882ad00510406080892f048e050415789a88283091c0a88a1d026a048c0a0825f1bd5050616382cd1bf60a1c2bf8140848f05441268afd143a32ac1238e6c849b49e4123c151048e22f412682f915fd09363e68247892a0544123824d15fe0be41268aff15fa054450e812d030e24bc2e38af8849b2bf40a8824d15f604b433184cb227a00a2126c24d15f21cdc13c84cd02fd093612680530982408a126c44d19762d649358af6848f091c3e68afe848f22f44978151143a067c12384bb13520a5c09a81231bdd091e57d864f125e054450e8af90b72431410ac29703fa4aaa0a8c15115fe069e15290ec82a3054457c81a7057e3d3485986d5001e01b40388526834f0af414a82a705462bf477a89a882a30a940a8820b216505462e482bf22de3d32080c8bd15f501460c68ae90906194c0a885310a6e2bdc1318301080d00a650e805100522bfa028cafd13520adc0ff8ef315f6195412f827b0e56426412a402995fa32ac9e88afd1f722bd44979117235249344d48afb192a2be2004c30f08d611340808373001200a4027898312fe26142cb895b16b225e41378050809f127c224402980121cdc014899f125500a638980090e6e0c3c23589830c5e113448c895b005217c41dc81a70e9e25c2014c30f00121cdc4ad83f906e6126448c8347130a11ac4c1862f08da11a4080844d0a6200a43258971048e153c4bc81d90146138426b842f084e013c34180dd0aea085447540298bfa19443258979048e25c2004c0090992130c74c4009876e0934014864f061e18bc22685f10a6219dc3f287e303563d6c75090730e260e1424e8008870b242c7d98904801300247de8f7b12210936014830f06e604042268959049a1c4c48b424d9fd225bc2d085ec805300a42358373076e193c187862f02021a7c2268955049a19ec33b825b0a6e254c33682b30b0e116c46e424d92b225543f28f5b070900a61b983b70c9e0c3c317844d079e25f41ee849d001225dc29b80290cee29743f2824d28690f7618783b70c9e18bc1b981010d3e11344949097100e1dd433d867704b614dc4bb866d0566161c22d88e8879f0c3c8ab83b786e60c3c23589812256255a1d9d1fd05b10dce0f28101820249ac2358cf104de112c187865b07de27fc4ab426f893a0022080c30f08da11a4235844d09620dcc39b83b30c5e1c4c2e483b7035e33c432a89ff04de0d241e784c9099e130c72486831c42040438543cf8b9217c43e28c9f0a62164c2948bd2876f028c2af43b386e611ac4ba846b0e6e260c389891511fe0c3c206895686e711ac1b98975076e3cc41d943b788d60dcc47f889512ea) (q (ReplayFast.packedGroup 6 0x3a42080c347020105561f4904b004d00de01b8929031619bc0aa844b006e42ec4944155806e1f344944037923e434c48d403186ba0ee41dd83bd02ae1a84018892b02aa127c65d803709820ee41dd8cbb006e24748da89e682ab0ef40189023125500c60ab83bd0062249c3159013077a00c4426892680630ef40ab815514b600c446b4155877a055448e835d22760eea0abc3bd1252055c0c5c8bd124d055e1de892902ae1adc33790bb0895055e1de87cd125505561de85b91376247a0a8d0bf12c903464b880cd801a256a034c689039a076416c404d809a253447982c3127e04d487c404d809a01a44a388f3129603342d28edb1f7a340448e89450b82195c35c88051eb603445f688da81a3252c64a90c1128503364a58069128e0c0c066859f1db6169c2e489430c661f1468084a5128a1d9432b85bd03c21f4414a82ad04824eec84a40cd80d2251c3a7854d1db501a603488bd129242ec86640699296165c7aa88051eb63f7c496404da19a22f44a44027899a014a006c02700d203340068125009a034409bc097229d034601380691f7a3cc4013806907be032400680cd1d02049409a80d11ad6067c6b6404d826a1c4c45e8495094a098c704400d819a01a40268027026e22f44c28d7d0b3600347de892a826f033467840d1809a03545d9821d134d03268e092e9006d01a606890bb0a0a01a401380d10192013426f869b07f21a5c3118a1928461e545e388bd14e103460648069009a0fe401380cd14da29cc2ca85050b66240c79580d520ea424c1968eab0ffa0b941a58a550dfa28641e882a0819b009c2d984ef057e0a9487882d0819301a44c889ed11d601348bd883b0ffa1bcc85d89f280f7123c705406984ee013403488eb12fe165403d80bd917a33c203dc36d130901a613b8135009a01a403d89ed176a166c1b6407b809a09dc09a80691d02009c2d9812b00f627cc5d981fd017a1bec38e81570dca01dc0ca81de817b3c4c76f944d02a901ee2ca812b09de3854352832d0fe615ec76f81ff164d01a60958277009a009c79882b1117a2ea405e81791bde0a5c06489f0809b009c4da804d145601a449e8b25052e04d403d8b1f20e21ce43ba88bd279e2c8a03dc29702521a6c79882b104c637ba034c04d145626d42cd893d20ea15643f9404da1762c942cd869f136a009c49e90750fe60494789887f0c462b02013c02704020142013c06905da0fe40138151009a240c7a58505289e1dc2026c06905da0d241fc81510c7603343cb879510761ebc3a987fd0a7e0134208821f0ef601ec4c240cd985601a203dc2ab0b62505a034c3f9004e06f42988151140e1a7c03484f1123204940668fb309164b1453c834515361c8c8ca807a819b20ec3fe9075040d01ee5558533155901a60138a0702a201a448c83f92126081a034c59b040d009e0de8151019a13d40688771004e2a2c48c804d87f23d2a013c0d10fe61dc43ad81bd019a13d40a8819709e6009c0ca81fd0c7613bc1a4804d026e0fe48cf8f4b14ca062c2058361013a087c19788310db61b9c981807b00d24ed209bcb25233e01dc2d882b103c5034609b80d102a104de0a889b91dbe3c4c5458919109e15ec0aa40cd846215ec0668f13026e2a2c48c815587f2521209bc0cd02a2262c068cedf1e2624f414b82b704fd033611881d103a615b40a881fd037a18ec3d486fb0e3a092427d81370a7e0ba4173893d111204a414b82270442034406681c30d9e0554368423182a208c41fc8051127a04a4427873d10763de2118c23102a21ea4124853f052624f2026c29900990a4ea0a8f3b109d092638e81fd1516246414b86e48463054476f884f1232054476f884f131624f2103d0bb156506f61038919151606f42ca815109de08c485d8ab3053a003453c85d5054a45c2118c919024a2a2c06a8a07026a0db455985150d36175c31f86471add081e514820182a224f40928207164a42ec5158135052e0ac46f68493033e37ba0dec151037a01441008b25040f18ec49e829d0ad108060de8b1f09de0ac49f382410cf906f60a88a29155a06f448c82011566246445e82431562281c5e5865100022aaa100c59b053a00344cf8a78837b28a45568151037a1d045588aa70926246435780d515660a7475541bd94520fe40a8863b123203542078fe722f505460a8899c83170fe41768a65020a102a0a8c59d136a0bb41a4883f1086137c6158a291fd2262c3cb8795107614c40de832f0ebe1d4c3fe8361233e29941dc809d020a1b6c386818b0ce217642da89ed197243044f94131917a04c40f28b888263090c15384b127e205443a08201201e04c412182310e52271a100c62f0c9e1a545a181f9216505469f8900f048604c42dc8695054e22f458781510d7220140d58201168645e40fc923a840322f49f8808309620a9c4ab86a3012e25ea0a8c65b048504c645e8201197a0bc410382010b5e0a9c12188bd0722225412481790526054455d812502610a4e3278455298a18a456642638afa12aa103c243054e22f4100835d197a095c10386b10c2242ca103c895126e255440f881d0c9e11541f7862f07f2081c3144255a3824ba4029423184860af441c88090f5e1654316853b291e13e20d1cef30f9a068a03ec20f00f9068e12a82310346291c1318a0d01d60a4c22880288527) (ReplayFast.packedGroup 6 0xc7c1928e61013239720f1c1b303ce38da011c02301e1058e125816283bf020465a84ed10a5042e0128c411ec2025c37a936681e300746da81df1c2e05646f8870f01e232d42768e6d092a042c77584931cf21b5435690d7281a526481341df87e222f487b41d18216125403f863f012d03c607890351c2d03c60e880f11be1074681a8150831f34349cd8e6c82a339bc9d280c3803a1c3a040c0811be2054406180a71a9a00740b28db482c73bf471b41519cda030c2a08e6e8073079c01c801e810339b4061874b010239bc9b8867e816b13347ff40819cde030c0b180b51cc210ec0618115196a020407240b5803a02d41808a4b02a102c608a84cb0161058e2608e6c80bb017472e415b833e39b2084c35d0925030e0618e6f003a04240ad830b09b64e94387415b82124b4c03f81519cda042e28d8494821337c470b80f1803a05646da40c39c2e00746da9319017f05646f840b59cde32d421782b28163054415940a1a11e33e475191e3255a42a203ac1090142443c03a83ca813f027c71e401d803a39ba01cc1b31c6d008e2658e6c803b22dc00e80231a1a026c71e401d803a3434011c039018639b200ec0b51ca639a4085816302b637c401c810f03a2398421e80bf01e24abc00e80b11b1a479c7328023020e0d7c72e818f032e3102011c0231ca639a408594b7031e4c4c0cb934d1a9a1b6c1ae939c83a3058c6f88023016a394c734815b03a2309c374930283a302d40cb4163818e00e20adc03917fe36346f88c511ba2030e055858a816b02d46a680390596396c0b480c71be102d601c80a70b1639b2032ce5d296e1bb201cc03925220b6201cce1703a210c421e8e691cc200e41908bff1b1a00940ef8e53016a343403281631c79019673483210072385c7348e6d1fba394c6c68109196a007c03281bf19ae030c9d286f5296e47a46f840b583be2ffc218843d1cc2385c21f81d1016a3f749638e6d1a9a4e6c0ad8df0816b36347348321082a39b405a94b706fa415402982f0816b3b6405880b5236237c20efc4311c2e077c7ee90591be2056c82b8d4d002a4dba0efc1d1086232d4088807f00ef39b4029807683a32ffc58a8e1d19e9070e337820f012d02fe195815723ce3992032cd4d1c2e394c0ad870f1cde37c405f931f1cd2385c00f8065004606fc04f8ecd1cc2309c93e41bd9dd6126a0d4c0ff0836397473880351c7a0c8c011809b03821b6c36891990e9a1d5417985350455065e72981bf1c79063e01c8433262639820c6c1ed03b9062e19a84c5085a3c0a0abc321064e39841708e5c820f349c8f440fb820e03ec60f4155867e133c7814151968e11e2080c2e106260dc42918fd3078d0376265902c81a703e4012803506423b9a056d0f31eca043c9bd90de8007000c77982f0800701dc0018eb112b9000e001896112ce00dc47b852b100a3d6c860815080ef237c0a8800312c200dc85f89891a661fcc76f88f722023b1c01bd159054a1a7c15f83108007000c20b89668007000c01b88f6800709dc00182770d6e01dc4a0896711ee0aec7638135129e259c85f818d092a45e4704883b0956202c7c486bb12bd01de47b818d07ee054431a81ff224a232c4af4037929e063408b915911bd00c601b8101031602b406e835d00620d544ab800711ea1a7c1529159057e08647a694ed01e500c601880370202062c05680dd1306256c31590130ff61d7c3e187a701a601dc4b88cf1054a4a2a06ec98512b216ec4c0864f1d5a24ea056c101006e02b406e893b06aa24ba06ec0dd06ba040424d815681bb00dc0c78667006211ac1ae85d702aa33940de40ad831e199c0c58101006e00c44c2893d01ba25e4056874712e102b64c2893d06ba19040d4854512ce031405682e5060240e206ec1010316261449e8635006e063c06e89671ffa256a06ec4e1227623ac0fd865f01ba256a0c7c18b020200dc2dd80310b32063c4c2893d129a1b140cb89668353330c2a2826b0429065e49e8635129a0d1c0cb878303860e2c3b1875d2722309417289710c82077c0e8866503520cc46618545210609ac7d641d183a225320efd09d03a33bc44bc41c3868e0c041828979213a439c1f08970832f0d1c3af8767184a0e2c4b88301060a42744bc418f806e0404018818f1eaa00dc1a385bb0062065a0c7c18f1295065e40488050ece1f0c7ad838b052241cc180853121ce447a0c7cfe1168a202443a8976815b0d1c2dd838b015a1d8c298875d1eb62eec3d282e50b5a25c20c5c10106ba1264018835d0bae065c0c7810103162604331893b0d3a00dc0188565037b16ec2cc835d0bae3a44127851d299e0b9455193910c821d8434387d3250d062e0c780370b7600c42cc818b037a41cc3fd87f30ebe1f0c7898bbb0bbe0b94298861b0d3a198c2b2868f046e533a0dec18f1de624e20c7c101006e00c4337818f0c5e06f412b87410f223fe44ac41bd806200dc080818f0b32408c24f8cbb1d2a11444a58c23127d063e49d862b0d92404c49a87c70ff504063e682b1117a00dc01881bd13060d1c2d889570202063a0dec03106ba175c0de927902ab05540cf8e92837b00dc1a385bb006206f44e2879710122ce4121895b0a0a12220dec6a102a200dc0de893307c625c20ded4910c0e24f43b687c8832f0fa4748418b86ba055e2eb83e90062))))) (q (q (q (ReplayFast.packedGroup 6 0x23ac32780c2817f237405f88d3056e07fc80888db01d60fec095813507fe1c040b6817102e60224161814c817f1adc05f40c587f622a2048c8bd11d2236477988eb0122235c7c488e30cae030e85188dc8123000c474809111aa031417282ed0a0e2382048c8eb11d2169468088e31ef620147ad8b3d0122238205fc1a711d502ce2e28531297d01d6259807481531a643ec40a185761232011c60f0045027e34e80fc813b1a7c8ad40278992009a04cc25123150206349856680e30fe4435406d852e1c92032cd990436395a031c9211c190176036828a808b067c00c403f824a048c522401d85961a2a00cc01919ca13b200cce0b20a6347c00c94d7002a485200cc0a7007e0b2c68f8115059234245ff80190e120174038801d00ca4c6c263849d0752018c20d92e9047602040e68045245e3e441814065807e029c68f8115059200745ff80190596342438484d1045e0e6c221806308360194040c01d0d1e346433a8125165d01c602e80a7022a0b2438482cb098a133c974823b057e01c42f88fa100ef04940918a4280e30d0c0e6842080cb07340ed405d8592017430886190c4a08b439940639cbe051c688405d979e051c657403f9a3e2ffc83240398cce05f4345403582fa4592011c6170469007668a81471ccd006667b81471b6500460a19462801f003c008809f1c2d004600780111a9a025471e4011996a13b40078d0d013a399465a8e6f073e131c7b28620801f02040118019296e01740088e6f1cda3f740078d4d003a36d40b287991be100660118e6900ba39bc258801d1b6a02046c680b301f2006420a841b1cc200d406c80db041e025c01c8e5302c61a3a01cc05d004600447ee84b1003a36d40408d8d016603e401a80d901b6083c7378097003210541658ed0806b00746da80350102363401280f9004639a40088e6506561bd47b080390033008c734805d00223994737832b1fba003c6a684b1003a36d40408d8d016603e401a807100321be43c7846302d609848d94019803a36d401a80811b1a03e405980231cd2017425880111cca0cac73780711fba003c6a680db02d609748d940119cde003c00e870f00ba12c403180191cc20ccc65a80af1a2e0fac2d28011082a0c5c1d185c3078d004600c8e610666018c02e84b1015e0fac1ae8065001e353400e8db50102363405980f9002203640b286f51be21bac9bf818e8023017425880af00ca008c734801d1b6a02046c680b301f200d40088071235e065a00cc063001e017425880231cd200746da80811b1a02cc07c80350642106c737806500e2030c05780191cba00fc03b835d076a147c3a6820f0f12025c337846280ef02bc7b283ea807f008c734801d1b6a106c19080811b1a02cc07c9375242e00fc1ae853d2a0e39c2032c3b9004639a40408d8d296e1024736836f037a3a12031c00f1a9a017425880231cd200746da80811b1a03e41c3806500c6398420d870f02ca39bc0578df100ee52dc19c8019015239b468681d1027101de007801d004639a46da80631cc2106c1c380811b1a019438780af1cde017425880b301f200d403880191cba0bf43ab87550de21e1c06c80db0386118a038c025233219bc0854065804639a41908e6100c70e5c737400f801e39ba00cc33901ad003e02e84b1004639a465a800f06360cac0608e64801f017401180991cc202847328fdd003201c409a86d5001e42ca00cc0a7003a020465a8df100320e1c73f8d0d00ee02fc03b805d004639a40408d8d003a36d406b80b301f2009401a814300ce310406982db0239006605380231cd200746da80811b1a535c301801900c634346e88065017e034c06bc1af032e046c01e40d3804a4ea49b640bf803a36d40408d8d01f2009401a833d1ce20bbc71e40a1804639a400e8db50962020465a839f0c0603046868339068252dc0d4409980ba008c00e8db50132385c7ee93a5017d026602e84b1196a029c9bb8a33263634346f880990666030204cccb51cca39b403b85cf078e0dec9a64077804600746da80811b1a03e472e94b706be041a02ec05d003a01dc0ef870e80ef39b473784c103a100460118e6901020cac193832f0642399472e8e711cc200441348e53003a36d465a824b020238da02ec0231cd201dc73080811b1a01740508e6d003a36d404c8e170e1e058472d801f03c6034c0298740813303c47364077804639a40408d8d1cda00746da80b30132035c107807701e336a40014077804601da04cc0231cd2020402e80a1296e3634736934d06de3994195801d1b6a03e401280350dea02647b040a1804639a400e8db5010236340598cb51db20cac193832f0642055c7328e5d1ce239841b88313020238dc1258e530cba09a4387405d804639a400e8db50102363405980f9006a1054737841b1cc2028406c86f501e24c9c988805d1cc903c600e8db5004639a401cc41b1cc239bc20a80391c2e03c473881c11c7903c600e8db5066e3c946a6816502d637c472d93711cd902860118e69003a36d420d8e61082a0204a5b845101e202841ca403982e600746da870f02c200e472d40f182b639ba04cc01f036607040dc8e371ce2040c715402381e2008c70b809f096200746da80811b1a03e401280350e1e05840ef8e5b003e078c61980231c2e00746da81591be205447328e6f0e1e) (ReplayFast.packedGroup 6 0x1e7a006c0710002413485d800700b5000600087cd048602f2000c0010bae01f4006927900a6009c12182b127e23bac12a813507662f6a000c07d001a49e402987cd004e22f415893f11dd601ac2f888c3000201e203ed279001a13049f88106801b0034084927880f7033c014400d8f9a0032039c1250e7d003612188bd199e003403990c9048601f4247906f12e204a409a807a80fb003403990c900fa3b1445e824319e204a409b407d80e2033c5894073801a090c52f8a070c8a40a47628243120604d42828071117a295404b81791bb20fc451587411c09003612180730f9a281c524800d00fa29b425d80a4801b1c9c006407d8486292434b807114aa02941578a2b0e820fe432a807c814b003452440738f9a090c03888bd0d3601cc25d80a5001a3cc417880cd012e47ac09a802913a238243a080d502f238146b68dd9118602c2066c4bb0199029603984bb001a2a82039c073048622f46674073848622f40398d7280fb14ec3168fbb0e863ea43f281f9032a1dcca29823e80e722f4039800d00fe0abc9d682f106f201c429d85af0c5a090c34d81dd03c2188c1c08195078216d44d04073917a43640144071917a1a6c03e925321760ac47548071012e00fc09a80a500e6408c5bc4073810601cc0818def002a086c6f4410380e64ba46b640a5826a00fc0418def052e289c1068a4480e301f445e90bb24a6020c3e6893911fe255c08f89830cb607f40388ea5063901f645e80a500fa42ec47f407da176442405288bd00fa22f45139279007e04d40cf808304aa040a052c8bd014a04c493c812f02660e52097c277117a00a40d882b127e20a5c06a8255007e04ba099c4b1221104c61b380a59e5a0292081c0d51ad9029608188bd026602940988938826725b4098c2970261029645e80a502634fc404140a5917a0a5c0528914823f22f485d89270f9a255c49c89831f6620ec1e9852e80df1724037411b917a462413a41058246084207cc5e90ff903ce23582fa81d3358c0af8d208177154c0eb40a380d20bea04dc633238501862768f9a807b02ac3554011859a0614165801102263c3c16582cd02360a3c05180f3007a09d2008c2cd001e0b2c65b80111e1e00b405d8d93043e38b40e5811f00c1004608d82cd059604cc13381d9063609ac1078cb7001e007c258811f02a2343c0ed8ca9013608cc6c980f923de1e240828e7701d236fc7ed8dfb2606468400840e981d603a42308465019e04c2082c469068605546d740f9820a03e473b8dbf08d243ea099ccb70621047e276885482270af416f40a3a8020a3a047c08f1f350276143814c81172ffc8004073824a047a010c597069616ec60c83bf01161c441c6838b096a12e40e080950646008200ac11b002901be03981e903e101ae5ba800d1739017614e8152802b0b2c166801500ba050c00a82cd059604d4030d2a90389005604e80ab1dd2050c037801504d204cc0e7806109da01ac99d86031eea04e40bb8d0a80c30b2c0f5809d015600540a18061059a417413a854925610056037809d0146050c1668ee9002a0b341658ed7022501be0a182cd1dd601ba089c00f256a37f4070cd97028a365200ac0ab016a044c043801501c23142051c09d1dd20b340ab85f1213e028a0abc09d1dd2061c3b5406f813a3ba405582cd1d5201bc6ba8086813b0b3404e406f859a1a6c0ab8ea900de021a0abc2cd117a34f413a4151859a532ca5f82692649050e16682cb0396071c0c640f380ae11f204ec2cb03c2160c079403d85964aa40d68f4d21c64e14053830d007901a604e806902860544055933929da0afc95490b905a2355417a803a82a30a3c76582cb059d050e7a6809d01564ce40a1811b0596072c85c827480d30274055806902860b2c14790b918964ce20a1c2bf05a101a6859809d015601a4342803b05960cec1478191267101a610586190c220274055869f02860544239847500d213b499c8a5082a307dc04e4143917a132c24a409da79a027424c8e9881773bfc81f80bb0519050605790a48273163c2c4822f075904c6889829e823b131474c410b833e49e2083ce992176095409a8d9b1c1a0514081c2b1001d04060c380f107ce0f9401d40fd830e0104139827101fa028c9a880f081fb09cc05185f081e3014c26d40db825646a406bceef01a71fcc789822881871af44028ebf0a5e20ec0a0402d817e23ac46e802d11ae236432d83ee8123237401688d7017e23ac85d88e9171e23941a585c1208a236c048808317222362048c041012100b6069802d0186234c46c81310929030e01680bf11d6034c0038481010500b601688dd11b20fe446980bf226a23aa016c0d7005a239406d88db0082030c04140db91ba02fc47590b11e46020c3198c8d11c100b685d802d11d1035e85d88e881a702fc475865b017e23ac06988d3217623a446e90a311b1034e06980d711d1034e06988e5005b0bdc05f802d11d5035e05f88eb117a035a06cc00909a9035e003808281a733942be80bf11d6034c47486af0106035c43b90c681af237446a8349017e23ac06988e90d5e020c32780d70a1a048435a90c681af0ad42d385911f1a3dac1d083a7074a4cec120840481a702fc47588dd0b4e15f446a87351e6a0ad47bd88e30b223e347b583a1074e0e9499d840524e60902061c8d9017e)) (q (ReplayFast.packedGroup 6 0x23d20a6c0ef120605340d188ec829b19541d5862b11de016c47a8ffd11fa1694478824d205e190c1fc87950fca23e43a9886281df0eac18a88f0814b193c1d588f5214623c204ec8fd04b2000a02ccc2311e1015e801804c805f016414c80570fda027401781dc813b027447780a524d6000c56488f4814b23bc318804d0b2e17cc47a409d834602cc041c69d0c4501661d580cf0371015e12f851100b2015c0ee86312132419a02cc6310b2e097c861945c80af06cc29b80590cde16e402b802d04be19e202cc66f0c6200b402bc6b722b207c2021c07f01e9005e4a481c5002e22540218058802f005c1ca81c500ae0a7404e808280af005c1ca8043169e1c4c1818b2f038a04944018eef0faa1e4c8ac8a368087005c1ca800d056a07140838a3703fe45845974017838a12c40bc80a5158a005c51b829b0fd22d3c009902306fe03ba009c8950b2e004a00bc4b1002e0b140a64017802e201402b8042829b25cc8bb837f1e1e025a052c0a5057e02942ea81c50bf642e418180830b3e41d43f98f131f162cba083c2c50019029651b80a5169e1a743118303038a167c14d87b1163502963f481c4813b25240e28071169e45643f48a3680e30b0c006406f826a15ca02ccb4f06b62cba02bd159038a020c14e894880873d6c0d581c506122cba00bcf7d169d003600686cb1e5e1a7402c8f8d032a131c037936f0fde07b400b92b0801b2c444b9864d0d96067c2e993d91e5e2ec456e809d00ae32ec07f804303c6017c00681d5027214dc0a6400d801a43e40e1906b03a1017e0f580288087075c0218029044621f41ce83f700be01c45b581ff020d01c6014906b2289017e3f6906b1489010e2cb805f0086289c6118a1480871fb42cb853700861efc611807080bf04ac705405783ae193444a81f72222015c02f80cf014a2bb202fc7ed142628d43d58a2480b3174c7978add00b2017c6cf8b52832b174c9ec8f2f0bde15842f881c903d902765d8809d12e604d204ec09d02ab46d47e740a98b92169ca4587650fa1002e0ff893d07ee063c31a872102aa02a4a4184df12f225c42a283310c820654344825b1806002c0164155831e19944bc81ff29050086001826b0cde01fc0c78831105a256c86087fb0ff21fcc3fe87670f861e047898edf0dae008449581550dc60654154911d120505564ad85310a6625e433285cd232a1a34a3b894d089a0c0420e40b38166281c0aa865b13f6428c02840b384220c0c7798a030ca608544fd80b313ea085c28b87ec842f0c142df838f058613da059c2150166267c4fe421594023bcc5018155016627f43158211060648e412287f30fda3c4c9338214816705547798a0304220c0c4fd80b301f22802059cef314060844181815513f602cc0f94215a28627d2108c2111de6280a108c21514021cdc108421593f619ac0aa8597042e3fcc10a421782aa18ac4fd89fd1ffa400c4fa421193f604c4108421580a2308c4fa4211938623b206ec0dd030a3b8208ece0d1b9e05946af406780ce3eda06ec0dd023a40b2106c37f1d31082e00a801082071a4c8a840018002040a103c00116310806000858083ef00041a940c9800203220f8c00117a505de000817683d7000423341e980023cf20f3c0010be90796000821683ab00040ea41e380020d3a0efc0011bf907760008f2a83b7000459441d9800244ca0ebc0011f9907460008a16839f00044c041cb80022aba0e3c00115c507160008b4c8387000453741c180022e2a0dec00112b106e6000893a836700044bb41b1800224a20d7c001122d06a6000897c832f00045bb4191800227aa0c7c001130906360008baa82ff00045a4416380022b7a0b0c0011769057e0008a6a82b700045b9415780022e9a0aac00114090546000896e829b0004590414380022c7209cc001162d04de0008aee8267000455f41318002125a097c3d702fd03fe9d2938509b50196000849d02ee12c4085812f098e131409880651c3a2ffc2a540658262003c09793852796310c20a8dcd1d2a3ae4748832b02663d04a7682cb00ca36642d98e57049638e478480ff299e3c5c1b540ff81fe11846518b8482674ef42a54131825e031c87093851d7104be097800f21c204c452b94a916c630e2098c60310a104be14a8d051e3d042e000810b02ee046e00c8ada821700040bb808b1c1600646ae8bff02d231441648e7a81f318ac329845301f248e2070c5c929160da45be400d800245245d54001801a0002055cef70cf9021e1fb8639015101c65628ab5019e282a02bc66307e5003602b90bb001a04d4092810b1c19015e45e8f31025e3cb493c813127e209540f282b1104e0034158904d00e204d42d893f10d36015c04386ab002e1c645f38c3d1aaa017c16c936b29a203844e582971485015e02b80550156046c16c41318b6204bc796904d264a0ac49f394cb0be22f9c0e6801722aa1482097c02724f101be037936e825341fc8c7411f80622452010cfb30041042609587b681470a940514107a1123bc2081c64917690336063920505f502f635386a90bee17e42b6883d050102960ff82b7014902c613d872b06ed02961fd87e703320feca7c407d8b3625aa03cc34b060a14b49534073892a000600690bb026a01c40008b9f02f201cc014874100f212da039d3f1117a01ca03cc001189a) (q (ReplayFast.packedGroup 6 0xb0c0b040018152000403281a8800302a4000846b22ca06449f7866702b60bec0c281831106082c0d480ed01323f6c3478125039a3772000c0a9112a013c0b080010166127415e80a30152056c137814302ae0fe435d8805035602c2059c163009e058485b88050356056c4b181a8809f02a402781f6815753347ab941e815302ac0b081a700e207040af8ef301522252058c15b231e06a2055c17f02b6144c0af80ab22b20642055c15b022e050a054c1ff02fe056c15b83fb1a5604ac3b7403982fa0b347b290f314d200e2052c0731a3d026e031809397fe3fc2031c0630292133415680c880c7003c5b184ed00c5021e4b986cc810b3184624813f17a101d630580391c69016606e820902fa0fc202bc1671b9d01464d789cb0322306c4c6404d84d60052024cef3012d01060d58f5b104a3faa011c05100990076028804d0cce3bcc020801d004225fa00ecef300a20134011801c80834564005401da2b2199c00581a900220ae4758896b003a026a011c051009a44ec001826b055a199c33780210b7201fc1078011057a14ac404880b0f861c0c7588041026a016401180e7009205c40b680f708e2024c346853124aa17847cb85df00ea1c5c6f240418b2e16540a840238042015c008852b100a3afc15e8051009a44ec13582ad0cce004409a8023033a3adc0fc86250506074c04384ed0082188c04284ab04a21112043d3cd0262377c67d8fb71bcd008e028804d22760ab43338ca5141e0454011822c80af0144026913b000609ac156866f041e160c30f8c4303c23adc507805700b230fc61b80fb02f61c5a02cc0110a5620147ad812b03b21bcc0144057983a30ec0ac8c54804301440268b9b130644ec758802112e10146028805700b233c203ec6f31279016620a8059236a03ac02b80510a0a04d46d34059994a014402b893d0226063c00881e917b10146028807d00b23ac40a8405980a2004402c81a90a56201c0dc84df010d01f6028801100b206a429588070f0207fc03e86590d3200b40de83fb105e05440dc8193212206ca02cc01100a20ae403e805903661aec40281ab014a3ef40d78ff7037902960d983fd0361014603e801105722fb401682ad014a02a41ac95050b7218d412389bb00a1029603e801117da00b415680ab06b2492c15c80a52a0902ae15684a501c102a6156805901564f9a052c6330c6a24ca03ec01100fa20d4306409d99d213b203ec05703e10166332800a80af01640758011056e07fc20a8cbb1de60b0c0068003026a015c0588453005a36dc156810c80af10544ab812b0fb6015c6d0405981d6004415b841519763bcc16181cf001a000c2298db71eae07646f94057852a0a64086802c808304c456d401d8b2e01f2005c4a50022002c2e4801d009a01042d3948b0b2202a46808fd316b619740f7401d803a0104016401d9de6063c15c81090379002e005804d003a015c020c0412279015e2e484a529ea15542ab85470b4e522c2c880a91fae3f4c5ad803b04a207bc06087dc808332940a0948a80173bcc02090a712e200448608ef300161fe2020c415003a00445f6802d227a230c7818ca4803b00440208713009a061c77980fd05b20a5400e81af00a222bc48c401d830e03f416c829505ae0ad402b8ef3003a167c02c86330d4a1fe43f9800b1d42150c457899f123501667798971030e03f449982d9052a22ba02bc6410a0e15347e589b306761a241f3803a803b3bcc34c818f0cb207fc00e90a702a1007602b810105aa007202bc44d05d606e200ec4df0e2606bc080868f0a6249dc0dc40118756016c02b800300b20044096801d01de240c34e8663026a099469f401d8756015c0018059002204b404e88ef00821df447e88f5171e240a008c01100b20eac02b800306ae0274477805b030e23f447a8b8f120600341658c988023016402b800300b60044481800d0cc64fbc65d801c8023027402c80570006061c47e8031016606140c188ef00b61adc008812f0fda3dec40380f90f021314052868f0cce14c4649804c81f3016402b800301f211cc1ed84d0825f1994129868881f3027447780590fda3dec4038781014a199c746804c814b0274477805900ae000c02d868b11e2113423587a30099027604e804d00ae000c02c926512060eac17f88f0813b027402b800300b2499402d846b0cce127413e80110d15027602b800300b2499448183ab07ae0f4447e88ed029e23d202cc3ab013a23f405288ef0b2e0162052c8ff01f2029448140f980ae000c02d84a120060a24026809f1ed1027604e80f9075623fc02b800312061c4c476859f02261b6204ec3ab00ae000c477809d120623d41aa8713016502762eb83ab11fe18ac02b80030e6e027402681a311d903e602b812f0005015e077890300ae3bcc47f40578756015c07c853103e623d207cc195016603e447e94fb0299065602b81950756068e80488f480af03bc4818057029903e647a81a311fe053407789030756400c07c804c8347068c47c83ab11ea43043f984df032a03bc481814d0d260714251804d19760fec8a69293005907160a680ef1dba240a0d1c8f5029a03bc48181950ba21a741d592390fe63c4c1028212832b07141d5414d81de240c0a688ff034606520e2c63511e1068e1d585970b3623f444688f8832b23bc1d5805980b2) (ReplayFast.packedGroup 6 0xa5400ac06905b1004e0a580e8800704d40098025002a000c01984ed006100ce0128ce8806300147718eb4804b000c012817719ca00542768003004a05dc0098c692001009600a805b0026000c0128ee300621a74030403180c20dfc309861d1c6a01240be844707522e92012c003002601cc80040158006004c4228ee300263e6c02d801300060054309861d0d3a33940428049033e0dfc71a83a902fa45a422340158026000c00a888501360b7200ac0130006414c0098003108a067c07180e500aa01740464013808a00e40098003002a05cc01880651bd237bc69c803300b205746f08e0502d606fc04a8da503ea3b8c087871b1ada02d401280b71c010196018800f008a004c16480639cfa05a46af40458026027401c80130006305c674806280733a64009c0030026019402d82c902aa000c02280138006025c00a8ef300b60b2402c80750072004c0538c0101020ea48bf8ed081033bcc024401385923bcc0cd90e3002612b202dc031001d00e60358038809312ac03284ae806300c4001804900e6382a018c03100063834024c123024a080414e89868063000c14a817718a23b8c08d402f81ae4932001c011005a07f40018001009200c431b8299005e2fb406d8982805f255c017895a8063012400180308093000c011866b010100c600081f0805f0aec0da402b837a0044024818e8007000c011802d00224fbc0fe802f057600ac9e081bd100a02840dc402f831e256c02d893c800700b40088023000600bc14c8bed1a661fcc7898edf045240944ad402f802204d40ec8e0c800700440168003001e0a6401781bd039e3bcc02481e88007000c008802d00460a5405f84a3006207640d881bd01121d8c75f82b7207502261a585bb09d6449a018c0310d3a34cc3fd87f30ece3c4c76f8bf90ba608a4044891f121616ec2098345224d02fe05f91eb031e256c77780d31a6502fe0fe8bed03b2334a000c0230cce000201cc0bf0955004e2eb80388017175c009400180160002064cd010001030e0ba80008183522c00040bf8726000205eca67000102ce2eb83ec81632df400040ab8e460002014c029000102a62eb83988147175c08c4099830e0002048d3e10001021e5f28000810320a40004079a13e000203bc4a5000101be2a6800080db1724000406b8b4e0002028c5570001013e2eb856280830efc0208f6280930aec061403b8b7e01e2014c5a50dbd000602480510582274c028803b009e00047da889523521fcc78982c100524b140359347128d01ae014804f000201447da889523521fcc789887f124a00ee027800100a23ed444a91a90fe63c4c160810712e600a401d812512c6121c1fa8575012e021c55d405180760144512404980d60122028c0290256013c00080d70179013e000804f05360142027c037009d01ae32d82bd005200ec8af800080a300ec49b404f80762892024c03b163d00a6014803b8092013c0288d8f00a2012401d8e6300a201244bf806b00a2013c13b8049000218d414d806d019635cc838826b1f060ab43ff82390d4a06847a3406d809e000414d81530ab21bea035c051009e0124000803b13da25fc6178179024601b2028c04f000201448c28001009e033c44a87e904ee007202ec6230261013e01b804e80a329847be404f8092000431a8a6d1d3a3df432d880522da3d6c2cd8eb314b23ac40ef404980923bcc44a4049819e012401d84b10e82290c1fc901f11f9012601d84b10092013c2538f3e809f112416090b9007612c43378097007600044aa834d017d0126000803b05824d1c0248b2d22b20d344de4049807612c43a0866f05824d1c23b80870a1e03ac0558dc6807700ec054806b00de017201dc06b00ba0af405486590002020401d8051003a163403b8a430f9e08942de809880770124054806b009e0174000863501460894226809101e20bec25783d107b20f5401d82d9052a0a8c8a08998812305cc59f8121024a509404840a3a2b2272a040c0a900d6017432c83f7000218d408b81fb224a2da44aa80810f0a42440518b608153013c035805d165a0fe408b9135137a456451a40a389be166c20f4099889a0dd2037d471112901ae038804880bb017403582ad22b225fc5ba800100de29b2035c00116ea27b402d8a6d00d625fa02ec00116ea013c5a58049033e009c13c84cb03b605cc4bf812509c61e6c41d86ff0ffa02644f68c2f00b902664bf8001055a37e40348b9d024e29b2035c9ed01aa000414e804f16960fdc02486350cc207ec0408779081e113415280a30d46067c6c4405b82560db414c81fd0ada15ac1408f3b27f5013e024804f0002016c5ba8955057a019401b8509148603cc89d829b02e604144e5405b8002013c02d8fb30f3620ec7c1880b216e25fc58d803714d9016e1fc80010092013c31a8099093a00dc05480f3189e44ec333846b0416441c035868b225e44d403b805a8153000444a8ca90ade35ca04cc04f000244ac570404fa7de01261788b5700e60fe46728b57009e0124527404f8006000414d81291de62e32024c2a5065100060d4804f01320584054934702c602c400082b702be3cfc85c80488163056c00089630f361c140e08179024a13ac0b740998352056c09282bd0131013e0d482b502b60494027815f0582058404ccd290285013e0d4815b04da)))) (q (q (ReplayFast.packedGroup 5 0x18482940098012069c8088017002a002c006802f004a172c334803928b61e54a5081e280730d2c15a81370ca606643ca872d0f0207fc3988f5f0ce6440a017d011002a005c0048025005e04dc30a8138805f404400b800b002a069c0958009004a00bc22881e2805f069c65d8e971c0e067c09d80ff0632356474483891d1e131c7ab8dc8804b033c0994015802a005e004807b001201c400b82f08017002c00482f1002e009417880090f220d2c1df84dd03710096178801702660fe43a0901f0361005e09585970c563ff43a482d3123500560d3805e801701ec004c0150012069c09a80050946127c1ca8017004a255c56781790536002a012c12b005e0a5414d811f0b66060200bc597148a004450a8179008100560048597034e005c00a8395004a0fec011803f203e138c3a4883b0ffa48fc69b4025834e291400a83950012165c34e8023026a05e414d80050fea129c1e18623153d005600481a7002a2914011829b003f00cc0074015834e008c09a89c3033e0012004c0250b96065c01c81c700120f2400f4009832e00e40d381c3004a002400a800d056a005c2e586690d3a104c17181a50189007e00f83948073020c0044025802a00240cb81a7004a1284013c135000900960d381c3038e1a742e990110826005c0f3855b025637fc0758f571b85005600481970d3a0e542e986230826071c1a28014803f0d2c00ac3bf09ba073a004c1cb032e0054004818c802b072c0cb81a7038600540e385d1003e0e541e482890942005c8da8f68803f16dc270812b0b320f0c7bc87770f2e1d7c3e1867128d606242ef81d30a721c5200ac5b7034e070c0cb812b03960d241de803b0ba6005c1e483951ef21e5c3b382c309d2449a004c1a7038619a42e58009038e20343cb91728013069c0e182b72006005c84c80c4800b001400482cb002a002400f800500b2000a004c01f19d22ffc004802509da305a012c0631c19002673e8207001a001400f8e0d00720024008401f9c1a015c73e80050592003c08e80050596396400f8e0d004a051c033402599d213b468e400985761412002cce9040e0bec01380050086000c0138383027a032c002820700b643ec02180091d960b1c0124027812613b4103805d004e2ef40298207004e036202ec05309da081c13e88450011014e0298003057e46ac6d6405380a613b45de91590045014e7f882070086014a02dc61101e9016616582c9009501560988ce4808b029c8d74039818e1c7c86f4033855a00ca00ec01d000500ce1528002806301ac1568eb105b201e406180bd01e100561528014804b000c012800f050a0b2475a40258006) (ReplayFast.packedGroup 4 0x3ffc0a4931d026a0014254804922ca062c9d14013802600dc879804d000604d411e82cf1b76011c0524013801e006434f801700e615e470e84ed0026388a00cc135002f12046ce401580e60064464400b99ca002a008d0f31eca02a40278d950bba001c0a28165113a283c6924009811e0002003cd95028e344a000c0370046404400080370055000600a86b70012001c01b80010cb6428c0dd4007800e00dc0084007802a002413b80070002255a00ac015002e40440114017834e005600a803719e10056004800122b2005c4bc801500de01440198551010d005e004806b01910056004865f09c202440009159005a07ec03b895b015624ac56c893c8013002401b80228013005400e8015003e002401a8016801300940d3801500420022012c1a700fa0022010c02d12b61fe43f98f13127a03441fc8fb3020624ac0db8978803f007c0048015052a005c4eb802c802f199c03f82030aea3b2c05d9386802b00dc0018011002a00843068003002a008400888350011005600880092006005a004c0152006069c008801d00110056012801d004a063c00a82bd037a06e403985771d3200b42ae9164804b00dc0f84015831e005401b81e4802b11ac0c781bd002a06c47be8805209206e200acc4f093a028c0668004801b00dc001400b8116)) (q (ReplayFast.packedGroup 3 0x2c04f81350029002601993cc800f002401b800706fe009a003c037004e002c0038037000601fc8798f65009631f48da80ad087a04441d88048800f002c01b81350012003c0018013000e492c0084007806e04d40038049001600dc00182cb047a187c311401385a201147e740078012003c00580370006283c38480af000e492c059400b80e63a6401b800906fe004c00580b91be9004e004820d1ea1002601980170012384c0014009802e0b6434f8017002609ac7718eff0011005e009811521e6283c01b80030032005c06f801b035a458c33281e10b060aca00cc1151e1a1a743318456802f00dc0018013022a) (q (ReplayFast.packedGroup 2 0x340048031000a001c00184c70181002600380030132003a001c003001e001c035806d006602c4014803c8007015434f80030c3e003c005803300123ba411e400f801600cc58a400b8016003c0bb8004801f01cc005cbff0235001e00380370269001e003810b006e009a003c0070586001c0d3800300fe) (ReplayFast.packedGroup 0 0x200dc09a80070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31471 : (runProg 6 (evenMask 217) (s31471,get4 s31471 0) p31471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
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
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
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
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h46 h47 h64 h78 h79 h86 h87 h91 h96 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u23 := (R u87 Z1129 87)
  have u88 := (R u96 (R u87 (R u86 Z1210 86) 87) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u85 := (R u117 (R u87 (R u86 Z1053 86) 87) 117)
  have good : Claims4 f s31471 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5528,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u121 Z2123 121),Z6142,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2926 57),(R Z7385 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z254 u22 22),(R Z4581 u106 106),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1472,(R Z5666 u106 106),Z1472,Z1472⟩,⟨(R Z2294 u106 106),Z6442,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3092,(R Z7799 u46 46),Z3092,Z3092⟩⟩,⟨⟨(R u4 Z557 4),(R Z4824 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1765,(R Z5768 u106 106),Z1765,Z1765⟩,⟨Z2601,Z6783,Z2601,Z2601⟩,Z3462⟩,⟨⟨(R Z784 u32 32),(R Z4901 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1970,Z5840,Z1970,Z1970⟩,⟨(R u117 Z2738 117),Z7118,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4039 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1310,(R Z5545 u106 106),Z1310,Z1310⟩,⟨Z2213,Z6206,Z2213,Z2213⟩,⟨(R u121 Z2942 121),(R (R Z7483 u46 46) u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4642 u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1526 u22 22) u32 32),(R Z5686 u109 109),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨Z2435,(R Z6522 u47 47),Z2435,Z2435⟩,Z3158⟩,⟨⟨Z599,(R Z4852 u78 78),Z599,Z599⟩,⟨(R u4 Z1827 4),(R Z5786 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2648,(R Z6897 u46 46),Z2648,Z2648⟩,Z3566⟩,⟨⟨(R u86 Z908 86),Z5367,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z2013,Z5861,Z2013,Z2013⟩,⟨(R u117 Z2780 117),Z7179,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4310,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1340,(R Z5561 u109 109),Z1340,Z1340⟩,⟨Z2236,Z6254,Z2236,Z2236⟩,⟨(R u121 Z2974 121),(R (R (R Z7666 u64 64) u88 88) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4696,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1583 96),(R Z5716 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2484,(R Z6642 u47 47),Z2484,Z2484⟩,(R Z3237 u47 47)⟩,⟨⟨Z655,(R Z4869 u78 78),Z655,Z655⟩,⟨(R u68 Z1863 68),Z5808,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2690,(R Z6943 u47 47),Z2690,Z2690⟩,Z3601⟩,⟨⟨(R u4 Z989 4),Z5388,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2040,Z5974,Z2040,Z2040⟩,⟨(R u53 Z2820 53),(R Z7274 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4496,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u27 Z1403 27),Z5577,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2264,(R Z6340 u47 47),Z2264,Z2264⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7753 u64 64) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4793 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u65 Z1689 65),Z5749,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3355⟩,⟨⟨(R u15 Z711 15),(R Z4885 u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1945 u46 46),(R Z5824 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2717,(R (R Z7036 u64 64) u128 128),Z2717,Z2717⟩,Z3677⟩,⟨⟨(R (R u86 (R Z1126 u85 85) 86) u88 88),Z5407,(R (R u86 (R Z1126 u85 85) 86) u88 88),(R (R u86 (R Z1126 u85 85) 86) u88 88)⟩,⟨Z2071,Z6044,Z2071,Z2071⟩,⟨(R Z2881 u64 64),(R (R Z7340 u47 47) u88 88),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 Z1279 121),(R Z5532 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,(R Z6154 u46 46),Z2151,Z2151⟩,⟨(R u121 Z2930 121),(R (R Z7392 u46 46) u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z281,(R Z4587 u106 106),Z281,Z281⟩,⟨Z1485,(R Z5670 u106 106),Z1485,Z1485⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6462 u88 88),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R Z3100 u128 128),(R (R Z7826 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4840 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1789,(R Z5772 u106 106),Z1789,Z1789⟩,⟨Z2608,(R Z6835 u46 46),Z2608,Z2608⟩,Z3471⟩,⟨⟨(R u1 Z814 1),Z5333,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1984,Z5847,Z1984,Z1984⟩,⟨(R u117 Z2743 117),(R Z7133 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4043 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1316,(R Z5549 u106 106),Z1316,Z1316⟩,⟨Z2217,(R Z6222 u47 47),Z2217,Z2217⟩,⟨Z2946,(R (R (R Z7511 u64 64) u88 88) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z367 68),(R Z4647 u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u86 Z1531 86),Z5697,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R Z6532 u64 64) u128 128),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z609,(R Z4857 u78 78),Z609,Z609⟩,⟨(R u4 Z1834 4),(R Z5790 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2660,Z6902,Z2660,Z2660⟩,Z3572⟩,⟨⟨(R u87 Z950 87),(R (R Z5374 u106 106) u109 109),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z2021,Z5865,Z2021,Z2021⟩,⟨(R u117 Z2784 117),Z7193,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4385,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u27 Z1347 27),(R Z5565 u109 109),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2240,(R Z6284 u47 47),Z2240,Z2240⟩,⟨(R u121 Z2981 121),(R (R (R Z7682 u46 46) u47 47) u88 88),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z436,Z4716,Z436,Z436⟩,⟨(R u96 Z1635 96),(R Z5725 u109 109),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2491,(R Z6658 u46 46),Z2491,Z2491⟩,(R Z3260 u128 128)⟩,⟨⟨Z663,(R Z4873 u78 78),Z663,Z663⟩,⟨(R u53 Z1879 53),Z5812,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2700,(R (R (R Z6981 u64 64) u88 88) u128 128),Z2700,Z2700⟩,Z3620⟩,⟨⟨(R u68 Z1006 68),(R Z5392 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2050,Z6006,Z2050,Z2050⟩,⟨(R u117 (R u87 Z2836 87) 117),(R (R Z7286 u64 64) u128 128),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4512,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u96 Z1432 96),Z5581,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2273,(R (R Z6348 u64 64) u128 128),Z2273,Z2273⟩,⟨(R u121 Z3036 121),(R (R Z7762 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u27 (R u15 Z505 15) 27),(R Z4797 u78 78),(R u27 (R u15 Z505 15) 27),(R u27 (R u15 Z505 15) 27)⟩,⟨Z1724,(R (R Z5753 u106 106) u109 109),Z1724,Z1724⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3375⟩,⟨⟨(R u15 Z719 15),(R Z4889 u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1954,(R Z5828 u109 109),Z1954,Z1954⟩,⟨(R u53 Z2723 53),Z7060,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3686⟩,⟨⟨(R u87 Z1174 87),Z5412,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2077,(R Z6086 u46 46),Z2077,Z2077⟩,⟨(R Z2906 u128 128),(R Z7350 u47 47),(R Z2906 u128 128),(R Z2906 u128 128)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3996 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1290,Z5537,Z1290,Z1290⟩,⟨(R Z2161 u46 46),(R (R Z6168 u64 64) u128 128),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2934 121),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4608,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1498 u85 85),Z5674,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R Z2395 u106 106) u109 109),(R (R Z6478 u46 46) u88 88),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R Z3104 u128 128),(R (R (R Z7839 u46 46) u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4844 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1813,(R Z5777 u106 106),Z1813,Z1813⟩,⟨Z2613,(R Z6865 u46 46),Z2613,Z2613⟩,Z3495⟩,⟨⟨(R u65 Z845 65),Z5339,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2004,Z5851,Z2004,Z2004⟩,⟨(R u117 (R Z2752 u85 85) 117),(R Z7141 u46 46),(R u117 (R Z2752 u85 85) 117),(R u117 (R Z2752 u85 85) 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4047 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1326,Z5553,Z1326,Z1326⟩,⟨Z2222,(R (R Z6230 u64 64) u128 128),Z2222,Z2222⟩,⟨(R u57 Z2950 57),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z387,Z4676,Z387,Z387⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5706,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2454,Z6562,Z2454,Z2454⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4861 u78 78) u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u68 Z1848 68),(R Z5794 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,(R (R Z6916 u64 64) u128 128),Z2666,Z2666⟩,Z3583⟩,⟨⟨(R u4 Z973 4),(R Z5379 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2026,Z5869,Z2026,Z2026⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4398,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u27 Z1358 27),Z5569,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2245,(R (R Z6292 u64 64) u128 128),Z2245,Z2245⟩,⟨(R u57 Z3001 57),(R Z7693 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z452,Z4731,Z452,Z452⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),(R Z5730 u109 109),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R Z2501 u128 128),(R (R Z6670 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3323⟩,⟨⟨(R Z674 u46 46),(R (R Z4877 u78 78) u109 109),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u117 Z1900 117),Z5816,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2706,(R Z7006 u47 47),Z2706,Z2706⟩,Z3639⟩,⟨⟨(R u53 Z1041 53),(R Z5396 u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2058,(R Z6020 u47 47),Z2058,Z2058⟩,⟨(R u117 Z2846 117),(R (R Z7292 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4559 u106 106) u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1438 96),Z5585,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2278,Z6362,Z2278,Z2278⟩,⟨Z3062,(R (R Z7768 u64 64) u128 128),Z3062,Z3062⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4816 u78 78) u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1735,(R Z5760 u106 106),Z1735,Z1735⟩,⟨Z2572,Z6739,Z2572,Z2572⟩,Z3413⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4893 u78 78),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1962,(R Z5832 u109 109),Z1962,Z1962⟩,⟨(R u53 Z2727 53),Z7071,(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3707⟩,⟨⟨(R (R u87 (R Z1179 u85 85) 87) u88 88),Z5416,(R (R u87 (R Z1179 u85 85) 87) u88 88),(R (R u87 (R Z1179 u85 85) 87) u88 88)⟩,⟨Z2081,(R (R Z6098 u64 64) u128 128),Z2081,Z2081⟩,⟨(R (R Z2910 u88 88) u128 128),(R (R Z7361 u64 64) u128 128),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4028 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1299,Z5541,Z1299,Z1299⟩,⟨Z2193,Z6176,Z2193,Z2193⟩,⟨(R u121 Z2938 121),(R Z7458 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4632 u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1507,Z5678,Z1507,Z1507⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6494,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4848 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1817,(R Z5782 u106 106),Z1817,Z1817⟩,⟨Z2637,(R Z6879 u46 46),Z2637,Z2637⟩,Z3548⟩,⟨⟨(R Z885 u22 22),Z5359,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2009,Z5856,Z2009,Z2009⟩,⟨(R u53 Z2756 53),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4303,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1335,Z5557,Z1335,Z1335⟩,⟨Z2228,(R Z6246 u88 88),Z2228,Z2228⟩,⟨(R u57 Z2954 57),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4686,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u27 Z1566 27),(R Z5710 u106 106),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6626 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4865 u78 78) u106 106),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u68 Z1857 68),Z5799,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2673,(R Z6929 u47 47),Z2673,Z2673⟩,Z3593⟩,⟨⟨(R u4 Z982 4),Z5384,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2030,Z5958,Z2030,Z2030⟩,⟨(R u53 Z2808 53),(R Z7261 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4472,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u27 Z1367 27),Z5573,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2256,Z6326,Z2256,Z2256⟩,⟨(R u57 Z3011 57),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z462,(R (R Z4789 u78 78) u106 106),Z462,Z462⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z5742,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨(R Z2505 u128 128),Z6682,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3341⟩,⟨⟨(R u15 Z706 15),(R (R Z4881 u78 78) u109 109),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u117 Z1913 117),(R Z5820 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2713,(R (R Z7030 u64 64) u128 128),Z2713,Z2713⟩,Z3651⟩,⟨⟨(R u86 Z1122 86),Z5402,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2065,Z6036,Z2065,Z2065⟩,⟨Z2865,(R Z7304 u47 47),Z2865,Z2865⟩,Z3837⟩⟩,⟨⟨⟨Z243,(R Z4572 u106 106),Z243,Z243⟩,⟨Z1450,Z5662,Z1450,Z1450⟩,⟨(R Z2290 u106 106),Z6418,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3074 u64 64),(R (R Z7791 u46 46) u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4820 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1761,(R (R Z5764 u106 106) u109 109),Z1761,Z1761⟩,⟨Z2582,Z6769,Z2582,Z2582⟩,Z3420⟩,⟨⟨(R u15 Z762 15),(R Z4897 u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1966,(R Z5836 u109 109),Z1966,Z1966⟩,⟨(R u53 Z2732 53),Z7080,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3713⟩,⟨⟨Z1235,Z5523,Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z6114,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2918 57),Z7368,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u121 Z1268 121),Z5529,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),Z6146,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2927 57),(R (R Z7387 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4582 u106 106),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1473,(R Z5667 u106 106),Z1473,Z1473⟩,⟨Z2313,(R (R Z6446 u64 64) u128 128),Z2313,Z2313⟩,⟨Z3094,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u4 Z560 4),(R Z4825 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1771,(R Z5769 u106 106),Z1771,Z1771⟩,⟨Z2602,(R Z6789 u46 46),Z2602,Z2602⟩,Z3465⟩,⟨⟨(R u96 Z803 96),(R Z4902 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1971,Z5841,Z1971,Z1971⟩,⟨(R u117 Z2739 117),(R Z7124 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3721⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4040 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1311,(R Z5546 u106 106),Z1311,Z1311⟩,⟨(R Z2214 u47 47),Z6210,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2943 121),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4643 u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1527 96),Z5687,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2444,(R Z6524 u47 47),Z2444,Z2444⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u15 Z602 15),(R Z4853 u78 78),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u4 Z1828 4),(R Z5787 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2649,(R Z6898 u47 47),Z2649,Z2649⟩,Z3568⟩,⟨⟨Z914,Z5369,Z914,Z914⟩,⟨Z2014,Z5862,Z2014,Z2014⟩,⟨(R u117 Z2781 117),(R Z7184 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4311,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u27 Z1342 27),(R Z5562 u109 109),(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨Z2237,Z6270,Z2237,Z2237⟩,⟨(R u121 Z2976 121),(R (R (R Z7672 u64 64) u88 88) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4707,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u87 Z1588 87) 96),Z5718,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2485,Z6646,Z2485,Z2485⟩,Z3257⟩,⟨⟨Z657,(R Z4870 u78 78),Z657,Z657⟩,⟨(R u68 Z1864 68),Z5809,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2693,(R (R Z6945 u64 64) u128 128),Z2693,Z2693⟩,Z3602⟩,⟨⟨(R u4 Z990 4),Z5389,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2044,Z5986,Z2044,Z2044⟩,⟨(R u117 Z2833 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3800⟩⟩,⟨⟨⟨Z175,Z4505,Z175,Z175⟩,⟨(R u27 Z1404 27),Z5578,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2266,Z6342,Z2266,Z2266⟩,⟨(R u121 Z3026 121),(R Z7755 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4794 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u65 Z1698 65),Z5750,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3357⟩,⟨⟨(R u15 Z713 15),(R Z4886 u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1948 u46 46),(R Z5825 u109 109),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2718,(R Z7049 u46 46),Z2718,Z2718⟩,Z3682⟩,⟨⟨(R u86 (R Z1127 u85 85) 86),Z5408,(R u86 (R Z1127 u85 85) 86),(R u86 (R Z1127 u85 85) 86)⟩,⟨Z2072,(R Z6054 u88 88),Z2072,Z2072⟩,⟨(R Z2883 u64 64),(R (R (R Z7342 u64 64) u88 88) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1280 121),Z5533,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2157 u46 46),(R Z6158 u47 47),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2931 121),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u87 Z317 87),(R Z4588 u106 106),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R Z1495 u85 85),(R Z5671 u106 106),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2320 u46 46),(R Z6466 u88 88),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3101 u128 128),(R (R (R Z7829 u46 46) u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4841 u78 78) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1790,(R Z5773 u106 106),Z1790,Z1790⟩,⟨Z2609,(R Z6844 u46 46),Z2609,Z2609⟩,Z3472⟩,⟨⟨(R u1 Z817 1),Z5335,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1998 u47 47),Z5848,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2744 117),Z7135,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4044 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1319,(R Z5550 u106 106),Z1319,Z1319⟩,⟨Z2219,(R Z6224 u47 47),Z2219,Z2219⟩,⟨(R u57 Z2947 57),(R (R Z7530 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4648 u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u86 Z1535 86),Z5701,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R Z2451 u79 79) u109 109),Z6549,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,(R Z3183 u46 46)⟩,⟨⟨(R u15 Z615 15),(R Z4858 u78 78),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u4 Z1836 4),(R Z5791 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2661,Z6908,Z2661,Z2661⟩,Z3574⟩,⟨⟨(R u87 Z956 87),(R Z5375 u106 106),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z2023,Z5866,Z2023,Z2023⟩,⟨(R u117 Z2785 117),(R Z7198 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4387,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u27 Z1349 27),Z5566,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2241,Z6286,Z2241,Z2241⟩,⟨(R Z2998 u106 106),(R (R (R (R Z7684 u46 46) u64 64) u88 88) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z440,Z4722,Z440,Z440⟩,⟨(R u96 Z1638 96),(R Z5726 u109 109),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2493,(R Z6662 u47 47),Z2493,Z2493⟩,(R Z3261 u128 128)⟩,⟨⟨Z664,(R Z4874 u78 78),Z664,Z664⟩,⟨(R u53 Z1885 53),Z5813,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2701,(R (R Z6991 u64 64) u128 128),Z2701,Z2701⟩,Z3632⟩,⟨⟨(R u68 Z1010 68),(R Z5393 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2052,Z6010,Z2052,Z2052⟩,⟨(R u117 Z2843 117),(R (R Z7287 u46 46) u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4551,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1433 96),Z5582,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2274,Z6350,Z2274,Z2274⟩,⟨(R u121 Z3037 121),(R Z7764 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u27 (R u15 Z512 15) 27),(R Z4798 u78 78),(R u27 (R u15 Z512 15) 27),(R u27 (R u15 Z512 15) 27)⟩,⟨Z1726,(R Z5754 u106 106),Z1726,Z1726⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6710 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3376⟩,⟨⟨(R u15 Z722 15),(R Z4890 u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1957,(R Z5829 u109 109),Z1957,Z1957⟩,⟨(R u53 Z2724 53),(R Z7064 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3690⟩,⟨⟨(R (R u87 (R Z1176 u85 85) 87) u88 88),Z5413,(R (R u87 (R Z1176 u85 85) 87) u88 88),(R (R u87 (R Z1176 u85 85) 87) u88 88)⟩,⟨Z2078,(R Z6090 u47 47),Z2078,Z2078⟩,⟨(R (R Z2907 u88 88) u128 128),(R (R Z7352 u64 64) u128 128),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4004 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1291,Z5538,Z1291,Z1291⟩,⟨(R Z2162 u46 46),Z6170,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2935 121),Z7442,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4609,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1499 u85 85),Z5675,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z6486 u88 88),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4845 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1814,(R Z5778 u106 106),Z1814,Z1814⟩,⟨Z2623,(R (R Z6873 u64 64) u128 128),Z2623,Z2623⟩,Z3505⟩,⟨⟨(R u65 Z851 65),(R Z5353 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2005,Z5852,Z2005,Z2005⟩,⟨Z2753,(R (R Z7144 u64 64) u128 128),Z2753,Z2753⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4291,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1328,Z5554,Z1328,Z1328⟩,⟨Z2224,(R (R Z6232 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u57 Z2951 57),(R (R (R Z7577 u64 64) u88 88) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4679,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u86 Z1544 86),Z5707,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2472,(R (R Z6566 u64 64) u128 128),Z2472,Z2472⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4862 u78 78) u106 106),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u68 Z1851 68),(R Z5795 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2667,Z6917,Z2667,Z2667⟩,Z3585⟩,⟨⟨(R u4 Z976 4),(R Z5380 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2027,Z5870,Z2027,Z2027⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7253 u46 46),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4406,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u27 Z1361 27),Z5570,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2248,(R Z6302 u88 88),Z2248,Z2248⟩,⟨(R u57 Z3002 57),(R (R Z7696 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z453,(R Z4785 u78 78),Z453,Z453⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5731 u109 109),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2502,(R Z6673 u46 46),Z2502,Z2502⟩,Z3331⟩,⟨⟨(R Z675 u46 46),(R (R Z4878 u78 78) u109 109),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u117 Z1903 117),(R Z5817 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2707,(R (R Z7008 u64 64) u128 128),Z2707,Z2707⟩,Z3641⟩,⟨⟨(R u53 Z1043 53),Z5399,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2059,Z6022,Z2059,Z2059⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7297,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4560 u106 106) u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1439 96),Z5586,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2285,Z6378,Z2285,Z2285⟩,⟨Z3068,(R (R Z7786 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4817 u78 78),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1736,(R (R Z5761 u106 106) u109 109),Z1736,Z1736⟩,⟨Z2573,(R Z6744 u46 46),Z2573,Z2573⟩,Z3415⟩,⟨⟨Z758,(R Z4894 u78 78),Z758,Z758⟩,⟨Z1963,(R Z5833 u109 109),Z1963,Z1963⟩,⟨(R u53 Z2728 53),Z7073,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3708⟩,⟨⟨(R u87 (R Z1181 u85 85) 87),Z5417,(R u87 (R Z1181 u85 85) 87),(R u87 (R Z1181 u85 85) 87)⟩,⟨Z2082,(R (R Z6100 u64 64) u128 128),Z2082,Z2082⟩,⟨(R (R Z2911 u88 88) u128 128),Z7365,(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4032 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1300,(R Z5542 u106 106),Z1300,Z1300⟩,⟨Z2198,(R Z6186 u88 88),Z2198,Z2198⟩,⟨(R u121 Z2939 121),(R (R Z7460 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4634 u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1510,Z5679,Z1510,Z1510⟩,⟨(R (R Z2400 u78 78) u106 106),Z6506,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4849 u78 78) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1818,(R Z5783 u106 106),Z1818,Z1818⟩,⟨Z2639,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2639,Z2639⟩,Z3550⟩,⟨⟨(R Z887 u22 22),Z5360,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2010,Z5858,Z2010,Z2010⟩,⟨(R u53 Z2758 53),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4304,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1336,Z5558,Z1336,Z1336⟩,⟨Z2232,(R Z6248 u88 88),Z2232,Z2232⟩,⟨(R u57 Z2955 57),(R (R (R Z7642 u64 64) u88 88) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4690,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u15 Z1569 15),(R Z5713 u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6630,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4866 u78 78) u106 106),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u68 Z1859 68),Z5800,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2677,(R (R Z6931 u64 64) u128 128),Z2677,Z2677⟩,Z3594⟩,⟨⟨(R u4 Z984 4),Z5385,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2032,Z5962,Z2032,Z2032⟩,⟨(R u53 Z2809 53),(R Z7262 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3791⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4477,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1394,Z5574,Z1394,Z1394⟩,⟨Z2258,Z6330,Z2258,Z2258⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7740 u64 64) u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z464,(R Z4790 u78 78),Z464,Z464⟩,⟨Z1659,Z5746,Z1659,Z1659⟩,⟨(R Z2506 u128 128),(R (R Z6685 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3351⟩,⟨⟨(R u15 Z707 15),(R (R Z4882 u78 78) u109 109),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1919 u109 109),(R Z5821 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2714,(R (R Z7031 u46 46) u47 47),Z2714,Z2714⟩,Z3671⟩,⟨⟨(R (R u86 (R Z1123 u85 85) 86) u88 88),Z5403,(R (R u86 (R Z1123 u85 85) 86) u88 88),(R (R u86 (R Z1123 u85 85) 86) u88 88)⟩,⟨Z2067,Z6038,Z2067,Z2067⟩,⟨Z2871,(R (R Z7306 u64 64) u128 128),Z2871,Z2871⟩,Z3839⟩⟩,⟨⟨⟨(R Z249 u22 22),(R Z4574 u106 106),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1469,(R Z5663 u106 106),Z1469,Z1469⟩,⟨(R Z2291 u106 106),Z6422,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3075 u64 64),(R (R (R Z7793 u46 46) u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4821 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1762 u106 106),(R (R Z5765 u106 106) u109 109),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2585,(R Z6775 u46 46),Z2585,Z2585⟩,Z3451⟩,⟨⟨(R u15 Z767 15),(R Z4898 u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1967,(R Z5837 u109 109),Z1967,Z1967⟩,⟨(R u53 Z2735 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3715⟩,⟨⟨(R u57 (R u27 Z1239 27) 57),(R Z5524 u109 109),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u57 Z2095 57),(R Z6122 u88 88),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2920 57),(R (R Z7369 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1270 121),Z5530,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2138,Z6150,Z2138,Z2138⟩,⟨(R u57 Z2928 57),(R Z7389 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4583 u106 106),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1476,(R Z5668 u106 106),Z1476,Z1476⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z6448 u64 64) u128 128),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3098,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u4 Z561 4),(R Z4838 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1782,(R Z5770 u106 106),Z1782,Z1782⟩,⟨Z2606,(R (R Z6792 u64 64) u128 128),Z2606,Z2606⟩,Z3467⟩,⟨⟨(R u96 Z804 96),(R Z4903 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1973,Z5843,Z1973,Z1973⟩,⟨(R u117 Z2740 117),(R Z7125 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4041 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1312,(R Z5547 u106 106),Z1312,Z1312⟩,⟨(R Z2215 u47 47),Z6214,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2944 121),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4644 u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5690,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R Z2448 u109 109),Z6526,(R Z2448 u109 109),(R Z2448 u109 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u15 Z603 15),(R Z4855 u78 78),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u4 Z1831 4),(R Z5788 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2658,(R (R Z6900 u64 64) u128 128),Z2658,Z2658⟩,Z3569⟩,⟨⟨Z917,Z5370,Z917,Z917⟩,⟨Z2016,Z5863,Z2016,Z2016⟩,⟨(R u117 Z2782 117),(R Z7185 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4374,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u27 Z1343 27),(R Z5563 u109 109),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2238,Z6274,Z2238,Z2238⟩,⟨(R u121 Z2977 121),(R (R (R Z7677 u64 64) u88 88) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4713,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u87 Z1594 87),Z5722,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2487,(R (R Z6650 u64 64) u128 128),Z2487,Z2487⟩,(R Z3258 u128 128)⟩,⟨⟨Z658,(R Z4871 u78 78),Z658,Z658⟩,⟨Z1871,Z5810,Z1871,Z1871⟩,⟨Z2694,(R (R Z6958 u64 64) u128 128),Z2694,Z2694⟩,Z3603⟩,⟨⟨(R u68 Z999 68),(R Z5390 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2045,Z5990,Z2045,Z2045⟩,⟨(R u117 Z2834 117),(R (R Z7282 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4506,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1420 u32 32),Z5579,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2267,(R (R Z6345 u64 64) u128 128),Z2267,Z2267⟩,⟨(R u121 Z3027 121),(R (R Z7758 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4795 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1712,Z5751,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3359⟩,⟨⟨(R u15 Z716 15),(R Z4887 u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1949 u46 46),(R Z5826 u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2721 53),Z7053,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3683⟩,⟨⟨(R (R u86 Z1128 86) u88 88),Z5409,(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨Z2073,Z6078,Z2073,Z2073⟩,⟨Z2891,Z7348,Z2891,Z2891⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1282 u91 91),(R Z5534 u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2158 u46 46),Z6162,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2932 121),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z329 u79 79),Z4599,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1496,(R Z5672 u109 109),Z1496,Z1496⟩,⟨(R Z2321 u47 47),(R Z6470 u88 88),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3102,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u68 Z574 68),(R Z4842 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1797,(R Z5775 u106 106),Z1797,Z1797⟩,⟨Z2610,(R (R Z6847 u64 64) u128 128),Z2610,Z2610⟩,Z3489⟩,⟨⟨(R u1 Z819 1),Z5336,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z2001 u47 47),Z5849,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2747 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4045 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1322,(R Z5551 u109 109),Z1322,Z1322⟩,⟨Z2220,Z6226,Z2220,Z2220⟩,⟨(R u57 Z2948 57),(R (R Z7538 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4662,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5704,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R Z2452 u79 79),(R Z6554 u46 46),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3201⟩,⟨⟨Z618,(R (R Z4859 u78 78) u106 106),Z618,Z618⟩,⟨(R u4 Z1837 4),(R Z5792 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2663,(R Z6913 u46 46),Z2663,Z2663⟩,Z3575⟩,⟨⟨(R Z967 u91 91),(R Z5376 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2024,Z5867,Z2024,Z2024⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7199 u47 47),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4390 u109 109),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u27 Z1352 27),Z5567,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2242,(R (R Z6289 u64 64) u128 128),Z2242,Z2242⟩,⟨Z2999,(R (R (R (R Z7686 u47 47) u64 64) u88 88) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z446,Z4726,Z446,Z446⟩,⟨(R u96 Z1644 96),(R Z5728 u109 109),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2495,Z6666,Z2495,Z2495⟩,Z3263⟩,⟨⟨Z666,(R Z4875 u78 78),Z666,Z666⟩,⟨(R u53 Z1888 53),Z5814,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2703,(R (R Z7000 u64 64) u128 128),Z2703,Z2703⟩,Z3633⟩,⟨⟨(R u68 Z1012 68),(R Z5394 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2053,(R Z6014 u46 46),Z2053,Z2053⟩,⟨(R u117 Z2844 117),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4556 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1435,Z5583,Z1435,Z1435⟩,⟨Z2275,(R Z6354 u88 88),Z2275,Z2275⟩,⟨(R u121 Z3039 121),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z523,(R Z4814 u78 78),Z523,Z523⟩,⟨Z1729,(R Z5757 u106 106),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6730 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3380⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4891 u78 78),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1959,(R Z5830 u109 109),Z1959,Z1959⟩,⟨(R u53 Z2725 53),(R Z7065 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3691⟩,⟨⟨(R (R u87 (R Z1177 u85 85) 87) u88 88),Z5414,(R (R u87 (R Z1177 u85 85) 87) u88 88),(R (R u87 (R Z1177 u85 85) 87) u88 88)⟩,⟨Z2079,(R Z6092 u47 47),Z2079,Z2079⟩,⟨(R Z2908 u88 88),(R Z7358 u46 46),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4008 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1294,Z5539,Z1294,Z1294⟩,⟨Z2189,Z6172,Z2189,Z2189⟩,⟨(R u121 Z2936 121),(R Z7449 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4619,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1500,Z5676,Z1500,Z1500⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z6490 u64 64) u88 88) u128 128),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4846 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1815,(R Z5779 u106 106),Z1815,Z1815⟩,⟨Z2634,(R Z6874 u46 46),Z2634,Z2634⟩,Z3546⟩,⟨⟨Z864,Z5354,Z864,Z864⟩,⟨Z2007,Z5853,Z2007,Z2007⟩,⟨(R u53 Z2754 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4301,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1329,Z5555,Z1329,Z1329⟩,⟨Z2225,Z6234,Z2225,Z2225⟩,⟨(R u57 Z2952 57),(R (R Z7587 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4680,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,(R Z5708 u106 106),Z1553,Z1553⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z6568 u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3209⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4863 u78 78) u106 106),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u68 Z1853 68),Z5797,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2668,Z6923,Z2668,Z2668⟩,Z3589⟩,⟨⟨(R u4 Z978 4),(R Z5381 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2028,Z5871,Z2028,Z2028⟩,⟨Z2806,(R (R Z7256 u64 64) u128 128),Z2806,Z2806⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4414,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u27 Z1363 27),Z5571,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2254,(R Z6304 u88 88),Z2254,Z2254⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7700,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z459,(R Z4787 u78 78),Z459,Z459⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),Z5735,(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,⟨(R Z2503 u128 128),(R Z6674 u46 46),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3333⟩,⟨⟨(R Z676 u46 46),(R (R Z4879 u78 78) u109 109),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u117 Z1907 117),(R Z5818 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2709,(R (R Z7015 u64 64) u128 128),Z2709,Z2709⟩,Z3642⟩,⟨⟨(R u86 Z1119 86),Z5400,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2061,(R (R Z6026 u64 64) u128 128),Z2061,Z2061⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7298,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4566 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1444 u91 91),(R Z5653 u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2287,(R (R Z6398 u64 64) u128 128),Z2287,Z2287⟩,⟨Z3072,Z7789,Z3072,Z3072⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4818 u78 78) u109 109),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1750,(R (R Z5762 u106 106) u109 109),Z1750,Z1750⟩,⟨Z2576,(R (R Z6747 u64 64) u128 128),Z2576,Z2576⟩,Z3417⟩,⟨⟨(R u15 Z759 15),(R Z4895 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1964,(R Z5834 u109 109),Z1964,Z1964⟩,⟨(R u53 Z2729 53),(R Z7078 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3710⟩,⟨⟨(R (R (R Z1203 u22 22) u23 23) u32 32),Z5521,(R (R (R Z1203 u22 22) u23 23) u32 32),(R (R (R Z1203 u22 22) u23 23) u32 32)⟩,⟨Z2083,Z6106,Z2083,Z2083⟩,⟨(R u57 Z2914 57),(R Z7366 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4033 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1302,(R (R Z5543 u106 106) u109 109),Z1302,Z1302⟩,⟨(R Z2210 u47 47),(R Z6188 u88 88),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2940 121),(R (R Z7478 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4638 u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1519,(R Z5683 u109 109),Z1519,Z1519⟩,⟨Z2432,Z6510,Z2432,Z2432⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4850 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u4 Z1822 4),(R Z5784 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2645,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2645,Z2645⟩,Z3563⟩,⟨⟨(R u86 Z901 86),Z5362,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z2011,Z5859,Z2011,Z2011⟩,⟨(R u53 Z2759 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4306,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1337,(R Z5559 u109 109),Z1337,Z1337⟩,⟨Z2233,Z6250,Z2233,Z2233⟩,⟨(R u57 Z2956 57),(R (R (R Z7651 u64 64) u88 88) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4691,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u27 (R u15 Z1572 15) 27),(R Z5714 u106 106),(R u27 (R u15 Z1572 15) 27),(R u27 (R u15 Z1572 15) 27)⟩,⟨Z2481,Z6634,Z2481,Z2481⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z653,(R (R Z4867 u78 78) u106 106),Z653,Z653⟩,⟨(R u68 Z1860 68),Z5806,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2681,Z6937,Z2681,Z2681⟩,Z3595⟩,⟨⟨(R u4 Z986 4),Z5386,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2033,Z5966,Z2033,Z2033⟩,⟨(R u53 Z2817 53),Z7263,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4479,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u27 Z1396 27),Z5575,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2259,(R Z6334 u46 46),Z2259,Z2259⟩,⟨(R u57 Z3013 57),(R (R Z7747 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4791 u78 78) u109 109),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u1 Z1663 1),Z5747,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,(R (R Z6686 u64 64) u128 128),Z2507,Z2507⟩,Z3352⟩,⟨⟨(R u15 Z708 15),(R Z4883 u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1924,(R Z5822 u109 109),Z1924,Z1924⟩,⟨Z2715,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2715,Z2715⟩,Z3672⟩,⟨⟨(R (R u86 (R Z1124 u85 85) 86) u88 88),Z5404,(R (R u86 (R Z1124 u85 85) 86) u88 88),(R (R u86 (R Z1124 u85 85) 86) u88 88)⟩,⟨Z2068,Z6040,Z2068,Z2068⟩,⟨Z2878,(R Z7317 u47 47),Z2878,Z2878⟩,Z3840⟩⟩,⟨⟨⟨Z250,(R Z4578 u106 106),Z250,Z250⟩,⟨Z1470,(R (R Z5664 u106 106) u109 109),Z1470,Z1470⟩,⟨(R Z2292 u106 106),Z6426,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3076,(R (R (R Z7795 u47 47) u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u4 Z554 4),(R Z4822 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1763 u106 106),(R (R Z5766 u106 106) u109 109),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2598,(R Z6776 u47 47),Z2598,Z2598⟩,Z3456⟩,⟨⟨Z771,(R Z4899 u78 78),Z771,Z771⟩,⟨Z1968,Z5838,Z1968,Z1968⟩,⟨(R u53 Z2736 53),(R Z7116 u88 88),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3716⟩,⟨⟨(R u57 Z1242 57),Z5525,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),Z6126,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2921 57),(R (R Z7376 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 Z1271 121),Z5531,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2140,(R Z6153 u46 46),Z2140,Z2140⟩,⟨(R u57 Z2929 57),(R (R Z7391 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4586 u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1479,(R Z5669 u106 106),Z1479,Z1479⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6450 u88 88),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R Z3099 u128 128),(R (R Z7817 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4839 u78 78) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1787,(R Z5771 u106 106),Z1787,Z1787⟩,⟨Z2607,(R (R (R Z6828 u64 64) u88 88) u128 128),Z2607,Z2607⟩,Z3470⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5332 u109 109),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1977,Z5844,Z1977,Z1977⟩,⟨(R u117 Z2742 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4042 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1313,(R Z5548 u106 106),Z1313,Z1313⟩,⟨Z2216,(R Z6218 u46 46),Z2216,Z2216⟩,⟨(R u121 Z2945 121),(R (R Z7488 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4646 u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1530 96),Z5692,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z6530 u64 64) u128 128),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z607,(R Z4856 u78 78),Z607,Z607⟩,⟨(R u4 Z1833 4),(R Z5789 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2659,Z6901,Z2659,Z2659⟩,Z3570⟩,⟨⟨(R Z940 u23 23),Z5372,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2018,Z5864,Z2018,Z2018⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7187 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4382 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u27 Z1344 27),(R Z5564 u109 109),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2239,(R Z6278 u46 46),Z2239,Z2239⟩,⟨(R u121 Z2979 121),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4715,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1633 96),Z5723,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2489,Z6654,Z2489,Z2489⟩,(R Z3259 u128 128)⟩,⟨⟨Z660,(R Z4872 u78 78),Z660,Z660⟩,⟨(R u53 Z1874 53),Z5811,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2697,(R (R Z6970 u64 64) u128 128),Z2697,Z2697⟩,Z3613⟩,⟨⟨(R u68 Z1004 68),(R Z5391 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2047,Z6002,Z2047,Z2047⟩,⟨(R u117 Z2835 117),(R Z7283 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4510,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1431 96),Z5580,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2268,(R (R Z6346 u64 64) u128 128),Z2268,Z2268⟩,⟨(R u121 Z3028 121),(R Z7759 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z493,(R Z4796 u78 78),Z493,Z493⟩,⟨Z1718,Z5752,Z1718,Z1718⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3373⟩,⟨⟨(R u15 Z717 15),(R Z4888 u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1952,(R Z5827 u109 109),Z1952,Z1952⟩,⟨(R u53 Z2722 53),Z7058,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3684⟩,⟨⟨(R u87 Z1172 87),Z5411,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2076,Z6082,Z2076,Z2076⟩,⟨Z2897,(R Z7349 u46 46),Z2897,Z2897⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3988 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1288,Z5535,Z1288,Z1288⟩,⟨(R Z2159 u46 46),(R (R Z6166 u64 64) u128 128),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2933 121),(R (R Z7397 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z334,Z4604,Z334,Z334⟩,⟨(R Z1497 u85 85),Z5673,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2388,(R Z6474 u88 88),Z2388,Z2388⟩,⟨(R Z3103 u128 128),(R (R Z7836 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4843 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1808,(R Z5776 u106 106),Z1808,Z1808⟩,⟨Z2611,(R (R Z6855 u64 64) u128 128),Z2611,Z2611⟩,Z3491⟩,⟨⟨(R u65 Z840 65),Z5337,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2003 u47 47),Z5850,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2749 117),Z7140,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4046 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1325,Z5552,Z1325,Z1325⟩,⟨Z2221,(R (R Z6229 u64 64) u128 128),Z2221,Z2221⟩,⟨(R u57 Z2949 57),(R (R Z7560 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4664,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1539 96),Z5705,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z6556 u46 46),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,(R Z3205 u128 128)⟩,⟨⟨Z619,(R (R (R Z4860 u78 78) u106 106) u109 109),Z619,Z619⟩,⟨(R u4 Z1838 4),(R Z5793 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2665,(R Z6914 u47 47),Z2665,Z2665⟩,Z3579⟩,⟨⟨Z970,(R Z5378 u106 106),Z970,Z970⟩,⟨Z2025,Z5868,Z2025,Z2025⟩,⟨(R u117 Z2787 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4392 u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u27 Z1353 27),Z5568,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2243,(R (R Z6290 u64 64) u128 128),Z2243,Z2243⟩,⟨(R u57 Z3000 57),(R (R (R Z7687 u64 64) u88 88) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z447,Z4729,Z447,Z447⟩,⟨(R u96 (R Z1653 u88 88) 96),(R Z5729 u109 109),(R u96 (R Z1653 u88 88) 96),(R u96 (R Z1653 u88 88) 96)⟩,⟨Z2498,(R (R Z6669 u64 64) u128 128),Z2498,Z2498⟩,Z3317⟩,⟨⟨Z669,(R (R Z4876 u78 78) u109 109),Z669,Z669⟩,⟨(R u53 Z1891 53),Z5815,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2705,(R Z7005 u46 46),Z2705,Z2705⟩,Z3635⟩,⟨⟨(R u68 Z1016 68),(R Z5395 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2056,(R Z6016 u46 46),Z2056,Z2056⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4557 u106 106) u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1436,Z5584,Z1436,Z1436⟩,⟨Z2276,Z6358,Z2276,Z2276⟩,⟨Z3052,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4815 u78 78),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1734,(R Z5759 u106 106),Z1734,Z1734⟩,⟨Z2560,Z6737,Z2560,Z2560⟩,Z3412⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4892 u78 78),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1961,(R Z5831 u109 109),Z1961,Z1961⟩,⟨(R u53 Z2726 53),(R (R Z7067 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3696⟩,⟨⟨(R (R u87 (R Z1178 u85 85) 87) u88 88),Z5415,(R (R u87 (R Z1178 u85 85) 87) u88 88),(R (R u87 (R Z1178 u85 85) 87) u88 88)⟩,⟨Z2080,Z6094,Z2080,Z2080⟩,⟨(R (R Z2909 u88 88) u128 128),(R Z7359 u47 47),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4016 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1296,Z5540,Z1296,Z1296⟩,⟨Z2191,Z6174,Z2191,Z2191⟩,⟨(R u121 Z2937 121),(R (R Z7452 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4628 u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1506,Z5677,Z1506,Z1506⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R (R Z6492 u64 64) u88 88) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4847 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1816,(R Z5781 u106 106),Z1816,Z1816⟩,⟨Z2635,(R (R Z6878 u46 46) u47 47),Z2635,Z2635⟩,Z3547⟩,⟨⟨Z879,Z5357,Z879,Z879⟩,⟨Z2008,Z5855,Z2008,Z2008⟩,⟨(R u53 Z2755 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4302,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1330,Z5556,Z1330,Z1330⟩,⟨Z2226,Z6236,Z2226,Z2226⟩,⟨(R u57 Z2953 57),(R (R Z7596 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4683,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u27 (R u15 Z1565 15) 27),(R (R Z5709 u106 106) u109 109),(R u27 (R u15 Z1565 15) 27),(R u27 (R u15 Z1565 15) 27)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z6600 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3211⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z4864 u78 78) u106 106),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u68 Z1854 68),Z5798,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2671,(R Z6928 u46 46),Z2671,Z2671⟩,Z3591⟩,⟨⟨(R u4 Z980 4),(R Z5382 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2029,Z5872,Z2029,Z2029⟩,⟨(R u53 Z2807 53),Z7260,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4418,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u27 Z1364 27),Z5572,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2255,Z6310,Z2255,Z2255⟩,⟨(R u57 Z3010 57),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z461,(R Z4788 u78 78),Z461,Z461⟩,⟨(R (R u96 (R Z1657 u88 88) 96) u128 128),Z5736,(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R u96 (R Z1657 u88 88) 96) u128 128)⟩,⟨(R Z2504 u128 128),(R Z6678 u47 47),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3337⟩,⟨⟨(R Z677 u46 46),(R (R Z4880 u78 78) u109 109),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u117 Z1909 117),(R Z5819 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2710,(R (R Z7021 u64 64) u128 128),Z2710,Z2710⟩,Z3644⟩,⟨⟨(R u86 Z1121 86),Z5401,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2064,Z6034,Z2064,Z2064⟩,⟨Z2859,(R Z7303 u46 46),Z2859,Z2859⟩,Z3835⟩⟩,⟨⟨⟨Z228,(R Z4567 u106 106),Z228,Z228⟩,⟨Z1447,Z5654,Z1447,Z1447⟩,⟨(R Z2289 u106 106),(R Z6402 u88 88),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3073 u64 64),(R (R Z7790 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z546,(R Z4819 u78 78),Z546,Z546⟩,⟨(R Z1760 u106 106),(R (R Z5763 u106 106) u109 109),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2581,(R Z6760 u46 46),Z2581,Z2581⟩,Z3418⟩,⟨⟨(R u15 Z760 15),(R Z4896 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1965,(R Z5835 u109 109),Z1965,Z1965⟩,⟨(R u53 Z2731 53),(R Z7079 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3712⟩,⟨⟨(R (R Z1208 u22 22) u32 32),(R Z5522 u106 106),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u57 Z2086 57),Z6110,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2917 57),(R Z7367 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4035 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1305,(R Z5544 u106 106),Z1305,Z1305⟩,⟨(R Z2212 u47 47),Z6192,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2941 121),(R (R Z7482 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4641 u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1521 u22 22) u32 32),(R Z5684 u109 109),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨Z2433,Z6514,Z2433,Z2433⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z592 68),(R (R Z4851 u78 78) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1825 4),(R Z5785 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2646,(R (R Z6883 u64 64) u128 128),Z2646,Z2646⟩,Z3564⟩,⟨⟨(R u86 Z903 86),(R Z5365 u109 109),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2012,Z5860,Z2012,Z2012⟩,⟨(R u53 Z2761 53),Z7173,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4309,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1339,(R Z5560 u109 109),Z1339,Z1339⟩,⟨Z2234,Z6252,Z2234,Z2234⟩,⟨(R u121 Z2973 121),(R (R (R Z7659 u64 64) u88 88) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4692,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u87 Z1581 87) 96),(R Z5715 u106 106),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2482,(R Z6638 u46 46),Z2482,Z2482⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z654,(R (R Z4868 u78 78) u109 109),Z654,Z654⟩,⟨(R u68 Z1862 68),Z5807,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2689,(R Z6942 u46 46),Z2689,Z2689⟩,Z3596⟩,⟨⟨(R u4 Z987 4),Z5387,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2038,Z5970,Z2038,Z2038⟩,⟨(R u53 Z2818 53),(R (R Z7264 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3793⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4484 u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u27 Z1398 27),Z5576,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2261,(R Z6338 u47 47),Z2261,Z2261⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7750 u46 46),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4792 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u1 Z1668 1),Z5748,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6690 u46 46) u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3353⟩,⟨⟨(R u15 Z710 15),(R Z4884 u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1937,(R Z5823 u109 109),Z1937,Z1937⟩,⟨Z2716,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2716,Z2716⟩,Z3675⟩,⟨⟨(R (R u86 (R Z1125 u85 85) 86) u88 88),Z5405,(R (R u86 (R Z1125 u85 85) 86) u88 88),(R (R u86 (R Z1125 u85 85) 86) u88 88)⟩,⟨Z2070,Z6042,Z2070,Z2070⟩,⟨(R Z2880 u64 64),(R (R Z7339 u46 46) u88 88),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3841⟩⟩,⟨⟨⟨(R Z251 u22 22),(R Z4579 u106 106),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1471,(R Z5665 u106 106),Z1471,Z1471⟩,⟨Z2293,(R Z6440 u47 47),Z2293,Z2293⟩,⟨(R Z3078 u64 64),(R (R Z7796 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4823 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1764 u106 106),(R (R Z5767 u106 106) u109 109),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2599,(R (R Z6778 u64 64) u128 128),Z2599,Z2599⟩,Z3458⟩,⟨⟨Z773,(R Z4900 u78 78),Z773,Z773⟩,⟨Z1969,Z5839,Z1969,Z1969⟩,⟨(R u117 Z2737 117),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3718⟩,⟨⟨(R u57 (R u27 Z1248 27) 57),Z5527,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u57 Z2102 57),Z6130,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2922 57),(R (R Z7382 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31471 ok31471)
