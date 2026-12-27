import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s34421 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195187) (lf 990895282449776666) (lf 90117)) (node (lf 53328528777241) (lf 1008923973335646294) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200551866527) (lf 688180) (lf 140200551866527) (lf 140200551866527)) (node (lf 128108608413863) (lf 1022420480512458788) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1006739467) (lf 3457383) (lf 990899681972748336) (lf 1006739467)) (node (lf 11342766245) (lf 139646432870428) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 13825114190) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 7231790286609372577804) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879587985) (lf 10603446277) (lf 11879587985) (lf 11879587985)) (node (lf 105015240155303) (lf 7600842271570151194654) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901350691461298454544) (lf 9372081008709192351820) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007219) (lf 5903651735997144842254) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 14362001413) (lf 1269787) (lf 1269787)) (node (lf 12819161239) (lf 9372080983420424912926) (lf 12819161239) (lf 12819161239)) (node (lf 14832722075) (lf 1022420478901846028) (lf 14832722075) (lf 14832722075)) (node (lf 17114710206) (lf 990882087907393556) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 1204359) (lf 3277119) (lf 990895282852429856) (lf 1204359)) (node (lf 2617548835) (lf 1117015860944044039) (lf 2617548835) (lf 2617548835)) (node (lf 46734412161093) (lf 136347495596084) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642313) (lf 101161714188344) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42333143932939) (lf 3375481) (lf 7231979464182001549372) (lf 42333143932939)) (node (lf 3959775243) (lf 927853678659469340) (lf 3959775243) (lf 3959775243)) (node (lf 1663115) (lf 17046683732) (lf 1663115) (lf 1663115)) (node (lf 7584211047) (lf 6051252709085342334988) (lf 7584211047) (lf 7584211047))) (node (node (lf 7748434236364146507923) (lf 1144001175697211422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695688721) (lf 1134993975837884446) (lf 62125695688721) (lf 62125695688721)) (node (lf 12544182333624451366932) (lf 9372026966613175435342) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16980582645) (lf 8560027918612425900046) (lf 16980582645) (lf 16980582645))) (node (node (lf 15944730714125) (lf 16107044871) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 139649520484396) (lf 1531963) (lf 1531963)) (node (lf 6510207007) (lf 124809334865934) (lf 6510207007) (lf 6510207007)) (node (lf 3244301) (lf 990899680093700116) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1613957) (lf 3457359) (lf 6936768495413189017636) (lf 1613957)) (node (lf 95119098552483) (lf 783713199668314140) (lf 95119098552483) (lf 95119098552483)) (node (lf 98530627489893313900199942) (lf 117660227125306) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150666052579048063176) (lf 1022425980218163268) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 43433863667727) (lf 3408255) (lf 118760007204926) (lf 43433863667727)) (node (lf 33538124849165) (lf 123151745450012) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062970472097464516) (lf 136354743648356) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040911023) (lf 101164465455116) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777027746147745798) (lf 425991) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1080961229026328720) (lf 139648580960286) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118761685926086) (lf 1144050653250650196) (lf 118761685926086) (lf 118761685926086)) (node (lf 136905641238713) (lf 891790796914212878) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 34636831121431) (lf 1026932874152804428) (lf 34636831121431) (lf 34636831121431)) (node (lf 855787295844155546) (lf 113261375242286) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101296856) (lf 1022405086409916438) (lf 15101296856) (lf 15101296856)) (node (lf 3227927) (lf 6936696430122569564182) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1187975) (lf 3227993) (lf 96768163708966) (lf 1187975)) (node (lf 11745419427) (lf 918828887084204060) (lf 11745419427) (lf 11745419427)) (node (lf 1646665) (lf 8412679170193105797178) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 14496325720) (lf 1941707) (lf 1941707))) (node (node (lf 1187857) (lf 1105948) (lf 1044953867785797712) (lf 1187857)) (node (lf 6936768500368374268044) (lf 1144039658134208540) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 113813011087502) (lf 1008918473160163404) (lf 113813011087502) (lf 113813011087502)) (node (lf 132507124957360) (lf 14765096972) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 2214797333) (lf 918836587491065914) (lf 2214797333) (lf 2214797333)) (node (lf 33538930286613) (lf 1080950779504394270) (lf 33538930286613) (lf 33538930286613)) (node (lf 103972048137830297449857048) (lf 9372063005305799114848) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 14020088513050675347516) (lf 693635711844433940) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88521357615247) (lf 1135020364721520718) (lf 88521357615247) (lf 88521357615247)) (node (lf 138551150198956) (lf 1144009971320127534) (lf 138551150198956) (lf 138551150198956)) (node (lf 134705812644037) (lf 15234973722) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227941) (lf 118757322850326) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155655) (lf 3178809) (lf 10335420442) (lf 155655)) (node (lf 10625756950164884652056) (lf 1035945571099918422) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 140200551768223) (lf 16107044916) (lf 140200551768223) (lf 140200551768223)) (node (lf 1044962122311188646) (lf 1044959919126413348) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1812062219) (lf 3285391) (lf 11811815472) (lf 1812062219)) (node (lf 11879653541) (lf 1144016568389681180) (lf 11879653541) (lf 11879653541)) (node (lf 5167996995) (lf 126457662455886) (lf 5167996995) (lf 5167996995)) (node (lf 16175177957) (lf 81373255860236) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812111379) (lf 927828393583034398) (lf 1812111379) (lf 1812111379)) (node (lf 131404458762415) (lf 8412499010814847860766) (lf 131404458762415) (lf 131404458762415)) (node (lf 5704933443) (lf 1144027563506171982) (lf 5704933443) (lf 5704933443)) (node (lf 134155586912434) (lf 84671925010446) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 10404224881745549475850) (lf 15033171973) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 104465954029718) (lf 1135001672419278892) (lf 104465954029718) (lf 104465954029718)) (node (lf 14765605018) (lf 124809334849548) (lf 14765605018) (lf 14765605018)) (node (lf 3416479) (lf 6936768486617095995412) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 3195205) (lf 7969849211738563002400) (lf 1335443)) (node (lf 11208532131) (lf 1117018060839911524) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 1117018059967332404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803303) (lf 1022424880169648188) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81000833945388945089052676) (lf 3473785) (lf 107764756545596) (lf 81000833945388945089052676)) (node (lf 11611234443) (lf 1026932871938015260) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 131955757547606) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735143) (lf 720652911562194956) (lf 8523735143) (lf 8523735143))) (node (node (lf 46732801187861) (lf 918828890909671468) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124826914795094032) (lf 837756397747126302) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12544308436063486509076) (lf 1117010363385823316) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8523817079) (lf 91268994875406) (lf 8523817079) (lf 8523817079))) (node (node (lf 33537319477269) (lf 16644104312) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178124558541550665754) (lf 927836086876094508) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523538463) (lf 1022405086275698708) (lf 8523538463) (lf 8523538463)) (node (lf 3211535) (lf 990900779605344276) (lf 3211535) (lf 3211535)))) (node (node (node (lf 581639) (lf 3260753) (lf 96768029491236) (lf 581639)) (node (lf 8412490009117514285188) (lf 918821190502694940) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118211393167559) (lf 136351925076026) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150666052579047833768) (lf 15235317828) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 81605370723245044590043142) (lf 86870344318983) (lf 8560181070686570725444) (lf 81605370723245044590043142)) (node (lf 97318390292645) (lf 1026938369496236060) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 139653412798566) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9372026984762097385646) (lf 103363488743436) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10671562903) (lf 8926167092) (lf 10671562903) (lf 10671562903)) (node (lf 3959857203) (lf 8855355976573503766558) (lf 3959857203) (lf 3959857203)) (node (lf 118211594469526) (lf 9371954913417183887446) (lf 118211594469526) (lf 118211594469526)) (node (lf 136905574121656) (lf 9530114062) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 4228128799) (lf 113258623828046) (lf 4228128799) (lf 4228128799)) (node (lf 33539064504365) (lf 126455514972206) (lf 33539064504365) (lf 33539064504365)) (node (lf 1859683) (lf 124804636737558) (lf 1859683) (lf 1859683)) (node (lf 3162395) (lf 8560009908611962896406) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1187973) (lf 3277151) (lf 104464745218086) (lf 1187973)) (node (lf 8486285992611741450374) (lf 963865983540641820) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 9371972912422530613306) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 5460875833932270125068) (lf 1958059) (lf 1958059))) (node (node (lf 5435957263) (lf 117653515763717) (lf 14765719640) (lf 5435957263)) (node (lf 8707709974640019669132) (lf 1117024657037197340) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071970524325265550) (lf 9298122895628379537484) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958547) (lf 5903624714399380570126) (lf 958547) (lf 958547))) (node (node (lf 5972959257) (lf 1008908580038639674) (lf 5972959257) (lf 5972959257)) (node (lf 93091568025198314593337364) (lf 8855401012569777553438) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136903762043081) (lf 9298276031209849946212) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104127525053) (lf 6493974571253223391252) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 105014166282383) (lf 117656670355540) (lf 105014166282383) (lf 105014166282383)) (node (lf 16912982188) (lf 8855446057362144362542) (lf 16912982188) (lf 16912982188)) (node (lf 9003074085041039229124) (lf 1022418281220735008) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227943) (lf 6936696432321592819738) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548875) (lf 3309881) (lf 7010501426313609642016) (lf 548875)) (node (lf 123705863954577) (lf 1117010364392734806) (lf 123705863954577) (lf 123705863954577)) (node (lf 13356277955) (lf 1080976068271767604) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 124805710479398) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13624254603) (lf 3457393) (lf 127555160834096) (lf 13624254603)) (node (lf 15637815465) (lf 14362001436) (lf 15637815465) (lf 15637815465)) (node (lf 13893214411) (lf 139651802185806) (lf 13893214411) (lf 13893214411)) (node (lf 16980484325) (lf 675616915288408076) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403094675) (lf 963857190736281630) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 9297942726354516951070) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 9298122896727891165262) (lf 14430134419) (lf 14430134419)) (node (lf 8121131093) (lf 6936696425724523053070) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671579275) (lf 15301640197) (lf 10671579275) (lf 10671579275)) (node (lf 66524279119897) (lf 113261241024556) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980386013) (lf 1022399588314824718) (lf 16980386013) (lf 16980386013)) (node (lf 3178761) (lf 846758099175309332) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3342661) (lf 107762877497376) (lf 1089541)) (node (lf 12013887651) (lf 1117019160351539302) (lf 12013887651) (lf 12013887651)) (node (lf 918844288368394372) (lf 1144040757645852724) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136904835915945) (lf 124809335242812) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 112711552835723) (lf 3391869) (lf 12617121852) (lf 112711552835723)) (node (lf 12550758563) (lf 113255335444508) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531386380) (lf 125359358771296) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735087) (lf 7010501415318493364236) (lf 8523735087) (lf 8523735087))) (node (node (lf 83418980840616371656237060) (lf 1116987274514333740) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 132503030849709) (lf 10603888670) (lf 132503030849709) (lf 132503030849709)) (node (lf 5973401623) (lf 1117018059967332436) (lf 5973401623) (lf 5973401623)) (node (lf 8523800663) (lf 6936804512115580141582) (lf 8523800663) (lf 8523800663))) (node (node (lf 10478020865789331144716) (lf 17046741118) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 105016045559979) (lf 927837185984856110) (lf 105016045559979) (lf 105016045559979)) (node (lf 12913288357932064948254) (lf 1022421578950361108) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 3326223) (lf 127553281785876) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1630343) (lf 3424597) (lf 104464611000356) (lf 1630343)) (node (lf 56628003282983) (lf 1008893184392282140) (lf 56628003282983) (lf 56628003282983)) (node (lf 127007486173379) (lf 7896125300132025040954) (lf 127007486173379) (lf 127007486173379)) (node (lf 892971) (lf 124809065988176) (lf 892971) (lf 892971))) (node (node (lf 113810124955787) (lf 117656670355463) (lf 8560262135479863541828) (lf 113810124955787)) (node (lf 103915728511141) (lf 1135024762163740700) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523106831) (lf 138555109113976) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992432) (lf 104463000387596) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14429642899) (lf 125353251864628) (lf 14429642899) (lf 14429642899)) (node (lf 1532083) (lf 7896134291938117009438) (lf 1532083) (lf 1532083)) (node (lf 48934106603545) (lf 9372026971011221946454) (lf 48934106603545) (lf 48934106603545)) (node (lf 1024123) (lf 5903633724897170210836) (lf 1024123) (lf 1024123))) (node (node (lf 34636696870927) (lf 963883575726948359) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570860077) (lf 139649654702126) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892579) (lf 15234940950) (lf 1892579) (lf 1892579)) (node (lf 3522845) (lf 91269531746326) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1253521) (lf 3514795) (lf 127554489745446) (lf 1253521)) (node (lf 3825541159) (lf 426012) (lf 3825541159) (lf 3825541159)) (node (lf 5973352521) (lf 113263388508236) (lf 5973352521) (lf 5973352521)) (node (lf 1071986468854513834) (lf 6493893502061884063756) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 3288604689) (lf 125353251864604) (lf 3288604689) (lf 3288604689)) (node (lf 26941189349391) (lf 1144050653250650140) (lf 26941189349391) (lf 26941189349391)) (node (lf 62128917192783) (lf 9150611993433217990732) (lf 62128917192783) (lf 62128917192783)) (node (lf 974899) (lf 81373390077966) (lf 974899) (lf 974899))) (node (node (lf 12416393367) (lf 13690830853) (lf 12416393367) (lf 12416393367)) (node (lf 12416606375) (lf 8855446048566051340318) (lf 12416606375) (lf 12416606375)) (node (lf 1117015867454570696) (lf 9372063008604333998182) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104060407996) (lf 7231844334202947633172) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 105014031999119) (lf 123154362794068) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705567) (lf 12482723892) (lf 69823216705567) (lf 69823216705567)) (node (lf 9003074083391570215076) (lf 1022425977802244128) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457325) (lf 990879889286758426) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 792721500716531744) (lf 1204357)) (node (lf 123156108132496) (lf 1026943869403299936) (lf 123156108132496) (lf 123156108132496)) (node (lf 14161600707) (lf 1144027563506122804) (lf 14161600707) (lf 14161600707)) (node (lf 66527500754985) (lf 124806381568048) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11476885643) (lf 3473779) (lf 12348686392) (lf 11476885643)) (node (lf 3154485291) (lf 16107044892) (lf 3154485291) (lf 3154485291)) (node (lf 13893198019) (lf 15435874388) (lf 13893198019) (lf 13893198019)) (node (lf 16980484269) (lf 6936669403027247153164) (lf 16980484269) (lf 16980484269))) (node (node (lf 12013723795) (lf 1080950780913909790) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959233624260750) (lf 927828389891833886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369429) (lf 9371954909019137376334) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566517) (lf 87970459942926) (lf 8389566517) (lf 8389566517))) (node (node (lf 837756402512576650) (lf 15435874309) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11511308765289616048152) (lf 125355869110316) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510272591) (lf 1022425976594284558) (lf 6510272591) (lf 6510272591)) (node (lf 3293449) (lf 855765298430066708) (lf 3293449) (lf 3293449)))) (node (node (node (lf 565253) (lf 3342663) (lf 14765260832) (lf 565253)) (node (lf 55528894308389) (lf 1144046255673950320) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026932878649892996) (lf 1144050653250650164) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136904835899593) (lf 104460249071678) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7527046280383705464964) (lf 3506557) (lf 990899682912272446) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 1035941170838618140) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849485) (lf 138553498501216) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194319) (lf 7010555458514021908492) (lf 16175194319) (lf 16175194319))) (node (node (lf 10201768068) (lf 1008901982968873006) (lf 10201768068) (lf 10201768068)) (node (lf 132503030833297) (lf 126454441230366) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441748167) (lf 1135033558256894036) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496543863466164312) (lf 104463134605326) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 18144022454287) (lf 112159112200268) (lf 18144022454287) (lf 18144022454287)) (node (lf 105015911276699) (lf 102266258800686) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510223393) (lf 120956211978260) (lf 6510223393) (lf 6510223393)) (node (lf 3277077) (lf 990876590483390486) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598033) (lf 3359063) (lf 14765293604) (lf 598033)) (node (lf 11342766243) (lf 1134993975837704220) (lf 11342766243) (lf 11342766243)) (node (lf 8486430125394151096454) (lf 8412643141396086767674) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 614443) (lf 811088) (lf 614443) (lf 614443))) (node (node (lf 7600770206283894702214) (lf 3489890311) (lf 1044943972181082182) (lf 7600770206283894702214)) (node (lf 130304812916909) (lf 1080987063388209180) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364581849158054887438) (lf 8412643151291691417676) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507124990184) (lf 108861046964236) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1677910037) (lf 136348368306228) (lf 1677910037) (lf 1677910037)) (node (lf 12550824083) (lf 9150512888952648220702) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865689) (lf 8855464099248444571744) (lf 66526426865689) (lf 66526426865689)) (node (lf 1711436586065756268) (lf 82473304375316) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2080563215) (lf 1026933973664432206) (lf 2080563215) (lf 2080563215)) (node (lf 68723570810909) (lf 927837186387722286) (lf 68723570810909) (lf 68723570810909)) (node (lf 57731139018789) (lf 1022420479841370138) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277089) (lf 103364159832086) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1646745) (lf 3457381) (lf 7010609521500759752752) (lf 1646745)) (node (lf 7046766629) (lf 123151745187868) (lf 7046766629) (lf 7046766629)) (node (lf 14564270279) (lf 126457528238156) (lf 14564270279) (lf 14564270279)) (node (lf 7584194637) (lf 5903624713299868942348) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715087) (lf 139646903238684) (lf 10805715087) (lf 10805715087)) (node (lf 25841409253391) (lf 774706002963824670) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843418129) (lf 9150621000632472748108) (lf 62127843418129) (lf 62127843418129)) (node (lf 679987) (lf 6936651389728249266190) (lf 679987) (lf 679987))) (node (node (lf 14563877013) (lf 13825531982) (lf 14563877013) (lf 14563877013)) (node (lf 12416508055) (lf 9371981904228622581790) (lf 12416508055) (lf 12416508055)) (node (lf 9150593986187843141784) (lf 1022398488668962828) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 14093884496544902529086) (lf 87970862596116) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 855771900802154638) (lf 136347495596039) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819325087) (lf 1080966172666970164) (lf 12819325087) (lf 12819325087)) (node (lf 108203214782563847118798886) (lf 1044959918857977888) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211569) (lf 91269800181786) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 155653) (lf 3375413) (lf 103364428267546) (lf 155653)) (node (lf 53328528777233) (lf 1026938371710943318) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819226783) (lf 14362001460) (lf 12819226783) (lf 12819226783)) (node (lf 131407143297191) (lf 90166597910564) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812045835) (lf 3359083) (lf 107763951239216) (lf 1812045835)) (node (lf 11879653543) (lf 12482723868) (lf 11879653543) (lf 11879653543)) (node (lf 1044953874296258756) (lf 117661569302606) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8389501005) (lf 666609716033650700) (lf 8389501005) (lf 8389501005))) (node (node (lf 792721505079378060) (lf 10604290078) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 97318524477583) (lf 783713202218582046) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901350691461164236816) (lf 963883575726997582) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1859795) (lf 7010456380421731205134) (lf 1859795) (lf 1859795))) (node (node (lf 32437673631771) (lf 14362386518) (lf 32437673631771) (lf 32437673631771)) (node (lf 104465954128038) (lf 95669054717996) (lf 104465954128038) (lf 104465954128038)) (node (lf 14161633435) (lf 1022421578413490188) (lf 14161633435) (lf 14161633435)) (node (lf 3162371) (lf 90169885884436) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3350935) (lf 103364830920736) (lf 1204363)) (node (lf 3422855203) (lf 1135030260326170720) (lf 3422855203) (lf 3422855203)) (node (lf 55531042054213) (lf 139646433132596) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642281) (lf 124806918438968) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42333143965709) (lf 3408249) (lf 8560145037491505184828) (lf 42333143965709)) (node (lf 11745468587) (lf 112155823800348) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 123159664394326) (lf 1679437) (lf 1679437)) (node (lf 8523751535) (lf 6493974566855176880140) (lf 8523751535) (lf 8523751535))) (node (node (lf 1220629) (lf 1144001175831429150) (lf 1220629) (lf 1220629)) (node (lf 62125695672361) (lf 1144001175226843166) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544308436063486623764) (lf 9372062995410194464846) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16712114405) (lf 90169483231246) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537051025429) (lf 16643981317) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638576115755) (lf 7600977387255553949740) (lf 34638576115755) (lf 34638576115755)) (node (lf 8523620383) (lf 1044959917650018318) (lf 8523620383) (lf 8523620383)) (node (lf 3260685) (lf 8560172037099036901396) (lf 3260685) (lf 3260685)))) (node (node (node (lf 122887) (lf 3178833) (lf 7231916400593078714404) (lf 122887)) (node (lf 125905692565667) (lf 86864908501020) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 123157785346106) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9150666052579048063144) (lf 124807723745348) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 81604190059559036492267526) (lf 3441023) (lf 14765506622) (lf 81604190059559036492267526)) (node (lf 90673421238059478307651620) (lf 126450682986524) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 990904631520952460) (lf 139653278580836) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718415) (lf 7010609501709550452748) (lf 17114718415) (lf 17114718415))) (node (node (lf 10256777031044749778950) (lf 1105972) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1080961229026295952) (lf 7600977379558972555294) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 118761685926038) (lf 1144052852273938516) (lf 118761685926038) (lf 118761685926038)) (node (lf 136905641107641) (lf 990900779202691086) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2214846487) (lf 1035940073407561804) (lf 2214846487) (lf 2214846487)) (node (lf 846779546229620890) (lf 11677630510) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709823844512) (lf 1022408384944848918) (lf 123709823844512) (lf 123709823844512)) (node (lf 3277079) (lf 720658409120333846) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1253511) (lf 3277145) (lf 8560118003799113007142) (lf 1253511)) (node (lf 127005338427555) (lf 1008900880973791260) (lf 127005338427555) (lf 127005338427555)) (node (lf 4899528773) (lf 8855401027962940342330) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 15235481688) (lf 1941675) (lf 1941675))) (node (node (lf 1140973581) (lf 112159112134684) (lf 14496235600) (lf 1140973581)) (node (lf 8707709976289488486564) (lf 1080990361923141660) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071970524325265550) (lf 1080976068271833164) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132506990739632) (lf 127552744914956) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 3825410069) (lf 927843786745823290) (lf 3825410069) (lf 3825410069)) (node (lf 31339638464533) (lf 1134993975838146590) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509769) (lf 9298194966416557129828) (lf 123709622509769) (lf 123709622509769)) (node (lf 1711436585663037500) (lf 990876590349172756) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 105014166282395) (lf 1144027563506122757) (lf 105014166282395) (lf 105014166282395)) (node (lf 16912982202) (lf 8412679163596036030510) (lf 16912982202) (lf 16912982202)) (node (lf 134705812644005) (lf 1022407286104293408) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260709) (lf 14765178902) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548871) (lf 3211577) (lf 118757591285786) (lf 548871)) (node (lf 10625756950164884619280) (lf 1080981567239487574) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1144019321196232862) (lf 16643981364) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1071983720075411622) (lf 15235055652) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 9597722763) (lf 3375473) (lf 118759067680816) (lf 9597722763)) (node (lf 12416524453) (lf 13690830876) (lf 12416524453) (lf 12416524453)) (node (lf 5167996939) (lf 131955220676686) (lf 5167996939) (lf 5167996939)) (node (lf 16980517101) (lf 5682272791614206427148) (lf 16980517101) (lf 16980517101))) (node (node (lf 3422724115) (lf 927828393717252126) (lf 3422724115) (lf 3422724115)) (node (lf 131403519221903) (lf 8486285987109820284958) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704933395) (lf 8265105228598277226574) (lf 5704933395) (lf 5704933395)) (node (lf 2007157) (lf 6051252710184853962766) (lf 2007157) (lf 2007157))) (node (node (lf 102815008776339) (lf 15033475168) (lf 102815008776339) (lf 102815008776339)) (node (lf 104465551376534) (lf 1144008871808237612) (lf 104465551376534) (lf 104465551376534)) (node (lf 120960373571738) (lf 1044959917515800588) (lf 120960373571738) (lf 120960373571738)) (node (lf 3449251) (lf 7010555462912068419604) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 3227973) (lf 990896382364074016) (lf 1597587)) (node (lf 11476967587) (lf 1144039658604183652) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115943860034904068) (lf 1144039658134208564) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 132506789404873) (lf 1022425979681292348) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 891816085681651772) (lf 81000834017446539126980612)) (node (lf 11745452195) (lf 1080976068271767580) (lf 11745452195) (lf 11745452195)) (node (lf 44535388872717) (lf 136353804124246) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927759) (lf 990879888347234316) (lf 7449927759) (lf 7449927759))) (node (node (lf 83417800140907063963435012) (lf 927836090164428844) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124826914660876304) (lf 8855274911780210950174) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1761367) (lf 1144031961552699476) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 792711605111881742) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537319477261) (lf 16912449541) (lf 33537319477261) (lf 33537319477261)) (node (lf 94905178124558541550600218) (lf 1080958476085788716) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8523472927) (lf 1022407285298987028) (lf 8523472927) (lf 8523472927)) (node (lf 3244303) (lf 9932767252) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1171591) (lf 3342673) (lf 101166076067876) (lf 1171591)) (node (lf 1026913085091496068) (lf 927828389891653660) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127007486189767) (lf 138550948364346) (lf 127007486189767) (lf 127007486189767)) (node (lf 9150666052578913616040) (lf 124807857963078) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 96216999387275) (lf 8925904903) (lf 972885277557784644) (lf 96216999387275)) (node (lf 103915728511147) (lf 1035945568885194780) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062970472097415308) (lf 136355548954736) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1974385) (lf 7231979437793722482700) (lf 1974385) (lf 1974385))) (node (node (lf 14429659287) (lf 5637570567) (lf 14429659287) (lf 14429659287)) (node (lf 3959840803) (lf 9298077834343338311710) (lf 3959840803) (lf 3959840803)) (node (lf 1777753) (lf 9150611998930776129622) (lf 1777753) (lf 1777753)) (node (lf 136905573990584) (lf 118756785979406) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 17044242358287) (lf 113258758045774) (lf 17044242358287) (lf 17044242358287)) (node (lf 33539064504349) (lf 131953073193006) (lf 33539064504349) (lf 33539064504349)) (node (lf 827491) (lf 1022435872735952918) (lf 827491) (lf 827491)) (node (lf 3195163) (lf 87970996813846) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1253509) (lf 3318163) (lf 8560172046994641551398) (lf 1253509)) (node (lf 1384489) (lf 1008901980485435420) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 9298239979323086733370) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 5534662810227242549260) (lf 1859787) (lf 1859787))) (node (node (lf 2214731789) (lf 117653515763719) (lf 127557845188696) (lf 2214731789)) (node (lf 8707709976289488437388) (lf 1135039055815114780) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412365) (lf 8412724216084984234060) (lf 53331750412365) (lf 53331750412365)) (node (lf 958515) (lf 6936642382528994508814) (lf 958515) (lf 958515))) (node (node (lf 5973155865) (lf 1026922978548154426) (lf 5973155865) (lf 5973155865)) (node (lf 93091568025196665124454420) (lf 9150548917749667250206) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136903762043033) (lf 9372081021903331885156) (lf 136903762043033) (lf 136903762043033)) (node (lf 139104597410012) (lf 6789122476433113088020) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 87421577519247) (lf 117656804573268) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564735) (lf 9371972905825460846638) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229092) (lf 1022420480244023328) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260711) (lf 7010483408616565243930) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 90170691190816) (lf 286739)) (node (lf 88521290481808) (lf 1135024762768031830) (lf 88521290481808) (lf 88521290481808)) (node (lf 13624713411) (lf 1144026463994478644) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642343) (lf 15235072038) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403045515) (lf 3482023) (lf 103366441533496) (lf 10403045515)) (node (lf 15637881001) (lf 15033171996) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 14362001492) (lf 13758980291) (lf 13758980291)) (node (lf 15906676941) (lf 7969669056758351577100) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 1008893186875850782) (lf 12013707411) (lf 12013707411)) (node (lf 8781442908838841073806) (lf 9371729702649489375262) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728707) (lf 9371909873022863589454) (lf 1728707) (lf 1728707)) (node (lf 8121131061) (lf 7010483402019495477262) (lf 8121131061) (lf 8121131061))) (node (node (lf 12550660251) (lf 15301910628) (lf 12550660251) (lf 12550660251)) (node (lf 1405154423310975000) (lf 11543412780) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 16980353229) (lf 1022405085873045518) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 990895282047123476) (lf 3211529) (lf 3211529)))) (node (node (node (lf 106501) (lf 3162439) (lf 108862389141536) (lf 106501)) (node (lf 8338730055520019054755) (lf 1144040758115811430) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 1117024657037197364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803301) (lf 1044959920737026108) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 112711552868493) (lf 3416479) (lf 118759872987196) (lf 112711552868493)) (node (lf 12550758539) (lf 963883575726948380) (lf 12550758539) (lf 12550758539)) (node (lf 12249124496039062568972) (lf 126458870415456) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449731119) (lf 90169349013516) (lf 7449731119) (lf 7449731119))) (node (node (lf 83572884127876) (lf 1144008872278605868) (lf 83572884127876) (lf 83572884127876)) (node (lf 132503030849705) (lf 117658348077086) (lf 132503030849705) (lf 132503030849705)) (node (lf 48934106488855) (lf 1144039658134208596) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 101164599672846) (lf 7986798679) (lf 7986798679))) (node (node (lf 10478020867438799912972) (lf 17046683655) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 105016045559963) (lf 1008901980485484590) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843297) (lf 81370504888340) (lf 1843297) (lf 1843297)) (node (lf 3178773) (lf 5903651740395191353366) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335877) (lf 3473749) (lf 107763145932836) (lf 335877)) (node (lf 10846892702916925472774) (lf 1035914782559158300) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 127008023044291) (lf 9371864826031473524794) (lf 127008023044291) (lf 127008023044291)) (node (lf 909411) (lf 14764761168) (lf 909411) (lf 909411))) (node (node (lf 113811198697611) (lf 136348368306183) (lf 14765555780) (lf 113811198697611)) (node (lf 97318390243469) (lf 1144031961552699420) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465167) (lf 139654620758136) (lf 5436465167) (lf 5436465167)) (node (lf 13577312605488510795824) (lf 7305793435686459179020) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14429708439) (lf 125351036878855) (lf 14429708439) (lf 14429708439)) (node (lf 1466531) (lf 8265069173412979130398) (lf 1466531) (lf 1466531)) (node (lf 66526963769431) (lf 9372062999808240975958) (lf 66526963769431) (lf 66526963769431)) (node (lf 1040507) (lf 6789077440436839301140) (lf 1040507) (lf 1040507))) (node (node (lf 2080595983) (lf 963883579015348302) (lf 2080595983) (lf 2080595983)) (node (lf 68723570860061) (lf 7600977388355065577518) (lf 68723570860061) (lf 68723570860061)) (node (lf 1859779) (lf 1022405086678351898) (lf 1859779) (lf 1859779)) (node (lf 3178785) (lf 96767089967126) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384593) (lf 3375461) (lf 6936804530807277813808) (lf 1384593)) (node (lf 7046766631) (lf 112155286732828) (lf 7046766631) (lf 7046766631)) (node (lf 7047094345) (lf 13690896460) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 639588118269378572) (lf 1941613) (lf 1941613))) (node (node (lf 5436088337) (lf 126452763508764) (lf 5436088337) (lf 5436088337)) (node (lf 34637904994343) (lf 1144052852273938460) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434513) (lf 9298185946023162839116) (lf 62127843434513) (lf 62127843434513)) (node (lf 1007667) (lf 5903633721598635327502) (lf 1007667) (lf 1007667))) (node (node (lf 14563877015) (lf 13691297868) (lf 14563877015) (lf 14563877015)) (node (lf 12416606359) (lf 9371954882630858309662) (lf 12416606359) (lf 12416606359)) (node (lf 1008925627905540248) (lf 9372081023002843512934) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1139544861982818492) (lf 720657309608706068) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 720663361889681550) (lf 125353251864660) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 69823216607263) (lf 927843783054671924) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892455) (lf 124805307826208) (lf 1892455) (lf 1892455)) (node (lf 3522861) (lf 8560009910810986151962) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 96767761055776) (lf 1335429)) (node (lf 1008894837821472912) (lf 1035951068523839584) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8338874188302428700867) (lf 123151745450036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642341) (lf 1022435874480783408) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624369291) (lf 3506547) (lf 118759604551736) (lf 13624369291)) (node (lf 3959791659) (lf 16643981340) (lf 3959791659) (lf 3959791659)) (node (lf 1695947) (lf 16107044948) (lf 1695947) (lf 1695947)) (node (lf 15906480301) (lf 693631313797922828) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161207443) (lf 1080950781048127518) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 86867056164894) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 9150611994532729618510) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564565) (lf 6125057700878335901710) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143888236565) (lf 15436128358) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622825) (lf 131952938975276) (lf 16711622825) (lf 16711622825)) (node (lf 8523620439) (lf 78071970005006) (lf 8523620439) (lf 8523620439)) (node (lf 3326217) (lf 990896381558767636) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1155205) (lf 3440973) (lf 127554087092256) (lf 1155205)) (node (lf 55528894341157) (lf 1144046255808168048) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 112162668904506) (lf 1630279) (lf 1630279)) (node (lf 136904835899561) (lf 124807321092158) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 918828891447050372) (lf 3539325) (lf 107764890763326) (lf 918828891447050372)) (node (lf 33538393350181) (lf 1080977167783411740) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306960629957) (lf 139653010145376) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194287) (lf 7231916387398939181068) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237015) (lf 1144009971790233646) (lf 1237015) (lf 1237015)) (node (lf 797232803100295312) (lf 131951999451166) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311441748119) (lf 1144040757645852756) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466164280) (lf 990899679691046926) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 34636831121435) (lf 963882479369502796) (lf 34636831121435) (lf 34636831121435)) (node (lf 105015911211163) (lf 7896044228741662457902) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287299617) (lf 124809334915092) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293461) (lf 8559982887014198624278) (lf 3293461) (lf 3293461)))) (node (node (node (lf 598057) (lf 3424599) (lf 127554355527716) (lf 598057)) (node (lf 127004935774371) (lf 1144001175226662940) (lf 127004935774371) (lf 127004935774371)) (node (lf 8486466154191170060422) (lf 963872580610719802) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 1859664) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7600842263877932630150) (lf 102263507337244) (lf 13288210502) (lf 7600842263877932630150)) (node (lf 103915460010125) (lf 1035953265466703900) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813078204559) (lf 9150512914241415659596) (lf 113813078204559) (lf 113813078204559)) (node (lf 1085498367919587504) (lf 9395896332) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214797335) (lf 136347495333895) (lf 2214797335) (lf 2214797335)) (node (lf 31339638579237) (lf 9298086841542593069086) (lf 31339638579237) (lf 31339638579237)) (node (lf 103971162662587912732344344) (lf 8855473106447699329120) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14020088513050675347516) (lf 5903651739295679725588) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4228112407) (lf 1035941172919189582) (lf 4228112407) (lf 4228112407)) (node (lf 68723570745373) (lf 8265069182209072152622) (lf 68723570745373) (lf 68723570745373)) (node (lf 107598678076773038304280644) (lf 124804905173018) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326241) (lf 104463671476246) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1646761) (lf 3506533) (lf 103365904662576) (lf 1646761)) (node (lf 3825606697) (lf 125351036878876) (lf 3825606697) (lf 3825606697)) (node (lf 15638012103) (lf 131955086458956) (lf 15638012103) (lf 15638012103)) (node (lf 7584194605) (lf 6051198665889813790732) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456911) (lf 774706006252159006) (lf 11879456911) (lf 11879456911)) (node (lf 34637770711055) (lf 783713200071098398) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192777) (lf 9371981929517390020684) (lf 62128917192777) (lf 62128917192777)) (node (lf 111830139851395718072385586) (lf 7305586271203111387150) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416458905) (lf 688133) (lf 12416458905) (lf 12416458905)) (node (lf 12819259559) (lf 9298239963929923944478) (lf 12819259559) (lf 12819259559)) (node (lf 1117015867454455960) (lf 1022401787203895308) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2089198) (lf 6493992585651732906004) (lf 2089198) (lf 2089198))) (node (node (lf 855771350710796430) (lf 139646903238740) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325179) (lf 1144016568389681204) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563297027211302) (lf 15235022880) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244337) (lf 7010555466210603302938) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 548869) (lf 3424565) (lf 104463939911706) (lf 548869)) (node (lf 10625473221738958618640) (lf 1026938371845161046) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 17114325167) (lf 15033172020) (lf 17114325167) (lf 17114325167)) (node (lf 1071984270166999238) (lf 124805576261668) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 2885787659) (lf 3457387) (lf 8560181059691454447664) (lf 2885787659)) (node (lf 12416524455) (lf 1008908577555300380) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 123159127523406) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 990873291277369356) (lf 8389500973) (lf 8389500973))) (node (node (lf 1204243) (lf 10603446279) (lf 1204243) (lf 1204243)) (node (lf 131403519221927) (lf 7895990176750040891422) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728595) (lf 1008919572671791182) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 693632413309550606) (lf 1859763) (lf 1859763))) (node (node (lf 85231410240267290920763402) (lf 14362001415) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104465954128022) (lf 7527055302971760164908) (lf 104465954128022) (lf 104465954128022)) (node (lf 14765670602) (lf 1022425976460066828) (lf 14765670602) (lf 14765670602)) (node (lf 3195139) (lf 91269397528596) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3547567) (lf 7231979448788838760480) (lf 1335435)) (node (lf 2886000675) (lf 1144037459580928096) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 1035953265466703924) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789404901) (lf 1044959920468590648) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 42334217805837) (lf 3424633) (lf 104466221613116) (lf 42334217805837)) (node (lf 11611234467) (lf 963882476215304220) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921925) (lf 125358687682646) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211023) (lf 6936696424625011425292) (lf 7584211023) (lf 7584211023))) (node (node (lf 29139004497941) (lf 11543085061) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215841098488869093392) (lf 102265185058846) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974708232082422267924) (lf 1008923970718318676) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980549861) (lf 7305658328797149446158) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537051025421) (lf 16644087928) (lf 33537051025421) (lf 33537051025421)) (node (lf 34638576115739) (lf 8855355984270085161004) (lf 34638576115739) (lf 34638576115739)) (node (lf 8523538511) (lf 15234875406) (lf 8523538511) (lf 8523538511)) (node (lf 3326221) (lf 107762072190996) (lf 3326221) (lf 3326221)))) (node (node (node (lf 188423) (lf 3211601) (lf 792723699739787300) (lf 188423)) (node (lf 125905692598437) (lf 837756396002066460) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 126456320278586) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8855486620552901755048) (lf 1044959921273897028) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 81605370651179753903570950) (lf 3473791) (lf 127556100358206) (lf 81605370651179753903570950)) (node (lf 90673421238059478307651596) (lf 131948912214044) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062962225558880396) (lf 131956831289446) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718383) (lf 846753701128798220) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256777031044682629126) (lf 112159112134708) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1080961228892078224) (lf 918821191039942686) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 972895731106496662) (lf 8412724221582542372950) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 136904835801273) (lf 108861181181966) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 34636831121423) (lf 1117004866700378188) (lf 34636831121423) (lf 34636831121423)) (node (lf 855786745484361882) (lf 117659421818926) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101296800) (lf 1022418280549646358) (lf 15101296800) (lf 15101296800)) (node (lf 3293463) (lf 7969714098252183502870) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1384583) (lf 3342681) (lf 101166210285606) (lf 1384583)) (node (lf 15503515811) (lf 1144008871808172060) (lf 15503515811) (lf 15503515811)) (node (lf 5436416071) (lf 9150548933142830039098) (lf 5436416071) (lf 5436416071)) (node (lf 1958115) (lf 1859804) (lf 1958115) (lf 1958115))) (node (node (lf 2214731791) (lf 113258623778844) (lf 1802320) (lf 2214731791)) (node (lf 8707655931444491223180) (lf 1117019159478976540) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130855776895118) (lf 1144026463994544204) (lf 130855776895118) (lf 130855776895118)) (node (lf 974965) (lf 5534689832924518449166) (lf 974965) (lf 974965))) (node (node (lf 5972893717) (lf 102263507550266) (lf 5972893717) (lf 5972893717)) (node (lf 33538661720085) (lf 1144001175227105310) (lf 33538661720085) (lf 33538661720085)) (node (lf 136904298930391) (lf 9371981942711529554020) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104664527037) (lf 8559982885914686996500) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88521357582479) (lf 1144027563976278094) (lf 88521357582479) (lf 88521357582479)) (node (lf 138551150198956) (lf 9371909855430677545006) (lf 138551150198956) (lf 138551150198956)) (node (lf 128108474179749) (lf 1022408385615937568) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162407) (lf 127553416003606) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3227961) (lf 14765211674) (lf 155659)) (node (lf 10625756950164750401552) (lf 1080981567373705302) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1597507) (lf 16912449588) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 1022413883576811558) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 3408241) (lf 1044956071641022512) (lf 10403029131)) (node (lf 15637749925) (lf 13825064988) (lf 15637749925) (lf 15637749925)) (node (lf 5302214723) (lf 136353267253326) (lf 5302214723) (lf 5302214723)) (node (lf 16175177933) (lf 5903633720499123699724) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812127763) (lf 86870344761374) (lf 1812127763) (lf 1812127763)) (node (lf 131403384938639) (lf 8855220868584682405918) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761491) (lf 8855401038958056620110) (lf 1761491) (lf 1761491)) (node (lf 8389599349) (lf 6493974567954688507918) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671579283) (lf 15033171975) (lf 10671579283) (lf 10671579283)) (node (lf 1515577) (lf 102266124582956) (lf 1515577) (lf 1515577)) (node (lf 14094516378) (lf 15234859020) (lf 14094516378) (lf 14094516378)) (node (lf 3514795) (lf 96766955749396) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 3260741) (lf 8560145022098342395936) (lf 1597603)) (node (lf 12013838499) (lf 1144039658738401380) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 1080990361923141684) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789404841) (lf 124807186874428) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 81000834017453136398098436) (lf 3219847) (lf 7969885255928744820796) (lf 81000834017453136398098436)) (node (lf 12550791339) (lf 1135019264605519900) (lf 12550791339) (lf 12550791339)) (node (lf 59928820162573) (lf 138552827412566) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927727) (lf 87970325725196) (lf 7449927727) (lf 7449927727))) (node (node (lf 83418980732527781374738436) (lf 963864887183458348) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318524526761) (lf 112160789856286) (lf 97318524526761) (lf 97318524526761)) (node (lf 48934106587207) (lf 1035951066443415636) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 8560081961807954444302) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537050976269) (lf 16912523388) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178115550791936065562) (lf 1144008871808499756) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1576312651909808158) (lf 1022418280415428628) (lf 1576312651909808158) (lf 1576312651909808158)) (node (lf 3260687) (lf 118757188632596) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1237127) (lf 3375445) (lf 7010609514903689986084) (lf 1237127)) (node (lf 1026915284316102788) (lf 86867055984668) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 127008023060679) (lf 139650460008506) (lf 127008023060679) (lf 127008023060679)) (node (lf 909421) (lf 1022435875957178438) (lf 909421) (lf 909421))) (node (node (lf 113809185431691) (lf 1089543) (lf 1044942872669454404) (lf 113809185431691)) (node (lf 103915460059301) (lf 1080981565829988380) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 138554572243056) (lf 1695823) (lf 1695823)) (node (lf 62129454063665) (lf 990896381021896716) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671546515) (lf 117656670355508) (lf 10671546515) (lf 10671546515)) (node (lf 3959840787) (lf 9371864810638310735902) (lf 3959840787) (lf 3959840787)) (node (lf 53332287348821) (lf 9298194958719975735382) (lf 53332287348821) (lf 53332287348821)) (node (lf 1121530463204868280) (lf 14765113358) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 34636696870935) (lf 963883575726948357) (lf 34636696870935) (lf 34636696870935)) (node (lf 68723570860085) (lf 136351119769646) (lf 68723570860085) (lf 68723570860085)) (node (lf 843875) (lf 124809334931478) (lf 843875) (lf 843875)) (node (lf 3277083) (lf 90170020102166) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1384581) (lf 3342687) (lf 11140726822) (lf 1384581)) (node (lf 2751782949) (lf 1035923578652311580) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 9372026955618059157562) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 5903597691702104670220) (lf 1859755) (lf 1859755))) (node (node (lf 3288473613) (lf 123154228576284) (lf 15571058792) (lf 3288473613)) (node (lf 1433647) (lf 1144046255204073500) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 8486529206778466173004) (lf 62127843434573) (lf 62127843434573)) (node (lf 974947) (lf 7010429358823966933006) (lf 974947) (lf 974947))) (node (node (lf 10268893333) (lf 1135009369605242938) (lf 10268893333) (lf 10268893333)) (node (lf 93091568025198314593222676) (lf 9298122870339612098590) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 136904298930377) (lf 9372026979807314968678) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104597409980) (lf 6936696429023057936404) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 105014032031895) (lf 123154228576340) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576082975) (lf 9372026949020989390894) (lf 34638576082975) (lf 34638576082975)) (node (lf 8707908163813707907236) (lf 1022421579755667488) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309863) (lf 7231844337501482516506) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 91270202834976) (lf 77978150488493595035746308)) (node (lf 1008894837821472912) (lf 1144031962022789206) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14161584323) (lf 1008919572671742004) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243913) (lf 1022418282294476848) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11476787339) (lf 3359091) (lf 104465953177656) (lf 11476787339)) (node (lf 8560118009301034123428) (lf 15301640220) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679563) (lf 15033172052) (lf 1679563) (lf 1679563)) (node (lf 15906676909) (lf 82472767504396) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 1026907585385365534) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651726) (lf 837756396002246686) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728659) (lf 8412724217184495861838) (lf 1728659) (lf 1728659)) (node (lf 8389566565) (lf 720654011073822734) (lf 8389566565) (lf 8389566565))) (node (node (lf 12550627475) (lf 15301640199) (lf 12550627475) (lf 12550627475)) (node (lf 11511308765289616048152) (lf 117659287601196) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 139103322218701) (lf 1022413881966198798) (lf 139103322218701) (lf 139103322218701)) (node (lf 3227913) (lf 103364025614356) (lf 3227913) (lf 3227913)))) (node (node (node (lf 172037) (lf 3227975) (lf 10738073632) (lf 172037)) (node (lf 1351717) (lf 1135039056419192944) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 1135039055815114804) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789388489) (lf 12617277500) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 774698310208405636) (lf 3441021) (lf 14765490236) (lf 774698310208405636)) (node (lf 1417261) (lf 1008919572671741980) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531337228) (lf 131956428636256) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175194343) (lf 91268860657676) (lf 16175194343) (lf 16175194343))) (node (node (lf 83572884127876) (lf 11678031918) (lf 83572884127876) (lf 83572884127876)) (node (lf 132503030849681) (lf 123155906297886) (lf 132503030849681) (lf 132503030849681)) (node (lf 5839052823) (lf 1080990361923141716) (lf 5839052823) (lf 5839052823)) (node (lf 2039929) (lf 846754800640425998) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 17046757502) (lf 1302559) (lf 1302559)) (node (lf 103916399648923) (lf 1035923578652360750) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510288977) (lf 124804502519828) (lf 6510288977) (lf 6510288977)) (node (lf 3195157) (lf 6493947550754970746902) (lf 3195157) (lf 3195157)))) (node (node (node (lf 204817) (lf 3490133) (lf 108862657576996) (lf 204817)) (node (lf 88859811084653856798556166) (lf 1080950779503951900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023109831) (lf 927843783457488954) (lf 127008023109831) (lf 127008023109831)) (node (lf 909355) (lf 15235514448) (lf 909355) (lf 909355))) (node (node (lf 113811198828687) (lf 86870344319004) (lf 127556503011396) (lf 113811198828687)) (node (lf 130304007577765) (lf 1026943867054456860) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302214727) (lf 139654889193596) (lf 5302214727) (lf 5302214727)) (node (lf 132507192074417) (lf 8560172032700990390284) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7895918115861830975622) (lf 126452763508788) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466515) (lf 8486430102297896402974) (lf 1466515) (lf 1466515)) (node (lf 66526426882073) (lf 9372081014206750490710) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007675) (lf 6936651393026784149524) (lf 1007675) (lf 1007675))) (node (node (lf 4228112411) (lf 1008919575154917454) (lf 4228112411) (lf 4228112411)) (node (lf 33538661785629) (lf 8265060175009817395246) (lf 33538661785629) (lf 33538661785629)) (node (lf 1859747) (lf 1022407285701640218) (lf 1859747) (lf 1859747)) (node (lf 3211553) (lf 101165136543766) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646737) (lf 3391845) (lf 8560118009296671146032) (lf 1646737)) (node (lf 3288670245) (lf 5637570588) (lf 3288670245) (lf 3288670245)) (node (lf 7047159881) (lf 117661435084876) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 78074720927756) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436219409) (lf 131950321729564) (lf 5436219409) (lf 5436219409)) (node (lf 26941189316623) (lf 94568603549726) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418185) (lf 9371972922318135263308) (lf 62127843418185) (lf 62127843418185)) (node (lf 811091) (lf 6124994650483552600078) (lf 811091) (lf 811091))) (node (node (lf 10805780629) (lf 13825064965) (lf 10805780629) (lf 10805780629)) (node (lf 12819308711) (lf 8855464062964560855070) (lf 12819308711) (lf 12819308711)) (node (lf 1117015867454570648) (lf 9372081028500401651824) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2089087) (lf 990879888884105236) (lf 2089087) (lf 2089087))) (node (node (lf 855771900802187414) (lf 126452763508820) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1432179320012783646) (lf 963872580610506804) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 57731273252903) (lf 1022435873407041568) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457327) (lf 87971265249306) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 101165807632416) (lf 1597573)) (node (lf 123156108083344) (lf 1080987064797626464) (lf 123156108083344) (lf 123156108083344)) (node (lf 1613893) (lf 125351037141044) (lf 1613893) (lf 1613893)) (node (lf 62129454227529) (lf 15235153968) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7453250302387237781643) (lf 3539315) (lf 14765457464) (lf 7453250302387237781643)) (node (lf 3959808043) (lf 16912449564) (lf 3959808043) (lf 3959808043)) (node (lf 13893197963) (lf 16643981396) (lf 13893197963) (lf 13893197963)) (node (lf 9298240007367613317292) (lf 990876589812301836) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013756563) (lf 1116979577932939294) (lf 12013756563) (lf 12013756563)) (node (lf 62125695688749) (lf 1008893184392462366) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327403610133) (lf 9371972923417646891086) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852564533) (lf 6936714440123032567822) (lf 7852564533) (lf 7852564533))) (node (node (lf 18143888236557) (lf 16107044869) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622809) (lf 136350985551916) (lf 16711622809) (lf 16711622809)) (node (lf 6510272543) (lf 124804099866638) (lf 6510272543) (lf 6510272543)) (node (lf 3178765) (lf 8560145015501272629268) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1220741) (lf 3457357) (lf 91270471270436) (lf 1220741)) (node (lf 88253503491431971867082756) (lf 1144050653720461432) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687899719) (lf 113262180548666) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803273) (lf 1044959920871243838) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 918828891648401540) (lf 3359103) (lf 972881979022901310) (lf 918828891648401540)) (node (lf 26941055082509) (lf 1144027563506122780) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 126459138850916) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718439) (lf 792710505600253964) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256524826167014998022) (lf 425989) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1080961229026328744) (lf 136350046027806) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 119311441649815) (lf 1117024657037197396) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466033208) (lf 8560172033800502018062) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214846491) (lf 1008918475643289676) (lf 2214846491) (lf 2214846491)) (node (lf 855787295844221098) (lf 8855274920576303972398) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1585320401054597152) (lf 1044959918052671508) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162391) (lf 84672461881366) (lf 3162391) (lf 3162391)))) (node (node (node (lf 79791760605869320014184452) (lf 3178841) (lf 6789194543922755797030) (lf 79791760605869320014184452)) (node (lf 127005338443943) (lf 837764092583575580) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466157489772093574) (lf 1116994970223018042) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958125) (lf 124809335472216) (lf 1958125) (lf 1958125))) (node (node (lf 7600842271574581174406) (lf 229381) (lf 1044956073117417542) (lf 7600842271574581174406)) (node (lf 130304812884133) (lf 1080989262411497500) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532684431) (lf 9298086866831360507980) (lf 131405532684431) (lf 131405532684431)) (node (lf 1085498367919587504) (lf 118756651761676) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3825410071) (lf 139646903238708) (lf 3825410071) (lf 3825410071)) (node (lf 29140480991253) (lf 9371873817837565493278) (lf 29140480991253) (lf 29140480991253)) (node (lf 103972048106303450790821912) (lf 9298240000213807661152) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1711436586065756220) (lf 6936669407425293664276) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 4228112399) (lf 1080977169192976462) (lf 4228112399) (lf 4228112399)) (node (lf 139100906021037) (lf 8412643134799017001006) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076773038304280612) (lf 124809334964250) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178789) (lf 107762206408726) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7379454317793767374980) (lf 3359079) (lf 8560145030894435418160) (lf 7379454317793767374980)) (node (lf 7046832169) (lf 126450682724380) (lf 7046832169) (lf 7046832169)) (node (lf 14564270277) (lf 136353133035596) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 6493920523659648335884) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715085) (lf 86870344499230) (lf 10805715085) (lf 10805715085)) (node (lf 91277957943850287122169894) (lf 95668115193886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553310987325458780586000) (lf 9150666036628746534988) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007267) (lf 675618014800035854) (lf 2007267) (lf 2007267))) (node (node (lf 14563942553) (lf 1089620) (lf 14563942553) (lf 14563942553)) (node (lf 12819259543) (lf 9372026940224896368670) (lf 12819259543) (lf 12819259543)) (node (lf 14832787659) (lf 1022405085738827788) (lf 14832787659) (lf 14832787659)) (node (lf 17114710206) (lf 7010501419716539875348) (lf 17114710206) (lf 17114710206))) (node (node (lf 1318945) (lf 1008923973201428566) (lf 1318945) (lf 1318945)) (node (lf 105015911243935) (lf 13690830900) (lf 105015911243935) (lf 105015911243935)) (node (lf 131407277777095) (lf 1022413883442593828) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260721) (lf 96767358402586) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 90119) (lf 3522869) (lf 107762474844186) (lf 90119)) (node (lf 87046200935750735069642768) (lf 1035945570965700694) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 17114325151) (lf 15301640244) (lf 17114325151) (lf 17114325151)) (node (lf 1071984270166999206) (lf 1022435873675477028) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 5033271307) (lf 3506539) (lf 108863462883376) (lf 5033271307)) (node (lf 15637749927) (lf 1080966172666970140) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 125358150811726) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 8559955859918876213260) (lf 7315497005) (lf 7315497005))) (node (node (lf 1543675923) (lf 918821194328277022) (lf 1543675923) (lf 1543675923)) (node (lf 105015240155279) (lf 8264925058224903012382) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 1080977167783460942) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 990876589946519566) (lf 1728691) (lf 1728691))) (node (node (lf 10404098780955983101962) (lf 14362402902) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 101167016493206) (lf 11543150636) (lf 101167016493206) (lf 101167016493206)) (node (lf 14765670554) (lf 124803965648908) (lf 14765670554) (lf 14765670554)) (node (lf 3227907) (lf 6789194534027151147028) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3178821) (lf 855771895499833376) (lf 1597579)) (node (lf 3422871587) (lf 1035953267547095140) (lf 3422871587) (lf 3422871587)) (node (lf 97926090784102505085681668) (lf 1080989262411497524) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136904835916005) (lf 15235219512) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 882808886426894396) (lf 80999653353768227677749252)) (node (lf 12550774955) (lf 1008918473160097820) (lf 12550774955) (lf 12550774955)) (node (lf 44535388921869) (lf 126458199326806) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210991) (lf 7231844329804901122060) (lf 7584210991) (lf 7584210991))) (node (node (lf 46731190542357) (lf 11543814188) (lf 46731190542357) (lf 46731190542357)) (node (lf 91882494582086001678942224) (lf 7600896314765679738910) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12544308434414017740820) (lf 1080981565829988436) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 138555110105316) (lf 747675608838094862) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 18143888187405) (lf 16643981319) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124558541550665770) (lf 9298077842039919706156) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5839118367) (lf 1022401787740766228) (lf 5839118367) (lf 5839118367)) (node (lf 3162383) (lf 891794095449096212) (lf 3162383) (lf 3162383)))) (node (node (node (lf 319495) (lf 3244369) (lf 990888686051000356) (lf 319495)) (node (lf 774711505958748292) (lf 10603446300) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98531217821735768226848774) (lf 131953878499386) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9150634525732254580904) (lf 1044942873944719428) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81605370723237347941498886) (lf 3539327) (lf 891820483728162884) (lf 81605370723237347941498886)) (node (lf 90673421238057828838834188) (lf 139646433132572) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062970472097464460) (lf 136354877866086) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040714415) (lf 990895281510252556) (lf 16040714415) (lf 16040714415))) (node (node (lf 118207768879251) (lf 113258623778868) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466419) (lf 8265060166213724373022) (lf 1466419) (lf 1466419)) (node (lf 118761685827734) (lf 8855446079352376918102) (lf 118761685827734) (lf 118761685827734)) (node (lf 136905574121688) (lf 120955809169422) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 2214846479) (lf 1144026464464650316) (lf 2214846479) (lf 2214846479)) (node (lf 1548349) (lf 123156980039726) (lf 1548349) (lf 1548349)) (node (lf 15101264032) (lf 1022425977131155478) (lf 15101264032) (lf 15101264032)) (node (lf 3326231) (lf 990879889018322966) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646727) (lf 3162463) (lf 103365233573926) (lf 1646727)) (node (lf 15503581351) (lf 11677319196) (lf 15503581351) (lf 15503581351)) (node (lf 5973286983) (lf 9371909862027747311674) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 15571116136) (lf 1958091) (lf 1958091))) (node (node (lf 3288473615) (lf 8926167068) (lf 15570108496) (lf 3288473615)) (node (lf 8707709976289488486540) (lf 1144040757645852700) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130855776862350) (lf 9150548943038434689100) (lf 130855776862350) (lf 130855776862350)) (node (lf 958563) (lf 5682263785514463297550) (lf 958563) (lf 958563))) (node (node (lf 3825475609) (lf 963872583764852794) (lf 3825475609) (lf 3825475609)) (node (lf 93091568025198314593337380) (lf 8265105202209998159902) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622509721) (lf 9372026978707803340900) (lf 123709622509721) (lf 123709622509721)) (node (lf 139104664395965) (lf 84672327663636) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 105014166282391) (lf 1144027563506122759) (lf 105014166282391) (lf 105014166282391)) (node (lf 138551150198956) (lf 8486511175887282241582) (lf 138551150198956) (lf 138551150198956)) (node (lf 134705543946405) (lf 1022413883174158368) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211559) (lf 6493974574551758274586) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286731) (lf 3277113) (lf 127553684439066) (lf 286731)) (node (lf 123705863954585) (lf 1117010364258517078) (lf 123705863954585) (lf 123705863954585)) (node (lf 4765294659) (lf 17046683700) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 91266109538342) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11476770955) (lf 3441009) (lf 14765391920) (lf 11476770955)) (node (lf 12416589993) (lf 688156) (lf 12416589993) (lf 12416589993)) (node (lf 5302214667) (lf 138552290541646) (lf 5302214667) (lf 5302214667)) (node (lf 16175177901) (lf 7010438364923710062604) (lf 16175177901) (lf 16175177901))) (node (node (lf 10134659219) (lf 963857190602063902) (lf 10134659219) (lf 10134659219)) (node (lf 7010555477762724118670) (lf 9150368773764572102686) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134467) (lf 9150548944137946316878) (lf 14430134467) (lf 14430134467)) (node (lf 8121131109) (lf 6789122473134578204686) (lf 8121131109) (lf 8121131109))) (node (node (lf 102815008776331) (lf 15033491552) (lf 102815008776331) (lf 102815008776331)) (node (lf 66524279119913) (lf 112161729380396) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101305037) (lf 1022398488803180558) (lf 15101305037) (lf 15101305037)) (node (lf 3383707) (lf 101165002326036) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 104464342564896) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 1080990363332509798) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 1117019159478976564) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835915977) (lf 1022435875286089788) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112709673787531) (lf 3375485) (lf 108864268189756) (lf 112709673787531)) (node (lf 11745452171) (lf 1144026463994478620) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531386436) (lf 139652339056726) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735119) (lf 6493992581253686394892) (lf 8523735119) (lf 8523735119))) (node (node (lf 83418980840614172431630340) (lf 1008900883457245228) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318524526737) (lf 113260301500446) (lf 97318524526737) (lf 97318524526737)) (node (lf 5973401671) (lf 1080987063388209236) (lf 5973401671) (lf 5973401671)) (node (lf 8523800679) (lf 96766553096206) (lf 8523800679) (lf 8523800679))) (node (node (lf 10478020867438799962132) (lf 17046683653) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 105016045559987) (lf 11677368366) (lf 105016045559987) (lf 105016045559987)) (node (lf 1576329145255313438) (lf 1022420479438716948) (lf 1576329145255313438) (lf 1576329145255313438)) (node (lf 3293455) (lf 14765162516) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1368199) (lf 3391829) (lf 103365099356196) (lf 1368199)) (node (lf 1368103) (lf 963857187447488540) (lf 1368103) (lf 1368103)) (node (lf 118211393151171) (lf 7600977394952135344186) (lf 118211393151171) (lf 118211393151171)) (node (lf 893027) (lf 15235334214) (lf 893027) (lf 893027))) (node (node (lf 113810124972175) (lf 8926167047) (lf 13153992772) (lf 113810124972175)) (node (lf 103915460059277) (lf 1117010363385823260) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465223) (lf 139654083887216) (lf 5436465223) (lf 5436465223)) (node (lf 13577312605488510992464) (lf 8560145011103226118156) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118208171532435) (lf 123154228576308) (lf 118208171532435) (lf 118208171532435)) (node (lf 11289668610479358230546) (lf 927828390294700062) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 66526426882133) (lf 9298239994716249522262) (lf 66526426882133) (lf 66526426882133)) (node (lf 136904768684216) (lf 127552879132686) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 2080595991) (lf 963883578881130574) (lf 2080595991) (lf 2080595991)) (node (lf 33539064438813) (lf 138550143057966) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876195) (lf 1044959918186889238) (lf 1876195) (lf 1876195)) (node (lf 3490077) (lf 7305658333195195957270) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1646725) (lf 3490145) (lf 14765309990) (lf 1646725)) (node (lf 3288670247) (lf 1080959575597105180) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 9372062984415078187066) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 6051171644292049518604) (lf 1663147) (lf 1663147))) (node (node (lf 5435957261) (lf 123151744991239) (lf 5435957261) (lf 5435957261)) (node (lf 26941189349415) (lf 1135043453861691420) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843434569) (lf 8855464088253328293964) (lf 62127843434569) (lf 62127843434569)) (node (lf 974931) (lf 666610815545278478) (lf 974931) (lf 974931))) (node (node (lf 10805780631) (lf 1144016568860000314) (lf 10805780631) (lf 10805780631)) (node (lf 12819308723) (lf 9371909846634584522782) (lf 12819308723) (lf 12819308723)) (node (lf 136904298930329) (lf 9298276032309361573990) (lf 136904298930329) (lf 136904298930329)) (node (lf 139104597278908) (lf 7010483405318030360596) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 105014032031887) (lf 123151745449991) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705583) (lf 9372062977818008420398) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003056068993060733092) (lf 1022424878290599968) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440941) (lf 720660608143589402) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 6936768493214165762080) (lf 1138821)) (node (lf 123156108132504) (lf 1026943869269082208) (lf 123156108132504) (lf 123156108132504)) (node (lf 13624729795) (lf 1080977167783411764) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243881) (lf 1022421580829409328) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13624270987) (lf 3424627) (lf 107764488110136) (lf 13624270987)) (node (lf 1400875) (lf 15435874332) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 15301640276) (lf 13758980235) (lf 13758980235)) (node (lf 16980484301) (lf 5903651734897633214476) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403111059) (lf 1035914784640122910) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715618958) (lf 10603626526) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972369477) (lf 8855446074954330406990) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389566549) (lf 990879888481452046) (lf 8389566549) (lf 8389566549))) (node (node (lf 12550627467) (lf 15301927012) (lf 12550627467) (lf 12550627467)) (node (lf 1405189058262794264) (lf 123156845821996) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 138553499295948) (lf 1022420479036063758) (lf 138553499295948) (lf 138553499295948)) (node (lf 3260681) (lf 7231979442191768993812) (lf 3260681) (lf 3260681)))) (node (node (node (lf 303109) (lf 3260743) (lf 118757993938976) (lf 303109)) (node (lf 55528894275619) (lf 1135039056553410672) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026932878448541828) (lf 1144046255204073524) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789388457) (lf 15235252284) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 918813498284261508) (lf 3473789) (lf 127555966140476) (lf 918813498284261508)) (node (lf 26941055131661) (lf 1026933971449659420) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849541) (lf 136354475212896) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114734831) (lf 6936768482219049484300) (lf 17114734831) (lf 17114734831))) (node (node (lf 10000416900) (lf 95666437783598) (lf 10000416900) (lf 10000416900)) (node (lf 132503030833321) (lf 125354929586206) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511405016791359471638) (lf 1117019159478976596) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 66527500640313) (lf 103363622961166) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 18144022454295) (lf 927853682350473292) (lf 18144022454295) (lf 18144022454295)) (node (lf 103916399583387) (lf 1144009971319865390) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510288929) (lf 972858890016981012) (lf 6510288929) (lf 6510288929)) (node (lf 3227925) (lf 693636811356061718) (lf 3227925) (lf 3227925)))) (node (node (node (lf 335889) (lf 3539285) (lf 11006509092) (lf 335889)) (node (lf 10847144907794660253702) (lf 1116979577059786780) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7896134315035445444742) (lf 7896134307331279798330) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811051) (lf 127558583386192) (lf 811051) (lf 811051))) (node (node (lf 6420178585566483398790) (lf 8925904924) (lf 120959567265862) (lf 6420178585566483398790)) (node (lf 103915728511117) (lf 1035951066443415580) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302181903) (lf 927853679062138956) (lf 5302181903) (lf 5302181903)) (node (lf 132507057856689) (lf 107761535320076) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1253401) (lf 131950321729588) (lf 1253401) (lf 1253401)) (node (lf 12550824099) (lf 8855364983772758523934) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 8486529217773582450784) (lf 66526963769429) (lf 66526963769429)) (node (lf 2072701) (lf 675621313334919188) (lf 2072701) (lf 2072701))) (node (node (lf 34636696838159) (lf 1008919575289135182) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570810925) (lf 9371864819434403758126) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 1022418280818081818) (lf 1876069) (lf 1876069)) (node (lf 3244321) (lf 846759198686937110) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1384601) (lf 3424613) (lf 101166881374256) (lf 1384601)) (node (lf 3825541157) (lf 117653515960348) (lf 3825541157) (lf 3825541157)) (node (lf 13490512069) (lf 123158993305676) (lf 13490512069) (lf 13490512069)) (node (lf 8389533805) (lf 5682263784414951669772) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731956877) (lf 136348368306204) (lf 9731956877) (lf 9731956877)) (node (lf 34637904994319) (lf 7527046288075924013086) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192781) (lf 8855473095452583051340) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 6789077437138304417806) (lf 811059) (lf 811059))) (node (node (lf 12416393365) (lf 13825515598) (lf 12416393365) (lf 12416393365)) (node (lf 12819308695) (lf 9371972897029367824414) (lf 12819308695) (lf 12819308695)) (node (lf 1117012018962432152) (lf 9372081032898448162936) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8523800639) (lf 8560009907512451268628) (lf 8523800639) (lf 8523800639))) (node (node (lf 855771900802187406) (lf 136348368306260) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12819325103) (lf 1008908577555300404) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118798918) (lf 124809335013408) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178801) (lf 90170288537626) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138823) (lf 3162431) (lf 846764696245076000) (lf 1138823)) (node (lf 1335331) (lf 1080987064931844192) (lf 1335331) (lf 1335331)) (node (lf 55531042021443) (lf 131948912214068) (lf 55531042021443) (lf 55531042021443)) (node (lf 62129454227497) (lf 1022420481854636088) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1155085) (lf 3252619) (lf 127555697705016) (lf 1155085)) (node (lf 3959775267) (lf 17046683676) (lf 3959775267) (lf 3959775267)) (node (lf 1663171) (lf 16912449620) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 84671790792716) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 1134993976442454046) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688745) (lf 1080950779504132126) (lf 62125695688745) (lf 62125695688745)) (node (lf 12544308436063486623812) (lf 9371981930616901648462) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852433461) (lf 7305649321597894688782) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537319477275) (lf 16107217008) (lf 33537319477275) (lf 33537319477275)) (node (lf 136351858360472) (lf 138550008840236) (lf 136351858360472) (lf 136351858360472)) (node (lf 8523620431) (lf 1022435872199081998) (lf 8523620431) (lf 8523620431)) (node (lf 3195149) (lf 104463537258516) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1351813) (lf 3490125) (lf 6789194542823244169252) (lf 1351813)) (node (lf 88255274378863047984037892) (lf 1144052852743716988) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687948871) (lf 12482936890) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803241) (lf 15235268670) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1171471) (lf 3383707) (lf 12751339582) (lf 1171471)) (node (lf 33538393350157) (lf 117653516222492) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306960629901) (lf 131956697071716) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911055) (lf 96766418878476) (lf 16040911055) (lf 16040911055))) (node (node (lf 84023517438318590189256710) (lf 1089588) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8855234388183685070992) (lf 138549069316126) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 118211661586583) (lf 1144046255204073556) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238745) (lf 107761669537806) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 18144022421519) (lf 1008918475777507404) (lf 18144022421519) (lf 18144022421519)) (node (lf 855787295844221082) (lf 112161863598126) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709890961569) (lf 15234924564) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211543) (lf 6789122477532624715798) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1106053) (lf 3211609) (lf 8560081975002093977638) (lf 1106053)) (node (lf 15503532199) (lf 11543085084) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489704943750) (lf 1144016568389894202) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941731) (lf 1044959922616074328) (lf 1941731) (lf 1941731))) (node (node (lf 7600842271574514024582) (lf 1089564) (lf 127556637229126) (lf 7600842271574514024582)) (node (lf 130304812884109) (lf 1117018059967332380) (lf 130304812884109) (lf 130304812884109)) (node (lf 130855776895174) (lf 963882476215369804) (lf 130855776895174) (lf 130855776895174)) (node (lf 132507124990128) (lf 1044956069225103372) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 5972893719) (lf 12483338298) (lf 5972893719) (lf 5972893719)) (node (lf 33538930286629) (lf 1008893184392724510) (lf 33538930286629) (lf 33538930286629)) (node (lf 103972048137830297584074776) (lf 9372026976508780085344) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1711436586065690684) (lf 7231817312605183361044) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 88521357615255) (lf 1117005966212005966) (lf 88521357615255) (lf 88521357615255)) (node (lf 12685099180) (lf 1035923578652622894) (lf 12685099180) (lf 12685099180)) (node (lf 107598678076771388835266596) (lf 1044959918455324698) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195173) (lf 10066984982) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1138699) (lf 3424615) (lf 104465416306736) (lf 1138699)) (node (lf 7046897705) (lf 131948911951900) (lf 7046897705) (lf 7046897705)) (node (lf 15638012101) (lf 139651667968076) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 6936642381429482881036) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456909) (lf 837756401035460638) (lf 11879456909) (lf 11879456909)) (node (lf 97318524510351) (lf 7527055295275178770462) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901283135817486237712) (lf 9372026965513663807564) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007251) (lf 82472901722126) (lf 2007251) (lf 2007251))) (node (node (lf 14564139161) (lf 1106004) (lf 14564139161) (lf 14564139161)) (node (lf 12013854871) (lf 9372062969021915398174) (lf 12013854871) (lf 12013854871)) (node (lf 14832787611) (lf 1022418279878557708) (lf 14832787611) (lf 14832787611)) (node (lf 2089150) (lf 7231862348601457147924) (lf 2089150) (lf 2089150))) (node (node (lf 53328528793629) (lf 1008923970718318599) (lf 53328528793629) (lf 53328528793629)) (node (lf 140200551866543) (lf 13825065012) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407277777063) (lf 1022418281489170468) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309873) (lf 101165404979226) (lf 3309873) (lf 3309873)))))))
set_option maxRecDepth 524288 in
private def p34421 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x221601e80411d0e3dc40ce8f5e895300f401d8db11b06069c6f644a58cfe1c742e58755053a0d241d38813103222fc4498873110a176c32d84a9094a361a931c8c7236140461a882a707160f141c181df22953df6035806907f2084a758cf7d2022069c758526187c2413a92fc35107ee49761f483bca4b700ec01f833105460b9292cc2c324af21dc45387eea4ab19a436f525387c60ba291ac23b1c013c862ec8e669e3f48d402e4f1b85fe0c1c1e24f0b9e363c842fa8f1e9d431ae436c4e6f9d4200ec01f8e6f01d63c2a750c03b007e3a823bec6b70ef93a1e01e803b00823a1c2ec8e809d4303940718ea0a4a31ad4303524f8aca1d1a925c5cf249549361a88382a4971c8c31985e890f3224c43c52498d5217da3cac89f0f2a01723edc84b040e208c3ed520f8a02483c02e524795fa0fbc59247df80ba1f7c11e524590ee229c45a5243860209a2920c53d03f148fe910921f0e9548f642e87bd91561ef291dc56f00f9487e0bd921ea47348e45c683cd170d48e61e883d717e148de1039227a44e1f0242fc85f0f6b22b43da5235a4461e4a106c7d7041948ce3ff886b0f5d459e083813e8f3f459c3cf523199aa0fbc5e7522f809a013c1c5522d8e3a225e45388970df548ae3d58861913e2182914c7d30f4f22ac3d35227913e1f5a912c845244722b43cf522182fa487e080807ca43b05cc1c3521b809a013c1c352198f3e22b43df5217909a148a90aca17143201f2909c05d047e1f7e3ef87928ac315843cbc05d0f2e218a907d20f0f294846430920f913e211a3f0c89f0fc128b65158a2d00f948360bf807ca4170a6c1e883aaa413143420c8456a40f0e2c1c1811702e20552902c2750479480e35e877ca403040410d485b914e216a8ffc825103947f64498880a3f7115430248bd917a204c3bcc7530ef21bc41d351f9a24622ba8fbc07b068947d68ce8670a30317348c051f381f603628f8c66b0e06162a8f7c43f0bed47b6147839ea3d7029421284b2a3d3124426051e788fe01f28f2c7d30f9322ac3e451e38fb247863cb805ca3bf1f5c406c89f101920464358810a3bb180432351db8d1a1b628ecc8850cb5475e35b877aa3ab1a3c24d91b8a3a716443b791a78dfe16121acc70706ae0d648d3858ca3a3144c01748b18b0e1c1c1e247898f1222c28e7c4ed0da547361568670a397469433843ff87fe47263628780a38f0354272517d854e45f288fc1970942447c8e2c2b3032e0f0a8e1c07500f208528e0c455043121be35c91548f1b1e34437519b87f2466a8bec35122f915d61a883f9077d15c62b880790ae90d06148833a867b0d04039833ca37f0fec3c051bd832643da8ddc153071546e635c8670a36f127424c802ea36b1d4c3ac91b3a30646c63a9872f0d521de22fdc5cd0bf546be248919098431c5c61047638e2e1d8a8d6c287050217aa441c5d10baa09a23c7c78f1106196a8d5c7610cb622bc45f8882a353026c0ca91a7893e00ba8d2c497092600ba8d1c3dd0d320b8a8d0c3010685467e43f88c2a33b174c2ea802ea3370d441e25199916e20f6449883ca32f19ec2768487014a12c28cac6d1232722c4459888ca3231a6c8aa518f8d4646363a98778a317173c39286910bd546268178f9f034e3b428c3c5cf0d2a45528c2c1530709460e8ba88bc90ff229c43f5181887e17ea8bfc0ff068545f61fc83bca2f714340a98548a2f305fc1cf51778b7e07e28bac8bf115d1fd644987f4a2e7037c06e802300e20552407c39700ba203c3cbc8890f2d45c61aa870902360e128b7c41108b10c1602785ff060a09a28b6c03f050208a4125516b8202087205ac03b05ae02d2104c161021204ac10491698f6a459e45687d4a2cb14342c3516381d608128b0c11502261c22029c05700a6020c0534139807a04e28afc2290491457602884170922115a8adc04f05460a94134515985060a04171515788ee13028aac2a70ce1454e35f84910ce1000600880010a36109a8a8c04f050a01f2099c11102ee04ca8a7c2a30d36453624a8670a29705ec109514980a211ec03e5147a0761b3481a514585b644f28a1c1110265450689e80b70d360b8a89fc3b3033144f601d80b48fbf22b43ef513b82f6086a419c8ab106544e63c788af0ec144de15382e905c60f0c04680ff016d44d611d83d5058d44ce34887250ed944c638b87530e62141c41dc83b0ec222bc3c78813112a0e9c32b86fa9077193c32886fb074e225c45388168f17043c09b42c7884a1c6c05285cb0bbe21dc3c587ef10760b1c32c84b2a25f01c42b9512d907e196c3c68886a2571b1c2745129831a064401751278a1a43e42c69125893e1162891c8bf1025448627584870961447e383858ca1df43bc2c642c78d0e0b1a87fc5cb0e3a1a0487f511d82a6150a88dc5cf0bd144663e0889f0f55445e24a858aa22b1a5c24a877322271bfc2c5511188fa1d1a887c3510e114436286910b89361612884c7190d0a0f5c3ad510786a20ef287ec3a90dd643f2882c8c1102b22cc40a42c7814a0b1a881c349074d44061a882ad077943fe11d85dea1fb0eac328875aa1f71e9c4558842a1f3126c87bc50d0b1943d620884770e4610d2879c8bf117943c638383c2a1df144c28a802e8433174436082670c15085e10b80710431190e038807706891906320807b0c85) (ReplayFast.packedGroup 6 0x1e4402e40158f0e00523c2c78500290e9e3aa83a687531d541d443ad8eaa0eb23acc7510eb11d7e3a8875e8bbb172c2ee45df8b96177a89ac687226944960289124a4db012c93652638d1e498a8f9c04b23e549462e89250a4b71a34758520980a24822182c283060902d607f80b4a35b173c8d6516f80a245ba8d1c2a72345457e140915e826700f40995143807a450a925c08d228909a6027826888b7014422d445f80a2117a22cc05108b1115e028845688bb014422e4249807e092288ac593222902ee01d80ba816f00ec05b42338baa08ca20dc5d3083504de01e813681b7012c06d40df8096037a305c5d10c151e2e01e878a82ab01340aa40dd8096037206bc04b01ad036602580d8817300ec05c40bd807602f209ac03d026917ae2e785ea8bdf173c2f746098ba21822303c5d10c0d18162e88604848f00fc123424d807e0932125c03f049510ce0208432886301042184437808210da21ac041086910e60208438a2131d4488445ed8b9e17b22f8c5cf0be143d6344924a9d671a3c92d4883809e220a15fc04121e90aee15f82bb1d651e0e3c18014a50b1194907528381ae025404b8670a0e341c4366906ca5033d3c0dc900ea4ff4244845873720ed49f66668bcf063a2e7a93dc45b0ba6106438452798e12048493952778cda0acc158870924eb143c288802ea4e719b4335809d233949c635485f8a4df1bf43a3526d812e0362935c2ad07ee0c52688c04b009e0c4a466c5d104ce23325b6cd110b4a16ac5b64d1196b616a468852698e4618cc3a342c38d0208ec16151fb8d72174431491fa9f373e6c933c0510a8d49962ea866d04960b92931c3391d61498639787311a9948760f485c6a0d33ce417a90689f2f0e747cb5111873a48743a745e98e4644442f4525f9ffa067475f525d9f1e066c7ff523b8a8640ae37f874a9f37151c2a1841908b13b367668f9b034e40aa8bac17d043944e62b6923a9d3b066c0d38e9ca20705cc0b8874aa14715bc2e350118d723fb624884e49f2f0e6c03e4f7d8ada171a78bcff11f8e072c78b4f71873a05241c24ecf8d7236c631e86d8903b207441292629b471d446d84d83a1e621ca442c7511ee122060b1880e90271bfc29d874a8fe31c5433e875b8ea21d6a254c5d11199017e49f805f24b626b4020924b007e264c49383d7047612a493047ef91261fc23b0d04f1f2a0d8c84944a980be0ab492d925e80bf24fc02f89ad0082492c38c8751132624d44af867d079a1d8445788bf102640941f583ef1d9d0d9e25289bc80bf24fc020924b1326017c0368367110626b403487ef095240447f644a98cda1c141e28583136224d446f8f9709511fbe7be83f91206005c034805f01ae26b4020924b13261c541b385d1133619b437e803b007e1fbc44082e90e92360c1bb88851b9e37e40df8da2a14306846e9436786ce24fa816c6b909cd1d763a8875ca04b0a748814f659ef2068475648cd8c5249421b3c04124963fa41b38993119a26b21b3c367135a01049258f6513263fb6493823b07ae00fc1f4904e9fd3475c4d84f9d859619c27b2c35100d601a41538f7d078a064c10943678082492c1b389929e173de46f6cead03423fd21b3c9ad00d201b41b3833b1cde1fbc1f0803f124e0f5c11d904e8fdf01a4036833b0cfa172c38c83510b0626c449383d7047624d44cd86b105321cbc6f683eb24ba19a436d860d0bba21cc43b88bf114e21f43f785f905e60b0a6f6c67d007e37b48284eb18d721b7a6f6c99b0e5e24d414c86b100da017c00d82690b9601a400b803f07f2035c4818eb10c1a17744398877117e229c43e87ef0bf20b0c6f682f507663c72758c99b00be007401f806f0db61ae44bb845901823c2a737c6290d6a1b6a2c1c3fb0ef90d9e4d685831d620d9c466c8cd126a0fbc4af48cd8cfa1c643a8913886cf3b3c4d685831d6219f42e587190ea201a4018801700be1cd41f588cd126a26c44af8407079a0a741a480d7074e39bc40988bf10e6200c2ef85dd06ce0dac237816304fe203a758c03b007e0d4415382e91b060f14767893511be3e5c7584ecf8efa26c2758c03d007600fc7584d8380d2005c02f83f90766035c6c14ded8b5616a44bb90f91305360e01e803b007e404c7c18f231d663d947fb4583935a19f438c87511b061df44d889350b06257c1e6829d06920fbc6f645838076017c00d803f00da0d4415383c505ca237c76786290daa09a48aa83830e82160c3844ecf86a20f1449a8ecf1f2f0fcc0c989029ee31d6c45ed17511793d7e7af90a29083224c4204f5f8bb24282767c03d00763b2c2ec8f9d1d9e069c8164ecb807a00ec0208f97204a069c7654d839b0618a44cd8d8307d626b433e87190ea224d47af88818c1a19f42e5875100d200ec00b805f007e0a9c1fd83f905ca0ba44d880d712061b541e3872f0ec222dc4498881249210ec2d584e712ed3a9674c8ea503423fa274cc19b034e3a62753c03d007601047b88ea703423fb27afcf5f12bd3d960d081b911a9360e1f589ad0cfa1c643a892651b0644e2743c75123661d6a6c1c03b007e0a9c17483b311be360c01e8e871eee06747b2526587d626b433e87190ea2221489cc95f126a3d7e1e6829d069237b61d38db1a272204a29cc5390e1122162ec803b007e0a9c17483b311be22146c1c12912f9)) (q (ReplayFast.packedGroup 6 0x4fa9bbc355005d031e04080c696274ddc3d547c9960e2c042cf8b128f3b1f243ce539b811603dc06c4779a1e6448c3bc53998e0a0e1a9cbc755272a221c40c88c50ef14e5637686f7272746349c8d105074d4e3e24d858ca71b0a241255195a32a1d6289dc10122754e2e0df815b26f604343d587c1027d479e02091e6a713179421c5387981a2e7c1e48c4aa70b14342a153838f3222829c0c10d02794dfe07380e520314df60bb839ea6f70224062537981e603a478653778f8204f29bac035007200dc7bf537384de095a611c54d0aa63272389c71318721c7c6a047138e221c4c611537190461f1a9b7d2750a854b6e38c92daa33f1cbc8d8919f11314db63838542a28311dc8a0536b854a19c29b4c22104794d9e1698248a6cb36f41b28e08a6c70f3c5385361a6c20f241e58a5ea6c32e341ea8a82a6bf0c1c07d833aa6bb0f6452f535b808200ec262535982f204e20d9c0a503654d061a89340a6af460c3ae53558a9a04a42838522a6a703f405e535181f203729a7c6bf04ca182a9a6c7b50f7d4d2e35f8670a69304a41b4534784f247829a2c3db25571c5c955533386a20fec99991bea62f19fc98b534380e20d0a9a0c3f7055a0f121a7c34f0f21157691e855ca67f1a641ee876ca67b06bc0948c16a677099c1c55339a44a02aa99bc6830ebd4cd608b8154a66719a41e253318d321db2997c235083a17c2996c6bf08aa1812995c12915d94ca611d871d0bb94c9e1e6889ca64b1c5c3ae53238e421d2a990c72b112d4c7e1a98268a63b0a8c173531b85460c5298cc2a30ce12e963418ba4a62f10942ef5315876a1c22989c1ff15314c468db8670a4ef49dc1e152ed8d7e4bb2987c08b005d307e38c8717183d4b3638c92cca61b153c28f4ba58d0a2e92985c3d90e321d72984c799115d478e8f18204a60f1c349464c6b8cde0b9a61ac0fd09892fe65fc8c35079631aa5fcc3d907a62fe28fac07300ee08521ddc197032a0eec8fa530583060ea216ec2dd0ce14b861ec92e0a6071ed43c853018d2a17c297fc6c70ce14bf6283851ea5f70a9c1de52f98f121d6297bc67d0e2a1d6297ac09501bd4bce047913ca5e305ec03e5271892a49c2977c58f0b894bb622a84dea5d71afc37f84550c0a1cfc2a052e98e124b9e20a8430a5cb1af43bd52e3904a211a970c129035d4b7e8c1875aa5bb08b412352db82520f64293875b25b3215445c52d78822115a96ac75b23f20ea2943c183250d4b4e2ca92a0a5a31204302462f8ada18bc3a352cf836e3f6a966c3d90eb54b2e38b928ca593109c418805ca58f1a44392876aa58b11e423d87468c7322ac39c8859114117a631c85e8a5871a4c217911aa5471a4495152c18126035a95fc721243e12043a552bd8f12228a8d5c48723554aee95b8746a57305fc2bd52b78526191295ac70f0c221cea959c7ff0f254ac61398794a55f024c06f52ad8c2247be33f91eea5571a143ad52a9884a434a953c141254b1ef43c352a38e4a446a950c6970ed54a7e04991f2a53b024c06c529b8cc21daa94cc11703314a5e24884dea52b1b143bd52938bb64a4628f928f90aa21ea946c6830eb14a2e34b85930ed54a1e14e9286a513126c2c88584a50f0f4c3ad9285a3f20eaa941c6970ed949c62c78584a3571d4414e83d32355499678c81c11dfd492613d880ea4870a24126521f8e421d22905c2910c89481e38885570e710cae3c987ff065548162868584a3df10942ed51d9852219228b9c6c30ef5459e07d80dc89c3199c27051418822116a89fc7830f0d449e2a78738a1fb0124942483b8ea220ea812c04b25053a662e79264917f48bc903420983360822459c03b228122b63a890fc8bd3173c2f448ab8e6647ba453c051224d0b1e34382c6914b1734938489f83523a6244ec7552049226e0229166913317349244895809e490a449c28f243d22463aa920a911300dc902487d809a45ca000c46d000121d6046913e87571d541d545db8b96176a095c035025517de2e685f6847f00dc11f423d806e08f2214c0390851109e01c8426815700cc05540a78066029a054c033015102b601980ac828301140a0413f808a04fa0a2c0450289050e0228142827b011409e412f806a04ba061c0430185031e02180c6818b010c06240c98086032212ac04704a9094e0238252826300d4098442b807210aa12bc04704ad04b601a812c88870124221444580921112220c0490881111e02484468bf317342fc484f9166213a438c8b310e91e6645f879890b322fc43e4849917e2162416c88910591fae44487ea8fc722243f147a391121e8a3fec8890ff91eb644487ac906f22244244835911220da00ac89f002920ae44f882a8fd3227c3f447c1913e1f023dbc89f0f6d209644f8834900f209440347f3904a1fca3e8c8250fa121564388854907f21c441f47cf90e21f3a443c89323b121de449889090db229c4524805914e2012428c8a710a121ae45388769047208c4364831904620c2432c82310c9212e411884a9073208c41c47ff90d61ffa3f6c86b0fd90d3e456834e8f0b22b43c24829915a20a23e5c8ad0f951e0e455878290cf22ac433481f9156207a3f2c8ab0fc91bee44e86fa9003226c37d479b91321bea3ccc8950df5196e443865a869f20041a7405d8f3601723c9c79900b91e463c9805c8f0f) (ReplayFast.packedGroup 6 0x17541ba839b04965214197898b1f2d5216332866d05ca0c4c01d80f71f2d0d9e2e785d5290a0d9c888c28b04950d9e1b3948507d61bf434c86650b9e174436f92b70e8e05fc88881391b7d444634c866d05ca00eca418dfb0076444453c819b1bc202349adc18d23394446a4391110ba22b5c0948d2ca2230d241e39111103a0ea2888c66b0e0606042c64367a90a0faca4386fd0d320f1c332866b0e061c142e885d50ba60b5c147889506ee0d9c3a3911108064d6c07d84e508b215242b9535b871a173c7cb9215129e23b449c871d0692227440b880506d204a44f64367851e0ddc1f586650cd61c0c38285cf0ba21bf43068745256e150c198833924f6137c1ce8f9713aa48544a7935b12721abc1b3548587d6521c34c83c70cd6173c2e8921f0c1a522432294850076286c50b894f1d661aa449c84a526b626f2a44c0771526301409c8dbf025232526f1cde91bc60d8c6d4548787ba310aa42c6650b9e174432286df0ba2175437e8895067201f48819398a90727fc9ed548186621b6aa3fc11128fb02348ce547b8b9e17448eec07900ee19124ffc073020203f474c49f980e608724f7ccbb0cca1dea3b9c7250ee5269e35187292319234e23d88d28abb0e7c39a855d02810dfe022837f1dfd1e5e3cb855a92b711c42da84cf08824b8c27e494b8cba198c18a46038d2a446a2f0c1730a7a14fe23c857686ff011c79483791e660dfc0248f450f163bc42f08f4b02e614f423c8577057e1c8c39f8f3f22da14fc7a745e18f163bc40238f2906f23ccc1bf80491e8a180c28d8f3f08ee1782301c0471e52252c1b18f2322da178c3918f4f0e6e27e22f0c78b1de20dfc0248f45057e104446785e10c063d3a4a9c3631e45234e14391dc919f104421a460386fe011c79483791e661cdc4fc895b0a360d8c79f8f230bce10d229fcf2306c617644a9437f808e3ca40248f450a7e05cc29e84790aee01341bf83790e92180493d453f808e3ca40248f45009a3694301807b06fe097c29f927a8c07011c794860306f23cca301c0471e5201247a28da5119e01d4026837f0a7e1c2493d84190c06115c468c49b09c9233e4f78f1902de3d2c0238f2900923d140268da506fe27fc29f89a700fa2344469854f119d269e7a580491e8a11ec7a78737134d14fe29f870893df011c79480491e8a36944f7853f275127be7a585b703fa171c4f74a218fae082a4ffc3790e9527be7a580471e5201247a289ff13de153c510947922823cfc28d878b1de151e63008746a8ef3bc41b18f32a8eb08a4123547381fe44f2a38c351070951be1ab82b1077951b62f8828d223551ae27b84f117a5506e0bc91428e1f1c3ca0d546981fe1312a33c0f925812c1ea3385ab0b3e2c1aa33cb010b462f6aa32c04d009607eaa31c19306b25172a30d45b0785517e24a858f0b1151760c9945b07890d663838358a8b719bc15882b321dd51660809174a8531094a14545785160932a2ac02904954cfe390933e8f9b1ad431486d88dc71eb43e646e18dc6197437048ab8b9a22aaa29c16f02a951463ac92bd0e71513e2fb87390876152c2a0544d8e424a2aa17d42f0d9d512e21d84de8c731a942e686130c715126361878090b321644575447916e21dc36743598b1a12841ac54458a1a1502a21c265070d08363ca820ca8831a54173543f8c1a1b3aa1ed1bd032619bc1e251538ba2454aa1dc49521ed50e60c9938ea86f126c26f4575832615d23fcc0ed064a029c91187f8a86b506439c5433a31a19541d354318e7650be436888ea85b189435a86d88f37221c3cd542ba5ce10c42088540a853176c257883f907e21eaa13c28d0499509623f8438a8470e342a5874aa8431a8c33c84f70d9d507e14d83a6a83b1254260488da6162eba438c8711119506e30d85daa83321c44515417a1e64632a0ac719079a1d6aa09c7170eb15046a06817302aa14ec1be940aa81f101c0aa540d8232046ca05c73f0e11051e0148023028e4dbaa04d16127e5501e17d8252a80b03940dc8204a807116c22b915d2695500608d81190e114ffe04580f7227a02dc9cd80d727a7124436393d2a7fb20e43d853fb81f2078410953f982e614f40aa44cb8cba199c26244c38996198426153f7897e12e433847db81e61f6c27e53f586ae0ac41e153f382ea04d2186c30d27a509562fa8254a7e31ef43f2813d04a606d417680d6a7df00cc0778786a7db198c33784c6a7d7164c1f353e982f603e48f353e78e8a120432385f10e8a4f3c9f2c6890c8d139e41c87c689c313842734831a52a0d0a3d2c8310f494f8e203877ea7c301ec03b8572a68701dc9a14013827a004c12953dfa52a0cf29eec343051e0a443a753db82f608729ecc47b08b94f5e03a821c88131b142048780a7ab197433384c6a7a71a6c98c5213806e18543079212a7a3183c21453cf8e8a19229e6c10f02694f2e080834300ee08729e4c0fd22e94f1e2038216a32b19dc8ca53c588d21e529e1c6c104ce181a9e0c277006e01140ae91e0a77f211c9dec7c102814eee08e8708a7731afc30353b7820e04b29dac22d04954ece2f1824aa763179432553af8256003405353ad8a5615ca9d5c3730e114ea61bf8708a74f179421a53a58212068409653a3811a02da9d0c4112282189c21a539f81020314054939da4461ea29a6c12b269a))) (q (q (ReplayFast.packedGroup 6 0xd9e34c86fd06ce1db24adc40f12b5390e239846f1c851f7e11087de9bb337640d4819f1b4d37666d7819b1bb1361e07580f31b0d4ebe3da93aea93b03ec18383429beb37d46c081a71b5d37d60d494b0932f1c0c2a086650cd6137c6d48df31be237d44cb949ca967022c06d54b1835635e2a57c5b90b6e3942a56c17f08f215eaa55c7c3027d52a644388190759529e4d48e66a94b01cc038839ea94301e403d839ea56703c49594cbd8c2632f2a4ec4cf0a5e340a1b3c3670dfa1a642c8876aa92f05bc0f3821293ff01a44ff549183c6077c1c2548982ea04e269ec3a9103706bc3e7881a9a6f183c6654d318b9e174469e8d310c1e34da989c15f0a624a4e09f923d0ab5256e297895aa427183c6634e178c26186c56d4c338c1e30ca706c111026d2b968a1806328fd26a64d48ae49baf2a2c54784251529356e6008c07084a2ff26abc7a701851e7e3cf820693131f4c3de813c8d5b173c2ea9110894b12946ab861b1ab5129630886131ab10d9e252898906ce173c2e88cb11966184473344a593120d9c39a83dd078e199433585cf0ba21a6430686411bae191c23f86df05ae0cc426284a50f020fac6588c051966310c63b86ad178d12962e785d1196230146598c43197631dc5e386a907de12926ebc69905220d9c39a85d10b9e385c3204dd59bae37541b18da6935317444d48613152d26560ad813e93130d9c39a85cf0ba21a644ca898915d227fc8ba821d00f201dc3238ae39cce398c39b8e26932b0d9c39a869929322b8c39a85d10b9e19044ca8e6695c719942e785d10db21b7c19b84810c8d26564ca85cf0ba233143088cbe9353173c2e88ae30c222b724cac5cf0ba2184c30d8cbc91c3033c2724399a6262cea1b3c69906ce26a4a509497132a5274a4485cf293e0e644c9859312e625f42128e4887330e6454786990cda2654a4983671352528437e9497293e38343a5839925260a44172863f15320a1c03b85cf152a23849098573151602c48ce870529214a4e53885cf152a1c741ee8a8306921d5447085d1152e152c2e486fd00fa15ac5478a910e66141c3cc884d0a3e10949458a8a87331a641b394a11352525c4ca8e0d0dfa1d2c9ac8dbf073237ec9498c00a927173c2ea828d04954a4e2e785d1034e4a4c322828d1c160d8c71352938cca173c2ea863f0dbe092c16b8e0b06c635fa4a0c28d05c90e6637e89a90d320d9ca509497132a38343a593591b7e1bf44d4869906ce5284a4b8995293e38343a5854b0c1a173c0948c070e360e642b58c030a0e25045fe89438cfe109494949418dfa4a2a1ccc5cf0252301c4a181270dfa1d2c336807d0ae609ac31f828d05223024172921317fa02c48ce8e49084637ec2958941006a07fc1018b170f2647840a788110f860e6444d8dc4a42713dc2128e429c1b1d14a4c4def9c92146c73149979bde146c6fa49958d3226a4a50949706ce19942e785d10dfa0ad43a4899700f609ac142828f0516524ca4f8dfb1c16392473385d9132a32fc65e8a950402080c909822120e238324cbc9a929421bf43a393590dfa173c2ea824b0e8e265c23e8e0b1c92399c2ec8c07152a325c0948dbe932f1bf43a485cf293e382c7248e670bb2265c4c98f96a9431a6403489ff294237eaa51c3390dbd52861b385b91cb5527e2e785d3086952762409498a92f2ba4a4b549ba446029a4d4c9a915351ab635684a4a933398c72d85bb1bf526a64d48366a9270cdc14986da935326a4a47c66b0e0616324d4c9a51352523c9ad8216a91f26944d48dfb03fe4d6c59e54898dfa1a643b5521b8e0a486aa3fc03d28fd521e38285d10baa0e141c3840304d138967048dbd06c63892574c06900d60872572c5cf0ba22b7e56f8ae90c1e2b92a41c177027138fe4608815075127be2e785d100ce0194322481d87de207444e4367996e0d9c4f74d899b12069c6dd4e1b8b9e174c6d8c47d08692626a41817b00d208721b3cdb105ae0d9ca4386990b9e17444c4921f257e385ca4d86449c2f199436f4989980a0b5c16d898b0cca0ad4a4186df0ba232cc2e78cb1131a262465a860f0b9e17447338745256e118471f8e171bce37f470c8e1b07e203cc11c816925671e545104e3f9c7e37cc7028e3b1ca203c49594e3f81ea37ec71f8e0b1cc64ace1f7823902d238f695983249b63262c34c86650b9e174471e807500f24afc96294971b622a4c6588cb3196a183ca448df91b1604e40d38dbca913262c3a286650cd61c0c2a094889c7b0d9ca4387050d32524c71e922f291d38f64c585cf0ba201cc74c8339241632c46598cb5178e183c1f78e3ca91f524c1b3898b0cda1c142e885d50d325264a47949b04d20e0aa4dd21f06ce1c141438382a91f05fc03e828f291d52664c586fd1f2e1d2aa4bc6fd290645d43a5549386ce1c1434c9497245e262ca4954978cca19b42e782e5292b45b418854938b9e174419783311f2e482c90f549182a20e1aa47c28b05c9275e134838686cf199433589d706ce01bc95f8377291e4b14a44c4df29114b1637e92c4a91f1c0c2b48542a913275c33587030b1a52249ad8b67291b16945a9535b83224d6aa44c5a9290b16ac68549d78cca19ac381804d009601442a484e9140216944eb43678d321dd41ee86650b9e17441b3840b290a487ca44864529170cc436f54858b9e) (ReplayFast.packedGroup 6 0x584a60484581de2112a79c46329e500160248004a4f7014493d55a580e2450a056c46b0159554623895a4a5fb1c5c97e54e58396539291bc10d246d551e0749550a80b220caa348498a9e21220a3c06b028d4f9e0b39404a72b0a4c9f346538ca64e5274cc65f1d31082601a8208ab67119cad954d782c6535aa74c0e929d153b607494eca9c311bca7054bb84da52ea9cfc0e3273d4fa614993e884ab09cc12a53cf85264f3a9d0c47f27414d8e1e49362a6bb0f5c9ae52b58e564ad2ad3c47d0aed55b607f95baa9eb0a34ad353b3851a4eca24bc4972ad94ec614693b0a9df11fca77542d88fa53d29b4c26d26d127fe32f89fe8e1f19d43874d318cbe34c29bfc177026922ae35588aaa6f31a24a1640c781c6031a9b3c28926cd355e074937e974b03d49bc48a58cee2e9244dc72f114922660ac889a912b1cbc44c47f785062252194c0e70652355c3fb55b581ee56d2a6dc08b29b557260ba914286ff010c1bf48cf88ee233aa59c0f72965571e2039448a5af11dc96b516f88ee45ba8afc03f22bd571636380d50631570e1fd910690bf059442f531d86624c72ae0d1ff11761d72adfd123074d4b0e31a92c28c9b19343289392ab7b12042bd520d851e4832addc28905a60d12adcc289048d56de148864aaabf10c4aaf84348f4b11c407a8786815b03bc255842b0f4a02b2adac08b27361b1c06b55b38a5e133c22055b180f601d41a145eb8e4617aaad7c6b9068556b626981d9019156ae35c86dd2b531984272538988fe4e22ad3c5e5049556962da84d309f9568e34786dcab4300e441587950016109aacfc0ff2ae1567607d92c0a1f743ec27e559b8cd219bc2745599851a1794acc82b5049200b49d35599a4460a342f2805908c202b4251824b005a53ba209c41308611ff63fe87d8ab2f026c04c8670ab2b128ca9455938bfa19c2ac8d0ef2b1f0654017558d85fe562e07d9024ab13121c25755878e7a1bbc28f5585a3261b4a969c72125a5204e2a388130a81560e0ba82129443039451054e5a9ca043458943178f4e1ef4062800d02790c3e18b8669061d56062e686a10f1d55fe31393c28ee71a443b9557d87e60304776557b848608caabcd19d057e10443848357005d55de07c929caaeb1c041c2557381fa55c6046913c8c731ccc2a78638aadf1c1ca2e556d816255ae154809caad3078c2c4550b88d6103c267950aa76f05649db4845a9fa133c4225567a3c2218c2af515d89c24504a94915d0d7e1392ab2c4312a52104c26f556388ae4ee422d53bb823e4eeaab0c0812ac127e603b89f8aac3038c054555f8d2617aaaaec40f2a45556e2679522aab308841295557807211ac8f0479f8f3e02a2aaac47900f953a604494e8aaa71d0c8b0555183a253a2aa7d1e1298f1f641034f1f8342020c0778f1f2a490bae1b194c685c30b8433182eaaa9b00ac9d3554b83365322aa4c17d2671551e1aa8708aa8b07849ff5543804644f2aa0c9952a7f489c105553d82fe541aa9dc1a12a0954e623f8434aa6f11ec22d5535848e180c125553381fa54c625e80b6aa5f05fc3a284810aed54b607e80b6aa5703f489e5529882211dc218552788fa15caa92c0ef095602a2a82c083015121164238845104a488ca82952388ca110291bc15b036e48dc09f552182fa547e07c821aaa3b057413f8397827a0e5c40887c4aa37038c25584d3273d54660ef9334aa2f020407180c4aa2b50040aa51df840a477c1cb551386fa1c22a88c47908ad543e04580f7016d54360f594dcaa1714d4220550986de1c22491c28d22912486491892100f9541e149839eaa0b00440545503811a22ca9e2c0492789540600c802100f953fe00b801f00f953f623284cf09f94ebe91193aea9f701c403a857aa9f3104c21954f7801a02a2a7ac4bd086153ce024840f259153c60e18994811f023c0488670a77b041c9de54ef8bca10caa76c4d3038e03129d3c47f274d53ae17d80c2a8eb0a04a3a54e989a20312a73c2f5018553960e5937aa9c707949ff54e1881e17d422154df83de4b02a51c68f294553760b99334a9b703dc89e5339807603f403e44ff88d603a42558081267213fa424c72d0a0e1c4439e88a1109214da26ec415086d0c2e26d84dd0ce10bfe17f830b0ce1536625180b6a9af04241b1812aa9ab00b42288268a9a701dc03c86010c9153461388392a76311fc9d854cf8bc645b23c9c793299b20441c954cb806e057c0228475268d53260ad810d036e48dc09e485f825a217c2ad54c784ee0e4aa62c179026944be03a912ea9870a4c14585ea800b20d48f08005088153061039169025939de01c846d23c1227e44f8e77033e39faa5fc2e305d203fc05b54bd8b6e397a9c5c09323393916072938a9a6319b46984dff81f60d0c1838303070536ae6d58dff1c3e0d946d64d3581ca3672698c2e9271a0b9a67ec159020e04f267cc5cf0ba2330465e8cbe984f17446138d31084a33f4614c60f19f1309e30d861119ee109469a4c258b9e17446128c290c26309a721ce431c8a11ac72b54bb86ca4da2a5cc0f70116035a4c4c989040935fe70f81ab1afd52de01f803b05d152d604180a6a71b173c2ea938ca96305e42bd53d780f24f5a700c0f501ce36726d7c78b070930ce0808175043930be6198c2e9b5738046d7835f1b5538061b083631c01)) (q (ReplayFast.packedGroup 6 0x36258ecb1d02522942b92c6990d76522a9bbc35326ed5c8e333877aae4342cc85b873721255c7e33390f6a3f3064c8b24891a3f22242af7c59722191e0e3578487272d05b60b695ee847b0d341a587830fba08f2b8ed4250db15c6e7d790e90a36434ab8cc0fd27b55c5e151868f06624c6ab00c1932c01194e3a98652ad9f12540c985930b11593e06a9010a91b1ac48c65485ad9e593a5b3cb670b5252325b3d48516cd5c562e78725221d5c4e351867725bd505e3589417115d50ce0948f788caf1aec8a746538ca61bec44b91ff118650ca329c6570ca55c460fc81f50126036aae0d5c111395c3e79b81c720454d5e9ab918ca39b1aec8e6570da16642a428d8f94ae17020407180aaabab1aecaea570988fa15eab83c47b0a8d5c16a5981f2ad0f0a0c19d45118a86151c38185110a1e0144b435703832e06548ce5701a0723ebc0d38ee0adff101c3be56fd9e6e07647ec56c5ad8a0f12b7dc3b70ce15a1eb438670ac9f1a34b2756f989221312b7bc3dd2bad4a96952813eadeb06b474b56f3880e4612b78c35107f60f7497d56efa9f645d2afcd5f92cdd5bb60be821aaccb56f42409664909304ec1c68848add71af430253838e5a4e0c89353198d320d9c98c56e988fa10e2896d12d2b115b9e212851ea523155c38896710c364a4443c86ef11521ce2b72c041007e17c2b71c47f28554a463888425252259c2b70c40724055b7e20396dd82a607e295cd4a125715b6e11a836aacb3141cb2c56d9a3e609848d44d11855a1aec1988d111d660fdc9a08311032e0654130919d23525752b6bc22905c95b5624a84c6ada705442888120ada318949e153218b9a4c8245dc8071175466e1a883f92336063c917818b233902ce24886b90d1a137c80888cf01661312b67d4db09c502ce05880b301ad5b363358708ad970fe4a3156c988ea559ab63c19328bd5b1615383e8ad87163cb3156c18d7e1812b5fc7170ea25af6283965cad7715949c256b98a960e343a656b78bb210a2b03c7232c0d5ad62398794ad671094ac456b182522572b57c6c709c95ab60c9919aad57183420e911a87830ab41fe83c0ad531c043a656a7890e221a8d5c6830d6646aab52c4cf0bed145e39c85170e1d5a8e30693c2ad43013c028860aad3f19bc17247eb84a61fac3e156418d425902b4ecaab2b9e2b32912d22509f95a6e1148268ad331a84309872b0bf11e7e04180eb033a1e7ab4bc109025545a68b48206ad2b00d401c8526ad2733f429b56918c261cac39d568f8d2617b2ae1c2a72b855a36238816b2acd59762e6965cad17458409b55ed86a657b2b44c49b0b115a1e15782ab005d5a162769588ad074eec0cc56818936471ab3fc4032675200628f8855100159f62e686ab110d59ee2868708acf31aac3c75677805a10b4b03567583020eb2893c711224d5876388961ca61b141c98656618d4a5982b39c6c7093619c2b38c4250e1d59be1338382acdb099c1c355f9a78657e410c566b908e53f2b34c1e30425599e36384dea24f1cb4893566580ee192ab31d45f2bc244a2b30c4ed0d9d597e352861b0cea1094276870f10e21b3ab2ec733112d596e127838d070559662a78522acaf11f42185655807e00ec1705653804e00ac0cc565188fe10c2679c6790cea33cab27c491098d4536346914c9ff752948a542c5814a1a1c1624f8b890e12ca75ccf8b1ff6068475c564d9f263b1c0d39020ac971a1c4434fc1851e0cea788cf1103b23f02b24c1ad20413c3e0e181c71df13bde77b8fbf03b23c3a77bc1c3038e3bdab23d643035a59167a881d91dd1590e73681d91d19473e35291ceac83184c368563fa8b60d641e1563d8b0e1624383866f078558ee30d8d6eac734d0cb0b5637a73a031ab1ac08f016d58cea5f808d05d158c61ee917cac5f12448e3562d81fe02f2b15c65d2c53199c26056278d2e47a2b12c6270c0d44061fb9100ac47017442584fcac4301d4b0fc07904255876396854f0e79114e0288453005d586e1428268a5a315dc29f92d09ae7183c6b9561982e60552b0bc10104254c6e173950f26355856026804b03f151b6a94911b08f651b2b09c193116322c43378588a6574cac61b51d1878a1c249dd819723a147ce18891f306315846130830ea8db51b4324911aac1f15dc0b9817f071146b68d68268ac1b1c4431c560ba8b60d641e2560981aa07dab03c5f128da091ab02c351268214340cb8513117e098401756038d1a1ae4248901109be536c46784c4a38f1b1c8e35601855a0ff41e255ff89221a3480894db098d57f676490032bf7023405d55f9852611ec32555f78d1e1b7a0b8c17102a957d606784e0a8c3064ca3055f39e660ddc77f55f1a55e037c04a83c2abdf043c0aa55ed8556098411955eb8cfa1c542ee55e9892a1622af3c5870b121454af2c4a1005d578e1328232abc3144c24f8584abbf1a3424a92710e0619c2aeec6b909c952a63aa94a8a37f46fc33495c2abb74b7cadfc8af0caa56faaecc50d2239575e1539106abab0a8c3478670aba708649e195d188f6115a437c68f093621baae7c50d24e157361a883c2a3a71dc433091d2a86350c436855cb804a0a94a5f47f387ae0a6418e910905861fcc45d52dfa5be4632addd41523f24c9a982c34907964c12a0fc3490792507a9dec159277928860e28a20a983) (q (ReplayFast.packedGroup 6 0x4c6253cc5d12cf52276891889c91a7469c3b5436982520f2c1b446398d6a18e2292c711084a1492454c0a51cfd228e3889658914319dc3ac48898b964c2497b484f889e106a40fc04100761322404c4950b26469c941470f8a1a16348b284950b2d195e97c88a28c731a2453c45258c3650d4387448d8eaa0a6c2464517892a164c902448d890e592a211c711255910160c9835928790e8e30985f686b7145c292835b0746101465186a30ea6186c33a85cb0e22141c2a79127091a22a445188a110f221dc42790f32ce21c3c2ee86d10d9e269c2d28423044603d427e85a9108e210c3f0881f07ea0c74444835d0a45101629285cb0a2e186c1ad83a30ea618e21d1c3a3080a0d6c28b85250c3619d465d8c43180a328cb788b97265221e432b448d8e22123231cc711180a328c1a4848d8a0e4e0a202c3a30eaa0d6c29285171976328c2468405178e0a74353861b0cea172c89388a910f2221cb38870f090a31dc20e86971b6d123631c835b8e6a145c36585250bae234c40487290c362a4c6218c0506a204a41ad89a7091a0fac5e3943d268257e459a82171c1a19040e48f7697ef44144d348d38a2e202435187290a4a186c2eb87351526301409483cb06920d6c5fb89a7166a0fac4694b1d8ba219047334809963a149428b83a3197620246c14db78b2613026d7cf951c1a400a58ec7550a2e149433a85cb07462a4c65d9295178e0a743538c0507960d246c183eb074e206443c88872ce2121458e4d83a8921e0464286672cbe2c76902859318ed0b0e92b82c28df70234a9645258746360c1b386990a2e2a4c6588daf0e4a1d54602812907960d242928cbb0e521a8c5fb928b242e2cd463b8bc7054659cc64284ed1cb23eac58e93592bb2328a292c3a3180a0d2454983cb02521d54392898f13160d9c34c85170d961c4439a968b2726328c2b885070a9e1cb46db86fb0f32201c426836b265e14929c9c72506ce1a64286870906aa0d4caf285930efe4b941be946d0a91360e6c18daf87461cd45498cb11886173c392869106a2305465185710a9e1cb46028129272632ec6d78fad118638342469341178d4e4e62185cf0e4a30546518809289232149f185a71669234e28695d922f6054ca5693590712234c7d84d8387420e8c65883df226518e628b86cb2892480c31c45178a2e360c9c9511587e646326c1d115074632d46218d832dee0d9c43783f9283b32142d58b349b070e8c3458a93131e262c39485d70e222e5c6028129226a08ec63b96cf092a164c59a8d83283a32142c48197032a38341d9919d239a2f1c957957ca83b1ae4a4288cf0981360e2c98b970d020d44880941d178e10742468d830bbd445639483a3196a2a4c88a8c0507960d24b929217178d505e24a8593234e4a2a88ac3a107be2e5c14d8a93079e0e8c3888c0502520d2489a823b06d631dc4019115224659d29c9ccb523ae32ea955c72d1639145e28b83a3196a2a4c658868b0b9e1c949558c4306a230546028ca30252160c65d872d0b9e36bc46185a5091a32145e3849b239936be2a785070e2221444368daf0a494aae1d18cb5078e0e848eb8cbb180a0f7c9479725178d4a3e1a48729242f0fbc358829d272538fe2d28c849b5f5aac8934c158a1a443a246c6b1131e262c8c683eb07e612325fbc18307e238fc8c645178a2e0e8a58ec7110a0e153c3cc92168a2f44cc658435b8c3619d43948711118a230c28b887910da17741ad873a8a2f186c2e587290ea61c4446288c310f221b428b88968f371d4c2e686a90f352b5e078953e94f3189436d4a6b884a47bc94792fc94c71acc243878e91230f4444892aa90130fec62143a3874632e23c2d22702850e8eb9a83a307d61e141fb8cbb178e1ca4358918d11821e24602930b15251f9e33482e68f0b0e8cb9a871119761ca4aed83eb18862cd454984032e62505c5e346579152449a1d1d74907460d444c5898f091b517459a43a3ae925cfc38883a30a0e153cba2848d150a2fdc985848f82525d2a246c71107de1234946972d2e622a9c5318a7914d60f34a0a87f10cee2b5456c85cf0cad12362a785070e521c4445a885110b621b4b0e91270b4a183413f852302c62c742468129176630541c980d50936202489587bd08765a4a246ca7914d60d249e196bf15ad0e8e6d78ca2869b1a3c172434b8d5217341f791fd07460d341a58887091e123426a87852e7622543f3827304a55d363839377093e1632ba5c8b510a2148aba2cdaf2e895d266d7973f0b52328aba2c7350ae2328c2a790c09b5f36bcba28351287a2cd2ba3c42d08350e46388855907221cf2ba2cdaf2e895796af095e50b095d166218b35152630141f183d32bb204a4ba1d3591f2936beb9f95db06a248bc6d783f32e82443487c8597032e06544c58bc7233a44049e983e8ae8316ac6424dafabb60d445498c0502523e7ca418daeabb7310c388973f0e52576c602573fae6a32eab9ec68f05cd59e62e69678ae771aa42fd5739839206baaedc3f1079a0d2432695db28295cd6b9a973787f61dfab9ac7110efe0fac2038405188632e45498b35178e0f4c0c1829d250a1d72a56c543295a1522b99c29d07595cc61e9875cae5f1254902572d87a24aaaae0c3cd2b815cae1a49309282918e63888cb5194632cc31c8c84ae530fb4add572781f2) (ReplayFast.packedGroup 6 0x22e43e78a99193606bc8d9c129181133de683933d1575307e02680510a9130462d58c112e5a322a608d5cf0a56307cb4e8c1119ee46cc9854c1f983e1a0c8da8cc4afc73054b8186f4a5d744fc59d4b1f8fb2082a42cd2eb199e2dc42cf8b5721f229540c08859163e22e41ec87cf16c204a41cc81aea5d7333c2d18cb49a8f4bac60a4b69afc62da42d18d46afc7166c2d48b70afc344fcbec8ccf2fbf32a42d48b3a9a1b34342d485a516ad34365b485ab1a194c5e2c784c2a27f311c89f819328ca267ca31513f87f2311a11bc42525b5028609495bf11721f3c0d880a1014606bc45a8851116e21e438b8683084a5e3c98b92db0a5209e423a82370a12142c0b4913eafbb1a6c8f457db86a61c22becd737188d338e3418ce2afaf58fc1ac87670de95f560938794a04f16d48134859a6162c7a2fdc8590bf525f64be897f00f95f4e269939eaaab0144aaa481f8cde198c40f57d1a94a4f6a1e8c3d105360fbc442c6b11109578eaf185e30c0d5f3e0948fa0ad9b0e0c0f68386a3031244b574da3814a3b1241dd7b114f243dc250974c8def1ccc8c046f5ad9a1632329c5070e62194a376cda307591b9e37a86e70dda1bdc41d57798ba2173c3235391a596491498b4885910a5de43759390aef346343728884ae4b5c94bbc95c4af9b0c6c8e756db8cee1d6aae8c71f2db5196e2e5867f090e196a20bc60b0c0e105cae857cb8f9e22e28c0c6ab23015f2638f812906d556fe34192cc9cb343cc8c74d61811a00ba326c64d1cb256fc3ad4d53af4a35842a68d52af8f07d404981f8af17182cbc58606a17b16e485e57978b965e5abe2c61b0c2233123efc0470fbd5f0e8b98b2eaf831074bde46598cfe19648f7531d8d1e4c72bdfc1830759513e395944eaf7b1a34bddc4950b1e1302bd5d7ab23dd4a1e1f69286af73420c2ec9048af6f03ec1819686aaef0784abb57b58ab21cf40b18528af6705bc2a157b1abb245ec23c88a6af5f257c49a88bd11bd5eb664785a519594bf62a792d9884a4b2c96c92fcace359c4bd5d245259544563589114af531ae426f4203840606baa66d4cd0f895e9e24a912921ed5e962ab835aaf47113c26f57a18dfe1502b9fc49b2bb920fe243957c8cb320fcb9f42b98cb20ae29a7c0ff27454bb622a938325da4d3c0a891b6af3f19bcb5644db8cde136c18c5797884a19fcbcb40b38166580abccc5072f313d7e7af904caf3b1bfc2a4579b89364e3c0f595dcaf33153428f579789d644b2971c3d303064b7c37892d489f3557497194fc896b13e425a80ed0da55e4633a84252f224b2aa56c5cb07a252b445b87f0af2b183c45557938c1e4332bc8d1992d095e3e8f792450eb55e3630796f6ad4b1534845565bad4a1b3a39dc8b510da22dc8fe872b0e161c042fc965b0e75453635d914caf1711ec146864aaf1319dca095787892a1632b37c7012cdd1b5e36b8670917b1ac414e83ef07a622f4b9857858dfe4472b9dc049008e5ceabc1c035007214a2bc0c44f0a915dfe95e92caa9171a3ca4551cd8d1a473288bc58f222d5df639586770c265142bbdc6772d3221643ac57798876093cb9d4d698c26183c6b457778c661b8215cc2b909655dd636184dea533024c94c577389be5dc623c845aaedf1a2431986d8aedb126cb92576b82523ebabb4c1292ecf10947d2576582fa01f423c84e0adb704a4b6d47df84da1f7a009c7c10fd2004abb1c081018556be16b959eab1703ecac595af01b95d86390876aaebf1d0c29d8708aebb422c7c6851b21055d6e81890370a363de2097c165021204babacc60d0bd95d5e011807102694bfe15692feabd757ac92292f6aeab0f346074b1d8b9e2c72b98c7172e615d4e23796b6ac93069cb2456778d2659daaa8c0e92aa156b607495acaa8f0224aa3414780c6051a9f3c19f27cd4c5e38d9316ae771cbcb9d56f98d1a5be28cdc66d233547be38d91ee99e719dc67955e386a6578a994c68126514fa602593e8a79f12049e75111845a4442ba8d14900fa012c270455d82be1572abcc0512af15d3e039864aae9319fcb9f57238b225054b9188d2a82b19743bd464f8c9e5052ba2c6912dc95cfe212971eae6b22dc41e971ea83318442119419240d5cb624d92ecae4b0354895512d890e44b2b8fc4eb2b1150be3508613285d5bde35086ceade3172c661542fa85e481a9a6c1072699473e33c91ceabfb0294afe56cf8d161dc2219c41108655aae30694818d1e1aeca4056a7819e040ab49c5972d1159d627b86790da5596635186ce974f19e45d353118d724c42949c15f2525592ea8784e4ac5308a4a7a55f98d065a9aabec5cb0cfe55f2aedc181271d55f63aa86b1053a221aa56c755053619ec4434cd989e213dc66c54858d1e126c35c8eb11d42137c19b9148a8bb15dc346848108fa58a48ed531b85464c6a8e9c59123a5510615186bb06620c42097d303025d50f630988aaa86b1a2c75853938b2232529c1c4550a914a6e2c385890dfe4a6a16ad65308b10b2616482d50ce118ae0d28eac889b18ac35a844d0c094cbe2a585c69003172c21288008ff71fec192442d8d264694216802ea63310ec29b52f98d7e137a956c2a7288110b621684c0a50b0f54162c299063a0b1292bc3d32e62060c94251a7ae3e1dea7bbc5970b09396632692de9b6f17f42a44d838d8e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e841b691088caf33542e78cc30e2a19f42e88cc90bb60e34669865725691b7666a86dd0bb639042e78cc317421ab4bc146dd9362373c8cd82390bb62a7c7208ae51b7a199432f86ad181e27fc9b28df91c66069c6c590a10db9373e6268e412eaa0f8c7194ae595ca176c72086ad1c12173c6618c0f04762e840998ddf007a466c5a089ff0f1637e40db8dce95cb0f8c720866d0e0a38cc95e8ae507864e6666a975518994af672085db0d5a3824719866d0cbe362c17482c11741428607f82d72b5e0f849a08fc09c53360471484ab1c593df633e978e9bdf37bc6df4de39d6624ca6ead2bd2569363e14382688bb726c4a0c97150bb63df490d8e410cda197c60783e307d2466c1728b4121421e2c6f18d8f1baa045ca3e4d8f953e07fc65d819b037236ec6c7858f2a1d428638285d10baa0e149cc83b307ee09a41438df91b9e06dc6ef4f7d8b9e330c7be8cd48bb750646b985db0f1636ac60745db9ae6506472083c707d20b5c3c585db181d38968508da88bb719ac2e7865f0ba638942ed8af32fc22abca9c84c4afc3173c570867d0e325e3c56345db8cd6173c32f8cc319aa19f438a92cd116e21e42ed841d098a31fcbc78ca0ae2b08e42e885d52d3a35cc080816f2e2a0a0c13483312fc20f949a081df04255f8611c969d2e2a17442ea828304d20cc46b983810cda441c66a92391c6d5c56b4e8d7302de1c141c181e72c2d5a7611c95a98cca197c36f541984724e34a4986650cbe1b6a91ad1031ae53df6336865f05c6303c2efc5df1741381e0b782128bbf0f5c91a436d916a201445b88790e2a19f41eb823b1c0e177c1b6851b1941390611c860d1b0938be0ff8a9e9b0b199432f86d89ae71c142e885d5070a1fdc9cc4a6b9ae635aa38ec6a10d4a347a2e4ce4b1c8212ac6c24239999e5c547338ccf14d656a4b4e87350b9e330c60786752832174495b874508c211ecbf082391efa0d9c66a8c0f189a0f341a487510b9e330c38e89af136617446648a9f07c638bc71597e713fe172445792ccafcf38b471787510b6637ac07981690eb6559c45a852d2cb93df653597a1199e5a741ce89b12832466c10985cf0ba23df495b57e194d61ab470545c98b9e330c38e85d1199226c438185c9223a466c6578c4d0e6614b41a48798ab53303c35685cf198656a45d05783981e08ec704541994d6333cb8a8e671976173c2e886410e8a5e849ed949894d71c142e785d10dfa5e0c320947b0e965064240838714d65f82bf2ce0b1c3a0af46c657e199765f842b957e39c16389c1b18dbeafc31994335853d02a6137cbefcb410b423242535c5d10b9e190432f8a6b2fb31644bb04a6b8ba2174c2e786410dfa1d2c2b295390a961834bec858f14d55f662a5866b0b9e197c2608a6b998633546508caf18fe1c5453557b58e061c1437e81e703c649e2bd0c5cf0ba25e7e03a80730c895e0e66786fd0e925a72b8ac5cf0ba2330c3078cc8ad8b2f4418e8ba0ad631b3470e569d8b9e17446618cc90c1e2c72124c5cf0baa0b441448248ac7b19943368403290e079418a55e781f2084a4ffc9ff2295572e2df8216ab5308ec70555878e961204905538b822e4e2aa0cc5cf0ba21bf432082870e964cf62408644a6575ac447c52eba65634fa950c6630cd21b6a5bcc61316f12b5e56b889895cf2b9c578861315d94a060758161034e0812935c6bb24d544fe7cf8f8d05ee3bc287ec1011f8140ce1ad8cb69abf1f0c0a14d5da07216e487243bfad8a0efa6a7c02d04ca1162697c65d2b5134861f491009a2f1a5431385ea99ef4ddc3844b7b8d061c34309944725192dd631e863f00f92da681c81a7033a3ebc8a1900c94773d2426b90da946f1c34bbe4a358a1a152250fc50d183d138e35c8051009612442714a0d9db640240d08faa92471c8495048bba50240ea458c47909bd2166af091292bcd1dde314860486d70f6498588bb06d5101601f892287635f646238777080a333c1d88d4f146a28dc2d496cb16f50ec61d888592c7a1644458859b14162834b1f48b1943a287cb1f43b187622da4458859b143a287cb6548b194162834b6543b18b220ec442cc1932fbd0ec6458968907625ab4686440590b228ec51c8d7516ea0fe42024b75947228ec2868b750e420d44bf14b7596fa1434b8a8d6715da30dc69f812916ea357cae7859119fe57848b28425086e38347d04b759a7e332c2d08d21221a5cb42c98d6d19fe2296395941890b3143442c88a5093643e48de8195032e33dc2d18b7b093646f48868593169243e40ca8919032e246c8ce8b610a1a3044665972d0e523314a0c971516e933de50e8a1f1aba34bc8ce835b19963046390910e914b216445289a1af3e46f2452c8a516e2167c5ab48a58b4616ac68b485990b216ac4528ccc933b1a5412195ca914b14349448c8a90b321642c891f9167521665bd8a35146e5b2a3bbcc472fb244fc66797e110b24bac2d58c1107d607540e483f30eee267cae7850d183e582c0ca8197233a305499e91a92bca00bc64d88a5054e575c1e38c0919162f2c63d89a115322674b3980a10d2a32fa452c70b2b9e2294afd8759116a22e4428886d0f9e40cc2278abb182e0f6467b50338e1616cc28697a10836152c2b285bf083a5e0c66590351d5a40ccbda95870e7203bc13f90fca67b1c2ca3783c70eba) (ReplayFast.packedGroup 6 0x26f40d781b103fa072476584ab1f3126f6094893e926700ec02092951bb624cc2d485a313fa43e48e0910d129e060450d871f1be6288c6f389bd2df2287447686771b9204a41ec92cd1c030724be581ae9bfb0f3496a4df38936164c6da8d83137a23b450b9135125d24ce94a8ddb09361b1c512859d142a43e48868df30b2636d46c189c711f225745159135126537ce0c09295144a08e451f8de7138e453c49988f9268a0f6c0ff88b90f9e4cac0d74de78946165a6edcddb0b56168c4ea4ddb93ca16845124dc98cee46d26dac7252e89368694a89b09b2b1c7c47e49d3a52a274c4da4d93809e0134383838a9b0f013c025866f0cce0c624e9cd87143e25e42d289869223274c48885a51215274e2d485ab13a5361e028804b093644aa6b9d56109a24892617c40f00ba20e49d68440985b0a1c23d86010c891ff63fe820a886711dc2194bb997a22b061f88bb8931306dc0ad89889017489c10247e3a21a054caec80d522ed1f768198ac0847f19fca144215af0e165a02bcdd100ae08fc070880b185a08543ee803b2b0e452a3eec057047e30b410a817b00aa016407086650cd61c0c2e885d30fc64f6c8a585b30b7e06d488e91ed09ca1cd422f8dc702861f0c3e3883510ca157c3ee4c2d9c921074335865f0982543c72a80e91b411eee2df821c8a23392420e8dee842b35cc4058057047e00ec07086650cd61c142e886fd0fc6022c3dd95872736035c2888215238605f40a3927b09bd1446332866b0cbe17442e985bf0a22137cb0f845a9017522402b47e39c0236540748e188fbb3924726950b1ca1015e11f80570e061c143ee80571be6015c07080e901ea364c6f390a11c9d1f766f980e901ea364c6f387bb0242520c6b947bb807617542e992b6847f36340778e5a841305d410a40579b0e37f4079805501c2392420e85cf0ba2175437e803b26ce30bc7128e050096022c91f8e2d233a3844082823f0bb2395c02b87e31bb61f7488c96b1101636d471d87bb06ca06ec408820929a2388c9ca94ae8fc717542e793671c0a51fc6da94bb056a567a3eec0f31bfa39242ea85cf26ce381411f85d91cae30bc91f804b0076022c8ce80e10e061c14090838b052200ec38185d10ba60c1c6169537229205e42a1405781e617546fe85cf26ce3814617923f1c220884025803b011646740828e2500aa015c07087dd0fc61ee440593f11b91202e716803b28e508fe07985d51bfa173c9b38e05185e48fc7088221009600ec045919d020a38947168055047e1f743f187b910163724a39d365223237646da83650255202e02a805701c24fc211fc22100ae08fc15a94728727202c1c94e1580aa016470a56b183e20c1c06b4e159c2a04fab4ec40f08811fae3f5813c9c2b1f0c41a84409bfb03c40798e1884f309f413f82791bfa3852b34c46523c158f623491e09bfb1ab46fe52b581f6428291bc19d246d38c60ce950495870a4c8f34ab1957e2b0c21f8ab09bbb37740cf8e30a233013495a4d3788e213f4908855a9a6b06e4a7447fd8ffa0c92617c0f31a69306e1ad8c1a985b199433584df296530962e88c25185e34dc30d8c2c9cc704349494e4fa47e1c141c54e499c92386c332866b0e06173c467854109be393c72d8e63099e4462ac3c5d50ba6012c045802f0e061c140f281e1024130be2e88c2f184912962528cb6ab0719942e7865f0ba2190432b86dea69b05649a6432981020ca2a8fc681141154663f687ae8a4f141c29354df8d961912a43c0fd02fa084aa3ece672d62396aa0cc063043944662978c829b97446444c4dc79b9614bc2988dc69b97393429a8dcaa73b05bca8c5365809a045c6b0530f81fa085295ec1df0429392e26984d71c95029e9ce80a68dc71b8c0c345458e0601340288544a56f012c987439584e20e52252c5cf0ba2129295ac10f2339450e03b9142a4b30794a8f51f58ab65e942af48838e0a220ca4891f49107220cb1e82169ac317542e9803b1ac148fe1418303110548d604180ed014d20363eb880d05d7058c175516b85ca0f7a850c30729bd3df607e8e4182f659a2719c0f92295389604580b49a6f184469b4e1f8da2464cb6d4e098dfa1d243a5817916e937e6335865f28d21314a7f80b49be3173c2e886fd2b0e1d226f2c0770425377e07c95829b5b1f4c1024d7f9c3e37a40d48d7f28fe36b26ead6c5199d36166c28df09b9f05ec8b54d859bca17d46fc46819cce384c2fa8e4e8bbf399c72485d91c15062e0c5818f23390e7638d8f7c86db0a4c2e785d10dfa4adc91f95a8847308e46c282390cca197c36f8239073a18f430685cf19860db41b38ba10d0226c44da86fd0cbe1db41e38c0f0bbe2dd47cb92349b4f53fc89e4d8b8902195a572c78b1ae527fe71286dd834e06746d3465785225de22edd3db043a05bc10b8077290d0e76b4e839d1b0a08e21cec5cf06da174432f86fd0522191c03c84810ed6164465d916b29310db62e785d10bb60e346618cd5199219f438a836d078e0e746698dd50eb50e761b683c719aa173c661867d136226d436e85db1c8208e4332865f073a2dd460786df0bbf0c6c19c833517422f4411d9329053249621b6c9b119aa26d42e78cc30dba176c11c86570d5a0e745ba8c0f06da0ce42ef436d8bb6195c60786dd0e8a1ab466a85cf19860e34336865f05c6)) (q (ReplayFast.packedGroup 6 0xb923f1c425014a3aea322ce7f1eda06747ae43f581aa566cae243459b6a264a161c96b1b6a25b2101c72b0c26481a100c06b00d201b4037897c8143020407180a72ec5007600e9681014100764e9807d003a0284201820102a61914101917b08b24f0c161950684030d1410089d300fa27242d289e8868b08044e9807d252a27ea100c0a10806274c03e801d0402054c1fa8203068a007420181530c8a080c2b2839e8f331c6c4a14645870a0e24383826709ab11642a443f58142080420187e3040202844e9807d01aa100c0a98ae903f10d162bd82c308b245ea161d3c304ce1d141c4420382a6150c7cd87072cfd080605089d300fa00ec02092950402080c1a282c307ea5be426a89e50b325ef451244d580760104b7c859b0b4a5ef44ea43f5938e1694b4089b68587274c03e80a10402080c1a28403003a4a541fa89c7138216944db976d01aa116c9e182670c1a5714187829705460ab418d894512520b0c4b043f593a601f4050820104060d1400e929507ea574c22b864509aa1e6442485a513b6183c4ee48499472183c51947998f3227945198599087e28942c790dc8f331c6c01d80410b3616944ea89db13ba12542c786a909921a5c34d89e1125657ac8ca82bd1dbd135651685a513b10fd6b1780a0868b100c00e92951376280c1a293c304ce574c30695c501aa0a5c15182ad061e2534496896706360b0e99483c905850d161a28a0b1406285400e845b140e1aa4322860f2c5e0d145058a15007601044e7859f092a27f42c796c70992259c34b869b142624b4a5684d521b90d1650a803b00825be44e7859f2f7a27f2101c2010142100c4e9807d007e010494a8db5040628544dd8a130d265b942f687230c1a25345078345140e19243548eb30e76442449643458d265b943918403073e59ba101c9d300fa08040508403003a080c2cd85a507ea4f0c13395d30c4a571406a834487eb00fc020879907ea1c8c2f886610d26471c4db43f5807e010432483f50bda1a4c4db479980821a2487a96e520661bfc1fa9271136d080e01d803f00824a544e386932dca17b437f8723147a080c32496f913ca16649388a2484071c0420182192cde4cec21d8848840302844e9807d04065a041004345861e0a8c1a242019b6a100c00e803f00824a54ae988a9142a273c5098a070d5e08045058eb30d1243d449696e50bda283c3cc894c840336d450986830d5e00fc02084ed25962dec45b8201141d22a600e84572ba600f494a88a913ca28cc21f88c9147213b49958fa6919336d451f80411d66378c34490f52dca15dc51e895d0e02153c1eb960107ce42b2454c5a512ed1e66306873b22110fd606a801d007e010422d91c7205a1984b7285ed0e461922101d29513a601f4050820307ea1d4c00e845b2eda1e644e78a03140e121c212867f11523acc49688c92cf221cc87f894c91930a5c14d96ad12cd22a65038a03139e01043228a0b09da5e4a3ccd29513a601f4050820307ea007422d80410b4a141c4ed89d9084a1c6c3cc89dd0c8a183c864852f12851e662d289d9084a3acc495803f0082251c11d905287eb007422d803b008228545198a2b084a5db44f2843f1da60fd46f180a511f10fd64f28041147213b4863420388060074360821904ce574c26d91c68143274c03e929529fe540449989210ea622a4363849b121a02840aa890f0b361cc428389131446241c1fa891504061e6447e4203803a080a3ccc5cb1b2a4f0c133860d23de21cc3cc834706920e2c1fb88fe87eb243c3638db5123e0fd448b93c32afe183448e8821aefe449a1fac01d0be6080e22d84de84031c8c43b943f0bdd02864868d9509361b1c464803121f20604101891f0402288c48388d503321a0c88083c70eb622e43e788fd025202840d88915014a461c47d4203a21a126c2c98db51b06241c48a88fb11aa44d447e4201a382245c87c910d0332244c3ab86a9030224346ca88c9007600c402082ed074244041e3859711aa4c94b7c88b71172246443b87cf1b9219dc47e8129035e080c2dc82010d9e0fd430b861523c220824b1d7a52ef922a6484890d1152247c2cf89130b2223f401e976b11a922a66ca859f1226169448795cf120e1a0c4549341220206041e388d50eb622dc45c88770f9e23f415688c9007600c401f8129014206c448a80a511f63acc34a82e52f9a2462454c59f12261694487819911fe1d5cae789070a1a00f401d803f0b1a198433788d507a623f4929812911f60f9c454493393a601f494a94ff2a0225f449989bd01b225bcae78963136e16ac4e3496f92de16ac2d38a1492df27942d489ce92c725bc2d588e51bce278450d896307e2060c6ed8946943725bc2d58de713c21a0c38b88e5007a4d0488083c70eb622e43e78a1b0252251a6f3c96f0b5624cc02085911b6a45944ec8199084a0fdc79d81dd2171376e1a4871f0d0637f24b7c933007a010494a932b12de28fc2c88db51f421094515496fa52a23e401e895d265656fc1ec88af1172448c3e78a1b268225bc6d0c1832e724c1250dc181033206bc1fb81c703923bb24dec9bd13a601f450d8da0944700ec0209316943716a44c149bd93a601f44be89330a1a4a244d689d300fa25f4a8094ff126643e40cc88df22020f1c38b95cf21f206044b986830eb622e43e783f7007a) (q (ReplayFast.packedGroup 6 0x264c1008972858701b4035821b073e0be400e801b00da0d441fd8383240609a210dc21b05f20fec3bf82f884370be400e8069007600fc036821b080e5bfc245421b9206005c00c819900d601a4020821b05f251348b982c30c960d140ff898a8c97010447685a111c90d1601e803b03063a9c7ad8e97068a3fba161c0410eae0b0c4b488db12c225940ff84251d4d13260ec8fb289171e041a1865d0cd245aa1a2c4ab09150be601889b0840336d4036806f0d96186c32588f88083237c1a28041003a00c4b91893a808300c41008a3d23ae080447b803d008227dc17c895902521324bb389c489931a6400e8069007600fc0368595103e243217cc20111ee332c4fb806d00de36d4325801d00d200fc020833f12620c7417c89c50b2a423484085d9208d0be601d80410fc508061008031136236d426491d7084a19fc00e8069007a00ec00b801b008201b4037864b22e6036c972826911c647bc7d18e471daa3cf4866906b10e623d447984a705f25602471c61b0c2228ba264c77b12e6199c32e803b0082165426448d78d7250da462c4252f9d08f66da803d007e0c7411e8a17129e08ec7bd893313d908f66da803d007e08f4514895904763dec48789f6847b36d401d804125a608f4462823b1292235c3f18944918b00f401d895111e227cc4e08129014a39f211ec03d007600fc0208eaf20863dec24580a5047a23c2245c8e3137108f621280a511cd00c649b8031047a267c4628927063a36d44c9801d00d201b41a1803f091624fa47ec4f72089231649b8031047a231446f898b003a01a40368343007e59548d1893f078e257c2ee87310e5e260c4cd85a30b3e240c4bb81530a1a4e0a46fcdb5132601a4036806b007a010403792d312fa25cc2128fa5120e24fa462c9a50e52237c4628877003a01a40368031068608f46da89370d6200fc4cf89930cea186c368831d124e59548d1893f12be0f1c2ee48df847a24dc88a948d12060fac1f7895f1342260c2cd898b0b22584a02fc1a11ff900c602f89ad127e36d44c989190061232e01e803f06be0d847c145f9807a00fc82583651f1d17761a49216891708ec824403180be00c44d6868b0916259c493448b926e122c49f89a506921ca490b83cb11bd122e018805f135a122634582518e421db2018c05f006226b211ec05f135900c6493803107ba0f1c4af893f126e0d2490b8729134900c649383dd12be1a2c49387cd1b6a0f1c01d803f11fe0b94950860d122624dc1f786b1053a1de4439801b00da007413488fd00621cbc4ab89c323de27d2018c93707de1ac414e93970ef221cc018948d242e2314375834923fa2514465895112aa122c24485dd0bf2094411e48ff926e0a741f7868b0f9a0d9c6da83c70d6200ec02082cb11fe1ae4b7c867111fa12149cb48ff926e0a741f78db50d62244c47e939711fe485c1a48945090e251a47fc72f133523f600d806d003a09a449b88fd0692485c39789570cfe270a47ec9450cfe254202fc05f126d08de01f80412d1d017e494805f11fa1fcc11b88ff129a01ac034803b008201b403784950b1e131433186932d5a48542d1891491fb08dc47f894d0076010424a858f098a253c33185a32d5a23f24a6c03b0082130a494c05f0d9608dc47f8917124d24761e68884922f0074034803b007e01b434d82a7121b0d0c172423792e6237c49f805f126e08dc1f98201259622dc3f79285120624a44938909854e5ab211bc05f046e242448689f7129a269a486c973046e24a4484805f0cee4b2c45791b521e6269c8c78a310e62283c4d0891d0b565cb44ef49098e1a1c5c4fb423792e608dc460878925962524adf88e6846f017c8c791b10dde1cc44c1892906a2017c4d08237121a245c2e88d4714f224243919791122908de49485ab046e27d44e485d11a8d08de4cd892906a2017c33b85d11a8e29e44a3872313b208dc4724937803a24d2494c01d126a017c33b892907de25aa494c93712ca4b2c4579123125122161f78884926f017c33b896107de56ec4a248ff91fe017c33b801d126e25941f795bb129125b627b90e492d756ec49f4967a96e0a9c4af47778d6a1dda442c29d1109017e100899f00be23fa494c95f12ba24fa47fc01d2f5d017e02f89a5127e23fc9659109124e24a415394b7078e4c9247fc729003a24d401f8041116a22bc43690f3222a240c4d0898311fe449c344975880bf007402f88af21e6259c49a405fa596017c4b94967927e010487a896711ff00ec02088ff13265be44b98425123e3924437892692cf26844b3872f222a240a4b3c017003a01a44d080d71206168c2d589672e7e276a4b3c4a90c5247ec4ea96bb0aca0de43a7495d87de4c9a02fc75700bd24a6346868f1251255e02090f50952289a4a6d1831141250e306965891e723cc0948954926704a447648e391c604a44a2491f884a247a02fc68d00bd24b60a9838891eb255c09488f492571a2cbb0492182523e9248fd109248a43fa343c68723d5246611d806b00d200f401f806d00de25f446f81291f05244e34b803b008212542c984c8921f04a447b49078252237a00ec06d00d601a4037801c91ff25dc2d2898291f7011495348f98076010477190d50956439a45fc2ad26820d448e082672b8a22fa46ac5cb2459232633b875e9153073c77948498d36) (ReplayFast.packedGroup 6 0x39ec25e8f7e92e300cc01c8ec9216a12f4854436b8e320daa49ec56524d1249682d90550bea40f246ec08d03311b1649286c511ba0f6449e46c5924a00cc01a897b11ba1c5c36289710d0626443ad8975116a22e442887cf2d2a06c428295da8d8b25ec46e8717133200cc01c80350b1e573c4c0852710ae1f440d881812d12445c4ba85150d8a10fc09b8fa893231a0c51791990eb524964d589a31322249434c97d8932325ec9698721006e25c42c892c70ede26441e382c711b928f619c86e094731a3c9318a291d4128ce107821100f928c62f2901293cb1a6c24a858f26d62792517c03300723e2a00bc0171c1128b600b938a8317005c0c54a2b802e5ed21b6c01706d928a600b8b74944f005caaa4a25802e33da511c0172c15287600b97d69077005c41d4859802e216250dc0172f4d285e00b92ec942b005cbb24a13802e5d42507c017262110b600b842c9417005cb1f4a07802e5212501c01726ed27f600b912893f7005caf249f7802e5d324fac0172d8527ce00b96ca93db005c8cd4453802e114a4f4c0172c09279600b966293c3005ca3149df802e47424eec01728c1276e00b959093b3005cabc49d5802e55ba4e9c01728b5273e00b935a86b3005c1ac49c9802e49da4e3c01726dd271600b92748777005c1dd49c3802e3a624e0c01724f126f600b92729377005c7cb49b9802e44e24dbc0172441224e00b88929363005c8db49ad802e46a24d2c0172349267e00b919c9337005c8774993802e45424c5c0172291262600b9136805f005c017407d802e01f24c1c2e705520a9c0cc497d9d920af4827497787660f8a4b9c5650b8125be10790a28d8b144c286845e84d31b1435e826892d749940eb81c51f9525a60ae813c92cf1c5c92b49198092246201fc471007d259608689888fbf00dc3ef49618cfe5aca15cc6510571222638a888892bf1c5c94348ed813223b240fce1b103d25661f98ac092af05bc95e44178cce105a4aac5d52fb52546388930c89b71b1c26d494f8e1a5dea1b4c71f06d12536231969c917f0fdc45f426d84da5562427c50f109d25262ca9626928f038cbb1480186aa5b4a379c1e128cd0d2e379834a8e371c6c40049458e5650ba444c75111111e6e397879a927f1d44afc436986920da249dc71f269124e638c95c0926f00e4a794935984e3922499c6792d0924c600b848105224882497d4ed0b7248a4439492984f64aca00cc4ab2b421e84054800700220062493c4152a7124660799668922f12ac26c491583b20564083853511b652aa01fc5b5007d244e489902f03ba3c62489c1c9038e3ce2487d7df0b4624362cf8b2e91bf237c1ed83d9170d241e8879682920732dc1ad8c9491ff1c7c9aa48fd802e065c333849b2db123e600b970323e123de7f181cb1e9923d60b481670e7923ce938945f092a573c96b920908f2455c26185c30d3655ca478d29709c256d49ea48ed802e0ac4ac748e785fe562a472c01722e2472a471c1b7027d20360b181a7101a458a46fd35d14e1236e3d68835018a004422048cb851651549bf487588d600e407981670f2121ce0e38206908300cc0718786903f05e423e857b2aa64dfa3fbc4a3081a10c23f9c0eb01e63b6a3f1c11703da21d23c0c07500e61922374c0170e8e40ac14992f08bf30e2498f83848a531c3438c8c208a43517ca8744d981d638c2245c46b08e643221ebc035006639e21a2c0172e0659ea19fcf95034e3b2217cc46d084d02c634d82a901620b92178c0170e0e307c427802e846f00dc9a3421bab9e4e8a100c15f027d01be29486e90a4101b600b807d241a0a443a440698d1218cc2f5404188ae558c22d85fd09c900fe0b2853103b247d491e8898807b0e143fb838680630684a6b401d84ea134c17a80c70f561fa4aac4019807212ac23592c8802f00644d6801712e600f4493801d126a24fc018860d046e086c3f98992806300c44cf8937002e24fc00c86a7135a25cc38c8677007a249c1eb831d1c3d00f600e806900da00c41a18019122e01ba00dcf2d20fa0bec82f4017840225dc49b821b008219e449f87510e321d6427686790d66121c034820105f2005c00e80db127e006c03688b7115e210443b86d30d9e183401e84d91b3610ec53196eb05de09a4793403d89da19e401e803f05ee0bc417a8a631c1e38e46d98e0306ea0d8c71042c38e322282100c20105f108f633b9728843700c44cf42018062267c0209449127e007449a867707d656ec1fd895e80df0f8cb2a403180623fa2035c3fb249901064d68019927e0064035803f00da0104100806f209e0d8c1cf909280df0104035806d00dd0806020801900d600f40368f9500df0e7c0374041808201a400c84890e421db434b801d00da1a6419f8db5007e24d44c9899f124e25cc11d831d11f9010603480190912007403687210eda1a6419f8735008224e450e823d125d01be46585f8807741ec75f82c12091006617c8db500da01bc10d82c3068a191c00c876912260f7c01d86d90402267a01dc01d00d200ec01f806d0cd21adc4864019803601b400e834504d20b0c10d80190916192e3b5869907bd122e17c917300da01ac1cf87012de6122a00cc2f900da01ac1cf80190c961dac3808387281e0e0a325d41505f1122e020898b120616844bb4345a5ca0be2100cdb5134a)))) (q (q (ReplayFast.packedGroup 6 0x19ec5d34d698cee511c8b84d639ad258ec6b151718e325b6a8a8c16723bd3c96024804700863c9286cd38d05120b4496e87089f7f0b4419e4e81806a00e40198e809ed754d49da91509d7b3af48ca4f51a1b2118c8664efb80923bea660cfbf1ea205747b54b47a22a2d1a65ed171197a33028ccc45b2ee93af60788ebca32b3af407a80ed1d5139ee01a8037006639ea8c1cafd063a2bd27ddc1bd03863eea8bbc1cf1f853ede3668fb6a2d3138423c9168a1bb13c427b8c70933f437478a41218242267a8b8c61b24254236079804502b6555ca63440981ee022c204939a9f6f42347db4e158a6a043470a4ef5808a3bd28b4c6c309ca455e270849908b5122e07982070fae1f643ca891909153ede0e18fb69f9f01147e74ba581e22e92840d08117493ed60de8fb49ea705847a9478582b61e14102508181ea42027cbc081037e458c7cb87d5063a526a8a8c5d50e114526013845aa27321043d380c69f9f01240238fce9deb011c0218ef4a26f013c141807ca253406c79781bf1fa5446680d81b71fa525ae4b58f39205e06fc7ed511782c6059484d47f38fe603bc7564d5781e6355a7dfc16302c205647df4e1d9c3a1c223dcc7b90f4654ea87fc0f3211138960258e24922f3ff475f8917210502e6a7f80b885833cfc79b8f4f05823c8a877d0ef21ce11a486d50ef88e6119486f50199e5e4e7c75f4f0d9e5e53a48434ebd9e1a03ac0798ebc9e1b3a8c07790189ce339c478680e31d4539b68778e6d21fd445627b84f1168539b607780e91cd943fe75480e31e2943be07580f301ca39ca86ec1d91f8543267a481bf1fbd3d4e0b3815b1ea53cae02580f700f9355e0728f48974b355c5d28f2a9ce303ac0728e70a1732cf430d8b369c3f19dc3868e1e9eaf114c20d4c2198422e3a777cf731eae06fc77750ad82ba3d62851c6c12d4142868049035211b06dc7ef4bdb89da32125eac6cb28d62f6c5ea508181ce3c5283ed07d171e13b45c8507d8d960c7461084ed178141d6028847700f941ae08681cf262513ee27a84fb18ed41960df8fb6a0c70584102505f857a2e6277dc0431df5417607380ed1cd9029e05395168283041c0a0413182c245a409844098812036a82acfe5037e3d3a6d6c0c50f4e36b2829c0492c790c4e04c8312a08f1a54822c7232235410e34c952d05c940ce3de85730a562262809c4790a7a05cc2bc500f82fa549a7f4c7bd19f9357eaab8d5e9e3f11ac78f4fa98cbe19ac2624fa789a253a49fe894c815303bc3c387950f4e1e84a8b84eb01513e8e2f384389f433e847d1827d04de418a7d1cfa120ba09cc83a4fa184e209fc13d905e9f33419413790769f2f081491480c29f1705cc5134f8184fe5ad27bfc159299a33f244fc6450356227a752cccb09ee13c466d4e798346069473c46459d4a1912006c2f500193d763a483872f3e08a42f84f3d8a76544a780c19d03363a2248ac1bd099122a626b8914899313240e988a8899313247804f3b94ce04a45814f2d83d24d42793c465099e245276fd7231dbd3c5e8728ee10956434a783d4150ed53bce79784d1210d3bb626984cf1e893b7e9e3877e92fb09dc13d9048803311ac00c403b80760aee15d897c9dab43dc723405f80be3afa769c29113153b2e5468a931d7716645484eb38c26513a757c5650b8d3a9e15185cf0d2a19c21e8c68507a1110e207882510564f442214e99821a11c473197a502bd3a5e13f803502c64f12185c2cb05b20c2a72bc023029a035a72ac4bd2745394629995b309ce53c24d2c229060a013c23f85e522be0b244d294f882e3045c0b84e4f820e53c2726d40128a5391e0be85729c771d44b954e398b224a6a718c13b1e2e06dc0df8f069c4b03ec03e49659ef23d9c74489651eb1388e2f294269c43013402783889c37013c143807c9c3316e47d5481b83fe060c40d97be9253059c4944e1188aa112495d4be9853a52a25edcbe909da2f6a707c4f709d62aea704cad9154e13b455a42c1858217645cc4e05820e5472701c53102bd37f67fe90091be71b34807495780ea255c2c64de79e92251c76d4de38b7216dc8714d13ae0e1d1a5b3c5a10b3a344a5aecb5116ba2dcc2cc8b6e96a32d9c2d1859f0b362d426dac60d2d7122fe1e585dc8f3345ec0a98c2d07110eae14e83ef075514b6396887f10da4c842fb852d0e71194e2a7879886331c7c1a4865284cf1b0415683f704ce4d0445f91f301260c626d9c67909ee5bda6cdd0f5198523561a488d4855f099c1574d95854a55ea20ac415086925960ce89649b0f0a3c14582e09a8f00cc07691e099ef082c913896882bf057c2af923d0401309e077953a814307440504ba38b4a2f125c2c6610cce12e4047952c95ef2e145d180c115ed308663d831d177d23f6156934107ee361c47e47eb8b9e1c8c38445eb8e5e17ac4d08b388bd71cc4009c72f194d003e34a85ea801b09bc00987ab0186003400787ea96eb05e4a934b5f89a60322574c49b2c950abe35f860b08a203542018319055e0aac501802f029a59fa560c6270e461d22531c84d10061c7c09483692846148a4a4c949147f233c4784a2fa5ca2ce250bccb706b62d7a4d5c35b1a09268e140969a93331ad4345867093235f1c501462d84be18b4928498185220a0c928497b8d7e5a8450b4975806600dc01c80351f02) (ReplayFast.packedGroup 6 0x3bb477789ff113d2e0eb91897693074b9cb74965713061facb2983af2c65260e9c48f688cf706ac0d48e88880f05f4b0b42c185821dfc52091b70ef619a432e92e522e60b7494a87351eba1d1439f8cc10cf61db41d983df05ca4e241468d7b1d023f3cb918407255e3af44c18ef7225209ec7db84fb101d260e8b98b471e2919ee4c18f5d05821dfc520877b0cca19a432e9173252a0fac365897705ce15fc33d940b077242ac73e927d11be2e0c83e8da318413da623e96e90e463da43a44f5d94821dec332865d0efe3d7439097610afe495a7aec2c10efe29043bd86690cba0fac94a897705ce19ec75192b7233642aa4c1c2c122e6171457b42c18582120472385bf14821dec332873f27763b7c3bf91b70cba4b9439f874502fa078c365821312ee260caf0979f2cae581c2f8822d1eb90b068b99221148255dc76f817d0efe078c3bd86690cba4a5410b821312ee16fc03982e72352411412682c09e8f059c7c74a4194821dec33386ff0b192d0e26b8f46964f074c7a44b0196862c0458c8b2716b619e4add4f69a5ce5422520c77b0cce19a48b9877f148215bc7b085bf1ed219142c685150e0e503c1e1924d27c648a42648a46a49b1dec32e876d0cd21dfc1f5929505ce19ec855ca9d14e2299cadd8a82a14f2a2c820c4ed15193dce0e18fbc9ed33da452085911ec31dec33385889d5315bc2b6924c9d3740347d781a11dc129068b9912f0ef6199494a90410b2e3b7c9f18a4101ba13245a38a471d073a0c7b08e9b1fdd3a0e7548e9b033a3a0a754cea91ee5410689791731e6b45d457b4eefa1563cd423190a69ce73bbc4cf81a71ce525064a0807c879f0f3c1e98b9e9d233c3c811435f86be4102739ce91037e39ca95bd221034e483282acea320aa44a43668fb6a5671fac6d84dab9b5629c25c6d3a305b64c04bcf4b8397062e7c5c695bb170d4a9e0d38ebea02b406c78c8fcb001a40524b5c96b168d432604683b503313ede86490349ea340d45d3cedb034e3eaa57bd0391dc243947db8fae85833c5c01d8af70581122e245954f174e3d42950c6cd219d37b66f68fae886b130c34b92c7098e124c21a52878fa61f543d3922326f6136473a493995fa2c9459f8939162d4a163668f4ea4eb066c0d49002a397408c7fa81a31ef13f5e34d82cf0ce13e260ac81631fa917d62fa90909f0f3a8c6fe8f890336472a7bdc4c327da1a6c8ca82e509264e9c876435f9fae3e1c1af8f7a9387270c1f4505d81e241726f6d039033640324b2c96524ea37b2090c04b27fe022c09052798342068c76452778d360b9a93ac965033649ce0d38e9ea37f056c0b38fd4a1033f947e986cd1fbd17d683085f5210d419636690c4974b2e948404f15a11241b484c8fdf1e923c1607391be9dfb3c5477e81b920c93bf678281b71df9355e81a922d20123f7c7a48d5702b60434044818704094996390933097b72f6c63b51618e9245849bf5257aa121d228bfc0ff22fe494e032806ca49b01b40328342a48b1c843b7522d9e9240240e58fde91ef23dc8065229860e459a913c0ff00d925b6524896d14a1489614592dca42b48547fa8fcb039a40ba910cebf1dc61b3476d5215a42a40140e08fbca42b06ec9675213a52a03722bcc06700c615e256fce0915be439a906d20d1f1920c67a98e31106148367d886cd1f5547ee16692dca1db439484786cd21d947ce16b962c899313240de8f09037e3ef28f5d29510f94796bdc9090830f47940c34f978d9617442e7933d28f92f5676d8fdf1f2e3d2200dcbd519d65ee400d51df9e123a7c7cb8fbca3a303ec0364f159f863c540e58feea3973e343668fb0a23344647fe51c3a06a3eac0cd9008a02f2cb427b8b349487290c81c4f899bfa3a8c0cd8faa9ed34ccc1f14eb79f1a066c7fe4ea3a28e406a73ecea31d6e39f40d58f889d47405c75181ad1ed147065298a4f149a292cb068a56a37f05740064eb7834e06a475b51b783da53728d4d5e12cad46964c6820ca33b49b42c6519b87d246fa8ccca8d0b4e2a4274dc19b034e3a6a8c8ca9309e22a3288ac3b307c9421652f831d14cd04863828703024140fe152899a9fe3068c7f84fc99f92073c7f94fd7a0820d941b0903e9e6b3cd48558fd711523e425a3d115168e13b45a94fb99506299c538893915393ede0d38e089f6b1b0c45891989df7011477d49d7a52a275a5d3c48b174e553a7cec47d082538c603d8e309ea701d403885769d3b12043248e3180ee15da48ac9151c623ee26bccfbb1f6e35e2742d5b1268615da73cc46508e642126bdc22904d135e60e18fb4948b0b647ce4a439d3a3d8c0ce8e84948305cca8a489f94822914521893914b1191644f86451cf25bd47ad49ff964a0f4c59f46dd93fe1b746be49c387c6270c8c846dd8dba35e40cd8d7a9d570a447124e179672183c59b4e0f87960f646254d1585124ed48b6838299d7336468a8cd909da33aa635c66118d51f9e32e87e699db383c6768f749c1f59340d581a91d0933b6b248eaa8c37186c3098cec95bf1b2c56f4cc19ea63302704c6cb1c12383c2788aa095bf385c56f42dd88f21172166c2cd05b93aa60d08ea88fbf0d8c3ef51958d36131a8b8c10329fd41ce2e585cd1ac91c76351871ca083410483983631f11431e330969e9d4b3a9465b4ba788de11a4863467b8cee)) (q (ReplayFast.packedGroup 6 0x2d7e0748b5e91e7163c47948e382b6238a420c043108105060ac8140a0fb1d14a9e49998ba22662249c4932e8d28b635c929691cb1594a22400f8c76003a427c04b1459126624c884e8de33884472434b8de20d2a832c6bb291541761f892e2825f00d409744b58cf212d24f4c3f713d1258e38889629ae703bc6b94b7b8d422dea503d263140d415652d8a4b0b3e2942821d00d03aa430a0dccf4d207206e480644fb89f61d14876503da0ca42fa810c3732ebd13ee9ac8f3509f6521c8b2972f2bf6543c16f9761221a43944bb8913168d3dee1b38bb98a1a1c249dd90c889f72ee479a909d042e423c13d8faf02c63b84076803321ca40e46ae970109f646925dcc9231ef60fa24accbb912b20fb46264f01809a14ec512408f811e3c02807c2a7109113be8639204861b13bc8f14295811603dc79594b329b6451418682948ebf1d7c38b974a9fe7138429e81f29fe356f48764fcf8e4618ec3a44f359e6a459226cd21909b13f267e487490c76249c7e74fef81f245d2287cdb1119e143c2a44fe7a5ce54a42a44fd788fa5592064c2f701913cd690291f92e5e198479a93a31fae53ea79ad10d2e5e506c7f394fb1e693f9e902866123f23f5ebb083e29f9f233c2a440c981ce032491983249f931bfc15f85489f77189cb3b84589f73410c1ef453989c214e47dbc66b0cca13920c5c3b503161c22001c00313290c7618e88989eeb22643de87d320c50c763df87c324461eb4b85831d128d3dce54f8a8d0b3e2a4a7b4d0d52542420a7b1d403045e558a7b0c0f104f645427aed1df250e08125ead1bf17a93d1e78c939f1d5939e673c87da9e4b5a2493685889e2b4224787c4cf210d1ee607787b89e033f5c89e4ecba58e11f421a96e88c37100c4a5448b8c36122a754d39b2972543ca6d84911b053a162e985d10cd61994bb94ddbaa1e5f74a6d4cf18cba198c18849419fce3fcc3668fee86fb040c4a0432f865e0cb403e41f783ee0df40f94bdb97b633c47ba819f1ec533c65ed81a91fe12f6e7c9902103364002122d0dd17b5003e122800e985330a47fa81cf1f9530a60de8f72968740e4770819d201920c691c9386891730a4678440794762a82106cb4321ad02d69ac9173252a1b2c05a8e850d964b941068ecb106205cc754877f281e02d474e802b285a46dc94a94b305ba2e94203920d1d463bec01a816106ee0e047d08f25091616cc2b84407816a20c4754877f236e1b2c9728e9d1f0d02d6765820d106205cc754877f281e00aca1681190236008c01491b707d64a54a5986cb25ca0b743bd87eb0cca503420387210e864f8cb9b83811e4a3c0407f80b526ce0d0c9ba826b27c216cc7dc94d91bb53c067858efb9d4606f46fe4ddba1de472c78a92751e8d2c9e593900890633c3c365820d1e0220c494a92e527c652e48b482dd094603fc754956d068625d41358291051e33049f085b31df63edc8778dda9e2b376c8e14e7189024762418cf011ce21b2c4184e719e021b2c1068e710ef619741068ecb1e0247cc12885969e23071c0e18efe9ce315bc94a80ff06860a3c7384f019d524f8c1068f011e1e3c448b9939a9e234b943658e9d20a92d5651d8b549e0345cc10684090ef619943bf8ea927c63b2c7808f1120aa3c3a788c73f277623741dc857f28153c3e10693e325ca45cc16e84091e1728ec5974f01a2e608342048ea909924f8c5239173041a102475492e505ba4f8c2648eed9dda2cba777ceb720353bb677691c29d9708347b0877b0cce4f8c2c285152e6e2372754c20d01fa05f49f1821294773bb451d4e71a52a15b475491371cdb1c041c34e69a45a3c526edceed2c4603cc0748f189b47090c2f84d7b81d203d479741b7a01a3f8c0db903896b73f2c0ec8f1885833cbc0ee907e841b1b2c160883104192d667dd8fc8841b45cc9f1820d05823d4c909420d9af63af416092e50d9645a416e8b5902e6569c3bf83771d020e0479285711d3a15dc2d98ea3241a2e0c7d0846102c208325acd2e505821b2c74e92e522d235ec9f182c1170641548e04b5596b62d6451b8b549af74f8c160817d1ea6084a610c0ed01de422219fc33f20452e0e95b8ea296033c2c78092731ecd192e32583e2933f3a540d38f58880f05cc203498384ee09c481e4407a802503a160c4070d961dec16084cb08fa4a549a185730b1e4f5244fd73707c517960f792ae880f0b043bd84070bca45cc44f929527c64abc3229199148d101e160877b27aa163c3bd86690cba179417382c10efe45cc265899f113e4a5476593e31cfa101c8c145e58ef60b0426585e527aa4a548b9877f13062c0489792d307c52c068b9929527c603724c1c40101ba163c89745e58efe267c3bd82c1113e17944c184c89483417473845e58efe267c16089830bc9267e0b9940f0056046c08c92b293071dfc1d9941707c51796365877b0582227c0f993d508fa19a432e92e526660f8c1ef859505ca291c2b98f870bca477244fc6670cba227c80784c4913f16fc9ea44079602591c78842c18efe290416086cb22e64a549f191b725ca0b74ad893430ae61b2c94a833d2b621dfc95a91730ef6197433484071cda060433283eb13062e0cb9b9723113e0fac4cf8b0115062a2c5478a9d1bb629c2580cf0f035606a40e38e68933f3c44b219645133e06b4853489f9602) (q (ReplayFast.packedGroup 6 0x124493640cd9ef23ab47fa91511f95006e77a84c91d7a39a480a830d0035032e222808d0de102be349800d0c761cfc2b58481036e032c25e8f2b0be20b6c6d380af088a07ec29d853d092603320fdc00d0e7e032c31d84810ad61a4c0db84bd0be20b6c6d380af088a3cac26490f9052a3c2a081c4c914a2292c2788d5681971a4c00686270c761cfc3a284810d9607ec29d853d050a124c06540cd8a76443c780849707bd032e2b5804d00fa040c78080cd01950dbe22c8a3483f7003424083d726b218ec251873f0e8a15ac2958ebd0de207ec8508965232107ee1b781fa8de311140499170888b4eec0cc83b52cf507ee6608ebd14a2292c27890351f563b6c0fd8fde87af003431d90f90e7e15ac2408a132776018408180cd03320ed41a2436f9d7a259214ac73f09023eea065c53b1e7a3c044aa80cb012a1b24378403199820f5c81a901b1ef240747568ff51f96309c13d80450f423c7c3db9031006228c200dc4c900350a1679e877e8037290480c8f5d1e8d0036142800d036e53ec00d81b5088648841b7804d0a7605cc3c590132e1215ec906807b0b2e4a8c14a81df03ca255c50a8dfd0cce06843028ade852b483491080331d463af45c18161052a1f721b7c1b529f645d491090810a563a8c75e91692836483472787bd0fa64a0200dc00d29f60a1400d853b2dda11149d1836f016d11160db800d050a006c3c5920d006a404c7518ebd1706058422281c90b2e1f743b385b91e7a42fa222cea3142e0a562dc9089052a439a00dc00d050a53ec00d8443a746110a1b7c0910b190a161428153050a1e2c906836f227a3a8c0b08035001a05ccb849013094614ac2bd846112063a8c2dc93ff2112439c86790db174a09f4222436f8fc606d4142800d20261e2c29594fb22ea128c1b747e3850a003480981732e12132c302877b0f16128ca7d96ed0d9614ac7518b8306de1f742d185b915ce439a1b7ce791d450c8e0d08dfc850b4204142836f001a0c8c9e48ea28647056ca7d81b5036e12f4022852b1ed250ec01c941b2496483444c87c30f7a4694078919b064609d482d436f836e12f4251800d0a5644f475181c3142e3a8c0e1815b008a16e49ff908921ce433c5d2827d08de00e422291e121b61f0c23c889929624832191d1770f0d0a16006801b036a128ca7d9175244242042958ea31d7a45a40ad941b241a2e0c0fdd1992501006e91090810a5653ecb768ea31d7a070c8b4941b241a2e0c7ba400d836e0a149ac856b0ad2483419185970a1a1c8490f8709043a085c1b7807300c2038407c81b513c21e44bed83df21023f9c0fd837113fa54d4301815909320c3c006801b21110036422800d20e10c8e14293c90fc614f41428fef147643bc27084a326b24834910832321222204797853d210e308451d95170f563a5c8109076864730841bf8845064622060da8216864700d4a8b939f0f561ea40d092231bfa5c2c0ef83232faa2d3a3f1c285210206dc7f79359241a15ac2b4852b0fc601848ba47e382b2011401a87e32112424479784d31af611cc0ec88990f861eb48f0951704d64ce491047e382b201142518035108a039c0ec87e3113248843e1919b21aa439a422d2851e911f8e0ec831c850b0a1475147918e424eac90f444580921e4402e88291072111227cced7034e3e92222c40f27a21112142cf7b0a7a06dc9ac852b050a3bec810921f0b2e128c0da84f927fe1f8c48944f9a1de48349108ebd170646a427c9089108a421a27cc0350e6a09f436690db2132012444042859ef614f40db93590ad615a429582850b2e408490f4443816e024487b4295a1de4682142d0ef241a058401a84a31cf212f425c8f69050a422478a9091210e03cc2dc84432cd50a1625180f1050a439c86f85b9099e13e2142c4a321de09f436690db009230bc20787870f22133451d883310520a5479584452ea60a2c14289249cf343bc9068161006a488475e8b83235246848448f150b7239e28d4d0e721be21162dc8844a34309f436690db0092478a7bdcea32102070c9ac920d006a42040ad80450a5622643e187bd1ef646848d2d089212203cc2398787046e09cc824906105b651d28d0cf7b210214ac9ac920d11321ef43e9815b1d7a2e0c8b1c20721ff16e48444f7ba10214ac0db9359241a22643de87d30f8600d40ad90ff01e2458c84080452336439c86a95fb2a1e165c28687211ef6495c0fc50d5897a12fc82290d52aae09ec13a909f20b60b6ca2b519b84fa1b3482991e121b611bc7b484bd2a51458e0ad92211706458a87fcea326b243fa8ccc7d30faa1ef491194f7027d43fe7c3920d233203c487f5199a10214ac77d8f74a2ef555c23790e6a2d33a8c2958efb1bfa0674840880b82b60434405813e89b342ac44c84f709b1454644c92192a75238e08688e2a28b49042704f11a876165a5adcf1116b544f607e96ec9fe31e2cb804ab594962af42d18ab489f7070c84041b789f606dc0b98ff09e6b3b2c26141b789f606dc0bc8ff0836f3cd427d972f036d1ece9db87b321bb1ef40a041b7842e53ec87281b727465c048868e08836f37b40db896ca1af280c1c2494192821b348bb487381ca21ca00cc0ef003124be079892e9ae711946b94a2b83d228aa864c28323412d9e2d18b66a15703ac91b48e18d722382853c68b0f99) (ReplayFast.packedGroup 6 0x13149a1850f2e120afcaaf800f0e8a17e2184c00d036e0c2495a90f8861306dc00681f105e21334295897709c23c4429e8f4d1fc64034722903885e7113c01741f1836e0034365945903e2451407d80d506864d0cad8833d051e0a442bd82cb06120f8c3a481eb0e020f120f8c00d0d960bcca4e8291051e06dc06a833d2b624d0c0f8857b06131d24185979c85e70034a2c81b712ee3fca0dbc70f036e25dc3bf41b78e1e506c0db800d2b5e0bc4179859715ed0bce0db800d0e1e4a7c1f482f1092a0bcc52289130e1e06dc006929f2b5e152c265847d06121b048b78a3b16aa242c2b5832f07d10c2623e870f283606dc006929f2b5e0bc436593431f7e0cf4364857b1a2e233c51d905516a62d3c58c81d728650bce1d9840b222a0c248a742f182fa4802116c64329f647dc2bd41b7801a08b48f9859728b2439477081b7232108b624a91bd07c5075e2dc8ba6839b19dc44241cb8b2e3d3481c90c31dc207144b681b7ae0205e45b441218cee561446441038e4215ea065c32f081502c63808382815f074c789400d801a51f400687050ba21b2ca3d97a109024f3c70d80af06ce02c41ef83b3070502c6a47800c815f1b2c00686fd13de1c14058834507c5006e83482f305ee3ca2006c1b7003605f400684810d9614acade87450e7e4d6405793c9043a085c03980f9036a077c0f193bb0196165c7f387690a1a1604b3d81910a92040c11682f108a617e417682451f56379c6e58fde820717c43cc40cb815e006c1eb8216815f006c10b97b1001a006c0be95bd0e7e1d140db8481158218c4058821d00c202bc76a850d14f219bc2508a1d276a3ee2057c0b1001a006c0be95bd0e7e4a2a04cc153042d023e7cf8ed10342401202fc05f1f1900c6018808f039a074477f408f9e12075c7de40319e723f6c0e59004803700c400d800d036e1b2c047848129f656f4b3293a31caa492cab8807702e61a4c2f882cf0c921bfc6db93f6811f06dc018801b001a120436595bd00ee05cc324808f0132165c3b387690a1a11142a485fd2b2d02660db86cb001a006c24095bd00ee19240b98593146a12542fe89c2811f1b2c006801b090256f403b864902e659940db8031011e165c3b387690a1a160453c85491fce17f48fd85f0811f006c365800d090256f403b864902e659940db803103261a4c51a8495031a06442fe84530ce20a949f54031801a120401880af003652c4ade81730242132406586cb001a006c24095bd00ee19240db8031015e52c40b98121099253ec25f84b9011e17f435f8eed020500c6057800d0902006ca5895bd02e600c406590a1013213dc4814099a142026406dccb706b6338204cc4f121f231c2018c6cb090256f40b9817f02ae5994a5884a3006230a42958a17013216e474140cba1f2032a057c01b015e53ec066d43b088502be0a9800d0902006ca5895bd01b605fc0ab81b50a563fd480d8f79203a3ab47e58f65113209ec02280cd0f86351c27a80ae81b71b2c006801b090256f403b864902fe054ca5880db01e2125c51a845512ca06d4365852b019a02bc27b84ed13563a9224bc0db01e2006c00684812b7a054c0bf94b10946259406640db803600342408153036a52c42958fd31ffa3afc7c684d92111026e87b90f90942036a00dc01b02a6026a0fdc089125d026e006873f090206dc36581fb0136125c2cb95fb1fce14342c08769059e2e34ac985488a773d647ea8fdd1f9a3f4423587de846317fc364409b801a06dc0fd941b00361cfc2b584810136125c2cb850d031a064c0c885812cf61da42a48fe7046214ea378c1a71d8114ee29d8245206914ee1228ba6892f006c0fd83d78a2e0a5218ed2a71f190a560c983e2813706dc0fd801b001a1cfc3a2856b0902026c2cb850d031a064c0c885812cf61da42a48fe70462382475e903521122f540f783d684635a9c1788405046245aa04dc4a30e8a06dca0d856b09020a540da852b0136406c7bc8ead1f960f5c18e81ef1e31026e75e8cc1036a14ac04d8fd321123afc8cc849281373af466081b50a560f5c0f7809b17aa124e2dc820687af1dfc7b9429589225a9c5098fc9098a1da434d83e883f7006c0fd943b2a1e07ca0fdc1fb26b250ec74190f9048907ee00d81b50a5650ec87c81f31c12543c05740cd998206d4295809881371f4c3ea87bd2446026cab091991dfd026e74488991d29026675e80af019a08143e987d50f7a488c04c8f5923323a2204cc8991f7a309c74a401b801a1cfc0db83c7003607ec2228bb90b2e009c04d80930132065c286967b0ed219c414a82851e7a4ea418783df05ca0a349da862706df244c5928b1716822ce440e8afc852b143450f856b090215242fe845906fa59cc5ad9183052907ee006873f03f6013429d967b061b163425089f6852b405c84441fb80364d6487c80cb048a4282065cb472386291a057cebd1fbe40d440590088037003439f856b0902006c06580ae81633c440db401b801a1cfc146801b0a7607ec222931501624a2c1f341fb803614ec0db85930429006e006873f00362ee4057c1b70b263c4200dc00d0e7e4d643a2828d12ea0a1c318826b015e128c24081fb0036111428780270136132c272836e80373af46608965003507ee006873f03f6024c22241fb836e02bc03981fb1e22143c3b484c483f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a3c8dc43998cc2199c36f436f894a2c721a2d4db017602442724339978e301465d928f188507c626a83f103e10cde77882f51f090cd6332865f2b061b62142c17f23d9032e35c84e88043032c3818c1f0041075e4f88a19084a26fa010c0cb00420d9c33587030e0a1bf41ef83450b1901b633589cf21ed0086010898f00da0cd2010c0cb0cd61c142ea85d303ae0cdc8f88285003e00840cc83b3245d0a162b4856b050a0cdc06588f9052a475c11c85d30baa19ac0eb84d8866f287c036c59701960a142b4949f0ad619ac32f86fd2b5251a403643359cca032a197c1b70dbd0a160068cb50196174c2ea866b03ae003414241d783ae13c2142c217073237ea0ebca1f1435032e2b585690196075c3908285065e30541ef41d783ae032c2b58569050a0fa44c781f68667012c02884e085ab0994017428587da075e0eb82d5050a032c2b58569143e07dc1f442d58e423052142c1d7074200341d841d783ae032c2b483e322e61c8419982850a1a469c2a492e505a90cce2b585690e4206dc76f96de83af075c065856b0ad20f7c197ca1f03ed0bc6199833500f90a561f281f7866e0ce403e41d7801a0a5439081d72cf6333c1a3849683af003464d80cb0ad615a40eb8a1f065e0f7a0ebc36f019615ac2b482950e4206dc9ac800d078e0ca48bf94592cf60d1c0fb8181188e2a64604812903ae34f214ac00d01960a542b5856905e20dbc2d1891b065e0f82178c0cb052a0bc4006840b06de0ca426544d596560fbc58644cba05e16e485f444593220e121f6c00d1969032e1f6973701950fb606583e30e4245cc2b4850d234e4b949f182852ca61352065c445192a0fb406584cb0d161c8428744cb888a032c1f683e3192a0fa4437890e888b14e41f680cb09961a2c3908445283a32ec29cc3ed09961a2c39080cb0a1f243c222c6b921f2565c22244f18a1a3dda265c4cb019632ec59a84f12bde5d02278c0cb09962cd465d83ed24b65d02265c4cb01960fb426cc5a309b257bc48644cb87da0f1c66a871709e231fcaf784ca89e30fb406584d9a4b6243a265cc910d0613ac3ad88b7107a2584b8f841d1b35032e4d080ca893b07e41d981f288ab1a0c44240cb87da15ac06583e308aa25fc64a849d0b3e320222ac3ed07c64d642b484cb1526145c63b84552dd232c421289211809132e1f683e326b215ac2b4850d0a2e307c22a96e9099612746388a8d190e5da45ff449d8d161ae424d88e10939132e2cf80ca897304a46ad40cb87da15a465d8c4d07c61a2c7378cc90a2e115466180cb1d62324224eca290db5032e6508c7f084a19fc2e687550d5613ac32c912d0196183414e948117a1115687a81531fcd032e63f875519422e84065829b2f2e330a1f6c3ed0e42305422a4497878e326c6238a99196a2cec1f88399030646cc69e445587da0dbc0068cb5188e1c841e383df0c96302422a85810b3e322cb968d83198a20745e54455996a43e42cf8c8a8887189c82343ed801a0f8c1ebc3a107610a5614a870e86df00346674329988e0fbc5e5430b96522c6c5a28b030d0656ea184c2f706510bfe9a287f117310b665328a81155e247c57040cb8e461a2406594c31f9d0b2e29186f92f91092633e8b98845b4d4c77041f187e62ef20e5c29b0f35032e034872321ea4b74974400f98da2df41f68bec801b1b2c006800f0ba209240658e711c9210743658b1d0bbe33e2065c00d001e15a42b581cb0492032a0e5ce49083a19ac32f86fd28d2494c6fc40cb9cb6392420e85cf0ba21bf436585690ad606dc9058fb70bbe33aa007c0cb22e6032c007800d0d9651640f882cb045a072c16b93d326b20c2a165c2cb001e1c842b585690196003416c86c71fae12640db86c70a721384272870700a2127451242d9801a003c39081f10d960cf416c876a85970c240f8c0cb001e0034365876903e208b40e582cb2ce507c6006856b0ad2003c3b381b70ed2516406586cb078e0bfc29c84e11f7e0cf43838455089e0f740f884310be2482c92b924106dd0ebe4cf8fca85ff1b1c24d82ff11a10dc63788f8e8197003c00686cb28b2032c1b8822d05ae4d6479a830a86e3003c9ac80cb001a516418491f306173b2c18543099246003a065c0cb001e1b2c006822d25724d6416882d70ed21d9ca2c81f10612462cb748245219e40d47d5909920ae439c2ec8ba706c629ea184c4812b7a56dc0b98fe70be1072e9a195b10af5032e00787670196072c3bf850d24ad072e006800f0196487c2b585690ece06dca2c81f10a1a287cb3d879124ae443c1b881f907be0cbc4b58f4920da244c85f82fb0f91032e2b4800f0ed21d9c00686cb03e259ec065929525ca1dfc8d38fbf24160ebc2f884312a5245ecb2940cb801e1d9c0f8967b143e14343a2800d0ad615a40db935928b20c248f990d90196244c5a381ca81970ebc06583de8613287c006856b0ad2003c3b381b728b21b2cb6e967b0a1a0ebc1ef832f03ee16049dd819112aa45ec52284530d9107c600787672515072e76d90351f5642644069056836f012c8e8400f801e06dc184800d03e20bc40e595af2836567436383d7148a0fa21ebc4911f3a165c185cf171aba5c0455341cb9e2235748218a5127fe2d0a007c1b706121b2c00681f105e2138423c853d08aa113c1f482d905ae0b440e584912302) (ReplayFast.packedGroup 6 0xa845e28caf07a60fbc14f945f03020eac8ff88c7064222f469443218e525232150c263178a110c1318caf053f0f4c22a88bd19bd098e150832104c60a7c285834b18fe163c97785c1041e51721a5c34b0a11142e14f86b50a165ef493891db26f2249a285cc7f19a61c348d585cb26f2330a284cd4114a234ea21ec34917490c861908263087a110e34697bd24e212542c7945f25de144c26385c12ae636c403482d32eed10f614f8c7f19420d2e38b91ab0b9a3322190c6b50eee23ccbb783210cb2169463f96f123550c8664883d307de32045a28bfe85432f042d28bd0853f1acc14e83d30e620fbc90b87790dd622bc3ae426399220a741e987310d620fbc45e8885291a1de434188c1115e205445681810885049e1e986e682431c8c3a34015a7c6005202ac54f146d00561318caf04c632b4131812114c6049c00a8c6318ae3114632871d0cee1c34309852d1141005665481b50e3a329c21e872f0b9a0f4c33b8885119222dc457883d23fa21dc879973b236214b430986170c2a1b14694834b12861414284850b24e2339c8cb91cf127e0c84150829f00aa00543fd452d916e21dc8fe872f0bee133cb2c443d8cee0f4c68789d1139a340c30987631c3e16b451b894f116e219c2ac826f10ee1e94b2c41279882329c65483d30e5e19dc35485cd0e6a1b146418c930e2e5cc496f88b7130a20f443b834b128614149388c7509da5e4424689332cb232940938b9484c7098c66a812104c6333c62686210a5a0f4c2aa843c8e270f4cb9896db0e1a35022aac7330b9a19dc389875b116e47f4a1e8c391a82141c53c452d87a619dc6b8870d0eb622d44288d3b114604a4618443d8cee1c743a88d1f13ce278c69187330e1a184c70f875b116e22d48fe887710da14b4b4c85f70d9e5a4439c834904e210f407a85550f25250e3a8871726121d8a310cc91199210fc39985cd07a619dc65085072e6229e445b91fd2f2a22ac30686210e4630aa310c74707c60b74857426384c62f52209c4130b19098e5e3812104c62ef2221d45f19ad098e2d2875319021c5c2838763116a3224b2e821986922ffa090ca63024232bc6568ca9188219dc1e9888519261d8c45b8877178a098c10c88f318e9098e5e28c83278613b44a14127883a049a090ca631772048466a41278c1a411a090cc4d2732098c4d989af199e324466986a50e1a5b6c45a885110da3284b0e9127114609fc3068621024e04a49e1879302422f42131d399199e32446508763116e22bc41e912304c631fc8cb84ed12662e844b0841d0886330a131c9b513ea517c479818104c62f445fbd7330692303a5dccbb917ab169464742638d82098c3054bb997722f1e2d28c3c977b16946454bb987a61cc41f18e350b4a2ffc640834914c92e9e38b871918011e0e33c878289e70f4c33b918f110a23043c4888c864319dc24384ed239e465c25880a31c790486279832102412e9609492aa94c74f8c5314b9f87de2862531ca6315252e3671f8ca293db064c4378703271d275607490fb26f50fe61fc89ed1822364c4ea4a6394c62e1e1fc89e096e70fac4f0c19328ca27825b4d0b30a623f625aad50f1601298e6218cbb1946298cb408e3e94c7328c5e38731117e301244ec89d14c52d1e3259244968b0d248984b298e622bde72c88ae954f1c34b6d88b7116a47f44368aa695bf0fbc5fb83aa954f184c44a852f0e712a06313874694f31c6471d4a658ea21c5c28393092e61130604884c094a31c342e691aa8dcf1b9c8d54a419bb237aa51acf952046066c8014a31a4be406a50ec023016e2d0a3b1c3d30cee1d8a122c2451969286e2c995e893ef1c0c4fb4a19a91a44141d54929931a24a250bc31d20351e663cc90b483f354240fc4a159bfa3a8c0ce9220942700b4adc435785620d5c1194445ac2a11124fbc705139e1bd24f8c0432271097e12f93b893df198433386d893871bfc3a446378c6e41e24dfc27f1efd26ae81e907e864748341919220933f198433384952c69264671090d6931f09c413d906092ff091464584eb18f525d623d94d31c350ace724841d1f510276159809c92db32f465f97c5199525ae01a80331cfd2596145824692af32b462083cd1805248e6c3839e908b211449149259d4e0a8ca4a48459bc62112491cde3206d18de7af904d20be3b0a31ac6370c6a01f2490cd931375246e04180891ce924364c99562901b243440695aa921b1ae427295ab0c52455a485c6291b1d18e63f382e1263a1a3cad194cf22da08a431c91ac91f30d4c1c248d59cda1d2a384c7410e1121162da9034903b3fd478c81d1205d0f8624d903f07c1135626a8caf0b323242053c081014d203623d84e0901714bc233855e8fc72d446a48b730b4e34623efc74f0e961c8ca1247dd8d2a368a3e4c02d0079155e38c83490dd9154e2ab8553157d1e6e823824a8f3340e40d48fae8f231b1c75341f197f229fc57583cd150d021e03a974e801f07c40074085810e021444347159406510a37cc3170fa51bc60728dac8cb31c5c38a8719183917fe7f487d285b30b6456342498d0a09222f8c75511a914e66118c930aae32aa287d36126c62e1a278cd531a56154c2a68d4089d30f6460244d991be2a745cf83d5181913562cf859b1905132e152802e892f09f48f043ed99722e5c1ed8a9287c3)) (q (ReplayFast.packedGroup 6 0x96212ece3109361ae4b9f88d711620344bb8802d29aa266c0f7960e84b3052412c938f0a264d64bb88b5509c109667188f5306863a749d1941b04c5052624d83330d7e4b4446884df029205fc06884510e2a097a067c01514c6015412c80ce84b716fcb4495e103c25dc42704259a462083c108849b0666096c1fa82590b824f742c7825d07c65224157898b2a6e0e6c1438027005a23549ce899a855f137c270865d0cd207a40f0950f05ce49f475c425d866609642e0858f04220f8c3a787470dfe1c04391938f03c6077c0f093a307162344270961b04521f9c8a083cf0c6d0966108849b0b7e15b44dc910b2ad2248412c40cf802a298c02a923104b60fd42e3935907c6033c039839b04ba171c2b692ef12de1d244e18701271e4e8cb66913704c72e0c66640cf8b8e4bbc91883331372033c12ec73f04b90966b44910b10b21c1c12c96cc84bb32b45e78c9f181a141c1e5889c819f01d403880cf2bea04e44688d2f22ba116c3349045004e00b412594bf24fa0cf405d8e7c84b7126c35f96a111a2137c06884510896097c12d8a3304b9096e318825b2771097e4fe899a84bb1afc46880cf2d4209744dc85c684bb18c412f421984ba18c43034055802a571c10c8c4d002a015410c9681195e298c1fa83d3099a06d446b83a50876334c396870d18fe328434185070a9e1d6c45a885110b6228c29b85af26e233f210cc01514c60154199821906520354b2791c7082640b41e8834b0876100c157826309b631143ae824f0d5217ea194c3f506960f440da88d7074a10ec61d928d116a214442d886d187e31042838c492c3a153c41083291145086610c805488270354697833312de203476782f084330054531968104310fd6b9f80cf11ae0ccc4b78a2914721b847e0833b2d0e1d244e1807b1302558c380979b0f91086610c8bc5117a324a10cc219074b0ccc35c858f2bbe27d415295fe84330f4c10c8731036a235c21d83a507ea4cdc45a885110b621b45e68bc30a9e2084451961d0a0e0ca6194853687eb2efc1d2c3d3110a22f43418c7284330ccc35c896f14720f941a28ec902720cfc7ca8211034228a48018ea103c234ba0e6c70d0e71015653181cd04320d2c02a8c6d18ce31bc62f86770eb222d442888a302522fea02ac1cd00aa311a194c129137d01560e68a63002a08641948c451882312402a8c3e86530f441a5832907490f46394873118c90e9624d86a30cee4b7c1f58c3f07c62fc409492f91f2a11443c59489290611121a5c7170e1a31721a3c701068e5744980421987c60864194c3d917e1086661f8bf102523e544b78138839b1d4400a81cd04320ca41a58d6d1aa234fc66585cd087a30da1a5ccd30e2622d4428834b195d0ca61d28ccb0e520ca4b178ca90e520f4c3a881b51936331463d85070a9e5cc42e6868310425db43af88b5087a186421d885b10da14dc7bf961c874b0f4c0da8677110a0e9438687292db65c4c45b88b507d647f4428885b10da0fd4b1783d118f2329c64c88210a0e153cb0e88a30c465db4094841287eb1ca45e28aa717910e961e98677110a2f3465583d32c5e232445790f3116e47f445a84030e62463c24d8c9d198e31f4b9296bf05460e941f295fd17390f4635086132d3217dc127843b07e908665318015039a08646578ccf0e26334c45a885106970d2c650421988aa1afcb5085d108462f2c45e83d1043227945d5442387a606d433b8885178a0f4c33b8885111a22d4436885b10a21cc45e18bcd0a0e153c893961d1146183431181290c0a104e7bf931884330f4c44288bd19c5073600a8a63039a08646578ca10846333c6648ba7181e141c33b85cd1c75086610c8c93117a5a045e24219ad0208645e588bd1935086639883d30cee22145e48bc30b9a1c5c2838e3b175d07361e98455043232bc65481cd1789086622a86bf2d420f4c2098bd119425cc44579123091a086406786ff0c5e26ec3a4874b0c6226e2209c73109e60ca65e58329082513ce39883d30cee22145e184f314ca0f8c71a44f386922eba246c6bf11a1115685182ae88471cc43998cc8882722f42798c9a84334e3c0c08bf6802b0054b7f801514c60864bd68cd48543109432d885512a10a7e973841284c71aec1e397171061086610c8c41178e313210cc21904c632bc150829f07a6100c63a868319261c5c3ad88b710f2324c35d8c8319561abc22a8ca70b9a108c2468ca5172a1a2419883e3263511569e196d10c1a0e74652429f87a6233463a868319261c5c3ad88b70d76320c65386af2ede1734652848d073a5aac5ca421984c60a8410c829f07a6328438b8c7f0d061d6c45a885119a60d2e4518129181d0a7e35d83d3119a100c14f868306961c5c283875b116e22d422a84870a125dbc8fe90731aca1aac37b848d049e51045cc45098d061c5c3ad88b7107a10941ce868725b61834a408b8a88ab141c68f976f0e6634742f88c1886971aec6848d3b2ede17343558d330fe222dc8fe848d11565aac5d6429f87a6339467d85072ede1ccc67a87f1116a17c4609421984c60a8410c829e85431aec3469271092a163caef87032baa131c15592f300c227d214fc5a518e20f4c99b88b510a2320464688a302522ffa10cc443053e169434183d319021c5c3ad88b5119a322410c96be853f1694638426384c6) (q (ReplayFast.packedGroup 6 0xa1c00981b306d258c424d8d8304bd0da61b481b284bf166c655825f18050da600982871212166c2d9857107c614e44ab90b284bf1ca420941b39212004c14380cb8b6613c42b88cd3181e32bc6268ca10eaa398421e40138196004c0d9868d09c61244b9f8a2d2c0603442e78723258659dc3198f6304bd06ce065801303660da414343a78d7212442448367148a496a1b4d68113da166c6498bc5188222f4a0b8cac8027032c24883a70026300c5ca8c9307aa04a41b483e91b5e3e540c09359290640ac2c64013874e032c24881b307a6202450d83f51b06261c1e38181084631045e28013173d0f4e06583a7036632b46548c03054219dc4848c4107c6247471b93d317890da64048a1b03260f7a065c1b3050e032c1b443ad9c1e2fc41e98c0c81971ae424d80cb0b360fe4390868b0912300c4fb8671214e329c39783ad09360fd4aea8413988222fc5e243f98b36126c06585b32d2606040c989cf195a300c63a8c4112ae1c643418349110a1bb45e2829b2baa2e521d6c3df0326274a1d3c2870b3606ca1b4c1b3050e0da41d383f907be166c63a8ca9180613dc9b090b086d3126c0d98287075a1c846c183f50b3631046018c7519522f1464983cb0d460fbc14e85dd02521c7c3bc86ef1006213444583690a4636d4a1043f5854e064ca1c83dd21e10eb60d983a7850e16ccb498193050e0e9c2cd8c02874f0f8c707859b18ea32a427b90b08367126c1d38239050e26d465783f503661a2c35c84890ce20f7c1db89d28367303c1438caf074e0fd465088ff10ae1f44426912310a61fbc0948ba107aa333c1fc83df189a20241a4829b283e31fc1d683eb058a06cc0c08bd103fa58221facba1181e33541fa9108874f104c4848c4d181e0d241e58caf0e420a1c2d9849b1942360c47f8bd1109a215c14e9123100e0e9c1d6836907d606041c6858d0e0e3dc43a592bf0ae5032e02580510195108e34d849b0d7e454c15289fd08a2137a209cc0f050e3354657930b07eb22d442888ff19410c461888cd487a34e8c7a985c686831a2c35c943506821b621e7ca4307663b321d2c59103264a6a1a2c6b929b640441a2438b805a116a1a5d2e70fd50ca61f4833d1baa41ea18cc50725b50c461ec8c0e85ab5b049dc845105a90b9e35286132cb50a861ec8c02850f2e1c00a426385fe325a12dc19306b2277202ac0ef2c450056531801504b6015212ed41b1ff9096e2c8910b23a61bfc3254243ae02506c5a14055a7c6015400a8a630486317c2c895e1282e4a6c963843718a606346348137118a2fea121c055002a298c1218c5b0b225784a0b929b258e10dc628818d18c204dc4628bf48487169462a85912bc24a6ca0b92c7086e06346278c59026e23145f94055a7c60054531824300aa1d542c8808f04ba332c12d8d3f1aa230dca0b92c70a0e1cb42a7834919fe1c6c6b3425b84ba096c654425d8b22098a12dc5a504b61644047825d182e098eb678261a0ca0f7a12ec7310b221d541a49417258e141c6388c8d190e153c38d425b8b22096c2d28d2713d65b3c42c840304c251041ef425b8b22341c4e586bb10b2100c96382ab04c257b483292430621090e12180550b22023c6578591192257846508cd32c1a574c664424380aa1644047825b04860f7c404877304ba1694649828718e9090e2c8825d0486202424a86990b2216941508262848716946498c7504860a1eb2f8ca484b71644047825b07be20243b98c8117fe2e446389135190d096e2c8825b0d3216444048495050e0a8616d84c684b7323464187291902096c6388c870a9e1492131c98704c50a1e4bc8263abda2162121c9870485096e4bc824390b2090caf64055a82e164402a875504b6098c5f68be517ae2f844958507258e2fbc5f5872d0a9e2edc1a4871a84c7096c2c895e1258e10dc1318bc3177e434c2d2842517c5098e5e98bd925522f7212dc05504b60a742c8875504c64b1c6508c910d66334c63f8caf0542330a131c5911256333a12dc25b078e474a12dc25b07de164494d818104c61ca450c4263a53606041d58819258e332c34588d3090a098c2d28ce7107e352a131ccdb2afa346a12dc5911256322c2d28ca880ab015412c85910eaa334c65789b5194221640148c0f026e10f40948db880ab096c40492d328be0f1c02a818107de2b7c50c87311955096e12c826304b60152131c591078e0f2c3b98c0718022ff4605965f17fd096e1f7829d04b6097439488bf0f062ff212ec5a51955096e5ff8c830632320212cc591011f1c845a3405597462f0200ac05518960054ae3808e833b408c764819d200505263c58b00819f3b8485a81ad1f5d023e00a9681019e298c00a80550292096c1079231011e5cfc50381e907ca0f3c852408f84ba17042c7923104c64e3c37f87030a26502412c808f050e1484157d53709c109662e0858f04ba098c9c785050dfe48744688d2f09c21a7ca36843b04b235546bb8d011aea350c53586531ad50966930918d118621b44b68258850f163c04790c50a4234bc270946d12d9098e0f181df03c21bec2709141217e3b448608fdb217614c42558ce884bb083c108849b06661afc46884df01a207a40f284510896264451982931219096e531801500aa033c0a485c684b3467c6a68d6f224e34e20a4c14904b60ccc0a4825d25de) (ReplayFast.packedGroup 6 0x4eec2868191183e2554199437ba82e2ba41fe865d03cd0bae009815306e20f044d0809b0a56111433d97010c5e0f7c3b383670b02505caec917b2cf653ec00695291ea21fcc17597112baa0912175c44908d63a0415a82eb0cf633040da81ef06f60dfc22882d1142e263c19544519306357c29d444989f240c2222c3710026026c22281e7282e1a64afd444586e2004c04d83fda82e5764a7d93a2878318dca0d854286e3004c1b890f908890dc6009814716010c961fa83448537026c2c885c484b7159499141e78e420944010874a833f0fd412290b0831f063c3158ff4831f067c0d58e9e8137138c00984510536026c0f38013064a063c12d85bf0aad063e9e5945907fa063c1e043258bee079c14d83ad064a083c009852b036a424c7ec8f950a4a22643e3886506e2033c32d8389ab9e1bea1b8c5b3020214ac2df8547216642c42098ed32e410c960f385030537004c22883251982026c0f380130a5606d414d867b2ada03fc28487990cf628d48118fd91f2a413c72a8045113209dc85890a90f8603ccaab409b89e61c541b8820f03ce040400984490ac644dc04d81e30711026e04d85f70cb5112604d85c10e29026e0f3837102021c5410780130b7e151c0288559089228cc17882911d4234bc0f0809a8ab3004c38a83710b7e17ec00987150bee0dc42df854700a2079c2d9852b036a1c6c23084770ab20eb48598f951fb242a4801851b1cc51c6e2df854700a204041078a33226e0a449288f9a8e2b004c22881e706e2140ea2c80130bf61c521b8c3250026079c22880130d9614ac0da867b01fe142419cc67b0f323e548118a351fb222649d18e550f86128c85486e7216220dc23580f30a050c9638d801285370a6c19c82eb2b5e424a0f3c01308a2004c0a9872d03ce096e8fc801283cf1cb40f3825b002616fc1b8801303ce096c39685bf06491cb639683ad21691cb61d6825b0026079c29585bf0e5a52244b5834503c2424c83d8fd921663e548588d7b04f6041c23886528e5b16fc2fd85bf0a8e014410885368aaf0c941b8c1e3031f063ca378522864b151c028855885d70dc480e425b8026114400989a104b50a6e80e81a91f1d096e00981e704b638341d685b30a5606d41759023212641ec7ca816701e2082c13d803505361f642e390b103d6246492090ae85d7004c0f3825b1c1a0eb42d9852b036a07b4660829ba04641ec7ec8ad71f29096e1d6872c83cf004c14d855704b600841f1862f0e96077c0f3832484b7155c0d9825b075a0bac2abc013028e155c1f181931e2237b22abc013028e06d43cc86f70cf6165c0c984bd075a42a4849907b204625c4858846b0dce24a2192c701077d0a6e27980130a120a6c175c0130a5606d4849907b04f61c540ef81e32b9207847ec90a51f2a3cdc44c8f7f01ce3c1417b87c50ec2419c3ff9475056a0c9214dd3e30026114400989a105d61ccc0c081b5075a424c83d902304f6059c07886c5196a32ec6218cb9196e301456f86770aae0a6c3fe47338026114400985090e5b004c0a38a348e3718dc9ac854285d7004c22882ea8673497480e42eb802614ac0da83390e36077c0f195c903c21cb426c957305d64292396c3390e36078c009872d2792112a396c0130c7224b238dc3390e2b004ca448f110cb50ce600991d70e1e064c70683ad0f32408c71b85970c321b9c8a6833884bf16c412f88688e273e4476281a7203d1bde7888bda8ddb2c74bf18c248dd749d40d18ff48cf70cfc33d8ead035a3de2373ce1903521aaa362d0230d5716e485842eba1263cdc7ec8ec91f2a038c04088990f8a1f0c40887ad05d653ac827947520cd1aa60cf8f668d1b1db433090f68cc71b34875465b9f5e40340d190b48ca7057447d46218c42422231bc6ff0e065a2a318c01b20fe418417d8f2e8c5f008491d4621a10e3cbc8418fa71ff9186633192548c2b1ae469786de8c0f15fc2a145fb83c6112a2fbc147002517c62f881ab033e3a2a2f8ce8d034a3eca117c22f2dad17763008d8e86730ce465b45af827204dc0389542861309ec18445598a86142c38389c88aab134ca724539a6da0e1a29bd0f700da267a292c1630a4914b6028841113f914960ae8f5485bf19ac4cf42cf859e0b7c3384333805e2714bc042f386660bcc27045238a8e01444e3450f898658ac6ed8fec8a171bfc2a1450993420eb2282c0e909a64dea1e9cec707a64002279c4510025000e02287d30fae1ef40018794841b083426784d31e85136e39b96c889ab136c26a90e108de432a278c9750c021e0226dc47109b5138e0a9801289b711ac23990d089ab11b423a90cc891b11c427e921108251156313904488a326841f1444582a611140fa444b82a64db48c2444582a6100cb8243f986ce0fe221ecc1b196d09164bf8244884711c43cb4147827204dc9ac8146882711c42af43f9854e1a643f38c6b0ce10f4e0d08f9286d33e3c7ff81a11d810d1680192791f29097e3d6951683670184a0c40cb8342402a009d3e3002613541434013ab8e032c0d98013050e16cc1a2825f0ae214e41b485932bfd0da61e9859b18ea0da45ca43f5a6c2143c5f843d3974231fc1b4c0a51db9032e12f8013050e16cca0b85710a72032c2cd8c75195213dc87140cb970e032a12fc013050e06cc1f484d90b6615c429c90b28367)))) (q (q (ReplayFast.packedGroup 6 0x392420e85cf0bbe2b721fec65f07121bf43b68596854b0a941fe4389813613fc1c440218aca00821c4c6fd07121d24a49838900ae5f8c538436d86da0ff6336865f05ca392420e85cf07f90e26a47809b0e8a0db402b8e49083a199433585cf0cbe17442ea85d30db2107c01083892ee2114c56d8add0d0251f4b0d923f2b5e44ac2628cd91cb5114e7248f211c15107e04d87450cca197c36c836d02fe015c724841d0b9e17442e986fd0aca15b43bd97711d0a08e420f947d036e28ec2ef8ab6883f2b342d28aba87131d141b680571c9210742e785df15a90db6724841d0e06173c37e828b1ed50cb602b82bb9c92173c6eb42a58baa259214ace49083a38a47168d811b2e35cc715421582ca15820ebc3f3148d026e37e874b2906015c724841d1bde2a3a02bc29501360a9402b41bf837e082a02bc41f052a026c724841d042a390c0eb82950e6a00e4381866d0cbe17442e9836d0042307c2b4856b057612fc9b280570a9211647db94b901ee536c795832d04d64564a8184f305160e244078d7e86db075c14a86650ef613bc11c421583ae0a543a2848109c605e42b981d7052a1c0c32f81e70042114c10a836c89c70a5404d81d70cca1dec11c829509c60aec01084ee89c7075c332877b0472120414a87030dfa13bc0108c1f0ad612fc913808d2926138a277ce8516a1107e9ac81d68783026c10b41d78dfa075c3a54263a5ee098a0ebd48303ad0db66ee8df683af1c140eb948f06da5244152436d83ae0a5437e836d00c20df64fb821686db0a549ed42a5852a085a0ebc2951c921c0ca4781d7054a39749b285431b7637dc6e6851b0b6e14c469241d786da0aeca4782951c92107433585cf0cbe5264262859703ae0d9c22883de86db523c14a87030ba2174c9b294990a86298c1b6953724dd0db638193650a865264724841d0cca19ac2e7899709be371c9cd8d4514023494685841f1ac2392c0828d9d1b3236447288d9e852b1c0c38286fd052a13e41b642959cca1644277836d0b7e19943bd82390aca3a1432f86dd057616cc143891108a20a5436c8d0d078251f214ac56d0ade1d141be82951be10df62df86650cda197c36f97a1253a0df41f344518cd617542e9819713b50db62e386fd0e961d1c228854511ca4b141b644518dfa1d2c3a385b3050e05ec332865f08a2452a27fc7050dfa1c0c27cd41b0de913be381927109de1594a4786650ef608e474285b327464d3cafd807329463e5c1438d0c89df1c0ca4793650a8616cc37e85c701fa13bc3a544f3808e01146e144ef850e452a271c6650cda197c36f97a1116512fe5208dd91ba6068c6d444538dfa506c099874a88a3585c36f97a0889301b41094445822e23721fec5df2fca2e621fac06700ca5de21e0cdfb1b7e066c0d38de12b5e36321c4c3891bd205746e0438982b6059c6e240cb9dba032c7d641f98d6e07e21bdcb3d2f4a2cc21aac6d50dad07164c78f98837720740e281bb1e110d1674a8fbd03423d6219cc7e705c231ac8c3824a8667173c2e8864112da399a15dcdf51afa37ac0d68da8854b36246fb401f804a007c01182a9141d0a6e51a86eb0d523de2121d1130ed5082606f975701b907e637093e50dbd067e36f86e10d6a191a0cec5d109364d2a0c7c00d0169063608082088207063c0ce406d802601b4081818d0137004c081809b0042576204dc1f90206004c04d806d13424f6c07c872104a2122494193311a5e067a0fcc013020601b40fc818d8aca08440c641f983f2004c04d810300da4f6c6e789f901f226841d683e30a1a57648bd870f20fa1d0c4aa852d20f63cdc8588ec9216e42a4a9a82bb09a61b3427f41f98026026c081806d01fa4f6c2b2818d82a6151c285854300a2344c3744103813601b40bd8013020647b41cf89a1051606340fc84ef07bd07e604d818d2906040c067418d831a004c036809b2fa205eca5091ed02a652944c99483073e0a2c4d081030b7e44742858707237639040f4829b0ed20f7c17290c72ad60a94291418d802601b404d97d102f65284a5289932906268408183e3075a033c2df911d0e0e0d1472091ba8207004c04d806d2fa205ec07e839f00ca0e2429b406d831a0d54121809b06aa004c03681030b8a0636036859106aa4d64036809b0026040c0a989a103f200843a184890c8a4cc494183f50a1a06340c88a1f12aa0ccc122871283f3026c95c835482074ae401087430d1a4cc494195fa80db0d5400981030aca051c010879900260d54081856901361d0c0bf850d143e01b419c81b702a607e219cc0130206051c1aa8565004219ec0098103028e0d542b280210dee064c1d68a1f00da026c3a1967b0b2e1d1425f84bd223644443709023216241ec82790b721521b9c36685d91ab1040e009809b13420eb41f1835502a6529483e82850a5606d49ac90b10672040c83d43718b6e3eb21aad5d900250c9633190e2836709cc82941038d9a42da04dc09b0026268408181b3064a078c22591850b7e1c04325876e864b026c71c810285d73e24856429ba6620c920d9c29b0207004c0a9809b05d6040c0f1844b230a1c1c2a481e3230a0d541a9945903c227e40a981912dde114c0f3861b0bf1040e00982eb03664f5c04d883b2bb205f408142eb802626840a9809b06e20f04175837b0cf65c041ef876706ce) (ReplayFast.packedGroup 6 0x4c98a468780265452342c0132c691a060098a448ce3004c8b042cd80260b32336c0131c9919ae00989a48ccb004c5c246638026239a32fc0132a89195e00992fe8cab004c8e642c980260b22328c0132755190e00989068c6f004cac6462f80262892315c0132cf5186e009958a8bf7004c8d745f780265a2a2efc0132b2d176e00989de8bb3004cb3945d5802621ba2e9c01329c5174600993ba8b9f004ca8445c98026554a2cac013280115e600993fe8ad7004ca014569802650422b0c0132815156600990248aaf004c8aa4545802619c2173c72b05cd15064b387170ca2195482e453b8a5a504a1acc35914ad14b633b868315550c665a68b8116de2d94591868306311496013802d093e266a291c117288a0552288c49b2ccd02eeafd80ba8a172a442d485a514951426342868314c1140e3f8875b0e3229ea27fcd111a4113e61c08d9489e7169459940bbaa1e02ec05e84c9004601c40aa43db95ea0f6c59f43f387e62f32131cb31165e098c59b8af5090e22dc41e868689df28dc297872b074508263c582090991138e2d98286898b0c4474844bf9d2216a415044a58f1604e409b8e0d00e2008c28a938f01b213221d1c6a10745122e5658a7d188a169448e8ab92d0229b21acc3590c26294a1a0cae706810f961f288311d21114e64e81291815114619d8b7916fd111658a8b1b117a2bea21ec49b2d5d107e2d58a8c87fb291c5ac84c9293a44646bc894087eb228438b8b30872b292c52785a514b50e267c3837d853647cc580436fa32659821b6d50f088a3a421b3c5292e261ca439885ab1a1d06ee394873116d5067624d938f09ca34bc2898669033902be0dd8367015e3faa1b3c1bd038e3c0a1acca57149e2924526882114b10d065788af315a62abc4108ac6867731fc5bf8b31170220845b7432f8c1a46348d887311596189c19743358b4a2a32199ca4707e22a0a197caa5157e2b44bd58ac8865b0b8c5278a4d14b22954175c7310e2e5c4a167cd2f03390b0e00995128577004c60a42b38026443a157c35907c50a962d585a915650a5659982918b4a2cba142c0130afe4c5213cc8a105861c5c53a42398e021d2a10cc0130cc2197416783e883cf2cfc1ec8b16831b2d340c68b6483830fbc54141bf8b5216ac641419d833a0aba0c6cb77073a2e020c5c15b037d013e0ad804e829f096c0f340ff871a0baa053c0e3014d036e0ae839481531b0410c4067807230ba031c0430151015e2ca8948809f070467b40178a2a27a2009ce650026018c02780610f76005c009404f8026015c06d40178a8a005c1fa8051009e01342e8806681b7005c1fa8051009e013438185cf0ba2307c2bc8dc7142228045028a090c2252f46c240679b8e547a02bc0130e06307c0318067002e15dc2e3401381b6015c0098c3301fe004c14240ff81fe036c02b8013002e199433586fd0cae11ec26f814f293227dc0c6414f8e061504332877b171a08e207fc0570026005c3818571296211e43c5854881b70a4400986fd06f9015e06d80570026062a02bc0db0026015c07f80171c9200e433287030e0a197c37e877b029e1b6c1b682391c3a36fc7338d8d1c4e11bc13c84a501da06840b185a30b3e166c6f088831c26011c3ca91e10f561f0ca8b88991b4a213c6e8405780261bf4b8c80fd00ae27dcb7640ff802e19942e7865f0ba21b7c32040db8522004c14a80db0cca197c36c80fe81b7005c724841d0cca19ac38185d11b16195ca4c82b308f632dc1ad8d2d01b6150426f85c91a4a10fc682429580260a442e785d526ce0a5415282858cca197c36c8284854b005c6c59499065a10f214ac2910e061c1437e95af0de90a4600986650cbe1b7c142c01706de396c2dc8dfa831704042ed414f802e199432f86db294d004e00b8e490cca173c32f85d10026062c159814f1b161b647338e5b1b1a24d4255832e8317004c27f80130cca197c0a785cf0baa4d9c00b8d8b0db2005c14286ec829f199432f86df01ff005c1994013802e0a541b385950b8e4d4c152801301362b92009c65f0dfa1db41b39353054a03fcb0b85b31c92107438185d10ba6004c0ef818b03c214442a180151f6e2a8c22f8ab10b9103fe00b8079066a190a009c3670b66004c15d816f26a619b438282a52c2e28ac0f283c5137a053c00a40138cca197c37e876d06ce4d4c38187050a86270407c801301fe0e2436c83df05223c6c19d40138cbe1bf43b6836726a60a94009834107bd0e2600b85cf0ba21904a53434181f60d9c3368705078a3c6c914834106790d9607c81e504250a561b2866b0e06163422883e31a620a52152c665002e173c32f85d10dbe015c32082a486cb171ca47858f0df50cbe2458cee85c727fc5234295906238da07fc0171c9219942e7865f0ba21b7c32089a928fa397c6de851b1589026e147937c80af005c33285cf0cbe174436f864128fa2b8c665401781fe486c73282e301fe37c41c4865f00ae392420e866b271a026ca3480171b55026e1fe82e30dfa03fc3a4809b090237c41c4865f0eda015c33285d10ba616cc2b2856f2ee20cbc0fb922709b20a5207fc09b0d5a1d1402b8e49083a173c2ef8a94817303fc05c432d9c6e36fc1b28e0a85c70e2420f832d0566015c336865f0dfa1d24a4982e30b5e36aa20fc6ad01361d14a3e95a900ae)) (q (ReplayFast.packedGroup 6 0x514200fc01f001e171c8eb80b519961c343bf83eb0ef6199c972929522e6163c1d88f53012e02e45ad8a551692049c58640b982e6503ca6e85150b19007e11885c7001e38c47a9858f0a96007c1a180b9168206ec06983a107620864a0d83d1148e2cf41fa8a171ea222d4366886d0399086651183eb0dad034e0dd8b3b248e1b5a05ccf5300d205cc2f0816d29ba586413c85770542288c0118e5709020e8450583eb070202dc45d860907620f1c580836715cd007e11885c7001e3d4c2c78757003e034c1d0934104ce0fdc1d883d106b202e416e929d1e1502e6718843d0a2211e4324960f060602e2069c6df052a10f428880d30bc20b3a00fc757001e08c4131858f0b8e152c2d4821907424d0413383f70762506ca6e83d1003e2b3c51b8aca84333d4c36f82d9185208642f0816d078e144414d82a484c7163c2e3826305c64d0413383f7283653741e8801f06810b8e7a993990dbe086416cd4dd16b64a740698511059f280c29f977102fe59b210ccc2902e60f8c10c42318b8e003c3ab8f53059e163c9ac84ff04620b6450583d1258219ecb9f839485b33d4c3ab82d901ba0fa43478b2f14760b74a8886b5093e155a16cc5d507d108c63ab800f059e13fc1188f5300d10b3e365800f0eae16cc2c7935904621b7cb2b82cf05b20b8c85890231f2a3f6485480f319fa11ac3e18837106a1404a8584cd05fb544485742d9801e08c47a98069001e08c436f8e311ea61d5c83283e522f230a42c08093253a5ea4501966d2ee10b3e3ab83e28543102c90a80af1cae586213ccf530bc2586472b84e084c72df419d96a308a108f646884e10d7e5dc2118c173266a05542bb8029004612044f7899a812f037406b8027012e3ed2034c6e71851003e00789f300d2171c2b2800f09c64f8c2c78a9904622a7c5338a910a7607045944231ad021bf210cd023037a070c80193351fb1003e15080690b8e15bc2b2858f26b2003c10c87450e860e6c15986870afe288c1eb838907f90866b9b8231153e08c49ac83d72e6e0d4439a875706220ca410c92fb141619ec8498f95236e1bdca878fd9216e131470242318a960f5c3ab86a30462299c13c81d7116a22bc42890f3065e46343a486ef0dca1cc43918abf15925b9c5524231a6b20d4439a87570432282c33d93350afe543c9a78561097e079c840920d216e38148494219a6b25cdc1a883e9047a0a9c511852507122c042b085690432543c2be83870a8a0b3c118423da66a07c64bb9470801f01a42e3856f26b2163c15085650a961d5c36f9657047a1d143a1868707c6003c8b9877f0ef602d41f5865d0cce07c418c90450cb20c2a007c58f0816098c3ab83e3001e19dc16c8fdb205e42940e182e2847b15bc9ac858f0aca152c3ab823d07c6098c8b9877f0ef602d41f5866703e20c6417e830b0e2e2d8218cca6f0a5a2a1cadd8a7e86170fac05a82fd161a2cac5a48127824e2d5a17ec2fd236e4abc74842fd8c8a163420486ff0bd508f6007867705b208f418585a919250b663ba833312b21114592891d15f9003e3ab83e30eea102c00781f121490a8603485c70ade15942a5858f05b20a8494a826399422a7c6578c7f04c6303a16cc3f7002e4d0415993350e8651c2150d3590eae0f8c1508a8f075a0a6c33d836d16610a863ab83e305420b8c7ca82d906660cb216cc129162d0a862d48a910eae0f8c150829b06da19ea11ec6a30cee1c5c45088b5115e21448798dc9231a1bbc398851f05fa0b645278a69047a29da16cc717117a0b6217ecc51188a10945608c6085b32c1482e8bba853315845c142638a0e1c5c24795be831b40bc0e18fda81732854a0d8b8280d3171c2b780690c5215943bb87cd0dc218b42b68e251a5e544401581350d6a476c34780b9031a1d5c1f488df13e60554748867b148d063603484a9049e1ad431491db2ede1ddc3ab85c70aca15b42b7877b0f9a1b84339868f06360bc4bdb88312e7e544429286df0302138c28182d9116e22bc53386b10fea448c0e083ab05fa0a6452e40698b1e06344f985c70ada098c2b78565031a138c8eb81f705e20c6487a80691426595a18cc5090eae20c416c865914ce0704743848a84c7171c2b2818d09c6475c2b786e1073228a447086fc831b171c2b7856d0aca163c0c682f104c60d4422d8319069643d218cc75723ae04e40fb88df05e2459c1f48a0b266a3a4418c962d0a150c6618c8a5a8a1719ec285445b91ae116cb9f45eb8d0e1322131c56f0ada07dc8eb85650dbe595cbb890f511ae1d5c4188262831b475c3ab86e107325ddc306863f0e7e1d1434387030bf2102c1f586f706a2282c1c3927b078e242cbd4802507d2196406f95f709921a7c0c685eb26ad1c0e37087452eee475c381870587ee51c2381d06507321d5c36f88312ee25ea4131c1bf04c5116e22d959d0a491bf65488335866a2a7a37bc3b90afe1582131ca4704c62cb237ac9b12f4600ba376c1612a9d072e1a481ca8dd7463ca468bca8dd30d240948d3c8dcf4b045ad46dfaca614921d7cad30b4e2af214ac295168106fe0df83ae86330c645bb8b4d084a2d9229dc53b151d1b762d48a908daf2bdc1fa43af995e169c648401f875e076c8c440138026007a1aac01306a91b5600996fa87c3004c1f046c180261c22356c01323a91aa60098c108d1b) (q (ReplayFast.packedGroup 6 0x1e2c80d90891f1a0d040798161009a066c77781a31e5e061429e908708ca034c58f41a383d60cea0cdc04d014e422c2df901b00223f4c3c58f8d02c2422407983410b66081c3e987d9106620dc0cd85630a7a421c267955d2ab653f43fb9082809b029c84585bf203600447e9878b1f1a058484480f3068216cc29581851e5e5434777804c833700447e980a7211616fc844878b1f1a0614797950d1dde16cc80d80f306820584026c2070faa488c84485bf203600447e9804d0a4a14842c79657122d061680d816100223f4c0b985b3030a3ff499a93e3050e00447e991b720fe05cc99a901b068216cc43987d30f4e2a7c5af8193038106160b0819b03f5029e0088fd30a96171c053852b0a5e421c3c580111fa64e747fe908908e205bc2a585b31f1a00d40b28109030a3afc07e85d306fe3cbc6bd84d303a64dec4ea87ab09461edc3ca80bd04d6068c83a975d0259061601a80111fa64e747fe908902de30840d08185036a08440f2837f1e5e134c9bd951b0f56420c3ca826b20e906160088fd3273a3ff4a2980230236036479784d303a64e3c52540d981f24e3c06c40a780223f4c2a585c7211205bc05395c9273a077c1e68ebf1842579c7c68165006a11c42a580111fa616cc1bf8f2f09a60f24a8b82c106ee0e040e295670846588c93f975d09465b8a053c32900223f4c2a585c706861e2c7fe8ebf211211c40088fd302de152c2d98f8d02ca042442f851d2eba146405383651e5d029e084808309a6074cbe980a72a2e097c25184a7095a1eac3d49529104a1edc3e590872d2e06140e5844686873ff419480111fa6152c2e3908908e216cc2e9837f1e5e35ec269808903a6275406287ab0f621edc430884b104614042d886790d460d0c7c6803502ca1e54209855b2d2e1c443948623071e50c2194c0111fa6152c2e3908908e216cc1ca80fd0ba60dfc7978d7b09a60f347fe808903a6275406284a30f5654b405e802327e6068e7c68329006a059483b81a320f60b6c4be8794879b1becae7939c872b00447e9854b0b8e05bc1b280111fa6152c2e38ebf072a41ec6108033211216cc1bf8f2f09a60d0c02f939d0792545c16083b30b220f8a1e4cf8d02ca134c238854b0f561ec443087951096104c2ad95510a025d742518623285611fc848434380220d0a1cac1a5035a0c6c7fe4011a1120e5400885c6872b4d641ca43ab944e421a1cac011203603cc0ad83410b663e341ca831d073717fc10343959f1a004480d80f30b660e54845954b0022423c083901b01e60d042d98ffd073614ac29a9087075615e4a8780f703de12f483f9083009e41dc0bf8a2704d6138c84643ab80223ff480d80f302b60d042d98f2f09a60eac37c820687570044847839b0a6a421c028852b20360d0409d85b3035241ec00a849d003e163cafd82db23462c840948b62802b0054b29823d2a210e6e008901b01e6056c1a085b32a7e22621b9cf2706e653f21cad32f002316cc84480111ffa043484785bf2116073c2988471252608043df87c324461f2c3d694891f1a5d741ca8ebf2a6612f404595291e190e560868c2101060684a5a8185269a0ad41e483a107be41ea1b9cf2f0946543a1b6d52921050c6eae48f8c8023423cae48f8d0022420c84485b30b7e422c298847106363cbc6bd81d91152226484387c32a5220dc2519550863757247c6908901f2078432f86f32aee3afc36384cd18420c6c251961f2ac90c6e2388531020e05649df84fc80231074ae480112eba16fc8474011ab923e340ac908906da16cc1b980110cbe3afc610908f0b7e0c6c8454011a1120dcc1b6846b0b663cbc6bd84fd108e210c41587a7084e00440ec80c486e71334abb84d31e5d0db625184ab0df63afa1b3d50f1e5d0d6681987d286970f3454143438f163f4a1a0c34103863f4a1a0c1b5038e06f40e48f2f1ffa41fc3c5833b022e0ddc0498f8d20ee06641d9907b06c229c219dc78b0af20c72197c16702b6058483b8fd31f1a0cb6087937e865305ec07e8448863714c469b42ff8526262a150c06d14e10926150856504925e1492742a18aca09243a78eaf02f6585c3704249927a475c2b284430c1a18a431f863d06360bfc47296bb0a1a0a8421d88a708b225cc08b8027005a16442e3952d2e4e06640b782b32c2e0d44385874124d6363c1c1897706720ca446f82490eb622dc8fe8c79112a31fa194cd01169616ac66e42ff888624f431e863f0c5218348eb856511ca5aec28688a70636060408b82a108b2009c01695e1033216442e381fd02de55dc37d824b0566585c93583510e821864485838312ee5cf4194803b173247bc43d886b0f9e22d452f84d9035e0bfc0948b88865300ec5d68af90b562ea2150d6bb05423abcb9f816f01f228a218dc2a10c7a18fc2b28a330b8d0c661b9854285431594150430b953a0f3453842e383822a2416cc3ef153d0b56904858680c716cc2df8547050d00660d0851b0031010e040804301d600cc031954e859f159405a42a9a2061a1a150c04d24cd0a563f587230bde180c91296a884f31c1c380877b0efe19742e7814e84c7128c20e9529095e121426f4231ad82014416a42198e1a1ca4b8941cd85ea094ca8c894683770aa42654127824e3ba40e98f5a824f071c0de8ee681a703a426888da817301cc96040978e1a) (ReplayFast.packedGroup 6 0x3afc855879f0a5612ac5ba9082817b01ec7e980611e5e00fc80d800301ee3cac513847d210e420c29a950b09ce238a053c01121fe2a4a030c0bd0a5600fc80d80611ffa029ca0d8f8d02c201b407281b500f63f4c44c87bd0fa6458a05ec06d0022298c9f18a910b362a7a053c03f2036422c0b4806d002216dc43987d710c2422423891f500fb14ac531407b807e406c00890890b72054c5314067802201960ad81b50b7611c4531852b028648f48fa4061817e00fc0c081f30f1600fc80d8f8d03023bbc07281b520c600fc0c08eef036a02247c68109030d017e23d85dd0c020e2a01fc05f1fa6000c0da803f211605f40328ffd021a0184797804b01f2289c03e9089210e11f429a90832a1620e43e3814480c300fc845805f1fa60044030852b0a6a421c23c8e4680c302fc032803f211606d4030847d08f21882030c05f1fa601947fe810d007e422c0be8003036a0044030807d01c24224269937b0f561f0409f889902ba3e3483b93f30b9252c2030c06500be3f4c7fe810d036a00440288061210e019c3e1820527b641da033c7ad29d24222032c31b03c23cbc84484d31af600fc845805f1fa6000c0da8159020e3c9c843805108f2552475f8b132a2d00fe0328ffd2b9200fa032c05f1fa606d40089089008714c42da8e98807f0784797805f1fa6004401f8f8c800700440398077043a000c7fe80432036029c0328f8d006a422c0b5826b036a00442db898d00ce07ac79780e504161f5c3ca84712111019e021908b203616dc03380a7071a00447e985310896328a033c0651f1a010c84580031ffa00440f681ef1fa63cbc01fc03f2111019600191431ff9010e03b807b002215ec0018ffd014e506c7c680651fa6041c13581b50e6a010a032c067002214f49f0400380060882021cfd302ba0e5a001d0ff00060604008943b14c5000e03380a7036a01941bf8f2f04be406c0728167030209ac03b807300f6422412b8043016e000c01184cd26f61eac3ca8035026a3e32021d01b1d7e28c40214003a112406c0b38089002202f405b802708ae14ac0018fd30a7a422c42294ed245647d2001c0e502ce04344ca80030f864f9c9e0907b05b6412212bc46b06d9019603b80730022019410e901a80cb019c84480a704d601dc0398065036a16e4a87818124be059c0088ebf184200cc844879f040e23bc25587d72a9e3e0484184f5212210cc31a8ad884ab5a2416a406780ce088612f901a840b017c7e981b512d1019e03390870092029c13581b502ce081475f925f006603ac844846523c50816033807300ca004429b908914c616ec102406784aa019c843807700e600449d18ebf04ae406c110846708c611a4845908321225c2431d96e884af3afc0758fd30a6a3f4c0da806d0f0909560339087014e01cc0da805f03d6406c797816709ae4e8c75f80810de21e2c18e406780ce423a102d3e12115019e8438049014e09ac0da80671d7e00cc102901b00be3f4c0ae9089184211948f082210f863ff408689688443029c02f8fd302ba09ac0da81e11e5e038c42084d7062d08160338ebf0946029c1358167211203ac01990870092119478785b92c45019e25190870092029c13584bd2112420c23580390442406c0b380f3040a019c3c39049099a3bcc3f2828d050252cc83085f505da095a110d087081e029c0da805f1fa6057478780671af6078470a8ffc840b421c207803908d60124053826b00ee01cc03d816701e621d43c388290fca5d4c8488e1b20c2088403384cd1de652cc176820480cf0124235803904d61e1c419893700ee01ec008955d2c46019cb52420584d6094a053c07700e601ec83b899305160a4c83090492122088412f901b014e081484482c1210e0ca4251908f097a420c8f2840f085220bc41387ed10660954a7082ed099a52cc7794329a1120a4c102828b209201cc03d807713264184135807327463ff419780f3006e011c3c387a71a6a0d9a160d077052608141459049006e01cc03d807713264184023825f20364224079826b058206d403685b92a9d0b06039806500f600440ad81691fa6422c4dd9012840b0d0c84840a7a0ee097c053901b063a04cc51840a7a0ee097c80d8ebf01d60a2c824803700e601ec03b899320c2011c149909104d606d4194908b014e11bc2349083210e10440088293051601dc03d857b0e86557a053c1b504d641dc039807b00ee264c83080470516412401b825f20363afc07580a723c6406c0ad83771fa5029e12f901b1d7e0a2c824803700e601ec03b899320c20884149909104d606d483f82c11e5e08147e981eb14620d0c19d8161014d0d0e2399088867703ac830804721fe553a194c16908ea16dcaa74205836a0a4c145904904be406c75f80eb2122056c102908b29961f0c2988142840b056c75f80eb05264244039807b00ee264c830828b04d600441948f8d063a0d641024329a09200dc0238011103e420c23791e10f864e040998ffc858303ac830808129d61eac3f4940684bf00444fc41858e960afc409405f802205bc0d1821d03363e340ef8ffd021203f402f8185211107ee0b7925883970b843f38c6b1249068e00882168337043c9f94185836a07947978d7b0112134c069c6e30189029e3c58f8c80230044847404d83be381a008c0111fa616cc053908b0b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x9dca6b88d92605002e23c8e470a7a3f64295817d0516289c76480f921623cdcb7e84d32a2e1eac3e088992e8500068588ec901de05ec0808001216e0bfc1a08329215e42a485984ab12b5000641690b11d9203bc10e817b0002413c056816b21663e54a6593cd1fb100063068ec9216205ec10e828f001611dc000804f00524dfa005c82d0f461eb48588ec901de0874230817b215e014c23e90a90956103c21485d711963e54a9d800a80a742bc306821d0906014c7ca809b0ce2179c4654053a1661eb48588ec901de00cc0bd816520a606cc8338375214a014c005d003001602aa029c7a30f5a3b2493c80532a8e0ad4bdb8f368157585c0da81e12a2e3cda005c4cd09a255dc79b4001905a1e8c0778f9508c211e423b90b321525c340b284ab000210ac17c80ab0bae002c15a8e7722be09cc833416b905a03bc10e8461015a42cc0b294cb046e3f64023811586f2419a056c46108f211f485790a9081e12acb5b4031820a533c20e828902020ca4859846d00625c34056909302f60bfc85785951fb214cc2ae4031865242cc08094cf051205d40878111022a10147ec9003280a42bc8588303060214cc79b80311f4d02b619490b302d608a4182841d05125c34a3a82d3059242c476482290496175ca3a82b51f2a12ac056836f019e1604801436f8f724e92110c28904410cbe079849285df0a0c110422b88fa0ca4a7a8e23051a00b4115832f24ee53ba14ac3032b3908fe65185a9197507062748cb8831f58dcb8540bda10a2a62042c18f153a2a34820836f010a02f439486a5134e16ac52383f5151e070411f8b7b14ce18341f240bd91821e249658a8e810b2a6c05e8a9f151e0ff40c78a8d0d4a410433c82ef2f2208fc96585a50c1a22dc43b86d304fa2a4441e9589083a14340428565052a2a52042c487107a12c43a984a30b2e394c8fc8887010a167c54282b7053a1fe21feca8d148e16ac1b7ca9f017b4b9454b80bd151a063c547836f15de184c38886a50cf25984b06888f15a221fc436850d1d650dbe82080bd16f62a6a11fc67906de4b2a05ec18f153a128c0c784090b2e0ff494a877f1e5a299c3bd865d059e41045468a8f25ca121c38b8a97047e2a5439185e90e8e1d2c31d837706964e1452380bd1522030421f8f408813410487242ef953a063e5469041001a0bbcb918a930cf22a3c4a285a1148e5b8454b400d831e2a6c0068a8d084616443b98408884700348998a93151a108c2cf8ae088474a442cf8ac6801b003454682ef0e4a102654a965f151d003600682ef831e2a6a006c18f20820bbc204800d21c65e9454742ef8b220bba204ca930aa615c487142ef951a3c1c54f85a50b562a4452382ef0a1a25520c7c72108121dac0c785911525063e20485b31ee616cc3908edf0eda063c422440988123dcc2c88409153e1c84546876f0b820084209c5a51521102634c86cb27be4a54201d08500050ff616785c687eb2dcc8c643e5a7862a5a002c0f3099e00121f0c10d1c050f4636185fa86630cc4151834c879b0cc41518403069a45b4a2043c999225c8c64243bb88d601521d5d3592912171a1d1c19705250e5e0608a8c872b0a741e58349103508fe307823e871f25649238b408717456c4d182e886e714341cc858c86db5a34065406f825201ba1b3d61929ba14549c74179947e143a025c04b02f1004e02580128377012c0dd436580961bd2007c04b001d007e025801e855f012c157430d80960c321acc04b0a490d2e0258a3285e3012c17841f7809607da1a1c04b244d0d060258ac28677012c476432f80965522194c04b12610c760258a288637012c31743178096288a177c04b10b10b76025842c85ab012c50542c1809627ea00bc04b002d0ac602585da8527012c4ed428b80964ce213cc04b13a5097e02591e684bb012c4e2425780960eea129c04b1375089602589b88443012c4db421d8096224a102c04b135907be025899a805f012c017407b8b6e42f2028c70d0cee1d6445a886d116e21dc8fe85cd0d42184c4a78a370e565904b48805100f61b3c0b584850f4a221c3f282ef044a094a028d44b0745012e028804b09c228ec4bc41ed94c62cd20d4c351070d068e33a978c82bb18340ae41878d265b520a4c149185105fe3419735282505e687c8197032a126c35c86890a8a0ac437a415d8d2641120adc4910d3615120a2d32d016a1d32093c71f2d7903961d680bf1539004e347801307c102fe1d6834b075a29c205ec2dd27b21d1a053c49b2e7e1ae431b8eb080ab12ac02a407da03a06f47ff407b84f609fc36840678e4209e4315406189921e2c093404f873e1e6c4b2403f88e24fba00ac9ef2f51004602392b08007004480d800303450046053804f1ffa00fc8458003065e0d04008941b1f1a0c740d4857920f6422479784d30b722d4c30a84e116e20034a6e80151fa60ecc83f8a210f8233f2027c03f2116060405393591d6d00fe1a08003002216dc59a4003a112000c845803f203601ec0338fd28007000c01f90ff2035000e844803f203601ec7e9815b00c23cbc00181b501e602f47c68107017e07bc83f804f20ee05fc03e88990f861ef441b87d3040e0c7407b8373075501f6008807c817f01ec7e980bd007e406c0798ffd1dde532205ec25d02f200fc80d807b1fa6056c0da8011017a) (ReplayFast.packedGroup 6 0x53043b081091a2a46dc8014007811201740b98031204606dc1a190b11e6e3b24040892e800b00c481186ab007600c48118005216605cc02e80d3000e44bc9f085731f16118424090af216203cc04d4007800a42cc069805d02e600ec01b80312046036423c85e10e6a001ca9793a10e7e424c85490b102ce3d8423587db20f612ac1a18ec8800f001485980312046014c06c85e108f2034c02e8173216e02843c58f95006a058410387d30faa1f5c3d392230f6a00ac03f8411215211bcaa78011000e00241bf90672162549409583791d921d841408f2a80ff4fe4069803b006e5444bb8823100fe03440628f36805700c48118f9502c211e401d802b020a046408d956302561fac041916d0ec1036600290b3216242bc23280490062408c02980d300ba05cc01d80d90aee569c24090a9216e00e4050954f02ce058484994831f29028613f827301410366018902300a6034c02e817300761cd42b6809b2a5e1cfc84981671ec2081c83d87d31d560d0c3d380d91d91026e01890230f163e540b0820701361f5a069c03b0062408c0da81bd29ba400a04dd0b70f163e5401a8e970022028202ec03b0062026c14394dc800b00c42a585c70062408c0b4854b007600dc1ad89030f165c3402e90af08ce14bc405885d10c620cc41b84470882103400290b080bb4b5c8a082bf274251e49dc403b80ba034c01d878b2e1900ee018902300ba42cc2db803b1929036601b80311e6e5c3ca8b40d38062408c02e90b30b6e00ec295803701a6128c858816901e634dc1ad848c81a7034ca9490ae81a742c4295803700ba42cc2338031204605a401d85b723ea21744198447088210344a690a910c620dc002c0f3000a140427e86170946594485b40cd83d61e2c2bc867a80bb00c481180cd0d560172066c0312046059c0b09093065a3e5202ec03b0a7a42bc02e8c9506b6054c65b80490062408c59a970f039206f485290030ad24ad41bb90b70006424c23480f12491017601a878b1f2900ee29580370062408c2d990b10b8e03cc29e90af0092119401d8f95006a0584069962300ba128c41c80cc81a700c4811803b1f2a05842e3853d215e158c0b990b10b6614ac135815301b2034cb8781c91c4a4294001837704f6424a06cc03b1f2a00c42e3853d006e19ec2bc970f09c22c640948b4e81a7119401b803120460cbc3ed87d3094620cc066d55d2a4642a42069656807700c49ac85c6806f00ec01b80312162171c267853d215d00ee01b84cd006200ec2e39619005642c4a8884cf215d00ee01d81eb1e6e134c858403b806200dc26690b10b8e133c85783592a2100de01b803b14c6022601886c4807700dc266803120461aac0188b350fc647acb874037899a00c48118153006e42cc2db8b352e1e07240de85ab214a400c2f29295197500de29e90af099e42c2018c19b00623e5401b803b03be400c93c80fd019900ee85880891e6e134c01d4089806e3e542e980d924f2400a01dc03b21663e540b290b108e205bc109961701f203f40018f371d92022485282f713e209ec13780a1822a424a044c00306ee0e0483381c505ea27c201bc0d3200600dc76485d31e6e074c0448a46806f00ec018852b216642c423885b51f2a034c801810910be5c340b2803501de038ca8284a32a5242bc02484cf0112291c05081d5108e429428083770d96424c0c28037009e136c82793b1216d038e01887a102a6028601d90b3216211c4018852b0b6a3e540b288610abe034c80187b72d2e042442f970d006a05bc52381d503a6429479b837701f21d84b9080a104bd034e01d90b31f2a059401a90b108e216d4018852b02de077c523816b1d9203bc06c837f1e6e034c0ee87a1214a21843ca83770ab6013cb8640d983be1bcc880929881a742c4077803b2166059401a84710b6a00c4295837f1e6e02040ee95612a4a429425190a906ee013cab396e32e41028684990b305020a241469067000642dcb90804701da11d4924408982a600c607185b3007642cc069816d1f2a059401a94530236008c9ce9003216211c406c837f1e6e02240e980e909a603144ea87ab09461e54a9680311d9249e41bb865106f24294050906681b3034ca29811b00464e7406c40e381a64e74801803b216642c42da8b3503a607ec79b40d3a73a00ec85981e50336034c85885b514c5034e2d990031f2a042485981651e6e06d4858847101d2134c9bd89d50f56128c3db806d025a2a34b86952909c100ee01d80998b7e42d2041c7430ca100ee04c803b273a05bc0aa81e501064fcc7ca4083a792400c0848f37011206d4764927901a500ee9ce900302de043c7ca814d01065484764802b1e6e074c01d9517099a135c17e403b9d923cdc071837f24f200a43d587a90366488c84994b522760ad44b2803a81074e74801814d1d92020c0878f9524f204140da81e51e6e034e0718a9315221664069414d829a44f20d9c035071a058c018879508c215ca018d09304e209ec13f8277009e419c83d90b7209e00c4854416b81fa086c98740a185f607440508947056a1eac3f4826d209e515c4b285e3043e42dc1399406815b11e43a283790ca21064ab1404fa12609dc027904e8157171c549409b8f160a6a029c0f32161013e849827104f609fc833907b216e553433540379f2a00dc11a90930ec2)) (q (ReplayFast.packedGroup 6 0xad48b6978b0c823e844b680030002427c7718fb101c603b40d68163275e0e4a077c0011d8206b47c740e380020d847d840399b0e00e40bd839e80734ab415382e122220ef41bb803922fa440433d8a47294a01a206dd645038e070c77240d9846a15d42cb85850dfe17dc06c821719d9036628680d9157e2b44564939118e903662ba8a470b3a2a4a03dc07b204e40a205cd46f039602e419c40d381f6440496040d187d2033a062c06518e65224b8d817d0189033678b84c314e62aa4530823b000a093482c40c5818a3c5c26192c700da0014b0b824d00062ff40948e891f060af45c740c5a6a654ac34b84c0817f1a3c832838a815b2cdc59f8b31073a2cb2052c5c7049202b4052810101f22032052c6b902f60c7410989ef238e0292056c5c702f609240568213017e0314209817b042602fc54640c58b8e475c0bd80ad04262a7c05fc24909c502b62e38101042203e405682490dc218a49ec8f0a815b475c12481be81571a3c17440158ada15bc0fb82490b8a00dc00a40a58dc21b6434790fc8143595c2e0409b8b22026a00ac6e113de005417895dd01f65edc06b84a92291026e04d85bf001e2a7204dc24909c616fc00791d7049232b466a85a9167d01fe1ff807e80871d5c1f180430001026618580008123122401092690e421a2c04883a72c05024635c971d093643e424c85450daa17440dd83de81172ab40428aea81030194a0b8c7280cb128c04086990116019437d80fd016e0244121406581021a64bb085c500c9022e25180810d324b1c3b883dd00da022cb2984371e2d022e74d84a32912383409c813700e22872040c4a3010207f4045808103fa5c0404081fd1c1a2d0a045d5fb0b5e37b2044d1351929020681c808900da029425192c72c4210e40404089894608b481c408197324aa45c9407f867a02f400140659aba240a018c3e70061018e06e86b90ab10176289841a80b7073c1f0401982ca006202cc26f0399014e87c819c809f0f3c6764049840a0e8a023c775071d010e3ab80be807f01b40f3403b8e0e0c3201cc177124500de19485c0806320c40004011802257a4a87402b8f7a00fa008ce9b168605d407c8448801700843a5400781f20794703400580e63792000c001000a014c81140058002001479b80e921610016000805901c2002c85980051fb2001c008865f011615e480181b516d242d4a9890b12e1a16d4731401180023b2407790b08003002c85980010b6a42c2000c00b000a2da4008800b216600147ec80071f2a041c0188037008609ac000929300563a440bd855c805706d401c802a8003010c1358037002200c401d8847001642cc0028fd9000e3e54083970d216a011c100815f0f865e942e3817b2162012479b80f9000241d40314049801642cc0038f95000a3f6445495512b2a42ba000d3e90af242dc000827d0005011e00281b5007200ac7484039800a00e47ec4043806e00c400590b3000a3f640038f95020e056401a80450f2e559c3c397a50f7a08042e38039adfa073c0ed80f9200639048524037806200147ec80071f2a041c01a90930ca6002c85980051fb2001c7ca8159009e5c342ad90dd10b900c600590b308e242c2008c00b006200440028547152100c600590b3000e3e540088031216a5c340028fd92a52128c25e90b11d9211c401b8039200600ec3d088472ac213f479b84cd2aed00ee0028fd9000e4ef47ca4039820e073ca9d9219040100de00580aa806300147ec80070f663e52008c00b000a2da2005c0051fb2001c7ca8159001616cc018902300a600441cd803700b6004400580312046014c2d980051fb2001c7ca8159067e1e6414d90b104161f4c3ec87a7106e163ca87934f1e6e000c26995ad063e140201bc00b0062408c02985b3000a3f640038f9502b200d402280371e6e42c401c87950fae062a01bc037216200e6008800b0062408c02985b3000a3f640038f9502b2119423590af215210441cd8031000e0cfca168798806f004400580312046014c2d980051fb2001c7ca8159006a0114aa7806d0055004600880318132002a015c0070af20cfa005c0051fb2002c01581c3204500ae440800b800a3f640038f95001611f423c90af19fa42a485880051fb21f0c41a950a801742c40028fd9000e3e540838159006a0114015817d1c8e15ec2958735027e1f143e18811006e424c01880db20ce0bbc00180f504f6478423290af13f2002a01bc0051fb2001c7ca8159006a011410e8745000642dc07a8473092d00c60028fd9000e3e540ac8035008a424c3b08221000603d413d91e12aae11cc854822b216d00ae858902301e600147ec80071f2a041c0ac86ab03da14acaa04011a04600140e18fd88013073c0214007a912408c35593590b8e408c85880051fb2070c59a806521650016018803b01120014003816d0b8e298a003c005011200ec01880070536171c066970f03d9001e00280310b8e0224549400582e600ec002857701a6022402e80312046118423e8479090242a485790b1216e00e402480f30142553c0b09742800b022400280070ada3252003c0d30112017401d80312046001c1bc874504a61d0c83390b701c202b43c5804704e642bc7ca8469006a1bb2003c73501a6022402e8005007600c4811909302ce3d8483d80070e461e2c7ca80530262) (q (ReplayFast.packedGroup 6 0x38407c80bf0066000c13d837f00da0014b10808f07c60fa44bb83b7056a01547788f4902c63d34ae58f4b08e21e9471e832b1066006c36586cd1e9e192427885f31e8a28ec297844680ab023c1f483c7000601b402a90bf21ca077418495cb16822cf458b8b3f0d46438c39b8d6880ab0ad4001827b01f20dfc10b85b309a602e47cf816300aa430c23895cb2181015601980e1241e015436589ab014242ea05cc27b017102fe0018edb1cea134c05f808f811e000205fc27b07d225dc15a8ed1017307740644059800603e40708a0d06d2016405c81d31de2068473a40b9800609ec50680f906fe038403682170b663d9c7848e9f006a06b40b180011d360f8c1f495cb054e402c2698471241e01543658323200e028604393b10d2a0b9202cc27b06fe01b401f890100020f8c1f4835126820ad41df8059070203fc1a280b91ece028467e40b986fe043409e80a18f7a1e9406595cb1d35016613d837f00da02843d587af0f521e9c3f487ff244602e402c8e751d123ad40b182f526e61e945878327146e2c4202cc06d03423bc47c2833700b209b457d8b11044e0daa05cc27b06fe3d9c7848e9f1ff2058cb8582f50f2a13d419340a181423c2474f8ff905ea251a050c91b0142068477883370185028673a94e71d6902769b6838480d701b4002805b25ca0274035878b026a044c01489d6813b01b410b9723007601b4b0b9621000a0a2c05081390139028601d806d2c2e588400292e503f2192402d8ccb2e6e0f8c1d69720813b4b940fc8649113e02e2035c06d000a5884b0b803b25ca07e4324828b2b9643b4035843500ca31ea035c06d2c42001414595cb00b61dec05080cf00d60f8a01dc06d04265884002828b00b600ec76f8139013a572c3bf8e9b12ee033a050c06d04d2009401497370332031204ec74b0e9e1c8c8eb92e52f3d023e26c8039075900ee036821700b600ec390825b0e9619b4ae59245011e51c41d98e38807704e4036821301f25884002828b00b6585c01d809d0142572c11c874f20561f7c2c087eb017e5e7c0688523022e17f4616838312ee038c0cc83130815038e12b80390d3903463a7823911aa0e14b368c2d04ca102c02e8048817f01b43a78217000a0924314939d11aa034405f80ec814301b410b805b2c420014145803b01421594a6e80cf01a307c409640a180da170410b409d80da085c24a858f232a034201dc06d04265884002828b00b6585c036803b018a45941a882d507d20d642c485870cc2128437f85150cda00bc117838680771cd407c80e100da085c2d995cb0b1e00ec3a7902b0fbe014c2c687eb1d020e64bcf810505aa0fa4863916d082e14ac1bf81c506d20db4506405b80da585cb10800504260e7c14580f90142038ca41800300da085c71c803b01b2572c39a85b3020a0e8413c82d5062e0fa41bb8375141a032c1d8847106461b3402d80530d82134c2be809d03de3654119823501e5041e383831880b73bfc02d8f08820b0f8c09540e3814201b410980f92c420014145839f2c2e5224036821701b2588471c80c507420d4499983bf07d60dd416a91652d12517c1ac85890b0e09541d883e90942105c28a802f1b2a33cc08240c587c60eb41e940a180da00141cf821701c604b41d983b5076e0e84ae496170426036439a80f901c2588414580a107d2031415887430e461d041258e7b05ca21244a5843909aa16cc036800306fe041c89f83b11ed20c9418f851b0429041e0838002818b038c0369617000a0e7cb10828b042603e410b80d92b9204b41da83b301420fa41d0802d018a572c2c7857f08621b043f59611000604c4083c3b1241a3da419281070006483491089ab1ed20c94255851b1e920774581413181b200b4318913f045e0de41328d2f2d76117c51d83b1190212e47b440c580da085c09683a101b2170483e90ed0761028610b933f0d524b4c2c8851301420312096c25907c5038e0368005073e038c10b825902570eb400040e380da585c002839f2c420a2c0714115a306000a076c4d90001038e071800100721362071c6a90afe491206cc0a520fa1b8205cd20d244206b40004041854e573415380390df6575c0f1821701fa3df4a4b83b9070e540c11482df01da49c201cc0e300720a9c93b83f90aea0b540ca8041017258642b285968173038c2ba82d50082572c2bf82a72e7a00e41d080d9148e000c5ad80b9077215841d884fb228d0366071857505aa0104ae5941b0cf5010617092ad0fce31ac1fc82a724ee00e407182d50b0a578426e80d926b203b4286856d0452090411280cf0b8a03e478b84e50082101a087c5bf001d041e28d8c72820b08346488b6d0cb246d464440e398d61f9c08280e3054e4ab41709111077a0f0c72080f909ca078c10b83770072570c1fc96bb037e03ea082c2a7255a0b8407191110786171c42281330cf62a4a071c0390e9e00e408280e30b8e0b8411a83f9255a18344228cb92bd632c2082c2e128de4bec19c828d2d51038e01c95c3054e5cf493b83f918d61f9c95683a10e9e08e430683c303c6038c27291010de503ee523803f0001038e170823501c603ce64795eb190d038e1d8800101c616ac078c03f148d038e18883fd155d00e601c82e1255a038c8b6878b035103b688f82930afe5782071c039054e5cf43f392ad05c2) (ReplayFast.packedGroup 6 0x18340908e16808f012c00a85b3008601645a0890f0b36011a02ccb3100962cfc00a8b3b2f12010c2d98b2d116e20f401f805900b62cbc0bf97490b32107459b8b3308aa14343308f7680b72cc40258b3f1676010c59680592406016c59b92d92e5a2cca02dc6bd007e1c8c313962506ea051202cc03f1662012c59f801516765e2445b8877107a010c59684f70d062ce46d986a10c1a385cb3a8059165e1b0c1319047252a460a02cc01500862cb4598804b167e5e2445b887716721a84b3a8db31c2e183441e803f0d061d440bf8487224259f420e82b7208e2bd201fc0151662012c59f8043165a2cf498388b510da016401f8b3b040628ba01fc043165a00540258b3f167a4c1c45b883d16621a0c02d8b2f224222e43c685b306f613ac2de80eb00f2109459b8421083a22d4436880510a21c5c48289010d120234903873d11ea183413f85ed23c608d401f81a705962c5a046c0590096010c5968b31167a1dfc1f58079084a2cdc3958b390c4a4f0c2c1893880b745cc02cc043002a012c59f85b316621c5c5a080590b3e016a03cc043165a00540258b3f167a4c1c45a88510b662cc438b817f2f32016e5978047abde2cca00ac043165a012c59f868316621c5c3a8805b166e172c2128015167a1c9cb388b3b00f218343088b390d6a02345a080590e524a349c88b33116e22bc11a932d089a20f48798605165e482424386af0c561e3c259918d052e0ae404f8af5066202ac023868d055d01e60258b3f00b62cdc59880432f562cb200ac04300b6012c00a860d01e202b200ac04b167e2cd403c808f165e01dc370810f0029023e59a807904922ccc04685a5168102368eb807980862cb4598805b166e012c59f8b3b00f25e44597407980f22bf459d86a700862cb4598805b166e10940258b3f0e2e2414480917316824b2cbd59391116e22d4457860d0c3a187c70b883d10ee2144879932d096a2ccc283873125b2149c444918f0aa2088c085835d07de0d3a03cc043165a2cc402d8b3700962cfc58b891f15ea419459b804b167e010c5968b3116765eac30693c31c2d016e59a80790e46016c04680170565023602580e507c6000202dca4715fa1c8c02d8b41162e2cc40258b3f0e2e010c59695bf025200fc45b88b5115e1fbc428880521e6448c4ae8b2505762ccc3988527083a43d459d86eb058a0fac57a82a7068e1f741584079966a016c5a08b171662012c59f871700862cb459e80590e524a3459988b5115e22e443690f30f9e0e4403c8afd06420fac0238317032a060409b8a47025200fc0d881af014607f410587d30f7a219c0a185ad099a4abc2e38a3b0a7a3d6203cc0431662012c59f8b2d0e2e4a3445b887723fa2cf43418a47007e00041f183e911fa13fc13386950cae2cec59c82e7165d016e021804b167e2cb49728b390ef61b0c35b8b2f167613b45bd8b3d0e460b3c3bf874b06ee1704b5d801f148e015e0bd805a8097012c59a8043011a2cb2025c04b1666166c5a085992f85012e0258043165a023c286938f0d161ae42ef897b16722cc40488b3d114a2cdc39286428097010c5968b31148e2cec27b8b170252051c7d5404380ae2cd403c8b410086164cb9780a0808701e402b8b35121e015c59a8b3f1662010c52380b921f25cb40c08b3900962cecbc4896311722cf43e78147162e00fc07d812900420dc40d7404b892a195402580b2817302e403cc0c3167e1254021807921ee291c3bf8b1707b20ecc000407980ae2cd402180bf00f22cba061c057008602fc5978b350a2e01e205fc3d123ae2cec1ff833d022902e602b8b35166602a62cd8b408143166c5994043a82e010c59f40578142015c5a08b3f252a1dfcb9b8afd23ae0fac5928b3b0cee56ec58b40a180ae5c8c5a04057ab9e02842798b2f00ae021eae780868143573c59980a10b4a021c59740a18142573c59982910b1e573c47896892bc2233cbdd8d2f0986197ca5c80f70b860894054977081432cc459f87750e2e573c02c8b32811f023c59740978042041a047d1d71682505c596859f166a02362c88065148d01e62cc8b3280b32d0402c859b1669016659e8b41167e1cc429580790b4a2cbc0438b2d251a22d44288058810f126c2c7869328be49c48f488f1098e5784046811f085e15ac16e915d055652e203ccb3d0a9e2cdc33e92fd25ee025c59688b52172214459d97c112a101664518059162d01de052874e80b304a4523400982de3a540be8edd1db601e4086853104021f0c41a808f001216cc7708003041e01dc0ba815708e241ac744851b00b23b5c25d8087096e198c73a400982de3a5405080091db5023e76d80a108e203d40ba807902de05ec0ab808e814305f476e408f9d2a3a247608045021a00d413d85312549021e074855480f305bc0e78e9480d74d7ca4e83070d1e186a02cc0791d12146c76b952908623b6420695b2803701b4b0b9621042e0014109828b0076006c02c859100da588421a92c700ca021c8768c7a80b3006c01d806d2c42001410b961707321b8430c89990c8e01562c892c6803704e4035803b00da084cb1080050516016cb0b801a80670fcc669401b81f201b40018059003642747c780ef21323ccc76095cb222e0fa44bb909b056a4254269847105ee063c4f884ab038a09f413a9097213e58a4825401b80b2)))) (q (q (ReplayFast.packedGroup 6 0x416413a950f1e9a039c7d7803501764034013837f056a595c87290d308d614143d587e10f2a04940ac816326d23f8c84e837920dd04b647b804682573ef40ec8f08824f0ab497a409181222a4a005c00b1e21022e005808a8243002c0e0411f801613fa072c00b01c9047600583da822f002c188411580160fb2089c00b09b104360058d628217002c88a4107801625da082c00b0e1d03fe005927c81f7002c5e740f780162b4207ac00b153903ce0058aac81e3002c64740ef801632b2076c00b19a903ae0058ccc81d3002c60640e38016327a070c00b0e4d036600583e281a3002c2cb40cd854a0eba048c1b5012102f60058cd0817740340e98f4c816b0d243a888c31182225c3c4864e813f002c1f440118022245203fc4e10a7a2d6a033c01b0ace5eca02dcaa1010a2aea018c00b00610036361815a801701fc036805b0016243c005800d008e016cba08cba8017027c0338775001a011c02d800b0792169c651400b80b6027c033800b17fe1664601409f801a240c023800b00b616845ff40918b422ad2047cb670fc5022610b891280b7016c8b9800b001a011c60285a3181d01fe0058a7080fb075c54f40798ae201e202dc00b0541008604b8046801701f4005807f001a32dc66980891535002e03f800d00b601b4023800b0d2244cc96383c70042023c65d8c4327261d4c1a4818307e20ea440b880512760e34560814f1966049c651408f801644cc01083df078e1a4402d806d008e01fc0ff8091189a3284047838f05461764487409180b6022603680808043016c036807f001a011c39082bb012d002e02d872100fe002c24483c700424cfc0448cc317424a2c11d8c7f058e3282044c05b00da011c2d1800d192a00346588021267e2e5c02d8721226a4a2c63b40218016003402d806d008e01fc0108cbb0b5616a464280911945008603f805b00da002c24483df078e011c01085a318990086036804703fe01fc010808f008e168c6504021a0ca0e3a005c00d00b61c840059265250600846588b97011231da010c00b24ca003402d806d042e1c842fb802102522e4c1ea8000804301b402381ff1ef1002e03f805b013e1c840058021001a01b402380b50b4616ac6428e11288902d6390800b004201b40068cbb288a3844487409f801a016c036804700fe025e11f859d0b4632ba02dc00d00fe3dcc006807f153e2a4c02d800d151e1c849458a8b15265cb43158091152e2a6427b809f152a1a448998097029d027e30791ef10e2068a03fc07d001a01fc04f8a9b189201b40238183196e07fc1e5834908a60e5469e8bcd07d6472204fc00d0e423b7ca2691730bee027c036804700ce0aa48eb8245016a174446e9295255e39ca05ace831d523bf204fd173289a03248eb8a9880ff01fc04f872100ce0aa48b983ff267e51340068217008e475c3bf877b01760cf4122865d094a02d43b58251017a0a14741409f813e01fe03e806d08022a6c3be933f00fd01f6066806d001a2a4c066807d00da571c06891d700da2a6428b80c881a3571c75d8a8c80fb01f4066806d153e034428b8a8b0a1a45ec547859f151a43e4b96844f03222a5c18d88a501b1034603e80cd00da2a7c066806d00b501f6066806d00f902b60569618819b1cd404fc00d1206027c06880cd0b4245cc54640d98e4a2a52068ca47019b011c0669737013d03362d081ff013e1dfc8b983eb190230f41e5808e813f020404f8e2f01022a7c04f8081001a085c65084a52865027e5a080818b46011a03ec00d1525019603e8377185101562b196210b8d0036b91800d0d16164446980378b8a0e6401b89ee801b027c006941700ca015404083ab0b225c04afd8e388103505c2c88a471532032488686dc80ab019402a94170b225884a44843901024d4c06640818102006c0be971a8193021454540658b22505c34c876b0dfe442c023841f00ca16ac638409f8b222a7c032941718fd003602a80d1282e0e942c891d3078e0f7c3258e3900da0a840648699013e06045578ae10692234c55e800d0cfe172c242866715da528c34283cd14ce1acc5f440d1874a01b402a94170b22474c5388a8315160f1c32583df1c720d2454a86ff0eca06042e5867f22161614546800d090a199c3578a992952528c14e8685079a299a064c06d150503160e78f5881871b2c19e8402813b05bc04e40bf8c66026c03b40ad815a18aa05cc01711fa161205ad1190bca44a2059d621000a1922056c70706a6047416040ab805e09747ab40a981f255dc8ce40a383b607247e540a18b02151204fc6ff25110266a4484a4811f060c374408d816a171a03cc8451205016e2cd8a9080b3016402d82ad07d605ec5c3961722963fec13380f901b22a6418a894b0cce1b1c1fe8a8d151630d48b78a3a80b7299c54f8059170e075a02cc05905c6299a02cca9f02f62a0c03c8a9900b61aec34580590e42541c8f686da80f32a0c02d8333282e2a2cb40808480b70f8c04c40598d1609843b6404b861e18c45334047802a011c0218b3322e602a2021c047002a16cc021804b2bdd011e01f91d7121e005201fc01500962cfc0218b2d16622cecbc488b7107a011c2a68b3300b200fc59b97492e5a2cba01fc059007e011c2a587231501016601f8b31002a011c2a5804b167e2cecbc488b710ee010c5968b391b66) (ReplayFast.packedGroup 6 0x4445c180972e5a040a028c0890086051cb968051002e0bb40258351054e0f144848047027a244c2bc92c12b3a04c45c1408980a20d4415383c51212022404ed4dd0b8d0226028890900fb028c023405180960d444848ffb003605bc1c2404392125cdc0258017008e010c0df404d8112011a021c04706a20bb407389131ff6006c0a58384802f01440268017054e2424021813c80a32424023804d002e16ac5e04017854e441c1e397371212014403e852904ce011c08f80172db61c7445b88b523fa21b404e85ab037e3acc644409d8b56323203ec0510a5224241338351054e0f1488383c7008e1b1c0ca8197023e23f42ec96db0f220b343408cf1116e57b412791fd0b5232f444d8365194d014602886c71212099c1539107008e01f447e85d90f221a044a5810d013a43140e481db2076001c7f2407d854e04f2028c909008e16ac078404dae6e2f44b9b80ed2e6e334c15389092e6e14a488383c7023e19dc3ad8267199222dc8fe86a10c261cec27782bb195d012e1539107078e0d441e297371212011c0cb804b009a299c133811f002e2a7c3a985a90b56168c549927100b6056c3638cab01ee23ac474805115950136176807d01be04f454f80f504322a6a025d737054e0d441e28909008e0d444898ffb042e012c03e8a67023e01742c7843d010a016c2d58aae8097244cae48a711e723e7c84a81d906c63f6c828804d273a012c0b094cf0c550036075800c802b3d4c00a406381d60534031416589c600c20b0c9ab00dd057e6f9806e82a705bc00d405380a61d1a09fd45f1d5e143429e81530b1a0e041c48b010cce0b7c305813080475864014802303de02dc09f8f530ad20e220aecd030b5234220add10109360aec04f879101c1016e365805a82b31b2cb1c40b38d9602ca006c19f001900de01b800c817f02fc00640a5814a003203bc0770019026e04d800c80c7018c006408b8d96022a0aac34d0019054e1b9800c823f047c006401380260032053c0a70019053e124800c829b4194006414586aa00320a1c639001904fe1cc800c827b1ab400641398d96432209ac8d7001904ce51e800c82631b2c3c04125ae7e003208ed1d7001904563658dfe81ff1b2c07f4111a4c60032081c6cb0c910406314800c81f71ad400640eb8d1e003206ec63f001902f631e800c81731b2c364409d8d961902037c6e10019010e05c80bd01f601bc38686a30a1a299c44688b7116a22bc45c91fd10da43cc3e78eb3134e0fac18b8181008614342d581c9013a4b845d8972d176902765ef897b17b101be0378b030b46037464a406f80de128c06e809d160d03765338bcd00cf14340338eae80df01bc58380dd0b56573c5e9406f8cee1a8c0758101161e2bfc59a90f92e5a504c5338181161622dc45a88b915f621dc42887cf1e760f640d785b70b7201bc0d18d69083a057458441018e2e19dc2d190f92e5a299c0c08be7176622348da83d902523802075d5cf177d0376ae78afe817302e405ed73717a102e602385a9178901a646f80bc80bb2e1c05c403f893e017200ac1b500d1003664d800d00da2a62006c03f07ae311c06e8ca901d600542d985a30b42333c645910d21f251240c083eb11222e6c54c80d112ce0a5c00640dd8b3a005606e8ccf002a16a408040878b1e021c0bc41019952037400a8cb501d6040457695cf186e4bac67f95bf115e22e489187cf01d60f646d083b08203005465a80eb1532302428683d900ce3abc1d88ccb0e5203ac38b83f10c9a0d242a08a7e81bb2a6494a8bcb2e6e311c14e877f07d600544b380ea80cb06d403292af16b60ddc80e81c71e65005654c806d002902660da809881b70374264409381263a42069c3631e39024e77b836101b50136080804c80f707ac14a403b8aca00ec2e340398af20f1c01c8ddf020500e604981110332506c6ef8125078e15e408a813100f6034c01c81db0239034e0498111078e034c0cc4131a836171c09041159bbe15e495a83c7012604440cc80392836171c4228114824b1e2c2bc81252b923a540d28fbc824b0f1c3c585790be2024c0888199024a3a34a0d85c71d2616dc59a81c91d1e4ad401c8114825f4ad401c41258f1615e42f881ab1f8e3f0ca0d85c71f8a16d459a80930222066430395a525820ffc04b408f811e2d72082c17d00350276068910c8077015c04e803a81fb199c33785490a86158c8928d4f2bc5028e051818c81ab1bfc083858c817b027c000403180622a4205ac105062e0fec04b4031950603f40188a6705b22a7c39880f5151e1c5c283948d016a29c2018c0fd153e1cc407a8a83017a2a6433b81250d8e126c547850700623a9c54a85cb14f229c205ec0fd153e0494b9f80d50179049619a80fda7c6291c8b985a7151902f62d48a4680672a6c5e6806d008e02f433b80fd2e6e334c0198125078e302c38c97130e621cbc2d58cab198e5cb46464125817a00041ec8c0a81fb02f4624895f1939039e09392af0789039604f81130001036607280d9000102ee79f81d91fb9009e74d8ded01fa02dc013865b26a60b6c8f980032a1e40347d780bb1e9a41640738275024a43a4098812f08c211b421890d2825f3ebc8748165006a543c7a6837f0f0e04bc3d3971b26f654a4106413186c6015c84e41259d36196c8f980031bda4d4c16d80fd016e)) (q (ReplayFast.packedGroup 6 0x15bc75780d903264cd40ca8197001a506c1a882b304621d0caba8705070e006400a90810506045401e802d04790066083804701b229c406180430125004e00285c4801b001475780090e7e15bc06c81930d0e011c2e2857f0ac20ee405140098b8e001606c800503262784a1c968903d21bfc2df8052800b0024002806701e90016001800d00120014b108351273a03d402b874f0032004c09a400d8aca16fc0064009800600242b2810f001b578400640098012000c8b980052c420064719805711a229c402c86bf0e322a5c6e48a9e80330d4424d874f20561faca6f972d0d7e4e7400984de8013002403440158036038c8b9806d0006383409d96bb002a0064077401b80da000c70680d90276015c1a89471070e03a4382801b020e1bcc0388125008204e4a3a80ff06bd006602380030b52070c0ed81171eda041c7b74015825203a2009c3870e0a017a006c17d27f608f2004c0eb014d001e00a80d88007011c006801d039e075400980071fb6007402381cf001a001400b801f002615e40038ddf01f2084c0048e330b7e588403580031fc23d647ef8fd504f600640128fdc8027011c00e81cf03a63bfc009800d000a007402381d5039e074c3c59453004600a408c811b0fd6054c5388f391de257cc12589528027003400b801f0b7e004ca2f938521f2009e0a980c88047003400e8047039e074c013401f801a011c00e81cf03a6005c00f80230b8215940134023803e003402385870dfe19b447b4013808e00740e781d3001a005c06c8023023a053c16a8099013e004c066810502a6006c02b80712056018c2c3858d1dca19940d08e6a8047011c00e81cf03a60034011802781b200147fd800b013e044c77c93f51e621e2c0a982471dd6034c5384025a8be0a7a00fc027001900760069621000a00940b7828b2c2e001c3c580170b66011c784837f20123d9c001801f1d3e07742698035200a0ddc1c08fff1ff207140b182f5003a0eec06389f11fee401c3d484712b32402c2df8e9a804b011c095800d002e00cc2df8025000a15e407c8ddf1c6601ac10981572016000c7de8e9f1ffe40247b38531008a050413d802a80670034096802781f23c92011c0d906a24d0400680f91c66035c109809502fa0f0c04f800b2056008a012c31701b1008e9c780a8803f40240af8002801b005c2e38047001a06e4023800d015e132406c82d5002e163c03081230046027c00f8367001615a404d83890115008e00b8565002b002c072400d81b2008c00b8eaf001600542e383510a7a027c00683c28047005406c80170b8e58649a0811b271e21f200bc047016a036200acc29008d0036334866f09be049a005c01707ee002c53380151212011c1cb8351054e00341e1800b14e2009c00a801707ee242402383a10066082401194a506ee036a011c351054e0f0c1fb80470742008c2bc922901be0554012806f27660aec43e8c288047008c784403394e23fec79682171e120eac011c2b528ee3bc4791810905b60b4473a891b000648d43ce8188801b005c1fb800b14ce29c400a8909008e0ecc2f2800d1ff657240008a8d01823bc41b08f32801b383400b801507ee17941d9800b14ce29c4484804700ca00041b083971de1002e1a882a7001a0f0c0ca80230066008c1a882a7001a0f0c0ca91c5002e0fdc48480152be2002c01380eb008e163c2e389890afe53145ad82c30cf6038405b85e30265008e1a882a7001a0f0c8e2801707ee242400a800b004e03acb9b80471ff60014082801b02de008c2c780a12a5a03ec1c58539037d008e00581050b810036484801707ee005400581070046006c0b78175020a0014b108f2d004e5cdc023835928be4e1422b8073086228ec00680cb0176057428d80c51ecd003633282db05ae0354980800c8047011c1048ded1602163c2e382d7185204fc011400b802a005c1fb97371212011c10b804b00160002013d7371212011c013804d00a20156000804b8096168c08b4051804e01344848217002a005c1fb9737008e002e08382091bda002c047404d804e5cdc00a89090122011a019c1370f31009e00a801707ee2424023804d004e00cc1d985e500822d6c8db85c68067163c06483ab008e0d6401980510b8e30a40a4837d00450146796962108ae28ec0784033808e14a400f88a11e5a58840ac88b5164e115c001886d147600cc64186cd224e3202013c0151212011c028945f0132009c0644051abc2005400b83f71212011c1d985e5032a012402880410b8e02b45ad404182b20102028c6ff24e22674070404d802a005cb9b890906a2051c315850d2b9e038402695e10b0e01241d9899c809b573c28683510c560fdc02a804d0b02127c2508801005e13e407e404d8d2a143406a858d230e47144ce8989032a02e47d180aa802b005c4848351009a126c04380150c5643e406a80e1008606540cb899d05e50056153813d009a126c00b83f71212011c1a880151ff60564020810701aa19b41c3805100be4be40594015808e171c1b3801480e7006c0ba8071004e4e8c1d980ce80a337f40e79080809b0134484821700f1013687c8909042e005c02383b30002010c025807f1089012e0908a9280870ecc2bc812e802f5cdc484804706a20a9c1e2804b002e0bb40218051042e01340518579258256743c5807500e6) (q (ReplayFast.packedGroup 4 0x1f400780b122da0364023891301ca15e403d900e801f01f40238017032a065c004808302e22114a228c9513b2244cbad857903924622006c3c1001300140048a911526166c00480312e6e2a7a004c013153e03640028a9313420202002c0070032003c00485bf00ee02f40a780050202117405280dd0696000c9ce858f0df6160405f9425007e047406c80490676051447c88d5002a050c0724009803600348b280088037001400780470032047401b85c1240a0414066401981b2006c00c8005008e5cdc0df401b803200140b284e32e6e5b1c042805b18ea16945574019801e001cae78005004e5aea007c00f1d5e001a009d73701b1003e007808d0239003e004800f00260014001929d0b8e171404d8f52801f004c002800f00064abc00c910101b1006606c80050026003c9cd8003253a01d400d80190191006e938858f030e10542614019801e000c1da80050026171c94e929f273600642bf941b05323d4a00cc003000a004c02e92ae801f003c002806d001a00c4042945f03ea0b5463a80f318e62abc1f583c705d5004e00c8013008d0066007800d03e5005608583b3029a102a009cb5b001f002404e8002800b0014003400d83260362004c06d170e00c2002c0050012000cb44806d001e03d2004c0090026026c2bf8005001e) (ReplayFast.packedGroup 3 0x1201b4001800d000201b40028217001619ec3cc80072bf50036005809e8003002c04f806d0f16001410b8047000200e45ad400b800a002c036800d002a011a006c00b2b860362005c00d00160362006c00d000a0364b9b806d0041003603680d9001a000c1d9803a801b003c006800701a1003e0368217008e244c05185790022003c068401180da085c7f8400d8a1a01b410b80d9008e0ecc2c584a1093e00441f580d90f1605441c0804f005e0b6c1ab4007801201b40038013002e011c00680d9001e0ecc00ac0550011003e00b857f01b20d443f582b31c1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34421 : (runProg 6 (evenMask 217) (s34421,get4 s34421 0) p34421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h47 h64 h78 h90 h91 h96 h104 h106 h109 h111 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s34421 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3555,(R Z7358 u46 46),(R u1 Z4 1)⟩,⟨Z771,Z4596,Z771,Z771⟩,⟨Z1595,(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106),Z1595,Z1595⟩,⟨Z2649,Z6362,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z176 1),Z3789,(R Z7663 u46 46),(R u1 Z176 1)⟩,⟨(R u68 Z999 68),(R (R Z4798 u78 78) u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),Z6740,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4069 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1160,Z4926,Z1160,Z1160⟩,⟨Z2055,Z5707,Z2055,Z2055⟩,⟨(R u121 Z2934 121),Z6917,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z599,(R (R Z4433 u32 32) u96 96),Z599,Z599⟩,⟨(R u91 Z1384 91),Z5056,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u109 Z2330 109),Z5990,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R (R (R Z3263 u111 111) u123 123) u125 125),(R Z7091 u46 46),(R (R (R Z3263 u111 111) u123 123) u125 125),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3610,(R Z7449 u46 46),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),Z4663,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1723,(R (R Z5379 u90 90) u106 106),Z1723,Z1723⟩,⟨Z2683,(R Z6509 u104 104),Z2683,Z2683⟩⟩,⟨⟨Z237,Z3858,Z7733,Z237⟩,⟨(R u53 Z1043 53),(R Z4838 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2807 53),Z6779,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z436,Z4118,Z436,Z436⟩,⟨Z1192,(R Z4950 u90 90),Z1192,Z1192⟩,⟨(R Z2158 u46 46),Z5749,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2973 121),Z6957,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z657,(R (R Z4455 u32 32) u96 96),Z657,Z657⟩,⟨Z1447,(R (R Z5126 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u47 Z2410 47),(R Z6086 u46 46),(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3375,(R Z7148 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3684,Z7502,(R u68 (R u65 Z65 65) 68)⟩,⟨Z891,(R Z4734 u78 78),Z891,Z891⟩,⟨Z1787,(R (R Z5512 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2713,Z6602,Z2713,Z2713⟩⟩,⟨⟨Z301,Z3882,(R (R Z7790 u64 64) u128 128),Z301⟩,⟨Z1093,(R (R Z4861 u78 78) u106 106),Z1093,Z1093⟩,⟨(R Z1971 u104 104),(R (R Z5640 u32 32) u96 96),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2845 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z517 u27 27),(R (R (R Z4263 u32 32) u90 90) u96 96),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1232 u96 96),(R (R Z4990 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z5787 u106 106),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3093,(R Z7016 u104 104),Z3093,Z3093⟩⟩,⟨⟨Z711,Z4490,Z711,Z711⟩,⟨(R Z1497 u125 125),(R (R Z5236 u32 32) u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z6174,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3425,Z7192,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3727,(R (R Z7577 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u91 Z954 91),(R Z4756 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1818,Z5553,Z1818,Z1818⟩,⟨(R u117 Z2740 117),(R (R Z6685 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z334,(R (R (R Z4000 u32 32) u78 78) u96 96),(R Z7835 u104 104),Z334⟩,⟨Z1123,(R Z4893 u78 78),Z1123,Z1123⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5665 u106 106),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R (R Z2910 u104 104) u128 128),(R (R (R Z6880 u46 46) u64 64) u128 128),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4374,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1300,(R Z5017 u106 106),Z1300,Z1300⟩,⟨Z2268,Z5851,Z2268,Z2268⟩,⟨(R Z3183 u46 46),(R Z7062 u104 104),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z733,Z4546,Z733,Z733⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5276 u106 106),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2600,(R (R Z6290 u64 64) u128 128),Z2600,Z2600⟩,⟨Z3491,(R (R Z7286 u64 64) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3581,(R (R (R Z7387 u64 64) u104 104) u128 128),(R u1 Z9 1)⟩,⟨(R Z781 u32 32),Z4604,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1599,(R (R (R Z5348 u32 32) u90 90) u96 96),Z1599,Z1599⟩,⟨(R Z2663 u123 123),Z6394,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u1 Z186 1),Z3823,(R (R (R Z7677 u64 64) u104 104) u128 128),(R u1 Z186 1)⟩,⟨(R u68 Z1008 68),(R Z4825 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1877 53),(R (R Z5603 u32 32) u96 96),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2780 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4078,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1164,Z4931,Z1164,Z1164⟩,⟨(R u57 Z2091 57),(R Z5716 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R Z6931 u64 64) u128 128),(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩⟩,⟨⟨(R Z624 u45 45),(R (R Z4441 u32 32) u96 96),(R Z624 u45 45),(R Z624 u45 45)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5086 u90 90),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z6014 u46 46),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3331,Z7108,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,Z7456,(R u65 Z31 65)⟩,⟨(R u65 Z840 65),Z4682,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,(R Z5405 u90 90),Z1735,Z1735⟩,⟨Z2697,Z6538,Z2697,Z2697⟩⟩,⟨⟨Z250,Z3862,(R (R Z7747 u64 64) u128 128),Z250⟩,⟨(R u117 Z1059 117),(R Z4843 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1931,(R (R Z5621 u32 32) u96 96),Z1931,Z1931⟩,⟨(R u53 Z2817 53),(R Z6787 u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,⟨(R Z1207 u32 32),(R Z4969 u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2162 u46 46),(R Z5758 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3000 57),(R (R Z6970 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z664,(R (R Z4460 u32 32) u96 96),Z664,Z664⟩,⟨Z1470,(R Z5138 u106 106),Z1470,Z1470⟩,⟨(R u47 Z2420 47),Z6110,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3384,(R Z7154 u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3692,(R (R Z7511 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z913,(R Z4739 u78 78),Z913,Z913⟩,⟨Z1796,(R (R Z5518 u32 32) u96 96),Z1796,Z1796⟩,⟨Z2717,(R (R Z6626 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨Z306,Z3899,Z7801,Z306⟩,⟨Z1103,(R Z4870 u78 78),Z1103,Z1103⟩,⟨Z1975,(R (R Z5646 u32 32) u96 96),Z1975,Z1975⟩,⟨Z2857,(R (R Z6847 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R u91 Z525 91),(R (R Z4274 u90 90) u106 106),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u57 Z1242 57),Z4998,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2241 u111 111) u123 123),Z5801,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R (R Z3100 u123 123) u128 128),(R (R (R Z7026 u64 64) u104 104) u128 128),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨(R u47 Z715 47),(R Z4514 u106 106),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1505,(R (R Z5242 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2507,(R Z6210 u104 104),Z2507,Z2507⟩,⟨Z3441,Z7200,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3754,(R (R Z7604 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z966,(R Z4775 u78 78),Z966,Z966⟩,⟨(R u4 Z1828 4),Z5576,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),Z6713,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4013 u78 78),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1127,(R Z4898 u78 78),Z1127,Z1127⟩,⟨(R Z2029 u111 111),Z5678,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2917 57),Z6886,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4394,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1311,Z5025,Z1311,Z1311⟩,⟨Z2276,Z5860,Z2276,Z2276⟩,⟨Z3204,Z7070,Z3204,Z3204⟩⟩,⟨⟨Z739,(R Z4554 u106 106),Z739,Z739⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z5294,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2607,Z6306,Z2607,Z2607⟩,⟨Z3501,Z7297,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3586,Z7402,(R u1 Z14 1)⟩,⟨Z793,Z4612,Z793,Z793⟩,⟨(R u65 Z1689 65),(R Z5359 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,(R Z6426 u104 104),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z208 65),Z3829,(R (R Z7687 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1900 117),(R (R Z5607 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2784 117),(R Z6758 u104 104),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4088,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1177,Z4935,Z1177,Z1177⟩,⟨(R u121 Z2125 121),Z5723,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2949 57),Z6936,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u109 Z640 109),(R (R Z4445 u32 32) u96 96),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1410,(R (R Z5116 u32 32) u96 96),Z1410,Z1410⟩,⟨(R u109 Z2377 109),Z6034,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3351,(R Z7131 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3641,(R (R Z7467 u64 64) u128 128),Z35⟩,⟨(R u65 Z854 65),Z4698,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1760 u106 106),(R Z5411 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2701,(R Z6554 u46 46),Z2701,Z2701⟩⟩,⟨⟨Z264,Z3874,(R (R (R Z7758 u64 64) u104 104) u128 128),Z264⟩,⟨(R u117 Z1067 117),(R (R Z4849 u78 78) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1948 u46 46),(R (R Z5632 u32 32) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2821 53),Z6797,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z466,Z4178,Z466,Z466⟩,⟨Z1212,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1212,Z1212⟩,⟨(R u47 Z2196 47),(R Z5776 u106 106),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z3011 57),Z6982,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4466 u32 32) u96 96),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1475,(R Z5197 u90 90),Z1475,Z1475⟩,⟨(R u47 Z2426 47),Z6134,(R u47 Z2426 47),(R u47 Z2426 47)⟩,⟨Z3390,(R (R Z7172 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3710,(R (R Z7538 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z924,(R Z4744 u78 78),Z924,Z924⟩,⟨Z1803,Z5523,Z1803,Z1803⟩,⟨(R u53 Z2725 53),(R Z6654 u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z322,Z3939,Z7810,Z322⟩,⟨Z1113,(R Z4874 u78 78),Z1113,Z1113⟩,⟨Z1984,(R (R Z5650 u32 32) u96 96),Z1984,Z1984⟩,⟨(R Z2881 u64 64),(R (R Z6855 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4290 u90 90),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5003,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2246,Z5813,Z2246,Z2246⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7038,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z719,Z4519,Z719,Z719⟩,⟨Z1509,(R (R Z5246 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6230 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3458,(R (R Z7226 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3763,(R (R Z7632 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u4 Z978 4),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),(R (R Z5587 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6719,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4026 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1132,(R Z4902 u78 78),Z1132,Z1132⟩,⟨Z2038,Z5695,Z2038,Z2038⟩,⟨(R u57 Z2922 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4421 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1369 91),Z5038,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2289 u106 106),Z5867,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7074,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z748,(R Z4564 u106 106),Z748,Z748⟩,⟨Z1569,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1569,Z1569⟩,⟨Z2611,Z6322,Z2611,Z2611⟩,⟨Z3531,(R Z7303 u46 46),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R Z7428 u104 104),(R u65 Z21 65)⟩,⟨(R (R Z808 u78 78) u96 96),Z4652,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u65 Z1700 65),(R Z5372 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2675,(R Z6470 u104 104),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z218 65),Z3839,(R (R (R Z7722 u64 64) u104 104) u128 128),(R u65 Z218 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1909 117),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2788 117),Z6769,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4106,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1181,(R Z4941 u90 90),Z1181,Z1181⟩,⟨Z2140,Z5737,Z2140,Z2140⟩,⟨(R u57 Z2953 57),(R (R Z6945 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4449 u32 32) u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1420 u32 32),(R (R Z5121 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u47 Z2406 47),Z6074,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3357,(R Z7139 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3651,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z879,Z4718,Z879,Z879⟩,⟨(R Z1764 u106 106),(R Z5416 u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2706,(R Z6577 u104 104),Z2706,Z2706⟩⟩,⟨⟨Z277,Z3878,(R Z7772 u46 46),Z277⟩,⟨Z1082,(R Z4854 u78 78),Z1082,Z1082⟩,⟨Z1959,(R (R Z5636 u32 32) u96 96),Z1959,Z1959⟩,⟨(R u117 Z2835 117),Z6820,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4226,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1224,(R (R Z4986 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2217,(R Z5781 u106 106),Z2217,Z2217⟩,⟨(R Z3073 u64 64),(R (R Z7008 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z707,(R Z4474 u106 106),Z707,Z707⟩,⟨Z1485,(R (R Z5222 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u47 Z2463 47),(R Z6153 u46 46),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3417,(R Z7184 u46 46),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3716,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u91 Z945 91),(R Z4749 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1814,Z5536,Z1814,Z1814⟩,⟨(R u53 Z2735 53),(R (R (R Z6669 u64 64) u104 104) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z329,(R (R Z3987 u78 78) u90 90),(R Z7821 u104 104),Z329⟩,⟨Z1117,(R Z4885 u78 78),Z1117,Z1117⟩,⟨Z2000,Z5657,Z2000,Z2000⟩,⟨(R (R Z2906 u104 104) u128 128),(R (R Z6868 u64 64) u128 128),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4302 u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u121 Z1280 121),Z5009,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2258,Z5839,Z2258,Z2258⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7052 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u47 Z723 47),Z4530,(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1519,(R Z5258 u106 106),Z1519,Z1519⟩,⟨Z2576,Z6254,Z2576,Z2576⟩,⟨Z3472,(R (R Z7256 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3780,Z7643,(R u68 Z172 68)⟩,⟨(R u4 Z986 4),(R (R Z4792 u78 78) u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1853 68),(R (R Z5593 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2756 53),Z6733,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4046 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1141,(R Z4911 u106 106),Z1141,Z1141⟩,⟨Z2046,Z5699,Z2046,Z2046⟩,⟨(R u57 Z2928 57),Z6907,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4428 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1375 91),Z5050,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2293,Z5958,Z2293,Z2293⟩,⟨(R Z3233 u64 64),(R (R Z7081 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z756 u111 111),(R Z4579 u106 106),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u91 Z1591 91),(R Z5336 u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2635,Z6342,Z2635,Z2635⟩,⟨Z3546,(R (R Z7331 u64 64) u128 128),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,(R (R Z7361 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z773,Z4598,Z773,Z773⟩,⟨(R u91 Z1596 91),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2658,(R Z6377 u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z180 1),Z3801,(R (R Z7666 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u68 Z1002 68),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1865 u104 104),(R (R Z5599 u32 32) u96 96),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2761 53),(R Z6742 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4070 u32 32) u96 96),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1161,(R Z4927 u106 106),Z1161,Z1161⟩,⟨Z2056,(R Z5708 u106 106),Z2056,Z2056⟩,⟨(R u121 Z2942 121),Z6923,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z602,(R (R Z4434 u32 32) u96 96),Z602,Z602⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5060 u32 32) u96 96),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u109 Z2339 109),Z5994,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3317,(R (R Z7094 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R (R Z7452 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u1 Z819 1),Z4666,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1726,(R (R Z5381 u90 90) u106 106),Z1726,Z1726⟩,⟨Z2684,(R Z6510 u104 104),Z2684,Z2684⟩⟩,⟨⟨Z243,Z3859,Z7739,Z243⟩,⟨(R u117 Z1053 117),(R (R Z4839 u78 78) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,(R (R Z5618 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u53 Z2808 53),Z6781,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z440,Z4120,Z440,Z440⟩,⟨Z1195,(R Z4951 u90 90),Z1195,Z1195⟩,⟨(R Z2159 u46 46),Z5751,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2974 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z658,(R (R Z4457 u32 32) u96 96),Z658,Z658⟩,⟨Z1458,Z5127,Z1458,Z1458⟩,⟨(R u47 Z2411 47),Z6094,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3376,Z7150,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3689,Z7504,(R u4 (R u1 Z89 1) 4)⟩,⟨Z897,(R (R Z4735 u78 78) u90 90),Z897,Z897⟩,⟨Z1788,(R (R Z5514 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2714,(R Z6606 u104 104),Z2714,Z2714⟩⟩,⟨⟨Z302,Z3883,(R (R (R Z7793 u46 46) u64 64) u128 128),Z302⟩,⟨Z1098,(R (R Z4863 u78 78) u106 106),Z1098,Z1098⟩,⟨(R Z1972 u104 104),(R (R Z5642 u32 32) u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2846 117),Z6839,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z518 u27 27),(R (R (R Z4264 u32 32) u90 90) u96 96),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R Z1233 u96 96),Z4991,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z5788 u106 106),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z3094,(R Z7018 u46 46),Z3094,Z3094⟩⟩,⟨⟨(R u47 Z712 47),Z4494,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R Z1498 u125 125),(R (R (R Z5237 u32 32) u96 96) u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2502 u104 104) u111 111),Z6182,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨Z3427,(R Z7196 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3729,Z7586,(R u68 Z161 68)⟩,⟨Z956,(R Z4761 u78 78),Z956,Z956⟩,⟨(R u4 Z1822 4),Z5555,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4002 u78 78),(R (R (R Z7836 u64 64) u104 104) u128 128),(R u4 Z335 4)⟩,⟨Z1124,(R Z4894 u78 78),Z1124,Z1124⟩,⟨(R Z2026 u104 104),(R Z5668 u106 106),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R (R Z2911 u104 104) u128 128),(R (R Z6883 u64 64) u128 128),(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4378,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1302,(R Z5019 u106 106),Z1302,Z1302⟩,⟨Z2273,Z5855,Z2273,Z2273⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7064 u46 46),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z734,Z4549,Z734,Z734⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z5279,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2601,Z6294,Z2601,Z2601⟩,⟨Z3493,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3582,(R (R Z7391 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R Z783 u32 32),Z4606,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1603 u96 96),(R (R (R Z5349 u32 32) u90 90) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2665 u123 123),(R (R Z6398 u64 64) u128 128),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z202 65),Z3826,(R (R Z7681 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1881 53),(R (R Z5604 u32 32) u96 96),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2781 117),Z6748,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z395 1),Z4080,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1165,Z4932,Z1165,Z1165⟩,⟨(R u57 Z2093 57),Z5718,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2946,Z6932,Z2946,Z2946⟩⟩,⟨⟨Z637,(R (R Z4442 u32 32) u96 96),Z637,Z637⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5087 u90 90),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6022,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3333,Z7109,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R Z7457 u46 46),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),Z4690,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1738,(R Z5407 u90 90),Z1738,Z1738⟩,⟨Z2698,Z6542,Z2698,Z2698⟩⟩,⟨⟨Z251,Z3866,(R Z7748 u104 104),Z251⟩,⟨(R u117 Z1062 117),(R Z4845 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1937,(R (R Z5622 u32 32) u96 96),Z1937,Z1937⟩,⟨(R u53 Z2818 53),(R Z6789 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z461,Z4146,Z461,Z461⟩,⟨(R Z1208 u32 32),Z4975,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2189,(R Z5760 u106 106),Z2189,Z2189⟩,⟨(R u57 Z3001 57),(R Z6976 u104 104),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z666,(R (R Z4461 u32 32) u96 96),Z666,Z666⟩,⟨Z1471,(R Z5153 u106 106),Z1471,Z1471⟩,⟨(R u47 Z2421 47),Z6114,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3385,(R (R (R Z7162 u64 64) u104 104) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3696,(R (R Z7521 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z914 u90 90),(R Z4740 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1797,(R (R Z5519 u32 32) u96 96),Z1797,Z1797⟩,⟨Z2718,(R Z6630 u104 104),Z2718,Z2718⟩⟩,⟨⟨Z310,(R Z3911 u90 90),(R Z7803 u104 104),Z310⟩,⟨Z1104,(R Z4871 u78 78),Z1104,Z1104⟩,⟨(R Z1976 u104 104),(R (R Z5647 u32 32) u96 96),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2859,Z6848,Z2859,Z2859⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4275 u90 90) u106 106),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u57 Z1253 57),Z5000,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2242,Z5804,Z2242,Z2242⟩,⟨(R (R Z3101 u123 123) u128 128),(R (R Z7030 u64 64) u128 128),(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨Z716,(R Z4516 u106 106),Z716,Z716⟩,⟨Z1506,(R (R Z5243 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6214,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3443,(R (R Z7201 u64 64) u128 128),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3756,Z7610,(R u68 Z165 68)⟩,⟨Z970,(R Z4777 u78 78),Z970,Z970⟩,⟨(R u4 Z1831 4),Z5582,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),Z6714,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4015 u78 78),(R (R Z7848 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1128,(R Z4899 u78 78),Z1128,Z1128⟩,⟨Z2032,Z5687,Z2032,Z2032⟩,⟨(R u57 Z2918 57),Z6891,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4398,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1313,Z5026,Z1313,Z1313⟩,⟨Z2278,Z5862,Z2278,Z2278⟩,⟨(R (R Z3205 u125 125) u128 128),Z7071,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z742,(R Z4556 u106 106),Z742,Z742⟩,⟨Z1553,Z5302,Z1553,Z1553⟩,⟨Z2608,Z6310,Z2608,Z2608⟩,⟨Z3503,Z7298,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R (R Z7410 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R (R Z805 u78 78) u96 96),Z4614,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u65 Z1692 65),(R Z5362 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2671,(R (R Z6446 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z212 65),Z3830,(R (R Z7696 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2785 117),Z6759,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4094,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1178,Z4936,Z1178,Z1178⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5724,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2950 57),Z6937,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4446 u32 32) u96 96),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R (R Z5117 u32 32) u96 96) u106 106),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u109 Z2382 109),Z6042,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3352,(R Z7133 u46 46),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3642,(R (R Z7473 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z859,Z4706,Z859,Z859⟩,⟨Z1761,(R Z5412 u90 90),Z1761,Z1761⟩,⟨Z2703,Z6562,Z2703,Z2703⟩⟩,⟨⟨Z270,Z3875,(R (R Z7762 u64 64) u128 128),Z270⟩,⟨(R u117 Z1069 117),(R Z4850 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1949 u46 46),(R (R Z5633 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2822 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4186,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1215,(R (R Z4982 u32 32) u96 96),Z1215,Z1215⟩,⟨Z2198,(R Z5778 u106 106),Z2198,Z2198⟩,⟨(R u57 Z3013 57),(R (R Z6991 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4467 u32 32) u96 96),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1476,(R Z5201 u90 90),Z1476,Z1476⟩,⟨Z2454,(R Z6145 u104 104),Z2454,Z2454⟩,⟨Z3412,Z7173,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3712,(R (R Z7545 u64 64) u128 128),(R u4 Z150 4)⟩,⟨(R Z938 u27 27),(R Z4746 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1805,Z5531,Z1805,Z1805⟩,⟨(R u53 Z2726 53),(R (R Z6657 u46 46) u104 104),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z323,Z3963,(R (R (R Z7814 u46 46) u64 64) u128 128),Z323⟩,⟨Z1114,(R Z4875 u78 78),Z1114,Z1114⟩,⟨(R u47 Z1986 47),(R (R Z5651 u32 32) u96 96),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R Z2883 u64 64),Z6856,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4291 u90 90),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5005,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2248,Z5815,Z2248,Z2248⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7042,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u47 Z720 47),Z4520,(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1510,Z5247,Z1510,Z1510⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6234,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3469,(R (R Z7237 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3775,Z7633,(R u68 Z169 68)⟩,⟨(R u4 Z980 4),(R (R Z4787 u78 78) u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,(R Z6725 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z352 4),(R Z4030 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1134,(R Z4903 u78 78),Z1134,Z1134⟩,⟨Z2040,Z5696,Z2040,Z2040⟩,⟨(R u57 Z2925 57),Z6902,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4422 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1370 91),Z5041,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2290 u106 106),Z5868,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3209 u125 125),(R Z7076 u104 104),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R Z753 u111 111),(R Z4566 u106 106),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1573,(R Z5329 u90 90),Z1573,Z1573⟩,⟨Z2613,(R Z6326 u104 104),Z2613,Z2613⟩,⟨Z3534,Z7305,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R (R Z7433 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R Z809 u96 96),Z4654,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1706,(R (R Z5375 u90 90) u106 106),Z1706,Z1706⟩,⟨Z2677,Z6474,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z219 65),Z3840,(R (R Z7726 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2789 117),(R Z6773 u104 104),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4108,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,(R (R Z4942 u90 90) u106 106),Z1182,Z1182⟩,⟨Z2151,Z5740,Z2151,Z2151⟩,⟨(R u57 Z2954 57),Z6946,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z653,(R (R Z4450 u32 32) u96 96),Z653,Z653⟩,⟨(R u91 Z1429 91),(R (R Z5123 u32 32) u96 96),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u47 Z2407 47),(R Z6077 u104 104),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3359,(R Z7141 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3674,(R (R Z7488 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z882,Z4720,Z882,Z882⟩,⟨Z1765,(R (R Z5509 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2707,(R Z6578 u104 104),Z2707,Z2707⟩⟩,⟨⟨(R Z279 u78 78),Z3879,(R (R Z7775 u64 64) u128 128),(R Z279 u78 78)⟩,⟨Z1087,(R Z4855 u78 78),Z1087,Z1087⟩,⟨Z1967,(R (R Z5637 u32 32) u96 96),Z1967,Z1967⟩,⟨(R u117 Z2836 117),Z6821,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z493,Z4250,Z493,Z493⟩,⟨(R Z1229 u96 96),(R (R Z4987 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2219,(R Z5782 u106 106),Z2219,Z2219⟩,⟨(R Z3074 u64 64),(R Z7012 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z708,Z4478,Z708,Z708⟩,⟨Z1487,Z5226,Z1487,Z1487⟩,⟨Z2472,(R Z6154 u46 46),Z2472,Z2472⟩,⟨Z3418,Z7186,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3719,(R (R Z7566 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z947,(R Z4750 u78 78),Z947,Z947⟩,⟨Z1815,(R Z5542 u106 106),Z1815,Z1815⟩,⟨(R u53 Z2736 53),(R (R (R Z6670 u64 64) u104 104) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z330,(R Z3994 u78 78),(R (R (R Z7822 u64 64) u104 104) u128 128),Z330⟩,⟨Z1119,(R Z4889 u78 78),Z1119,Z1119⟩,⟨Z2016,Z5660,Z2016,Z2016⟩,⟨(R Z2907 u128 128),(R (R (R Z6873 u64 64) u104 104) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4303 u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1290,Z5010,Z1290,Z1290⟩,⟨Z2264,Z5843,Z2264,Z2264⟩,⟨(R Z3180 u64 64),Z7053,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u47 Z724 47),Z4534,(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1520,Z5261,Z1520,Z1520⟩,⟨Z2581,(R Z6270 u104 104),Z2581,Z2581⟩,⟨Z3475,(R (R Z7264 u64 64) u128 128),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3782,(R (R Z7651 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u4 Z987 4),(R (R Z4793 u78 78) u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1854 68),(R (R Z5594 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2757 53),Z6734,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4050,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1146,(R Z4921 u90 90),Z1146,Z1146⟩,⟨Z2047,Z5701,Z2047,Z2047⟩,⟨(R u57 Z2929 57),Z6910,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1378 91),Z5052,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2294 u106 106),Z5966,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z7083,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R Z757 u111 111),(R Z4586 u106 106),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u91 Z1592 91),(R Z5339 u90 90),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2639,(R (R Z6346 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3547,Z7334,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3566,(R (R Z7369 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R Z779 u32 32),Z4600,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u91 Z1597 91),(R (R (R Z5345 u32 32) u90 90) u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2660 u123 123),(R Z6378 u104 104),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u1 Z181 1),Z3806,Z7671,(R u1 Z181 1)⟩,⟨(R u68 Z1004 68),(R Z4819 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,(R (R Z5601 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u53 Z2762 53),(R Z6744 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z387,(R (R Z4071 u32 32) u96 96),Z387,Z387⟩,⟨Z1162,Z4928,Z1162,Z1162⟩,⟨Z2083,(R Z5710 u106 106),Z2083,Z2083⟩,⟨(R u121 Z2943 121),(R Z6926 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z620,(R (R Z4435 u32 32) u96 96),Z620,Z620⟩,⟨(R (R u91 Z1390 91) u123 123),Z5061,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z6002,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3319,(R (R Z7106 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,Z7453,(R u65 Z29 65)⟩,⟨(R u1 Z823 1),Z4670,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,(R Z5403 u90 90),Z1729,Z1729⟩,⟨Z2693,Z6526,Z2693,Z2693⟩⟩,⟨⟨Z248,Z3860,(R (R Z7740 u64 64) u128 128),Z248⟩,⟨(R u117 Z1056 117),(R Z4840 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1925,(R (R Z5619 u32 32) u96 96),Z1925,Z1925⟩,⟨(R u53 Z2809 53),Z6783,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z452,(R (R Z4137 u32 32) u96 96),Z452,Z452⟩,⟨(R Z1203 u32 32),(R (R Z4966 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2160,(R Z5754 u106 106),Z2160,Z2160⟩,⟨(R u121 Z2977 121),Z6964,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z660,(R (R Z4458 u32 32) u96 96),Z660,Z660⟩,⟨Z1459,Z5134,Z1459,Z1459⟩,⟨(R u47 Z2418 47),(R (R Z6098 u64 64) u128 128),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3380,(R (R Z7151 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3690,(R Z7506 u104 104),(R u4 (R u1 Z90 1) 4)⟩,⟨Z903,(R Z4737 u78 78),Z903,Z903⟩,⟨Z1789,(R (R Z5516 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2715,Z6622,Z2715,Z2715⟩⟩,⟨⟨Z303,Z3884,(R (R Z7796 u64 64) u128 128),Z303⟩,⟨Z1100,(R (R Z4864 u78 78) u106 106),Z1100,Z1100⟩,⟨(R Z1973 u104 104),(R (R Z5643 u32 32) u96 96),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2847 117),(R Z6842 u104 104),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4266 u90 90),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1234 u96 96),(R Z4992 u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2239 u123 123),Z5796,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3098,(R (R Z7021 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z713,Z4502,Z713,Z713⟩,⟨(R Z1499 u125 125),(R (R Z5238 u32 32) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6190,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3428,Z7197,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3732,(R (R Z7587 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u91 Z958 91),(R Z4767 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1825 4),Z5556,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2742 117),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4006 u78 78),(R (R (R (R Z7839 u46 46) u64 64) u104 104) u128 128),(R u4 Z339 4)⟩,⟨Z1125,(R Z4895 u78 78),Z1125,Z1125⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5671 u106 106),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u57 Z2914 57),Z6884,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4382 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1305,(R Z5020 u106 106),Z1305,Z1305⟩,⟨Z2274,Z5856,Z2274,Z2274⟩,⟨Z3202,Z7066,Z3202,Z3202⟩⟩,⟨⟨Z736,Z4550,Z736,Z736⟩,⟨(R (R Z1550 u78 78) u96 96),Z5284,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2602,Z6298,Z2602,Z2602⟩,⟨Z3498,(R (R Z7292 u64 64) u128 128),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3583,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R Z784 u32 32),Z4608,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1659,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1659,Z1659⟩,⟨Z2666,Z6402,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z206 65),Z3827,(R Z7683 u46 46),(R u65 Z206 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1883 53),(R (R Z5605 u32 32) u96 96),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2782 117),Z6749,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4082 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1174,Z4933,Z1174,Z1174⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5721,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2947 57),Z6934,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z4443 u32 32) u96 96),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1394,(R (R Z5102 u32 32) u96 96),Z1394,Z1394⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R Z6026 u64 64) u128 128),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨Z3337,(R (R Z7117 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3637,Z7459,(R u65 Z33 65)⟩,⟨(R u65 Z845 65),Z4692,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R Z5408 u90 90),Z1744,Z1744⟩,⟨Z2699,(R Z6546 u104 104),Z2699,Z2699⟩⟩,⟨⟨Z254,Z3868,Z7749,Z254⟩,⟨(R u117 Z1064 117),(R Z4847 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1940,(R (R Z5623 u32 32) u96 96),Z1940,Z1940⟩,⟨(R u53 Z2819 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z462,Z4154,Z462,Z462⟩,⟨Z1209,(R (R Z4979 u32 32) u96 96),Z1209,Z1209⟩,⟨Z2191,(R Z5769 u106 106),Z2191,Z2191⟩,⟨(R u57 Z3002 57),Z6980,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z669,(R (R Z4462 u32 32) u96 96),Z669,Z669⟩,⟨Z1472,(R Z5156 u106 106),Z1472,Z1472⟩,⟨(R u47 (R Z2423 u45 45) 47),Z6126,(R u47 (R Z2423 u45 45) 47),(R u47 (R Z2423 u45 45) 47)⟩,⟨Z3386,(R (R Z7166 u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3707,Z7522,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z916 u90 90),(R (R Z4741 u78 78) u106 106),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1799,(R (R Z5520 u32 32) u96 96),Z1799,Z1799⟩,⟨(R u53 Z2721 53),Z6634,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z311,(R (R Z3923 u32 32) u96 96),(R Z7806 u104 104),Z311⟩,⟨Z1107,(R Z4872 u78 78),Z1107,Z1107⟩,⟨Z1977,(R (R Z5648 u32 32) u96 96),Z1977,Z1977⟩,⟨Z2878,(R Z6852 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u91 Z531 91),(R Z4278 u90 90),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u57 Z1254 57),Z5001,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2243,Z5809,Z2243,Z2243⟩,⟨(R Z3102 u123 123),(R (R (R Z7033 u46 46) u64 64) u128 128),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨Z717,Z4517,Z717,Z717⟩,⟨Z1507,(R (R Z5244 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6218 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3446,(R (R Z7214 u64 64) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3757,(R (R (R Z7622 u64 64) u104 104) u128 128),(R u68 Z166 68)⟩,⟨(R u4 Z973 4),(R Z4779 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),Z5583,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),Z6716,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4022 u78 78),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1129,(R Z4900 u78 78),Z1129,Z1129⟩,⟨Z2033,Z5693,Z2033,Z2033⟩,⟨(R u57 Z2920 57),Z6892,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4414,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1314,Z5027,Z1314,Z1314⟩,⟨Z2285,Z5865,Z2285,Z2285⟩,⟨(R (R Z3206 u125 125) u128 128),Z7072,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z743,(R Z4562 u106 106),Z743,Z743⟩,⟨Z1567,Z5309,Z1567,Z1567⟩,⟨Z2609,Z6314,Z2609,Z2609⟩,⟨Z3505,Z7299,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R (R Z7422 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R Z806 u78 78),Z4618,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u65 Z1694 65),(R Z5366 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2672,Z6450,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z213 65),Z3833,(R (R Z7704 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1018,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1018,Z1018⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R (R Z5610 u32 32) u96 96) u106 106),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2786 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4098,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1179,(R Z4938 u90 90),Z1179,Z1179⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5732,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2951 57),(R Z6940 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4447 u32 32) u96 96),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1418 u27 27),(R (R Z5118 u32 32) u96 96),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2388,Z6054,Z2388,Z2388⟩,⟨Z3353,(R (R Z7136 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3645,(R (R (R Z7478 u64 64) u104 104) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z864,Z4714,Z864,Z864⟩,⟨(R Z1762 u106 106),(R Z5413 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2704,(R (R Z6565 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R Z275 u78 78),Z3876,(R (R (R Z7765 u46 46) u64 64) u128 128),(R Z275 u78 78)⟩,⟨Z1076,(R Z4852 u78 78),Z1076,Z1076⟩,⟨(R Z1950 u46 46),(R (R Z5634 u32 32) u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2833 117),(R (R Z6817 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4202 u32 32) u96 96),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1218,(R (R Z4984 u32 32) u96 96),Z1218,Z1218⟩,⟨(R u47 Z2207 47),(R Z5779 u106 106),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3052,(R Z6995 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z705,(R (R Z4468 u32 32) u96 96),Z705,Z705⟩,⟨Z1479,(R Z5203 u90 90),Z1479,Z1479⟩,⟨(R u47 Z2459 47),(R Z6146 u104 104),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3413,Z7176,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3713,(R (R Z7551 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z940,(R Z4747 u78 78),Z940,Z940⟩,⟨Z1808,(R Z5532 u106 106),Z1808,Z1808⟩,⟨(R u53 Z2729 53),(R (R Z6658 u46 46) u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z327,(R Z3974 u78 78),(R (R Z7817 u64 64) u128 128),Z327⟩,⟨Z1115,(R Z4883 u78 78),Z1115,Z1115⟩,⟨(R u47 Z1988 47),(R (R Z5652 u32 32) u96 96),(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨Z2892,Z6861,Z2892,Z2892⟩⟩,⟨⟨Z541,(R Z4294 u90 90),Z541,Z541⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5007,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2252,Z5816,Z2252,Z2252⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7043,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u47 Z721 47),Z4526,(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1517,Z5251,Z1517,Z1517⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6238,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3470,(R (R Z7247 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3776,Z7641,(R u68 Z170 68)⟩,⟨(R u4 Z982 4),(R (R (R Z4789 u78 78) u90 90) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),(R (R Z5589 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2754 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4034 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1135,(R (R Z4908 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2042,Z5697,Z2042,Z2042⟩,⟨(R u57 Z2926 57),Z6904,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4425 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1372 91),Z5043,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2291 u106 106),Z5871,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3211,(R Z7078 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R Z754 u111 111),(R Z4570 u106 106),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5331 u90 90),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2623,Z6330,Z2623,Z2623⟩,⟨Z3540,(R (R Z7306 u64 64) u128 128),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R (R Z7443 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R (R Z810 u78 78) u96 96),Z4658,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1712,(R (R Z5376 u90 90) u106 106),Z1712,Z1712⟩,⟨Z2678,(R (R Z6490 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨Z225,Z3841,(R (R (R Z7729 u46 46) u64 64) u128 128),Z225⟩,⟨(R u53 Z1038 53),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1913 117),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2805,(R Z6775 u46 46),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z430 65),Z4110,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1186,(R Z4945 u90 90),Z1186,Z1186⟩,⟨Z2152,Z5742,Z2152,Z2152⟩,⟨(R u57 Z2955 57),Z6949,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z654,(R (R Z4453 u32 32) u96 96),Z654,Z654⟩,⟨(R u91 Z1430 91),(R (R Z5124 u32 32) u96 96),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u47 Z2408 47),(R Z6078 u104 104),(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3372,Z7143,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3675,(R (R Z7500 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z885,Z4726,Z885,Z885⟩,⟨Z1773,(R (R Z5510 u32 32) u96 96),Z1773,Z1773⟩,⟨Z2709,Z6594,Z2709,Z2709⟩⟩,⟨⟨(R Z280 u78 78),Z3880,(R Z7782 u104 104),(R Z280 u78 78)⟩,⟨Z1088,(R Z4858 u78 78),Z1088,Z1088⟩,⟨Z1968,(R (R Z5638 u32 32) u96 96),Z1968,Z1968⟩,⟨(R u117 Z2843 117),(R Z6823 u104 104),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z514 u27 27),(R (R (R Z4261 u32 32) u90 90) u96 96),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1230 u96 96),(R (R Z4988 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2224,(R Z5783 u106 106),Z2224,Z2224⟩,⟨(R Z3075 u64 64),Z7014,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u47 Z709 47),Z4486,(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R Z1495 u125 125),Z5231,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6162,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3422,(R (R Z7187 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3725,Z7567,(R u4 Z158 4)⟩,⟨Z950,(R Z4754 u78 78),Z950,Z950⟩,⟨Z1816,(R Z5548 u106 106),Z1816,Z1816⟩,⟨(R u117 Z2737 117),(R Z6674 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z332,(R (R (R Z3997 u32 32) u78 78) u96 96),(R Z7828 u46 46),Z332⟩,⟨Z1120,(R Z4890 u78 78),Z1120,Z1120⟩,⟨Z2022,Z5661,Z2022,Z2022⟩,⟨(R Z2908 u104 104),(R (R Z6877 u64 64) u128 128),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4310 u90 90),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1296,Z5011,Z1296,Z1296⟩,⟨Z2266,Z5848,Z2266,Z2266⟩,⟨(R (R Z3181 u46 46) u64 64),Z7058,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u47 Z725 47),Z4538,(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1535,Z5262,Z1535,Z1535⟩,⟨Z2582,(R Z6278 u46 46),Z2582,Z2582⟩,⟨Z3488,(R (R Z7271 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3784,Z7658,(R u68 Z174 68)⟩,⟨(R u4 Z989 4),(R (R Z4794 u78 78) u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),(R (R Z5595 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),Z6736,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4058 u90 90),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1151,(R (R Z4924 u32 32) u96 96),Z1151,Z1151⟩,⟨Z2052,Z5702,Z2052,Z2052⟩,⟨(R u121 Z2932 121),(R Z6911 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1379 91),Z5053,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u109 Z2326 109),Z5970,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z7086,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z758,Z4594,Z758,Z758⟩,⟨Z1593,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1593,Z1593⟩,⟨Z2645,Z6354,Z2645,Z2645⟩,⟨Z3548,(R (R Z7342 u64 64) u128 128),Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3570,(R (R Z7376 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z780,Z4602,Z780,Z780⟩,⟨(R u91 Z1598 91),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2661 u123 123),Z6382,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u1 Z182 1),Z3808,(R (R Z7672 u64 64) u128 128),(R u1 Z182 1)⟩,⟨(R u68 Z1006 68),(R Z4822 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),(R (R Z5602 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2763 53),Z6746,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4074,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1163,Z4930,Z1163,Z1163⟩,⟨(R u57 Z2086 57),(R Z5713 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2944 121),(R Z6928 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4436 u32 32) u96 96),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R (R Z5075 u32 32) u90 90) u96 96),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R Z6006 u104 104),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨Z3321,Z7107,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R Z7455 u104 104),(R u65 Z30 65)⟩,⟨(R u1 Z825 1),Z4674,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1734,(R Z5404 u90 90),Z1734,Z1734⟩,⟨Z2694,(R (R Z6530 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨Z249,Z3861,(R Z7742 u104 104),Z249⟩,⟨(R u117 Z1058 117),(R Z4842 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1928,(R (R Z5620 u32 32) u96 96),Z1928,Z1928⟩,⟨(R u53 Z2810 53),Z6785,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z453,(R (R Z4138 u32 32) u96 96),Z453,Z453⟩,⟨Z1205,Z4968,Z1205,Z1205⟩,⟨(R Z2161 u46 46),(R Z5757 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z2998 u90 90) u106 106),(R Z6965 u104 104),(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨Z663,(R (R Z4459 u32 32) u96 96),Z663,Z663⟩,⟨Z1469,Z5136,Z1469,Z1469⟩,⟨(R u47 Z2419 47),Z6106,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3382,(R Z7152 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3691,(R Z7508 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z911 u90 90),(R (R (R Z4738 u32 32) u78 78) u96 96),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1790,(R (R Z5517 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2716,Z6623,Z2716,Z2716⟩⟩,⟨⟨Z304,Z3886,(R Z7797 u104 104),Z304⟩,⟨Z1101,(R (R Z4867 u78 78) u106 106),Z1101,Z1101⟩,⟨(R Z1974 u104 104),(R (R Z5644 u32 32) u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2848 117),(R Z6844 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z523,(R Z4270 u90 90),Z523,Z523⟩,⟨Z1235,Z4995,Z1235,Z1235⟩,⟨(R (R Z2240 u111 111) u123 123),Z5798,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R (R Z3099 u123 123) u128 128),(R (R Z7023 u46 46) u104 104),(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨(R u47 Z714 47),Z4510,(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1500,(R (R Z5240 u32 32) u96 96),Z1500,Z1500⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z6206,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3430,(R Z7198 u46 46),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3750,(R (R Z7596 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u91 Z961 91),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1827 4),Z5558,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),(R (R Z6710 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4010 u78 78) u106 106),(R (R (R Z7842 u64 64) u104 104) u128 128),(R u4 Z340 4)⟩,⟨Z1126,(R Z4897 u78 78),Z1126,Z1126⟩,⟨(R (R Z2028 u104 104) u111 111),Z5677,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u57 Z2916 57),Z6885,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4386,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1310,Z5022,Z1310,Z1310⟩,⟨Z2275,Z5859,Z2275,Z2275⟩,⟨Z3203,(R (R Z7067 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z737,Z4551,Z737,Z737⟩,⟨(R (R Z1551 u78 78) u90 90),Z5293,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2606,Z6302,Z2606,Z2606⟩,⟨Z3500,Z7295,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3585,(R (R Z7397 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z791,Z4610,Z791,Z791⟩,⟨(R u1 Z1663 1),(R (R (R Z5351 u32 32) u90 90) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,(R Z6425 u104 104),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z207 65),Z3828,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u68 Z1013 68),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1887 53),(R (R Z5606 u32 32) u96 96),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2783 117),Z6755,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4086,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1176,Z4934,Z1176,Z1176⟩,⟨(R u121 Z2123 121),Z5722,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2948 57),Z6935,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z639,(R (R Z4444 u32 32) u96 96),Z639,Z639⟩,⟨Z1409,(R (R Z5115 u32 32) u96 96),Z1409,Z1409⟩,⟨(R u109 Z2376 109),Z6030,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3341,(R (R Z7127 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R (R Z7460 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),Z4694,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,(R Z5409 u90 90),Z1750,Z1750⟩,⟨Z2700,Z6550,Z2700,Z2700⟩⟩,⟨⟨Z258,Z3873,(R (R Z7753 u64 64) u128 128),Z258⟩,⟨(R u117 Z1065 117),(R Z4848 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1945 u46 46),(R (R Z5624 u32 32) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2820 53),Z6794,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z464,Z4162,Z464,Z464⟩,⟨Z1211,(R (R Z4980 u32 32) u96 96),Z1211,Z1211⟩,⟨(R u47 Z2194 47),(R Z5770 u106 106),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z3010 57),(R (R Z6981 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4465 u32 32) u96 96),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1474,(R (R (R Z5195 u32 32) u90 90) u96 96),Z1474,Z1474⟩,⟨(R u47 (R Z2425 u45 45) 47),Z6130,(R u47 (R Z2425 u45 45) 47),(R u47 (R Z2425 u45 45) 47)⟩,⟨Z3388,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3708,(R (R Z7530 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z917,(R Z4742 u78 78),Z917,Z917⟩,⟨Z1802,Z5521,Z1802,Z1802⟩,⟨(R u53 Z2722 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z316,(R Z3935 u106 106),(R (R (R Z7807 u64 64) u104 104) u128 128),Z316⟩,⟨Z1110,(R Z4873 u78 78),Z1110,Z1110⟩,⟨(R u47 Z1982 47),(R (R Z5649 u32 32) u96 96),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R Z2880 u64 64),Z6854,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z532,(R Z4286 u90 90),Z532,Z532⟩,⟨(R Z1256 u27 27),(R Z5002 u106 106),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2245,Z5812,Z2245,Z2245⟩,⟨(R (R Z3103 u123 123) u128 128),(R (R Z7036 u64 64) u128 128),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨(R u47 Z718 47),Z4518,(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1508,(R (R Z5245 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6226,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3456,Z7220,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3762,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u4 Z976 4),(R Z4780 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),Z5585,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),Z6717,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4023 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1130,(R Z4901 u78 78),Z1130,Z1130⟩,⟨Z2036,Z5694,Z2036,Z2036⟩,⟨(R u57 Z2921 57),(R Z6895 u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4418,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1368 91),Z5028,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2287,Z5866,Z2287,Z2287⟩,⟨(R (R Z3207 u125 125) u128 128),Z7073,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z745,(R Z4563 u106 106),Z745,Z745⟩,⟨Z1568,Z5311,Z1568,Z1568⟩,⟨Z2610,Z6318,Z2610,Z2610⟩,⟨Z3530,(R Z7301 u104 104),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,Z7424,(R u65 Z20 65)⟩,⟨(R (R Z807 u78 78) u96 96),Z4650,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u65 Z1698 65),(R Z5369 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2673,Z6458,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z214 65),Z3837,(R (R Z7711 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1023,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1023,Z1023⟩,⟨(R u117 Z1907 117),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2787 117),Z6764,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4102,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1180,(R (R (R Z4939 u32 32) u90 90) u96 96),Z1180,Z1180⟩,⟨Z2138,Z5734,Z2138,Z2138⟩,⟨(R u57 Z2952 57),(R Z6942 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u109 Z645 109),(R (R Z4448 u32 32) u96 96),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5120 u32 32) u96 96),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6062,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3355,Z7137,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3647,(R (R Z7482 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z873,Z4716,Z873,Z873⟩,⟨(R Z1763 u106 106),(R Z5414 u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2705,(R (R Z6566 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R Z276 u78 78),Z3877,(R (R Z7768 u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1079,(R Z4853 u78 78),Z1079,Z1079⟩,⟨Z1955,(R (R Z5635 u32 32) u96 96),Z1955,Z1955⟩,⟨(R u117 Z2834 117),Z6819,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4214 u106 106),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1221,(R (R Z4985 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2213,(R Z5780 u106 106),Z2213,Z2213⟩,⟨Z3072,(R (R Z7000 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z706,Z4470,Z706,Z706⟩,⟨Z1481,(R Z5207 u90 90),Z1481,Z1481⟩,⟨(R u47 Z2461 47),Z6149,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3415,(R Z7182 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3715,(R (R (R Z7556 u64 64) u104 104) u128 128),(R u4 Z153 4)⟩,⟨(R Z942 u27 27),(R Z4748 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1813,Z5533,Z1813,Z1813⟩,⟨(R u53 Z2732 53),(R Z6666 u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z328,(R (R Z3986 u78 78) u90 90),(R (R Z7819 u46 46) u104 104),Z328⟩,⟨Z1116,(R Z4884 u78 78),Z1116,Z1116⟩,⟨(R u47 Z1995 47),(R Z5653 u106 106),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨Z2898,(R (R Z6862 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨Z546,(R Z4298 u90 90),Z546,Z546⟩,⟨(R u121 Z1279 121),Z5008,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,Z5838,Z2254,Z2254⟩,⟨Z3158,(R Z7047 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z722,Z4528,Z722,Z722⟩,⟨Z1518,Z5257,Z1518,Z1518⟩,⟨Z2560,Z6250,Z2560,Z2560⟩,⟨Z3471,(R Z7251 u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3778,(R (R Z7642 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u4 Z984 4),(R (R Z4790 u78 78) u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1848 68),(R (R Z5591 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2755 53),Z6732,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4038 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1137,Z4909,Z1137,Z1137⟩,⟨Z2044,Z5698,Z2044,Z2044⟩,⟨(R u57 Z2927 57),Z6906,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4426 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1373 91),Z5046,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2292 u106 106),Z5872,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u47 Z3230 47),Z7080,(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩,⟨⟨(R Z755 u111 111),(R Z4578 u106 106),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u91 Z1590 91),(R Z5333 u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2634,(R Z6334 u46 46),Z2634,Z2634⟩,⟨Z3545,(R (R Z7319 u64 64) u128 128),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3606,(R Z7447 u104 104),(R u65 Z24 65)⟩,⟨Z811,Z4660,Z811,Z811⟩,⟨Z1720,(R (R Z5378 u90 90) u106 106),Z1720,Z1720⟩,⟨Z2679,Z6494,Z2679,Z2679⟩⟩,⟨⟨Z228,Z3854,(R (R Z7732 u64 64) u128 128),Z228⟩,⟨(R u53 Z1041 53),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2806,(R (R Z6778 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z431 65),Z4114,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1189,(R Z4948 u90 90),Z1189,Z1189⟩,⟨(R Z2157 u46 46),Z5746,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2956 57),Z6952,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z655,(R (R Z4454 u32 32) u96 96),Z655,Z655⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R Z5125 u32 32) u96 96),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u47 Z2409 47),Z6082,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3373,(R (R Z7144 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3677,Z7501,(R u68 (R u65 Z64 65) 68)⟩,⟨Z887,Z4730,Z887,Z887⟩,⟨Z1782,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1782,Z1782⟩,⟨Z2710,(R (R Z6598 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨Z281,Z3881,(R (R (R Z7786 u64 64) u104 104) u128 128),Z281⟩,⟨Z1090,(R (R Z4859 u78 78) u106 106),Z1090,Z1090⟩,⟨Z1970,(R (R Z5639 u32 32) u96 96),Z1970,Z1970⟩,⟨(R u117 Z2844 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z515,(R (R (R Z4262 u32 32) u90 90) u96 96),Z515,Z515⟩,⟨Z1231,(R (R Z4989 u32 32) u96 96),Z1231,Z1231⟩,⟨Z2230,(R Z5785 u106 106),Z2230,Z2230⟩,⟨Z3092,(R (R Z7015 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z710,Z4488,Z710,Z710⟩,⟨(R Z1496 u125 125),(R (R Z5235 u32 32) u96 96),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2493,(R (R Z6166 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3424,Z7191,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3726,Z7576,(R u68 Z159 68)⟩,⟨(R u91 Z952 91),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1817,(R Z5550 u106 106),Z1817,Z1817⟩,⟨(R u117 Z2738 117),Z6682,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z333,(R (R (R Z3998 u32 32) u78 78) u96 96),(R (R Z7832 u64 64) u128 128),Z333⟩,⟨Z1122,(R Z4891 u78 78),Z1122,Z1122⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5663 u106 106),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z6879 u46 46),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4370 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1299,(R Z5014 u106 106),Z1299,Z1299⟩,⟨Z2267,Z5849,Z2267,Z2267⟩,⟨(R (R Z3182 u46 46) u64 64),Z7060,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z732,Z4542,Z732,Z732⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5272 u106 106),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2585,Z6286,Z2585,Z2585⟩,⟨Z3489,(R (R (R Z7282 u64 64) u104 104) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z175,Z3787,(R (R Z7659 u64 64) u128 128),Z175⟩,⟨(R u4 Z990 4),(R (R Z4795 u78 78) u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),(R (R Z5597 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),Z6738,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4066,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1158,Z4925,Z1158,Z1158⟩,⟨Z2053,Z5704,Z2053,Z2053⟩,⟨(R u121 Z2933 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1381 91),Z5055,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u109 Z2328 109),Z5986,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),Z7087,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z762,Z4595,Z762,Z762⟩,⟨Z1594,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1594,Z1594⟩,⟨Z2646,Z6358,Z2646,Z2646⟩,⟨Z3550,(R (R Z7352 u64 64) u128 128),Z3550,Z3550⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34421 ok34421)
