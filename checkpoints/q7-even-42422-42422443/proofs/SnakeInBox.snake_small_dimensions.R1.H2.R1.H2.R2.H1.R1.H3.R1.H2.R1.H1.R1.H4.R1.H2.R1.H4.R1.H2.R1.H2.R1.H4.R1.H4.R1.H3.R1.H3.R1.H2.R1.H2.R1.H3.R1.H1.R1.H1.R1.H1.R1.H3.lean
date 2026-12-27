import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s18075 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117656066375732) (lf 155653) (lf 155653)) (node (lf 33538124849165) (lf 122056528871456) (lf 33538124849165) (lf 33538124849165)) (lf 14027440272) (lf 3522871)) (node (node (lf 13758734477) (lf 13691125836) (lf 13758734477) (lf 13758734477)) (lf 34638307581975) (lf 140202699579599) (lf 3375481)) (node (node (lf 3825410069) (lf 12617277500) (lf 3825410069) (lf 3825410069)) (lf 140200551866527) (lf 8389501005) (lf 13690830855)) (node (node (lf 1297054836638023696) (lf 82465117093908) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 14698537163) (lf 115457101795695841518534718) (lf 11543167020))) (node (node (node (lf 1597603) (lf 102262903357494) (lf 1597603) (lf 1597603)) (node (lf 34637904994343) (lf 6936804530807277813808) (lf 34637904994343) (lf 34637904994343)) (lf 122610110881943) (lf 3342661)) (node (node (lf 3288473615) (lf 13825343566) (lf 3288473615) (lf 3288473615)) (lf 12416516248) (lf 108203214782563297027211302) (lf 3383707)) (node (node (lf 10404369013426501148682) (lf 96766418878476) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 3825606689) (lf 16040911023) (lf 1106020)) (node (node (lf 1368103) (lf 792716001010728982) (lf 1368103) (lf 1368103)) (lf 130306960662733) (lf 3326217) (lf 1144008871808729132))) (node (node (node (lf 1630343) (lf 917558) (lf 1630343) (lf 1630343)) (node (lf 7010555477762724118670) (lf 122058139484216) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 104576584816600607743361050) (lf 3359067)) (node (node (lf 14027071633) (lf 14630715482) (lf 14027071633) (lf 14027071633)) (lf 1548349) (lf 66528037642281) (lf 1035923580867362862)) (node (node (lf 34636831121431) (lf 82472901722126) (lf 34636831121431) (lf 34636831121431)) (lf 112163408068740) (lf 811059) (lf 6420241643651337650206)) (node (node (lf 3288670245) (lf 120956346138646) (lf 3288670245) (lf 3288670245)) (lf 100949364644900102929465414) (lf 3211543) (lf 927837188266770478))) (node (node (node (lf 756688309946728580) (lf 981886981670387770) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 97318457409704) (lf 120959433146436) (lf 97318457409704) (lf 97318457409704)) (lf 69825364451415) (lf 3424615)) (node (node (lf 84023517438318590189256710) (lf 17046683760) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8523341883) (lf 614443) (lf 1089590)) (node (node (lf 122606352326807) (lf 7674638246268285353998) (lf 122606352326807) (lf 122606352326807)) (lf 5436416069) (lf 1693419988264353848) (lf 126454441230366)) (node (node (lf 1400875) (lf 14764703770) (lf 1400875) (lf 1400875)) (lf 8781587041621250719886) (lf 3309861) (lf 119852807667764)))) (node (node (node (node (lf 155659) (lf 917556) (lf 155659) (lf 155659)) (node (lf 103915460059277) (lf 114360215797796) (lf 103915460059277) (lf 103915460059277)) (lf 6107586579) (lf 3473723)) (node (node (lf 81604190059559036492267526) (lf 112158239916108) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 93696104703966975552176150) (lf 1144036915530088654) (lf 3473785)) (node (node (lf 5973155865) (lf 6493893502061884063756) (lf 5973155865) (lf 5973155865)) (lf 139650796044446) (lf 7584211047) (lf 13825064965)) (node (node (lf 2617548835) (lf 10737680404) (lf 2617548835) (lf 2617548835)) (lf 8043708269824413548682) (lf 17114579134) (lf 927836088755142700))) (node (node (node (lf 303109) (lf 13825065014) (lf 303109) (lf 303109)) (node (lf 91277957943850287122169894) (lf 104465416306736) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 118761685827734) (lf 3342663)) (node (node (lf 5435957261) (lf 9371981930616901648462) (lf 5435957261) (lf 5435957261)) (lf 34638710399019) (lf 130857454854310) (lf 3539327)) (node (node (lf 14832607373) (lf 107761535320076) (lf 14832607373) (lf 14832607373)) (lf 1441184869865881632) (lf 62129722695761) (lf 1106032)) (node (node (lf 88858040197222780681601030) (lf 7231844335302459260950) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8707854109071898132676) (lf 3162383) (lf 11677368366))) (node (node (node (lf 598033) (lf 126452159529014) (lf 598033) (lf 598033)) (node (lf 8781505959783715618958) (lf 108864268189756) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 122060556427466) (lf 3539291)) (node (node (lf 1812111379) (lf 119855089909850) (lf 1812111379) (lf 1812111379)) (lf 33539064504365) (lf 15638249640) (lf 112155286732805)) (node (node (lf 52231030448159) (lf 9529671694) (lf 52231030448159) (lf 52231030448159)) (lf 98530627489893313900199942) (lf 8121147495) (lf 10603626526)) (node (node (lf 7046832169) (lf 792721498568917018) (lf 7046832169) (lf 7046832169)) (lf 114912858300615) (lf 3162395) (lf 119858445107246))) (node (node (node (lf 1812062219) (lf 12483231802) (lf 1812062219) (lf 1812062219)) (node (lf 3691421747) (lf 127556637229126) (lf 3691421747) (lf 3691421747)) (lf 69825364451359) (lf 3391851)) (node (node (lf 118208171532435) (lf 126452159529060) (lf 118208171532435) (lf 118208171532435)) (lf 8523341871) (lf 1941675) (lf 8926462006)) (node (node (lf 105014031999119) (lf 103363622961166) (lf 105014031999119) (lf 105014031999119)) (lf 7047094345) (lf 1007707) (lf 139648580960286)) (node (node (lf 3959775267) (lf 7674638256163890004000) (lf 3959775267) (lf 3959775267)) (lf 1712209) (lf 3326247) (lf 139646432886836)))) (node (node (node (node (lf 548899) (lf 139646433263668) (lf 548899) (lf 548899)) (node (lf 103915460010125) (lf 101166210285606) (lf 103915460010125) (lf 103915460010125)) (lf 14765719748) (lf 3375425)) (node (node (lf 113811198828687) (lf 117661569302606) (lf 113811198828687) (lf 113811198828687)) (lf 3825655849) (lf 843875) (lf 3375485)) (node (node (lf 12416458905) (lf 9395404812) (lf 12416458905) (lf 12416458905)) (lf 4228358193) (lf 8523735143) (lf 14362386518)) (node (node (lf 1351717) (lf 12348489748) (lf 1351717) (lf 1351717)) (lf 51132727140365) (lf 3416479) (lf 981879284283686956))) (node (node (node (lf 1613957) (lf 14362001462) (lf 1613957) (lf 1613957)) (node (lf 105015240155279) (lf 118759067680816) (lf 105015240155279) (lf 105015240155279)) (lf 1549287205854838808) (lf 3457359)) (node (node (lf 9731956877) (lf 119861129461846) (lf 9731956877) (lf 9731956877)) (lf 94905178124558541550600218) (lf 62129454243941) (lf 86870479208478)) (node (node (lf 14765490316) (lf 122055186694156) (lf 14765490316) (lf 14765490316)) (lf 13624713411) (lf 13577312605488510992432) (lf 1106044)) (node (node (lf 127005338427555) (lf 91269531746326) (lf 127005338427555) (lf 127005338427555)) (lf 8707854107422429315212) (lf 3326223) (lf 981880382318624814))) (node (node (node (lf 1253511) (lf 139646433460278) (lf 1253511) (lf 1253511)) (node (lf 7583703087) (lf 122058407919676) (lf 7583703087) (lf 7583703087)) (lf 68725718605901) (lf 3277151)) (node (node (lf 1243006692703223812) (lf 983140) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 8389107757) (lf 1007725) (lf 425991)) (node (node (lf 34636696870927) (lf 8191075022739054264334) (lf 34636696870927) (lf 34636696870927)) (lf 963883583311200390) (lf 8523800663) (lf 837756399626174494)) (node (node (lf 12416524455) (lf 11811553306) (lf 12416524455) (lf 12416524455)) (lf 114912858267791) (lf 3178785) (lf 11677859886))) (node (node (node (lf 13624270987) (lf 1144016568390221882) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286613) (lf 122060286967896) (lf 33538930286613) (lf 33538930286613)) (lf 69825364353055) (lf 3408241)) (node (node (lf 963857191877664902) (lf 126452159610982) (lf 963857191877664902) (lf 963857191877664902)) (lf 69823216705591) (lf 130857723052202) (lf 12483338298)) (node (node (lf 855771900802154638) (lf 108861181181966) (lf 855771900802154638) (lf 855771900802154638)) (lf 6107537483) (lf 1711436586065559612) (lf 7527055302971760164908)) (node (node (lf 12550774955) (lf 101165807632416) (lf 12550774955) (lf 12550774955)) (lf 62127843434513) (lf 3408175) (lf 927853678659469364)))) (node (node (node (node (lf 1335435) (lf 139646433427508) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486540) (lf 114360350015526) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 52232775720983) (lf 3547567)) (node (node (lf 7600842271574581174406) (lf 981897976786665550) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 8120639541) (lf 13134568224772871192612) (lf 3473789)) (node (node (lf 50031738707987) (lf 7674566187574735667212) (lf 50031738707987) (lf 50031738707987)) (lf 4228259873) (lf 8523735087) (lf 14630821978)) (node (node (lf 95119098552483) (lf 14764703764) (lf 95119098552483) (lf 95119098552483)) (lf 114912724082829) (lf 3178761) (lf 11543740460))) (node (node (node (lf 581639) (lf 1035947767908483126) (lf 581639) (lf 581639)) (node (lf 105015105904783) (lf 103366441533496) (lf 105015105904783) (lf 105015105904783)) (lf 1794139) (lf 3211609)) (node (node (lf 10805715085) (lf 139652339056726) (lf 10805715085) (lf 10805715085)) (lf 12752224443) (lf 62129454243881) (lf 11543830572)) (node (node (lf 18144022454287) (lf 5903633721598635327502) (lf 18144022454287) (lf 18144022454287)) (lf 11953832472922519257092) (lf 974947) (lf 126452897808486)) (node (node (lf 2751782949) (lf 104463671476246) (lf 2751782949) (lf 2751782949)) (lf 52232238784583) (lf 3277077) (lf 102266258800686))) (node (node (node (lf 1384581) (lf 927843786141843514) (lf 1384581) (lf 1384581)) (node (lf 7583703057) (lf 120959030493246) (lf 7583703057) (lf 7583703057)) (lf 14832853197) (lf 3424613)) (node (node (lf 30238650343447) (lf 15436054630) (lf 30238650343447) (lf 30238650343447)) (lf 1564735) (lf 909387) (lf 8926462004)) (node (node (lf 52228882882575) (lf 6936723447322287325198) (lf 52228882882575) (lf 52228882882575)) (lf 4899528773) (lf 7986667575) (lf 113260301500446)) (node (node (lf 15637749925) (lf 12616957978) (lf 15637749925) (lf 15637749925)) (lf 122609439662223) (lf 3178789) (lf 95665834033198))) (node (node (node (lf 9887797105876965343236) (lf 117661435084876) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11363464596172608782356) (lf 127558247841886) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 122610245099679) (lf 3359091)) (node (node (lf 2214797335) (lf 8322482288) (lf 2214797335) (lf 2214797335)) (lf 69823216672815) (lf 7584194637) (lf 102263641997370)) (node (node (lf 999903581552427150) (lf 120955809267726) (lf 999903581552427150) (lf 999903581552427150)) (lf 13758980291) (lf 14093884496544902529118) (lf 9371729710346070769708)) (node (node (lf 1417261) (lf 7969930276531855818784) (lf 1417261) (lf 1417261)) (lf 12396716465226540187664) (lf 3424565) (lf 1035941170838618164))))) (node (node (node (node (node (lf 548869) (lf 14630469684) (lf 548869) (lf 548869)) (node (lf 90671650296583557193433100) (lf 127554087092256) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 14027423888) (lf 3359035)) (node (node (lf 7527046280383705464964) (lf 13691224140) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 93694038668630720082395158) (lf 122609976598687) (lf 3408249)) (node (node (lf 5972893717) (lf 936853182742134846) (lf 5972893717) (lf 5972893717)) (lf 140200551768223) (lf 8389500973) (lf 13691314252)) (node (node (lf 10805829785) (lf 10066509844) (lf 10805829785) (lf 10805829785)) (lf 13893197963) (lf 140203773386943) (lf 102266124582956))) (node (node (node (lf 7158066364012550996100) (lf 981896874993221686) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 7010591507102250238000) (lf 26941189316623) (lf 26941189316623)) (lf 119311441649815) (lf 3162439)) (node (node (lf 5435957263) (lf 13825441870) (lf 5435957263) (lf 5435957263)) (lf 12416516248) (lf 131407277777095) (lf 3408255)) (node (node (lf 12684894349) (lf 101164465455116) (lf 12684894349) (lf 12684894349)) (lf 1441185969646010416) (lf 17114718415) (lf 15436144742)) (node (node (lf 30239724216359) (lf 882787994900316182) (lf 30239724216359) (lf 30239724216359)) (lf 121510062301325) (lf 3195149) (lf 1144008871808827436))) (node (node (node (lf 139271) (lf 983094) (lf 139271) (lf 139271)) (node (lf 8781505959783715651750) (lf 127555697705016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 104576584825607806998102042) (lf 3440987)) (node (node (lf 14027202705) (lf 14630748250) (lf 14027202705) (lf 14027202705)) (lf 4094124085) (lf 1908966) (lf 95666438012974)) (node (node (lf 52229017165847) (lf 720654007852548110) (lf 52229017165847) (lf 52229017165847)) (lf 1630279) (lf 679987) (lf 94568603549726)) (node (node (lf 3825541157) (lf 8560289131788860375062) (lf 3825541157) (lf 3825541157)) (lf 100948774286038799349235726) (lf 3227927) (lf 927837189072076846))) (node (node (node (lf 1138699) (lf 12483067962) (lf 1138699) (lf 1138699)) (node (lf 97318457409680) (lf 114362497499206) (lf 97318457409680) (lf 97318457409680)) (lf 52232909938719) (lf 3457383)) (node (node (lf 84023517546404981246148614) (lf 1015928) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 4228309039) (lf 109412288176133264657432618) (lf 1105974)) (node (node (lf 105014166282383) (lf 96766553096206) (lf 105014166282383) (lf 105014166282383)) (lf 5973286981) (lf 1693419987324829752) (lf 10604118046)) (node (node (lf 3154485291) (lf 14898937882) (lf 3154485291) (lf 3154485291)) (lf 8781650092566125297806) (lf 3162407) (lf 442420)))) (node (node (node (node (lf 286731) (lf 983092) (lf 286731) (lf 286731)) (node (lf 97318390243469) (lf 127554355527716) (lf 97318390243469) (lf 97318390243469)) (lf 14832836805) (lf 3506491)) (node (node (lf 81605370651179753903570950) (lf 112158508351564) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1515577) (lf 1004422578034032798) (lf 3539321)) (node (node (lf 10805780631) (lf 7674485122781442850828) (lf 10805780631) (lf 10805780631)) (lf 1144019321196232862) (lf 8523751535) (lf 13825515598)) (node (node (lf 2886000675) (lf 882795691481792532) (lf 2886000675) (lf 2886000675)) (lf 1679437) (lf 140203706269886) (lf 927836089560449068))) (node (node (node (lf 565253) (lf 113258019799094) (lf 565253) (lf 565253)) (node (lf 91277957943850287122169870) (lf 107763951239216) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 122060220711062) (lf 3457357)) (node (node (lf 3288604689) (lf 113258020077646) (lf 3288604689) (lf 3288604689)) (lf 34638710399003) (lf 127558852591782) (lf 86870344515614)) (node (node (lf 12617777292) (lf 108861046964236) (lf 12617777292) (lf 12617777292)) (lf 1597507) (lf 62129722499121) (lf 1015813)) (node (node (lf 88859811084653856798556166) (lf 8191075027137100775446) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8117504253868195217548) (lf 3211535) (lf 1035923578652360750))) (node (node (node (lf 598057) (lf 139646433361974) (lf 598057) (lf 598057)) (node (lf 8781505959233624260750) (lf 114361826410556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14765744330) (lf 3195229)) (node (node (lf 5570207763) (lf 1144034160576266330) (lf 5570207763) (lf 5570207763)) (lf 68723570860085) (lf 1908904) (lf 112155286732807)) (node (node (lf 17044242358287) (lf 6493974567954688507918) (lf 17044242358287) (lf 17044242358287)) (lf 98531217785703672605851654) (lf 8121147479) (lf 86869740519454)) (node (node (lf 7046897705) (lf 882793492458504218) (lf 7046897705) (lf 7046897705)) (lf 114912858300559) (lf 3195163) (lf 8486484154289517969454))) (node (node (node (lf 2885804043) (lf 12483264570) (lf 2885804043) (lf 2885804043)) (node (lf 3959857203) (lf 120960238452816) (lf 3959857203) (lf 3959857203)) (lf 69825364418639) (lf 3457387)) (node (node (lf 711652314142883974) (lf 8322416740) (lf 711652314142883974) (lf 711652314142883974)) (lf 8523341855) (lf 1958091) (lf 8053506055)) (node (node (lf 122606218043535) (lf 104463134605326) (lf 122606218043535) (lf 122606218043535)) (lf 7047159881) (lf 1007675) (lf 1035914782559731742)) (node (node (lf 3959775243) (lf 96767761055776) (lf 3959775243) (lf 3959775243)) (lf 62127843434573) (lf 3244331) (lf 12482723892)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452159529012) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304812884109) (lf 103365233573926) (lf 130304812884109) (lf 130304812884109)) (lf 1761367) (lf 3408193)) (node (node (lf 6420178585566483398790) (lf 119860592590926) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 8120639543) (lf 57731139018789) (lf 3391869)) (node (node (lf 14563942553) (lf 792710503452590092) (lf 14563942553) (lf 14563942553)) (lf 4228358177) (lf 7449927759) (lf 14362402902)) (node (node (lf 55528894341157) (lf 12616957972) (lf 55528894341157) (lf 55528894341157)) (lf 51132458639373) (lf 3514795) (lf 11543543852))) (node (node (node (lf 122887) (lf 1035945568885194806) (lf 122887) (lf 122887)) (node (lf 131404458762415) (lf 120958090969136) (lf 131404458762415) (lf 131404458762415)) (lf 1549304248486395928) (lf 3244369)) (node (node (lf 10805715087) (lf 14362214486) (lf 10805715087) (lf 10805715087)) (lf 94905178115550791936065562) (lf 66527500755045) (lf 86870345056286)) (node (node (lf 120958896832652) (lf 127552744914956) (lf 120958896832652) (lf 120958896832652)) (lf 13624729795) (lf 13577312605488510795824) (lf 17046741118)) (node (node (lf 783718705347707014) (lf 96767089967126) (lf 783718705347707014) (lf 783718705347707014)) (lf 8707854109071898083468) (lf 3178773) (lf 11677384750))) (node (node (node (lf 1384583) (lf 112162668904506) (lf 1384583) (lf 1384583)) (node (lf 3288703017) (lf 127555966140476) (lf 3288703017) (lf 3288703017)) (lf 191323345494092) (lf 3318163)) (node (node (lf 10182836929063844724740) (lf 17046683748) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 68723570810925) (lf 893003) (lf 1105972)) (node (node (lf 52228882915343) (lf 8560009904213916385294) (lf 52228882915343) (lf 52228882915343)) (lf 1035941177349128326) (lf 8523800631) (lf 837756400431480862)) (node (node (lf 15637749927) (lf 846777889042399258) (lf 15637749927) (lf 15637749927)) (lf 122609573945487) (lf 3211553) (lf 11677925422))) (node (node (node (lf 909820592747806859) (lf 113263388508236) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 31339638464533) (lf 127557845188696) (lf 31339638464533) (lf 31339638464533)) (lf 12913148743045081579550) (lf 3441009)) (node (node (lf 963857191810515078) (lf 1144040757645934694) (lf 963857191810515078) (lf 963857191810515078)) (lf 34638576082975) (lf 1941613) (lf 12482723847)) (node (node (lf 999887088878010510) (lf 7969930266636251168782) (lf 999887088878010510) (lf 999887088878010510)) (lf 6107553867) (lf 14020088513050138345532) (lf 8043564137036567134252)) (node (node (lf 11611234443) (lf 103364830920736) (lf 11611234443) (lf 11611234443)) (lf 62127843418185) (lf 3457327) (lf 13690830900)))) (node (node (node (node (lf 1597579) (lf 139646433460276) (lf 1597579) (lf 1597579)) (node (lf 8707709974640019669132) (lf 118758396592166) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 48934106488855) (lf 3195205)) (node (node (lf 1187857) (lf 9371927887421373104206) (lf 1187857) (lf 1187857)) (lf 12416516248) (lf 1892455) (lf 3506557)) (node (node (lf 10404224882845061103626) (lf 87970325725196) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 4094107697) (lf 7449731119) (lf 14630838362)) (node (node (lf 774711505958748292) (lf 14898937876) (lf 774711505958748292) (lf 774711505958748292)) (lf 121510062301381) (lf 3211529) (lf 139649520484396))) (node (node (node (lf 1171591) (lf 119854821228598) (lf 1171591) (lf 1171591)) (node (lf 105015105872015) (lf 104465953177656) (lf 105015105872015) (lf 105015105872015)) (lf 52233044189211) (lf 3227993)) (node (node (lf 11879456909) (lf 1035945570361720918) (lf 11879456909) (lf 11879456909)) (lf 104466222637226) (lf 66528037642341) (lf 94566926385196)) (node (node (lf 34636831121435) (lf 7231799294908138962958) (lf 34636831121435) (lf 34636831121435)) (lf 97926681079912863791333380) (lf 974931) (lf 126452897874022)) (node (node (lf 3288670247) (lf 108861718052886) (lf 3288670247) (lf 3288670247)) (lf 44535523106831) (lf 3293461) (lf 112161863598126))) (node (node (node (lf 1253521) (lf 117660227125306) (lf 1253521) (lf 1253521)) (node (lf 97318524526761) (lf 122058542137406) (lf 97318524526761) (lf 97318524526761)) (lf 1810637) (lf 3457381)) (node (node (lf 30238650327059) (lf 139653412798566) (lf 30238650327059) (lf 30238650327059)) (lf 4228341815) (lf 909355) (lf 8053489671)) (node (node (lf 52231030431759) (lf 7305658328797149446158) (lf 52231030431759) (lf 52231030431759)) (lf 5436416071) (lf 66527500640313) (lf 117658348077086)) (node (node (lf 12416589993) (lf 999907975236206618) (lf 12416589993) (lf 12416589993)) (lf 131406606491791) (lf 3195173) (lf 1144009971320356910))) (node (node (node (lf 11610988683) (lf 119860458373196) (lf 11610988683) (lf 11610988683)) (lf 34638441930791) (lf 140202699612367) (lf 3424627)) (node (node (lf 3825410071) (lf 139646433460344) (lf 3825410071) (lf 3825410071)) (lf 69823216672799) (lf 7584194605) (lf 1144016568389681159)) (node (node (lf 1318945) (lf 8560289127390813863950) (lf 1318945) (lf 1318945)) (lf 14698520779) (lf 14093884496544902529086) (lf 837764092583641132)) (node (node (lf 33538393350181) (lf 114359947362336) (lf 33538393350181) (lf 33538393350181)) (lf 14027440332) (lf 3408183) (lf 113257214492724))))) (node (node (node (node (node (lf 90119) (lf 119855089664052) (lf 90119) (lf 90119)) (node (lf 90673421238059478307602444) (lf 96768029491236) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 6107619411) (lf 3391803)) (node (node (lf 1171471) (lf 139651667968076) (lf 1171471) (lf 1171471)) (lf 93696104730989123407855654) (lf 140202699579551) (lf 3424633)) (node (node (lf 3825475609) (lf 13959454800) (lf 3825475609) (lf 3825475609)) (lf 105015844126878) (lf 15906480301) (lf 112159112429644)) (node (node (lf 10805829777) (lf 87963077918740) (lf 10805829777) (lf 10805829777)) (lf 14698504387) (lf 17114710238) (lf 837764097012875308))) (node (node (node (lf 106501) (lf 13690830902) (lf 106501) (lf 106501)) (node (lf 34637904994319) (lf 101166881374256) (lf 34637904994319) (lf 34637904994319)) (lf 122609976533143) (lf 3211591)) (node (node (lf 2214731789) (lf 139651802185806) (lf 2214731789) (lf 2214731789)) (lf 12416516248) (lf 128108608413863) (lf 3441023)) (node (node (lf 14832377997) (lf 103363488743436) (lf 14832377997) (lf 14832377997)) (lf 1441185969646010400) (lf 17114718383) (lf 1089648)) (node (node (lf 30239724199971) (lf 891795194289274902) (lf 30239724199971) (lf 30239724199971)) (lf 130306155323533) (lf 3244301) (lf 918829986595897390))) (node (node (node (lf 335879) (lf 1015862) (lf 335879) (lf 335879)) (node (lf 8781442908838841073806) (lf 104466221613116) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 122060556427466) (lf 3473755)) (node (node (lf 1204243) (lf 139652607492186) (lf 1204243) (lf 1204243)) (lf 4094124077) (lf 15638249640) (lf 95666572230702)) (node (node (lf 34636831121423) (lf 792711602964217870) (lf 34636831121423) (lf 34636831121423)) (lf 47834058006599) (lf 13651140118577370775602) (lf 95668115193886)) (node (node (lf 7046766629) (lf 122055857782806) (lf 7046766629) (lf 7046766629)) (lf 100949364581849158054887438) (lf 3277079) (lf 9371873826633658515502))) (node (node (node (lf 1006739467) (lf 126456320278586) (lf 1006739467) (lf 1006739467)) (node (lf 97318457376912) (lf 118760544075846) (lf 97318457376912) (lf 97318457376912)) (lf 69825364451407) (lf 3539303)) (node (node (lf 84023517546408279848181766) (lf 17046683768) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 4228309023) (lf 1958125) (lf 8926396470)) (node (node (lf 122606352326799) (lf 6936804512115580141582) (lf 122606352326799) (lf 122606352326799)) (lf 7047028805) (lf 1024123) (lf 10604183582)) (node (node (lf 3959791659) (lf 15570108442) (lf 3959791659) (lf 3959791659)) (lf 8781650092566125265038) (lf 3227943) (lf 126450682740788)))) (node (node (node (node (lf 548875) (lf 1015860) (lf 548875) (lf 548875)) (node (lf 103915728511117) (lf 6936768496512700645414) (lf 103915728511117) (lf 103915728511117)) (lf 1810649) (lf 3522875)) (node (node (lf 81605370723237347941498886) (lf 1144026463994675276) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 3825655861) (lf 1144036915530023070) (lf 3187075)) (node (node (lf 12416393367) (lf 78074720927756) (lf 12416393367) (lf 12416393367)) (lf 139650795946142) (lf 7584211023) (lf 13825064967)) (node (node (lf 11208532131) (lf 11140382740) (lf 11208532131) (lf 11208532131)) (lf 51132727140421) (lf 140203706269886) (lf 117659287601196))) (node (node (node (lf 1155205) (lf 1144027563506122806) (lf 1155205) (lf 1155205)) (node (lf 97318524510351) (lf 108863462883376) (lf 97318524510351) (lf 97318524510351)) (lf 1777753) (lf 3359055)) (node (node (lf 5436088337) (lf 113258020143182) (lf 5436088337) (lf 5436088337)) (lf 94905178124558541550665770) (lf 130857387475110) (lf 837756401035460638)) (node (node (lf 14765260940) (lf 114358605185036) (lf 14765260940) (lf 14765260940)) (lf 4765294659) (lf 62129454063665) (lf 1089660)) (node (node (lf 88859811120685952352403462) (lf 8560009908611962896406) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8707800064226900869260) (lf 3244303) (lf 95665833541678))) (node (node (node (lf 79791760605869320014184452) (lf 8322482230) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 118759872987196) (lf 1450033) (lf 1450033)) (lf 14899962058) (lf 3244381)) (node (node (lf 1812127763) (lf 15435874404) (lf 1812127763) (lf 1812127763)) (lf 4094074925) (lf 909421) (lf 425989)) (node (node (lf 34636696870935) (lf 7231844330904412749838) (lf 34636696870935) (lf 34636696870935)) (lf 98531217821735768226848774) (lf 8121147447) (lf 10603642910)) (node (node (lf 11342766245) (lf 999887084514967578) (lf 11342766245) (lf 11342766245)) (lf 122609573945543) (lf 3244315) (lf 981880383795314734))) (node (node (node (lf 9597722763) (lf 139650460008506) (lf 9597722763) (lf 9597722763)) (node (lf 3959873587) (lf 122059750096976) (lf 3959873587) (lf 3959873587)) (lf 52232641437727) (lf 3285391)) (node (node (lf 7895918115861830975622) (lf 139646433362020) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638576148527) (lf 1958059) (lf 8926494774)) (node (node (lf 122608365592727) (lf 107761669537806) (lf 122608365592727) (lf 122608365592727)) (lf 1663051) (lf 1711436586065690716) (lf 86869472477214)) (node (node (lf 90067113590792198824411146) (lf 6936804522011184791584) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 44535523155985) (lf 3457325) (lf 102262903357492)))) (node (node (node (node (lf 1138823) (lf 139646433361972) (lf 1138823) (lf 1138823)) (node (lf 6936768500368374268044) (lf 104464745218086) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 48934106587207) (lf 3440961)) (node (node (lf 7600770206283894702214) (lf 981897975176052814) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 66524279136297) (lf 13134568226422340206660) (lf 3416479)) (node (node (lf 14564139161) (lf 9395453964) (lf 14564139161) (lf 14564139161)) (lf 4228325425) (lf 7449927727) (lf 117656804786262)) (node (node (lf 88253503491431971867082756) (lf 13288128532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 100344827939109294114947140) (lf 3547567) (lf 11543642156))) (node (node (node (lf 188423) (lf 117656066375734) (lf 188423) (lf 188423)) (node (lf 131403519221903) (lf 122057602613296) (lf 131403519221903) (lf 131403519221903)) (lf 14564384921) (lf 3260753)) (node (node (lf 11879456911) (lf 14362280022) (lf 11879456911) (lf 11879456911)) (lf 94905178124557991190806554) (lf 66528037642343) (lf 783720902222528556)) (node (node (lf 1302559) (lf 78067070566414) (lf 1302559) (lf 1302559)) (lf 111063963566275) (lf 13577312605488242360368) (lf 17046757502)) (node (node (lf 1035920284480454790) (lf 101165136543766) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1695823) (lf 3195157) (lf 95665833558062))) (node (node (node (lf 1187973) (lf 918836586887086138) (lf 1187973) (lf 1187973)) (node (lf 7583703085) (lf 108864402407486) (lf 7583703085) (lf 7583703085)) (lf 14832853197) (lf 3342687)) (node (node (lf 1243022086067363844) (lf 15435956326) (lf 1243022086067363844) (lf 1243022086067363844)) (lf 12685107373) (lf 892971) (lf 6711312391)) (node (node (lf 52231030431771) (lf 87970459942926) (lf 52231030431771) (lf 52231030431771)) (lf 1035945575395639430) (lf 7986798679) (lf 112160789856286)) (node (node (lf 11879653541) (lf 855785088431357978) (lf 11879653541) (lf 11879653541)) (lf 131405666967695) (lf 3244321) (lf 11677958190))) (node (node (node (lf 1155085) (lf 927853681478058060) (lf 1155085) (lf 1155085)) (node (lf 33538661720085) (lf 122060555403356) (lf 33538661720085) (lf 33538661720085)) (lf 122610245099727) (lf 3457393)) (node (node (lf 1253401) (lf 126452159676518) (lf 1253401) (lf 1253401)) (lf 69823216705583) (lf 7584194661) (lf 12483354682)) (node (node (lf 999903581619609750) (lf 114358739402766) (lf 999903581619609750) (lf 999903581619609750)) (lf 6107521091) (lf 14020088513050138345532) (lf 95669054717996)) (node (node (lf 12550791339) (lf 104464342564896) (lf 12550791339) (lf 12550791339)) (lf 62127843418129) (lf 3522863) (lf 13825065012)))) (node (node (node (node (lf 1335443) (lf 981886979388424246) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488437388) (lf 122056931524646) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 52232641372183) (lf 3227973)) (node (node (lf 1140973581) (lf 13825245262) (lf 1140973581) (lf 1140973581)) (lf 1515688) (lf 57731273252903) (lf 3539325)) (node (node (lf 10404368998033136959498) (lf 90169349013516) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 4094107681) (lf 17114718439) (lf 119855828107354)) (node (node (lf 92370051022980) (lf 15570108436) (lf 92370051022980) (lf 92370051022980)) (lf 130306155323589) (lf 3227913) (lf 1035922480617537580))) (node (node (node (lf 1237127) (lf 119855089664054) (lf 1237127) (lf 1237127)) (node (lf 131403384938639) (lf 114361557975096) (lf 131403384938639) (lf 131403384938639)) (lf 104576584825608357357961290) (lf 3277145)) (node (node (lf 14026940557) (lf 1144031961553010774) (lf 14026940557) (lf 14026940557)) (lf 12617998506) (lf 62129454227529) (lf 11678031918)) (node (node (lf 52229017165851) (lf 8191029986742780477454) (lf 52229017165851) (lf 52229017165851)) (lf 11953940559313576148996) (lf 974899) (lf 8926494832)) (node (node (lf 3825541159) (lf 7969930271034297679894) (lf 3825541159) (lf 3825541159)) (lf 52232238784527) (lf 3326229) (lf 918829989012013102))) (node (node (node (lf 1384593) (lf 963872583160873018) (lf 1384593) (lf 1384593)) (node (lf 97318524526737) (lf 127556100358206) (lf 97318524526737) (lf 97318524526737)) (lf 1826911) (lf 3359079)) (node (node (lf 47832447049751) (lf 983152) (lf 47832447049751) (lf 47832447049751)) (lf 4228341807) (lf 811083) (lf 8926494772)) (node (node (lf 88521357582479) (lf 91268994875406) (lf 88521357582479) (lf 88521357582479)) (lf 5973286983) (lf 1693419988264484952) (lf 119857371365406)) (node (node (lf 15637815465) (lf 972891874627551258) (lf 15637815465) (lf 15637815465)) (lf 8781650092566125297862) (lf 3227941) (lf 1144009971320455214))) (node (node (node (lf 13758472331) (lf 981896877275037772) (lf 13758472331) (lf 13758472331)) (lf 34638441930775) (lf 122610245034143) (lf 3539315)) (node (node (lf 5972893719) (lf 936826794463068174) (lf 5972893719) (lf 5972893719)) (lf 105015911243935) (lf 8389501029) (lf 981896878013235276)) (node (node (lf 2214846489) (lf 122055320911886) (lf 2214846489) (lf 2214846489)) (lf 13758980235) (lf 14093884496544902398014) (lf 11543150636)) (node (node (lf 26941055082509) (lf 120957017227296) (lf 26941055082509) (lf 26941055082509)) (lf 114912791199888) (lf 3424567) (lf 113257751363636))))) (node (node (node (node (node (lf 548871) (lf 819252) (lf 548871) (lf 548871)) (node (lf 103915728511147) (lf 103365099356196) (lf 103915728511147) (lf 103915728511147)) (lf 6107586627) (lf 3440955)) (node (node (lf 43432789794827) (lf 1035940071327170636) (lf 43432789794827) (lf 43432789794827)) (lf 93696104730989123407855638) (lf 140202699514015) (lf 3449251)) (node (node (lf 5972959257) (lf 5903597691702104670220) (lf 5972959257) (lf 5972959257)) (lf 139650796044462) (lf 1957999) (lf 112159246712908)) (node (node (lf 88521290481808) (lf 213012) (lf 88521290481808) (lf 88521290481808)) (lf 14698504331) (lf 17114710206) (lf 112161729380396))) (node (node (node (lf 172037) (lf 981897974504865846) (lf 172037) (lf 172037)) (node (lf 34637770711055) (lf 103365904662576) (lf 34637770711055) (lf 34637770711055)) (lf 122060287959190) (lf 3260743)) (node (node (lf 3288473613) (lf 1035941172315209806) (lf 3288473613) (lf 3288473613)) (lf 1531963) (lf 130857454854342) (lf 3473791)) (node (node (lf 14832607393) (lf 104463000387596) (lf 14832607393) (lf 14832607393)) (lf 1441185969645944864) (lf 16040714415) (lf 917511)) (node (node (lf 56628540203047) (lf 10066542614) (lf 56628540203047) (lf 56628540203047)) (lf 121509793800333) (lf 3260685) (lf 927837185984856110))) (node (node (node (lf 204817) (lf 17046683702) (lf 204817) (lf 204817)) (node (lf 8781505959783715651726) (lf 107764756545596) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 14899970267) (lf 3490139)) (node (node (lf 1543675923) (lf 1144034160576069722) (lf 1543675923) (lf 1543675923)) (lf 8389107771) (lf 15638249640) (lf 8925921332)) (node (node (lf 52229017165839) (lf 882783596853805070) (lf 52229017165839) (lf 52229017165839)) (lf 56630687948871) (lf 8523817079) (lf 837756396002246686)) (node (node (lf 3825606697) (lf 127553416003606) (lf 3825606697) (lf 3825606697)) (lf 100949364644900102929465358) (lf 3326231) (lf 8043744282121173909550))) (node (node (node (lf 1812045835) (lf 12483166266) (lf 1812045835) (lf 1812045835)) (node (lf 97318323159184) (lf 122059079008326) (lf 97318323159184) (lf 97318323159184)) (lf 52232909873183) (lf 3359083)) (node (node (lf 118208171548823) (lf 17046683772) (lf 118208171548823) (lf 118208171548823)) (lf 8523341879) (lf 1941707) (lf 9060614198)) (node (node (lf 122608365609119) (lf 101164599672846) (lf 122608365609119) (lf 122608365609119)) (lf 5973352521) (lf 1040507) (lf 10604216350)) (node (node (lf 3959808043) (lf 91270202834976) (lf 3959808043) (lf 3959808043)) (lf 8781650092016033906830) (lf 3260711) (lf 8321941556)))) (node (node (node (node (lf 286739) (lf 17046683700) (lf 286739) (lf 286739)) (node (lf 130304812916909) (lf 96768163708966) (lf 130304812916909) (lf 130304812916909)) (lf 1777861) (lf 3350935)) (node (node (lf 81605370723245044522893318) (lf 1035940072535146572) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 66524279136309) (lf 827491) (lf 3219847)) (node (node (lf 14563877015) (lf 738667307118788620) (lf 14563877015) (lf 14563877015)) (lf 4228358201) (lf 7584210991) (lf 13825531982)) (node (node (lf 11476983971) (lf 11811553300) (lf 11476983971) (lf 11476983971)) (lf 44535388872717) (lf 3260675) (lf 963864886579478572))) (node (node (node (lf 1351813) (lf 981902372551442486) (lf 1351813) (lf 1351813)) (node (lf 105015240155303) (lf 114361021104176) (lf 105015240155303) (lf 105015240155303)) (lf 66526426882073) (lf 3440975)) (node (node (lf 5436219409) (lf 1144027563506499662) (lf 5436219409) (lf 5436219409)) (lf 94905178124558541550665754) (lf 1908841) (lf 10604290078)) (node (node (lf 14765490336) (lf 120955675049996) (lf 14765490336) (lf 14765490336)) (lf 13356277955) (lf 13577312605488510992464) (lf 1015815)) (node (node (lf 127005338443943) (lf 87970996813846) (lf 127005338443943) (lf 127005338443943)) (lf 8707854109071898132620) (lf 3260687) (lf 1144009971319865390))) (node (node (node (lf 1187975) (lf 139646433427510) (lf 1187975) (lf 1187975)) (node (lf 3288719405) (lf 120958896275516) (lf 3288719405) (lf 3288719405)) (lf 1810525) (lf 3162463)) (node (node (lf 5570256915) (lf 917604) (lf 5570256915) (lf 5570256915)) (lf 8389107765) (lf 893027) (lf 1089588)) (node (node (lf 52228882915351) (lf 7674566188674247294990) (lf 52228882915351) (lf 52228882915351)) (lf 127008023109831) (lf 8523800679) (lf 102265185058846)) (node (node (lf 11879653543) (lf 10737680410) (lf 11879653543) (lf 11879653543)) (lf 131405666967751) (lf 3277083) (lf 126455514972206))) (node (node (node (lf 11476787339) (lf 1144016568390123578) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579237) (lf 127557308317776) (lf 31339638579237) (lf 31339638579237)) (lf 69825364418591) (lf 3375473)) (node (node (lf 963853893275631750) (lf 8322482276) (lf 963853893275631750) (lf 963853893275631750)) (lf 34638576148511) (lf 1663147) (lf 12482723845)) (node (node (lf 122608365592719) (lf 7674737325460087685134) (lf 122608365592719) (lf 122608365592719)) (lf 5302231115) (lf 1711436586065690684) (lf 1035914783767707678)) (node (node (lf 11745468587) (lf 7010591498306157215776) (lf 11745468587) (lf 11745468587)) (lf 62127843434569) (lf 3359023) (lf 1144016568389681204)))) (node (node (node (node (lf 1204363) (lf 8322482228) (lf 1204363) (lf 1204363)) (node (lf 8707655931444491223180) (lf 108862791794726) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 48934106587159) (lf 3522881)) (node (node (lf 7600842263877932630150) (lf 981897976518230094) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 66524279136281) (lf 13134568226422340206628) (lf 3441021)) (node (node (lf 50031738740763) (lf 6493974566855176880140) (lf 50031738740763) (lf 50031738740763)) (lf 4228325409) (lf 8523735119) (lf 1144031961552699397)) (node (node (lf 88255274378863047984037892) (lf 13959299092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 100344827939109294114947084) (lf 3383707) (lf 11543707692))) (node (node (node (lf 319495) (lf 14630469686) (lf 319495) (lf 319495)) (node (lf 96218744414351) (lf 127555160834096) (lf 96218744414351) (lf 96218744414351)) (lf 14564376728) (lf 3178841)) (node (node (lf 14026940559) (lf 14362312790) (lf 14026940559) (lf 14026940559)) (lf 105016045559979) (lf 62129454243913) (lf 927836090298646572)) (node (node (lf 18144022454295) (lf 9529622542) (lf 18144022454295) (lf 18144022454295)) (lf 1613893) (lf 13577312604388730732592) (lf 8926396516)) (node (node (lf 1384489) (lf 103364159832086) (lf 1384489) (lf 1384489)) (lf 44535523139599) (lf 3227925) (lf 1144009971319881774))) (node (node (node (lf 1253509) (lf 113262180548666) (lf 1253509) (lf 1253509)) (node (lf 7583703081) (lf 114361960628286) (lf 7583703081) (lf 7583703081)) (lf 1810651) (lf 3391845)) (node (node (lf 1237015) (lf 15436021862) (lf 1237015) (lf 1237015)) (lf 12685099180) (lf 909411) (lf 8926396468)) (node (node (lf 34636696838159) (lf 90169483231246) (lf 34636696838159) (lf 34636696838159)) (lf 1035945575865442438) (lf 7986798647) (lf 918821193724297246)) (node (node (lf 12416524453) (lf 12348489754) (lf 12416524453) (lf 12416524453)) (lf 122609439694991) (lf 3277089) (lf 139649654702126))) (node (node (node (lf 9887652990688889487364) (lf 927853681746493516) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11363464596172608782372) (lf 127558113624156) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 140202699612375) (lf 3482023)) (node (node (lf 1677910037) (lf 1144040757646032998) (lf 1677910037) (lf 1677910037)) (lf 69823216705567) (lf 8389533805) (lf 102263507779642)) (node (node (lf 999903581619609742) (lf 118756785979406) (lf 999903581619609742) (lf 999903581619609742)) (lf 13893214411) (lf 2089087) (lf 783720901484331052)) (node (node (lf 12550758563) (lf 108862389141536) (lf 12550758563) (lf 12550758563)) (lf 12396576851988690042896) (lf 3375413) (lf 113256409186356)))) (node (node (node (node (lf 1597587) (lf 12482723894) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 127554489745446) (lf 1433647) (lf 1433647)) (lf 122610110881991) (lf 3260741)) (node (node (lf 2214731791) (lf 126457662455886) (lf 2214731791) (lf 2214731791)) (lf 1515672) (lf 108203214782563847118798918) (lf 3359103)) (node (node (lf 10404369013426501148690) (lf 7674638245168773726220) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4094042145) (lf 16040911055) (lf 1089636)) (node (node (lf 94569275629700) (lf 720658405899059222) (lf 94569275629700) (lf 94569275629700)) (lf 114912724033677) (lf 3260681) (lf 94566322405420))) (node (node (node (lf 1368199) (lf 819254) (lf 1368199) (lf 1368199)) (node (lf 131404458745999) (lf 120958627840056) (lf 131404458745999) (lf 131404458745999)) (lf 104576584825608357357895706) (lf 3342681)) (node (node (lf 11879587985) (lf 14630649946) (lf 11879587985) (lf 11879587985)) (lf 12752216234) (lf 66528037642313) (lf 11678048302)) (node (node (lf 18144022421519) (lf 8559964868217642598414) (lf 18144022421519) (lf 18144022421519)) (lf 13758931139) (lf 811091) (lf 8926494840)) (node (node (lf 7046766631) (lf 114359276273686) (lf 7046766631) (lf 7046766631)) (lf 52232104501263) (lf 3162391) (lf 113261375242286))) (node (node (node (lf 1384601) (lf 119859250413626) (lf 1384601) (lf 1384601)) (node (lf 797232803100295312) (lf 114362363281476) (lf 797232803100295312) (lf 797232803100295312)) (lf 52232909938767) (lf 3408231)) (node (node (lf 84022336846697872777953286) (lf 1015920) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4228341791) (lf 811051) (lf 139646432870407)) (node (node (lf 105014166282391) (lf 6936768483318561112078) (lf 105014166282391) (lf 105014166282391)) (lf 7047028807) (lf 1693419988264484920) (lf 10604019742)) (node (node (lf 15637881001) (lf 13959299098) (lf 15637881001) (lf 15637881001)) (lf 8191291231262545068174) (lf 3260709) (lf 113254932594740))) (node (node (node (lf 13758505101) (lf 13691027532) (lf 13758505101) (lf 13758505101)) (lf 31339772698647) (lf 140202699612319) (lf 3252619)) (node (node (lf 2214797333) (lf 12348842040) (lf 2214797333) (lf 2214797333)) (lf 140200551866543) (lf 7315693613) (lf 13690830853)) (node (node (lf 2214846481) (lf 127552879132686) (lf 2214846481) (lf 2214846481)) (lf 13893198019) (lf 14093884496544365527102) (lf 94566321913900)) (node (node (lf 33538393350157) (lf 8560289137286418513952) (lf 33538393350157) (lf 33538393350157)) (lf 114912791199888) (lf 3473719) (lf 113258019799092))))))
set_option maxRecDepth 524288 in
private def p18075 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x65e0148196832b00a40ca433b80560cea19cc02b06710cf6015833c80ef009403b4079804a01e2071c03501c5038601a80e081cb00d407240df806a037a069c02701a502260198088811b00cc046408b8066022a047c033011d06ae01b81aa835300dc0d441ad806e06b206ac02701a9034601380d0869700e41a5434980720d221a6c039069915f62b3857c8caf1a5432b459b8d42166a31ac6a10cb9004e33680128c3f19b430f45e78cda179a2efc66d0bbd169e33685a68b5f19b42d746278cda18d230ec66d0c4d186633f861c8bcb19fc2f245c38cfe170a2dbc67f0b6d180630c86008cab19dc33546538cee19d2327c6870d0917e634385f88c971a1c32c460f8c1e1952310c60f0c4118fe307863e8c53183c31445e18ca6178230dc68f0c9517ae347861a8b971a3c2e545e38d1a193a2d0c68d0bc5151633e85448b3719e42a241ed8bd607b2026c5a1009916662cd804c8b1f166402640138b1e004a573c56715cd0ab62b582ac856b15ac15a42af8ad60aba159c56b056515b62b2856c8ae715942b94a858aca2a122c0c5670b0110fe2b4843e888715a4221443d8ad210f2220c5690881125e2478496879301041e44ad780762d1a565c03b15f52ad60208ab49517149c565491d8a2e2b5a0d9c03f036506d601f81b486ab01041aa435380820d4a1a8c04106a10d5e0208356812f00ec04b40ed807a03b2077c03d01dd03ce01e80f281e300f4078409980760262049c03b0125025601d8094810700b404140eb807a03aa0cdc02f0335067e017819e833b00bc0ce434180620d023ecc56515151e7e01d8b4883ff15945a241fb83fe07ec48e463386b618ca037c09300de01c427847778f3e094412a87768f3f1f64127879e969727cc51c8321144d2d2605b83cb168d0f261e4833306a52d1e0388094968b15a42b388ca939729041908a009177153c2a888ba9353228c23288c2929b25344d4814b139515ee2b2857a968713f42b7c5650add17b633b85ec9683281c4c9827314712cfe2fe8696967b015c02a818694ff29fc1924b3b8b92046a59cc1e7158115c62b28570950f079c5434ab9840e13c22bdc56f157215ea318c6770c612cde34e861706452b762b28add0add2cd60d08242966707941628ac0966309a41468284965f17cc3044a9b95361512596c22d04620afa595c4ff0c21196e33b865a8b3b19fc2ce804c8c670fe4319804c8b5316a434685d103012ca631b85bf8d1a16fa2cfc59f00992c4e0c08b130b852c9e31c85b58d1e16d2592c45111092c8e06380e096432c84452845f11712c8623084651121168e462889308d622c2090c1210b452c7e2a7855710a12c761438b1b8d4a17f634385fc8cf71a1c33d85448c7719fc31d4b198ba22c5e34685a8962b18ec589c67f0ba92c4634785a2961f044c05f8060961b030403045db809a065c2ed859a8b3f167c068866d0b712ade0268ab70c7918ce319859c961718ec319c67f0c652c26026859f0cda18f421945dd8cfe1772583c0b700c12c1653f8322960704540304b0181821002334c2d50cd1191e2928646958702fc0c3469f81860182306c6190c19198e2ff86770cc5138e2718ac30c11180e2b5826d05de0ab22bdc69f0c06159c2bd853d05592bfe27f8690958315ac16d8ac095fb030c201462d8d4218b2250c491094114462a785110af12bee05a809495f30d1c24f4af783b60a9257ac37b08aa112a349c6930579172634685c895e72adc026469389de112a335c66b09c516462c8869295e30fac2994ad18ad214045684aef83ea13c2576c5250b192bae04883e295d3141404082188c831a84320457f8ace15fa573c5170afd2b9634986950c252b8e2a9857c8bdf0b541304263957217ba130c26300ba0982570c5190ace154c17c857a95bf0e0c1bf802295bb17d456dc5670a9e14442bd46678a3e0d3c256464785fe161a2cbc5970cce138a2c9c5930c8d2a46280845106fb11942b3856d0d22165c320869f15210de61be837900452b6633086a495af154423585788c5719dc3154ad58d261a543384ad394fa19ba568c69f0b2e1a44228856c959f142c566c5670af52b2e04881f505fa091a564c081042d17d655c869e8b2b16542fa4ac786360a12330c6870cc12b160f38228853f0a7c27144a1868e1282561c6770cd52b0613682ac8af3159c2bc4abf822a0a9255ec1e704a208a255dc64115731a8434845f38cee17ca55bc66d0b3d2ad61978352956700bc0e6818d03392ac601f81cf045e06ca557c5b502431a3c2e9411f8242002408f4aa783de2a9a556c03f03a20182555c3050a4a0c22554c3cd08012a9e2908244954b01040304aa3940614b44fd45db8d1e176a54fc1cd153d2a860888186953f00fc0c681b48c471a343114575899e15d454ec6910b2e180c33c82ad09be1512267c4cf09aa15141568a9b8cf61a1c3034a998a4e0f9a27fc6a10c05126624784ff09312a5e1468324952b05d411881729527170c33f85ac9523159c28b83730af214ec21e46178b2a185a547c117056911d623a838108892a3623a838108992a2e28182d30add2a2635186058d2a1812543c26b055912660c984988cd307c415d429f8d2a19a214ec29f00be0a72542c5010add2a0e14c8560950315a408b82b094ff184453ec6a10d3d29ee02d805f04cd) (ReplayFast.packedGroup 6 0x31de01c832d0d0131d60a18a9e8aeb070c0148105015a15d2639c0ff179531c6113808898df0eec0454c6d82962ea22cfc0270b3d31ae013810306ce167a1a5c32d093a0d2a634c20f04c10f2e1e583d509e11636291858c988f0f7c1bb83dd17e6149c6234c6785860b743364c65890219fa582c55305ce0a345828acc845b08b411a84f08c4303243104205819209cc0694203840613541024b1583022c542184c63821e10840764c6181922c9e08180d1164e10c262fc3d715ad31761ec835098b703dc063814f178d000e30e8af300060d22557c181155e034262cc3d916a1315e015836315e531560348088976b027c5da4c5384e204040694c5181ee313e06380de911f12c44474c4d84ea0652625c5b901a131260588c4780da024a622c0a51887019c03b4c4180da025a61fc5c501c130060528067180130f602e805b05490fb61f686d4965303845948430980301dc090c12103012fe614987e2956f12cc25a88ce953f03e4070497787a62efa4b6c6050559255e05e8bf88dd7142c2a38acc8db7118442d44c7806a131c4a046d5956e10c2263c03912e200dc4ae84c7094a25fc6008ab312ce255c36d8977081e25b436a8936898f00e44b8803712ba1bac0da801d17a625dc54f89571802259c36d84c712fd1b6e2ad86db04e624da5e9c10f17a51bae01c897100be1bac4bb842306aa007c07746eb806e25740e8896703a625fc2ad86db051a1baa36ac27309261b5261dc9630642259a506c227141930e60e781dd09552d162568b45094d30de282821a986b00f401d817898670afc618c4ef089930be2a98acc888b0dec2224c2d8b5e173a2bccb550af119de2488676957715b455d86868b3709a42ac859a836700740d944b7838a12da615c4770b1930a606e89be984f04340784c258d32194c29746358b2215ba2aec2e71599127e2ae8635093d308e56684db055930862af8c1f8c9e19ca60ec347123a11ac35386310781306e08b8b9898332cac1914c1784aa0c8a60ac1e50559304e0c681b29817302c35346578cae19c25d7cbaf0d49304625d8494981f044c606c0c1030d302e329853098130b2c2b74c0786ee149c5bf4c05869216c631485b09807031c06943b389ca13ac1d643ab8766139c1d541f783ee0af2310c359065a03443108338980304345ffc1d1054117a624e81ab069a18a42f4439d873a0d021f2c4e909de0eba1efc3df07c9176628e858c896f00dc0148189096e06ac2d085d90b1e12f40cb4bfd89922fee02f843694e7016c21b46338c6629ca5fcc3a308052fde5f18402972f017c5cb400f81be003c0d44b6588ae111a22cc45916c92fd6292858b8606162a5f9c4e509d60eba5bfc50516fd188631085bc97e3040c5e54bef8c220c922edc52d14f112de01484b70962176a5f6c05d08012fae1af859c97d3030c2004be7952e2b945f2c4f7059e15ba5f1c399074a13c25f0c1c3005200d407d8af297bf0e7c5eec0bd08052ec60588bb097b702f42004bd98b6e16b25ebc3d108012f5606380d097a7108c0774bd1973603425e7c3d1179b02dc1ff4bcb819203425e4c3cd084a0d425e3c66b0bc317042da80d08b7717842dd4bc180ca2f025e2cb110b550236032808c9783022c5e085aa9787033408e80e10b8617325e0cb1100f12efe03680b101292ef629c854115132b3454482ac97770e0423e844c977307540ce4bb784d20a3413b4bb5827e03e45d480cd0b5a170c0704bb38fda0b143bf4785859a0b0c3c24bb180da020a5d7c64f0abd14f629e82ac975b033406f4bab8142027c4f44ba980d2022a5d3c0ad0146252a4c5c027005600a44c54ba583ce08aa0cac18903291dee16882c7059e1dea5afc2bd16be0ae25d1c10b01e12e860698b9f8b6a17025cec5f904f12e4e1728b929737169c2dc4b9984d60b0c1574b9780b609925cac809119e064c3ca4b9381ba15645c8c28d171f09a41434b8d81ba0a1a5bdc54716f52e2e28f834f094d2e2617d8658970f0b2c3364b8585e6079c33a4b8389aa15ca5c0c1ef04312dfe0f784f0952f0b3c54b4b7d852615825bdc56d0bea15f25bbc50316ed2de628088808cc7198c1424b7785a615ca33cc51b0cf12dd625784a896e716742d64a15834e28525b8c4ef04312dbe13682ae96db043c0784b6b89c2110a5b4c24f06450a8e08882a296cf016c2014af985aa2be25b2c37b16b12d8e29384f096c3044c21b4b5f83ea0c325aec6a30b2215b25adc51d0b092d662828081075d2d5e28182d10add2d562fa856e96a709ac1658b4e96a30cbc1a84b4f8ade2d3657f82ae969304fc4bc4b478a3a12b425389f783a6132a312c9fb13ee0eec4aa433b8c4a17ac19d4b4583a606ca340c3390c42013231ac6350d012c8e2c8868295f712cc2af4af983e20af24e5c9cb14692b8e2f58338951f16fc2c7445586f611542244a878a4a1612532c5010ad9286e28084510d1a1a8655d856c8d2b02dc04c468f883e10da346c40508a210f61b8843c828325540a089408d0f0dcc21e468583ba132233fc5230b0919f605a80988cf3078c32a43df89d60f7a319ca1b093a29922bac0390c6513462b2857480df00ec03744cf89a2133a33bc55515f119d62b58a8e8cdb15ac543466b806a2c8a32ec10d053519662b38ae2856315ac1584495891e125224fc491093d)) (q (ReplayFast.packedGroup 6 0x18142c88b830559043608680ee8ceb142c5ae44dd89c2137454d86749a6f0bbc136811705692a2617a851903ce2a22137c49704de157a67dc37319f534d62c385890a46122a466c4bb1199334e1658cd29a670bcc5c34d3181660252697c88311460fac46f4aab95561fca23eccbd08f9347668b84eb08992aae40483eb0fe911f668e8aab1a2d11261c0847d089111e623c8446889b11dc2264c2b8a4a30aa54ecae5153934b668a8795049e1f42693cd270fd60b3c4354d2b9a4e28e22a2c5670a8930de6668c3698470bac3a744df8c0e137a2a2c4d70a8a19ec30684df8d4a308a26bc4df09ad347e68f886d1a530ba43dc4d219a4234a42388469112534a646284671149334e669866c9a4f0b1c161880c9a4b25a40a389f29a47348c40682cd0f31348e16782d10ef934863b4875d08ca1d6268fc2e105ba1f5a577c52515dd347623b85889a3711ec33f4d19890a162268bc4770b09306e16f8c1a953b0b4454e4ae983de2ba268ac25504a21dd25d0c0c701ee2e82689c3031a23121c2c6468b8d160ca2687c21b0761343628e84a69033094440c458b8a4a162a684c2511a11342e14c8cda8b1712142c54d098a1e14ca683c3010cd12fe614c8bf896fb15345be4b698d2e2d5a54ec2e316d1133e163856505b609b42ac84cf153a15ba682c4ff1a07137c2a082ac9a0314140408cff976e0c8c0c8824d042d33f6016812c971b15645c642bb85fa0aea60bc28d182d2bfe57f8b5699f7146c32a4cef975204146774cf9851a09e267bc03f008212b22f3c4ef042d06a60d485e70b892136128850f05622e9409c83268f9b142442647918f22093c3e64cf586e20e5a60bcb5715ca305a679cb2317c9048603380a502412e865d080de99e303240694c1785a2305a677c36916e533b6286853085630b740f382b080eb0cdc03a83aa98330b6c5b74b758a1a0fac29749ff8cae14ba164c2c518320b224d6c1e11581192630485f30ca608a429881a116e9190e28e84a8856b15ac32186490cf6183426f82b492a727fc4a981591359086e27384ef043533a61f1836d0ca9222e27c84f5111530c61bb83ae86630cc41c44af183422cc247cc50d15e1213625a8530902f23e440b828d109923e61498ce891eb0bfc0fa82ba91e330c415e48eb91f223ac25988f0909f12ec47a43a989ca13ac1d4468b8c2e1a2a40cc50f0a611fa63f48819051a213a3f4c29905261fa2675c01b012933a614c87e695d7149c5754ce785ce30ba671c1f505fa0afa2cbc5970cdd31f60f3826d034e17fe14282290be617fa60fcc7d183e338a63ec4bb18f933962a98a7d09fe2b3426d8ac099c712ec66b4c7d8a1e31f266bc54d19ad180e2b78aff0c05302e6058547063612ec5d7cbaf0dd5302e28584f50dd612ec6054cd98a160b3412a8b04999f0b1c0f38b4315fe2b0261bc2c70ade1a4427f82e10aa62b0426d8c1497731a4426d8cce8433141461b8bb9043130866108530982b2d545664b8798122bfc5c342c984d60b2460a4bf7851e15342af40bd817a2fda5aec4f716b9335627b8cd8962b041c58a4c7f81f231fa63bc35918ed000e01c8002955f03fc55745e986be17a265cc2c319a9327627b8cb898fb13dc64e424982960922589c0cd162515e62a38578983b029463e46db8db6217a5dec5171839135e26b8bbc968b14745a24c2f8a1630ba665c0fd1995156e1b5855a961b00f458642058202081255bc0a3156d31be0518c6e86970d941a54c4d837231325e0c0ff01a12bee04e8bc08a93152457d4ce183b2067266fc1d9099533760ef8abe836b074c0da419583720652608c4f5182119de2898676811b02740464bab81462eaa5d3c0af174d19ae07b866a999302c46644c13839a304a263c033098d31060588c4099b70b0c1288cd4966f0b3c1288b3717c92d765ae8c2e99b32d546174cd78526157a66ac2dd1832319a669c60d0d3a15c2668c18503060182667c4ff0559333626684d515112c0e0ed8b029997106c06680e2999301b45df852701250f8629383e08c3304242ce455b8212156a003c02b0c3216740038338998f13b427783e6968f2d1c2614cc582723152661c5b7179533060ee869e8947030420143cf89460f3c1a94cbf8042066a5e6c3d317990e56280837108a20e52586c10b161932f629283030b0d32ee05a806e997309545ab8cb795aa14ca64ec2510a61092663680cd1939090612484ed048132d6287822a99671aa42bf4cb18d4618145b741f389ee3022039c1f300e5178606385e097ab03dc5ea40ed884a03b2657cb11191d32b602f805d030d32ae1c88ca980ca027403c4ca7887611ca652c189035104860908078956f01a463748d5956e23524bbc16b12ed156e2ad843299470f441a84ca187b205945df421d95e6175c0c04215842a13a410e4c9f821e108c21b4c9d9526037a0dac4a50369326e08a8436992f044c64b4c99818e03dc2098bc6992f02cc0b28186992b16dc0684c9381520e3c03c4c9181520e44647c06700f13236240858c991710ec3ae4b1381f204dc58980e09913077c0304c8788ae112a642c1130166061a627c113030d178607b85e1189d320e032809d011532065b3843698ff031c5574c7d962217ac63e4c5b883a316a63ec3930672003403c4beb80722faa63dc35b07720fda63cc0c107f9) (q (ReplayFast.packedGroup 6 0x30cc43382fd08ba15c4351859111e20b0423545718fa22b84420446b9776228423588b308f2113c2b8444d8cca11341808866889b219c68d87630cca11743b2844d09d616123b2c76510820bfc22e87c111e222ac16a87fb15ca1e22332c66510cd1d9623688b28ccb1174619465f986621ba1bac375088518061c883bd15f5165618f8319148915de28d826d05b615640d384a10cbe199430285950c022ce45638ac48aab13bc2748d38859b145416645198a3215ea289c45114c912862aa84a0857b238c46888c108ae202c46888c111ca13ac2bb87650a26345c45a8843057a21a413588d701ba156414682870bf616440f988dc91cb234422588c091af0af46b288688fa72d8409645779016234446082bd10d20b0c2bb88e508fe358c5fa8b5b10861f4c46b828d13a7155c5c145778aee144c47148d191a2238a21fc467087d259616e8a2891a3234442148f58ad615bc34c86911a0a2dca468c8f50eca144c15e8869102222d42c587d3199e234247ac2bd10d20b7c08b82c7101609ac5a784fd11a1134629f85390a8213423cbcc670a92206232cc50108a233d2289c8dd11ca210c15e88690a16154c1788acd0d4616440f9880a89db0bc461742d189ee15ba166c2ed1672069c5978228857b0b3467182bc859b1f4c16684ed05a2210a276c80b053a210c15e8301182a1e5c3e9824f0a260a341308a2285a330543cb824f11ca1464582880a857b0af4421828d10150b3660a82d10f2d0af660a87970eca33344ea865911ea1f4c12782bd09d213b440582cd053a274c51089ed197604e44b249d58cb2333442187650a2630543cb82c110160a74134828d11c62d7c3e981f505fe14944f787d90d2e1a742fe8617064609344ea8137166a0a0a5afc80b11c630543cb884315cb0a3454e465990162d7c47288430eca30543cb828d053a2b944eb813d0cb12b9657288e2999b238c0bd88430eca30543cb880b15cb333457287d885a30b444714d69936e04fc4b44d678c8e098232ccc150f2e238c281851305822d5432c88428a27359c3e981f505b20afa250c5130941359e1718842982b0b5460a4ccd85ca2a5a60ac80b10860a7414688e3059e28e259bc2e3166d2ee61708ccd182a2ee42b74d6585de210a6b1c2d915da1f4c17688429ac3337c254474184aa1d026afc48516b512f62b584bc9abb0b1c6af4c199832356e16f854d04da0a4c6ad4d0f8a0a343a6adcd4d170b04dc1924ac9880a045c22146458a0a2b2225ec467022e0dcc5b986090c8a2e142a18442893f152c1a38513093d08ae28784bd006608aa249ca2b09262812430cb230add12ce43085451079127e259849e9a9f142c2a386990d2e1a44329864f14fa14c42af83150dd52d8e3298b629a7f21642a2882a8afb151c1638b430d2229f4170857c99f70b9c32c4ba585c214f22fac5f50afd14f62bf857d09b614f25b9c1e719f50ad615a844295cf1194573476f89621dba131c50b0afd08ae0f382c704a22d0c131822a8dbf12c436f44bd84a2143c2b284f5091e0b1c16e81e716861a64348869d0be6194c32a84ff0c2e2b145d28d0910320ac41918327037e028c1db84bd175204145b94c4589fa2aea61bc4870cfd2dde2a98c36953b2a745ab4b63863614c23e2c50d0a1e1f12477c4b5096223ba1eec52307b92cce12888f895ff2e6c5ea4a9f877626fa547c25511f1286e22f8a1a8abb154c2ae43b388160eca007c5c30bca003a47fc065011123ce16a82ba91db0c6451d40bb8176099a15dc1f50575231e5bb82d3032634fc34b488d88c6286a38bc1f516c51a1e202845f0d0d0e561b1836707291526329860880032ca400086d4819f0a9c067830705b6353a260c0c70b3d0c261638d5c85132bfc59940cf8a92356c153854505260b1c14e88ff04da15ac2a682db1abe28ec1848135111a13dc2b78b4f0d2e1a742fe864f0cf6185c144828719ae033c1928323082e03f425f84c1153e096438b8a8e911b15144704811880a133a2a4c2a71ab60a7414982c71472152416b81f9053a151414982c7147209b415382db1abe28ec18481351a9220442278129024e2d344c8892313e231cc5cd8c44902328fc4088451118d204616d826d1322040c40888ed111a2f9c27b8081169e048449145498a8a0b1c149854d16861a5c2fe864f0abe152425784bb11e6148440a82db15e1357e5be86831abb18142c88ac109aa15ba2c0c5510b01222e27b888a9ab715144734b8384da2e0c59c44e383ce138c59c4d5981222a6236fc5090a5d0a262a68037006a1b7c14782889aaf079c15648f989f223e25a6c2c7169a15c26aac1a11a8d354e184824289bf17f426f4d51858609da695c32f068115162a2829d052634aa594c0fd165133860c68ce09a8f149c6a34d4f853a0a4c51d4d4988ae11e22a2c2c10a8a35244064d4d85260a1a6a5cacd15b6145c453424589de09126a4c54d186d351e04882448a8b0b042a682f104da151426f864f0bfa17e41478bf704f2158414380c706d6105c5934d45869e10aa2c0c51708d6160261bc26d05e230da290c52109512e3e1478b8e982b333460a44a78a42129a6a1c4eb048935065c3880e99ab142c66a4d3f8bf209da69ec40117e534ee2858517114134e6018802d07612e765ce86969707069c30385fd05092d760e982409537) (ReplayFast.packedGroup 6 0x20ce2a9854f0aa220ca587c0b500c12c3613f8248961702cc0304ad3807e074c03044f38a662b4c56744e98fa20fac3df42f789e60bdc2744b0790ce016602c8852915327444ef852d13c913a642382ef10d9139627484e51151135611284d49607154c14245a39642168a56cc2390f3e13c21c3c2cb16ed0e161c2838700452a4e23f8b6494ff09ac16182ac89db32c4276428f851e15342b0473b99ee1cea47ac067023521560638c529033027462147bd8152323a39ec2e714fe33ea26ac151164506a616584d4801f03340a5811c8017095412787bc801306ec00785ad0112002400581a88cef033420c86ce8cdb150c157457385ba0b1c47a44d19906019442a43b79526320a158c327165619b2114c4d103ce159427b850f04a215cc34c86910d3a17cc329865509fe185c65a82291a122064158873d064e0c8c05183b7037e33ba10dc08104362d622c0c67715b22472122c24507c10be617c858095bf03340a6811a955b08942034aa583ae19722efcc4d04ea177c2dc88fe805b00b45834a9d805a334254dc02d16192a260168b02944700b46604a1f805a2c3a1bcc02d06f1282e0168aac8d3f00b45524023805a008a030c02d00c116060d3858083fb24940fe8a068b03128456c85808beb17d41684145805a1a7a0a0c14102ae05144d749d381f6037a115c2dd04551cb601c872c8def044437b4619807218624d5c54d1a9906c624181b087830fac1e04869816621a24a8c2ed13a523fe07b8c0291db032462946bb816e1aea426c35916151f1605a8b24837306e46524407813e33121bac40706e91e8628587c48e7f027447f473d85e6213239bc26b1aa11cce1738ce48bd300ac63b4055837e17a2003c02d03ba2c3a002c38f000e169403c8005001a0152396c0ad1539056e0ac80f7018e10743618c3e829305244fa8a0102b625520a4c14914b605144be41498292051c4b5472593e60c5c51c44d58b2218141358c0909aa0ab238fc55117711c66028804f030d1c461ed83d709e11c2e04f85b50ba61af2382c42116d91bde61e81868de3041c0c046ed816e1002372c02d19111b7620e8b128db3009451146cf826e0382363c09f158d16a604f85a88d8716bc30e808b001a0d2219ec32d06b20cf235ec14703011aee1e8809481ab0a6406a41b1805a149c1a784ad1ab206c456f80e908551a060528c8e87830dbc28683c08aab15544fa831513e1155619088ec86730d8c19c44f38ed21d34178874e84e703f4070405987d6215a02bc27d18a10156015838f06c21a02018c97f14ba089c50f402f9412265c1398a3c805b00c4016805504a21af2016c055049a00c4016802f00b21e8435d821500ae1b3c39e80310d8600b40178b8719a613cc280844f042e1554382405980621b0c17186e480af0b5437b405580b2015c152803100aa09943638a248403289c490820114091b5e14c8a42859b079c16646498a1e1922359c1a709411abe1358a888a330b1c17ac2f503ce1462356c1a708d5157e134848e8983142c29842a1806a1302018c031057a1c7c25d872480630af401780590996282c4ce80310a8e0a8439e873709fa157c36b42a18d5a1b7415046ad861e00c2150c05700b20a84521455f84ea09cc2af46ab8dda0ec2018c0310e65123e247867a80631b640188d130d5d00c6355872d0db2015c01886af0b162fd421b845d0822113c38887190e161c7c2028c448d571cb436c80310d56115c20846ab80ae10b421b858b18561acc17f86ab1aba1ab2370c4f70ae51b6639f844f0c8e0af4378872d0db21b8249cc153029626aa374c951029e24e236cc26d05ca0b1c54d8b4d0bf6184c6ad46c78d8e1b6414686e88d8f0a4c14c86c68e7f04d459e8cfc8ddb0ddc20046dd8dda1b74147873e9647019404e885511fd158e591856286a70d4c2154b3983de099a59ac03f007613bc275824a96630aac08d4b2f816e2f5a594c15118a92b9625d830e808f011c0248ae4964b05a4118809295cb2b940704b0b865a0d220d4c1a901bd2b962e2861d06912b565cd8c8e958f032409c8aae953b0d6c5794a6795263142511ccaf0b31288609a8c2693df04d40c049ed8192167a1fbc36707ee2c2c21845a9827216a4662406d80da04c24eac27d0bc123c60668b28898303dc260487d887610745e1461986ba186242acbc500ed1d5e43e8855022e1d5a472c0a51625238e03380a700ed23762da8c7281a7032406948d782ba061a468c0ad0301230601b81bf0b3122d605f87fb82161fea455c20d04c1034e07f80d2915300ec01f824a90df14c456a82d08a2b155c28a82ed18f921a60b18aa090c30b0c43847ef859e0b1c3f748439086239a2afc8610abd212e34b87d8887f0dcc21f4843964a231240ac5090a1a22a23fdc15f030d0df627b837c8fb728cc52c831913f91f061288a328f43093c12a86c28f13140425a8c2514c91d964ba83bf14c51bae5368a67077625f2188c51d19ed0c3e27b850b0a8e1d94375830f06223082375c76509ee142c2a386eb175e2d8c353476589ee353c2b7465f97a6108c2b8c01f06a111ae2a982e71661113646f844d08d6197c2b84665807a0104215465f8ec623842388a8d114115c6226846b11c222cc237876288d7219c226845d08d6197c17e884b0fb620541468a9d15f21e82235c86708ba)))) (q (q (ReplayFast.packedGroup 6 0x2f9c44142b7961a27ea03bc975125a019403b4289854e2cea05ec0f7020226d204cc37707c10086010896100fe020422d8af50666122c2918c4f013204bc05e8d3481330084199896100fe313c5b6808116c602641aa828900420ccc4b0808116c601fc627864717060f8c53040bd85ae0adc05e496180421f4e22d87d2875f02ac4e643ad8a0a0ebc20583ac8667008422d833302ce0c044a5c94b025d0cce010845b16c210dc097812d021e02040b8833317050ece1d98d3c929b271c4d9852d137d252e096808105ad243e4b08a10801328bc50c8a3d137e25d405080fb0011008620680208e370a3465c402180422d8409745838e061cc4228871a88f725d44ef814b137d0e26118867c86370c6c4a5435586f222a409b898510fe14b44e343338c8e0b5a115c921126614b44964021881a008203dc07b131d00860108b6101772fec09688ef01750086640802080f726742968996804300845398c4f193601ec23d835514c208ac198cab9130101ee0108a73189e04b4245871100f608ae5b687c080f729845bb890e804330dc65e8b61025a2e0c1fd847f026a326c4a6858306020b5c1098211041201ec278838906620084199898b168a08ac4c4494d8aaa298249dca6b146614b453b4741929a1d0409c81371275276e1bc88a9027225d24d2c8a90272258a3e0cb25134a252409f89a68927124c51b47119762312410981ef0e2113a653587c109d1269609c81371281243e5358ba716d6131c4fe89e11332095c4874355977e122c22b812d01660d524c4c981145d01de4df899700ee24b24b5c9890642264243fc96b13a114de43f8536927f2e6c5e5487f93d20c844914379954627aa0a3c14710fe24fa19fc9db02862692011c379067e008a55cc75507d61d6248cc22f04c921fe0a1897a8f2f083c55c422b89d2222c555887f00b21e5c1158918913b07744c1487f913a0fac43f449f8ec21d7c3ad8759093e0af2273c4e716e1221e25d84b5110d27b620783aa92b72e5c21b43af8a0a0eba40ac50b1029179e27385e6866b094427442b195562c1c27482510561008e19a8022923312c446c48ef825a083409748e989ee3094168484f91de213c474490f81fe27b2485c039006e00cc4ad43dd9216243a159caab00b213a4135850f03ce14c42a482b286ab122c62f844a8133132c5a3805f0d1d01c605a898304b6024c04c801b00e20d541ee490b8156242a487c90b015e029c48c476f804e00a4012890e8edb2fe415e476b8ede1db425a876a96ef1d545bb875c970731242438c408edf12ec3b74b7788a21d9a5b9c7550e921d3c3a2876709f22e1a5b5c3f30ea92d8e53d8436934702ac5574947883a03340234741928e04fc4d143e384a21d021bfc52307c60f7c1bf835492c302ac4b04a11942225825afc2550e852d360648aae942302bc5084b4b84aa09445914b3d881604b23f2c49d0fc9092e01f81cf00c107d6106826101760b5c29281cf03ea0bfc12549f592c627440a589b29227320c5d48912937327ac4b1813f136525ae4f58137136505060a0896b13ea04fc4dc4b2b947a0c5c52b4b0f97b2101a4f8c8cd057923064608a0e93d3255448d806513e1260e01d8b0e91830da4460494f85021782144c7430ece1d3c144874c929727ac513831d1449247e48f8a6f06be298a48fc36906b629a243ec14f10f9245e4b18afb12410fd61fa83f110e5242e48580a5015a247a485c917015227a2484c9091296027448b49079216253c05480a3120d253e48c809d129d242e05280ad013e242a26ac4d513052c964e78955029626ba49ac6e912692c364ba813f137d2516374894492c32eac5d38960919b12d44664909814a027c4844537931e26cc490807700ca258a29ac537099a14d2437c4f710dd2bfe51289eb062e28a2540ca2d131e27444d98c5b146929864b186c793d6263c36389d08ee70954128877293e3246c4c48077135d1dc612886be8d571aac201400b801609443b84923932226d4491899f12cd0c6e126831a930b277c4fd8137137d0c6e5a5831f063627c24c0ca3d064227ea49ac935130a04fc4c046b984aa1ae2274c4e90f752846050894e939b0284053890681c7031c07149c3938e04fc4bf499f80ca01da0a3c147027e270a4a8c99d1272271a35ac25504a21ad24a1c0b7080524f65ef812c91af042c05988d69273326421b45b18cd62e7c5ea4563821e10da2b0c3bb156e16c442641bb942206ec5124297852e0a1c07e856084470b3c14c85630add002611180088dd3056449c8137027a24f20acc15912721ba20acc943133e05644e64929905224a414687f49253227c42b87bf12a220a203bcaff00ed0e4e080859e82b70efc0ad438d87262984497838d125129861c7839114c1297e02e829a8727297c496839314d526564b183bb1459263637583bd077225c24c3c90d077624aa26ac93707762652100ca2f125a25d452b84d513bd07f60e181c7140900161b0800483f708040fd81fc9307264449b89871306263407d8b0c8b2f15ac0f3850f0b2e342219fc33f00451b9608b864109fe2dac540411182220304372402d807600b20adc09d02b52c861b388f08dab0dac08386d4939332fc1a049a18166059462e83d919d51c7e13582c30e3d0ac616e82c3056124e609c8938928b25144e4813f1341) (ReplayFast.packedGroup 6 0x18408780eb00f60184210810f00e6002464f807100fa048c66e807f18ca0f7c62480b117620cfc6648ad305aa354a03fc017193e2efc53083310292132c2618b4700ba074c1868aa7010501f603d8009025a313c02e84ca80f701cc0308421093e24ec64f8009088e22a421d807b190a0f7c375889280f722a421d83350eb901c6030810f00e6327c4f6812300e201fc5698385098501c62108445001201fc03e8071188e0252039c07b17ba01ca03dc009181e01cc1cc808117b60e944a583a90e2e2e2c4e140738012303c09640618012018403980bd00c2002403d843519ba04b41bc87c1028e1c445df437986f2270449c899886f32ddc33f847506610d5614c8aaa817b0184004835500e7048c6428113189e017461e84cb127601cc05e847a86ab002403d812d010201fc03e8379012a1f045af8a6080f701844a6843506aa24e403d40618012303c1ff83fb17ba100c02e80b7157e018423a83af16ed14ae4f8898489471dac4a843af875e26e21ffc009082604b41cc808117b60e941da83ff0e2e252a1ffcc491a2a27444f589b3176a258a1bcc4cb06f2130a1dbcbb512fd0ea626184cb17da0de60e98666866b0de44548355027a108424f4333813e1af2002c0a900090c5628585f4861f073c48c4289820e19da115c0f90d9d038e07b80e2844707644e4400181fa000210bc0a50db108062848788833322941f5888482ab28a44e881551469056e4f389b1027e2572018c97f126600c4591406193fa27045a4806080e324ec24f88a900e2322a004c29d001101864978a33169625e2004c0090246018421a813502b619fc09a855512d605a449c89af064226d20adc061001204d421684e902ee19fc18a8981095e056c295808105aa0cd45558059057a162c11180cf10890186004812300122f740408bdb07162f7c0cc83d1012201820ccc00917ba02045ef8bdb09060e2c1cc817308463564030cd1513d626443a0402384aa1e1a004c12d086a11e409a802309460614030800902c6057468c83e30ac61d94296822b04a20af4421894f061e02444d44009886a04b4011818500c2128c23c813500121fec21188870dd60a24100819904822b4c454849f0876225c68c83fe840321dc51783911241066668a833503f20802004c435025a008c0c28061094605ec09a841302f20b6400483b51a8a0edc2618072801310d421680091a560cca0adc2d705fa3452039c07b017a24e44df40098dd6056c54084af15a6002415e852b1556088c4514061894604d4241842102ce0594144876507520f8c030833516ba02f2011c9ed025a2c04241802307a2057421540239602223c6328483076a03041c58435026a245c68a82d500e614141838c3502f2018421180e9198e008c0cc8216911f2a2c16b850503de085c5598d46911312142c244e989060f7c2118172851325e4519892f09d2087c144488789060f7c211817882ef05c42108176876f24bc4cc897913820edc3354877945e265448b47fd945226cc13e8a248fa7155457f477189060f7a1d8c5050bce0ec2007c069001d1d96512898f145227544d9474193a2263c516862114551ba64aa8afb123519fe51789d113d6263c0648537815a2aba1d7c3af0a6d0c561bc88a9121e01ec5638c3a845728fc519831514b102f603d88a9045602f45e583910bb702a456a45639482296c4cd89d51389127e53685db14690ffe44a889b15ca22621f1c99714ae28f44ea89be875300fc120877107c50e1620783a909590e0e4ff84968177221c05d425d84ba096c030419f83aa067a1abc385089501ce1c18072867f08245d8415990be11444354147828e273c4d7814f1401051e4d38137027a271205dc88f111101c61bc88a913b62694296897a8043158c20687650176008433f86e9004201c43b28a73093e1f4c5ad8357177e0ffc4a2838b09860e7c0a38159039202ac19f46e980421d9424f8b5b17fa0d5224fc0210cfe1f4c0108b5b085a127a19fc9350dd205643a080ff0bd20cfa3fbc6eb0eb11f7e1d183fa8ecb1f4c03880b9189d1bae4c687650dd51e9e3ff87f70ffa1f7c60f87a690eb028c05789628013267400447d380422fd403887d30cfe31023e9c02116c205ca1eec0a500f10dfe484884e80e31f4c038428984aa2c8a0a3c14712a501c61448b6d07ba0a240108b5b10ea163457e837f046209845cb807090eb008414483dd10ea2d845ad8c8117fa262243ac38915da19f21eecc8107b901be56c806e87bb0a245b68b6100422d6c5fe835507b91fc605380a9145d0c6e15083931369056e49d822b1502056c4c683910a5a14ac43b87f1044621d2144c02117ea256c1448b6106350f761ee837900f62d34454428980422d6c5fe802116c22fd409a8a7312b6100c1ee822b00f622a41bc80ff01920a220adc91f137e24b44cb8a6314da056c4ba490989ee32dc1684133873604ca1d7c3af121125ee09e813912f5264607f810513210a260338c01030207e42e8828905ad27360ac86e9134f269c0a189e2876701745f683b2938734544f88a36933b26fc50c827f1479262e6b489f286370a7418d498992c227c44e18ab914dd26164e18a028c37174c30d845292c327c4501490d813e0294486494f8faa1f2422887ba8a6f095429b43e3945226cc507894f131d0cce1c687f3104a)) (q (ReplayFast.packedGroup 6 0x2c742ae43db844a25621ebc2e11a510f56506895e879711fc5fa438584d20a341c2438389ea0e0a1dbc5590abd0ece22e868c875f140c33c43ad8a9234221d4c84f11d50e4e58f88bb11ed0e2616d8388871b34fc456438984da0e246ae426f8c9e13d425d826f091d0e262678309082e17ec4d543858ab2069c171866309410dfe1468b3684530b74114437b949a26dc20c8a5086f30b9c66a437785ce20da1abc82507d620a21aac26d09be2c0a1a9c55904da19ea1a7c45f11410cfe3928a44866b1ccc1468bee86630af44f888d4861f06f40e38a0e8617243404e895485ef071c0508392858b2d9c52f8402857f075c0cd42b380b610020bcc179058e0b3c3a342b1858a310a00dc6bb0036328a14cc4f716f109f62ca8a27062628a212ec27d13a508d658c8ba884670bdc611886c833f082c0cf41f586f60e041fd40318a0600c20e7c19911c105e63a982c30e9505de616800e82b30b9c40e414988762762067c86d019e211a0a3c8d310c6151441f414591c2219c2a2884082830564429412d9376271c24e89b0817f232425988ca81770a4c40f409791f621c4067885080ff1834659407d807601041ef407b85fa098203bc3011a3101c616e8d56806313f43c9402f95ae08b200ccca9178a1cfa004c009003201f421a802f00760f6c1eb807b00fd00be21a801900fa107c2108077001200bc018830d028201c41f084ef166a097415f82d680e32bdc186826103f2083416a8071120e27a4491831716e501fe3cb826080fb006403b802f0062002421a830d191a01f444e8b8b007601ec13082d500fd01f621a800907be0524211834f061d01de004802f061a00641da841300fa108420f8481061608c40a386850f8201da03ec009005e0c3400c83b50062104c632830b046208bc1ef866708461a144e680778ed60512038c377075900be00c8009005e024405a8265039e199c13082d503ba01c4646807e80e3002400c802f0122319403e402f803200c43b8834f0846010409a800909d2044c0038076803300c4004802f00e2025c01d8389159608d42c38019002e123422b8356812f0024018802f00e2108421a830d0f82025c55c89bf1272265a04bc30d15ea116c24681f5025901c620f8421086a002409a8071016a227412580ba80ef27c44a84071890a04d420f842108ba10d40048af7058201c403b817b017e059c12583e303320fd415e835509aa1cf42f089b480ef10d40048af702e20ac40fc820d120e248c03b8355057901c609a845b012e02fc091824b00e202ee4a884ab13e1025e22d817111de0ac2017c4350062002412682c1005e0c3405d8097150e16145ad81f504c213ac34282d5075a26244458961084627c43fb897b056629ba05dc03b0cfa01ee12e807a812f00bc04b8009086a2bdc018840d088e0af46908a6d06aa290204bc009005e0c3421a8af700620b0422a82bd1a42290404b814906620c2a04bc2990e9100be21a800900620b0401788890b1634646af84eb04c222ac18083ad125202ec05a809702d2006c1a940bb80121a1409a86eb08462ad40b98127071a02ec4a8402f806208cc09a843500122bdc12682c1085a05dc0bd802f02ba058c1f1819915560af41aa85470d162a0a017c43500121994017833f02f10ac619a8260805f00240bb8665143e075421a817b15ee108c375837905aa0974158802f0f4d0de61308ce305ad05de0048177001210d405a824b113a2bdc004837902ea2a5403e4379884605a4255896116562aac4f886d7057905de21a81770cca0cfe03e825d066b0bf416b423388b635240188009058208cc09189ec846710d412682bd046602d444e898304960cd429084a918820eca19ac815119a29dc4f2886f14f210ec461423382e6108c3758232846b08d433e430b84c20b541854331950e0b6411889cd08461bac452831511450c360898ac28467229441487f50457142c5824147846608bc256407f9a3e27c452e40318456303c0048be900fe00c4061814700c2050421a824b0cce0c3a0a3c00917d22bf41158c0f00fe00c40a38377001205041868435061f1a14251430d869e147c1f3422b80122fa403f8031090605e40a3c3d1085505164e38a03076e279203fc00917d22bf403f8a7b180e2e5a03fc00917d2030c1878667006201fc6078685028a14ac251414584620f546348cba817b13dc65b86e080ff00245f480c3061e199c16c824d058204d403f817b0752254442784f7064e02c631a861280ff00245f4848301862bf422d8173046231a4455893d0d5500c60048be90846108457e83770062098454c807b965a0b5a018c07b181e002457e8be9084201fc087803d028a108c61c80c30496288c0fc820f0102081c1e581490ed600c203dc00915fa2fa41bb842100fe043c01e8145084630e4061824b14460fa412682c1026a356413081f9010201ec0ae83e70062141c1bf407b80122bf45f48377084610846ac826105aa081c040820f03f204d403f8c8d021e00f40a281d5036e030c1258a2315120ed41c583cb121600c4374807b0ede26441af821d1a3e0294493407f884610840048afd17d20ddc63280b104c20b5403f830a816308c454c407f9ab201f62f7830680131034004407b92562bec4b84073819a08aa038cbf30996130c0e984ac80c30f4c37640098012) (q (ReplayFast.packedGroup 6 0x8fc49040e592c601a406f89b301f60542032c0df136603ec0aa8a33071628b4145813502ca058c51a87fd13a2107406680e50b82171c2e5860f030a28bc032892117be28ac310898e80cb27440338064830b04d40eb8ca682ab28b401c80df036e04d40c28921004a07ec4f5801d136603ec0aa8a2f0fe20d6c579858f0b8a2c5c4e88ab7019a258c12e81631451055606f81fb13d600744d980fb030a24841c58a2d026a0e6c5158359065a27440668155013a258c0b18a2904ba2b8c2e041fb830a24841c58a2d01be06dc08280a503f628bc1cd85e9145507ee516803906b6085c4e84185871628b406f83a3074e28bc51581fb030a27aa0fdca2d065a037c09a801d136603ec0eb815510ea059451a894713a1075e51689950772059451a4185820a02b40aac1b70bd1037e51280df13d607ec51780ad03be05540c281d7140a00a402e805f1416283c01b81b7026a086457985d711a107ee0aa8bdb144a075c0ef815517be124c5158185146e017402f8a0b141e0ed4201838b03f628b4196833b069507ee51281df02aa075c02e813501be27ac0c28a050052017c5058a0f006e06dc1e88963013e086410e4185946e0da41b28157945e2f7c5154155944a037c4f58921014a075c502802900ba017c5058a0f006e077c51b81b7026a0554518815706ca2cf45154157826a06dc512805d00be282c507803703ae281401480df13d624840528157043905e64d982a1131d055e10c89ea82ab041c1b5821c81bf023400e89b300ba017c5058a0f026a27440aa8123024e263c4908a3301ee019c0ab8a35046a10ec4b1811d02c6173451485c301bd055e00e89b302ca059c4b18a29013a055a0aac9d1003a26cc0eb8a0500ba017c5058a0f026a289c4c785df04ea07ec5d088ff024a0a042d98a33145217240b38163146a258c21d800e82a321f451a408d803a26cc063898e80cb274451a81550876047200ec9d10216235c00e815f0ff630345178151131e32b432e8a250202258c05c892100ca026c01380c902f2023410f81850b4a32ac3de8c93103228cc1c58a2b03f2049c51381fb18a6088c2da8a3707aa23020c2c98f003a057c656865d144a04046614179931e00740af8cad0cba289408087fb017224840858c0d145e235c4b185ad0b5616dc58881791956289c0938a3282a3258c1da83bd132a28d407684250ae1007646b8963131e042c514801d026a05844e88a35019201a40c28235144e0aac08d85cd0b9e16dc2d788ed144a05441da83bd03371004517415180d2023c1138bff141d007646b89631452131c4c78027021603ac6568187181a274400e80c5013602e4517806902a224842688a350e0a105c5188a2d132a040c1b38c6f086a16b40fc829b033616740fe8a2489a3054403483bd0c022ea451985ab024e172c5988a26846b274403480c9026a06140918127124228cc04e8601087628bc08e85cf0b5e169c4898ca9076a0e2c1fe41f7813e08d4199417999e223b413a8a25154a281206ac9d10192289c49084d10b6e33c44768275144a05e450281d703ee0352268c5a50b9a0ac213ec16904f90afe0938a26847f048c513423997a232aa0bacbd5131d05ce0ba8173188208e411f8be283770f345a8419d9366106424f40f1815a027c517802d12c503565138275033a0afc502405b82f6016c43f409586ce0d6c1b08a31145a28ac1ec841f16a1016e26889d109be016c2128a2d0826263c518835d18c1024e57985b901aa2c2202dc13501e6137c09a8017018a274409c813b12c628a426a809507a60f645178a2d0072138c61380f1131e28c402d8093047606ec63544e394620d9c4c780c509c502564e8813912c6263c062801709be28c409a809500b602dc517836701e2138e2098b2689bf04d438284d089ab026c056809507a628ba268ca35027a274210cc0ff131d07760bd81dd0d8d07c616a81f703e20b540408218849f069c12781e30bfd13362e8843100920602265c2ab15bd0ac615888f481bf033414080de896700cc05280250439055e0ab828114ce31c2256c95d04fe25021d7c565075d12a627f811705be19b4372446589fe29f416384651749051e0a382bc87bf15ac27142fb89f22dd20a3c485054e033c2a2848508ba0a9c422857d028d065e04f80ad078d036e13582c305c2142c146873309da0f7c3088b8481630bec2a98269059e0a3405884a916ae2d0c2b784cd159a0f7c35286a901b617e42fe8617176e09e42358a97038206240cb85bb178112a617d85530d2e1a4434e85fd14fa185c5c88b8902862a5a058c28d059e2c1419184cd016107ce13582cb173a07ca251c119155d128605183bb0d85127e07e80c7178d123e1728293059e09a413c847b01b62c9a0acc2e102b11206673881c88ff03fc10e447b8a9a2e3a23ac7730f21117e07980f1002e016c04a445585f630ba222c9ab11e22df205ac2e5135500be05a802e886b0274268442b8a1e10aa14bc54d052d08a6163822881ab03fc06a442b85ba2af2061c0c31511105e21280f0881b05b461343ff8ef60c3e3c28bb2848b149c12241bb861e06ea0cec19d04290f9e1e9869487b7030455443d5836603aa109c21307a90c2e486830b123508861c783f6842708841ed42098412084c2784001806a00021f1cb0705c2073a1efc2e70aa6) (ReplayFast.packedGroup 6 0x24844e8898f024e289c02d8a2511da16e42d385b30b9202343f882b080b700b44f5805714660494093801d136600a44c780f71542026c06a4057805a27ac089802900ae303451740578052015c512805b144e263c138874880b70fa401689eb003a26cc09189d11242019c3f8839100f216942db817480af00b44f5801d136600a402b8123190a24844c7808d12c603dc11c4057889e00b44f58029026202e4550402d805a2742023c0ad18fd00b6014821902f600b405680a5013e28bc49089630f3e33245df8bdf12ae04bc10483d11456263c5d88a2d07161882019cc05175100b602d8b4d131d00ae2e385bf0c7e1332014c9d10066258c0398a2f005627ac02b8921005a2c440148a31008e26cc340838b179e28b420d88e480af015c0398a2e80af00cc4b18057082600a451880471366106451a841b145a3164515802d0bd62f3c651838b06560ce202bc0570b8e18fc0148a31005627ac02389b301f204d44e88b21145e2f7c51583630861015e02389b3026a017a016c047136604d42e0805f0b82015c5148047136601741408a0f005a174c0148a31005627ac07c803312c604d420c841b146a28b41ec8c41046e08f404788d1145d023e5f18bce80bb00ac4f58047136604d402e89d080af00a45188047136600cc4b1802b13d605bc4e88289146900b601589eb124202942e98047136603e44f74029808e26cc0198963005204d40398a2f005a04544c78a25011e015c5148b2f0cd605bc516841d1469023e4c7802b13d617042da8c7313a101ce02389b3131e031c01589eb015a04d45574047931e00cc4b18169145200ac4f58047015a0294517892117be01cc1898a2702521042039c02b13d600a408780f0808f011c01589eb01fe27ba023c02b13d6274446e85d2806727440478069005627ac09a898f01fe032401989b3008e16cc38585c9146a046c0b689648067263c064802b13d601a404f8135019a16b42e6808b023600cc46e85c08067023c0f3851b010a00ac06b817105b203244f580ff004e01a404f8033026a01cc02e855904da1c6c06985b901ca2b142ff85f1063a25b2072c413076a068c0d28af300260d1419583511459037e2d685b718e503362db80478056011c4f5408f805627ac20385ad0b6e011a02ec0f9175900ae09a801d136600ac51a8167145201745078281011e16b42e18c51131d023e09a802b146a05944e88167145201745078963044e01a462a808f013621d41da819a80bb00fc02e406592c60ed41e68ba910ea28ba02ec029153900ae014802b1462044c02e896300762c2a02ec01d136600a402e841d145a010454e405d80522a7400e89b313a204d40208a2d077e01742e2805f8cd6263a02ec5af0c3a320c55b884d02ae2482015c9d1003a26cc20c8135019a09cc03285c0805327440148135005626cc02f8939131d00ae0148c9f005500a606f828b146200a44d9805d00ca174a02ec01d13d604d40aa86f0805328c403280df00ba27ac0668035021206dc09a85c1051209744e98a35145209fc0b78a0f12c6074c0e6809f146e28141b580290b3101760668109026a01942e080e104ba106402e40658b6a2fc44c7405d80ba28a2023cc73131d00ae06f8a2d13a200ac4f5801d1366033403285c10b96011c49080e502ca059c4b18a2900d2048c2658a2681cb04d451689d1005627ac06f801d1366033403280471242049451985c10b9628d421d80e502c628a4091811f0556289a023c0df145a00ac4f589d1003a26cc07d8047146a05440908a3282a3019c43e404781be28b401589eb13a200744d980cd00ca17142d78047026a05944b1809d18da2adc1da8c79145d04864e88067004a037c516802b13d600744d980cd00ca17142e085cb01f6048404e896302c628a426582be824300e40db817315e5019600e89b301f604d412e80e11452107402ec167146900ae09a805d036e037c516804713a200ac49080650242258c052803902a228dc0ec8a0502e60294012810515e616e4102898e82a3037c0bd828b036e0d7c3e9816902f104860528025020a05440908a2e82a30d6c259412180720ff41da8ba90b5a167430c812080cb00ac49080a5004a037c08289d1008e28b40db805d026a28cc032896303ae28bc1fe83b5175216b45f581dd146d0196015892113a2019c06f8105145a01944d9887d062e28d40b78a2880cb037c0bd828b00c900ae0bd80df051606144d9815101be04144e88a2d026a027c0eb8a2f17be00ac51541d791a22c6455b402b81be04140db81350055061606f89d1145a04d408281b7131e009c63985e10b7209fc30f872d141e28bc0e981cd17be124c19e8a2a82e70d74090c3591462102c5154047945a011c4e8801d13d6037c082838b051606dc0aa801d13d604d40908181124217442eb8b170c4e00ac5158bdf145e2adc63d896302d628d2015c03900560d6410e4155803a27ac04f815192c601960b487d2808f0554519838b145a037c09a89b301f601944f589d1019a054451a841d10fa048436e800d124202b40238a2f076a05ca0a8c13501be0a2c4f589d102a2258c0b787d282a326cc04f8b131366033401c81b702ea16cc4c78b1706360d145d4406593a201944b189b302aa28cc1c58a2d01be04d4066806901ca059c514825d0b822c442e58ca90996))))) (q (q (q (ReplayFast.packedGroup 6 0xb845fa88e6818723cc09a80c31a4e292a061c21f03f2093458381cf07c634bc69d8299058e15ec52281eb045e08c450989691646028c4928089041616b450385dd0bca06e45828194817724b45918974800702b41dc800280f30bcc1b98467022e12f429f85390a820ad2039c07900e502de16d828d19fd02d606580c90881004e0098c4a8133118c56440838106217c05a886b10ae286c04c40b590d6217c61b8099111a016a04cc86b057a1404292838b10b6162c23e8c65150e161c22e82d902821bcc377881f10be02ec02d885714ca15341b88abb0d321a5c34885430c6217f43278641050a0a5c66b8b7d087e06fc1b583ed16fa02d421680d7029610a41a183c2810721ac0418a9300b5020e04182bd0fd6207c6938a850d2e17e42fe864f051e2fdc1b5848e81071fac035881e80a30954028407d82163032037c0b700dd01ae1678b93167e2a12029c2c10af10146130800e809f09b4156404184a2003a00ac015018500fe00a8110807b00540d84007802a001a01dc015153900b600a8a228053005450f401d89ea1b7a00ac731002a1b4c37182cf05ce3354394401996361ab200ac735002a013c00c8c650801006638983110e46014c39480210e421314258812c802b00f439a8041007600fc00a80990e1e005401e872900520144040803b008200fc04c838b003a00640164051809e014c13386b9001d006637580fb091a04d400c40158e6200fc014872909ee160c00a870f00fa149c028845d05b22dec06a40158052160c394837d002a1bf201fc11f0e5100a657a87030e520074020803b002a1c3c1c083e10d7d00561c5801503f21ca427c801d007600b4020803f0dd603c41b783eb08ba2414531806b11f22dd401484af093a12ac360406b8a16159c338866f053e29f4035818b19ce098c28881ad05c217940f64029808200ec375845d0e520fac0788115071600540fc84f9003a00b401f824d04b2090416c802904c6039431286a7164603e418f865301f6292c5ba8211096e282200ac729003a00ec016804f008200fc00a805304ce020c00786b504aa091412086b70dd603ec01480e5164503ee020803b130e24b2028c04100762cd41f0403d81f60484028804f007600f409a81870f8103ee08c80fb008200ec01680e50dd600a407e40fb81f60464020803b005a03f4020803b0dd60c440a687390df21ac42428303027e1c520a6c05b003a0c0c35f412d808200fc01e8a690c66106c096413f8d8a15dc37340fb81f604fc35f83110e4603ec3718119007e285207dc6e306220c0417f814d0e721b140d386b100a2013c01f803b007a03ea0a6c2ff023f007435f4119829a046417186e68233047c16c813f0cd2046435a800e829b0b6408f86bf027f2cd42728aee823f047c35f82dd0de90486387805b090e01f208fc2d9009e00fc01d805304822cd42728525167213c208cc04f00a619a412f4115807600b4020803d153e26ea07eca570776295207dc18702b503c601d802d008200fc50b83bb1431039601d80410c4a00b401e82b7027e0eec4dd40d58e3a1c1c56885110e7500760278053043e094400e40d39a4a2942066cb8b13ee199a059c2db0591025604a848701a502566898523090e025405980cd026a0352066c251019903563d982bd04da0b1c27b838906122d3c2fd868319ae12fc22240d385b21632066c2c709ee0b742b781e70a1e15ac34c86910be6194c27f8cb51a12340c04283e919d102ce059848717ea1f52059c21f012a21143ea82510e36203204ac09510d6025424380b316b62192059c095103e0af425a87eb19e62fda04ac3011a21023e1d68c66811b14341b783eb078d01e63f7886080e71fbc40d40678fda1eb43f388010ffe15dc40940658c121a9c29e4063858e12a434882d080bf071c0e5853080bb0b9416d875080b71d9c02d874f0ec61d24165826b09ee2f9434c86970d221a7431886530bf229f427f861700ba1d7402f82af02321d341468be704f2268c191405f80b61d3c16d874c80bb016c3a7845715ea112c2238755070211743ac8ba507822dd43b48343095e11dc686875b068e1d8202dc76700ba19a402d876280bb1d243a1875f03260b4c3a68bb70bf22da202dc7670e920b64167805b0ed20bfc3a6837f0e89016e66a874c805b00b44b3805100a60a6a02bc777001d00b601f803d095a1b8a014c1670e310076132800f805a27ac00e800f13ea26cc4e8814d145221a4512814f146a00a44c780571242048c6508c49144e28b411d8855141e16cc13f85bf199632145184057931e00b44f5801d1366003c4e8814f146a27d4059802900ae049c6278a3314622fc42dc80610b4e32445174057931e00b44f5801d001e27d44d989d1029a28a44348a25144e21542d985b90b7e015c0718413005a27ac00e89b3001e27440a78a3513ea00a46428a31199626845164057805a27ac00e800f13ea26cc4e8814d145221a4512814f146a00a413f8a0f04760f9c6098a2f0fe2281404a8be0801f274401689eb003a26cc02b8a3101fa02344c780d10b66172458b805d083628b4209805b146a00a402f848b0872047400780631a62258a02fc3d900c901764c7802d13d6015c518801d093e26ca02dc98f00ae28c401689eb003a067202bc02d13d6044c0148c0d00ae28cc01689eb024a) (ReplayFast.packedGroup 6 0x17540018a49004a2f3c1998968804b009400b800d00530e8c2084025800e27cc00b8a4d020e104c0068a4706c610c431b8b170c72000c524801b124a029460e8a4f0442292c012845b179d009600d8007000a25a40698c82801b001c4f98017149a104c00d800d07160094525839f0265009608380ad07ed00360018d2b1491000e00389f3002e2934083841300360d7421886370c72188c588884d0692291c0068003149600944f9838b073e0f7449240258826005c526835d0036001c4f98107086218dc3118349065621341a08a468007104c00d8017149a0d7400389f3020e001452884310c6e188c1a6849b0c7a189c056800307f206dc25c84c914a5005e00389f3010a001c4f9800514a2035c0878423002e292c2098a490052001c4f980ad005a009413e805a805b006c00389f3000a29444b480d30d86175c1994025800e27cc524801b1306227461c81db03aa294c4f88a390aea281a00bc10f000e27cc01280170156004451380cd005a0cc45294025800e02144f94017884629242098017026a006c00389f3004a060452785d10816188c4268a468053108c5248359081e291a012c1350036001c4f9800514a206042e885e3029211ca00dc993076a001c4f98017026a2764064801b0a6e292a00dc99300222aba00bc00713e6001452880d700b5004605580a5013e289c4928969128631041cc83a50459001e00389d9000a294402d815311ae25a2003c9d9000e0014528815d02be25a45228993019229340818069026a03442d985c9002e249404e8993019201a400885ad0b9a2ca416e811a802329344c981031929001e00d8045000e03a46074007808a2a6c4ec801b0846104c085800514a203ac0ae815f12d22914012899312d201a409a80c11492001c00782250142022400885ad06be16dc529803f03b228e41028a06800f29240ed8007049600a461c8a3914a6284c5a0827b0fc90046013896900d206dc01c808b006616b4008859d020228e40ef81db03a2294c1098055142501164ec801b08462924209800514a2292c1ad83b9009204d40ae89690ac212845238651194e0112024c00514a2006c2118a4914960ee41ad80390826264c0138049116a003c057840f148e213431486f714720354080804c809329142c482b9046501162058a4e8087326c51c4025800a29441da83bf0cbe292200dc10b086d005e08e843b024a293a002c00502c21c1400281610036005c49280a900fa292a00bc00502c2005c51c801b024a27644c980c9149a00945138bf10b7a18fc08580431496028c2ad8969113a294a021c16100f900964c9804300920bdc0578969149601b41e98d308037293400d892513b2264c0648017147204240128a4900720d742cf81c70386289c0cf8a06804b276406480050172005c51c81090216328407284c70b3e06dc34f401b802e28e4526810913b2001408581610036292421280e501da007c06289931792292c05e838f148e032c06a859e8037005c51c8a4d02120d74012803900362bcc2dc89d91796264a00dc0d5002f00140b08cad0cb9001607c89f301e2005c524800513b2288400d80fb12d20114042c0ff132501160c085d1162e03f200dc9f301f200144ec8a21081a291400b8a4901e2293408381810ba22c5c00d896900d216a45568c71043e289c50981db0366043200dc3d902d62efc0954005802e292407c89f301e228e40828085149a039408883d902d6316400d8bbf148e292c4928093008a0012088c0171492021452680e513e603c42638092810b27cc51c8105002e292407c80f113b202140c085d1162e03ec4b480fd97520ed432f40fb82d6317400f8c62810b276407c89f3026a04e4631808512d1005e4f980fd13b203ec51c8111026a04e409d8c6312d2291400b87c50642003a088c9d9132603244f980f1155d03ee4ec8993019227cc07c80f101f503f6526835d13e600e407c80f11326024c4ec80c901f7288455740939326024c526405183f2014206aca3903860352049c9f3004e28e41908a27020e024c51c81bd0386284c503818d15620cfa06ac0d5140d03e64ec8993084229342128a4906ba104c63040f1815a029404f8a4b124a25dc4b4406180c225a2072c36701862f2452540d7827a276206aca39037a072c5098ce114a5032e01c84c718b22922061c35d06c629241978a46817b176c5e5402983aa00a205dc32f079e0e740da84a5031e0f242784033877e00ca017cbcd07ce0f4c1d0802e810b007c62e405f8a161434457403b8076202401d888111e6219c4508085053230243488a7d00be238469d855d1081017e2c583cb1166286c45f403b849a23cc0428d27053200ec439850d05a21a64329853307ea21cc1f7850d11e6214c37f87011a4e0a6409a882505b6017c30981a90fe500ee12688f3010a349c14c813500761c2442b870d05a21a64348869d0ca6190427f861701760fd41f980bd00be0b6c414405f86460c9c082805f043902f62858509039e227c2c583030796176444883b3112502ee29984db158220a201dc25b049a14341f580bd089e00ec477408591e60fec126888311be21ac69788a311f213e42b5850d06de19c44828085053e0b0415480c30606295a042c24d11be23e4337862d11e621ac09a821f03f2292c10680bb010a08c40468a5708ba)) (q (ReplayFast.packedGroup 6 0x164453e815302962d5c131881b10a211ec47d40a794f62bdc01282fd014b1db451d40a393f625d44df89df02ee101a027c7770faa1e64435830f108a079c16684fb009e2362050c805051a20f2049c0930cd200c402887748127028416c809305820b54018802900a233543c040a1809a0b640188af90fba1edc3bc8c170f5d0136026864715f20982026c64715f2028405186471a0e0132051c05b00621f543d987750f520b9460b40a195f2087c6b3804c8083087c020404585860112045c075121101de03a8adc80d7191c23e4055858602da009c0270025014e2ab824e808b0b9c19a4031806201141728840808b202403a805511be01ac34b85f900ee1a7430b86910c82193c34c862b0062014c433872710820a341348bb700c22a5c191817d02fe0704022888106e202d42cf839516fa0af2022c1f1008901de46f805308a2220443381f110822e545db405580a600c408b82a700ea04d4420805516de183434e806b91be022c46740578aca1f642cd86908063016c0358c371142015c02d806b00ee0284052803100a6028c46f40a58b161f42050c05700b601ac2c587d100b601ac683805b00d630dc433805311be02842b988a0814715cc433406b80b60af447088df00a6202403587d90a2605143ca81f1110101ae3488a7d028a21045708ce30fa1015e02b805a806300c446f405780a6237c45980a1080a01ac440845100ae238423086a10879015e46f805300d6220422888b3080a10e461b8057087a164c34d88df00a61144050856c80d722cc051806b10cd028e4678053080a237c2b281f110821e5440483b71095014e45f8af500a501ae42082bd0712237a029c0530146210446f805b11662204035880880a7028445f82bd11be2a4c22b8bbb16ca23840a286931142117428b8052814722fc4208d1d11be01d447080a101460a9c2268b5519f5028e0a282bc8143237c27e88ce813f00dc50e409d8b461224520409b89de350a04cc93f11c5024e03a8002811701d45a1408980ea0b42042c07d00b61e6c3be80b10f0101f60128d670c8e013203acd2315f2349a037c7f308a2200a036c3051919013e1768649009d01a61c2886480c704ec4eb406184d233e202bc8bf069e22ca026cd2d001d012e45e8057115d00ae286865b0ca6125c2978ced03220fa4126802a808b233c3ca88c711bd00360228a5902be05b40b489fd14ea27844bc809f001a2662022c0e700960584223804d008a0dda02ec7810f461e3c3ce82f90f15015e3ee88510d6623da024c0490f25015602e8840808b0a743b68044809b0a7416c8d1908f205843f480451189012e16c89fd0fb60c5c57b8a3e809320fc66c8806808f0a34059402d8ad200b2011c023001d011652089d7087628fa021c26108ea003a020c261008100fe19b83e91822195c29a40398326126403a8202806b3584261403384d619ea000c2c704da0b6c149854d0712357418485fb0c261a0c14383250646335c05581c906d60002017c0830f7100b613682ef080a137404c84051a6d00ae5ac80810bcd00a61308056804b0b5c1ff8002803715ac1a9401588ce018a008c2f109d900162a98004800f192c137400585e20d52001c003136e264c07b80c700222934002801513e6001c528837b18ea050c01540158022293400189b7002a0dec20d8a49004a25a40b28ca1003500960088a4d000626dc00a841b14920dec00280a307b6292a00dc005124a04c405480a7149600bc5134005800a00560088a4d000626dc4c980c701ee2c9c06885b106ce0d8c1b5835d018616cc09a8a4b148e294c524839d0b7e0f3c07180bb14260a0413f8a45147201bc01f898a800b00445268003136e264c06380f7006a104c1bd841b149203442dc801518d6315c0028a4a802b000c4db8993018e03dc06885bd0c7e0044526841b14920dec209804b086600544f9801b0bc2000c4db89a112d2052c4ec401b836e0a541518a38802b000c4db8993018e00945574011802a294400189b713b2053c02d8003136e005452889d9029e00445258993003627cc0898938803704d40234017961e31ca00ac01b002e00445258003136e264c07b802d02261a3c5248c9712d20eec0198135002a276401482488067264c00189b7061a313c00780b904a6267c492402d803627cc4c98003136e00942d885e1082600a61488042804b000c4db813713b1006e00b80111496000c4db8993018e03dc01a859f06b60d845248a47083e31645b0898b155e27ca00bc011149602b44f980111496026c0518c4f02ca25a200ac003136e264c06380f70826107c0708a490b8a0d6c25040119326276400b8015002205ec09587df07460ed44a18969013e037c5d44011802227ca00bc12f002300446074015800626dc0a7814b00c22942008c113000626dc4c981351271001e056809f149625a41e98010800b06ec5234003800a294400389f31326000c4ec800d827a2d32001c003000e27cc05680a5013e292c492896912860e7c01440038006006c00389f3000a2944087800d16da03bc4c989d9018a03fc0fb8aaf12d202b405581691496289c52280150e49003600389f3000a035c5284003801a291c0018a4b000a294400389f3002e2934056841306c6035c58a4003802e293400389f3020e104c0028a51001a291c1b184310c76) (q (ReplayFast.packedGroup 6 0x231403a82d10d2229f467380570046007c03a8003001e0084462815911e601443c0402380ea0b443488a7d19ce2b3c2a88023007a20ba02bc00f003e0084462807505a21a4453e8ce7104d00ee3e582f510c900d603d83d6800b09346aa8004804701d427b8cd500ee20e2010c021003e008c01680750006014401a88f30f360de43c04035803e01d4010886d05a21a4453e8ce7103d00b604987b8804701d4001804105aa1fac1bf881e8043007c03a800309ee0a9c0108051004a008c68f802d05ea3502016c7a90fae0e1c3d94023826a087c0488c070016114400bc0230252048c4bc89e113fa005c4cc402380462c8c49781271236245400b8910804725e4093830b12aa2524251893680431fd403a82d104d61a4427f80710f7e01d4168869109fe09ac00f82a7004a000c02881ef00422e64011828d1051008e03a82d10d3a185c34b85f90d3218ac13c827706460c940c8824d01fe1914005809908a219640cc867506ad008617082db1059007e0078075009a025400f80210fea215c168826b0d2213fc03887bf0b162244408882880430254449401f809a003c03a802100fa008c34b86910d3a007c2fc84ff0c2e002c04085051006217c13580710f9207bc02a883680472f94401401f809a1a6434b86530bfa23e4599824d005e200c3e485250606162c0f78837048622c416d801e804302241b9850d009a01d427b85650d32008416b89010caa008c016857303ca1dd2016c7b903c61e0a011c4f706e614342b28655009a162c01187830fd6216c2028057103d008e0f2878d080a133c3c040218d32008c00580810041008e0fc86530c6218ac1b9850d09ee04d41f58b3305f611441cb84af16460f1c1e2845d068634345fa87cf04020af2010c01d0a0a1a7430b869109fe1a5c2fc804d00ea13dc65e80210f6615cc40f400f80ea008c00782d50005003e57a8a93001e115c00583eb089211e402c819915561c7c448400f80ea2a4c001802315ea003c0168457190e07d4535402d84a209342278449088e321c1fd84ef09d600b452b83191a3e02a44fd402d887205bc0b681670145003e0078207041e022c57a850709e20e0401d87a0804700940208ce3012500861bf87b9135a015200fc55915e1006e473801380462a4c43588450026008c039805b006a0fec00d8c29116d006e42288b700b603741fd8021005a002c5d189fb01e6007c1a8845f108a22dc45189df00b611b409c808d11fa25bc3178415003500d668d8022805b0fec02d89bd1746117c4ee89f9027225ca011c8c3002622dc422802310d600b402d80950faa0c0c16d80aa805b002c011805b012a34bc1fd886b0a1e0dc427c89051a4e0f7a011c86b0ab200b2009c02307f634bc009800b09f2347401f806b00b60c1401a82e510d6240c2cb87d480d7004c3ea886b04a2205c42285151abe236201fc36f06e2226201ac83d00de20aa011c013012a01b2009cc6500d6002c041858b108a228c397805b102e230c011803504da0b6c1b7803f1a4e306c25486090c0e182c2fb86310bfa164c046844306ea021c29d84090e6e0184143828503120364009406f904201e43da402388ce230a00ac29d1479002e441801500162212000c54d052601d413682db061200041c48d5d0bf6184c3418285064a335c0df817f0da900560188015009a214c011800704da016c16f8b650fe611dc14681a910f217ec5c640158046016c026885300de005443d406f809a214c011800704da016c16f84f700ea21cc0378117169d01be68d887a80472a4c01180890d2213fc026885300de319c3dd406f8f4a01bc36586c90451008e2c5887907960134429887b10222092005c031015a029401182d90cd2338c005402380460292005c2610015029602d80a505d6220c03a831508de11c443c8a8d10e5029602d888300ea0bac05782eb110601d4234831480f70ba40494023815a2be4056802314f62bdc03d80a48017002c00740af99aa208a056c82510a6220c1c387f281570fec6978a56815305940b38246814f14945bf407387d201cc22c807c80e7346c5558a9300b600c469784f7009a016416582bd0ade1a5c348869d0bfa13fc30b8c19000f21140398c6500ea159415e87e31062346c2a58837080a20fc5a18697000e00c2039c031014e01cc02d88451052005441b403f807e2032053caf5057a0fec053829d17f228f2053c357006101ce026881e807f200c00a87f4806b016c08b80830ead0076403880b08b607c425d84f5006a00fc00e8191092e192c33980a71016000c03983d71815029e0f880810a0a2e041268003098201ca01ac4f5101612ec22d80810582029c24a8497066e06441d583b107d2093429a86730ce2193c2c88034814f0b0427a84bb0c96196c34b8689006b15bc66b87e6803b13d440584bb08b60204282803f03222acc24b864b0ce600741f48b591862139c66f824d0c861f3467687f8803b202c25d84f50322125c325867315660e0c00e85350a0e143c126803515d2190c3d5403f8976020410a8d0f0436093401f40638a1620cc2794051814e07e401280510582338c3b681f904aa003c53d8af7004a013402d82eb05ca21445ab869d0c2e018c19440a783f209540078a7b15ee009402680510582029c3b6805b14760c8c11886150c2618444b389d70bfa) (ReplayFast.packedGroup 5 0x3e0048013003200846a4841300be203447388451352339c66c86a50f3217f4479886b1a4e003c00840218ffe20ac4578cd90f1623cc1c6401f8fda23cc15d80510efd004e0098009197a1f5200cc01300121f52009c00904a2004c026801d1019004e009821f001200a457c886a8027004c6a4821f001200a400c8d0b0579006616e881b0ffe201400f8ae6801b0ba456d86a70ca6087c004800d0051004e011801304a200240158021006a006440d87ff10020be44094035872621244288835105612442c0856705d2352c5de80350d4e14a433c878080330b8c01c805d006a229c457801915b500e6146826905c6143c66c805311ed00d610f825103e20034005867309f20fac33080630095008610f806710b20084410402b8726087c153806705861c6c35788508047004c004804d04a2087c00e806680431c6c034885c803b008443540138046087c004802b009a004c28e804f04a2002400e871b10d500ae01182e3043e1db414e804114762be41834023843e002441a882b0fce008c428891d0d4e1a8c32986051666319c005882103e200a2011c0090fce094402688210043205c65c401f85ba079c35386a30ca618145998a7f0045003e17082c300ca18c42a980451722065c5894009806a01d4168869900421a4453e800919ce194c006800f08ca207a007c035003e002c22d807505a21a6427b80210d2229f40048ce7107e00ac25d800f1075007e0078021001201d4168869114fa339c5488836801b07c4479800b1666024a004c0350072002409a8075003e0b4434b85f90d3a185c010850d09ee1a64329853101160fbc1f888f9001607c4040850507d2116c1f2884700c20a345db8055004e0ca40e286fb08fd002601c8035001e007c462807505a21a7430b86970bf209440048451001607c404085050fae21b40f78055108d002612880350076002c0f8845b001e007c462802100ea0b4434886410d0e000c45c886d0012051c00684268077003c00f88c5004201d4168837303f21a6432986310c56143427b813507d60bec1cb84af16460f141a187d711a6129c25888da8073007c407403580ea0b443488a7d0042007c0078035118a339c3c0807505a21a4453e8ce70d32194c2f6865b0a1a095464e8a8f07d2002c22d804900721f8201ac02500ea0b443488a7d004200ec5738ce3006900ee0108373004a01d41688699003e1e6c0288075057624041d7809280470074005402180ae007c03a8003001e008446284f705a21a6434885f314fa339c011803500862b3c18a807705aa154401d803d0cce06843d8842b090100f636d85190f8d008e007801f0042)))) (q (q (ReplayFast.packedGroup 4 0x64009400f800a003c1b68009190e00fc005845b09a600743ff8011115e013442c80170f16029c5ac87c307d2023a00bc009000a013442c87ff04aa011c4154011801200143ff836d190e00fc00589a9002e21640f88010803b0024002800f06da321c00cc3731185005e26c84e104d60b0c170807f055900463ff882b19b21e2a002c005001200a440687d504a22be400e40059776002400c88f303de301c00d850b10d6004440282c3014220f40028b048023002404a8019180e23cc00d8bbb10d607fc00884830a160b8422e857f0d4a203416188b709ae154420280328023002460388f300360b8428581f90122087c09a880d1a4e000c00b80110afe25f400f86a516460fa42fe8931108a2bac235820d0342026a008c43b0022211200fc1f9043e04d4536897d164624c41628123041a272a00cc0950012009415382bb1516007c1608051049a1e8c1158780802b002400c836d190e00fc0058ce3004a029c00a40198012003c40b829d00120ea42618a42802b025c05f83730719003e0078019002600240108d2f07f6205c00a402180120e2c57a845b0912168c53a802314da00ac01081b717f606bc538809f06ce228c39588b708a60af41f8864d085e1672015ca75026a03d40c18a010c362342011cbed05660086152876d0139) (ReplayFast.packedGroup 3 0x12dc0d5864511d2168400583f30b1d000600280070da21b34000880a80070034007800300360014003805b05ca203414682c319b62bd44618c1b0c0e13fc2fc86110faa0c8c12a87990a0a02040f78054801f0034001886b000a001c007800b0fd601d402d82e517ca0dfc1468c170d2e1a743dc80850bf2185c0f78d00801f0014003802f06fe1faa006c003019e0af2001c005001a01d4001800905aa0212006c04d11cd00260288002800b001400488a3001e0024008880d11ce23642a7800d05861abc00987d4801b002400788d90022239c406886b001a21140168cd911e61e62009c0050029004600280091526)) (q (ReplayFast.packedGroup 2 0xe00280010006016c435880d01b62112001caf9000e000c3cc40079a460022001c005010a01d40044001800a016c006800705ca003c136800309ee01d40008be51a6606a41468be7182e2d4c30186970bf6184c0f9817d02fe04dc04281e109b607a42fc8323004e0a0c5c88737049a095c01b85570322) (q (ReplayFast.packedGroup 1 0x2a344184003800601d4002805b00020bac18a4009800e000c03a800500b60004175831508d220da003c003000213dc002805b08aa1a8c2c880750add) (ReplayFast.packedGroup 0 0x310012001c002805b0002000c238846f1052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18075 : (runProg 6 (evenMask 217) (s18075,get4 s18075 0) p18075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h48 h64 h74 h77 h78 h91 h96 h100 h106 h112 h120 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u128 := (R (R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124) u126 126)
  have good : Claims4 f s18075 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5388 u90 90) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1093,(R (R Z7487 u64 64) u128 128),Z1093,Z1093⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3579⟩,⟨⟨(R u78 Z274 78),(R (R (R Z5689 u48 48) u112 112) u120 120),(R u78 Z274 78),(R u78 Z274 78)⟩,Z1358,Z2444,Z3858⟩,⟨⟨(R u4 Z560 4),(R (R Z6565 u64 64) u128 128),(R u4 Z560 4),(R u4 Z560 4)⟩,Z1595,(R u53 Z2761 53),(R (R Z4487 u48 48) u112 112)⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z7037 u74 74) u77 77),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,(R u117 Z1911 117),Z3237,(R (R (R Z5095 u48 48) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5429 u91 91) u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1134,Z7633,Z1134,Z1134⟩,Z2222,Z3641⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5734 u48 48) u112 112) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,(R (R (R Z1444 u90 90) u91 91) u124 124),Z2639,Z3881⟩,⟨⟨(R Z623 u14 14),(R (R Z6828 u64 64) u128 128),(R Z623 u14 14),(R Z623 u14 14)⟩,(R u32 Z1623 32),(R u117 Z2845 117),(R (R (R Z4652 u48 48) u112 112) u114 114)⟩,⟨⟨Z917,(R Z7176 u77 77),Z917,Z917⟩,Z1964,Z3359,(R Z5189 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R (R Z5490 u48 48) u91 91) u112 112) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1176,(R (R Z7731 u64 64) u128 128),Z1176,Z1176⟩,Z2320,Z3733⟩,⟨⟨(R u68 Z378 68),(R (R (R Z5820 u48 48) u112 112) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,Z1500,Z2684,Z4236⟩,⟨⟨Z711,(R (R Z6916 u64 64) u128 128),Z711,Z711⟩,(R (R Z1761 u100 100) u114 114),(R u57 Z2927 57),Z4904⟩,⟨⟨(R u4 Z982 4),(R (R Z7289 u64 64) u128 128),(R u4 Z982 4),(R u4 Z982 4)⟩,Z1998,Z3424,(R Z5264 u120 120)⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),(R Z5564 u126 126),(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z7814 u64 64) u128 128),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,Z2413,Z3787⟩,⟨⟨Z515,(R (R (R Z5849 u48 48) u112 112) u120 120),Z515,Z515⟩,(R u32 Z1557 32),(R u53 Z2735 53),(R (R (R Z4342 u48 48) u91 91) u112 112)⟩,⟨⟨Z738,Z6976,Z738,Z738⟩,(R u4 Z1831 4),(R (R Z3075 u58 58) u64 64),(R (R Z5037 u48 48) u112 112)⟩,⟨⟨Z1023,(R (R (R Z7394 u64 64) u77 77) u128 128),Z1023,Z1023⟩,Z2026,Z3495,(R (R Z5319 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R (R Z5399 u48 48) u90 90) u112 112) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1110,(R (R Z7556 u64 64) u128 128),Z1110,Z1110⟩,(R u57 Z2102 57),Z3594⟩,⟨⟨Z302,(R (R Z5695 u114 114) u124 124),Z302,Z302⟩,Z1365,(R Z2448 u112 112),Z3862⟩,⟨⟨(R u4 Z566 4),Z6719,(R u4 Z566 4),(R u4 Z566 4)⟩,(R (R Z1602 u91 91) u96 96),(R u53 Z2807 53),(R (R Z4525 u48 48) u112 112)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z7081 u64 64) u74 74) u128 128),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1919,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z5144 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5457 u48 48) u91 91) u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1151,(R (R Z7659 u64 64) u128 128),Z1151,Z1151⟩,(R (R Z2239 u105 105) u123 123),Z3651⟩,⟨⟨(R u4 Z347 4),Z5746,(R u4 Z347 4),(R u4 Z347 4)⟩,Z1449,(R (R Z2661 u113 113) u123 123),Z3886⟩,⟨⟨(R u78 Z698 78),(R (R Z6862 u64 64) u128 128),(R u78 Z698 78),(R u78 Z698 78)⟩,(R (R u32 Z1632 32) u64 64),Z2871,(R (R (R Z4660 u48 48) u112 112) u120 120)⟩,⟨⟨Z938,Z7194,Z938,Z938⟩,Z1971,Z3382,(R (R (R Z5201 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5501 u91 91) u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1180,(R (R Z7753 u64 64) u128 128),Z1180,Z1180⟩,(R (R Z2345 u77 77) u125 125),Z3741⟩,⟨⟨(R u1 Z392 1),(R (R Z5835 u124 124) u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1505,(R (R (R Z2717 u100 100) u120 120) u124 124),(R Z4265 u90 90)⟩,⟨⟨Z715,(R (R (R Z6931 u64 64) u77 77) u128 128),Z715,Z715⟩,Z1787,(R u57 Z3001 57),(R (R (R Z4945 u48 48) u90 90) u112 112)⟩,⟨⟨(R u4 Z989 4),(R Z7295 u77 77),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2004,Z3441,(R (R Z5285 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z5569 u48 48) u112 112) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1239 57),(R (R Z7832 u64 64) u128 128),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2417,Z3803⟩,⟨⟨Z532,(R (R Z5855 u114 114) u126 126),Z532,Z532⟩,(R u32 Z1562 32),(R u117 Z2741 117),(R (R Z4358 u91 91) u124 124)⟩,⟨⟨Z748,(R (R Z7000 u64 64) u128 128),Z748,Z748⟩,(R u4 Z1837 4),(R u57 (R u53 Z3122 53) 57),(R (R Z5041 u48 48) u112 112)⟩,⟨⟨(R u53 Z1041 53),Z7428,(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z2030,Z3506,(R (R Z5326 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5407 u90 90) u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1119,(R (R Z7587 u64 64) u128 128),Z1119,Z1119⟩,(R u106 (R (R Z2184 u74 74) u105 105) 106),Z3614⟩,⟨⟨Z327,(R (R Z5718 u48 48) u112 112),Z327,Z327⟩,(R u32 Z1399 32),(R u57 (R u53 Z2518 53) 57),Z3873⟩,⟨⟨(R u68 Z589 68),(R (R (R Z6747 u64 64) u74 74) u128 128),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u32 Z1608 32),(R u53 Z2817 53),(R (R Z4594 u48 48) u112 112)⟩,⟨⟨Z864,(R (R (R Z7127 u64 64) u74 74) u128 128),Z864,Z864⟩,Z1939,Z3331,(R Z5168 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z5474 u48 48) u91 91) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1163,(R (R Z7681 u64 64) u128 128),Z1163,Z1163⟩,(R (R Z2264 u42 42) u48 48),Z3684⟩,⟨⟨(R u68 Z361 68),(R (R Z5789 u48 48) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1471,Z2667,(R Z4108 u120 120)⟩,⟨⟨(R u78 (R (R Z703 u74 74) u77 77) 78),(R (R Z6882 u64 64) u128 128),(R u78 (R (R Z703 u74 74) u77 77) 78),(R u78 (R (R Z703 u74 74) u77 77) 78)⟩,(R u65 Z1692 65),(R Z2881 u64 64),(R (R (R Z4668 u48 48) u112 112) u126 126)⟩,⟨⟨Z956,(R (R Z7226 u64 64) u128 128),Z956,Z956⟩,Z1975,Z3390,(R Z5214 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5508 u91 91) u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 Z1191 32),(R (R Z7767 u64 64) u128 128),(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2356,Z3754⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R (R (R Z5840 u48 48) u112 112) u114 114) u124 124),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,(R u32 Z1515 32),(R u53 Z2723 53),(R (R (R Z4287 u48 48) u90 90) u112 112)⟩,⟨⟨Z719,Z6943,Z719,Z719⟩,(R Z1813 u100 100),(R u57 Z3011 57),(R Z4975 u120 120)⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z7342 u64 64) u77 77) u128 128),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2010,Z3469,(R (R (R Z5294 u48 48) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5586 u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1300,(R (R Z7847 u64 64) u128 128),Z1300,Z1300⟩,Z2421,Z3827⟩,⟨⟨(R Z544 u91 91),(R (R Z5864 u120 120) u126 126),(R Z544 u91 91),(R Z544 u91 91)⟩,Z1566,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z4394 u48 48) u112 112)⟩,⟨⟨(R Z752 u77 77),(R (R Z7021 u64 64) u128 128),(R Z752 u77 77),(R Z752 u77 77)⟩,(R u53 Z1879 53),(R (R Z3181 u58 58) u64 64),Z5061⟩,⟨⟨(R u117 Z1058 117),(R (R Z7443 u64 64) u128 128),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2040,Z3538,(R Z5352 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5416 u90 90) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1126,(R (R Z7622 u64 64) u128 128),Z1126,Z1126⟩,Z2196,Z3620⟩,⟨⟨Z332,(R Z5730 u126 126),Z332,Z332⟩,(R u32 Z1407 32),(R Z2585 u58 58),Z3877⟩,⟨⟨Z618,Z6787,Z618,Z618⟩,(R u32 Z1614 32),(R u53 Z2821 53),(R (R Z4622 u48 48) u112 112)⟩,⟨⟨Z891,(R (R (R Z7169 u64 64) u74 74) u128 128),Z891,Z891⟩,Z1954,Z3351,(R (R (R Z5176 u48 48) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5483 u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1169,(R (R Z7696 u64 64) u128 128),Z1169,Z1169⟩,Z2295,Z3726⟩,⟨⟨(R u68 Z371 68),(R (R Z5801 u48 48) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,(R (R (R Z1496 u77 77) u89 89) u125 125),Z2673,(R (R Z4164 u48 48) u112 112)⟩,⟨⟨Z707,Z6902,Z707,Z707⟩,(R Z1734 u42 42),(R u57 Z2920 57),(R Z4696 u120 120)⟩,⟨⟨(R u4 Z973 4),(R (R Z7264 u64 64) u128 128),(R u4 Z973 4),(R u4 Z973 4)⟩,Z1982,Z3417,(R (R Z5228 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5540 u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1202 32),(R (R Z7793 u64 64) u128 128),(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u78 Z2383 78),Z3778⟩,⟨⟨Z499,(R (R (R Z5845 u48 48) u112 112) u126 126),Z499,Z499⟩,Z1553,(R u53 Z2728 53),(R (R Z4302 u90 90) u124 124)⟩,⟨⟨Z723,Z6961,Z723,Z723⟩,(R u4 Z1822 4),(R u57 Z3015 57),(R (R Z5005 u48 48) u112 112)⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z7361 u64 64) u77 77) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2021,Z3488,(R (R Z5308 u120 120) u126 126)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R Z5673 u48 48) u112 112),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1311 u58 58),(R (R Z7852 u64 64) u128 128),(R Z1311 u58 58),(R Z1311 u58 58)⟩,Z2440,Z3833⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5869 u120 120) u124 124) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,Z1571,(R u53 Z2756 53),(R Z4408 u120 120)⟩,⟨⟨(R Z757 u77 77),(R (R Z7033 u64 64) u128 128),(R Z757 u77 77),(R Z757 u77 77)⟩,(R u117 Z1903 117),(R Z3232 u64 64),Z5072⟩,⟨⟨Z1076,Z7474,Z1076,Z1076⟩,(R Z2055 u48 48),Z3566,(R Z5368 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5390 u48 48) u90 90) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1097,(R (R Z7488 u64 64) u128 128),Z1097,Z1097⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3589⟩,⟨⟨Z277,(R (R (R Z5691 u48 48) u112 112) u126 126),Z277,Z277⟩,Z1362,Z2445,Z3859⟩,⟨⟨(R u4 Z561 4),Z6577,(R u4 Z561 4),(R u4 Z561 4)⟩,Z1599,(R u53 Z2762 53),(R (R Z4488 u48 48) u112 112)⟩,⟨⟨(R u78 Z785 78),(R (R (R Z7052 u64 64) u74 74) u128 128),(R u78 Z785 78),(R u78 Z785 78)⟩,(R u117 Z1913 117),Z3257,(R (R Z5108 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5446 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1135,Z7634,Z1135,Z1135⟩,Z2224,Z3642⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5736 u48 48) u112 112) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,(R (R (R Z1445 u91 91) u96 96) u124 124),Z2645,Z3882⟩,⟨⟨(R u78 Z692 78),(R (R Z6838 u64 64) u128 128),(R u78 Z692 78),(R u78 Z692 78)⟩,(R (R u32 Z1628 32) u64 64),(R u117 Z2846 117),(R (R Z4656 u48 48) u112 112)⟩,⟨⟨Z922,(R Z7180 u77 77),Z922,Z922⟩,Z1965,Z3373,(R Z5192 u126 126)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R (R Z5491 u48 48) u91 91) u112 112) u124 124),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1177,(R (R Z7732 u64 64) u128 128),Z1177,Z1177⟩,Z2321,Z3737⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5821 u48 48) u112 112) u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u32 Z1501 32),(R (R (R (R Z2713 u100 100) u114 114) u120 120) u124 124),(R Z4238 u120 120)⟩,⟨⟨Z712,(R Z6917 u77 77),Z712,Z712⟩,Z1765,(R u57 Z2928 57),(R (R Z4914 u48 48) u112 112)⟩,⟨⟨(R u4 Z984 4),Z7290,(R u4 Z984 4),(R u4 Z984 4)⟩,Z1999,Z3425,(R Z5266 u126 126)⟩⟩,⟨⟨⟨Z175,(R (R (R Z5566 u48 48) u112 112) u114 114),Z175,Z175⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z7822 u64 64) u128 128),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,Z2414,Z3789⟩,⟨⟨Z517,(R (R (R (R Z5850 u48 48) u112 112) u124 124) u126 126),Z517,Z517⟩,(R u32 Z1558 32),(R u53 Z2736 53),(R (R (R Z4344 u48 48) u91 91) u112 112)⟩,⟨⟨Z739,(R (R Z6981 u64 64) u128 128),Z739,Z739⟩,(R u4 Z1833 4),(R (R Z3078 u58 58) u64 64),(R (R (R Z5038 u48 48) u112 112) u120 120)⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z7396 u64 64) u77 77) u128 128),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2027,Z3498,(R (R (R (R Z5320 u48 48) u90 90) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R (R Z5400 u48 48) u90 90) u112 112) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1114,(R (R Z7566 u64 64) u128 128),Z1114,Z1114⟩,(R u106 Z2173 106),Z3595⟩,⟨⟨Z303,(R (R Z5696 u114 114) u126 126),Z303,Z303⟩,Z1394,(R Z2449 u112 112),Z3864⟩,⟨⟨(R u68 Z577 68),Z6725,(R u68 Z577 68),(R u68 Z577 68)⟩,(R Z1603 u96 96),(R u53 Z2808 53),(R (R Z4526 u48 48) u112 112)⟩,⟨⟨(R u1 Z823 1),(R Z7087 u74 74),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1924,(R (R Z3261 u125 125) u128 128),(R Z5146 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5462 u91 91) u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1153,(R (R Z7666 u64 64) u128 128),Z1153,Z1153⟩,(R (R Z2241 u105 105) u123 123),Z3675⟩,⟨⟨(R u4 Z351 4),(R (R Z5748 u120 120) u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,Z1450,(R (R Z2663 u113 113) u123 123),(R Z4062 u91 91)⟩,⟨⟨(R u78 (R (R Z699 u74 74) u77 77) 78),(R (R Z6868 u64 64) u128 128),(R u78 (R (R Z699 u74 74) u77 77) 78),(R u78 (R (R Z699 u74 74) u77 77) 78)⟩,Z1659,Z2875,(R (R (R Z4665 u48 48) u112 112) u126 126)⟩,⟨⟨Z940,Z7199,Z940,Z940⟩,Z1972,Z3384,(R Z5203 u90 90)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5505 u91 91) u120 120),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1181,(R (R Z7758 u64 64) u128 128),Z1181,Z1181⟩,(R (R (R Z2346 u77 77) u105 105) u125 125),Z3743⟩,⟨⟨(R u1 Z396 1),(R Z5837 u126 126),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1507,(R (R (R (R Z2718 u100 100) u114 114) u120 120) u124 124),(R Z4267 u90 90)⟩,⟨⟨Z716,Z6934,Z716,Z716⟩,Z1788,(R u57 Z3002 57),(R (R Z4950 u90 90) u126 126)⟩,⟨⟨(R u4 Z990 4),(R Z7299 u77 77),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2007,Z3443,Z5287⟩⟩,⟨⟨⟨(R u1 Z187 1),(R (R (R Z5570 u48 48) u112 112) u126 126),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u57 Z1242 57),(R (R Z7839 u64 64) u128 128),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2418,Z3806⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5858 u114 114) u120 120) u126 126),(R Z540 u91 91),(R Z540 u91 91)⟩,(R u32 Z1563 32),(R u117 Z2744 117),(R (R Z4359 u91 91) u124 124)⟩,⟨⟨Z749,(R (R Z7008 u64 64) u128 128),Z749,Z749⟩,(R u4 Z1838 4),(R u57 (R u53 Z3123 53) 57),(R Z5042 u114 114)⟩,⟨⟨(R u53 Z1043 53),(R (R Z7433 u64 64) u128 128),(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z2033,Z3521,(R (R (R Z5333 u48 48) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5410 u90 90) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1122,(R (R Z7596 u64 64) u128 128),Z1122,Z1122⟩,Z2189,Z3615⟩,⟨⟨Z328,(R (R Z5725 u48 48) u112 112),Z328,Z328⟩,(R u32 Z1401 32),Z2576,Z3874⟩,⟨⟨(R u68 Z590 68),(R Z6767 u77 77),(R u68 Z590 68),(R u68 Z590 68)⟩,(R u32 Z1609 32),(R u53 Z2818 53),(R (R Z4596 u48 48) u112 112)⟩,⟨⟨Z882,(R (R (R Z7136 u64 64) u74 74) u128 128),Z882,Z882⟩,Z1942,Z3337,(R (R (R Z5172 u48 48) u112 112) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5476 u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1164,(R (R Z7684 u64 64) u128 128),Z1164,Z1164⟩,(R (R Z2268 u42 42) u48 48),Z3691⟩,⟨⟨(R u68 Z365 68),(R (R (R Z5798 u48 48) u112 112) u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1472,Z2668,(R Z4110 u124 124)⟩,⟨⟨(R u78 (R Z704 u74 74) 78),(R (R Z6883 u64 64) u128 128),(R u78 (R Z704 u74 74) 78),(R u78 (R Z704 u74 74) 78)⟩,(R u65 Z1698 65),(R Z2883 u64 64),(R (R Z4670 u48 48) u112 112)⟩,⟨⟨(R Z964 u91 91),(R (R Z7237 u64 64) u128 128),(R Z964 u91 91),(R Z964 u91 91)⟩,Z1976,Z3412,(R (R (R Z5215 u48 48) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5525 u48 48) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 Z1193 32),(R (R Z7768 u64 64) u128 128),(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R (R (R Z2374 u14 14) u42 42) u48 48),Z3756⟩,⟨⟨(R Z464 u42 42),(R (R (R Z5842 u48 48) u112 112) u114 114),(R Z464 u42 42),(R Z464 u42 42)⟩,Z1518,(R u53 Z2724 53),(R (R (R Z4288 u48 48) u90 90) u112 112)⟩,⟨⟨Z720,Z6944,Z720,Z720⟩,(R Z1814 u100 100),(R u57 Z3012 57),(R Z4977 u126 126)⟩,⟨⟨(R u68 Z1006 68),(R Z7343 u77 77),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2012,Z3470,(R (R (R Z5295 u48 48) u112 112) u124 124)⟩⟩,⟨⟨⟨(R Z225 u77 77),(R (R Z5656 u48 48) u112 112),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1302,(R (R Z7848 u64 64) u128 128),Z1302,Z1302⟩,(R Z2423 u48 48),Z3828⟩,⟨⟨(R Z545 u91 91),(R Z5865 u120 120),(R Z545 u91 91),(R Z545 u91 91)⟩,Z1567,Z2753,(R (R Z4395 u48 48) u112 112)⟩,⟨⟨(R Z753 u77 77),Z7022,(R Z753 u77 77),(R Z753 u77 77)⟩,(R u53 Z1885 53),(R Z3182 u64 64),Z5065⟩,⟨⟨(R u117 Z1059 117),(R (R Z7452 u64 64) u128 128),(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2042,Z3540,(R (R (R Z5356 u48 48) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5417 u90 90) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1127,(R (R Z7626 u64 64) u128 128),Z1127,Z1127⟩,Z2198,Z3633⟩,⟨⟨Z334,Z5731,Z334,Z334⟩,(R (R (R Z1441 u90 90) u91 91) u96 96),Z2613,Z3878⟩,⟨⟨(R Z620 u14 14),(R (R Z6792 u64 64) u128 128),(R Z620 u14 14),(R Z620 u14 14)⟩,(R u32 Z1617 32),(R u53 Z2822 53),(R (R Z4624 u48 48) u112 112)⟩,⟨⟨(R Z911 u90 90),(R (R (R Z7171 u64 64) u74 74) u128 128),(R Z911 u90 90),(R Z911 u90 90)⟩,Z1961,Z3352,(R (R Z5177 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5485 u91 91) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1172,(R (R Z7704 u64 64) u128 128),Z1172,Z1172⟩,Z2299,Z3727⟩,⟨⟨(R u68 Z372 68),(R Z5809 u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,(R (R Z1497 u77 77) u125 125),Z2677,(R Z4174 u120 120)⟩,⟨⟨Z708,Z6909,Z708,Z708⟩,Z1735,(R u57 Z2921 57),(R Z4700 u124 124)⟩,⟨⟨(R u4 Z976 4),(R (R Z7277 u64 64) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,Z1984,Z3418,(R (R Z5251 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5552 u48 48) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1209,(R (R Z7795 u64 64) u128 128),Z1209,Z1209⟩,(R u106 (R u78 Z2392 78) 106),Z3780⟩,⟨⟨Z505,(R (R Z5846 u48 48) u112 112),Z505,Z505⟩,(R u32 Z1554 32),(R u53 Z2729 53),(R (R Z4303 u90 90) u124 124)⟩,⟨⟨Z725,Z6964,Z725,Z725⟩,(R u4 Z1825 4),Z3072,(R (R Z5022 u48 48) u112 112)⟩,⟨⟨(R u68 Z1013 68),(R Z7380 u77 77),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2023,Z3489,(R Z5309 u120 120)⟩⟩,⟨⟨⟨(R u78 Z262 78),(R (R Z5680 u48 48) u112 112),(R u78 Z262 78),(R u78 Z262 78)⟩,Z1346,Z2441,Z3837⟩,⟨⟨(R u4 Z554 4),(R (R Z5872 u124 124) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1572,(R u53 Z2757 53),Z4419⟩,⟨⟨Z758,Z7034,Z758,Z758⟩,(R u117 Z1905 117),(R Z3233 u64 64),(R Z5074 u90 90)⟩,⟨⟨Z1087,(R (R Z7478 u64 64) u128 128),Z1087,Z1087⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3574,(R (R Z5369 u90 90) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5395 u90 90) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1102,(R (R Z7511 u64 64) u128 128),Z1102,Z1102⟩,(R u57 Z2095 57),Z3591⟩,⟨⟨Z281,(R (R Z5692 u48 48) u112 112),Z281,Z281⟩,Z1363,Z2446,Z3860⟩,⟨⟨(R u4 Z563 4),(R (R Z6669 u64 64) u128 128),(R u4 Z563 4),(R u4 Z563 4)⟩,(R (R Z1600 u91 91) u96 96),(R u117 Z2789 117),(R Z4498 u120 120)⟩,⟨⟨(R u78 Z786 78),(R (R Z7053 u74 74) u77 77),(R u78 Z786 78),(R u78 Z786 78)⟩,(R u117 Z1914 117),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z5113 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5447 u48 48) u91 91) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1137,(R (R Z7642 u64 64) u128 128),Z1137,Z1137⟩,Z2233,Z3644⟩,⟨⟨(R u4 Z345 4),(R (R Z5737 u48 48) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,(R (R (R Z1446 u90 90) u96 96) u124 124),Z2649,Z3883⟩,⟨⟨(R u78 Z693 78),(R (R Z6847 u64 64) u128 128),(R u78 Z693 78),(R u78 Z693 78)⟩,(R (R u32 Z1629 32) u64 64),(R u117 Z2847 117),(R (R (R Z4658 u48 48) u112 112) u120 120)⟩,⟨⟨Z928,(R Z7181 u77 77),Z928,Z928⟩,Z1966,Z3375,(R Z5196 u90 90)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R (R (R Z5492 u48 48) u91 91) u112 112) u126 126),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1178,(R (R Z7740 u64 64) u128 128),Z1178,Z1178⟩,(R (R Z2342 u105 105) u125 125),Z3738⟩,⟨⟨Z387,(R (R Z5822 u48 48) u112 112),Z387,Z387⟩,(R u32 Z1502 32),(R (R (R Z2715 u100 100) u114 114) u120 120),(R Z4240 u120 120)⟩,⟨⟨Z713,(R Z6920 u77 77),Z713,Z713⟩,Z1770,(R (R u57 Z2929 57) u58 58),(R (R Z4930 u48 48) u112 112)⟩,⟨⟨(R u4 Z986 4),(R (R Z7291 u64 64) u128 128),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2000,Z3427,Z5267⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5567 u48 48) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z7826 u64 64) u128 128),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,Z2415,Z3792⟩,⟨⟨Z518,(R (R (R Z5851 u48 48) u112 112) u124 124),Z518,Z518⟩,(R u32 Z1559 32),(R u117 Z2737 117),(R (R Z4354 u91 91) u120 120)⟩,⟨⟨Z740,Z6982,Z740,Z740⟩,(R u4 Z1834 4),(R u57 (R u53 Z3110 53) 57),(R (R (R Z5039 u48 48) u112 112) u124 124)⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z7397 u64 64) u77 77) u128 128),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2028,Z3501,(R (R Z5322 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z5401 u48 48) u90 90) u112 112) u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1116,Z7568,Z1116,Z1116⟩,(R u122 (R u106 Z2174 106) 122),Z3596⟩,⟨⟨Z304,(R Z5697 u114 114),Z304,Z304⟩,(R u32 Z1395 32),(R Z2451 u112 112),Z3866⟩,⟨⟨(R u68 Z580 68),(R (R Z6730 u64 64) u128 128),(R u68 Z580 68),(R u68 Z580 68)⟩,(R (R Z1604 u91 91) u96 96),(R u53 Z2809 53),(R (R Z4527 u48 48) u112 112)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z7106 u64 64) u74 74) u128 128),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1935,(R (R Z3263 u123 123) u125 125),(R (R Z5158 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5463 u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1158,(R (R Z7672 u64 64) u128 128),Z1158,Z1158⟩,Z2242,Z3680⟩,⟨⟨(R u4 Z352 4),(R (R Z5750 u124 124) u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,Z1469,(R (R Z2665 u113 113) u123 123),Z4066⟩,⟨⟨(R u78 (R (R Z700 u74 74) u77 77) 78),(R (R Z6873 u64 64) u128 128),(R u78 (R (R Z700 u74 74) u77 77) 78),(R u78 (R (R Z700 u74 74) u77 77) 78)⟩,(R u1 Z1663 1),Z2878,(R (R (R Z4666 u48 48) u112 112) u126 126)⟩,⟨⟨Z943,Z7200,Z943,Z943⟩,Z1973,Z3385,(R (R Z5206 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z5506 u91 91) u124 124) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1182,(R (R Z7762 u64 64) u128 128),Z1182,Z1182⟩,(R (R (R Z2347 u77 77) u105 105) u125 125),Z3745⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5838 u48 48) u112 112) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u32 Z1511 32),(R u53 Z2721 53),(R (R (R Z4285 u48 48) u90 90) u112 112)⟩,⟨⟨Z717,Z6938,Z717,Z717⟩,Z1790,(R u57 Z3003 57),(R (R (R Z4959 u48 48) u91 91) u112 112)⟩,⟨⟨(R u68 Z999 68),(R Z7304 u77 77),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2008,Z3445,(R Z5288 u120 120)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5571 u48 48) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1248 57),(R (R Z7841 u64 64) u128 128),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2419,Z3823⟩,⟨⟨Z541,(R (R Z5859 u114 114) u120 120),Z541,Z541⟩,Z1564,(R u117 Z2745 117),(R (R Z4362 u91 91) u126 126)⟩,⟨⟨Z750,(R (R Z7015 u64 64) u128 128),Z750,Z750⟩,Z1871,(R (R Z3179 u58 58) u64 64),(R (R Z5044 u114 114) u124 124)⟩,⟨⟨Z1044,Z7434,Z1044,Z1044⟩,Z2034,Z3531,(R (R Z5338 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5414 u90 90) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1123,(R (R Z7604 u64 64) u128 128),Z1123,Z1123⟩,Z2191,Z3616⟩,⟨⟨Z329,(R Z5726 u114 114),Z329,Z329⟩,Z1403,(R Z2581 u58 58),Z3875⟩,⟨⟨(R u68 Z592 68),(R (R (R Z6778 u64 64) u77 77) u128 128),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u32 Z1611 32),(R u53 Z2819 53),(R Z4608 u120 120)⟩,⟨⟨Z885,(R (R (R Z7157 u64 64) u74 74) u128 128),Z885,Z885⟩,Z1945,Z3339,(R (R (R Z5174 u48 48) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5479 u91 91) u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1165,(R (R Z7686 u64 64) u128 128),Z1165,Z1165⟩,(R u106 Z2272 106),Z3692⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5799 u48 48) u112 112) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1473,Z2671,Z4124⟩,⟨⟨Z705,(R (R Z6885 u74 74) u77 77),Z705,Z705⟩,(R (R Z1706 u105 105) u113 113),(R Z2884 u64 64),(R (R Z4672 u48 48) u112 112)⟩,⟨⟨(R Z967 u91 91),(R (R Z7247 u64 64) u128 128),(R Z967 u91 91),(R Z967 u91 91)⟩,Z1977,Z3413,(R (R Z5220 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5530 u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 Z1197 32),(R (R Z7781 u64 64) u128 128),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u106 Z2379 106),Z3757⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R (R Z5843 u48 48) u112 112) u120 120),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,(R u78 Z1534 78),(R u53 Z2725 53),(R (R Z4291 u90 90) u114 114)⟩,⟨⟨Z721,(R (R Z6945 u64 64) u128 128),Z721,Z721⟩,(R Z1815 u100 100),(R u57 Z3013 57),(R (R Z4995 u48 48) u112 112)⟩,⟨⟨(R u68 Z1008 68),(R Z7344 u77 77),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2013,Z3471,(R (R (R Z5296 u48 48) u112 112) u126 126)⟩⟩,⟨⟨⟨Z228,(R Z5660 u124 124),Z228,Z228⟩,⟨Z1305,(R (R Z7850 u64 64) u128 128),Z1305,Z1305⟩,Z2438,Z3829⟩,⟨⟨Z546,(R (R Z5866 u124 124) u126 126),Z546,Z546⟩,Z1568,(R u53 Z2754 53),(R (R Z4396 u48 48) u112 112)⟩,⟨⟨(R Z754 u77 77),(R (R Z7026 u64 64) u128 128),(R Z754 u77 77),(R Z754 u77 77)⟩,(R u53 Z1888 53),(R Z3183 u58 58),(R (R Z5066 u48 48) u112 112)⟩,⟨⟨(R u117 Z1064 117),(R (R Z7460 u64 64) u128 128),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2046,Z3543,(R (R (R Z5366 u48 48) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5423 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1128,(R (R Z7631 u64 64) u128 128),Z1128,Z1128⟩,Z2207,Z3635⟩,⟨⟨(R u4 Z335 4),(R (R (R Z5732 u48 48) u112 112) u114 114),(R u4 Z335 4),(R u4 Z335 4)⟩,(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),Z2623,Z3879⟩,⟨⟨(R Z621 u14 14),(R (R Z6805 u64 64) u128 128),(R Z621 u14 14),(R Z621 u14 14)⟩,(R u32 Z1618 32),(R u117 Z2843 117),(R Z4640 u124 124)⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R (R Z7172 u64 64) u74 74) u128 128),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,Z1962,Z3353,(R Z5185 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5486 u91 91) u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1174,(R (R Z7722 u64 64) u128 128),Z1174,Z1174⟩,Z2316,Z3729⟩,⟨⟨(R u68 Z373 68),(R Z5816 u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,(R (R (R Z1498 u77 77) u89 89) u125 125),Z2678,(R (R Z4226 u48 48) u112 112)⟩,⟨⟨Z709,Z6914,Z709,Z709⟩,(R Z1736 u42 42),(R u57 Z2922 57),(R (R Z4714 u120 120) u126 126)⟩,⟨⟨(R u4 Z978 4),Z7278,(R u4 Z978 4),(R u4 Z978 4)⟩,Z1986,Z3420,(R Z5254 u120 120)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5557 u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1211,(R (R Z7796 u64 64) u128 128),Z1211,Z1211⟩,Z2401,Z3784⟩,⟨⟨Z512,(R (R (R (R Z5847 u48 48) u112 112) u120 120) u124 124),Z512,Z512⟩,(R u32 Z1555 32),(R u53 Z2731 53),(R (R Z4306 u90 90) u126 126)⟩,⟨⟨Z736,(R (R Z6970 u64 64) u128 128),Z736,Z736⟩,(R u4 Z1827 4),(R (R Z3073 u58 58) u64 64),(R (R Z5029 u48 48) u112 112)⟩,⟨⟨(R u68 Z1015 68),(R Z7383 u77 77),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2024,Z3491,(R Z5312 u126 126)⟩⟩,⟨⟨⟨(R u78 Z263 78),(R Z5685 u126 126),(R u78 Z263 78),(R u78 Z263 78)⟩,Z1347,Z2442,Z3841⟩,⟨⟨(R u4 Z555 4),Z6077,(R u4 Z555 4),(R u4 Z555 4)⟩,Z1593,(R u53 Z2758 53),Z4484⟩,⟨⟨(R u32 Z764 32),(R (R Z7035 u64 64) u128 128),(R u32 Z764 32),(R u32 Z764 32)⟩,(R u117 Z1907 117),(R Z3234 u64 64),(R (R (R Z5081 u48 48) u90 90) u112 112)⟩,⟨⟨Z1088,(R (R Z7485 u64 64) u128 128),Z1088,Z1088⟩,(R (R Z2078 u100 100) u112 112),Z3575,(R (R Z5370 u90 90) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R (R Z5397 u48 48) u90 90) u112 112) u114 114),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1104,(R (R Z7530 u64 64) u128 128),Z1104,Z1104⟩,(R u57 Z2100 57),Z3593⟩,⟨⟨Z296,(R Z5693 u114 114),Z296,Z296⟩,Z1364,Z2447,Z3861⟩,⟨⟨(R u4 Z564 4),Z6716,(R u4 Z564 4),(R u4 Z564 4)⟩,(R (R Z1601 u91 91) u96 96),Z2806,(R Z4504 u124 124)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R (R (R Z7067 u64 64) u74 74) u77 77) u128 128),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,(R u117 Z1917 117),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z5131 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5456 u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1146,(R (R Z7651 u64 64) u128 128),Z1146,Z1146⟩,(R (R Z2238 u105 105) u123 123),Z3647⟩,⟨⟨(R u4 Z346 4),(R Z5745 u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,Z1447,(R (R Z2660 u113 113) u123 123),Z3884⟩,⟨⟨(R u78 Z694 78),(R (R Z6855 u64 64) u128 128),(R u78 Z694 78),(R u78 Z694 78)⟩,(R (R u32 Z1630 32) u64 64),(R u117 Z2848 117),(R (R (R Z4659 u48 48) u112 112) u120 120)⟩,⟨⟨Z935,(R (R (R Z7187 u64 64) u77 77) u128 128),Z935,Z935⟩,Z1968,Z3376,(R Z5197 u90 90)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z5493 u48 48) u91 91) u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1179,(R (R Z7747 u64 64) u128 128),Z1179,Z1179⟩,(R (R (R Z2344 u77 77) u105 105) u125 125),Z3739⟩,⟨⟨(R u1 Z389 1),(R Z5827 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u32 Z1504 32),(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R Z4254 u90 90) u91 91)⟩,⟨⟨Z714,(R Z6924 u77 77),Z714,Z714⟩,Z1782,(R u57 Z3000 57),(R Z4938 u90 90)⟩,⟨⟨(R u4 Z987 4),(R (R Z7292 u64 64) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2001,Z3430,Z5277⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z5568 u48 48) u112 112) u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z7831 u64 64) u128 128),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,Z2416,Z3801⟩,⟨⟨Z526,(R (R (R Z5852 u48 48) u112 112) u126 126),Z526,Z526⟩,(R u32 Z1560 32),(R u117 Z2740 117),(R (R Z4356 u91 91) u120 120)⟩,⟨⟨Z741,(R (R Z6991 u64 64) u128 128),Z741,Z741⟩,(R u4 Z1836 4),(R u57 (R u53 Z3116 53) 57),(R (R (R Z5040 u48 48) u112 112) u126 126)⟩,⟨⟨(R u53 Z1038 53),(R (R Z7422 u64 64) u128 128),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2029,Z3503,(R (R (R Z5325 u90 90) u91 91) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5402 u48 48) u90 90) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1117,(R (R Z7577 u64 64) u128 128),Z1117,Z1117⟩,(R u122 (R u106 Z2176 106) 122),Z3613⟩,⟨⟨Z307,(R Z5699 u124 124),Z307,Z307⟩,Z1398,(R u57 (R u53 Z2512 53) 57),Z3868⟩,⟨⟨(R u68 Z581 68),(R Z6734 u74 74),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u32 Z1607 32),(R u53 Z2810 53),(R (R Z4528 u48 48) u112 112)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z7117 u64 64) u74 74) u128 128),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1937,Z3323,(R Z5163 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5473 u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1160,(R (R Z7677 u64 64) u128 128),Z1160,Z1160⟩,Z2252,Z3683⟩,⟨⟨(R u4 Z353 4),(R Z5752 u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,Z1470,Z2666,(R (R Z4094 u48 48) u112 112)⟩,⟨⟨(R u78 (R (R Z701 u74 74) u77 77) 78),(R (R Z6880 u64 64) u128 128),(R u78 (R (R Z701 u74 74) u77 77) 78),(R u78 (R (R Z701 u74 74) u77 77) 78)⟩,(R u65 Z1689 65),(R Z2880 u64 64),(R (R (R Z4667 u48 48) u112 112) u126 126)⟩,⟨⟨Z950,(R (R Z7201 u64 64) u128 128),Z950,Z950⟩,Z1974,Z3386,(R Z5207 u90 90)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5507 u91 91) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 Z1184 32),(R (R Z7765 u64 64) u128 128),(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2348,Z3750⟩,⟨⟨(R u1 Z405 1),(R (R (R (R Z5839 u48 48) u112 112) u114 114) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,(R u32 Z1513 32),(R u53 Z2722 53),(R (R (R Z4286 u48 48) u90 90) u112 112)⟩,⟨⟨Z718,Z6940,Z718,Z718⟩,Z1808,(R u57 Z3010 57),(R (R Z4972 u48 48) u112 112)⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z7306 u64 64) u77 77) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2009,Z3446,(R (R Z5293 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5583 u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1290,(R (R Z7842 u64 64) u128 128),Z1290,Z1290⟩,Z2420,Z3826⟩,⟨⟨(R Z543 u91 91),(R (R (R Z5860 u114 114) u124 124) u126 126),(R Z543 u91 91),(R Z543 u91 91)⟩,Z1565,(R u117 Z2751 117),(R (R Z4393 u48 48) u112 112)⟩,⟨⟨Z751,Z7016,Z751,Z751⟩,(R u53 Z1874 53),(R (R Z3180 u58 58) u64 64),(R Z5048 u124 124)⟩,⟨⟨(R u117 Z1053 117),Z7435,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2036,Z3536,(R Z5339 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5415 u90 90) u124 124) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1125,(R (R Z7617 u64 64) u128 128),Z1125,Z1125⟩,Z2193,Z3619⟩,⟨⟨Z330,(R Z5729 u124 124),Z330,Z330⟩,Z1404,(R Z2582 u58 58),Z3876⟩,⟨⟨Z615,Z6781,Z615,Z615⟩,(R u32 Z1612 32),(R u53 Z2820 53),Z4617⟩,⟨⟨Z887,(R (R (R Z7162 u64 64) u74 74) u128 128),Z887,Z887⟩,Z1948,Z3341,(R (R (R Z5175 u48 48) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z5481 u48 48) u91 91) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1167,(R (R Z7687 u64 64) u128 128),Z1167,Z1167⟩,(R (R (R Z2293 u100 100) u112 112) u124 124),Z3725⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5800 u48 48) u112 112) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,Z1475,Z2672,Z4148⟩,⟨⟨Z706,(R (R (R Z6900 u64 64) u74 74) u128 128),Z706,Z706⟩,Z1712,(R Z2885 u64 64),(R (R Z4678 u114 114) u120 120)⟩,⟨⟨Z970,(R (R Z7256 u64 64) u128 128),Z970,Z970⟩,Z1981,Z3415,(R Z5221 u91 91)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5535 u48 48) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 Z1200 32),(R (R Z7786 u64 64) u128 128),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u106 (R u78 Z2381 78) 106),Z3776⟩,⟨⟨Z493,(R (R (R Z5844 u48 48) u112 112) u124 124),Z493,Z493⟩,(R (R (R Z1548 u90 90) u96 96) u126 126),(R u53 Z2726 53),(R (R Z4298 u90 90) u120 120)⟩,⟨⟨Z722,(R (R Z6958 u64 64) u128 128),Z722,Z722⟩,(R Z1816 u100 100),(R u57 Z3014 57),(R Z5000 u126 126)⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z7352 u64 64) u77 77) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2018,Z3472,(R (R Z5297 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z5661 u126 126),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1310 u58 58),(R (R Z7851 u64 64) u128 128),(R Z1310 u58 58),(R Z1310 u58 58)⟩,Z2439,Z3830⟩,⟨⟨(R u4 Z548 4),(R Z5868 u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,Z1569,(R u53 Z2755 53),(R Z4406 u120 120)⟩,⟨⟨(R Z755 u77 77),(R (R Z7030 u64 64) u128 128),(R Z755 u77 77),(R Z755 u77 77)⟩,(R u117 Z1900 117),Z3211,(R Z5071 u126 126)⟩,⟨⟨(R u117 Z1067 117),(R (R Z7473 u64 64) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2052 u48 48),Z3563,(R (R Z5367 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5424 u48 48) u91 91) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,(R (R Z7632 u64 64) u128 128),Z1129,Z1129⟩,Z2220,Z3637⟩,⟨⟨(R u4 Z339 4),(R (R Z5733 u48 48) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),Z2634,Z3880⟩,⟨⟨(R Z622 u14 14),Z6823,(R Z622 u14 14),(R Z622 u14 14)⟩,(R u32 Z1620 32),(R u117 Z2844 117),(R (R (R Z4650 u48 48) u112 112) u114 114)⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R Z7173 u77 77),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,Z1963,Z3355,(R (R Z5188 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R (R Z5488 u48 48) u91 91) u112 112) u114 114),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1175,(R (R Z7729 u64 64) u128 128),Z1175,Z1175⟩,Z2319,Z3732⟩,⟨⟨(R u68 Z377 68),(R (R (R Z5819 u48 48) u112 112) u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,(R (R (R Z1499 u77 77) u89 89) u125 125),Z2683,(R (R Z4228 u48 48) u112 112)⟩,⟨⟨Z710,Z6915,Z710,Z710⟩,(R u106 Z1743 106),(R u57 Z2926 57),(R (R Z4722 u124 124) u126 126)⟩,⟨⟨(R u4 Z980 4),(R (R Z7282 u64 64) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,Z1995,Z3422,(R (R Z5261 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5559 u48 48) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1229 u96 96),(R (R Z7807 u64 64) u128 128),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2412,Z3786⟩,⟨⟨Z514,(R (R (R (R Z5848 u48 48) u112 112) u120 120) u126 126),Z514,Z514⟩,(R u32 Z1556 32),(R u53 Z2732 53),(R Z4311 u90 90)⟩,⟨⟨Z737,Z6972,Z737,Z737⟩,(R u4 Z1828 4),(R (R Z3074 u58 58) u64 64),(R (R (R Z5036 u48 48) u112 112) u114 114)⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z7387 u64 64) u77 77) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2025,Z3493,(R (R Z5316 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u78 Z269 78),(R (R (R Z5687 u48 48) u112 112) u114 114),(R u78 Z269 78),(R u78 Z269 78)⟩,Z1349,Z2443,Z3854⟩,⟨⟨(R u4 Z557 4),(R (R Z6529 u64 64) u128 128),(R u4 Z557 4),(R u4 Z557 4)⟩,Z1594,(R u53 Z2760 53),(R (R Z4485 u48 48) u112 112)⟩,⟨⟨(R u32 Z766 32),(R (R Z7036 u64 64) u128 128),(R u32 Z766 32),(R u32 Z766 32)⟩,(R u117 Z1909 117),(R Z3235 u64 64),(R (R Z5086 u90 90) u126 126)⟩,⟨⟨Z1090,Z7486,Z1090,Z1090⟩,(R (R Z2079 u100 100) u120 120),Z3577,(R (R Z5371 u90 90) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18075 ok18075)
