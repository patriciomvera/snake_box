import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s13645 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14496235580) (lf 90119) (lf 90119)) (lf 1062946280693858444) (lf 66527500755045) (lf 17047175303)) (node (lf 5033271307) (lf 1614019) (lf 1085498367919390896) (lf 131956697071716)) (node (lf 83573018345606) (lf 1728659) (lf 139105000128748) (lf 5460875833932270125068)) (node (lf 15100813457) (lf 1126021967331868874) (lf 3391845) (lf 87970996813846))) (node (node (node (lf 1335443) (lf 122059750096976) (lf 1335443) (lf 1335443)) (lf 12148170915) (lf 8855486620552901755048) (lf 1135032459349426276)) (node (lf 1187981) (lf 5973286981) (lf 1859795) (lf 1144034166481567830)) (node (lf 10805780631) (lf 134154915709076) (lf 3260685) (lf 6493929531958414721038)) (node (lf 6641602578041397330052) (lf 1144037465621479638) (lf 3375481) (lf 108861986488346))) (node (node (lf 1171591) (lf 1098977826827436180) (lf 2056395) (lf 125355869110316)) (node (lf 5436088337) (lf 1794251) (lf 8121147495) (lf 1022418280415428628)) (node (lf 981886983751221386) (lf 9076798002144061571270) (lf 3211577) (lf 9529950222)) (node (lf 7046832169) (lf 123710025179345) (lf 11543814188) (lf 90166127984676))) (node (node (lf 1384583) (lf 1126002723126591642) (lf 16980484269) (lf 1026922981702271028)) (node (lf 10134659219) (lf 53331750412305) (lf 136904835801273) (lf 11811971120)) (node (lf 6375612439) (lf 136904298930391) (lf 3342673) (lf 7969786154746709934100)) (node (lf 12550758563) (lf 107598678076773038304280644) (lf 16107233392) (lf 108863462883376)))) (node (node (node (node (lf 286731) (lf 108864805060676) (lf 286731) (lf 286731)) (lf 401423) (lf 66528037642313) (lf 17046757454)) (node (lf 11476787339) (lf 56630687948871) (lf 2023669) (lf 136355548954736)) (node (lf 117657878806662) (lf 14698569923) (lf 140204511707358) (lf 81373255860236)) (node (lf 2617548835) (lf 68725987057755) (lf 3457383) (lf 10066821142))) (node (node (node (lf 106501) (lf 122060286967896) (lf 106501) (lf 106501)) (lf 837768498751226002) (lf 893003) (lf 139653278654564)) (node (lf 79174434898054) (lf 13490512069) (lf 8389599349) (lf 1144046262049177700)) (node (lf 12416393365) (lf 48934106488855) (lf 3227925) (lf 82472901722126)) (node (lf 92370185240710) (lf 139653010940118) (lf 3506553) (lf 8191147090228696973344))) (node (node (lf 139271) (lf 1405154423310975000) (lf 1941613) (lf 138550008840236)) (node (lf 11879456911) (lf 114362766885004) (lf 16712130791) (lf 1130500273559961622)) (node (lf 10805747853) (lf 9076798002144061472918) (lf 3350935) (lf 118756785979406)) (node (lf 12416524455) (lf 123709958062240) (lf 12080685108) (lf 127554355527716))) (node (node (lf 1384581) (lf 12349472928) (lf 925807) (lf 14631256154)) (node (lf 14161207443) (lf 16174948553) (lf 1121531562716496056) (lf 124806918275128)) (node (lf 221207) (lf 15101272265) (lf 3211609) (lf 9932603412)) (node (lf 26941055082509) (lf 9003074083391570215076) (lf 2080903) (lf 122057602613296)))) (node (node (node (node (lf 1138821) (lf 999907975236386886) (lf 1138821) (lf 1138821)) (lf 62125695672337) (lf 136905372803301) (lf 1026940568519524357)) (node (lf 1155085) (lf 8486466154191170060422) (lf 2007219) (lf 17047715964)) (node (lf 5972893719) (lf 14564237461) (lf 3514795) (lf 114358605185036)) (node (lf 55528894341157) (lf 53332690001999) (lf 3457387) (lf 8560289131788860375062))) (node (node (node (lf 1155205) (lf 127558247841886) (lf 1155205) (lf 1155205)) (lf 33538930286613) (lf 1941707) (lf 139654889250940)) (node (lf 1140973581) (lf 14027399365) (lf 16712114405) (lf 1144050660229972070)) (node (lf 14564139161) (lf 119311441748119) (lf 3211543) (lf 8191075022739054264334)) (node (lf 1384489) (lf 53332690018337) (lf 3391869) (lf 114359947362336))) (node (node (lf 335889) (lf 12416622745) (lf 8389500973) (lf 139650460385324)) (node (lf 14026940557) (lf 129756332327052) (lf 16577781975) (lf 15235055652)) (node (lf 10335977612) (lf 12691792317210438467608) (lf 3227973) (lf 122055320911886)) (node (lf 15637749925) (lf 827491) (lf 638981) (lf 8560118003799113007142))) (node (node (lf 1646737) (lf 12349472928) (lf 17114734831) (lf 16644522104)) (node (lf 1243022085866012676) (lf 132506252353737) (lf 2072827) (lf 16845930564)) (node (lf 778267) (lf 16711884953) (lf 3359067) (lf 127553281785876)) (node (lf 97318390292645) (lf 108203214782563847118798886) (lf 123157785665632) (lf 114361557975096)))) (node (node (node (node (lf 1204359) (lf 118761215164496) (lf 1204359) (lf 1204359)) (lf 16174686377) (lf 136905372803273) (lf 139653010202720)) (node (lf 1206988890464952324) (lf 5436416071) (lf 2023603) (lf 139654889685116)) (node (lf 3825475609) (lf 118761350267028) (lf 3260681) (lf 7674512145478718750734)) (node (lf 125905692565667) (lf 6376054863) (lf 3441009) (lf 8191075029336124031002))) (node (node (lf 122887) (lf 101716973625493) (lf 1958091) (lf 11543363628)) (node (lf 2214731789) (lf 15638077641) (lf 2072821) (lf 1130525561790906382)) (node (lf 14698111123) (lf 118211661586583) (lf 3227941) (lf 91268994875406)) (node (lf 7046766631) (lf 53332287299617) (lf 3506557) (lf 122056528871456))) (node (node (lf 79791760605869320014184452) (lf 1116994424494424216) (lf 16980484325) (lf 123157382692916)) (node (lf 1204243) (lf 100949364644900102929432590) (lf 13872496543863466164280) (lf 15235072038)) (node (lf 270363) (lf 14564384969) (lf 3457359) (lf 82473304375316)) (node (lf 368683) (lf 1859779) (lf 15033491552) (lf 127554489745446))) (node (node (lf 7379454317793767374980) (lf 8338874188302428700867) (lf 13577312605488510992432) (lf 131955757547606)) (node (lf 1253525) (lf 6107619411) (lf 14020088513050675347548) (lf 15235481688)) (node (lf 1297089471455625232) (lf 104576584825608357357961290) (lf 3408225) (lf 6493974572352735019030)) (node (lf 1062946280693907620) (lf 9076870068535266394278) (lf 131953878687856) (lf 127555697705016))))) (node (node (node (node (node (lf 155655) (lf 753724) (lf 155655) (lf 155655)) (lf 3288686631) (lf 66528037642343) (lf 117656804573262)) (node (lf 1812062219) (lf 15369543875) (lf 974965) (lf 17047519332)) (node (lf 963853893275631750) (lf 14698602707) (lf 1148555360443678942) (lf 78074720927756)) (node (lf 1843361) (lf 1126021967331803290) (lf 3359079) (lf 8191147084731138834454))) (node (node (node (lf 1597587) (lf 127557308317776) (lf 1597587) (lf 1597587)) (lf 12148170899) (lf 9150634525732254580904) (lf 1135032459483644004)) (node (lf 11611021453) (lf 7047028805) (lf 1859763) (lf 1144037465016500310)) (node (lf 12416393367) (lf 1761367) (lf 3293453) (lf 7305586271203111387150)) (node (lf 8412490009117514285188) (lf 123160269373654) (lf 3408249) (lf 114359544709146))) (node (node (lf 1237127) (lf 1098979476296204436) (lf 2056363) (lf 126455380754476)) (node (lf 5436219409) (lf 1663115) (lf 8121147479) (lf 124804502355988)) (node (lf 10805797013) (lf 8191327264458147414166) (lf 3277113) (lf 107761669537806)) (node (lf 7046897705) (lf 123710025179297) (lf 102266125213740) (lf 11006345252))) (node (node (lf 1646727) (lf 68723570810925) (lf 1941677) (lf 139650460450868)) (node (lf 10403094675) (lf 12396644407632502259728) (lf 1121531563521933528) (lf 15235153968)) (node (lf 270351) (lf 123709622509721) (lf 3424599) (lf 792714904452071444)) (node (lf 12550758539) (lf 128108474179749) (lf 16643981317) (lf 114361021104176)))) (node (node (node (node (lf 548875) (lf 127556503011396) (lf 548875) (lf 548875)) (lf 319503) (lf 66528037642281) (lf 1026938369496236037)) (node (lf 13624270987) (lf 118210990497987) (lf 2056437) (lf 138554572243056)) (node (lf 1677910037) (lf 14698569875) (lf 1148555360443678942) (lf 82472767504396)) (node (lf 11208532131) (lf 1826911) (lf 3506535) (lf 107762206408726))) (node (node (node (lf 172037) (lf 127557845188696) (lf 172037) (lf 172037)) (lf 1482805) (lf 109412288176133264657432618) (lf 139653412872294)) (node (lf 9664848006) (lf 14027399367) (lf 8389566565) (lf 1144050660095754340)) (node (lf 14563877013) (lf 52232641372183) (lf 3277077) (lf 5903651735997144842254)) (node (lf 1035920284480454790) (lf 1843297) (lf 3187075) (lf 96767761055776))) (node (node (lf 204807) (lf 11511308765289616048152) (lf 8389533805) (lf 17047060524)) (node (lf 14026940559) (lf 1062963874826322060) (lf 16712130775) (lf 15235022880)) (node (lf 87971266199692) (lf 9076798001593970114710) (lf 3547567) (lf 999877188910809102)) (node (lf 15637749927) (lf 123709957996704) (lf 12080701492) (lf 6789194543922755797030))) (node (node (lf 1646725) (lf 1507504) (lf 7449927759) (lf 15033909344)) (node (lf 10182836929063844724740) (lf 16175079633) (lf 1121530463204868280) (lf 16845832248)) (node (lf 6375563287) (lf 16711950553) (lf 3227993) (lf 114359142055956)) (node (lf 33538393350157) (lf 1892455) (lf 12483354702) (lf 127555160834096)))) (node (node (node (node (lf 1204357) (lf 122059079008326) (lf 1204357) (lf 1204357)) (lf 11879686313) (lf 132506789388489) (lf 1117012562409111557)) (node (lf 9887652990688889487364) (lf 1035945575462789254) (lf 2056439) (lf 1135030263882940512)) (node (lf 2214797333) (lf 16443449493) (lf 3383707) (lf 9395994636)) (node (lf 88253503491431971867082756) (lf 6510338127) (lf 3285391) (lf 122055857782806))) (node (node (lf 1220741) (lf 31339638464533) (lf 1941675) (lf 139654889267324)) (node (lf 2214731791) (lf 14564270277) (lf 2040053) (lf 1130485979371716622)) (node (lf 7969822190145161576596) (lf 122610110881991) (lf 3211553) (lf 8560009904213916385294)) (node (lf 2751782949) (lf 53332555800657) (lf 3416479) (lf 118757993938976))) (node (node (lf 598033) (lf 16711622837) (lf 16175177957) (lf 1144052855360946220)) (node (lf 11879587985) (lf 44535523106831) (lf 2039929) (lf 16845668388)) (node (lf 10738630796) (lf 12691900403601495359512) (lf 3260741) (lf 127552879132686)) (node (lf 12416589993) (lf 843875) (lf 1105998) (lf 11140562982))) (node (node (lf 1384601) (lf 4765294659) (lf 17114718439) (lf 16912957564)) (node (lf 1243022086067363844) (lf 132506252353681) (lf 2089211) (lf 15235334214)) (node (lf 188431) (lf 136904298930377) (lf 3391835) (lf 5903651740395191353366)) (node (lf 97318390243469) (lf 131407277777063) (lf 125356808904804) (lf 118759604551736)))) (node (node (node (node (lf 1335431) (lf 999913472794525776) (lf 1335431) (lf 1335431)) (lf 16174686353) (lf 136905372803241) (lf 139653010219104)) (node (lf 9731940491) (lf 5973286983) (lf 2056419) (lf 139652338729038)) (node (lf 5972959257) (lf 134154915823764) (lf 3326217) (lf 81373390077966)) (node (lf 125906229436579) (lf 140202833862875) (lf 3482023) (lf 87971265249306))) (node (node (lf 188423) (lf 828761849185206420) (lf 1958059) (lf 117659287601196)) (node (lf 3288473613) (lf 15638143177) (lf 2007269) (lf 15234875406)) (node (lf 12550627467) (lf 122609976533143) (lf 3260709) (lf 8191147080333092323342)) (node (lf 3825541157) (lf 12986944728738600517712) (lf 3539325) (lf 127554087092256))) (node (node (lf 1106053) (lf 137451504287914) (lf 1941733) (lf 131953475846196)) (node (lf 1543675923) (lf 100949364644899552838074382) (lf 136905775456473) (lf 16845684774)) (node (lf 6375612443) (lf 16711885015) (lf 3490127) (lf 7674566191972782178324)) (node (lf 11611234467) (lf 1859747) (lf 15301910628) (lf 8560118009296671146032))) (node (node (lf 1006739467) (lf 1613893) (lf 132506789224625) (lf 131956025983066)) (node (lf 12147957909) (lf 1761491) (lf 14020088513050675347516) (lf 16846143582)) (node (lf 1319065) (lf 104576584825608357357895706) (lf 3440993) (lf 720658407778156566)) (node (lf 8707655931444491223180) (lf 9076870067985174806694) (lf 136351925198968) (lf 13153894460))))) (node (node (node (node (node (lf 548871) (lf 14898937916) (lf 548871) (lf 548871)) (lf 401447) (lf 66528037642341) (lf 125351037091845)) (node (lf 9597722763) (lf 1646789) (lf 958547) (lf 131956831289446)) (node (lf 963853893275631750) (lf 14430134467) (lf 140204511772910) (lf 6493920523659648335884)) (node (lf 15100813465) (lf 1126020317460381850) (lf 3408231) (lf 96767089967126))) (node (node (node (lf 1597603) (lf 1044953867785830488) (lf 1597603) (lf 1597603)) (lf 12550824099) (lf 9150666052579047833768) (lf 139653278367749)) (node (lf 1417357) (lf 5973352521) (lf 1728691) (lf 1144037465284935770)) (node (lf 14563877015) (lf 48934106587207) (lf 3326221) (lf 8191029986742780477454)) (node (lf 8412526037914533249156) (lf 1144037465621479638) (lf 3424633) (lf 122056126218266))) (node (node (lf 1368199) (lf 1515577) (lf 1663147) (lf 131952938975276)) (node (lf 9731956877) (lf 14027366541) (lf 7986798679) (lf 16845537300)) (node (lf 10805797005) (lf 9076798002144061571222) (lf 3309881) (lf 108861181181966)) (node (lf 11342766245) (lf 123710025113761) (lf 139649520541740) (lf 114360215797796))) (node (node (lf 1187973) (lf 173726931255340) (lf 7584211047) (lf 1144052855897817140)) (node (lf 10403111059) (lf 12396716473473078722576) (lf 1121531563521933496) (lf 11812167728)) (node (lf 6375612431) (lf 136903762043081) (lf 3473751) (lf 96766955749396)) (node (lf 1417261) (lf 9003074085041039229124) (lf 2080773) (lf 118759067680816)))) (node (node (node (node (lf 286739) (lf 114362497499206) (lf 286739) (lf 286739)) (lf 1450033) (lf 108807751456828358694338600) (lf 1117010363385823237)) (node (lf 11476885643) (lf 963880284776317062) (lf 2007267) (lf 17047617648)) (node (lf 2214797335) (lf 14564352197) (lf 3162371) (lf 96766418878476)) (node (lf 11476967587) (lf 53332690034775) (lf 3260777) (lf 108861718052886))) (node (node (node (lf 303109) (lf 14898937948) (lf 303109) (lf 303109)) (lf 33538930286643) (lf 1958125) (lf 139654620708871)) (node (lf 9597698182) (lf 14564270279) (lf 8389566517) (lf 1144052859119042660)) (node (lf 12416458905) (lf 103367511432038939215151174) (lf 3293461) (lf 84671925010446)) (node (lf 1035920284480454790) (lf 53332690051161) (lf 3219847) (lf 10737909792))) (node (node (lf 335879) (lf 11511308765289616048152) (lf 7584194605) (lf 1008908582655885356)) (node (lf 10805715085) (lf 129756332376204) (lf 17114783975) (lf 1022418281489170468)) (node (lf 10738679956) (lf 1777753) (lf 3178821) (lf 9530212366)) (node (lf 11879653541) (lf 1013431976446263456) (lf 1026919677798285319) (lf 8560081975002093977638))) (node (node (lf 1253521) (lf 1507488) (lf 909415) (lf 15436562534)) (node (lf 1243006692703223812) (lf 15101206673) (lf 1024123) (lf 1859644)) (node (lf 221199) (lf 15101272217) (lf 3277145) (lf 9932865556)) (node (lf 33538124849165) (lf 57731273252903) (lf 117660227526742) (lf 12348522552)))) (node (node (node (node (lf 1335429) (lf 127556637229126) (lf 1335429) (lf 1335429)) (lf 11879686289) (lf 132506789388457) (lf 139652607549530)) (node (lf 1206973497100812292) (lf 1646665) (lf 2023651) (lf 139653010636896)) (node (lf 3825410069) (lf 16443285653) (lf 3211529) (lf 127552744914956)) (node (lf 88255274378863047984037892) (lf 52232909938767) (lf 3375473) (lf 127553416003606))) (node (node (lf 1351813) (lf 33538661720085) (lf 1958115) (lf 98967589650476)) (node (lf 3288473615) (lf 15638012101) (lf 16712114357) (lf 1130494775464869902)) (node (lf 1269787) (lf 122610110881943) (lf 3244321) (lf 87970459942926)) (node (lf 3288670247) (lf 53332555800609) (lf 3441021) (lf 10738171936))) (node (node (lf 598041) (lf 16711622825) (lf 1974509) (lf 12483723316)) (node (lf 14027071633) (lf 52232104501263) (lf 66527500640313) (lf 1130512369261789222)) (node (lf 2214813719) (lf 12691900407449987383320) (lf 3342661) (lf 6493929535256949604372)) (node (lf 15637815465) (lf 1876195) (lf 14362001413) (lf 108862791794726))) (node (node (lf 1646745) (lf 13356277955) (lf 1974385) (lf 2080954)) (node (lf 12147925139) (lf 1080987069898621072) (lf 2056411) (lf 16845946950)) (node (lf 6375530511) (lf 136904298930329) (lf 3440987) (lf 693636810013884438)) (node (lf 130304007577765) (lf 128108608413863) (lf 125356808921188) (lf 12348784696)))) (node (node (node (node (lf 1204363) (lf 1044949469739319376) (lf 1204363) (lf 1204363)) (lf 1080961228892078224) (lf 9150666052579048063176) (lf 1117018059967332357)) (node (lf 1155211) (lf 7047028807) (lf 2056403) (lf 139652607197262)) (node (lf 5973155865) (lf 1098997070428668052) (lf 3195149) (lf 5682272792713718054926)) (node (lf 99517413531813) (lf 140202833862871) (lf 3424627) (lf 96767358402586))) (node (node (lf 319495) (lf 1098979476296319140) (lf 1859787) (lf 119858310889516)) (node (lf 5435957261) (lf 6107553867) (lf 16443547829) (lf 16845488142)) (node (lf 14698111115) (lf 135804653068439) (lf 3309861) (lf 96766553096206)) (node (lf 7046766629) (lf 12986944728738600517664) (lf 3383707) (lf 91270471270436))) (node (node (lf 1187975) (lf 137451504287898) (lf 15906676909) (lf 17047126068)) (node (lf 1812111379) (lf 1712209) (lf 136905775325369) (lf 1130512369932877872)) (node (lf 2214780943) (lf 14564384921) (lf 3244369) (lf 7305703368091958116372)) (node (lf 12550774955) (lf 1876069) (lf 15435874309) (lf 11811651632))) (node (node (lf 1812045835) (lf 1459205866317692932) (lf 1085498367919587536) (lf 131956428636256)) (node (lf 1482901) (lf 1794259) (lf 139105000128748) (lf 15571116136)) (node (lf 15100813465) (lf 104576584825607806998102042) (lf 3490145) (lf 8191075027137100775446)) (node (lf 1062946280693907596) (lf 1908841) (lf 138550948454524) (lf 13288128572))))) (node (node (node (node (node (lf 155659) (lf 15570108476) (lf 155659) (lf 155659)) (lf 3288653839) (lf 62129454227529) (lf 136347495546885)) (node (lf 10403045515) (lf 1876165) (lf 111830139851395718072385586) (lf 17047535718)) (node (lf 117657945956486) (lf 14430134419) (lf 140204511772894) (lf 7674512144379207122956)) (node (lf 15100813457) (lf 9224371956382669815962) (lf 3424615) (lf 101165136543766))) (node (node (node (lf 7158066364012550996100) (lf 14496268376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12550824083) (lf 9150666052578913616040) (lf 139653278638180)) (node (lf 647183) (lf 7047159881) (lf 9224480056518695862450) (lf 1144040764490956900)) (node (lf 10805780629) (lf 52232775720983) (lf 3195157) (lf 8559964868217642598414)) (node (lf 8412526040113757855876) (lf 139653010940122) (lf 3449251) (lf 127553684439066))) (node (node (lf 1630343) (lf 66524279119913) (lf 9224444023323630321834) (lf 136350985551916)) (node (lf 10805715087) (lf 129756332376260) (lf 17114800375) (lf 1130494776001740822)) (node (lf 10403094669) (lf 9076770979996205891734) (lf 3309885) (lf 114358739402766)) (node (lf 11879653543) (lf 123709622460577) (lf 139649520558124) (lf 11006607396))) (node (node (lf 1253509) (lf 12416589985) (lf 7584211023) (lf 14362820694)) (node (lf 12013723795) (lf 15101206729) (lf 1121531563521802424) (lf 16845766704)) (node (lf 1812127759) (lf 136903762043033) (lf 3490135) (lf 101165002326036)) (node (lf 33538393350181) (lf 9003074085041039229092) (lf 2080901) (lf 11811913776)))) (node (node (node (node (lf 77978150488493595035746308) (lf 118760544075846) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 7583703085) (lf 136905372803303) (lf 139652339130454)) (node (lf 13624369291) (lf 1035937878814244998) (lf 2007251) (lf 17047683192)) (node (lf 3825410071) (lf 16443449541) (lf 3416479) (lf 9395732492)) (node (lf 12013854883) (lf 53332690034767) (lf 3359083) (lf 114359276273686))) (node (node (node (lf 565253) (lf 15570108508) (lf 565253) (lf 565253)) (lf 33538930286629) (lf 1941731) (lf 139654620831864)) (node (lf 1187857) (lf 15638012103) (lf 16980582645) (lf 1144046262183395430)) (node (lf 14563942553) (lf 103367511432038389123694614) (lf 3326229) (lf 6493974567954688507918)) (node (lf 126455112851590) (lf 53332690051105) (lf 3375485) (lf 108862389141536))) (node (node (lf 598023) (lf 12416622761) (lf 8389501029) (lf 1026922981165400108)) (node (lf 11879456909) (lf 129755929673868) (lf 17114783959) (lf 124805576097828)) (node (lf 10738679948) (lf 66526963769431) (lf 3195205) (lf 8560289127390813863950)) (node (lf 12416524453) (lf 123709555343520) (lf 1116991671687872519) (lf 96768163708966))) (node (node (lf 1384593) (lf 1441952) (lf 16175194343) (lf 16107651184)) (node (lf 10182836929063844724740) (lf 16174948497) (lf 1007707) (lf 2056252)) (node (lf 6375563279) (lf 16711885001) (lf 3342681) (lf 122055723565076)) (node (lf 90673421238059478307651620) (lf 108203214782563847118798918) (lf 119859250782298) (lf 108863999754296)))) (node (node (node (node (lf 1138823) (lf 8560262142076933308496) (lf 1138823) (lf 1138823)) (lf 16174686381) (lf 136904835899593) (lf 139652607565914)) (node (lf 1206988890263601156) (lf 4899528773) (lf 2023635) (lf 139653279072356)) (node (lf 5972893717) (lf 134154915823812) (lf 3227913) (lf 6493920524759159963662)) (node (lf 99517413499043) (lf 6376087631) (lf 3408241) (lf 720660606801412122))) (node (node (lf 1613957) (lf 101716973740197) (lf 2056431) (lf 12483657772)) (node (lf 5435957263) (lf 14564335817) (lf 16980549861) (lf 1130512367651176462)) (node (lf 12550627475) (lf 119311441649815) (lf 3277089) (lf 90169483231246)) (node (lf 3825541159) (lf 53332555735073) (lf 3473789) (lf 8560289137286418513952))) (node (node (lf 598057) (lf 16711622809) (lf 16175177901) (lf 119858847760436)) (node (lf 14027202705) (lf 100949364644900102929465358) (lf 13872496543863466164312) (lf 1130525563401519142)) (node (lf 2214813711) (lf 15101272279) (lf 3440975) (lf 7674521155976508391444)) (node (lf 15637881001) (lf 1892579) (lf 14630469637) (lf 114360350015526))) (node (node (lf 1646761) (lf 14161600707) (lf 62129454063665) (lf 16107044942)) (node (lf 1220755) (lf 1728595) (lf 2056379) (lf 15235416144)) (node (lf 1318945) (lf 9150593986187843141784) (lf 3318163) (lf 84672461881366)) (node (lf 792728653582860428) (lf 135805189808295) (lf 126456320548966) (lf 122058139484216)))) (node (node (node (node (lf 1597579) (lf 13959397456) (lf 1597579) (lf 1597579)) (lf 12550840499) (lf 9150666052579048063144) (lf 1117018059967332359)) (node (lf 11610988683) (lf 5436416069) (lf 2056371) (lf 139653009899598)) (node (lf 10268893333) (lf 134154513055892) (lf 3244301) (lf 5903633721598635327502)) (node (lf 125906229502117) (lf 140202699612375) (lf 3252619) (lf 10335256602))) (node (node (lf 581639) (lf 1098979476296319124) (lf 1859755) (lf 123156845821996)) (node (lf 3288604689) (lf 1663171) (lf 2007221) (lf 1022407285298987028)) (node (lf 14698373275) (lf 135804116066455) (lf 3522861) (lf 101164599672846)) (node (lf 3825606697) (lf 12986944728738600452128) (lf 1105925) (lf 96768029491236))) (node (node (lf 1253511) (lf 137451504222362) (lf 2072813) (lf 1008908583192756276)) (node (lf 1812127763) (lf 62128917192783) (lf 136905641107641) (lf 1130525564072607792)) (node (lf 270359) (lf 123709622509769) (lf 3260753) (lf 7674638249566820237332)) (node (lf 11611234443) (lf 57731139018789) (lf 16107217008) (lf 107763951239216))) (node (node (lf 2885787659) (lf 11953940559313576148996) (lf 1085498367919587504) (lf 17047486560)) (node (lf 10256777027746147745798) (lf 1728707) (lf 16980590828) (lf 16846225512)) (node (lf 1319057) (lf 122610245066907) (lf 3514795) (lf 8560009908611962896406)) (node (lf 1062944631225090188) (lf 62129454243941) (lf 17047175301) (lf 13959299132))))))
set_option maxRecDepth 524288 in
private def p13645 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16b42a7400f8b56003a02cc51b00b113e628a805887b313b427c437b89de0dea1bec4ef06f90de6277837883f70f640fd46218086218a21bc4f3086d0f9e27983e68bff010443844c988aa13222bec4f30af9140e2798502838f13cc43641ab838e06aa0e2c1c510b90fce02383f28b1f010c2c744f789ee215a2fbc1c510a506b602281ac8523011c148428f808e0a3a146c04705190a4e02382928a0f13cc283450589e61412284c4f30a11142e279850a835f01140d741a3806a068a1c1c4f507050e1e27a8386870313d41c0438589ea0e122f9c4f510f509e61ec8278815b010405643fb87ae0fea082c043020904260218108820f010c08340ab808202aa054c041015104060218100834300d40d041a7806a069a0d2c0350349097627b825c89f713b427d43e987aa0fa20d4c03503510f9622983e48bb70a2433b45c18cf21a1414986770b760a2403787e1035e08143ea45bb8cf21a14149867701561676053850d85121d12007c50d001d152e26384b309c903ae02c80eb0a4e145229fc7d908ee1f5a275c7ad0ffe0ee440044e989960d1424784e68883132c259835b09cd103e274848909d5081e0f783ce83f70ab4159827883df0dcc2fb41d9824a048c27341a980c2006c0d2406989660dbc27140158882005410384370bfd016e21c82ce802b103c01b83e5006a00c40fd85db0b921704227819103b2098c29f81ef00b601a400a81a9006a08143de453f89da14fc2a585bb09f50fe61eb83f883f7085c0ee81fa899300c401b82eb05a1103e0198035096a21121fcc40f09920fe22acc59b0ab1145e10b820089270644367448b8b3a0162237c0590b3a02621fcc46f07f111061038631086f131c1f3c4710a090f961ea84b108220f92103c207006200dc22082ce8723167c28b805886eb048c03c4207840e0f9c21b84810be613d427984930916086c18c884909ce0d9c1ba83908bef0dd403c43e789e617a2103c3e70be60bbc249848b040e139c23d85f71091146628c80588c0715a4293c5ad0a4d167624d85148ad715ac2cf82d58a6a05e2103c2ef08f6106c310837507820d842ce87bb0086010416a86030d92081c35946038082188c35b86030d71188e16a86230c06081c36f46038656180a311c2070db9180e279860e85ab011402080430d6a1b1c36a86d706560b5430146218c4217de02080450bed188627a84f300f20d9c1c8c3a10df613cc1c88621071a0e3c34d46218d3e0e54351439189ea13cc35284f509e61a841c8869c8bef1b6c35e82070dcd16761ba856585e601e2243c5a70b3a121a28ec59f0ad5127e262832d0aca0fba24dc5ad0a39110e09780d300f10f9e1f385f3086e11fc23e8443006a00dc37f86d307be1bc2221c0d70916124c27281d31106126c21b84f700f2213402383f90bee1bfc36d83ed0de90f9e2f9849b092610dc245849f0886104423f847d07ca13941f381d301ae00dc03c801b03a6094c10b81a0888717cc21b86c50886074c20d847e8be7124c21b848b083211f415b84e288871b1422184f7043617ca221c6c5093e110c21b84f70902188437785f301a207f4129864f0cc117ce2fa85f310911886310862305de01e2362c49f0926122c272841b083210dc27b85f50be6216c03c848101aa09c224fc49f092613dc245888308221bbc12b84e70dd604ac11f86c504621982441c4930916138c09884e48c9f098c327485b8bea17cc18c45198a3203b42c9852a8c53016442d856c8abb15ac2cf855c8a73167c29c443d8c4e18a403c4321826201e218cc21b043201e2185c319091e0c82184c43d070a111c185830903be22060ed802690ff089c11282be90fb13cc26684730a09096e12d85048ac7169c2b1487b85fa0e022adc57f0ab521e606b80788b13166c2c4487785f20e341bc46f385121bca21ec43d09420e1243ac28907dd21ce140802690e30324054486f90b601622a2c5770a890f261ab83c88b23115423e425b8932096a215c5910855140e238850290db133c28145b18512204a287c50f0b6120de23188368ae316f42b8457d88e21422288c5110af9163e072810884bf13dc12f434985fe0c0401343438692125c1a145138a26163c215426189ee0982435c4f710d515ce2d98572857f0b0c15f802690cb118c432486b826e0982434c3d907b6009a2cbc4790b6216cc2cb484f87aa117442745878b4e161a433c43b086e096a2b2c5890b361592432c0a503fd218e092810090c310ec216883690bf15c42de85ae820702b4055801d00da040a42ec0450351216e2c9851887e709d414741ab808a0fcc0d54243806a07140c581a4847708ec248824290b3149c2d6853290af087c12d4855806604a403c48538316068a428c4bf047d213e27b81dd088d212e022884a909b01140e48078909706b401282908f77011c157807889fb1eec23b87b089e30714022818b035912de173807888b313c422c84b709f9212612a825700f1211e15c8078906713dc4194845843e0902421c3d507c9210617e883989ea20e241fc0fd029912e6129823e895f12bc25c483d833e20ee1ea828707d113ee256845104c613ea280c4f10a0120e61608384906f02940fe44b989e212e241ac4f704b520ce0ee825e89ff13c427f441f89e2117c20f44b988be140220fc4b90a01107620e8077083d) (ReplayFast.packedGroup 6 0x168610f825c8b3712ec41e44b9896a12e22c5c44503f9160e09281068b03122424888670a0915fe25f80fd063515d6140831683c3078441a456f843e08fa2b0c1210201156e29384f888bb067c22e83e885b30b0416c4557863e04bc159837688db0d6c1d4444983ba20d21e6c44f09560f62044c08901590e660ee84f6870f03f41854373858217ca1afc4cd08e6142a16cc463014a0b32034c0690d190916160845b050e16b41e082c684070dac27141c784ea0a3209ac0fd044221cc18f40a385f60c5a034c87d05b2091403480a300ea19dc10183990cf21a34181835f038e133c21c813485b319dc33d8685072e0dcc34482d9089219e216cc67b072e01a41b982d90b8209121b9c67b072e091403480a30d0a0dcc2ad86790512204c15581830799091633e846d040701a41014135868a16ac1c3405984fa152402c40698bb601a409a8679048a19dc344838b0d0a112433d839b0d191126144846b098a0f4c2ab82db09dd091603480a3035f0dcc173850c826b188c034c0690d1219f409a8679069e12a434284c107a619dc235855709de135c2b785a0826b19dc34680690d1212a433e838b014601dc03886850bbe133c1cf867b071211240d782450269112617d835900ee01d4038841d0f760ad425d844880d3156c05183a90746131c259836f05fa01a415a83168ab7028c2ef84cb06ca01dc03a807109660bec03487bb056a1122286c183079d112618e8347065f038408040a38d1a0cbc05184488587143c2d140a3865e028c16181c68893160433c442b81ca0df60918100865f028c101c6770856029c03680ab0ea1028e10180a3065e1a1434486230cf211242dd432f8146080c342832f0cf20df434644fb830e21221bec38b073619ec1be8676865f132c1b085c1065e0fc60eb842081471a3410180a307e217fc224c1d708490fc6051867904061a1433b8293051219dc2f085df04ae212408380a70f1a1d1406383ed0f5e05543d040a38cfa080c2ed8677073e19ec267838b048a1a141c480a30d1212a409ac2bd07e20dec33781350a0a10ec12f43f1898215d42aa855709b1028e1cf867b071219dc15e838b0bc2177c42480a30b5e15c41bd813502fe02840a740a384a6196c25683d909f6112432285e10bbe095c4248213014607f40ee866e86fb131c23583d3098a0a2416d84ef07fa0dac197c4b309c50b6e15e82f90b0a162c2b9855b0ac20df416d8167065d0fb604380ac86c7116c1f842038b4a0fb410180730a1a15fc2cd83630d1210942c188308a1b143433b45a587da080c03680730d0a19dc2d28689084a188c33c829305121fbc40a84d5101e04bc09287af0f1a05740aa85b08c470e7434645ff8cf21a2434285bb8cee0a4c1448557102916b617e8287062d0fb61f6820300da17842dd43ed8cfa080c039806d0b361a2421281af88da06bc05585ac835f19dc34281af0156029c39c873f0ea60fb426a874506661d222cdc4cb00e60d9c207859b09cd176e20f868a8b830a1c17d835709760c5a2dec0870bfd16c63a287a10b4f021c054459f898e142a2c4c2c1070115fe33b86850cf20a4c2d8455787fa1004340854b88b6169a101c2030cee0e2c286c397073219ec33c868d038e10e42cf446d872619da16cc6890d0a1a0420e84011061080e16c82030d0a19dc053868d060e1d441ce867905261432183c0cb01550b6616c830704050efe0ab83be860f1a2434282f50cee01bc06580a7035e109439f87390ea61d4426a83ed0e921d14199837685b30c1c16c868c860f0c1c101445f8a220eea183c2f501aa035c13842d984061a1418386770cf2131416e846d014e0a2416c85570b0e0fbc1fe854a840715fc34684cf04060e2c28582c3887219dc1cb859f0cf5080e2bf868d0d0a1694344842b073a19dc10180a70d161624340841d08021d4c05580ad018a0b0c22f82cc8b1315fc346842b073a080c22c868a885719dc0538751015602b4063801d010e1ee408087a502aa1e4a101c5a50d1212a4276868509821a342bf846d07a619f42de8681083a113c2008831073e19dc33d80a707120af43a983d9015616dc0648589040610aa2dec4bb0b4a116c1f8842503a2116c41d45b38e6a057c39445ad8ea2029c33b44e983aa10821bcc2bd06f1084e10a821300f10c1e267839d06c20c1c274828f004604022d5c0e50201169e25d83f1850e210a101c3f104061faa1a0c28709760fa2183c34306820c1c08045a5888215fa2cfc3030701166e25884208aff15fc34285e10b360a4c33b85bb014e03243a2459b8bb619e22c9c34f09ad163606480aa8b071fdc26a88288b030e6433b457f8bc2170228bc40109ad11be014846e861313d4184449f87a6127a277c4c510e9096e279825a88af115c28b43e189de21da081c04302050f461e883e087df0f4c1f74195805a06520c9c02d032509f6017827c84ff00bc13f40978052025a049c029012502560148094813300a404c40ff807603fa077c02b01dd03ce01580f281e300ac07840ed805603b21f8c3d307e115de2d985808adf16f42c145538b26154a29dc5930a7514862c985208acf164c2c6455f8b26157a2a8c59f0aa114a62cf85288ac315fc2b3442b8b3610aa2aac5a70b4915262a485548a9f15242b745478a92158229ec5770a8d146e2bb853c8a2b)) (q (ReplayFast.packedGroup 6 0xb6a1c9c2bb0d710b5e1c982d680af049402b4055854e01521c2c1d3070908ce0d982328c3f044c07645f783ae1a72277c1d10c3d005e09780168033047c00c400d83a200320c9c1b3032512f623584ee85570aac337445d839a196a001c03900050fce25e845c838b062c0e2430985520fca141c0350bed04f615f887f10d504e605283d505820c241678447027204f414188808a07131c281425b83ba096a190c1d3064118b60e681a086630ae423d81d5084d015e198810480a3015c02880990a9209fa314c0cb0b4d187e1f181a489ab037408b80ec852304741c84055823a13541aa4005805e15441c8800504f9002602a80530011023e0ea8290811b023c04684468c07133c1f345cf827604dc4344385839e07da1c1c0710d690c0e1c1838506060ea22e6c2890802127a2dbc10b0cf515b619d81048acf01ec2b34569883a0d0622d83408acf02c404a4539855a01e228dc51f012913c636284f0849b032c05442018a8a09320fbc1f7086608021f5c12f07d51466155828c89e302f404a44dd80fa0252222c0c701511046208845308fd07a6156828c832b14cc0bc401981c2041200bc2b7078e0dda009c013003201e2008c011002e01e2004c05703d200240ca85390a76147c2958093000e03b21fac33507e91036015851887ef01ec04943f5824a17fa1f5c031019a01e21efc0dd0d910d4e04b851b0325003615a800c867f049419a81048673037419bc11701da180c1a8432f81ca1882189c2f508aa0b3a0e3c2a9038d0a4606b8846845f08bc36686e9046a1b02121c0bd013108ce11a8192845f08cc361822f0d7d08ce11882330d9d072e1ea83db03a206920c7c6f90dee0ee4365404f856e1ad417a404b87aa0f5c0318061084100f620c847c804b035c17a40038076000c39440218c520d42001c6bd0d7600fc01e87450e7200841fa83f70096000c27184e5066e1372001c6bb0d7a00f439c803f0e8a00841fb804b01ce000c0e587488007063c1ee8003007a1ce4222873f0d761af401f874500420fdc02580e707ea1d4c1f5804f009a135420685670ada0d4c0128104831f000c01e8739088a1cfc01f874500420fd43a982430e6e063c3a484d50b9e08961178740831f00f439c86bb0d7a00fc3a2802107ee012c07381ca809700fc3a2803d0e7200841fa875307ee000c35e86bb092212cc25d844504861cfc39b82250e920c3c18987430b9a1c6a010c03d0e7200fc3a286bd0d76012c0d68021031e0a4419c85b702090a4601f8745007a1ce402581ad0042072c3a484f10e6e000c25984bb088a1cfc1128753055e108a112c4bb09660f7c26a87430b9e0c54119871a83970494342404b807a1ce42788737007e1d1403b807300961d2419b829101f7008c082404b807a1ce40e4873f03961d4c0398003069a135420785cf04660cbc38d4003807e1d1435d86bd000612fc19f80e7020200f439c86bb0d7a00fc3a284bf00060ce40c7833700e608940d64003807a1ce401f87450006187c09181250b6e1cfc3a483f509aa1d4a001c22b0006012c30f80fb004a1c6c2b4852701dd187e30f84bf007a1ce401f87450d7a1aec31640258096013c09081250e6a1d24012835486a700fc3a2804b009e0c8c19b83530e91187e07e803f0e8a0ab41548075097e0c7417d830102090f7e26a83df0c3d173611983df0b9918b6082802301ce0fdc148433986720cfc2534225807e1d1419d86bb0d7a0cfc0738749007a1ce41fa822506be1d4c31684d506fa1cfa084c0e7021116de03a8073109508961fa83f709c5009601e8739007e1d141dc83b10e8e1d44155866f0676008c012810500e621720f0c22503c116be26385048ae3031c2d34559909201e420d840e869f0be41a744ef87a613ba1dfc12102090d3e1c483d910be0de2161c4c307120d3c1ec82c309ad0b5e16f82bd08ce112c1c483d90b6e16bc2dc85590ae2144416b83bf06f51bc6091810685ab0e4416a44d989b215542cc450b8736142a373c28707c91b7e1fe854a8b37118c2cd4363850e0d8c185831f05760bec1bb40f5844603d411f46dd85fa15fa36dc13f10811b5e143831e8dab04fc181883889bf106c00a807889bb048c26f84dd020a039e07480e7094d0b4606d80ee85930b4421882c88da709242a2852c8d930a5c13980ed0d4209f2222c12303920962166c433088a0b322b5c56b06a11b1e139827c8d8b09f42a4c5490a491ae621286b780e60dda35ac06d06ed1ace06882f48d4b122424b831a8d4710b421c82cc8d431524297469f825e0dda037c07700de0bd234ec4e10849165e22585968d37075c15d84e1084d0c3e186830f094d1a2e0f281a08cf7036c07644db89b6109c21184d105d60dda006c3e3084d002602a80530012003433d4685866e0412340c337038d19f629c851f0131146e28d85228cf7024c33cc62301d919de06e80ec8cdf0cec14640c5810a031405441ff83fa07fc0e681a48b2f165c1ec4661897e03f411f8241039e068a0c9c1890325196e0f981a2859700dc01882ca8157031c055453181de149c298464f84ba097c24c843b0a09188e290852a8bff039408244878982121a2f0c0b90131080e26382028bbf03f442845db87ba09fa2ddc4c70a0d16c622883d8833f067c11d44b5896a094c27345ad887613da2d2c11f0201) (q (ReplayFast.packedGroup 6 0xf54341804b086a10fc251842f091a1404348826108fe120417c81f983a207e411e864b071619720e5c5e70bd2012c24a84a307aa0f6c24682cb09ca139c0e581d50832085c10d8079034604ac11e822f0cb90b2e246842f0a021a441ea804b09460f6c3768261042e086432581a304c608f432e426187ae1a1c1ea868305961a3a0e5c49507aa0f5c246834b09c906b6079803f053a156a0c7c0d9020104a61cf86988097012c37e804b086a10bc0d6812908fe1a32094c1ad031e1a340e9812902620964251843f106a12342178501009610d423e8015056e180418c418f83a604a4098804b086a128c1ea842f07ae12341298487031e11f410d82b706320dec21e41ad87aa10fc25183d7106a127c34b41298096125424684e3035a128c025842f086a11fc10b8219091a125427184a107aa0f6c0e5831d0252198412c41cb809610bc21a847d08fe035c10c84a1091a0ac418d85e910a906b637e818f86ae0f541eb86890cf61aba025c18f062e094c0e583d507ae06b41f8804b087e10bc246850103f2098437683d506f10986035843f094609820c7c1ad062e0f541eb83f10572063c2708267079d06b618b84e1085e12340d682f304ae086c1ca42f3892a12841eb8043008e18ac1a386090de6183a0d6c5e9062e095c0c78435085e1204179848d0729063e33f818f035a0f541eb82b907e211ec10286e2872b140426d41ad87ae0f6c0eb81ad0db1063e18b82530396138421f84a307aa10bc246818f04ce140441a81f90dda0de61bc86d0862f0f5c0eb83d508460e5415d831686f30e7c1bc8664873f19441318662872b0f541eb81d7056a108a18bc4a1091a0c5a1c5c26309250dee31584010c5d09862e7826086f31ab40c8865286af0f5c1ab840507fe1ac21abc3d507ae144c355434d839a068a003c0070c3d0b2e20082ca8697139c15d84e8865b0adc17a42f985721bfa17bc39d0a0d0af6263850a8513106420d807884f70a242f883570bd60d342f6827b0bde0e5415e82f90bf50b7e40d874b05a6204215ec28906d617c2144c3cd051217bc13dc27b06e50a26144838f0bd50a262f58389075609ec1a6828907760b7c2fc860100be018c2818377099e0bec3bf4289857a011c02185790ae60de41f082f70bda1804267834a84f717ac13d84730be20e2c1a6837b07f217f41cf848509060d6c1de85ed07b20eec2bd8563065a0a241e843f988b209ea1cfc37b04f611cc1cf83d988b617c402e8063071217bc16086e7050e0bd4163439f87160d3423985f106f609ec1cf85b90a220eec1dec2df0dce17e21cfc3d90b62112c2e184110bf10dee13d84730be20e2c02f804100c60d342fd837708b217f4254854b07fa0fe426b85a30b5215cc2888601073e17bc15e838906f61d340ab83bc87f313041e8c60107f619b213dc27b079b107c2fe427b8c0217d413d82dd008e01041fd866d079a0d6c2ce85ec879b0fec33684ab08e617c41c5805f00c60d342fd8377098210041cf84d70bde16a41c4845e84f717d423985f100be018c1a6841f0bfa12ac13d85fb06ee0f342da85550c020fec33684c10a2d0f362fa83cd071217bc1cf860084f717d420f85fd099a01141fc866d08da11cc2f8859108aa0ff413d8585097a0d6c2f6427b889e12ac2bb850f07a20f3413d8389058e0b042f7446d88e611b2266c60108e617c42fc82df0bea018403183fb0cda10841ff882288e711cc2f7839b0c01127e1ff866c88e717ac1c5835706d617ec1a685ed05f30be430083fb0cda0a2423585cd093e1b7c2fa43fb88e613341fd41c9839221723bfc043008e0d2a2d2c0e10b4914e602385388e6714741aa472183a6087237fc3d707aa108a37dc1d10345173623585cc8b2311c42c84593827e193a298c4c30b250e0616083a90701131606d810b0a610b6e26282da8df30dac25984e68def12b416b46f58c4616da374c28506151b3e162830a8d9b03143a046cb8ea205743c94411842e20dc21d84108d8b041c08084cb01cd03ae08b80dd01d503a616080e8827b118c0ee8865014a0a1c0cc813d059d090625f82408d5303f42b7c4bf0add107606d840c85970f5420e424589760912074c4c90595015e07480568bef0aec2fb42038966080a09ac491026919ee20086a88b130e6c2c4450d85d6143227ac57307c104e633d84f50271067e07e819e89df062c2774245848a0dca361c2b3063d13fe1b483ce89a30bec1ab857e86130d14268830883eb0bac1e741f183e207d4223446188c213fa09cc86102710b2e22a82ca8d8310b435182cf0d7f0ac417a46bb827e0e8a35cc06d043910761eb841d0df91ad61d185068d4f10ec0fe459588a6210a2a2c0c50295121e01a803304810c163a081650f590a3e1a28343060a0a3a189c4cf073e141a165c06b006e00c4032831305950f4e1e984868a47151429143fb808a011c1fd446588ca1652077c0dd01dd11e62338478859b0294166883685b70a2416d84bc8d3b1edc39981750efd1a16062814e8cf700d401881f681c7050407181528cdf02940a9465b82ca1c822cac40308f115962168439058d144e20186a689bf144c2ca44b78582029423182ce85db0bb425b442783ae109a0ffc46303fd136626c847885e30bc42b244db8832137a1a9c1b306a50d8e25d8362872f0acc26d42db872e) (ReplayFast.packedGroup 6 0x73c03c418f84561c543b880bb100e07ac04c851f0a520b04078818f0f2903ce07384fd051a03f425f822b01e60dec23b876b103e06b41d7880d10420ab4199827686f7208c1db882e81e713f41bd847701e61daa1bdc4fd01e61dc2146c0e701fa08ac2bf830b05f6071c146847709fa1dac40681ad8056070405f811303590a3607380fd04561dc427e80f3051a0edc1dc8824851b20741da8816807300e439140ff81b603fa13bc1c7051a09dc18f434b8f2a05743a9424982ca05743c840e788ea039c06a8249065a0c9e07e80d50d7e0c2a124c18301cf00d407e815301a2039c15b8131073e12942a580a5048219840e7801b00f1039e07e86cf02a500d61c58477006a039c3f84115807e0d2a073c11501aa11d4073832d049215fa079c11301e621641bd40e7806a0e2c23b80e70fe1092625285de81cf13441d584bf01fa012c01a838b022a0f1c1e286eb0ece1a943f987f701ce0a9c3c380db064e0cda0cac1130329080623b820d0e221ffc11e8360822b177c252839e806b0e2c11581c1022a0e2c23b82010bbe129407e84bf063e0eec1ca803501fa0e2c23b82010bbe129425f831f07760e540a9838f038208ac3ac810f0ed21c240f582490a4602621ddc0fd0bbe129425f831f02a20b143b54035816a02ec3808041010e00d21cac145058a1d6a100c119017e0e2c0e0822b072a0eec07982cb0a5a102410043bb88ee177c2528177073e05dc07e815302ba031438c43958716070411581150bbe129407e8177071611dc1ca839f0ead0e562ef84a501fa03d41ca439f81fa12fc0a982c5063d0e5625f862106350e2e1ca838a873703f425f82ed07d615fa1cac0fd038a08ea1c5c7f9041a0e2c115811501fa1dc21c7c12101ea040208ac1150da603ca122c24f04890e3614f827309e10e2e1c5838d038206d43e8438d87161f2c0dc87da871706dc0e181bf0f990636350818c84cb04941ad40ef81de14b429e8264863b05b40ac81690e3d05be141816f02aa056c3924283850605bc1dd42838e561dcc0ba879881271bd40494281822a1032000c29f000107c614080268357033c390418b831606ac02283e305060afc0f842ff851a071c17f831c81cf039c1df416f82ae05ba039c0730d710326064807886eb0dd438380bb0ebd0dd605e80c30e090d863ce87a308ee1e9a1abc2210345028614280a0864b130c2c3855507a60fbc19284d686a7129425c42ed8d860c6a15ec029017621ba147c3d50962129a122c26b039a0192101c5ad0b5d0286050807883b312cc1b581af898e139a0c2c1af030a0764101854b0c4907662ee83fd03b2189430281390c160b44308839b057a10e42f941d98bca105c25885dd009607642dd85d107360ff42ea82d10bad076626384f306c20e7414781d90d8906be0c2861d035e170430641af830a18742ee8607048a152c30983fd05a106160c285e2830f0bf42c4418586d606bc17682eb079e061c0c285bf06ad0bb60d783dd06d60dd420785bf04ab095c12a835305da0f3a1bac3f10df2131c2f24193817606d42458192851308cc11a853b0a560b0200ac01505110d6e00a8538827b005409e42ed802a0bb2178c01505e10c8600a8320811f00540474357802a156209ac01502690d4e00a84fa842700541094207802a081a0f7c01503dd0d3e00a84428633005418c42bf802a0afa1a4c01506910cf600a884c862f00543dd4027802a009a03cc01500f104262508497093a123c0844303802a0adc43c42f78b6605cc0b1878085a7044419482d3062d0b6e1c6834e84ff00fc13f40078172001a148c03f05210b4623582da8583042c1684139899e0bda07ac4bf01e900ce22d8138801710e43604005802a0aec0ea84428003001428f80950002002c019427f81820d5a04fc015050e0c041a482bf013e0b3a035c2fb06b601aa09fc27f05820c0c09f860085bf036c08586c884ff0e9c30d86170c120e3c13f8389083e18ca13fc04700820b7a11fc3350b05048e0918101020e0cf4073423d83d6064a0fec015109106461598680831b09cc14b827e81d30a7c01780c1023213e2035c4b30635019e0f6835280cb12fc11e405b854209f202cc1f703fa06340d24037802a010c1ba4035802a03f425f823f01ea129409a4033805e0a7c02c4015802a12fc0198037073e121a018c42d00b5005600a806500d60e2c1ca4015883e00542e480310716019c1f34031806200d422b85c5083e18c413183bd0c4e064420f8631006a132407486190f820e2430a43cd87820b2200ac45500290b2e01d82ca871700cc018838a872b00c401b8394877b00d401b84bb08a60fa2033c067006600dc0358489092e133c1bb831c82df05bc0b3877c87771cc40b5871e873f129418f439585ea0b22161c4a905850e2e0c181528117022c05640078936149c003809486f702fc0bc43798c4613721abc29910dd0d2e14e886e832b03cc2938194867f0ca41a84317854a0b8c2ae835085f302a4042c085010e0542025c495086a141402542f3824216aa165c10b08390a4614d829084c304842ff422f825607e615b83768397038419f419380fa02ec049412f83da064a025c1cb045e1254246804b09ca139c15d85e907aa1a0c21f84a3085e0f5c28082710d2204bc13081f90841098621a842f0902035426d422f8396)))) (q (q (ReplayFast.packedGroup 6 0x196c3c1413f822604343ac413585460a7440440d5850605bc050c77702c21e92027c0130b3e11d41b581530d46035400540138302004c0a38013009e0c441e6817c809f004c18884c700621412009c04f018a11d400980a110fa0642050c0a1078606041fa82f68143013c23a80a10026045c1c1804f03020fd423a80a5028a0874061404f802611d409a83c1009d04d60098153027e0acc164401386d6004a061c135069601ec23b80c2831f02cc05c8702802706040098629056e0fd423a82f501aa0bda0aec74302ba1e2a009c18f09c209b40c784e106e2131c35a818109e60dfc43e82bb08ea1aec004817f04d60754009418f832e063c26384b309ca11d413780a50355065e0c781528187030c3d8418f898e06040a286a30a0906060c083c3031e1a1400c800c83230aec21281d10ad1063e0c083c30299060642083a282fb08bc064414182821e6c0b48780828305640af8776827f0f0c34f401380f2004c210801b04520a3a09ac4fd0f55039e12480e6826304c442840ef857e07c4077413186ae08ea01cc03b007104b60988258822f01dc35b401183aa0042084c4310b15041621686a681e70ab414940f18ae203140a840ef804e0d2413c4039807e00e2073c74f02c21c9a064c31105910306062800d801a03ba050c2b70d6502160b4879680e31e743d581550f0901ae05e80b10e8d015e06080e6806b1c441fb874680230104064400d863a058c0af871c8013002407e8035001a15fc05284a505f6054c0a882410bbe09840cb826700ae03c2006c475001a0adc038818302fe0bd2006c035001a01c4166817f030605ec07e806b097e099c05286a90bbe03d40a88499094a1394176837700220d3c0a08313027d01c607e866f006901ae0ce824f0475015e0208085069100d60358035018e03f417c403580d611d40c18035064e05fc0c1832c806b01ac07e8035001212fc23a80a1020a15fc17d810901e6015c038410581fa0544004832f01e6015c3b240f380121c32050c17f01fa028410e4071861601c415482fe81e31d94386805780ae147c29485b70f0901c63b0875f0ec60ecc03840a1839a074c11d40578ace1cf201ac06b001a051402b80a101e2099c0c1800901fa1b742bf86a505f600d2078c06b001a015c0508267030603f40a28009097e03c41768359092e0bf401ac1090d6a0e9401a40f180d605ec0668057028a168413d807880d703f40a9805700d503be3cd873502ce1e0202bc06100ae0912035c0fd00d6054a075c15d02c21cea061c74702ba1e3a035c0c500d60024061807b001a028423a81aa81cf02cc3a340c381fa0cbc0a640a181fa08ec2ef82210a96068a035c57f094a0914006806a813b1cbc3bc81750f5101c63b0875f06ea1d5438b82d30eb901ae2bf84a501fa0c2c0a9806b0142006c2a5866080d715fc25282510bbd003607e8475001a01ac03880a502a6054404e84e105760dac1b886a9033e08ec2ef80f503a21294210817f002201e40a083fb0701027607e83530afd01c6038800c812705f40c0807880e303f425f8253097208ec2528221063e0f8c37d400d88ea01c4049800d0b361a6a038c09d01fa002423a825101260aec06184a506020bec120810506ee060c41f8153035601c42d3807a8187024c34d80fd097e1b5a04ec4750019026e1db87e280f71cf43d5815d0f0900d63ce878502d61fa2006c0fd097e177c11d84a50019002604d82530012026c03d82fb013a0aec0988377030601ec04e830d08ea002404d869b07e604c415d84a503ae03f4120815300e200d403c820f0b8d02760048475012501ee004809b08ea15fc34d807b046e0d0203dc47501fa002425f807b063d026e106826a801b003418f407180e2017404d842703360d22049c0fd0afe0c2c252807b801a090202bc223094a027409a4035884a0fec03c4009841a03f411580e700120d8401a805708ee1dac06e80f10a561484100405784561c543b880dd01e214ac290823d100d00d60738009041a0d8401a80f3025a03f411580cd00f611dc0e0876b0ffe00ac06e80f10a5614ec02b878f0216030c07581cf06b62034049811481d71ffc3b584bf048206b43e240c380f611dc07e80e70ed6015c3c7810b007600ac3ff81c1001208341b0822b10320a9c0758093842203ba02bc22b00f611dc07e80e70ed60024106836101ba03c4295853b01e600d402180930186073c02b839a81871ffc3b5824103221f1203dc0f3019a039c004820d06c200d409680fd04561dc406e80f10a5614ec2a9807b022e208c061879503ce073c1ad881505321b1c165880b036a0acc0c741e7900e1dc425f82410f9206b625281e704660bb40c7c33d0a7d045e03d822b01fa039c3b88009041a0d8406e80f10a56154c29d80f3019a00d40218117031e06b40e783eb04ca0acc40a86c7101506b6403877104821f240c8c22103ce08cc0e4853e831f0a6414f88150322202a08bc0e7104501ee11580fd01ce1dc4004820d06c20374078852f0a9e03cc0668035025a15fc18584a50482073c03d818f104620bc41588150f2a0ecc08b82a5067d063e07980938afe0bec18083be80f7011c1548078801300d4079812d01ce03f40a2818f08ee07043b587110ffe02ec0f585ab0f1e0b2c0498295053a101c03d880d00121d1c02387c5018e) (q (ReplayFast.packedGroup 6 0x1c6c160852b0aa61484293802b021a05dc01b873f008e1d1402287390036000c08a875300ba1cdc11b805f09f206d4036806b0e8609cc2ed80450e7206d403680370e7e011c3a2801b00c2068c22e81e50e0600d4003833109c21d22035c3e308ba054a02fc0470e8a017c03086bd052e0a6414d87430e8e1d241f183970321017611580430e52003438d82c10a5614ec015810d008e1d140228739000606cc097827f10de1c0c3a38297058a1d0a006c22b006e1cfc022873904721cdc006802f0e0607b433e812e805f010c0bb802e801b05dc0c78147001900de021872900ba01ac03f80370e35021e14b829b0e860c443a4407f81fa172c035c06b010e1c6a035c0430e5201ac39a814302d21cb2035c04302ee0bda031c1550e5901760218729008e1d14194874900fe08ac03580910e360c4402e82250e6d017602f832300861ca4023874506521d241958751078207e4031805d03520f9417a409180fe021e118874080d7021c29580430e5201ac2db871a80d71d1c0218729008e1d141948749008a1ce40db810f00060c443a1806b0a2a0004074870302921cd203fc0430e52011c3a2832b0ea20ca43a48323008a1ce40db810f00be018c00185bf00fe1d1c14c80870a8614ac0b184d306ee0f0c16087350e36015c18884f90a2a01aa043c0470e8a1d1c14c8045008616fc394832b0ea20ca43a48739036e043c001827f10de1cd41e185d905c2174a03fc0450086172c39480470e8a0cac3a883290e920c8c39c805f078207e426981630a82149c16080fd0e3500de26280be800f06c400381b50e7e01b415c80d7006d001e14d81b70006024439a81130052001c27c4071846a0b02036c06d0f56021c3c2807102d21e72038c06d0f5601fc03687ab00e201b43d585710e7a050c3b2806d0f56021c3c2810b00f501fe043878501be036c03f879c810f0bcc3ce8121020200740bf816d01521cf2040c535048e1cca03fc1430ec901ee33c856680e30514386406d82ee01b4038807b01b21e140b087e90c521f8c0658087015e00ec0d686e50dc21f9c04d82d501c205e4072870d0a6614dc24d855f0bc2025417182e5089a020403f847908ce137a072c1bd03721efc0e287ce81c301b40bb80c500f5036601580290eca051c38640cb854a0a6414f87e50fc21f7c19981c6807303941be803880db01b40bb837d04e101b6072879d02ae1cf4070876501b200740e087e5015201b406587e307720a940838323066d070611f81c0815f02bc05441c1824a1fa40ad85ab0f3906b608681130f0a16943b241ab830613fc109406b8e861d1c14f86c6806b01ac1218034827b07840ee80a5027a07fa0d3c2130261069623d83ce833f0dac286400d80860032099c0f9026506761ce83c883370db41b48318832f1d043d681570f3d064e20182d08113099c17b4015897e132c12984b509ca0d9c00a40398b7a09c200bc0170b4e00e2025c04b0111062e025818a8247012c091408d809602320c8c04b061d0616219843b08f905962c782f6812302440b24163821e058a0bac0290325058e0db824a82bb035c15b8320806f00dc17b408b85fa155c0ba408988e21154044808a82b3086407f4109843610ec219831902ba11f4158859481e703cc0b181590e59034e069821c820b04140fb8109109e0692045c08b088d02160c280850ef501de401880107661ffa03ac07500ee09620c2c15f02b21dd2099c35d026504560dc811481a303443e7820b0e790606244848f068905f61b3836500f105d617e831a80b3118c02c416f8a620b0c2d1842909e9027e231809e82d70b1c218843908f905960c780b10e6902d60df80b50501057620a841300f1020e03e80830e05007e126801f0a3103ce3cd816d0e6903561a48575004d02b61d480ad029a053c00c80c501a902b6079815d00320ea409d80ad007105760a983a9018a163c01c40f381e61a5209fc65f0d26098c326413583e600c2079c0eb01e60e82098c463021220dc16781df03b607c2073c45101cd03ce1d4837281d703ac0794117802a138a07fc2ef05d201e2079c7b5104e0ec441640eb81d61ee41da882881d70eb41d787b281cf113c32040d1840a082439c40cf819e05a40b68728819f1cb40b98776818711d4037403981d600e43654001817a000205fc10b01fd028605e8378813b011c013834904ea0c7a027c4bb0dad00c60e68131034d005e00b879b0f0205ac3dc4017814205540ad87928027004c00b803100320314027814701a9013e0188149002d00c600b8311002600c4284402f828e003200bc58300260d7c00b802f02fa03cc2c6804f02fa11d40ba8013005e005c06783cb022e029410e404f858a03ac0c0803982ca0584394402f8186004c00b80d102fa013c1af847501e603141968039013a064416283ab01ce03ac0ae8135038200bc05f80ea8187004c00b80d102fa0d7c23a83cb0726031406140d182fa005c009835f08ea134c06280f3007205bc15b80d105ea0b141d58185013a09c42fb80e701d604d40e080bf817e04fc16a418181d60574409879305be1dba0b7c017018a05bc0bec0130a0e16ec24484970306155a0bac0130b75013e1c180d10795005e0a98013009e005c351850881cf039c34e40eb8f021ee40ba8734813b03ac04e416f84e2138406140eb81d6) (ReplayFast.packedGroup 6 0x1264252843903f61ad4145834680470834335865508d2008c33884b30009008e256887d0cda112c27684c1080611942cb84d90b320e2411683250cd20c4c3334021842e008200fc41f003d007600e87130f8e07b431a401f8cea007c04786750d22007c00080230cb9007e133801f024e15ba011c2630c9500860048068803f12fc13381e1073213dc10f824500ca034c041834c803b1db411887f48033011c02b840e80070bcc0014005898e06bc00284e4800709741138560800300043c480190ed2036c085801d000615c40a2874100f61c3a00ec0010f121e7c00e81550f5900763cf80010f12059c05587408033000c00e80190ffe00043c48167060e1d0200cc00300021e2400f879f0032031c0b387408033006416e80030292032200cc801054a00043c48111003e1e7c16e8003024e00ec03b80190e1e00a405e84dd0a3e149428e83910a8e06c4172802f06a20d54194840b0ffa0abc403401f8286000a00ec1430f3d00660a480028023078403840038f5a00040af87888003000c3d68001100a0c140ad80390f3d000e00082f3100a05c43cf4001847e000c000870f016202ec3a0858d0fb90006001800100221ff2000c001024203142b68741004602dc051401180221fec000801d0fda007c0a4879f0ed2200408e83de8023000400e87ed003e000c0a4879f0ed2037440080190fba1354297854f02420b143ff8077016e01543a08807056a004200cc7690092014c05a80f10e81000e400800100321c3c0a4801f0f3e1da406e801d0fda047400187fd007e0a6c20681bf037602043ee87c30ff6008409a4003803e1e7c06e8001019a00743f6811d0242031404f8003081a06c40e18317100d006600e87ed1002047400f879f0002048401587fd067615b400c80230ed20aac04d87fe8057007c3cf807d005200743f6880100560a4428d402b803e1e7c03e801d0fda000409081bf038602043ee88070056011c3ff401d803a1d0400f816d0f3d007e1798000803b000400f83bf003a111200fc00104ce01b419a880106761ff414d83230ae21e7c3778123003e0ce43b48149062a1c3c3fd80bb00fa09cc04a854900b500ae1c687fa803f0c1c03b40018f5a000400f80a91001007e1fa801f0396151200fc3f5032d000605986f101421ff405987ad015e1fb408c80b91002027c05f81c7003e031400c87fb0ffe1c3c015804d000102fe05087fd0172200404f87ad016602bc0018019005502e605087fd0166049407d81e8814308fc059801910020a6c3d6803f016602bc378802b8ed200ac40040818fda06ec050402b8f5a00ac08d82d50fda1eb408d817901020652050c0a10f8502ce19a880106761ff43d680af0152200414d87ad02360c8c2b540af817202cc366870e81530ed4401409f854a027c051c2ab0ffd02863f686ef036e06fc0e187d30fba201c27780f50315027e14d82a10ffa09d43fd409b814219da04cc1e30276097a04bc18305d6115423881f501221202049c0e3029d001e23a800680c301840fa401b871212a40b74007800e006a007c007001d0246003819a811f001c09e4015800e0052043c00702b9020e003810880ff001c0ac4079800e05f2038c00701a901be003811680d7001c07f4067800e04c2031c00701dd0186003809280bf001c12a405d800e027a02bc00706050016003800480a3001c1784047800e023a022c0070425010e00382068083001c0f74037800e0c6201ac007057d00ce0038854804f001c013402f800e01e2016c1fd000f01042e980a7000d00961d386d50751006e16c84b705620294037802500660162007c183014a19bc07c80f70262069c17381aa801b0d0c0c082fb0612028a003c741000e1cd400681450086033a006c0070e6a011c3a280450e72010c394801b00c2000c3818029001a050c396808301be00b43a1829704e600bc13e854d0aa2003c28f8189012e1a2c39b402f8e06001c39a800d02861cb404180370e7e011439c822b0472019c39b402d80861ca40038735001a050c3968703006e1cfc0238745008a1ce4001808706221d24088826700da07ac0ba400d8e06001c39a80370e7e011439c80430e52006c030871b021600b439b800d00a206840d481e5006a00ba028c0430e52011439c871b005a1cdc0038735006e1cfc00d806104560b04295852100a2068c0f28099006b02ec01a40518e36010c394822b058214ac0228739005a1cdc01b873f0216001c39a80470e8a000c1f1875303720a7415e803584ce01b2006c00d0e8500b60f6828880430f740c680ec800f011c3a280430e52006c030810d000e008439b81a1035207941ee802d0e06063c017874304e6014402387450e860a5c0f280430e520434001846e805f011c3a280450e72000c1f1875303720a74237402d800e008439b8061003602940d0402180861ca408680470e8a011439c802d036600bc3a18021006a1c6c038852b058a09fc3a3403580861ca40a38062804300bc3a180450e7206cc01680430e520434023874500061c0c0c781ed05121c6c04383110e9a1d2419483b5004100be02287390366010c394810d008e1d140018297005e1c0c0c781ed08dd00be006802f0e3500360218729008e0b7c3a24007808e1d140218729001a1c6c003818f00ae0b1416f8742800f08ac0218729001a))) (q (ReplayFast.packedGroup 5 0xd0414380f7033200ba015c60300d100360068068804f15f4034402588ea01ca005c475001500861f38068803f193c00dc01703c210ac1f681c90112034200ac34103320174027400d802a003400280370036047c0a6401b806e086410d801b0066003400280c10295006e0138005026500560028021002a01d4136400d804e180c0108217007a006c006802500590036013801f002e10ac006401b800a009c00f803d0c0603ac01280270c06008410b801b0001009e10c80150042009c0968016804f008410c8005005603e401b8027007202b2013c471004e005a015c30b0d4a0a141f380610159008610d80170056008404382b1070d008610d80170056008410d8017005603f4374403d8122143201dc145018a033a01cc051079d00b60168000806304e4018810307da02ac0a04035800a01b2018c139030600c2014c399070a00a2018c16501e500be01a82ce803b107c00e402d883e04fa00dc41f0251004e20f86908023192c00d863f0022025c32240118c9600c40178013003600bc31d802d0c9e04ec09b84b3002100c63258647005e18ec43e86430c6e18e40c985930c7900be00d863f03060674325401b8c9600bc018841f0c96006c3248389062618f2018c639014e192c279804b0e99006e00d802f8062191200dc01b007218f200dc41f0c76192431c801b005d00e636d86368063107c31c86490062191c25482d7007100c631c8031007318f42c986368063107c32486f70c6e080c31a402f886e191a016c66b086e01a4191801303060f3c0ec82e700bd0066052814f02a2001407b801880570944127802e8053078408240278b5e01d2010c45505660aec0b5401f86ba0d6401b401b8952006c16d83fd0a96039a00ac437002900660528066802f007c1354015800a086c10c8021004e00540148019029a0ea42c78016803304ac22a8219006e00641598565007900a600280210436086401380150159009e02081a5081d008610c821b000a0084021821b005a0dbc00a80050159008612b807e802b0864220825700d6132c10d821900f2110412b806f092200b420c8217002a067c2578005030a20d434a812909d5007e002826c803b00ac339400584ce007c00e84bf000a00840bd818301fa08ec1b180308047050c045401d8042007c000818304ce008c014802b03c2193c2c9862d028605140138389003900ae32a82630c6d00a631f82630cb1009e32b82630c79008e00f802303c2193c2c081370276050c04e80628047107c3394021803e00040c18267042e11840348021004e008c339402782f6011400f818303c2193c2c98003026e04ec224825b004e) (q (ReplayFast.packedGroup 2 0x24a008c0a5002a016406182cc801b007c00e400380060034001801b1066168412e8227003e004c008865d04c60214080837d0049000e00b8005000600ec01a8001013200a4222801103d6008a012c02504d1008e38181730e1500860188021099e131c244800d00462102006c00d04dd00560528463002a) (ReplayFast.packedGroup 1 0xc33a80010062008401583a3004d00060008009001a00140c38006800b003400f84f3001e02942318011000a08540058019011a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13645 : (runProg 6 (evenMask 217) (s13645,get4 s13645 0) p13645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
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
  intro h15 h23 h31 h64 h78 h87 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u31 (R u23 (R u15 Z1561 15) 23) 31)
  have u29 := (R u31 (R u23 (R u15 Z1567 15) 23) 31)
  have u27 := (R u31 (R u23 (R u15 Z1570 15) 23) 31)
  have u63 := (R u31 (R u23 (R u15 Z1573 15) 23) 31)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u106 (R u102 (R u78 Z2392 78) 102) 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s13645 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1128 u94 94),Z2668,(R (R Z4420 u29 29) u63 63)⟩,⟨(R u1 Z182 1),(R u106 (R u102 Z1743 102) 106),(R Z2909 u128 128),(R (R Z5495 u27 27) u91 91)⟩,⟨(R (R Z540 u79 79) u91 91),(R u121 (R u106 Z2119 106) 121),(R (R Z3209 u94 94) u110 110),Z6713⟩,⟨(R u78 Z799 78),(R Z2342 u110 110),Z3776,(R (R Z7201 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z7841 u64 64) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1270 121),Z2715,Z4686⟩,⟨(R u102 (R u78 Z269 78) 102),(R u4 Z1833 4),(R u121 Z2942 121),(R Z5795 u63 63)⟩,⟨(R u68 Z577 68),(R (R u106 Z2188 106) u110 110),Z3376,Z6905⟩,⟨Z911,(R Z2448 u103 103),Z3858,(R (R Z7382 u64 64) u128 128)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R Z1339 u94 94),(R u117 Z2749 117),(R (R Z5096 u27 27) u91 91)⟩,⟨(R u4 Z352 4),(R u117 (R u102 Z1905 102) 117),(R u57 Z3001 57),Z6126⟩,⟨(R Z651 u79 79),Z2236,Z3582,(R (R (R Z7000 u64 64) u94 94) u128 128)⟩,⟨(R u4 Z989 4),Z2485,(R (R Z4130 u27 27) u91 91),(R (R Z7527 u94 94) u110 110)⟩⟩,⟨⟨(R u68 Z162 68),(R Z1498 u94 94),(R u117 Z2788 117),(R Z5334 u29 29)⟩,⟨(R u65 Z415 65),Z2039,Z3098,(R (R Z6489 u64 64) u128 128)⟩,⟨(R u15 Z712 15),Z2274,Z3696,Z7113⟩,⟨(R u117 Z1067 117),Z2581,(R (R Z4356 u27 27) u91 91),(R (R Z7672 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z7802 u64 64) u128 128),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u31 (R u23 Z1137 23) 31),Z2683,(R (R Z4552 u63 63) u103 103)⟩,⟨(R u65 Z213 65),Z1782,(R u121 Z2930 121),(R (R Z5503 u27 27) u91 91)⟩,⟨(R (R Z545 u79 79) u91 91),(R u121 Z2126 121),(R (R Z3261 u95 95) u128 128),(R (R Z6747 u64 64) u128 128)⟩,⟨(R u1 Z814 1),Z2351,Z3789,(R (R (R Z7256 u64 64) u94 94) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z7847 u64 64) u128 128),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R Z1282 u91 91),(R u53 Z2724 53),(R Z4692 u63 63)⟩,⟨(R (R Z329 u79 79) u103 103),(R u68 Z1848 68),(R u57 Z2947 57),(R Z5859 u63 63)⟩,⟨(R u68 Z586 68),Z2198,Z3415,(R (R Z6916 u64 64) u128 128)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z2452 u79 79) u103 103),Z3863,Z7431⟩⟩,⟨⟨(R u4 Z144 4),(R (R Z1415 u27 27) u32 32),Z2753,(R (R Z5100 u27 27) u91 91)⟩,⟨(R u68 Z366 68),(R (R u102 Z1972 102) u110 110),(R u121 Z3027 121),Z6188⟩,⟨(R u78 Z689 78),Z2240,Z3613,(R (R Z7030 u64 64) u128 128)⟩,⟨(R u68 Z1004 68),(R (R Z2503 u110 110) u128 128),(R (R Z4254 u27 27) u91 91),(R (R Z7566 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z166 68),(R u96 (R (R Z1653 u94 94) u95 95) 96),(R u53 (R u23 Z2810 23) 53),(R (R (R Z5423 u27 27) u29 29) u91 91)⟩,⟨(R u65 Z428 65),(R u102 Z2068 102),(R Z3103 u128 128),(R Z6494 u94 94)⟩,⟨(R u31 (R u15 Z717 15) 31),(R u106 Z2279 106),Z3726,(R (R (R Z7136 u64 64) u94 94) u128 128)⟩,⟨Z1088,Z2611,(R (R (R Z4368 u27 27) u63 63) u91 91),(R (R Z7686 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7827 u110 110),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1198,Z2703,Z4625⟩,⟨Z228,Z1815,(R u121 Z2934 121),(R (R (R Z5508 u27 27) u63 63) u91 91)⟩,⟨(R u4 Z555 4),(R u106 Z2177 106),Z3337,(R (R Z6873 u64 64) u128 128)⟩,⟨Z882,Z2406,Z3806,Z7290⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z7852 u64 64) u128 128),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1300,(R u117 Z2740 117),(R Z4730 u63 63)⟩,⟨(R u4 Z335 4),(R u68 Z1857 68),(R u121 Z2974 121),(R Z5867 u63 63)⟩,⟨(R u68 Z592 68),Z2219,Z3424,Z6943⟩,⟨Z970,Z2461,Z3874,(R (R Z7478 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z153 4),(R u96 Z1432 96),(R u53 Z2762 53),(R (R Z5114 u29 29) u63 63)⟩,⟨(R u68 Z373 68),(R (R u102 Z1976 102) u110 110),(R u121 Z3039 121),(R (R Z6398 u64 64) u128 128)⟩,⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R Z2264 u42 42),Z3635,(R (R Z7035 u64 64) u128 128)⟩,⟨(R u68 Z1012 68),(R u57 (R u53 Z2512 53) 57),(R (R (R Z4325 u27 27) u91 91) u103 103),Z7586⟩⟩,⟨⟨(R u68 Z170 68),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R u117 Z2834 117),(R (R (R Z5428 u27 27) u29 29) u91 91)⟩,⟨(R (R Z465 u14 14) u42 42),Z2073,(R u121 (R u117 Z3136 117) 121),(R (R Z6628 u64 64) u128 128)⟩,⟨(R u31 (R u15 Z721 15) 31),(R u106 Z2284 106),Z3733,(R (R Z7172 u64 64) u128 128)⟩,⟨Z1103,Z2635,(R Z4396 u29 29),(R (R Z7722 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7836 u64 64) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1226 96),Z2709,(R Z4670 u63 63)⟩,⟨(R (R Z254 u14 14) u38 38),(R u4 Z1825 4),(R u121 Z2938 121),(R (R Z5586 u29 29) u63 63)⟩,⟨(R u4 Z563 4),(R (R u106 Z2184 106) u110 110),Z3355,Z6895⟩,⟨Z897,(R u15 Z2419 15),Z3828,Z7304⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),Z1328,(R u117 Z2744 117),(R (R (R Z5091 u27 27) u91 91) u103 103)⟩,⟨(R u4 Z345 4),(R u68 Z1863 68),(R u121 (R u106 Z2978 106) 121),Z6092⟩,⟨(R u78 Z632 78),Z2230,Z3491,(R (R Z6970 u64 64) u128 128)⟩,⟨(R u4 Z980 4),Z2472,Z3878,(R (R Z7487 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z158 4),(R Z1444 u91 91),(R u117 Z2784 117),(R (R Z5320 u27 27) u91 91)⟩,⟨Z387,Z2002,(R Z3074 u64 64),(R (R Z6446 u64 64) u128 128)⟩,⟨(R u31 (R u15 Z708 15) 31),(R u106 Z2270 106),Z3684,(R (R Z7052 u64 64) u128 128)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R u121 (R u117 Z2550 117) 121),(R (R Z4344 u27 27) u91 91),(R (R Z7632 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z174 68),Z1706,(R Z2881 u64 64),(R (R Z5477 u27 27) u91 91)⟩,⟨(R u106 (R u78 Z479 78) 106),(R u57 Z2095 57),(R Z3179 u64 64),(R (R Z6686 u64 64) u128 128)⟩,⟨(R (R Z784 u14 14) u32 32),Z2316,Z3759,Z7190⟩,⟨(R Z1124 u94 94),Z2661,(R Z4408 u29 29),(R (R Z7732 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z7765 u64 64) u94 94) u110 110) u128 128),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u23 Z1130 23),Z2671,(R Z4520 u103 103)⟩,⟨(R u1 Z186 1),(R u102 Z1744 102),(R u57 Z2914 57),(R (R (R Z5498 u27 27) u63 63) u91 91)⟩,⟨(R Z541 u79 79),(R u121 Z2121 121),(R Z3258 u128 128),(R (R Z6730 u64 64) u128 128)⟩,⟨(R u96 (R u78 Z800 78) 96),(R Z2345 u110 110),Z3784,Z7235⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z7842 u64 64) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1271 121),Z2716,Z4688⟩,⟨(R u102 Z270 102),(R u4 Z1834 4),(R u121 Z2943 121),(R Z5801 u63 63)⟩,⟨(R u68 Z580 68),Z2189,Z3378,Z6910⟩,⟨Z913,(R (R Z2449 u79 79) u103 103),Z3859,(R (R Z7387 u64 64) u128 128)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R Z1340 u94 94),(R u117 Z2750 117),(R (R Z5097 u27 27) u91 91)⟩,⟨(R u4 Z353 4),(R u117 (R u102 Z1907 102) 117),(R u57 Z3002 57),(R Z6130 u94 94)⟩,⟨(R u78 Z679 78),Z2237,Z3585,(R (R Z7015 u64 64) u128 128)⟩,⟨(R u4 Z990 4),Z2487,(R Z4136 u29 29),(R (R (R Z7530 u64 64) u94 94) u128 128)⟩⟩,⟨⟨(R u68 Z163 68),Z1518,(R u117 (R u102 Z2789 102) 117),(R (R Z5339 u29 29) u63 63)⟩,⟨(R u65 Z418 65),(R Z2052 u38 38),(R Z3099 u128 128),(R (R Z6490 u64 64) u128 128)⟩,⟨(R u31 (R u15 Z713 15) 31),Z2275,Z3719,(R Z7114 u110 110)⟩,⟨(R u117 Z1069 117),Z2602,(R (R Z4357 u27 27) u91 91),(R (R Z7677 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z7817 u64 64) u128 128),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u31 (R u23 Z1146 23) 31),Z2684,Z4597⟩,⟨(R u65 Z214 65),Z1793,(R u121 Z2931 121),(R (R Z5504 u27 27) u91 91)⟩,⟨(R u4 Z548 4),(R u121 Z2128 121),(R Z3263 u95 95),(R (R Z6763 u64 64) u128 128)⟩,⟨(R u65 Z840 65),Z2401,Z3791,(R (R Z7271 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z7848 u64 64) u128 128),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1288,(R u53 Z2736 53),(R Z4708 u63 63)⟩,⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R u68 Z1851 68),(R u57 Z2951 57),(R Z5861 u63 63)⟩,⟨(R u68 Z587 68),Z2207,Z3417,Z6917⟩,⟨(R Z966 u87 87),Z2454,Z3866,(R (R Z7433 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z145 4),(R Z1418 u27 27),(R u53 Z2755 53),(R (R (R Z5101 u27 27) u63 63) u91 91)⟩,⟨(R u68 Z367 68),(R u102 Z1973 102),(R u121 Z3028 121),(R (R Z6346 u64 64) u128 128)⟩,⟨(R (R u78 Z699 78) u94 94),Z2241,Z3620,(R Z7031 u110 110)⟩,⟨(R u68 Z1006 68),(R (R Z2504 u110 110) u128 128),(R (R Z4256 u27 27) u91 91),Z7567⟩⟩,⟨⟨(R u68 Z167 68),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R u53 Z2818 53),(R (R (R Z5424 u27 27) u29 29) u91 91)⟩,⟨(R Z461 u14 14),(R u102 Z2070 102),(R Z3104 u128 128),(R (R Z6532 u64 64) u128 128)⟩,⟨(R u15 Z718 15),(R u106 Z2280 106),Z3727,(R (R Z7162 u64 64) u128 128)⟩,⟨Z1090,Z2613,(R (R Z4380 u29 29) u103 103),(R (R Z7687 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7831 u64 64) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u96 Z1219 96),Z2704,Z4637⟩,⟨(R Z249 u14 14),(R Z1816 u103 103),(R u121 Z2935 121),(R Z5570 u29 29)⟩,⟨(R u4 Z557 4),(R u106 Z2178 106),Z3341,(R (R (R Z6880 u64 64) u110 110) u128 128)⟩,⟨Z885,(R u15 Z2410 15),Z3823,(R (R Z7291 u64 64) u128 128)⟩⟩,⟨⟨(R u68 (R u65 Z63 65) 68),Z1302,(R u117 Z2741 117),(R Z4732 u63 63)⟩,⟨(R u4 Z339 4),(R u68 Z1859 68),(R u121 (R u106 Z2975 106) 121),Z6036⟩,⟨Z595,Z2220,Z3470,Z6944⟩,⟨(R u4 Z973 4),Z2465,Z3875,(R (R Z7482 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z154 4),(R u96 Z1433 96),(R u117 Z2780 117),(R Z5192 u63 63)⟩,⟨(R u68 Z377 68),Z1984,Z3052,(R (R Z6400 u64 64) u128 128)⟩,⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z2266 u42 42),Z3637,(R (R Z7036 u64 64) u128 128)⟩,⟨(R u68 Z1013 68),(R u57 (R u53 Z2518 53) 57),(R (R (R Z4328 u27 27) u91 91) u103 103),(R (R (R Z7596 u64 64) u94 94) u128 128)⟩⟩,⟨⟨(R u68 Z171 68),(R u1 Z1663 1),(R u117 Z2843 117),(R (R (R Z5429 u27 27) u29 29) u91 91)⟩,⟨(R (R Z466 u14 14) u42 42),Z2076,(R u121 (R u117 Z3142 117) 121),(R (R Z6650 u64 64) u128 128)⟩,⟨(R u31 (R u15 Z722 15) 31),Z2285,Z3735,Z7173⟩,⟨Z1114,Z2646,(R Z4398 u29 29),(R (R Z7726 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7837 u110 110),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u96 Z1228 96),Z2710,(R Z4672 u63 63)⟩,⟨(R u78 Z256 78),(R u4 Z1827 4),(R u121 Z2939 121),(R (R Z5724 u63 63) u103 103)⟩,⟨(R u4 Z564 4),(R (R u106 Z2185 106) u110 110),Z3359,(R (R Z6900 u64 64) u128 128)⟩,⟨Z899,Z2430,Z3830,(R (R Z7306 u64 64) u128 128)⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),(R Z1335 u94 94),(R u117 Z2745 117),(R (R Z5093 u27 27) u91 91)⟩,⟨(R u4 Z346 4),(R u68 Z1864 68),(R u121 (R u106 Z2980 106) 121),(R (R Z6098 u64 64) u128 128)⟩,⟨(R u78 Z633 78),Z2233,Z3493,Z6979⟩,⟨(R u4 Z984 4),(R Z2475 u64 64),Z3879,(R (R Z7488 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z159 68),(R (R Z1495 u94 94) u95 95),(R u117 (R u102 Z2785 102) 117),(R (R Z5323 u27 27) u91 91)⟩,⟨(R u1 Z389 1),Z2003,Z3086,(R (R Z6448 u64 64) u128 128)⟩,⟨(R u15 Z709 15),(R u106 Z2271 106),Z3686,Z7076⟩,⟨(R u117 Z1056 117),(R u121 (R u117 Z2551 117) 121),(R (R Z4346 u27 27) u91 91),Z7641⟩⟩,⟨⟨(R u1 Z176 1),Z1712,Z2904,(R (R Z5484 u27 27) u91 91)⟩,⟨(R u106 Z482 106),(R u121 (R u106 Z2112 106) 121),(R Z3180 u64 64),(R (R Z6708 u64 64) u128 128)⟩,⟨(R u96 (R u78 Z796 78) 96),Z2319,Z3760,(R Z7192 u94 94)⟩,⟨Z1125,Z2665,(R Z4412 u29 29),(R (R (R Z7747 u64 64) u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z7767 u64 64) u94 94) u128 128),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u31 (R u23 Z1134 23) 31),Z2677,(R Z4529 u103 103)⟩,⟨(R u65 Z202 65),(R u106 (R u102 Z1749 102) 106),(R u57 Z2917 57),(R (R Z5499 u27 27) u91 91)⟩,⟨(R Z543 u91 91),(R u121 Z2123 121),(R (R Z3259 u95 95) u128 128),Z6736⟩,⟨(R u96 Z803 96),(R Z2346 u110 110),Z3786,(R (R Z7237 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z7844 u110 110),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1279 121),Z2717,(R Z4689 u63 63)⟩,⟨(R u102 (R u78 Z274 78) 102),(R u4 Z1836 4),(R u121 Z2944 121),(R Z5822 u63 63)⟩,⟨(R u68 Z581 68),Z2191,Z3380,Z6914⟩,⟨Z914,(R Z2450 u79 79),Z3860,(R (R Z7396 u64 64) u128 128)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),Z1394,(R u117 Z2751 117),(R (R Z5098 u27 27) u91 91)⟩,⟨(R u68 Z361 68),(R u102 Z1963 102),(R u57 Z3013 57),(R (R Z6168 u64 64) u128 128)⟩,⟨(R u78 Z680 78),Z2238,Z3586,(R (R Z7021 u64 64) u128 128)⟩,⟨(R u68 Z999 68),Z2489,(R Z4186 u63 63),(R (R Z7556 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z164 68),(R (R (R Z1521 u14 14) u29 29) u32 32),(R u53 Z2807 53),(R Z5417 u63 63)⟩,⟨(R u65 Z424 65),(R Z2056 u38 38),(R Z3100 u128 128),(R (R Z6491 u64 64) u128 128)⟩,⟨(R u15 Z714 15),Z2276,Z3721,(R (R Z7117 u64 64) u128 128)⟩,⟨Z1076,Z2607,(R (R (R Z4365 u27 27) u63 63) u91 91),(R (R Z7681 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z7822 u64 64) u128 128),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1182,Z2690,Z4609⟩,⟨(R u65 Z218 65),(R Z1813 u103 103),(R u121 Z2932 121),(R (R (R Z5505 u27 27) u63 63) u91 91)⟩,⟨(R u4 Z551 4),(R u106 Z2164 106),Z3317,(R (R Z6828 u64 64) u128 128)⟩,⟨(R u65 Z843 65),Z2402,Z3797,(R (R Z7277 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z7850 u64 64) u110 110) u128 128),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1289,(R u117 Z2737 117),(R Z4727 u63 63)⟩,⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R u68 Z1853 68),(R u57 Z2953 57),(R Z5862 u63 63)⟩,⟨(R u68 Z589 68),Z2210,Z3418,(R (R Z6931 u64 64) u128 128)⟩,⟨(R Z967 u91 91),Z2455,Z3868,(R (R (R Z7452 u64 64) u94 94) u128 128)⟩⟩,⟨⟨(R u4 Z146 4),(R Z1420 u32 32),(R u53 Z2757 53),(R Z5108 u29 29)⟩,⟨(R u68 Z371 68),(R (R u102 Z1974 102) u110 110),(R u121 Z3036 121),Z6358⟩,⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z2242,Z3632,(R (R (R Z7033 u64 64) u110 110) u128 128)⟩,⟨(R u68 Z1008 68),(R Z2505 u128 128),Z4291,Z7576⟩⟩,⟨⟨(R u68 Z168 68),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R u53 (R u23 Z2819 23) 53),(R (R (R Z5426 u27 27) u29 29) u91 91)⟩,⟨(R (R Z462 u14 14) u42 42),(R u102 Z2071 102),(R u57 (R u53 Z3110 53) 57),(R (R (R Z6566 u64 64) u94 94) u128 128)⟩,⟨(R u31 (R u15 Z719 15) 31),(R u106 Z2281 106),Z3729,(R (R (R Z7169 u64 64) u110 110) u128 128)⟩,⟨Z1093,Z2623,(R Z4388 u29 29),(R (R (R Z7696 u64 64) u94 94) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7832 u64 64) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u96 Z1222 96),Z2705,(R Z4646 u63 63)⟩,⟨(R (R Z250 u14 14) u38 38),Z1818,(R u121 Z2936 121),(R (R Z5571 u29 29) u63 63)⟩,⟨(R u4 Z560 4),(R u106 Z2182 106),Z3352,(R (R Z6883 u64 64) u128 128)⟩,⟨Z887,Z2412,Z3826,(R (R Z7292 u64 64) u128 128)⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),Z1305,(R u117 Z2742 117),(R (R Z5073 u27 27) u91 91)⟩,⟨(R u4 Z340 4),(R u68 Z1860 68),(R u121 Z2976 121),Z6052⟩,⟨Z599,Z2222,Z3471,(R (R Z6945 u64 64) u128 128)⟩,⟨(R u4 Z976 4),Z2467,Z3876,(R (R (R Z7485 u64 64) u110 110) u128 128)⟩⟩,⟨⟨(R u4 Z156 4),(R u96 Z1438 96),(R u117 (R u102 Z2782 102) 117),(R (R (R Z5313 u27 27) u29 29) u91 91)⟩,⟨(R u68 Z378 68),Z1995,Z3072,Z6424⟩,⟨(R u15 Z706 15),(R Z2268 u42 42),Z3641,Z7041⟩,⟨(R u68 Z1015 68),(R u121 (R u117 Z2538 117) 121),(R (R Z4333 u27 27) u91 91),(R (R Z7617 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z172 68),(R u65 Z1689 65),Z2859,(R (R (R (R Z5430 u27 27) u29 29) u63 63) u91 91)⟩,⟨(R u78 Z472 78),(R Z2081 u103 103),(R u121 (R u117 Z3148 117) 121),(R (R Z6652 u64 64) u128 128)⟩,⟨(R u15 Z723 15),Z2287,Z3737,(R Z7178 u94 94)⟩,⟨Z1115,Z2649,(R Z4400 u29 29),(R (R (R Z7729 u64 64) u110 110) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7838 u110 110),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1231 u87 87),Z2713,Z4681⟩,⟨(R u102 (R u78 Z263 78) 102),(R u4 Z1828 4),(R u121 Z2940 121),(R (R Z5731 u63 63) u103 103)⟩,⟨(R u4 Z566 4),(R u106 Z2186 106),Z3373,Z6901⟩,⟨Z901,Z2433,Z3837,(R (R Z7342 u64 64) u128 128)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),(R Z1336 u94 94),(R u117 Z2747 117),(R (R Z5094 u27 27) u91 91)⟩,⟨(R u4 Z347 4),(R u53 Z1885 53),(R u121 Z2981 121),(R (R Z6100 u64 64) u128 128)⟩,⟨(R u78 Z634 78),Z2234,Z3495,(R (R Z6981 u64 64) u128 128)⟩,⟨(R u4 Z986 4),(R Z2477 u64 64),Z3881,(R (R Z7500 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z160 68),(R (R Z1496 u94 94) u95 95),(R u117 Z2786 117),(R (R (R Z5326 u27 27) u63 63) u91 91)⟩,⟨(R u1 Z392 1),Z2030,Z3088,Z6468⟩,⟨(R u15 Z710 15),(R u106 Z2272 106),Z3691,Z7111⟩,⟨(R u117 Z1058 117),Z2560,(R (R Z4349 u27 27) u91 91),(R (R (R Z7651 u64 64) u94 94) u128 128)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z1734 u38 38) u42 42),(R Z2906 u128 128),(R (R Z5490 u27 27) u91 91)⟩,⟨(R u106 (R u78 Z485 78) 106),(R u121 (R u106 Z2115 106) 121),(R (R Z3206 u94 94) u128 128),(R (R Z6710 u64 64) u128 128)⟩,⟨(R u78 Z797 78),Z2321,Z3762,Z7199⟩,⟨(R Z1126 u94 94),Z2666,(R Z4416 u29 29),(R (R (R Z7753 u64 64) u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z7768 u64 64) u94 94) u128 128),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u23 Z1135 23),Z2678,(R Z4541 u103 103)⟩,⟨(R u65 Z212 65),(R u106 (R u102 Z1755 102) 106),(R u57 Z2929 57),(R (R (R Z5502 u27 27) u63 63) u91 91)⟩,⟨(R (R Z544 u79 79) u91 91),(R u121 Z2125 121),(R (R Z3260 u95 95) u128 128),Z6742⟩,⟨(R u96 Z804 96),Z2347,Z3787,(R (R Z7247 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z7845 u64 64) u110 110) u128 128),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u121 Z1280 121),Z2718,(R Z4690 u63 63)⟩,⟨(R u23 (R u15 Z301 15) 23),(R u4 Z1838 4),(R u121 Z2945 121),(R Z5856 u63 63)⟩,⟨(R u68 Z583 68),Z2196,Z3413,Z6915⟩,⟨Z916,(R (R Z2451 u79 79) u103 103),Z3861,(R (R Z7397 u64 64) u128 128)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),Z1409,(R u117 Z2752 117),(R (R Z5099 u27 27) u91 91)⟩,⟨(R u68 Z365 68),(R (R u102 Z1971 102) u110 110),(R u121 Z3026 121),Z6184⟩,⟨(R u78 Z683 78),Z2239,Z3603,(R (R Z7026 u64 64) u128 128)⟩,⟨(R u68 Z1002 68),Z2498,(R Z4188 u63 63),(R (R (R Z7563 u64 64) u110 110) u128 128)⟩⟩,⟨⟨(R u68 Z165 68),(R u96 Z1649 96),(R u53 Z2809 53),(R (R (R Z5422 u27 27) u29 29) u91 91)⟩,⟨(R u65 Z427 65),(R u102 Z2067 102),(R Z3101 u128 128),(R (R Z6492 u64 64) u128 128)⟩,⟨(R u15 Z716 15),Z2278,Z3722,(R (R Z7127 u64 64) u128 128)⟩,⟨Z1087,Z2608,(R (R (R Z4366 u27 27) u63 63) u91 91),(R (R (R Z7684 u64 64) u110 110) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7826 u64 64) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u23 Z1186 23),Z2697,(R Z4620 u63 63)⟩,⟨(R u65 Z219 65),(R Z1814 u103 103),(R u121 Z2933 121),(R (R (R Z5507 u27 27) u63 63) u91 91)⟩,⟨(R u4 Z554 4),(R u106 Z2176 106),Z3331,(R (R (R Z6847 u64 64) u94 94) u128 128)⟩,⟨(R u65 Z851 65),Z2403,Z3801,(R (R Z7282 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z7851 u64 64) u110 110) u128 128),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1299,(R u117 Z2738 117),(R Z4728 u63 63)⟩,⟨Z334,(R u68 Z1854 68),(R u121 Z2973 121),(R Z5865 u63 63)⟩,⟨(R u68 Z590 68),Z2215,Z3420,Z6934⟩,⟨(R (R Z968 u87 87) u91 91),Z2458,Z3873,(R (R Z7473 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z147 4),(R u96 Z1431 96),(R u53 Z2758 53),(R Z5109 u29 29)⟩,⟨(R u68 Z372 68),(R (R u102 Z1975 102) u110 110),(R u121 Z3037 121),(R Z6362 u94 94)⟩,⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z2248,Z3633,Z7034⟩,⟨(R u68 Z1010 68),(R (R Z2506 u110 110) u128 128),Z4303,(R (R Z7577 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z169 68),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R u117 Z2833 117),(R (R (R Z5427 u27 27) u29 29) u91 91)⟩,⟨(R Z464 u42 42),(R u102 Z2072 102),(R u57 (R u53 Z3122 53) 57),(R (R (R Z6568 u64 64) u94 94) u128 128)⟩,⟨(R u15 Z720 15),(R u106 Z2282 106),Z3732,(R (R Z7171 u64 64) u128 128)⟩,⟨Z1098,Z2634,(R Z4392 u29 29),(R (R Z7717 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7835,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u96 Z1223 96),Z2706,(R Z4648 u63 63)⟩,⟨(R (R Z253 u14 14) u38 38),(R u4 Z1822 4),(R u121 Z2937 121),(R (R Z5576 u29 29) u63 63)⟩,⟨(R u4 Z561 4),(R (R u106 Z2183 106) u110 110),Z3353,Z6889⟩,⟨Z895,(R u15 Z2416 15),Z3827,(R Z7297 u94 94)⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),Z1316,(R u117 Z2743 117),(R (R (R Z5088 u27 27) u29 29) u91 91)⟩,⟨(R u4 Z341 4),(R u68 Z1862 68),(R u121 Z2977 121),Z6076⟩,⟨(R u78 Z631 78),Z2224,Z3472,(R (R Z6958 u64 64) u128 128)⟩,⟨(R u4 Z978 4),Z2469,Z3877,Z7486⟩⟩,⟨⟨(R u4 Z157 4),(R u96 Z1439 96),(R u117 Z2783 117),(R (R Z5319 u27 27) u91 91)⟩,⟨(R u68 Z379 68),Z2001,(R Z3073 u64 64),Z6440⟩,⟨(R u15 Z707 15),(R u106 Z2269 106),Z3683,Z7047⟩,⟨(R u68 Z1016 68),(R u121 (R u117 Z2544 117) 121),(R (R Z4337 u27 27) u91 91),(R (R Z7622 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z173 68),(R u65 Z1700 65),Z2878,(R (R (R Z5460 u27 27) u91 91) u103 103)⟩,⟨(R u106 (R u78 Z473 78) 106),Z2083,(R u121 (R u117 Z3149 117) 121),(R (R Z6670 u64 64) u128 128)⟩,⟨Z758,Z2293,Z3756,(R (R Z7187 u64 64) u128 128)⟩,⟨(R Z1123 u94 94),Z2659,(R Z4404 u29 29),(R (R Z7731 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z7839 u64 64) u110 110) u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u121 Z1268 121),Z2714,Z4683⟩,⟨(R u102 Z264 102),(R u4 Z1831 4),(R u121 Z2941 121),(R (R Z5737 u63 63) u103 103)⟩,⟨(R u68 Z574 68),(R (R u106 Z2187 106) u110 110),Z3375,Z6902⟩,⟨Z908,Z2439,Z3854,(R (R (R Z7361 u64 64) u94 94) u128 128)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),(R Z1337 u94 94),(R u117 Z2748 117),(R (R Z5095 u27 27) u91 91)⟩,⟨(R u4 Z351 4),(R u117 (R u102 Z1903 102) 117),(R u121 (R u106 Z2982 106) 121),Z6114⟩,⟨(R u78 Z635 78),Z2235,Z3534,(R (R Z6991 u64 64) u128 128)⟩,⟨(R u4 Z987 4),(R Z2478 u64 64),(R (R Z3914 u27 27) u91 91),(R (R Z7511 u64 64) u128 128)⟩⟩,⟨⟨(R u68 Z161 68),(R (R Z1497 u94 94) u95 95),(R u117 (R u102 Z2787 102) 117),(R Z5333 u29 29)⟩,⟨(R u1 Z398 1),Z2038,Z3094,Z6484⟩,⟨(R u31 (R u15 Z711 15) 31),Z2273,Z3692,Z7112⟩,⟨(R u117 Z1059 117),Z2576,(R (R Z4354 u27 27) u91 91),(R (R Z7666 u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z181 1),(R Z1736 u42 42),(R Z2907 u128 128),(R (R (R Z5493 u27 27) u63 63) u91 91)⟩,⟨(R Z517 u27 27),(R u121 (R u106 Z2117 106) 121),(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R Z6712 u64 64) u128 128)⟩,⟨(R u96 (R u78 Z798 78) 96),Z2334,Z3763,Z7200⟩,⟨(R Z1127 u94 94),Z2667,(R (R Z4418 u29 29) u63 63),(R (R (R Z7758 u64 64) u94 94) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13645 ok13645)
