import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s36998 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211535) (lf 1153025968278323222) (lf 90117)) (node (lf 11476967587) (lf 112159112495180) (lf 11476967587) (lf 11476967587)) (node (lf 97322144410151951708749891) (lf 123157516910646) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 827491) (lf 124809334915092) (lf 827491) (lf 827491))) (node (node (lf 1646745) (lf 3162439) (lf 1153030367264423972) (lf 1646745)) (node (lf 1400995) (lf 125352379449351) (lf 1400995) (lf 1400995)) (node (lf 13893214411) (lf 9298167921729048674362) (lf 13893214411) (lf 13893214411)) (node (lf 8855486620552901755048) (lf 1022439172344627238) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1543675923) (lf 3441009) (lf 140752253812792) (lf 1543675923)) (node (lf 12550840499) (lf 8486430109994477797420) (lf 12550840499) (lf 12550840499)) (node (lf 62127843418129) (lf 8855464089352839921742) (lf 62127843418129) (lf 62127843418129)) (node (lf 1958095) (lf 1044959922616074328) (lf 1958095) (lf 1958095))) (node (node (lf 14698373275) (lf 927840488345157684) (lf 14698373275) (lf 14698373275)) (node (lf 8120639543) (lf 8855364995867386429492) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956382669815962) (lf 1080989262948466788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1693419988264353848) (lf 7010591488410552565774) (lf 1693419988264353848) (lf 1693419988264353848)))) (node (node (node (lf 1138823) (lf 3195163) (lf 1153018271965249562) (lf 1138823)) (node (lf 6641602578041397330052) (lf 113258758340686) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907840344261) (lf 8486529194683838267446) (lf 125907840344261) (lf 125907840344261)) (node (lf 134705812644005) (lf 140752723296278) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 13624270987) (lf 3342673) (lf 7010591507102250238000) (lf 13624270987)) (node (lf 97318390243469) (lf 1135039056419192944) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124496039062568972) (lf 927853681478058060) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941731) (lf 140754334122032) (lf 1941731) (lf 1941731))) (node (node (lf 1220629) (lf 3219847) (lf 7969930296323065118788) (lf 1220629)) (node (lf 3557072917) (lf 9371927868729675431980) (lf 3557072917) (lf 3557072917)) (node (lf 132506252353737) (lf 125359358771296) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419314385) (lf 7969633027961332547596) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 990879889287708812) (lf 837769590141796359) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 3959840795) (lf 9298140896832749518900) (lf 3959840795) (lf 3959840795)) (node (lf 69825364451407) (lf 1022399588180606988) (lf 69825364451407) (lf 69825364451407)) (node (lf 1139548161054703836) (lf 1153040261392826382) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1220741) (lf 3211559) (lf 1153018272367902752) (lf 1220741)) (node (lf 127005875298467) (lf 16107233392) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486430125394151096454) (lf 8486421110491804434490) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 828750299010629664) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046280383705464964) (lf 3539291) (lf 7674737344151785357360) (lf 7527046280383705464964)) (node (lf 12819161231) (lf 8412526040109193527340) (lf 12819161231) (lf 12819161231)) (node (lf 44535523139599) (lf 1008918474770874444) (lf 44535523139599) (lf 44535523139599)) (node (lf 8389501029) (lf 1022431477373730878) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214797335) (lf 125353386082309) (lf 140752253927494) (lf 2214797335)) (node (lf 34638441930803) (lf 100067638165556) (lf 34638441930803) (lf 34638441930803)) (node (lf 5570600981) (lf 138554572243056) (lf 5570600981) (lf 5570600981)) (node (lf 2056437) (lf 1153025967607234572) (lf 2056437) (lf 2056437))) (node (node (lf 12819062935) (lf 1135007170581987382) (lf 12819062935) (lf 12819062935)) (node (lf 1024053) (lf 9372026952319524274228) (lf 1024053) (lf 1024053)) (node (lf 53332690018337) (lf 140752723214348) (lf 53332690018337) (lf 53332690018337)) (node (lf 141304359002353) (lf 7969786154746709934100) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 598033) (lf 3391803) (lf 990906277968871456) (lf 598033)) (node (lf 15637749927) (lf 119855693889626) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 125356808634426) (lf 14027399367) (lf 14027399367)) (node (lf 62129454227529) (lf 1022424878559035428) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3288473613) (lf 3506533) (lf 990896383974686776) (lf 3288473613)) (node (lf 11879686289) (lf 8264979109117012951084) (lf 11879686289) (lf 11879686289)) (node (lf 113813078204559) (lf 1144026463994839116) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 124809335324742) (lf 1957999) (lf 1957999))) (node (node (lf 14563942553) (lf 1008900883591462956) (lf 14563942553) (lf 14563942553)) (node (lf 135802102669463) (lf 8855274923874838855732) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159866572952) (lf 1135026961187274842) (lf 123159866572952) (lf 123159866572952)) (node (lf 2023543) (lf 1153006176531857422) (lf 2023543) (lf 2023543))) (node (node (lf 6509830169) (lf 102263642062906) (lf 6509830169) (lf 6509830169)) (node (lf 17114325175) (lf 112162400469046) (lf 17114325175) (lf 17114325175)) (node (lf 141302345490593) (lf 1022439170734014478) (lf 141302345490593) (lf 141302345490593)) (node (lf 3514795) (lf 7969714098252183502870) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286727) (lf 3178773) (lf 7969930271034297679894) (lf 286727)) (node (lf 55528894275619) (lf 1144026463994478597) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624729795) (lf 12214796342) (lf 13624729795) (lf 13624729795)) (node (lf 1876195) (lf 1022401787874983958) (lf 1876195) (lf 1876195))) (node (node (lf 1006739467) (lf 3342663) (lf 1153049058962374692) (lf 1006739467)) (node (lf 12550758539) (lf 1144039658604183652) (lf 12550758539) (lf 12550758539)) (node (lf 13893198019) (lf 1026922977675739194) (lf 13893198019) (lf 13893198019)) (node (lf 909421) (lf 1022418282294476848) (lf 909421) (lf 909421))) (node (node (lf 3422740499) (lf 3359091) (lf 1153030369009254462) (lf 3422740499)) (node (lf 12282388643) (lf 123156845821996) (lf 12282388643) (lf 12282388643)) (node (lf 101553901350691461164236816) (lf 9298194954321929224270) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129454063665) (lf 124809469722718) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14698373275) (lf 1026919680013271092) (lf 14698373275) (lf 14698373275)) (node (lf 94300641405253634983526424) (lf 119858847760436) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 139103053766861) (lf 1144039658134372452) (lf 139103053766861) (lf 139103053766861)) (node (lf 1007707) (lf 1153025967741452302) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1204363) (lf 3211553) (lf 8560262112390119358490) (lf 1204363)) (node (lf 8412526040113757855876) (lf 14630821978) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026932878448541828) (lf 8855473083357955145782) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229092) (lf 1022408385213284378) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1155085) (lf 3473749) (lf 990893084902883376) (lf 1155085)) (node (lf 8707655931444491223180) (lf 139646903238776) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301381) (lf 123158993305676) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958091) (lf 1022431476971077688) (lf 1958091) (lf 1958091))) (node (node (lf 12147925139) (lf 3441021) (lf 1153035866970128452) (lf 12147925139)) (node (lf 99517816152213) (lf 9298167914032467279916) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855378520966094717072) (lf 138553498501216) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9445818464107210014928) (lf 1153003977374351372) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 120957017686156) (lf 12214902838) (lf 120957017686156) (lf 120957017686156)) (node (lf 1126004372998078634) (lf 8855446060660679245876) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 140202833862875) (lf 1022408384273760268) (lf 140202833862875) (lf 140202833862875)) (node (lf 14093884496544902398014) (lf 1153049057485979662) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 122887) (lf 3162411) (lf 7969822190140798730272) (lf 122887)) (node (lf 2751782949) (lf 1106040) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 9371864826031473524794) (lf 1646665) (lf 1646665)) (node (lf 8781695141208057757862) (lf 1022425977802244128) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1216014781417381894) (lf 3318163) (lf 7969930285327948841008) (lf 1216014781417381894)) (node (lf 1071953479747289230) (lf 9297969755648862617644) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 52232238784527) (lf 8855464088253328293964) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389500973) (lf 1044959920871243838) (lf 8389500973) (lf 8389500973))) (node (node (lf 3825410069) (lf 819749699107340332) (lf 8191327260602071187536) (lf 3825410069)) (node (lf 34638307581975) (lf 8486322028001467220020) (lf 34638307581975) (lf 34638307581975)) (node (lf 186922480205844) (lf 139654889193596) (lf 186922480205844) (lf 186922480205844)) (node (lf 2023651) (lf 7969930265536739541004) (lf 2023651) (lf 2023651))) (node (node (lf 14966841499) (lf 918836587625283642) (lf 14966841499) (lf 14966841499)) (node (lf 1564735) (lf 7527109351664846848054) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315872) (lf 1022401787338113038) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 1157564759124345056) (lf 990896381558767636) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1187975) (lf 3309885) (lf 8560262115688654241824) (lf 1187975)) (node (lf 12416589993) (lf 1144034160575987719) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 138550948364346) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642313) (lf 124809335046180) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5436219409) (lf 3424615) (lf 990899682509619256) (lf 5436219409)) (node (lf 132503030833321) (lf 837764096744439852) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092566125297862) (lf 125358150811726) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735143) (lf 140754334302278) (lf 8523735143) (lf 8523735143))) (node (node (lf 50031738707979) (lf 1080958476085460999) (lf 50031738707979) (lf 50031738707979)) (node (lf 135802505322647) (lf 112162266251316) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765696389844703002650) (lf 8855464099248444571744) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8523800679) (lf 1153009475066789902) (lf 8523800679) (lf 8523800679))) (node (node (lf 1319057) (lf 1144016568860000314) (lf 1319057) (lf 1319057)) (node (lf 516145) (lf 8486421108292781178934) (lf 516145) (lf 516145)) (node (lf 141302345474257) (lf 1022399588717477908) (lf 141302345474257) (lf 141302345474257)) (node (lf 3211529) (lf 1153012774138593302) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286739) (lf 3293461) (lf 1153049058022850582) (lf 286739)) (node (lf 88253503491431971867082756) (lf 13825515598) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 8486484158687564480566) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1022413882503069718) (lf 1876069) (lf 1876069))) (node (node (lf 2885804043) (lf 3457357) (lf 1153018272770555942) (lf 2885804043)) (node (lf 24741897609229) (lf 126452763656294) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504331) (lf 9298239979323086733370) (lf 14698504331) (lf 14698504331)) (node (lf 909411) (lf 1022425978875985968) (lf 909411) (lf 909411))) (node (node (lf 12013707411) (lf 3252619) (lf 8191327250706466537534) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 11543707692) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085573321) (lf 9372081009808703979598) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488242360368) (lf 17181925596) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10403094669) (lf 98964972961844) (lf 10403094669) (lf 10403094669)) (node (lf 101717040857256) (lf 12080578612) (lf 101717040857256) (lf 101717040857256)) (node (lf 15101305037) (lf 1135033558257041510) (lf 15101305037) (lf 15101305037)) (node (lf 2056411) (lf 1153029266276384782) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597587) (lf 3359011) (lf 6789194540624220913696) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 15033491552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630151012419) (lf 1135007169977974838) (lf 56630151012419) (lf 56630151012419)) (node (lf 1892455) (lf 1022425977399590938) (lf 1892455) (lf 1892455))) (node (node (lf 9887797121270128132100) (lf 3227993) (lf 7674701315354766327856) (lf 9887797121270128132100)) (node (lf 11879669927) (lf 1144052852877934716) (lf 11879669927) (lf 11879669927)) (node (lf 130306960629901) (lf 13691191372) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056395) (lf 124809335210040) (lf 2056395) (lf 2056395))) (node (node (lf 10256632912558071889926) (lf 3359103) (lf 999920076709412932) (lf 10256632912558071889926)) (node (lf 134702322458773) (lf 9371981911925203976236) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 15301804132) (lf 1728595) (lf 1728595)) (node (lf 9445818464106941382832) (lf 1153011673955860492) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14966595739) (lf 1026920779524898870) (lf 14966595739) (lf 14966595739)) (node (lf 9224227823600260169882) (lf 8855464075059188760628) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114603743) (lf 1022421578413490188) (lf 17114603743) (lf 17114603743)) (node (lf 141304358953183) (lf 1153006176934510612) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1171591) (lf 3162419) (lf 7674701306558673305632) (lf 1171591)) (node (lf 3825541157) (lf 17046741118) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 8412643141396086767674) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243941) (lf 1022439171941974048) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13892706443) (lf 3440993) (lf 1153040263674527792) (lf 13892706443)) (node (lf 1450033) (lf 100067101294636) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465358) (lf 8855473095452583051340) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177933) (lf 1022431477776384068) (lf 16175177933) (lf 16175177933))) (node (node (lf 5973155865) (lf 837764092583575559) (lf 1153043564356943952) (lf 5973155865)) (node (lf 105015777091763) (lf 9371765743541136310324) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901705) (lf 8855464095949909688410) (lf 8120901705) (lf 8120901705)) (node (lf 1859795) (lf 140752253452300) (lf 1859795) (lf 1859795))) (node (node (lf 14966841487) (lf 12483354682) (lf 14966841487) (lf 14966841487)) (node (lf 69823216705591) (lf 8264979114614571089974) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025212113) (lf 1022413881966198798) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304291786976) (lf 1153030366190682132) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 1187973) (lf 3522881) (lf 140752253616160) (lf 1187973)) (node (lf 3020251171) (lf 1135030260460388448) (lf 3020251171) (lf 3020251171)) (node (lf 15638143177) (lf 8486484160886587736122) (lf 15638143177) (lf 15638143177)) (node (lf 108807751488355205487591464) (lf 1022413883576811558) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14026940559) (lf 3309929) (lf 8191291218610912624696) (lf 14026940559)) (node (lf 3691421747) (lf 8043699245025388494892) (lf 3691421747) (lf 3691421747)) (node (lf 8781650092566125265038) (lf 139651802185806) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114734831) (lf 1022439175163199568) (lf 17114734831) (lf 17114734831))) (node (node (lf 1270064576834265098) (lf 1135001673158066220) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 9076653869361651925142) (lf 8855355988668131672116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350227) (lf 9371981940512506298464) (lf 122610379350227) (lf 122610379350227)) (node (lf 17114783927) (lf 1153012773601722382) (lf 17114783927) (lf 17114783927))) (node (node (lf 2617548835) (lf 13691297868) (lf 2617548835) (lf 2617548835)) (node (lf 4228259873) (lf 9371864823832450269238) (lf 4228259873) (lf 4228259873)) (node (lf 123709622460577) (lf 1022408384810631188) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326217) (lf 7969786155846221561878) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3277079) (lf 7305703371390492999706) (lf 1138821)) (node (lf 125905692565667) (lf 1026933973798649934) (lf 125905692565667) (lf 125905692565667)) (node (lf 6778593349) (lf 9371927874227233570870) (lf 6778593349) (lf 6778593349)) (node (lf 13134568226422340206660) (lf 1022431474689376278) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 10403029131) (lf 3178833) (lf 7674701309857208188966) (lf 10403029131)) (node (lf 3020201997) (lf 1144040757645852677) (lf 3020201997) (lf 3020201997)) (node (lf 59928551661581) (lf 9372080998813587701818) (lf 59928551661581) (lf 59928551661581)) (node (lf 811051) (lf 124809335144496) (lf 811051) (lf 811051))) (node (node (lf 14161207443) (lf 3449251) (lf 140752253861950) (lf 14161207443)) (node (lf 29140480991253) (lf 8486484153190006341676) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178595473) (lf 131956025983066) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507191877809) (lf 140753059471464) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14832378005) (lf 1144013270325116980) (lf 14832378005) (lf 14832378005)) (node (lf 101716906541208) (lf 8412697181293080428596) (lf 101716906541208) (lf 101716906541208)) (node (lf 1826911) (lf 9372081028500401651824) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 990906276760911886) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 172037) (lf 3260709) (lf 7674638256163890004000) (lf 172037)) (node (lf 15503532199) (lf 15435874309) (lf 15503532199) (lf 15503532199)) (node (lf 12027736546106405347334) (lf 112162668904506) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 108203214782563847118798886) (lf 1044959918455324698) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13758472331) (lf 3391835) (lf 7674728336952530599984) (lf 13758472331)) (node (lf 11879637135) (lf 7600869300864496861228) (lf 11879637135) (lf 11879637135)) (node (lf 8707854109071898132620) (lf 8855419052257054507084) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194661) (lf 140749837197368) (lf 7584194661) (lf 7584194661))) (node (node (lf 12282159251) (lf 3473791) (lf 1153035867104346182) (lf 12282159251)) (node (lf 9002839869819446395028) (lf 9372080991117006307372) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569923) (lf 15436021862) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 1153018271025725452) (lf 974899) (lf 974899))) (node (node (lf 12819112079) (lf 1080963975187660854) (lf 12819112079) (lf 12819112079)) (node (lf 3959857197) (lf 8855473082258443518004) (lf 3959857197) (lf 3959857197)) (node (lf 17114587343) (lf 1022435872064864268) (lf 17114587343) (lf 17114587343)) (node (lf 9445881521099734106302) (lf 7969714097152671875092) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 139271) (lf 3359031) (lf 990899680899006496) (lf 139271)) (node (lf 7046897705) (lf 1035947769988956250) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 9298086856935755857978) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243913) (lf 1022408385884373028) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2214731791) (lf 3375461) (lf 1153049059767681072) (lf 2214731791)) (node (lf 7583703081) (lf 7527109346167288709164) (lf 7583703081) (lf 7583703081)) (node (lf 114912858267791) (lf 1080976068808933452) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906676909) (lf 1044959921273897028) (lf 15906676909) (lf 15906676909))) (node (node (lf 14563877015) (lf 11543814188) (lf 140752254074968) (lf 14563877015)) (node (lf 105015777091735) (lf 8043618184630142189620) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159866572952) (lf 9298194960918998990938) (lf 123159866572952) (lf 123159866572952)) (node (lf 16980549861) (lf 5903633721598635327502) (lf 16980549861) (lf 16980549861))) (node (node (lf 999903581619568782) (lf 1026922978548154426) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 1564859) (lf 837769594302578742) (lf 1564859) (lf 1564859)) (node (lf 141302345490649) (lf 1022425976594284558) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195139) (lf 1153006177068728342) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1253521) (lf 3178821) (lf 8560081973902582349860) (lf 1253521)) (node (lf 1417387) (lf 1035953267681312868) (lf 1417387) (lf 1417387)) (node (lf 6107537483) (lf 9371927876426256826426) (lf 6107537483) (lf 6107537483)) (node (lf 132506789388489) (lf 1022425978204897318) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14027071633) (lf 3457387) (lf 8560262128882793775160) (lf 14027071633)) (node (lf 3691405347) (lf 113261241024556) (lf 3691405347) (lf 3691405347)) (node (lf 62127843434573) (lf 8412724217184495861838) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 140751448006736) (lf 16040911055) (lf 16040911055))) (node (node (lf 1532059) (lf 819754097288069172) (lf 1532059) (lf 1532059)) (node (lf 1515577) (lf 8043708256622689763380) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 8855473108646722584676) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528440164409) (lf 7674638246268285353998) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 3422871587) (lf 1026932874152804428) (lf 3422871587) (lf 3422871587)) (node (lf 3825606689) (lf 927841586850152502) (lf 3825606689) (lf 3825606689)) (node (lf 9445746397716005191840) (lf 1022424877485293588) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3260685) (lf 7674674279463350894614) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 155653) (lf 3244303) (lf 1153029266813255702) (lf 155653)) (node (lf 12013854883) (lf 112159246712908) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 125356540198966) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 1022439171136667668) (lf 843875) (lf 843875))) (node (node (lf 1646761) (lf 3227975) (lf 1153035864822644772) (lf 1646761)) (node (lf 1532075) (lf 125353386246244) (lf 1532075) (lf 1532075)) (node (lf 13758980291) (lf 9371954898024021098554) (lf 13758980291) (lf 13758980291)) (node (lf 1049465172316979368) (lf 1044959919260631078) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1812111379) (lf 3457393) (lf 1153043562746331192) (lf 1812111379)) (node (lf 12148170915) (lf 927836089292013612) (lf 12148170915) (lf 12148170915)) (node (lf 101553310987325458780586000) (lf 1026933972792016974) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1974385) (lf 140752723837016) (lf 1974385) (lf 1974385))) (node (node (lf 12550627475) (lf 12080685108) (lf 12550627475) (lf 12550627475)) (node (lf 8120639541) (lf 927840487338524724) (lf 8120639541) (lf 8120639541)) (node (lf 123709890977997) (lf 9298240002412830916708) (lf 123709890977997) (lf 123709890977997)) (node (lf 1693419987324829752) (lf 7674674275065304383502) (lf 1693419987324829752) (lf 1693419987324829752)))) (node (node (node (lf 1204359) (lf 3244315) (lf 1153022670011826202) (lf 1204359)) (node (lf 8412490009117514285188) (lf 1135020364855738446) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 918844288368394372) (lf 8855464076158700388406) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108474179749) (lf 140754333909014) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11476885643) (lf 3375445) (lf 7231952435987167510576) (lf 11476885643)) (node (lf 130304007577741) (lf 1144046255204073479) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 9298086866831360507980) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941707) (lf 1022421581366280248) (lf 1941707) (lf 1941707))) (node (node (lf 3556941843) (lf 3375485) (lf 990906280384790596) (lf 3556941843)) (node (lf 11363446580124630417428) (lf 8412724198492798189612) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 132506252353681) (lf 126458870415456) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419314353) (lf 1152999579327774732) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 120957017735316) (lf 837769595309211702) (lf 120957017735316) (lf 120957017735316)) (node (lf 34638576115739) (lf 9371927873127721943092) (lf 34638576115739) (lf 34638576115739)) (node (lf 1576329145255452762) (lf 1022401787203895308) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 2089087) (lf 999920073085534222) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1351813) (lf 3227943) (lf 7010591498306157215776) (lf 1351813)) (node (lf 15503646887) (lf 983045) (lf 15503646887) (lf 15503646887)) (node (lf 1035937878814244998) (lf 8855355991966666555450) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805189808295) (lf 1022418281220735008) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1171471) (lf 3162463) (lf 7969885249331675054128) (lf 1171471)) (node (lf 16040386703) (lf 8486313016404165951532) (lf 16040386703) (lf 16040386703)) (node (lf 52232238784583) (lf 9298167931624653324364) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315693645) (lf 972881979761164350) (lf 7315693645) (lf 7315693645))) (node (node (lf 3825410071) (lf 131950455947269) (lf 1153043563685855302) (lf 3825410071)) (node (lf 34638441930791) (lf 8043600170231632674868) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973254165) (lf 139654083887216) (lf 5973254165) (lf 5973254165)) (node (lf 2007267) (lf 7969876222341210996748) (lf 2007267) (lf 2007267))) (node (node (lf 14966546583) (lf 1135007170716205110) (lf 14966546583) (lf 14966546583)) (node (lf 1024045) (lf 1135006070466347060) (lf 1024045) (lf 1024045)) (node (lf 53332689952801) (lf 140754333827084) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304359002337) (lf 1153018271562596372) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 335897) (lf 3440955) (lf 8191291205416773091360) (lf 335897)) (node (lf 11879653541) (lf 119855828107354) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 126456320278586) (lf 14564270279) (lf 14564270279)) (node (lf 62129454227497) (lf 1022425978070679588) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5435957261) (lf 3539301) (lf 8191210153817619808312) (lf 5435957261)) (node (lf 16174686381) (lf 8412553061706957799468) (lf 16174686381) (lf 16174686381)) (node (lf 122609439694991) (lf 9372081008709192351820) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584211047) (lf 1022439174492110918) (lf 7584211047) (lf 7584211047))) (node (node (lf 14564139161) (lf 1026915281966759980) (lf 14564139161) (lf 14564139161)) (node (lf 105015642841239) (lf 9297996781644673400884) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 1144034160576233562) (lf 1794139) (lf 1794139)) (node (lf 8523817079) (lf 6493974567954688507918) (lf 8523817079) (lf 8523817079))) (node (node (lf 6509830161) (lf 1135009369605242938) (lf 6509830161) (lf 6509830161)) (node (lf 17114325175) (lf 8043699250522946633782) (lf 17114325175) (lf 17114325175)) (node (lf 123709890961617) (lf 1044959917650018318) (lf 123709890961617) (lf 123709890961617)) (node (lf 3547567) (lf 1153009475603660822) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3195157) (lf 1153035863883120662) (lf 155659)) (node (lf 55528357437477) (lf 1144026464464650316) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161600707) (lf 138550679928886) (lf 14161600707) (lf 14161600707)) (node (lf 1892579) (lf 1022405086409916438) (lf 1892579) (lf 1892579))) (node (node (lf 1812045835) (lf 3375437) (lf 6789194543922755797030) (lf 1812045835)) (node (lf 1417261) (lf 1144039658738401380) (lf 1417261) (lf 1417261)) (node (lf 14698537163) (lf 9298185936127558189114) (lf 14698537163) (lf 14698537163)) (node (lf 893027) (lf 1022421580829409328) (lf 893027) (lf 893027))) (node (node (lf 3422773267) (lf 3391859) (lf 990906279982137406) (lf 3422773267)) (node (lf 12282388627) (lf 125355869110316) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573325) (lf 9371981930616901648462) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510992464) (lf 127558584336488) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805797013) (lf 1035926879268028468) (lf 10805797013) (lf 10805797013)) (node (lf 101717107974313) (lf 123157382692916) (lf 101717107974313) (lf 101717107974313)) (node (lf 14832853197) (lf 9372081021903331885156) (lf 14832853197) (lf 14832853197)) (node (lf 1007675) (lf 7305793436785970806798) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1335435) (lf 3244321) (lf 1153040262198132762) (lf 1335435)) (node (lf 1368103) (lf 14630838362) (lf 1368103) (lf 1368103)) (node (lf 1026932878649892996) (lf 1035927977907241014) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8707908163813707907236) (lf 1022413882771505178) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 9887652990688889487364) (lf 3490133) (lf 8560118009296671146032) (lf 9887652990688889487364)) (node (lf 1062946280693907596) (lf 139647037456504) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912724033677) (lf 125358016593996) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958059) (lf 972878681226281016) (lf 1958059) (lf 1958059))) (node (node (lf 12147957909) (lf 3473789) (lf 990910678431367236) (lf 12147957909)) (node (lf 101716973625493) (lf 9371954890327439704108) (lf 101716973625493) (lf 101716973625493)) (node (lf 8855446076609906966672) (lf 139653010145376) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9445818464107210014896) (lf 6493947545257412608012) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10805797015) (lf 12214919222) (lf 10805797015) (lf 10805797015)) (node (lf 1126004372998078618) (lf 9298167918430513791028) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101321435) (lf 1022413881831981068) (lf 15101321435) (lf 15101321435)) (node (lf 14093884496544365527102) (lf 5903633724897170210836) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 188423) (lf 3244331) (lf 990893083829141536) (lf 188423)) (node (lf 3288670247) (lf 16912523388) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 113262180548666) (lf 4899528773) (lf 4899528773)) (node (lf 9076843046387410583718) (lf 1022431475360464928) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1216014781350232070) (lf 3342687) (lf 8191291214212866113584) (lf 1216014781350232070)) (node (lf 1071961176731369614) (lf 9371756731943835041836) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 52232104501263) (lf 1026932873280389196) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315497005) (lf 140750239850558) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972893717) (lf 819749699241558060) (lf 1153040265822011472) (lf 5972893717)) (node (lf 93696104730989123407855654) (lf 8855256909476329340980) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 186922882859028) (lf 9298167939321234718810) (lf 186922882859028) (lf 186922882859028)) (node (lf 2023635) (lf 1153035863212032012) (lf 2023635) (lf 2023635))) (node (node (lf 12819030159) (lf 927843783054671879) (lf 12819030159) (lf 12819030159)) (node (lf 4228341815) (lf 7600896327959819272246) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401457250336) (lf 1022405085873045518) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 141304291885296) (lf 8191210134026410508308) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1253511) (lf 3350935) (lf 1153040262600785952) (lf 1253511)) (node (lf 15637815465) (lf 1144034161180262490) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 139650460008506) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642281) (lf 1022439172210409508) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9731956877) (lf 3457383) (lf 1153029269094957112) (lf 9731956877)) (node (lf 132503030833297) (lf 9297996777246626889772) (lf 132503030833297) (lf 132503030833297)) (node (lf 8191291231262545068174) (lf 131955220676686) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927759) (lf 1022435876628267088) (lf 7449927759) (lf 7449927759))) (node (node (lf 1270046982567772170) (lf 94566926450732) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 135801968320663) (lf 8043699249423435006004) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696389844702937114) (lf 1026943868396666976) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8523800631) (lf 1153011674090078222) (lf 8523800631) (lf 8523800631))) (node (node (lf 1843361) (lf 1144016568389681159) (lf 1843361) (lf 1843361)) (node (lf 516129) (lf 8855355989767643299894) (lf 516129) (lf 516129)) (node (lf 123709890896033) (lf 1022401787740766228) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227913) (lf 7231916392896497319958) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548883) (lf 3162391) (lf 6493974574551758274586) (lf 548883)) (node (lf 88255274378863047984037892) (lf 13825531982) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5167947843) (lf 8855419040162426601526) (lf 5167947843) (lf 5167947843)) (node (lf 59930430971973) (lf 1022418280549646358) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 2885902347) (lf 3490125) (lf 7674674288259443916838) (lf 2885902347)) (node (lf 3288703013) (lf 126452897874022) (lf 3288703013) (lf 3288703013)) (node (lf 8043708269824413548682) (lf 9372026955618059157562) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 909387) (lf 1022431476434206768) (lf 909387) (lf 909387))) (node (node (lf 14161191059) (lf 3375481) (lf 8560262132181328658494) (lf 14161191059)) (node (lf 1482805) (lf 138550008840236) (lf 1482805) (lf 1482805)) (node (lf 132505178595529) (lf 123159932829786) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312604388730732592) (lf 1044959923018727518) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14832328853) (lf 98964099989511) (lf 14832328853) (lf 14832328853)) (node (lf 101717040857240) (lf 138550545711156) (lf 101717040857240) (lf 101717040857240)) (node (lf 16980386013) (lf 1144040757646000230) (lf 16980386013) (lf 16980386013)) (node (lf 2056379) (lf 990900779202691086) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597603) (lf 3178789) (lf 7010555469509138186272) (lf 1597603)) (node (lf 10847144912192706764806) (lf 15301910628) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12027628456416746422278) (lf 1144014369366933558) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 65427989127239) (lf 1022431474957811738) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 9887797121270329483268) (lf 3277145) (lf 7969849220534656024624) (lf 9887797121270329483268)) (node (lf 12819243179) (lf 6715425585324827770924) (lf 12819243179) (lf 12819243179)) (node (lf 8707854109071898132676) (lf 138552156323916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1663147) (lf 120958628094008) (lf 1663147) (lf 1663147))) (node (node (lf 1252013892092182534) (lf 3383707) (lf 140752253911108) (lf 1252013892092182534)) (node (lf 828761849185206420) (lf 9372026947921477763116) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 745555) (lf 138553766936676) (lf 745555) (lf 745555)) (node (lf 9445818463007429755056) (lf 7010555458514021908492) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10805764239) (lf 1026920779659116598) (lf 10805764239) (lf 10805764239)) (node (lf 483381) (lf 1026919679140855860) (lf 483381) (lf 483381)) (node (lf 140202699612367) (lf 1022424876948422668) (lf 140202699612367) (lf 140202699612367)) (node (lf 141304358953151) (lf 6493974571253223391252) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1237127) (lf 3277107) (lf 7969849211738563002400) (lf 1237127)) (node (lf 7046766629) (lf 17046683655) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 8486430117691059191866) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755045) (lf 1044959918857977888) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695887) (lf 3473761) (lf 999920075367235632) (lf 1695887)) (node (lf 62125695672361) (lf 8043600165833586163756) (lf 62125695672361) (lf 62125695672361)) (node (lf 100949364644900102929432590) (lf 1035940072535146572) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177901) (lf 1022435875822960708) (lf 16175177901) (lf 16175177901))) (node (node (lf 10268893333) (lf 918828890909671468) (lf 1153049061915164752) (lf 10268893333)) (node (lf 101717107957927) (lf 7527109350565335220276) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901657) (lf 1026940569861783642) (lf 8120901657) (lf 8120901657)) (node (lf 1859763) (lf 5903624714399380570126) (lf 1859763) (lf 1859763))) (node (node (lf 855771900466610318) (lf 981886982274367546) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 12819325111) (lf 8412553067204515938358) (lf 12819325111) (lf 12819325111)) (node (lf 141302345490653) (lf 1022418280012775438) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304157569248) (lf 8191291198819703324692) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 1253509) (lf 3547567) (lf 1153049058693939232) (lf 1253509)) (node (lf 3959791659) (lf 1144037459110920199) (lf 3959791659) (lf 3959791659)) (node (lf 8560262142083443769540) (lf 8855419042361449857082) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404901) (lf 1022418281623388198) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11879456909) (lf 3359083) (lf 1153035866164822072) (lf 11879456909)) (node (lf 3959857203) (lf 8265060173910305767468) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092016033906830) (lf 8855419053356566134862) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 1044959922079203408) (lf 16175194319) (lf 16175194319))) (node (node (lf 10404369013426299748362) (lf 1144008872278605868) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 9076626847213796245654) (lf 9298077846437966217268) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350219) (lf 1080987063925211232) (lf 122610379350219) (lf 122610379350219)) (node (lf 16577781943) (lf 7010555459613533536270) (lf 16577781943) (lf 16577781943))) (node (node (lf 2885984291) (lf 13691314252) (lf 2885984291) (lf 2885984291)) (node (lf 466993) (lf 113261912113206) (lf 466993) (lf 466993)) (node (lf 141302345375905) (lf 1022413882368851988) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178765) (lf 8191147084731138834454) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3293463) (lf 7674638252865355120666) (lf 1204357)) (node (lf 125906229436579) (lf 1035941173053407310) (lf 125906229436579) (lf 125906229436579)) (node (lf 6778626117) (lf 8412724203990356328502) (lf 6778626117) (lf 6778626117)) (node (lf 13134568226422340206628) (lf 1022435872735952918) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 11476770955) (lf 3211601) (lf 1153025969352065062) (lf 11476770955)) (node (lf 90673421184014633310388236) (lf 1144040758115811430) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12249124497688531386436) (lf 113263388508236) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 614443) (lf 1022439173015715888) (lf 614443) (lf 614443))) (node (node (lf 12013756563) (lf 3473785) (lf 7674737355146901635140) (lf 12013756563)) (node (lf 3825639461) (lf 8855419034664868462636) (lf 3825639461) (lf 3825639461)) (node (lf 123709085556937) (lf 14630715482) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419347153) (lf 140754334580840) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14832377997) (lf 1144013269854748679) (lf 14832377997) (lf 14832377997)) (node (lf 1531963) (lf 8486484157588052852788) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 1144052852273938552) (lf 53332690034767) (lf 53332690034767)) (node (lf 1153060609606975724) (lf 8560226076996030562318) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 303109) (lf 3309861) (lf 7969786161343779700768) (lf 303109)) (node (lf 127005875314855) (lf 15436128358) (lf 127005875314855) (lf 127005875314855)) (node (lf 127007486189767) (lf 8043699252721969889338) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563297027211302) (lf 1022407286104293408) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11611021453) (lf 3440987) (lf 7969876242132420296752) (lf 11611021453)) (node (lf 16040468647) (lf 98967589650476) (lf 16040468647) (lf 16040468647)) (node (lf 8707854107422429315212) (lf 981896877006602316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389533805) (lf 140752723574840) (lf 8389533805) (lf 8389533805))) (node (node (lf 819738705199775878) (lf 3506559) (lf 8191327255104513048646) (lf 819738705199775878)) (node (lf 1098977826827436180) (lf 6863008549512073887796) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14698569875) (lf 138553901154406) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 7231952416195958210572) (lf 679987) (lf 679987))) (node (node (lf 14966595727) (lf 100064484589622) (lf 14966595727) (lf 14966595727)) (node (lf 8389091381) (lf 1035926878395613236) (lf 8389091381) (lf 8389091381)) (node (lf 1144037465621479630) (lf 124809334849548) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 9445881521099733975230) (lf 990879888884105236) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 335879) (lf 3408183) (lf 1153029267484344352) (lf 335879)) (node (lf 11342766245) (lf 1035947770123173978) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 9371873833230728282170) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755017) (lf 1022413883442593828) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3288473615) (lf 3391845) (lf 7305766438277950718008) (lf 3288473615)) (node (lf 7583703057) (lf 7600896322462261133356) (lf 7583703057) (lf 7583703057)) (node (lf 131406606508239) (lf 9298239989218691383372) (lf 131406606508239) (lf 131406606508239)) (node (lf 16980484301) (lf 140752723673156) (lf 16980484301) (lf 16980484301))) (node (node (lf 12416393365) (lf 11543830572) (lf 1153043564893814872) (lf 12416393365)) (node (lf 135802505339063) (lf 8264979113515059462196) (lf 135802505339063) (lf 135802505339063)) (node (lf 15034163352) (lf 9371981937213971415130) (lf 15034163352) (lf 15034163352)) (node (lf 16980549813) (lf 6789077437138304417806) (lf 16980549813) (lf 16980549813))) (node (node (lf 999903581619536014) (lf 1026922978682372154) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 17114325179) (lf 9297996782744185028662) (lf 17114325179) (lf 17114325179)) (node (lf 123710025179297) (lf 1022431474152505358) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227907) (lf 6493974572352735019030) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1384593) (lf 3260741) (lf 1153018272636338212) (lf 1384593)) (node (lf 11611234467) (lf 1080989263820882020) (lf 11611234467) (lf 11611234467)) (node (lf 6107553867) (lf 8412724206189379584058) (lf 6107553867) (lf 6107553867)) (node (lf 132506789388457) (lf 1022431475763118118) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14027202705) (lf 3285391) (lf 1153040264211398712) (lf 14027202705)) (node (lf 3691405331) (lf 8043708252224643252268) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192783) (lf 1008919574282502222) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958119) (lf 140754334384208) (lf 1958119) (lf 1958119))) (node (node (lf 1794203) (lf 837768495663366196) (lf 1794203) (lf 1794203)) (node (lf 3825655861) (lf 8265069185507607035956) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956933029675162) (lf 1035953266674679908) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66527500640313) (lf 7969786151448175050766) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3422904355) (lf 1035940073407561804) (lf 3422904355) (lf 3422904355)) (node (lf 1441185969377509408) (lf 9298086854736732602422) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 9445746397716005126304) (lf 1022425976996937748) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3293453) (lf 7969822184643240591382) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 90119) (lf 3260687) (lf 7969885235038023893014) (lf 90119)) (node (lf 8338730055520019054755) (lf 1135019265209892940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 126456051843126) (lf 13624713411) (lf 13624713411)) (node (lf 811075) (lf 1044959918052671508) (lf 811075) (lf 811075))) (node (node (lf 7379454317793767374980) (lf 3260743) (lf 8560262117887677497380) (lf 7379454317793767374980)) (node (lf 1400971) (lf 1135032459349426276) (lf 1400971) (lf 1400971)) (node (lf 14698520779) (lf 8486529196882861523002) (lf 14698520779) (lf 14698520779)) (node (lf 1080992019110232232) (lf 140752723427366) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 3422724115) (lf 3482023) (lf 8191237178713918963774) (lf 3422724115)) (node (lf 12148170899) (lf 9298086849239174463532) (lf 12148170899) (lf 12148170899)) (node (lf 101553901283135817486237712) (lf 9298185947122674466894) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856913489) (lf 140754334449752) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14698111123) (lf 12080701492) (lf 14698111123) (lf 14698111123)) (node (lf 8120639529) (lf 9298086853637220974644) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218715) (lf 9372026978707803340900) (lf 139103322218715) (lf 139103322218715)) (node (lf 1024123) (lf 1153022669206519822) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335431) (lf 3277083) (lf 1153025968546758682) (lf 1335431)) (node (lf 8412526037914533249156) (lf 1144027563976278094) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412634141899923931268) (lf 1026920778652483638) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134705543946405) (lf 1022405086678351898) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 13624369291) (lf 3391829) (lf 7674674293757002055728) (lf 13624369291)) (node (lf 792728653582860428) (lf 1144046255808168048) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713566560397) (lf 9371873843126332932172) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941675) (lf 1022424879901212728) (lf 1941675) (lf 1941675))) (node (node (lf 3556974613) (lf 3391869) (lf 8191291225207982391364) (lf 3556974613)) (node (lf 101716973740197) (lf 8486511174787770613804) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855446076609906966728) (lf 131956428636256) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132506789224625) (lf 1153002877862707212) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 120957017735308) (lf 918834388602028086) (lf 120957017735308) (lf 120957017735308)) (node (lf 34638576050203) (lf 8412724202890844700724) (lf 34638576050203) (lf 34638576050203)) (node (lf 1576329145255452750) (lf 1022405085738827788) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 14093884496544902529118) (lf 140752253468686) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1613957) (lf 3260711) (lf 7305739403486046912544) (lf 1613957)) (node (lf 8486322021408760414342) (lf 1089656) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035941177416278150) (lf 918836586618650682) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9076870068535266394310) (lf 1022421579755667488) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1215980696489771014) (lf 3244383) (lf 8191246178216592326704) (lf 1215980696489771014)) (node (lf 855780697633505422) (lf 8855247897879028072492) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 44535523106831) (lf 9371954907919625748556) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693613) (lf 1022435875420307518) (lf 7315693613) (lf 7315693613))) (node (node (lf 5972893719) (lf 138547525812229) (lf 1153049061244076102) (lf 5972893719)) (node (lf 34638441930775) (lf 8264961099116549947444) (lf 34638441930775) (lf 34638441930775)) (node (lf 186922882973764) (lf 16912449656) (lf 186922882973764) (lf 186922882973764)) (node (lf 2007251) (lf 8560172032700990390284) (lf 2007251) (lf 2007251))) (node (node (lf 12819062927) (lf 1144014369836744758) (lf 12819062927) (lf 12819062927)) (node (lf 8389042221) (lf 1144013269855305780) (lf 8389042221) (lf 8389042221)) (node (lf 53332287299617) (lf 1022398488803180558) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304358904033) (lf 990893083023835156) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 598057) (lf 3522875) (lf 1153035864554209312) (lf 598057)) (node (lf 12416524453) (lf 1135026961791287386) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 131953878499386) (lf 15638012103) (lf 15638012103)) (node (lf 66527500738633) (lf 1022431475628900388) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288604689) (lf 3359079) (lf 1153025970560024632) (lf 3288604689)) (node (lf 16174686377) (lf 8486340038001930223660) (lf 16174686377) (lf 16174686377)) (node (lf 122609439662223) (lf 119860592590926) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523751535) (lf 1044959921408114758) (lf 8523751535) (lf 8523751535))) (node (node (lf 1269787) (lf 1035922481355735084) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 9371783757939645825076) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 9372081016405773746266) (lf 52232909840411) (lf 52232909840411)) (node (lf 8121147495) (lf 6789122473134578204686) (lf 8121147495) (lf 8121147495))) (node (node (lf 1297089471455625232) (lf 1135009369739460666) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 2089151) (lf 8265060179407863906358) (lf 2089151) (lf 2089151)) (node (lf 141302345474265) (lf 140752723230734) (lf 141302345474265) (lf 141302345474265)) (node (lf 3383707) (lf 1153011674626949142) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286731) (lf 3227925) (lf 1153040261929697302) (lf 286731)) (node (lf 55528894308389) (lf 1144026463994478599) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161633475) (lf 139650191573046) (lf 14161633475) (lf 14161633475)) (node (lf 1859779) (lf 1022407285433204758) (lf 1859779) (lf 1859779))) (node (node (lf 2885787659) (lf 3391821) (lf 7231916401692590342182) (lf 2885787659)) (node (lf 26941055131661) (lf 1080990363332509798) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893197963) (lf 9371972912422530613306) (lf 13893197963) (lf 13893197963)) (node (lf 893003) (lf 1022424879364341808) (lf 893003) (lf 893003))) (node (node (lf 10134659219) (lf 3424627) (lf 1153035866567475262) (lf 10134659219)) (node (lf 12550824099) (lf 126455380754476) (lf 12550824099) (lf 12550824099)) (node (lf 132505178595533) (lf 9298239990318203011150) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510992432) (lf 17181671523) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805797005) (lf 1035926879402246196) (lf 10805797005) (lf 10805797005)) (node (lf 101717107974297) (lf 125356405981236) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980353243) (lf 9298240003512342544486) (lf 16980353243) (lf 16980353243)) (node (lf 2072827) (lf 7674728318260832927758) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597579) (lf 3277089) (lf 140752253567002) (lf 1597579)) (node (lf 10846928731713944436742) (lf 15033475168) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1630279) (lf 9371981917422762115126) (lf 1630279) (lf 1630279)) (node (lf 9003056068993060733092) (lf 1022418280818081818) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9887797105876965343236) (lf 3178841) (lf 1153022671488221232) (lf 9887797105876965343236)) (node (lf 1062944631225090188) (lf 1144052852743716988) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510062301325) (lf 126457528238156) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859787) (lf 1022435875017654328) (lf 1859787) (lf 1859787))) (node (node (lf 810731505810817156) (lf 3506557) (lf 8560262135479863541828) (lf 810731505810817156)) (node (lf 134702591025317) (lf 9371972904725949218860) (lf 134702591025317) (lf 134702591025317)) (node (lf 8855446076609906933904) (lf 126459138850916) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8892402629997261095088) (lf 6493974566855176880140) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10805797007) (lf 981884783385329718) (lf 10805797007) (lf 10805797007)) (node (lf 1126004372998013082) (lf 9371954894725486215220) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 140202833862863) (lf 1130500272888872972) (lf 140202833862863) (lf 140202833862863)) (node (lf 115457101795695841518534718) (lf 7969669061156398088212) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 319495) (lf 3522861) (lf 8191183119025716002848) (lf 319495)) (node (lf 3825541159) (lf 16912449543) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 8043708259921224646714) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 1022435873407041568) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1171595) (lf 3375457) (lf 1153035865627951152) (lf 1171595)) (node (lf 1071961176731336846) (lf 6863008545114027376684) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100949364644900102929465414) (lf 9298185946023162839116) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177957) (lf 140752723623998) (lf 16175177957) (lf 16175177957))) (node (node (lf 3825475609) (lf 837764092583575557) (lf 999920077514719312) (lf 3825475609)) (node (lf 93696104730989123407855638) (lf 819754096281436212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 9371954915616207143002) (lf 1777753) (lf 1777753)) (node (lf 2023603) (lf 8560262104693537964044) (lf 2023603) (lf 2023603))) (node (node (lf 14966513807) (lf 927843786880041018) (lf 14966513807) (lf 14966513807)) (node (lf 8523341883) (lf 102266795671606) (lf 8523341883) (lf 8523341883)) (node (lf 1585320401054597152) (lf 1022407284896333838) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 141304291885280) (lf 1153025968144105492) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1384583) (lf 3408193) (lf 999920074293493792) (lf 1384583)) (node (lf 15637881001) (lf 1026943867054456839) (lf 15637881001) (lf 15637881001)) (node (lf 14564335817) (lf 8265123232001670463546) (lf 14564335817) (lf 14564335817)) (node (lf 108807456308923179341512744) (lf 1044959919126413348) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10805715087) (lf 3228009) (lf 1153030368606601272) (lf 10805715087)) (node (lf 1080961228892078224) (lf 9371783753541599313964) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8781587041621250719886) (lf 13825409102) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735119) (lf 120960238510160) (lf 8523735119) (lf 8523735119))) (node (node (lf 1270064574753816586) (lf 94567060668460) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 7010591510958326464662) (lf 8265060178308352278580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696388194831515674) (lf 8855473106447699329120) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 7986798647) (lf 6494001589552452780046) (lf 7986798647) (lf 7986798647))) (node (node (lf 15100813465) (lf 1144016568994218042) (lf 15100813465) (lf 15100813465)) (node (lf 4228325425) (lf 918834387595395126) (lf 4228325425) (lf 4228325425)) (node (lf 141302345474209) (lf 1022405086275698708) (lf 141302345474209) (lf 141302345474209)) (node (lf 3260681) (lf 7305703369191469744150) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548899) (lf 3211543) (lf 1153009475872096282) (lf 548899)) (node (lf 88255274414891845003001860) (lf 981897977524863054) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6778560579) (lf 981884782378696758) (lf 6778560579) (lf 6778560579)) (node (lf 59930430971941) (lf 1022424877619511318) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 5033385995) (lf 3359055) (lf 8560118003799113007142) (lf 5033385995)) (node (lf 26941055082509) (lf 1135033558861054054) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1135009369001230394) (lf 1679437) (lf 1679437)) (node (lf 909355) (lf 1130517867491098672) (lf 909355) (lf 909355))) (node (node (lf 10403111059) (lf 3408249) (lf 1153040264614051902) (lf 10403111059)) (node (lf 31339638579237) (lf 139649520484396) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353743) (lf 125358956118106) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074449) (lf 140752387334238) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14832328845) (lf 1135006071204577332) (lf 14832328845) (lf 14832328845)) (node (lf 833265998702641304) (lf 139650057355316) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 16980353229) (lf 9372081023002843512934) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 1153030365788028942) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 7231916398394055458848) (lf 7158066364012550996100)) (node (lf 10847144912192639614982) (lf 15301640199) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217785703672605851654) (lf 9372080996614564446262) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 1022435873004388378) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9731940491) (lf 3342681) (lf 8191210149419573297200) (lf 9731940491)) (node (lf 11879669903) (lf 6862999537914772619308) (lf 11879669903) (lf 11879669903)) (node (lf 8117504253868195217548) (lf 139651667968076) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023323630321834) (lf 1022439173552586808) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1252030384833748998) (lf 3408255) (lf 990906280519008326) (lf 1252030384833748998)) (node (lf 1098979476296319140) (lf 1135001672419835948) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 679955) (lf 139653278580836) (lf 679955) (lf 679955)) (node (lf 974947) (lf 7674638245168773726220) (lf 974947) (lf 974947))) (node (node (lf 12819112087) (lf 1035927978913873974) (lf 12819112087) (lf 12819112087)) (node (lf 483373) (lf 9298185932829023305780) (lf 483373) (lf 483373)) (node (lf 14967070927) (lf 1022425976460066828) (lf 14967070927) (lf 14967070927)) (node (lf 141304358756543) (lf 7305631310497920057364) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1368199) (lf 3309875) (lf 990896382364074016) (lf 1368199)) (node (lf 3825606697) (lf 17046757502) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 8855364999165921312826) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498665) (lf 140752723378208) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1187857) (lf 3490145) (lf 140752253747248) (lf 1187857)) (node (lf 3288702993) (lf 8264961094718503436332) (lf 3288702993) (lf 3288702993)) (node (lf 122609573945547) (lf 9298194953222417596492) (lf 122609573945547) (lf 122609573945547)) (node (lf 16980484325) (lf 124809335308356) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805780631) (lf 927836090164428844) (lf 999920078051590232) (lf 10805780631)) (node (lf 101717107957911) (lf 7600896326860307644468) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900407449987383320) (lf 9298185953719744233562) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1728691) (lf 8191020979543525720078) (lf 1728691) (lf 1728691))) (node (node (lf 999887088542466190) (lf 981886982408585274) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12819325111) (lf 8486340043499488362550) (lf 12819325111) (lf 12819325111)) (node (lf 123710025212065) (lf 1022421578547707918) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162371) (lf 8560262109091584475156) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1384581) (lf 3359043) (lf 1153012775078117412) (lf 1384581)) (node (lf 3959775267) (lf 1144037459715145824) (lf 3959775267) (lf 3959775267)) (node (lf 1663051) (lf 981886981401952314) (lf 1663051) (lf 1663051)) (node (lf 128108608659657) (lf 1022421580158320678) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14026940557) (lf 3391851) (lf 990910677626060856) (lf 14026940557)) (node (lf 3557187619) (lf 918828890037256236) (lf 3557187619) (lf 3557187619)) (node (lf 1712209) (lf 981897976518230094) (lf 1712209) (lf 1712209)) (node (lf 1974511) (lf 140751447810128) (lf 1974511) (lf 1974511))) (node (node (lf 1269907) (lf 1144008872412823596) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651826838) (lf 9371864822732938641460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610379350171) (lf 9298240000213807661152) (lf 122610379350171) (lf 122610379350171)) (node (lf 66528440295513) (lf 7231916388498450808846) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3422855203) (lf 981896878013235276) (lf 3422855203) (lf 3422855203)) (node (lf 466977) (lf 8043708257722201391158) (lf 466977) (lf 466977)) (node (lf 9445746397716005191888) (lf 1022418280415428628) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3195149) (lf 1153018271696814102) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3326231) (lf 7969786158045244817434) (lf 1335429)) (node (lf 99517413531813) (lf 1080977169192976462) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 8486511180285328752694) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134568224772871192612) (lf 124809334931478) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 13624254603) (lf 3244369) (lf 1153030367398641702) (lf 13624254603)) (node (lf 97318390292621) (lf 1144040757645852679) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827885064449117683724) (lf 8412643151291691417676) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 109412288176133264657432618) (lf 1044959919931719728) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14161240211) (lf 3506553) (lf 8191246189211708604484) (lf 14161240211)) (node (lf 3825639445) (lf 981879284820557868) (lf 3825639445) (lf 3825639445)) (node (lf 132506252353741) (lf 138553095848026) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419347121) (lf 5903597691702104670220) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14832279693) (lf 1144013270459334708) (lf 14832279693) (lf 14832279693)) (node (lf 4228341803) (lf 8855419039062914973748) (lf 4228341803) (lf 4228341803)) (node (lf 69825498701915) (lf 1022395190134030348) (lf 69825498701915) (lf 69825498701915)) (node (lf 1153060609606975708) (lf 1153035863346249742) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 565253) (lf 3326245) (lf 990888685782564896) (lf 565253)) (node (lf 12282290339) (lf 15436144742) (lf 12282290339) (lf 12282290339)) (node (lf 127007486173379) (lf 8265060181606887161914) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805324288167) (lf 1022408385615937568) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112711552868493) (lf 3473755) (lf 8191237171017337569328) (lf 112711552868493)) (node (lf 12819243151) (lf 8043591158634331406380) (lf 12819243151) (lf 12819243151)) (node (lf 8707854109071898083468) (lf 9371927886321861476428) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194637) (lf 1022424880303865918) (lf 7584194637) (lf 7584194637))) (node (node (lf 1253401) (lf 3539327) (lf 1153040265150922822) (lf 1253401)) (node (lf 1098979476296204436) (lf 7527091336166825705524) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 119860928987282) (lf 139653412798566) (lf 119860928987282) (lf 119860928987282)) (node (lf 13651140118577370775602) (lf 1153022669072302092) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14966841505) (lf 100063611633671) (lf 14966841505) (lf 14966841505)) (node (lf 8389091373) (lf 9371981916323250487348) (lf 8389091373) (lf 8389091373)) (node (lf 1843297) (lf 1022439170599796748) (lf 1843297) (lf 1843297)) (node (lf 9445881521099197104318) (lf 1153009475469443092) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 204817) (lf 3424567) (lf 7969885240535582031904) (lf 204817)) (node (lf 11879653543) (lf 1080983766262743130) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 119859250413626) (lf 7047159881) (lf 7047159881)) (node (lf 66527500754985) (lf 1022418281489170468) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5435957263) (lf 3424613) (lf 7674701319752812838968) (lf 5435957263)) (node (lf 11216124826914660876304) (lf 102266124582956) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609573945487) (lf 9372026965513663807564) (lf 122609573945487) (lf 122609573945487)) (node (lf 16980484269) (lf 1022431477910601798) (lf 16980484269) (lf 16980484269))) (node (node (lf 14563877013) (lf 981879285692973100) (lf 140752388325470) (lf 14563877013)) (node (lf 101717107859607) (lf 8412553066105004310580) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564262040) (lf 9298239996915272777818) (lf 14564262040) (lf 14564262040)) (node (lf 16443547829) (lf 7969669057857863204878) (lf 16443547829) (lf 16443547829))) (node (node (lf 999903581216882830) (lf 1080966174076698682) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 17114325179) (lf 9371783759039157452854) (lf 17114325179) (lf 17114325179)) (node (lf 141302345490641) (lf 1022435872199081998) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260675) (lf 7305631311597431685142) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1646737) (lf 3293509) (lf 7231952429390097743908) (lf 1646737)) (node (lf 12550774955) (lf 1080989263955099748) (lf 12550774955) (lf 12550774955)) (node (lf 6107521091) (lf 8855446063959214129210) (lf 6107521091) (lf 6107521091)) (node (lf 1080992019110461640) (lf 1022435873809694758) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7674638256168252850316) (lf 3375473) (lf 999920075904106552) (lf 7674638256168252850316)) (node (lf 92484965266054652776169490) (lf 8265069181109560524844) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 62127843434513) (lf 9298167932724164952142) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718415) (lf 124809335472216) (lf 17114718415) (lf 17114718415))) (node (node (lf 12550627475) (lf 837768495797583924) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136309) (lf 8412643138097551884340) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029609626) (lf 9298194966416557129828) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1693419988264484952) (lf 8191147080333092323342) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 87650737709102135901454371) (lf 1035940073541779532) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1597507) (lf 9371873831031705026614) (lf 1597507) (lf 1597507)) (node (lf 9445746397715736690848) (lf 1022431474555158548) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3326221) (lf 7674701301061115166742) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 155655) (lf 3326223) (lf 1153030366324899862) (lf 155655)) (node (lf 1351717) (lf 1135019265344110668) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 131953610063926) (lf 14161584323) (lf 14161584323)) (node (lf 811043) (lf 140752723279892) (lf 811043) (lf 811043))) (node (node (lf 1138699) (lf 3293511) (lf 999920074561929252) (lf 1138699)) (node (lf 12550758563) (lf 1135032459483644004) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 8855464078357723643962) (lf 13758980235) (lf 13758980235)) (node (lf 1080992018976014504) (lf 140754334040102) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1812127763) (lf 3506545) (lf 990900782423916606) (lf 1812127763)) (node (lf 12550856883) (lf 119858310889516) (lf 12550856883) (lf 12550856883)) (node (lf 101553901350691461298454544) (lf 1035941172046774350) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856913457) (lf 122060555444318) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14698111115) (lf 981883683739484212) (lf 14698111115) (lf 14698111115)) (node (lf 8120639513) (lf 9371873829932193398836) (lf 8120639513) (lf 8120639513)) (node (lf 15101305051) (lf 1135032458745413732) (lf 15101305051) (lf 15101305051)) (node (lf 1040507) (lf 990896381156114446) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597575) (lf 3178785) (lf 1153035864151556122) (lf 1597575)) (node (lf 8412526040113556504708) (lf 1144027564110495822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026930679425286276) (lf 9371972910223507357750) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041039229124) (lf 1022407285701640218) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7453250302387237781643) (lf 3424597) (lf 7969822198936891752496) (lf 7453250302387237781643)) (node (lf 1062946280693907620) (lf 138547525812344) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121509793849485) (lf 119860458373196) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958115) (lf 1022425979412856888) (lf 1958115) (lf 1958115))) (node (node (lf 10182836929063844724740) (lf 3416479) (lf 8560226106682844512324) (lf 10182836929063844724740)) (node (lf 101716973740181) (lf 8855446056262632734764) (lf 101716973740181) (lf 101716973740181)) (node (lf 8265082710607389065360) (lf 15033368672) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303419117745) (lf 6493929530858903093260) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 120956615032972) (lf 927841587856785462) (lf 120956615032972) (lf 120956615032972)) (node (lf 94905178124557991190806554) (lf 8486511179185817124916) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025195727) (lf 1022407284762116108) (lf 123710025195727) (lf 123710025195727)) (node (lf 14093884496544902529086) (lf 1153043559927758862) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1105927) (lf 3309863) (lf 7674674284960909033504) (lf 1105927)) (node (lf 1384489) (lf 983047) (lf 1384489) (lf 1384489)) (node (lf 1035941177349128326) (lf 9298077849736501100602) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394278) (lf 1022424878290599968) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9961593089371192508422) (lf 3277151) (lf 1153030368069730352) (lf 9961593089371192508422)) (node (lf 1071961176731369638) (lf 810742498980167724) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 61029271347279) (lf 8486529206778466173004) (lf 61029271347279) (lf 61029271347279)) (node (lf 8389501005) (lf 1022439173955239998) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214797333) (lf 810742499852582956) (lf 990910679236673616) (lf 2214797333)) (node (lf 31339772698647) (lf 8412535051706494795828) (lf 31339772698647) (lf 31339772698647)) (node (lf 186922882973716) (lf 17046683768) (lf 186922882973716) (lf 186922882973716)) (node (lf 2007219) (lf 1153030365653811212) (lf 2007219) (lf 2007219))) (node (node (lf 14966546575) (lf 1144014369970962486) (lf 14966546575) (lf 14966546575)) (node (lf 1423205655862738988) (lf 9372080995515052818484) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 1585320401457315920) (lf 1022399588314824718) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304224686305) (lf 1153022669609173012) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 79791760605869320014184452) (lf 3244349) (lf 990910676015448096) (lf 79791760605869320014184452)) (node (lf 15637749925) (lf 1135026961925505114) (lf 15637749925) (lf 15637749925)) (node (lf 14027399365) (lf 12483231802) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738601) (lf 1022435873675477028) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5436088337) (lf 3408231) (lf 7969876246530466807864) (lf 5436088337)) (node (lf 16174686353) (lf 8855274919476792344620) (lf 16174686353) (lf 16174686353)) (node (lf 131406606491791) (lf 123159127523406) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584211023) (lf 140752723689542) (lf 7584211023) (lf 7584211023))) (node (node (lf 50031738707987) (lf 1080958477495304236) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015642742935) (lf 7600977391653600460852) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696389844703002698) (lf 8486529217773582450784) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 8121147447) (lf 7674566188674247294990) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319065) (lf 1144016568389681157) (lf 1319065) (lf 1319065)) (node (lf 516153) (lf 8412634131997808754742) (lf 516153) (lf 516153)) (node (lf 123709890961569) (lf 140754333843470) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178761) (lf 7674593214670058078230) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548875) (lf 3277077) (lf 140752253534230) (lf 548875)) (node (lf 55528894341157) (lf 1144026464598868044) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 8412697182392592056374) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859747) (lf 1022408384944848918) (lf 1859747) (lf 1859747))) (node (node (lf 1812062219) (lf 3440973) (lf 8560081975002093977638) (lf 1812062219)) (node (lf 3020251173) (lf 1080990363466727526) (lf 3020251173) (lf 3020251173)) (node (lf 14698504387) (lf 9298194943326812946490) (lf 14698504387) (lf 14698504387)) (node (lf 892971) (lf 1130511270421233712) (lf 892971) (lf 892971))) (node (node (lf 10403094675) (lf 3506547) (lf 990910678028714046) (lf 10403094675)) (node (lf 12550824083) (lf 131952938975276) (lf 12550824083) (lf 12550824083)) (node (lf 114912858316945) (lf 1135020364117508174) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312605488510795824) (lf 17181728988) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14832378011) (lf 1080962875676033076) (lf 14832378011) (lf 14832378011)) (node (lf 833265998702641304) (lf 131953475846196) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 139103322218701) (lf 9372026979807314968678) (lf 139103322218701) (lf 139103322218701)) (node (lf 2089211) (lf 8191237152325639897102) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335443) (lf 3326241) (lf 7969741125347505913888) (lf 1335443)) (node (lf 10847144904496058220550) (lf 15033171975) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 56630151028807) (lf 9372026953419035902006) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003074083391570215076) (lf 1022424877887946778) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017446539126980612) (lf 3211609) (lf 7305766433879904206896) (lf 81000834017446539126980612)) (node (lf 1062946280693858444) (lf 1144052852273938439) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121509793800333) (lf 131955086458956) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859755) (lf 120958627897400) (lf 1859755) (lf 1859755))) (node (node (lf 1237015) (lf 3539325) (lf 1153040265016705092) (lf 1237015)) (node (lf 134702591025301) (lf 9298194935630231552044) (lf 134702591025301) (lf 134702591025301)) (node (lf 8855446076609772716176) (lf 131956697071716) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9445818464107209818288) (lf 7674566187574735667212) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12819112091) (lf 1008906381149601846) (lf 12819112091) (lf 12819112091)) (node (lf 1126002723126591642) (lf 8486529193584326639668) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101321423) (lf 1022418279878557708) (lf 15101321423) (lf 15101321423)) (node (lf 141304358953199) (lf 1153003977911222292) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 581639) (lf 3309873) (lf 1153022670414479392) (lf 581639)) (node (lf 7046766631) (lf 16912539772) (lf 7046766631) (lf 7046766631)) (node (lf 5973286983) (lf 8265069188806141919290) (lf 5973286983) (lf 5973286983)) (node (lf 1908841) (lf 124809335013408) (lf 1908841) (lf 1908841))) (node (node (lf 13892706443) (lf 3408225) (lf 8191327243009885143088) (lf 13892706443)) (node (lf 1071961176328683662) (lf 7527091331768779194412) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100949364581849158054887438) (lf 9371972922318135263308) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980517101) (lf 1022425980218163268) (lf 16980517101) (lf 16980517101))) (node (node (lf 5972959257) (lf 837764097616855084) (lf 140752254009424) (lf 5972959257)) (node (lf 93696104730989123407757334) (lf 9297978767246163886132) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120967257) (lf 8486529214475047567450) (lf 8120967257) (lf 8120967257)) (node (lf 2056419) (lf 1153040261258608652) (lf 2056419) (lf 2056419))) (node (node (lf 14966841495) (lf 12483338298) (lf 14966841495) (lf 14966841495)) (node (lf 8523341879) (lf 8043618185729653817398) (lf 8523341879) (lf 8523341879)) (node (lf 123710025212121) (lf 1022408384407977998) (lf 123710025212121) (lf 123710025212121)) (node (lf 1157564759124345056) (lf 8191246162823429537812) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1646727) (lf 3440961) (lf 1044956070567280672) (lf 1646727)) (node (lf 1400875) (lf 1035951068658057312) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 8412697184591615311930) (lf 15638077641) (lf 15638077641)) (node (lf 108807751456828358694338600) (lf 140752723410980) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11879456911) (lf 3260777) (lf 7969930289725995352120) (lf 11879456911)) (node (lf 1466419) (lf 112161729380396) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 138552290541646) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194343) (lf 124809335406672) (lf 16175194343) (lf 16175194343))) (node (node (lf 1270064576834265106) (lf 1135001673023848492) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9076653869361651925158) (lf 8412634130898297126964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825607806998102042) (lf 9298194964217533874272) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17114783975) (lf 7674593210272011567118) (lf 17114783975) (lf 17114783975))) (node (node (lf 15100813465) (lf 927853682484691020) (lf 15100813465) (lf 15100813465)) (node (lf 4228325409) (lf 9298077847537477845046) (lf 4228325409) (lf 4228325409)) (node (lf 141302345441489) (lf 1022407285298987028) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293449) (lf 7674638250666331865110) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227927) (lf 7231916395095520575514) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 1008919575289135182) (lf 99517413499043) (lf 99517413499043)) (node (lf 5167980613) (lf 9298140897932261146678) (lf 5167980613) (lf 5167980613)) (node (lf 57731139018789) (lf 1022425977131155478) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9597722763) (lf 3457359) (lf 1153022670817132582) (lf 9597722763)) (node (lf 3288702989) (lf 1135033558995271782) (lf 3288702989) (lf 3288702989)) (node (lf 44535388872717) (lf 1144016568390189114) (lf 44535388872717) (lf 44535388872717)) (node (lf 811083) (lf 1022435874480783408) (lf 811083) (lf 811083))) (node (node (lf 12013723795) (lf 3424633) (lf 999920076306759742) (lf 12013723795)) (node (lf 3557187605) (lf 8412697176895033917484) (lf 3557187605) (lf 3557187605)) (node (lf 123709085573265) (lf 126458467762266) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419363537) (lf 140752723886174) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10805747853) (lf 1144013269854748677) (lf 10805747853) (lf 10805747853)) (node (lf 101717040758936) (lf 8265123228703135580212) (lf 101717040758936) (lf 101717040758936)) (node (lf 1135030266232520908) (lf 1135039055815180400) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 208915598884972) (lf 7969930266636251168782) (lf 208915598884972) (lf 208915598884972)))) (node (node (node (lf 106501) (lf 3227941) (lf 7305703374689027883040) (lf 106501)) (node (lf 12282306727) (lf 15301927012) (lf 12282306727) (lf 12282306727)) (node (lf 12027736542807803314182) (lf 7600977394952135344186) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108203214782563847118798918) (lf 124809334964250) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11610988683) (lf 3359067) (lf 1153025970023153712) (lf 11610988683)) (node (lf 12819243175) (lf 7527082324569524437036) (lf 12819243175) (lf 12819243175)) (node (lf 8707800064226900869260) (lf 8412697194487219961932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 1044959920468590648) (lf 1941613) (lf 1941613))) (node (node (lf 12282175639) (lf 3441023) (lf 8560226107782356140102) (lf 12282175639)) (node (lf 1098979476296319124) (lf 1144008871808794668) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6107586579) (lf 131956831289446) (lf 6107586579) (lf 6107586579)) (node (lf 974931) (lf 7969786150348663422988) (lf 974931) (lf 974931))) (node (node (lf 14966595735) (lf 1080963975053443126) (lf 14966595735) (lf 14966595735)) (node (lf 1024059) (lf 9371972909123995729972) (lf 1024059) (lf 1024059)) (node (lf 17114587355) (lf 1022431474018287628) (lf 17114587355) (lf 17114587355)) (node (lf 9445881521099734106334) (lf 7674566191972782178324) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1630343) (lf 3424565) (lf 1153025968949411872) (lf 1630343)) (node (lf 7046832169) (lf 1026940570734198874) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 927843785873408058) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642343) (lf 140754333990944) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1140973581) (lf 3514795) (lf 1153043562209460272) (lf 1140973581)) (node (lf 7583703085) (lf 9371765739143089799212) (lf 7583703085) (lf 7583703085)) (node (lf 122609573945543) (lf 9371981929517390020684) (lf 122609573945543) (lf 122609573945543)) (node (lf 15906676941) (lf 1022439174357893188) (lf 15906676941) (lf 15906676941))) (node (node (lf 12416393367) (lf 927836090298646572) (lf 1044956074325377112) (lf 12416393367)) (node (lf 105015777091751) (lf 102266661453876) (lf 105015777091751) (lf 105015777091751)) (node (lf 15034163400) (lf 9371972930014716657754) (lf 15034163400) (lf 15034163400)) (node (lf 9224480056518695862450) (lf 1153002877996924942) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 999903581619568790) (lf 1008908580172857402) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 140200551866551) (lf 8855274924974350483510) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025179345) (lf 1022424877082640398) (lf 123710025179345) (lf 123710025179345)) (node (lf 3187075) (lf 999920073488187412) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1646725) (lf 3490115) (lf 7231916400593078714404) (lf 1646725)) (node (lf 10994520700901422022666) (lf 1035953267547095140) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5302231115) (lf 9298140900131284402234) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404841) (lf 1022424878693253158) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11879587985) (lf 3441003) (lf 8191327247407931654200) (lf 11879587985)) (node (lf 3959873587) (lf 9371864818334892130348) (lf 3959873587) (lf 3959873587)) (node (lf 53331750412365) (lf 9298140911126400680014) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 140752723771472) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269899) (lf 819754097153851444) (lf 1269899) (lf 1269899)) (node (lf 9076653868811560468630) (lf 113261777895476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 9372081019704308629600) (lf 122610245066907) (lf 122610245066907)) (node (lf 66528440295481) (lf 7305703364793423233038) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2886000675) (lf 1008918475777507404) (lf 2886000675) (lf 2886000675)) (node (lf 401441) (lf 8412643139197063512118) (lf 401441) (lf 401441)) (node (lf 8302034753247350751392) (lf 1022421578950361108) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244301) (lf 7305739397988488773654) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3162395) (lf 8191147086930162090010) (lf 1597573)) (node (lf 125906229502117) (lf 1080977169327194190) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311491) (lf 1008906380142968886) (lf 125907840311491) (lf 125907840311491)) (node (lf 134705812644037) (lf 1044959918186889238) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10403045515) (lf 3260753) (lf 1153035864956862502) (lf 10403045515)) (node (lf 95119232770189) (lf 1144040758250029158) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531386380) (lf 8855365009061525962828) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958125) (lf 140752723509296) (lf 1958125) (lf 1958125))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 1153030369411907652) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 9298140892434703007788) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556881) (lf 139652607492186) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057660081) (lf 7674485122781442850828) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 87971266199692) (lf 837769595174993974) (lf 87971266199692) (lf 87971266199692)) (node (lf 4228341787) (lf 981883682867068980) (lf 4228341787) (lf 4228341787)) (node (lf 69825498701903) (lf 1022398488668962828) (lf 69825498701903) (lf 69825498701903)) (node (lf 1153060609606910172) (lf 8191327224318187470862) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1155205) (lf 3162407) (lf 8191147090228696973344) (lf 1155205)) (node (lf 15503515811) (lf 16107217008) (lf 15503515811) (lf 15503515811)) (node (lf 927851487757353094) (lf 8412634134196832010298) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 128108608413863) (lf 1022413883174158368) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13758734477) (lf 3490139) (lf 1153029268558086192) (lf 13758734477)) (node (lf 16040583345) (lf 8264952087519248678956) (lf 16040583345) (lf 16040583345)) (node (lf 1695823) (lf 8855446073854818779212) (lf 1695823) (lf 1695823)) (node (lf 7584194605) (lf 1022425979815510078) (lf 7584194605) (lf 7584194605))) (node (node (lf 1677910037) (lf 100064618266629) (lf 999920076843630662) (lf 1677910037)) (node (lf 1499191) (lf 7600878312461798129716) (lf 1499191) (lf 1499191)) (node (lf 5973368901) (lf 16107110512) (lf 5973368901) (lf 5973368901)) (node (lf 2023669) (lf 990896381021896716) (lf 2023669) (lf 2023669))) (node (node (lf 10403111055) (lf 100064618807350) (lf 10403111055) (lf 10403111055)) (node (lf 434221) (lf 1080962874669400116) (lf 434221) (lf 434221)) (node (lf 53332690018385) (lf 1044959917515800588) (lf 53332690018385) (lf 53332690018385)) (node (lf 9408965512754617893054) (lf 7674638249566820237332) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 335889) (lf 3178809) (lf 1153030366995988512) (lf 335889)) (node (lf 12416524455) (lf 1080983766396960858) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 123157785346106) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642341) (lf 1022421580024102948) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2214731789) (lf 3457381) (lf 7969849224932702535736) (lf 2214731789)) (node (lf 11879686313) (lf 8043618180232095678508) (lf 11879686313) (lf 11879686313)) (node (lf 122609439695047) (lf 1135019264605880396) (lf 122609439695047) (lf 122609439695047)) (node (lf 15906480301) (lf 1022435875957178438) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416458905) (lf 981879285827190828) (lf 140753059414120) (lf 12416458905)) (node (lf 135802102669479) (lf 8486340042399976734772) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866572952) (lf 9372026973210245202010) (lf 123159866572952) (lf 123159866572952)) (node (lf 138554908639412) (lf 1153003977508569102) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1318945) (lf 1080966174210916410) (lf 1318945) (lf 1318945)) (node (lf 1564855) (lf 7600977392753112088630) (lf 1564855) (lf 1564855)) (node (lf 123710025113761) (lf 124809334865934) (lf 123710025113761) (lf 123710025113761)) (node (lf 3416479) (lf 7674566193072293806102) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384601) (lf 3342661) (lf 990899681167441956) (lf 1384601)) (node (lf 11611234443) (lf 125353252028516) (lf 11611234443) (lf 11611234443)) (node (lf 6107521035) (lf 1008908579166224442) (lf 6107521035) (lf 6107521035)) (node (lf 1080992019110461608) (lf 124809335062566) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1204243) (lf 3408241) (lf 1044956072177893432) (lf 1204243)) (node (lf 12282405043) (lf 8412643133699505373228) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 8486529207877977800782) (lf 62128917192781) (lf 62128917192781)) (node (lf 2089199) (lf 1022439175700070488) (lf 2089199) (lf 2089199))) (node (node (lf 12550627467) (lf 927840484519739399) (lf 12550627467) (lf 12550627467)) (node (lf 3825655849) (lf 8486430114392524308532) (lf 3825655849) (lf 3825655849)) (node (lf 9224362949183415074970) (lf 9371981942711529554020) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1693419988264484920) (lf 1153018271159943182) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 11208532131) (lf 1080976069681348684) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 119858981978166) (lf 4765294659) (lf 4765294659)) (node (lf 9445746396616225063072) (lf 1022435872601735188) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3162383) (lf 990896381692985366) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p36998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2362492d26712494b661e78948a5af11ec8b652d58de6145427852d3903e05aa44bc905112d0c461888756a5a300fc02182e304f20aa2967c2f106f60d2a486c9190a622432966c2491d050ad615a82bd07614ade03392b701654b2e37985150e514b2637a828307a60b3a963c6f10f714b163778646916f22dc49988cd0b8d237e48288dea58716bc2fe47d780921f5a064c04901914b0637486368fd724443f58066a57f22840f2886b105d4af6283928da51a019a947c067251e084295dc8dd123224a2456c8ad1027247c4094ee982be3ba2485c92712161cf295cc1e525434a8440b480b9242202a95bcf1b0fd14ad60808132a5634ac4959c59b0b3a33c2958cd2b0b42339a3fac59f19c905be0b787f4a55f110c27945238a460212956c05100aa0b22955c2f305ee2d3a954c34d126e217648c885ca54f2464486c90d0e7922c648888b0a54b209c3ffc91f0ffd4a8e0f288b1254324444155281a502347294fc3cd079e2f6a94ec89b1e3724843fa4ee981ee0212743cf1b1d0e18d4774529b81f2021294cc3c1076e2d7294bc04b102a04ca94ac59d1a294a4e2d08ce8a523019c109928f906a1fa2946c7eb12222272945c2eb01094a2602882ce906f244441b528795122a2c042528581e20212941c16301094a062d08ceea4ff0b8c93ec6f50595488e911916ca4f7102c21f526f8f2215f42bd86a924dd49e60bc9174a4ef0c3c1869200a41f1e3c37f920ea4eb1e2c1e888d4a32b465445b43a987521ee2432c87310c923ae48288eaa4e7233c2e452718e1a0b44163526f8e961efa936c0fb0a5e49ae04182eca4d32234933c927119d22564998894a4cb1da437487a4a4c71ab43a8857ea4c305e492fc28324bb1e4c1ec83aca4b719fc92cc2690731495e28684eca4ab1204259525388d602121d7c79322d20ebc8b5830d061e4812928c6cf0fa1207e48f881e8fdb1fb403351698f261acc143828922d1493e31f8682a49b1b4439443a98e9a0ea2925c6e50f4923e647c869ca4931bc43db52478dea0b1a922c5850f3a1d142bc52038f261d54186830f24061602920c793248215ea921c7930b0e06042be857b0d6649063aa83b08fbf1f7c492523f89f21c3a8f6c7890d8e47b291ec2830d6948ee0b292218f260a0c910523988f245b291bc481246b034c27752338f2a1f2a918c1790ab548be3c9828307b61bfc1d4874d0f7d48b6141922b8dbe02fc1555229926622da3d5c7870f55489e37687aaa30b1e4c8c252258de21ef246ac76b0f511f863f088d4a4471a343cb522187ba0ec43a69218a3bb1e4c18391dca43f165425c455b8f260c1c1ea83aa8aaf155c040855aa43b1e4c1ee87bea4371e4c1ec83b0a4331e4c1ee86ff0f7d1f9645b87e511fa1c3a90bc6f30d69485624684890069484e3c3879723a21e9e3c387690dd21e9a31dc6030c7548463e087b8a41f0f6c3dc520d87c21ee2479c7e511e61a72905c6d305c60a9a45fc7e1117d482636389318b421e1c3cb89230fca22dc4989180a40f249c45c52058922480e2478034a403121c24180348a5714ac45c51ff814a103408e8034a3fb0b5c38651fb91d224da8fcc60d0c1e00d28fbc92b1123241444851f58b1e1b6c3cf51f38e1a249449388fe8faf1f5c3ff80c6a3e345bc47e51ef8dbe46fa8f6c9310fca248c3cb51eb8dca47a63c387a6a3cf0b5c38751e58dae1ad28eac79307b20a0c8ea51e38c121d6436a8628a3c31e4c8ea51df8c121b648df51d1a3a224c2474c91911d10e4e1c9869ca3bb0f541d451db817e0ab23d2c7870f49476627a870a9117222c45b51d79262222e499888aa3ab05e41d851d3916e47464998922a39f043409651cd8df6469a3f6c8fb0fd9472e185875702320dc28e4c40308810cf6021825b03fe0892199c359071d05c61998747067905be4908828822705c4005816e8223044c0888756a38f0c041d451658ee645928e2c04102b602128dbc63f08ca46da8e1c1ff0445470612e825b054d137e26f8409087d46fe3c9827d0d6946c613c91b0a36f01548db51bd80aa097c04251bb84f21b7c8dcc4850d6946de1228033088546d623084d70a5946ce390852ea3631bec16451af80ae1194042443b8876312a8d6c60b0f1e1dbc3ab51ab83160cea8d4c197067520d64908834a34f096c02a81ff0489469600780050002019c21987e71103247c440451b8a3602128d1c78d0daa1d643cd51a188de02128cfc0790ab1467638084f2a33706140c38034a3331e1c17b876b074e45f43d35197a2fe171a8cac933119914ae3ef89348a4b149403e852aa32713dc23b849ea2cf459c2c0519184f2463e06982caa31b0c0419d518b916e14cc20d87e5114615128c4c1d7057a07528c3c4110a89189e3048626a30b0eac1d687470d4a1e828c1c8171222200a8c0c7870dda11ec3d287370acd21c63c686db090a1e843a2857e8fc71f8c438517fa2de23328bec93510c3249c430517b89ee171a8bcc46b0d0945de3c388b711721f943ef8923126a1e5c34487a4a2eb09f41d651738c9e1dfa47ac69d126a0e4e49388f487230e4c03f8390a2e30e0c3c0516d8f1245b28b7c933126145b62998566a2d715fc3aa83aea2d315fc8b3c5390a7600d28b2c60b0df6090c32651638812111a8b0c7710f7d19fe03c807f05d919f633e80830cfd) (ReplayFast.packedGroup 6 0x4d662429338a6af1b743d05355890a162c2bf53538506486a946d28d0a094d4649a934f8fbe1e5a9a6c6c10f2d4d2e2ca87a0a69309f48e35347842e0a9a9a2c53322ed488e2429222a67b4cf42e453438ede1bdc3db53398dbe02fc25c5177921e45dc2b3893526714d0613783a6a67f21cc44e533d919e23343ef916f0f2e1a243d2533ba2de159c99cc6930f494cde45f8568a66b1bec3225333880610fa957d2e909ee4abc49653318836151424d889111514cbe37b876f08c611c4322532d8dee1dbc326864504c21a1a82fd06520be13147b4532b8b2617d2994c6d50eb21e62993c77d1197232c48944218dae1084313532585060b3a991c37906691cf645f873ca6071b54981531188364c42990c7df12294c7e0b18560a63b09b4340531b8ca61dfa98cc27d243549ce4879272a62f1fa4423822ca62b0b2c1668281048941a614191e0a05f40bc31a9068a627194c774c6c31dd14c468cc9238a61f087c19a530d926a481c91c530b8b2217fa984c55722b54c1e12c824d11ed243e90387df121d4c1609888130fb94c0e3ac8626a6031a8c3cc47bd8dfe1ef297fd1950b914bf630c92fb8a8a4be645588e0a5d31b1c3cb521189164842960d1d30f2d4ade2a785c6a56b165436d879ea55f1f842e3524588f2159a911c5830af148462c38578a41b09ac34051db88f6159a8ccc5452303228445d516b8a9e1df28b3c6c724253ba620d8618926709ac34249278dfa1eda275c6a909d524862018442923f194c3be47d58faa1f7248cc037256d245e132839492230084957490f8f0a488a484c79122cd24163c8924487531e3c1d449038f2645aa47dc5a1230123e61e8919891ef180c97448f18f1e483215ac793056923be02592b491db180c96048e584d23ba2199c1570665237636f91da91b71e3c90848d58f0e235230cc6010c31049e01c81268c6f180c31b42138076084a10ac03b0429084601d8210883b00f420e40af806e02ba058c037016102ae01b80aa815b00dc05640b3806e02ca099c04b026504d602581348263012c09840c580920312063c049018d032e02480ca845f01341174231809a08c2116c04d045908d60268234846701341194435809e10d221bc04f086d10ce02784328873013c21c47a98f0e1ea231cc6030c712236493888c914b249c45248d7924e236a425c93310952126499884883fb24cc0fe48cb9266239242cc93310b1005e47d801690f723ec43d484591f6211241cc8fb10711fe647d87f8919323ec477480591f6201244fc8fb113d221647d88848fb724443ed4883922223b2421c9111085205e4888816901b244440648739222220a426c8731099100646b84009157235c455489391ae224a461c90511f122d64828902914f246448b48579232215a450c919114d222648c88dc90d721ac465487f90d621fa43bc86b116921d643588a090d321ac44447f191921fc242ac8c911e1214e4648868909f232442748479192211a41dc8c910751f6649087d8904324844104831923e20c213bc91f04ed1f5648f87d490a3247c461483f923e20fa39ec90f0e79212e484873c8d3b23dc34e440190ee1002424c87508010bf642982fc9063214417e47f190aa0bf213bc84904ed1fbe425827683fb20c40fe40678fe2019a3f4c7ef00cd1f9e3f480668fbb1f9c03340178fba005a3edc7db002d1f663ec8016a5ef106c36184a101520ab4103861c917324d449388b90add489e3c39226874f1e2c1d347978f0a1e5a3d6c7870f5915ae3c4856a8adf1e242b745678f12159a2b4c7890ad115b63c4856c8c37180430d461d8c021872207c60d081d4b1e3c792c6a58b182c96252db8da24b6a93dc05724f545d63c99174a4f31e4c93c527f84f249fa912c78f244949263c79248a39f01048e751c980ae47228fac78d23e9471e3c991c689bf015c26f51c384b6470a8dbc261236d091602a82448887015c221444780ae111a220c057088110fe02b843e888b015c222516380ae458a3ddc78f0f751ee63c787b88f7b1e3c3de47b78f1e1eda3dfc78f0f7d45863c791608447010c111457d8f2215f22bdc7910af50ec63c983b08b031e442c045798f2215e22bfc7910afd21c62c488708f3b1e343ce42058c1e0812326c60b0c9904ee029813a818300fc060412d808204b2314c6090c5118b6304862c8c97182c32546498c161922323c60b0c8d191630586448443010c1104229808608a2112c0430449089e0218226884b01142124423808a108a214c0450851109e02284268857011421543ab8f260eaa1d6c793075918ae304862a8c5f182431747a18f1a1e823cfc78d0f3d1e6e3c6879a8f331e343cc52e58f0a4b927e7c0431f9d4b4636992d0a4c71e449314f31852e0a4c79847d58faa005a2edc5db0ab1028605086b4a5eb019c093880b0fd14bce221860d08161d5a978c757023e4bbe35786ad014e47e2976c40d092600a429e52eb8352068c04c80c0a5d31ba431c52e785660ac41b752e58f121e1c6b252e38c02180c6be52e188ee13dc26852df8ed234ea7e9cd290b3e33ba7dbcfd31f6d4abe016848d255d3f4e2cf859d19ed3ede67e85a11a953ed624680cf014d103e2318469081d3d4e7db8f53098a3ed27e7c06d004a08927aacfd31eaa13147e752dd80a601541bb52db8de614343975267a2de)) (q (ReplayFast.packedGroup 6 0x122c15d84ee8c5b01341218f7085633e840268f7103be0ac4517862d0c7e0d9c1ae8f8907de3e1231fc04f1f2a37946f3804d1ee2190c31f8f8507f20fbc7bf82b71f1128d641486419016049a31fc15728ce04ec18281190ead18b60268f71009e3e546f38de512423e4431f91a7236e3dac3168fa90c2e28d231fc05306d60d943ab92f3081611849618446888b097c12242b1809a3dc40278f951bce37942de85c50b823e747d3846109ae50a426f84450062102c31f86410c861d5c1b2813b00f246d429386d10e560ac438c51cf82a6473aa77c1ff044153b6112833d04ce191aa75c30d050e4782a74c62f04ce189aa73c6d7083e18baa72c6df05591c7e07980fb096d1c6638f87190d69538e029805103b9537e0c4920329bd538624285830af9537e0c482890761480e3aa920285131acc1438289121153761e788d507024dbc49b54db87ae4582a6cc41b293d45de29985a122ed535e3b591e8a8eb51d448954d5890a15e2a69c805104953462a79272a99f244c3c0473387de1e02398c7330d3e1cc2a66c6d10a3a1ca22bbc7550ae215dc8b483b0a9971e5c8e991daa43b1bf42dc921ca99322dc8ed54c7a32a4adaa62c79726421df2a61c3eb21695306a57870aa97f40e482883ed208d52f649588b50e15480e2c08491240552ee32f877ca9731f043cd54818d8a0e0c1079480a96f51f430d54b5879e47a2a59c30502220ceaa58c77f295f229c48054ad860e47828fec6bf23f952ae24d84f50e5152a633986ef0e51529e3bd8544a68716b49a154a587060bcc48589150efd528e46f88bca9435274250549f8c32126ca4ec89311c1526e2d487b6a93311ac215549785e2212aa4ac4110935524e3c7877129230bfc3ab548f9126241aa46c64f05a21c32a45c6e50ec6197ca3691e8a913142c92a5323927224dc46f88a70c361dfc1039322a8e70b44a3954878e9a0cd2a3bd4771271521610f86d9054d235e46b88fea7c34f8449b54838cbe520630d947d0efd51fe32f8618a8fb235c48a539b91be4e6aa3dd16f23d151e61828129066d51de45a870ca8eb45bc3d25473840e0a9aa38c179263151be0b283a6a6e71b649b9546da3e21c2a08bc13b0232045c3ab480789021c04a2544bd90d2201a25ac6fb058d12c625e86a30969129e25884a70d6951ae1868287243551a631a822ea8cf055c12f835d072951964098130a8c71a9435984b8a8c30cac096545f8eba18ba278c869103913ae27584f0909f1bdc3df42dd8fd2213c16e4659849e013401d81f10cb208bc41f88330fba1984109545d90fe1ff2a2dc08327ad516607d852ea8af12b4297545581ea14b2a29c131002208b29acc58b26b151462328444a89f1a7c35484b8a89b153c588544b8dbe4e2aa24c1610abd511e86a81991f854a463288d388f7b0f943de46598076196432892908faf023c3eb51f38d7647caa22c4510fd5510e3b986fb0486191aa20c6a30d660a9aa1fc6dd06eb1d6c3d0436d86ea1d341b6543d829650ee0808130a81303aca04411b82361d5aa1cc5e30ab150de093800b015550d60188442a8670d841aa8756a86320ec3fd542f906e1fdc055542d8c46109aa15c4a9084550a626b843ea84f20fc419481190762042a10c0892841509678d8800a78b049c9e28132a843031ca108800a847041c0b68133102e208aa10cf1b0159507e3a9874906e5507624585b50b01506e1318224a3e747cc3cb5419866e505e19d941584ca088aa09c14127e6041ca08c803102e04ca929c04524a5503e311842aa81b1e4c55a87930f1a5034564cb63076a2b22a06c7930f1a502e1df83b315d5502604b80c0a80f1204a02c5912671500e2a288a512294f86453877ea7bf4f7c9f0540195c20f0c64053cb876e4f2a9ffc3c315b94ff634491e8a7f7212c48953f9a57618629fbc10702614fd606d80d920714fce04780c6a7e3039c06e8f62a7df116422990baa7db205c09853eb88b23bca9f4c15b06754f9e76f8e7d0c6a3c029f2c35902ae0e5a9f1d3df166a4f861db8ae8a7bf0f0c9eec3b519294f6e2c885f6a7b31da43d391fb11d94f5e04083969243117c49053d5914e24da9e9c1f104214f46063808f1c114f3e1508222a52b34d494a8d20a79b1b043648b0aa7970ed45894ab587860edc1e08ab4a793183422153c78e8e486a9e2c80b10294f0e352921aa78313dc65753bf860e0dc29dec283238d4eee12987eca7730c1c1eb83aaa76f1b0c9c353b5881614f29d9c47909414ec63b187a8a75f059490d43a987b60ea29d6c54f1a7d4eae1218376a75309f48f053a7927624b43d593a58d121e5a9d1cc5509ee310a9d0c6dd0f354e7e3b1937aa73b1d6c8c6539b840e186a9ccc20f0c354e5e17892a6a72b1d6c3cd539386f21e0a478c7710dfe23c29c8c27905554e3e13c82caa71b1d743ab538b84f21ad29c4c5330ad14e1e20d861ca70b087c19d538386024d4a9c0cb7109ee2e029bfc3810f014df690a86b4a61f1d74987537b8f2e47443d453798eba189a9bbc6970acd4dd604b8034a6e7087c31453718c061db4953536f914e1e029b6c80d024d4dae4258922a6d31fac4015367810601fc2b053658d660aaa1d4c6ff05060ea29b1c15f072d4d861808336a6bf202c3f3535d843e1b64317535ba5d2474c91c468d8d1a1e5a1d7c181075d) (q (ReplayFast.packedGroup 6 0x18243a1879b2ad61d4c00287a10b2a1834214955f066e51e40cc8e431c8e394c1f38e450c12182c17182bd19a24bbc53c8a830cae29f2002c6dd0d5e2ecc15695652ab21d0c3cd87a10b2a16342c98263000a0cac304860d085212646bcc3f51d4912661f5828b2aca182c30486dd0e861e6cab586af17660ab413195590f4216542c68593000a064c1958d6905c612626b5c7f703c21faa6b4c3f51d6d126601e86090c16334422b83f51b5e38b475180df01160adc0558e730fee013412787eb03c235a46b386571ad50016189860b0c1255ac0ef860d08521d4c3a1828b033e551c19b82e30fa255c40028db308ae0fac6d882b71b02036415e8d9c800b1f44304860d0852551c0028df909320fac6fb449988ae037c3e893e5056e1ed46f48df11c06012c0a0824f0fd62464415849703ca37f42e0945908da37fa002c0df02ca0b44304860d0852182c0a380050fee3c6c4068127000e04041f5957519a2115c24c8d790fcd55d675e93e51c2900160a380df02ca0b44304860d085202ac002800b0112049c40783eb2aea55dcabcc2bd1bad55de304860b19a2115c24c87ed1af319743358d78aaeb1d2435387bf038e3752ab8c7490d4e36fc76c8e0501be55c405980ab092e02247798de30a4a137415e87beaae3051c3fb880d024e04041f58e1f27ca3b226c0cd9f1b52051c026824f0fda203c09383eb020236c49f28da08fcb11b42b0449999a218243058d7b1aa6332c6c085410dc611e42b6849709321f9266cc8b5117933463058cd108363364aa9c65119a5334632f8653083633425d9c60b0c121b743a1879b2aca55ac3d085950c1a10a4357955f0ea6065405b819d05420cecaa995712ade0fd45d955738c12182c5d74bb38c12182c75b8e5d29f60c845d7cbaf1766195c5d855718e861d4c19d956f07ea37d2ab7c7510ea609a41cc806b02ae047c8fc5553aaca0a84357920aaa9f553c76c84531de54b36aa992cd1cd955b619093d2aad71c8c33e55658c121b743a187a10b2a183421485930d5e557c15582a7032a02dc0ce9564aad3053c0a38dfeaacb0fd4ab2814f028e155c6ff5565aaca0fdc6f95565aaca020c03f82650ac23a94ab3c5431d5955963a887530c12183c3a1822506260cdcab2811f23f201acab3810302023822ab3c1271012204c1fb83971c220cfc098556587ee0fac9f28e8aaac71abcaaf87510ea61824305860f0e8601548e08245067a47e419b835d023d55861ae8244aabf010c01f82acaabb037caadc08b01555566304860f2835555e07480db1bb54a46304860b1a7e4a446984bbf83760b3a5ddcbbf1775555618e831b1bdd4fa61c893e9072d554e129824f1cb1554601e803b1cc1553e22d84571da14a3e0f8928eaa9b037c0738db6aa971fac3f387f7286f202ca1b5549895e10a2aa3c039007a37e2a87d50f1bd9551619594f6aa873bcc2e28f00aa8301340248dce85bb1c2416e4e719ce23a741258e829ce3095c1278e70aa7f118c9e4553d9dfe393472885bf1c953bfe77f8eeb0b823bc277fc5c50b863bfaa9dcdff0b8a37f2a9cc4630ac154de40c8132aa6b1c9498e553380f601e41cc55318102020c1cc552f80a604548fc552d8c12182c6968d390cbe34daa45c6b9291554ae2f985eb0f312efe3288bbeaa53037c04580ab02df05bc0f2552787022d12a92c6090c1609b43418081073153de304860f29ed35b6a928d670cbe35b2a92c6530cae35a2a91c6171c8d54860a08132aa3f013c0258e16aa3b3c64a8dcf030ef63aeaa8cc7b50fa1545e72795159dde171477e55138c12183c1338224a5fb1b0c20d92fcaa233b6c2a18f02aa1f391c2a18e4caa1b18243068426aa1721543f453c98c164f22a84cf031dee171472a550789525416233842485d30ba4136872aaa070d1c7055429808250a2a80c7490ea60f7c1b854ff88ce03d4255852ea9fb3adc1fc8e9ca9f7397430b8ea4a8af03d4a2b54f981ea149a0c3c83f0fb906160c3818523f153de1328224a9eb1e8c9588d12a9e7395475d83f91d3d53c6171872aa853043c04c91f8a6e71f04924524f88de1c9407d852ca3971d643d051b78dfa16e48b04a818dca1d8c8f44a478eba4dca517c59d18bd264e2328a2e822f012c08b8f5e8c7f11642df84c308664cfc28146258db2189a30fc1590275045e0268f71009e3e5408b863f06ba3e1430f875d0c5a3e844c9846508be3ea43128f9093271d740268f71009e3e543218f91145e3ea4312c9931ed6150c1988f568c3f013c7ca861f0c5a3e8230fd1cf1eae013c7ca85431f22117c8e78f57022e013c7ca84030c86187c3128fa8945f098492749938ef6185c54046438806109a31fc04f1f2a18fc7d086430102117c09d8f91021a150c7ab46438c7e3e840278f95009a3dc48db8fa90c8604ec0ab8f850ef6291a321c117006204347ab86250eba109c2a18f908c4b045c0268f7128ce3e143bd89930a860c7c7c88f6b0c4a109a31fc04f0c5a3e5208bc04f1f2a045c316c1590577118c2ae42b1891613ba08bc2b11ed205540268f71009e3e546f38de5057618b432181168c5b01347b8804f1f2a0d94018802f048a020c221436582aa04ea15dc2b11ed201347b8804f1f2a014c6f38de506ce0dac1b2835d1f12472c3ab8f85081614f41f681b71efe18b4979844708c2) (ReplayFast.packedGroup 6 0xba2b31c0d7284151a61279468a6371d9498d48498c0a21220fec60703f910063028400a3971b5c8e5564581e65912ae5c2672b9558be133962e8baf175cad0559f88d6567aad2c5f12b4950c62459430a7a709249e9547f8d7251fa96ec6a125b951860ad9460a9531b34a5453cf84c64f3a9fac0dd27e94fc607493f0a60f1da498348f78ed223da477c13f11dd23b63b488ec91b71bc446d41178092045a321c45f0c8546de1f191b6acc311a4a86484f8ede213a9aec75d26b94cce22f9332a393117c8e451c38086470ab2fc70101a60b3ab2ec6730fa123d630188f50f4d4d469a894d6ac430c14b10565ba40249dc0be921aacb30e043bf44a5a896129415451cb8b2a472ab2bc2e3272159560f481e70109539e3ae821f11ba539c13f827b006a0c14094833aaca712142c5857caca3570c322564f8b2a4ca2b26c7730c99592e2388560a50709a494156498df61922b23c425005a0302b22c26305420bb2b21c2630441590623787252c7f09ac343563d9216216c1a5563b86ba04eaaf7c4232bde109ab1cc45901d21f72b1bc46d0ab958d636d87a0ab9711acae55633809605143f5537984424de4111545d83e2084a032c06500be02cca2e841c858710cc00780c681430a1416180a0ac631c04276540f88d6503ab17c623044958b60a887eaac571b4c39656298d561acc2795627804e108ab12c69f0d560a9ab11c04501ea12ac04280270849047607a811ca34309ac8d040a3814a028c35a5621860600d2b0fc4dd2c3b03c4293561b8de6120436886b4ac331b1c23c849aa537055494d56178dfe0f943dc56158b2a0dd2b09d319237e58460bf817d23f1583e23b849aac1b153c3c087370a89582e2308440ab9b4fcc08395cc859b1ffc40980c7001604c2162c2cd0d560b12b04c6030dc623cab03c2830759339e2d88ce6ac0b1b548e55603a7521b743a387a0a38f471c3ad91498d4a1e8289dc27f014d3e7e7cf9149098a44eab00c16d103e2022affc45307fe57f62618432abf71fb44598554abf3108cae1840509d157de78d95baabeb1b34314411d8956030208dc11d023557ce04480d7015957c60418560abdf1b5c31455ed83e208b2af5c03d08a61fb2af4c02300360574af3c46d010957962318084abc717140f2559d811e5672aedc03701ce0504aed55e186ba0e5a0b7c16f0159577e41481e4abbb125405655db80961f744098132abb31fb441681e4abaf1c0c29255d58c6a08ca2edc46302c2176aae9c4950845519609394651011512613c82a6855f179ca2442a5854a1a9415755d18262573e2788436ab9b460c09855cb8c461a0a51aca3503c957262358426ab8f067415555c5811203129c6c2ff2719570e201845f084557062558526ab7f11a42ac55bd81c6125c05655bb811602b2adcc1412b6f4ae409955b581ae125c2649420ab67022406b80c6ab631b3439555af82c60e5a1adc3ff08650d461ad83510ead56b63b887ba8abf11b42f8855ea88b013ca2255ab8036008c04255a980320084042432d865a0c943ab55a7889a130c28154379e3650daad2c46d01f2149a8d9c46f0bd246caad1c26d0d050cbe0968327065e1d5a04ec6f90c8d026e04d809d0d69568623681590ab1567e3118424a9df1324063542d88d650b212dc25b29dd567626280c6ab370ffc31a8434ab3311b42f7852eab2f1bf43df5595880e10a2a18c5b50af102c6058943127a5564e081831f024d02be14a80ae8c43188419e5591908e08c28cfc07d233d563e12481f104291cf613682650c51042608381090e7a15b2ac6c32f0731468607d91a0a857119ca15558b811e0312ac4c75b0eb20892ac3d1c1056e0dc4122558587ea0fdc744558387ea0fac75155819e021704789557f813e47e2a09c0d9282555f671a85c51c654b7635792dcaaf7014c02a941ea99314cca645577819a029aabacea92ae317147565555aaaa39741908df4aadf03646ed5565a2de1ea296ec2ad2ab20aaa6f4c7091c9512666f6814b1c99001636e87430f361e8435786090c16183414585950b2610a400284991bd2391c96e819d055a0aac6d2956b2ab254bc729832b1c96390c393945908da39343bd9290aa5f125c07180b2a5bb37a400286090dba1d0c3d085950c1a10a42c985572a1d37de037806b0ac137a636e87430f42164c357955f0f361d2435387510ea61e340c7819b03320ab415582632ab237a419b4499800a1b743a187a10b261abcaaf879b0e921a9c3a887530f1a1fdc4068df725ba0ab415582632ab254bc0c781991bd21262a97c3131c4a064c6f681772aca049c09f952f1c15559607f810123f2014c70552dd832a066c7124df78fee203400286dd0e861e843ca8df7033602dc0ce8ded02064b74721943b863a052409352dd82ca1abcaaf92dd29ee55bc15352dd9bda040c3fd88530fee20343a9874305160c4c19d821d078e049c1cf813f1c8a4f947054df79bee059400286dd0e861e842c986af2abe1e6c3a486a70ea21d4c3c682ad0556369424c8263033237a26fbc1650dba1d0c3d085930d5e557c3cd87490d4e1d443a9878d01520ab415582632ab21264195819f1bd34d8c17183df0fa24b743df81b703764bc26d8c13f287536063a4875306ee4b7409c92ee97671d243a981b903660dda24cc6dd0d5e0aac15695590c16)))) (q (q (ReplayFast.packedGroup 6 0x4aae9ee92ab11965dae1d98b9486170c2c01a56b5ad6a47f2bb4c7730c955d9e3739748aecb1c0424586b4aec7106ca3f5761884e12c2bafc24306dd4f7646592ab27ba5af2baec1650af95aaea2196ab22c95d6e36d9614aeb310440908548aeaf0f7c167575581ce56e2ba9c8a50a895d4603f8686ae9f5be4349974d88365284a3f574b883651fc97c8548ae9313e438557478dce197c35c841b09f251fc46bc8d70e155d1613c922aae870f7cb59574185fe4d745239725261e1cf43b99178ae7f16acb81c17b29c15af61da8b14a95f19fcb7653dd8e065c0c3e5486590ca5c02955c8cb191f498463548cba4c21f0c3e288cb191d49c61f2884e991f323c9ee8b34991f35042d897290b62323c1f2884f24e2302c32b86e3295e2c4a938c3b5165d323e5758bdb07ca213c64789338dc6195ca5748cb8f8635143e187c51a8216c4b9492610f8624cc63485b124064aac37f827907ca213c3df874b0ec234ec30186e30cae232cb5e822b1236245416388b52d7e0b4468e870d24461af465949338f8635142d887c50f861e3c37f82792e520f94427893324e23502499d35d148e24cc25252719a66302c1c08d3b0dc6197c35c931b1196246c11588b524e15cf6115837906dd513e2c880bf2e62513ab9dc6030eca5afab51c5912d455ce63278a46ad0f0c0cb4348c18dee1dbc32348658f1622ec46092a710ca1a6634c83a6ae6f539cb965735816e0692b99d4e72e49069e36f8591017e2374aaf81a5034e087c10b85f3025250142588483240201bc213573183de04acb87544f8dbe1aaca2794e52abe087428d568784f65a1ab97c6a30d660ab2252c2792e5a1b7c13c860926ba087c252572d8c121b649ae84052e450816140823f04095cae20d969928fa51fab94c6ff2e430f848b056fb8c021e2c17b96fa8c53517cb908628ae4f229cb2c5725a6ba291c9c684072e415c8e9ae8a472e4311ac2114ccd8d7a1ae4666571f8cbe47f29c2c75d27095be620d96f8ae3b1a8c39651b98da246e29cbc767272d5c6e26490b481e703cc060571983220ab2b8bc6cb11855c5610b82acae270f6c93c5711860e4ea2b87c591017e06a291fc6e7247d5c3603d8079072d5aee32b870ca407480c5e1837b1861480e1c096ba85130a24901921a9b1b15ec2be87550d66486a6c1cd971b06194c6c6570b8cbe3642b84c3b10d561acc3df874b0b015c1e1ed83aaadeb106cb7a97018a665c0292ec27d24b95c1646f889125ed5c0e2c9943ea9071ae4a41570188f215b2b01c59307b2580ab7fc08901565094ad956fda1420fdc82156fb8ece4fecb4c56f98d72197ca3f88d70e195bde42588d8adeb528c30e56f3890248d2202c4050d695bc635484b2addf101421456ed84d20e5ab75c6b90cbe14cc20d84790c32528c2b65149a292486ab74c21b00695256a4a8626adcf101421156e587b24ef2b6dd6db178a0dec619504b87d6412ab71c15d02595b863548580adbf19446ca44b5848612d2b6ec26b05d94eae3b993aaa14f429c1f683ef20753ace7598eaf109549ae32b8d7ea1d301f49354fc5a1ea3f142a190e8a14f429c1f89048adb70e0c1c08b50adb314cc2b656d780a601440ed54e9ab86189c23294e8adab03ec17656d3881a14f2920d2410d6615f2b68c5932c095b3e12d863d0c515b3602282830f261ad4202842324ee5b2e02a9288a9d353a43428626ad935ac4041846b044218a2b63c28302f20eb2b62d4ad0d564582465c7650dc6195c31c88cb0efd5b0e0ab8398a95f47f4a579658ad832454b5fc7890a66242ab5ed6590efe5aee1c18b4ead7318a48bc862e926711ac49956b78b6248bab5ad4af0ef95ace2d780d303b15ac631794e904415abe18383d5076148d63809234ad5b0f3ca6b563591e623f22c7c58f2c694e6e32f86b928ee2a04168893927360a9ab55c26d08ca1a1ab54c6d30e5d521e39f9486a68f09ec9a356a785fe085cb4f56a584861dcca21836f0c9e0de43bf56a3817e07ac0d256a18dea0b8c369872b054e193c103969aad3f0a0411e8204ad3b510c8b2846524f6137c2bf569b8d82186ab4cc65f2cb148163aa8305240a1602b4bc5ab2d2b161cb4856938da6164428e80bf11ba12e410b9200ad235a3c8cd857b0afa14ec2488034ad1f14e42478578ad1b121405f86df097559663b39658ad17010c03a804100e60e5c0b85689a7d20cd2b43c21704095a160bc851f86024c6228dc51f0a355a0ea3b876307e65a0632f967fa7c22a02b3ec6cf11b659ee39f879aacf309b434354778dca1ae4540865f28ed59de37d94430486193c93856758dea09e417186d3058e0cf4153567384f21b4c35a5671a2ca510c21fc465087d501e2859406875f161c1d7566f8cbe14daa0dc6df29ca506c155566d8b0a16a4482c79f0d462412a58d4b10e1959ae0bd8580acd31b1432f853728fa4e62291c5210a4514de1be87670efd042629b810891eb1e1c47a53518d764d42058c24901610cbe0ad832ea9bb1d8ca6e55638d42558a979c05725e556e608395b8abb7041caed4a2f945e31729efc79527bd535e37294d6accf0564b1d55fd889e57f2b11c4672c454a6e029929aab270524ac9559d81ba5672057c0e1015d53be06e94eeab37115cacd538d8c124e32b32c145026555b6124956cab1b056cac642e98da6) (ReplayFast.packedGroup 6 0x7d6b19804d069d069e1e18ada82df022c06f816e802b07d400a81a711961aec3cb892324525e8cb9483c3159907d600a81a703e907e61f683f920a907d646586bb0f2e248c914853303ea059491085990b5a4b5c2ad8bf283eb15a42cc86ff29b60f0c5684015834e5a7c46582fd05b216c42de863f070a0e0c1bc85330d761e5c491892b11d622d449488a703f20a2c45088df0f1e1e144a689a10dee005423e870d0d221b9c27e87350ef2212c177810b261e1594b4d870703ea20c441947358a8a151c208812126ba05c4103969b0acb5ca45e944fda80e2d5223ec5330d761e5c491892b11d622d449488a703f226841c38385070622844a884950f0a197c334877b0eee15142a3810308fa1aec27e870f0dce1f5227ec4fd0fa911f603387e910fe1cd420e40158c160e1c1c283830a661aec3cb892312520a2c24a922911420b6c00a847d0ace11d4a25447d8d761e5c4948533114224ac45a847d0aa215142a384530e161b9c2b288c50b491596081936c88fb159435d8797125214cc45089511256237c49187850fba019c3f687e910fe203c41d847d0ef25dd437387070fe2181420e82770a911fc642588f3021607ec41847078f0a1804b4d884b03ea084223ec6bb0f2e24a445085330a8e09de0818126802b14cc4a886bb0f0a197c334877b0e0e1f74033854510fe1074302800f002a11f413b88f28e6b181400a87f11095133e6428a4716bd0b6646585330d761e5c491892b11d622d449488a70b7a18fc0fc88a112a2125491484cf0efe1e0c39a85510aa6211496b85670d2647cc38582d905b6140c44e87eb139616b44d048458516232c29986bb0f2e24a44508951125e1f8c49588b512461e142cc8565129a182c42286e723e61c2c47982d901262684b1c881f04ee00440b549a1ae522682422c5990d761e3c51a88450e2528d651a85bd05b20b6cbba87dc946b201c4e544cf8d761e5c49488a70a66248c49588eb03f248a426792d70faa16b462544cf8c9e1aec3cb8929114e14cc491892b11d622d40fc88a1125e1f8c44b85bd0b3215943ea894d0dce1bdc3b7884f0c8a0f2421684cf0e1e0fec27a84fd0782077c51a85470a9a4f6a51ac103028e28d2267c6e70cd619a44a882db0e12133c024958b011e200c40087eb1042154c2a3810302d5254601c803d0a912536b948bd48fab1f54b9484811795211624a85bd2f42039c1fd83c9109e501c629463f892a1aec3cb8923245224a4450892b116a14cc2b6856908ea1a4c23e847b129a18fc3bb877923e61c2c2a282db08a65e8231fc533092a1aec3cb8923245215b4349847d08f615a431f84751252229c49588b512a247cc38588450ef925462cc87d4929b125431f85990d761e5c49488a7125622d43ea91f30e161e0c422c2db0aa25e8217ec1a7119625340b2827d0d761e5c4919229247616643da85ad25ae0ec41838bf283f31e1430186e30cae1d9431c82f9109607e41c18385021608b442282fc929b5a7c36f88cb0d761e5c49192290a6615b42b484750b321bfcbcd91be8c7f1aec3cb8929114e24ac45a88eb0cae1d9431b91f30e161df416d863e8fab197cbcf42f98cae1d943bf41a7ad3e232c35d87971252229c29983810ece5a64b2c87810cd219ac32b855323ca069c673923b0b220cfc35d8797124648a43c28ae50ace43f4783847d08fe52bc42590d305f20bec16b82db12a225343ea4ce78d761e5c49192290b7a16642d692d719cd069e35d8797124648a475981a72f4716642d692d71895069e75981650d761e5c49488a72cb2195c13c81a7078249c45af4eb382ca1d9c1c0833f0d761e5c49185330a3e0e442c8931905de3aca8f2c6bb0f2e248c914856d0ad211d42cc979f15ca1bfc2cc878f07b60a0c90c884f0e92479469657a18a0621462d2885111315e7e37f878f2f3e512c305860919095e7e37f91ef2f371d2490c57238f1e2f4c202c6092e464d7436c86ff04f21012b4fd69f11955e6691492392f2f1664b94569fad3e5e5cb5b8ab4af2f5a7c35d8797124648a4bcc979f2f365e5c35d8797124648a449588b517922b3491c859907ca213c5ea86e30cae47f2bcfc6bb0f2e248c9148929114e596432b979b15ca48e4bca4ae587862b92bcec3c9109e318a572c59924e22b92bcdc16506025c1abccc6bb0f2e248c91497012f295b161eb96c4af2b0f0c577569fad3e5e54bcc83c116ad5e660b283db22e95e5635d8797124648a449485330f0a5c042b685690d2e1664b94922f16a64e5c5e4569f8d761e5c49192291252229c49588df0f1e1bfc13c972d2d3e059428f97952f225e5eb9485990b5a48e496b8c36af2b5a64630579387ca1efabc8cbc92ec62f4ab4fc5332e0215a42cc922f2e5230fcb4c8bc886230c24b4f4031806200cc188578f89ea126abc6c285050200d2bc5c4f92c1d5e262459234af0f4be430e57858a924eccbc1c1210152067abc0c41b0c0211e435e88df1122230c774870509355dfe11e9696aefb0f7c9d5577b817e4ce4a3184b10552120ca1657798242151a833c54320cd5a4e0ba9692aeef106c3618619293b52749d9577590a21692bb9c17b0b5615eabb8c6030dd6230abb7d73b12295db6369962b0bba1484b488423043218aa9eec6eb11e54aae0f585f69197232c95593dd0f8e350a9eec8cb1a91)) (q (ReplayFast.packedGroup 6 0x153c27f90a11142461c1c1838707ea2d641e385cd0a66219c4678547101a481c09381032e0139067208c3d188630ec61f854f0a66197c35c9271236e30dc27d859b0b8d49c646988d111be2284453861b0a8e1e0c103831f02420de40b88b529c831fec2a78e41190e31cc8f28eab8b3646dc62a4e418ff6153c27f91b71882234c27e853311a6233c46f92072ec649142cd8c5098835e5c2e347fb98da31f463d97632f322362334d7130fa61b743fd87592c0a19a461e8c4318762f242a785330ece0e043c09187122a2404452854508224d74313839116a6193c178973b2d7e310434586911d564cbc38682af07ee3902334cc5f18ca153c3ac86dd214222248c38383070219a2850c4ff0d7a223c46889010b9a0fdc38787130d26193ca4a48538dfe5e4a3fdc7d30ff630f46218c3b179230fc2a785330ece0e0430096992906245410388a52d7e151c177831902422d4c3ad833a8ff71f4c00286dd05161e543c78a0b240a153c952930f09fe488c1f583f70dfe09e41f286b508ea49c43fd8853078e0c4c1c890df214243741709598a61f321c5eb841b0ece1e0463989150a665d4a952c38107ea488c5eb52718a9e1af427f922307ee5574ba7849f17a6223c3b3936ea30f228445387830f02193c39b91870c4d490e152923b833a05c2911c54f09fe173446988d111be229cbc892218ece4dfa902d0d318f947962999310a1a72f44b958c7a96770e0c1c08b3a9417282c5e990d317ad46fea98931ea1a75bac5e74a0b87021d9c505853318e65cac6374a0b9416153c3c08915240e2294b808545083631ba505cc6d18fa5bac63d49e980d200d2465c51d23c91fc62d5922288fb161c2d5857b0e961d540f5894d07be538cbbf836e802b232c1db801483eb0bfc9874015919600543e281f508fa1fc24d0c181270511f600a86f503ea161c3e288cb0da64b4413c82e308fa4ab439690d30c9e282c36387971256237c77483c1075e0a9c4d091be88fb161c2ee968f0e2e145428e87210e4e13d43e2847d141627a44f68c5b0d8e11dcbb68797191a24ac20d889109351fc61e18aed12e61fc28f2c485280946fe5b28999133a0eba505cc491416283c1d750d38dea1b44171977b0e5941b6774841b294d1f563ea85449e0f194c66b4eb3843e517cbac938483eb232c1db81f4906322843c286011dd2106c95387750a8907d60fa80150f8a31aa0fac83103e9339e093880d113920c600a88cb0f8a5b94418827d05c648aa0fac0150f8a32d400a87c503ea347a4f3c15724b107d646580150f8a279c63586c70f2e248c91481f52e01314e2a88c52990b0bbc9a949e7802a1f144f388cb07822e524f5d5c30c4d279e46580150f8a5b9464b8c7918922f7436383810ece1e5c49589291122228445396590f0211742a983c30c9e1b1c29989e713d60c4c5768a47191a106c33393b32c321524071954a98a7154caec4c11a3a64d3200ac8cb0f2a00543e54bd58d5a1d5a5cdc30324092d7e1218d5a8a1716bc2854ae5829e54a252fd6712d3a5a3a51ac48b0af9277e27a85f693970b4415449a1843e32324cfc6d7096d253601f8041034124be180921a918b116c3f5487f8e8a15fa422c41b2c1d20c61e083c315951fc64ba83ae8faf0624b5747d58c9e10443134779860e0f4c9d4450b8a165bca3bbc3d92d651cd63eb88988e0f106cbc2466b8bee068c2a697788b53297452f8b9d2e66354229fc77d0a7e51fa2d1c05500ae19322b4c6e32d75005646583b7002a5adc632456593ba277c3cb934d0d8e321ca738c428ab70e0c1c08b4a85fb11e424f4015802a5adc63341f98302147a0fac1650ab50056465801503ea0e040fc82fd0b525ca45e642fd979e08162d8972883f307e41c08383040a0f0c17e85a9160d133e37186570eca18e2102c2050b52133a102c3db26925c445a141f987020e0c35d81f90aca1e5c49588df116a15a42d485a3129a5ca42d489a3133e2cecbc885872d220c0c10d82048ad31aec0fc837907060e042b28797125622d45ac8bcf05fe1dc433587b506de15a41218c708cd75ca45e745658d7615942d4866b12561e5a335c8df2e5219a65e48b3b2ec65c8a31fcb55148e31422b2c6bb0f1e30ec5ac8bcf0ee21e5cb92892b09fb31bc46f976283f31aec0fc8797125613f42b245a38dc6195c8fe972915a115961c085b10ac915a6371865723fa2c1a2b2c8b50aca0f6c427972918211596371865723fa5ca456941f983f213f62d483db248507e635d8797125622d4475838309fa0f6c9a4856516d6174c2f085ad16f207e491f4565a692213c5cd44fd84fa1aec37186570eca18e4386822b05a21bfc1ed82c683eb00540fa96b718ba16a4b8142fd87860bf2267c18129c107d600a88cb03ea5adc26785a918b9133e2b282f924e22532120c2412d290bf6b628ad31292252c1d742db860e0f5c9d441f5802a5adc2d888cb27fe232c2b28c3905f25e743b396592d320be43c085530cd619a446586bb0f2e24a442e864f0dfe24bc3f188a1125622d444885bd0782133c3b7864704560d2c1a7873b009625440fa83fb09fa57620fac5bd05b61c241fb81f50b460bf22b2c6bb269e245227ec50101be1c3c349849e88fb161c0c08d8c85fb0bf42f685e920c50bf68a685f320d907d646388c503ea1fb216cd2a503c9) (q (ReplayFast.packedGroup 6 0x16543a39271167643fe2ab90f49d8743fcb2584712ea1219636d85951d8621946364ec38db658542ca886518e32d6c63d8bd12cde0bc430087672d8121963d0874724e116a648983c78ece525a10dc015078e086c65744058f160bdc3b393fb2441086e10d8ca9194e153c3e984050b523b0c432891518e2193c32b944319592196903886710c93b0e36a87590f1e5d041da8aee9aa30bfc095838d066d2dae37b86448b53153c29983e50aae2f843c583cb05ee1d9c9108ec327f51016299854f0fa61014b94859916d6197c2d48d5125ae21961d98864a1431b74002938a9aa3153c45d88a718e31e0c1c18b688b531d6c17f85a896d731c4467920725ae2daa638d2b709f62dae8db8c9c90cb46dc5b345a98cbe1ae42d4878306f20cd491783368b53246c48a88df114a186c2a3820702420cea202c53319565bec5f043c7802a086c1e38d2510ca31c43e98b6b0c22086c6928865080a1dc43c783b30b512dae3e9821b1a4a2194202854f1aa2106c5b58c71876a2c6a5f5c46908552dae37f87d30f1e1b7400282790d6a5bbc8db852519e6155c27b9120880b1bfc2a7878f1826488448d88df11220ed458d86dd000a09e435a847525ee3544202893387662e72432c54f0fa614cc49988652e52166491c91e5117622842a3812118e21d6436a918706f20e0c5f58b6a98e346dc680486590ca301a5b5d1b7170121962a783cb05ee1d9c1c08865161b059c0b4853307960bdc3b39221122a244c45296bf10b225442a386050c0e0d2c1a6804d0fb204fc94b48b78b32213a1e3c01504360f1c63883b5116d2b4e45a88d2916f086c45b8a0b09fe153c3e9878f162e1d6436a8ad30ee25ca42cc85c711a222848c3837907062af417f938d066e14c4bbc4ad3843622dc5058b1716d62b4a45bc3b50a9e13fc45b85992e520f944278ad1161a0bdcbb792209a431b8c32b87652d6931c61e380150b9a086a620c6d50c5d2fae17f83368b9b0ed458444fd8b72213a1e3c0150fa61b7400283c70a9e13fc27e85cd14162fac3ac8c410d7a1e3c4698891116a1bfc13c86b508ea126c24f84110152189c155864f05a21c4a5f5c4ff17d6234c6204beb8d7a1e3c44888b50dfe09e435a8475093e02a415582d10e1e1c4c371864f167b510c6a74a0b8a9e5d8c32f8a0b11be1cdc48d877c8b9b086c27e85cd080a46541c183811685173627f854f0b9a171c2cc83e5109e19f42ab8b3d181e353c1e5865722252cf6b958bfe8b9b234c46888df114e5d8c9108c0e89fb13fc2a788b70b325ca42a785cd244214cc5058c03080a46541c18b40878f005468980150fa61b7410d878f078e13f43ac9741118d13f61458d2108f21af427e43c785160f1c20288c787662e2a432c53310c90f1e23c86bd078e306c27ec41b2ec65bacba3974d11b2238491488932472126c2d28501118e1fe4aad43c7ae56348210dc3c7043630e41e3821b09fa3192499c4f70b3622da27ecb3d0a9e0f1c10d87d30d7a13fc27e8adf05ae24cc5e78beb120e1f846204beb8e1e1c4c371864f288631c2499c54f0ece0e04b95878118de229c3ac86d5214113f659e84ff0a9e22dc2cc9729167a0f1c10d854f09fe22dc2cc84fd17d60f944278c6312662f3245bc8b724712fae5668b6b8702465259ec3c718be086e918821a8e7b0114021862e84371f4c10d8ca90e7a153c59e8beb197233243b383810c021e0448a96bf05e246b45b84b3d967a2bc45f18cb70ece197ca4091ad16d52cf62a7853324460de41c18381167a2b3c5f3875b06024d8435f865f066a48be09082070a8e4be430d52238a66153c9118acf17ce1afc32f87831236245446f88a50c364e642a38207167a04849ce52238a661e242a787670f022454489920707ba05e41d583ad05de1d34355884b0f7e1a5c2cc85669a4705e48c24629add218a210dc7d30436348c39ec7590daa0f7439e51958fa61b543ac854f230e4282691c54f232a348c6098b1b1aa21d9c1c086cb08361e0448d891511be22949c3854b040e083c090939d1739348e27f92230702348a911c6bd15a6303c16b97630cbe222448087129a4713fc2a787670f0224743f08d230b8d46562a791952446245491791ad0ab549c61ee9068a45f1e043b38c06a44714cc4528545083634ba8cac54f0a66282c2e6919507060e045a391ad87ba4ef28cac7810ece300a2e6c4ff0d7a11e4299891b122a24744489207114a1f8424f97010a8e17340548165024246360ef819e8437465410d8d128e7b4ef439e421b84363492691c599245d086e3e986d50eb2086c39ec6090dfe0f6ca7590692d625b24b66421b98020e043e983012c0a1b543ac87672e0e0c04b45816502fa05fc0c9970126c2463445d873d0436229c1cb82f90efe01ac32780350c4e101c8d68d22a32b3494690972b1801282e20d92fb2ec513f62a78a0b02ca13f41c08bd7179e5e445e9853311c2106c455854489fb153c98786bd09fe488c0ef92711236465427e52718f061e0432f876717a5465623c85331236245444888a5093e5e0c2a344058f1e1012755c2792e5939068ca92388cd30e0ca9343c78fa61b743ca878f2e2619a43b88e410eb25c941e38c3d18762d4c2a78383230e22ec8db8c3710cf166c96b43c78516317c2a783c718e62d842998383230e22ec7559244878f) (ReplayFast.packedGroup 6 0x156c2cb80a105b60e4433483dd21c1231e29987891252248c953922905de4ebcb8042db85b62ca2303d38b0142231c3038d770d8e0f0c3cb8b2b1246147c91481652e01231e050830124e235321d4cd230751181e8d680a18142317a2e6c6d91d6502862e688c727160ecc1e683b50142468c303879b0eb62afc5d28b9704f24e6c5d446078d9e1b745938b230c0b2a04933976281430ed42e688c70142536c3d187d10d9e344c9c585330f1a1d6c30286910dc21ba43768607161229b41e687630f0e2e5c1718c1b19f2034c1c082f72c7a08ac8d84a6d972e359a303c55b1d562c22302c533079a1d8c2ad91e9126e24d4450885d114e481c4a896532e0205a40b383a128ca5afc30086050c0e2bf45368c1b17ca005c1c0834d0aa654da57ec7a30fa2156c638874d15fa291c327965d2cb2307257ecafd164a1bcc5d340a18b9a0ed446380a129b531c67598b088143156c3d187d101422c22636c41b17492e9e33996510c4d2e5e361841b0d9e1e3437a82e3214209e423a94410556081c05494a1270d028617f875b0d9e1e8405082e304f2571c19b4b458e460b12463c5cd0ab6165c463855b0ec61e8c3e68f11079a44647868787280a2d141db8b9723d22a043708d7507be2e9a5cbc533126e24d495383a11d85231e1db8d4a8b9b173469547fb87be59d21afc6c32dee4e1a050c0050d9e1e341ef82e30dea428413c938f058e0284069835f092610343ab45cd972e348c2ad91a30b9a1cfc3ad88c718da30f463d90ff18fa1fec63850ff8d86106c23c86f10d9e4dcc2cc9239117a237c44890ff1dd1231e3ad88c6a717156c65450ff8c9e52aa432c8bf247117365cb8d232346156c3cd86cf0b9a30f463e87fb10c91736691879b0dba1732691c7c104352e5e5cb961519052e5e5cb940516b60f046404b978ab6165c5cb8d23043643fc1f29118a1ff0fa41f583e721aa41c4880826926c5348e2ad859721fe1bc45a2878f174f3c3cb3982e32882435410e83f307ee44049b19070972f4fec87f88f0968b4ea4a00455ba9d6156c9cb968e8ab753ac2ad83d90b2a348a2add4c70ab64e2ca759599168a0f3c36d8b5b172e529c17b94650b2a2ea45d387a12c0a1cfc5d28601277156665d683b3077e320c59592b5245a0b8c3e854718db616543d0874728e12d169c59599168a0ecc5e854eba71653aab4ec55721f55a3e9c594daacdf06249a956538b424b5a9c5d6e52715593e2c487a0ac731bb48f45377a54e481c9bb53b98a660e043b187872d7e58f448a822b27725962b0ac3b71aed56669189598a3cf1afc8f35565aaca244aaccd4db24624e2aacbc8a72d494e2e9c58c5eaa970f7cb5255278ee64b12a75cb8b29c30f0469454db9716531e1d98c5ea95f34a41e18b08a3e71b948f9547ba8f6248aa53c55b0e06525e3e892b4a92b14ac8ed54658f4e5cec49a5405876e5012594d46517560efc594546587820f0c55f523d8dea48f2a25c46b2a19500e37a9672a7530edc1da8b28a72f0604438536d8b6e5c82869d7290b6659c22add3610ab530063c786ff23752cee2d989268ab71e8c9b6821b1676434ca018c012752156c1d48c812c9e31c2600c66907221e8c10d87851d72512c35d94650a661e5c4948b8b272e3002a32c3c1172d512e1e08ba8a753352c36d93a88ab71e8c9b6821b1aea593c2ad50d3967646b462f4b3ba6da4e2c8699403280a16543d1821b167550161d98baaa8071e8c9b693fb843623c259dd3291676156a869c79521a54e2ebad90d2a6db4db49c586d11a5216543cc93db8e7e585a9dcc64f25894ea66a585950f3d4e760c09168a71b0f8c3b887b8a7174db41db83a918bd4b1e3b883e3258d4dfe2db83dd03125c229b6c7c126da34a29b7c6730e594db61e190ff07824a9455f53618b6e4d3e0bd9652a62312142c5935524c614e429d978d0d6948de37885b90a1a48da5f2d2210a8a2f9420d8c1aa61f500c91052f98a1a120425b52a585c65d1294bc50d09024ce2911c30104fa584c46e82172cb543fe3e090fea2af119c21550ffa35a43d662f90d3876e34a2761c533240e1f7cb80856d0d1a330a757c59b25fe219a5ccc101027e5192579c3e50b72565a56acaf315aa5cac5914865a1a630f210dc0150fa6086c2ca88652c0a156e36d96150ab62e647578b8f07660efc5734b998ab61b6cb0a87710b2a1e843a383e12445156e36d96150b2a34942a7855b072243fa432c7d30b2a58144324b3d82025192432c7d30db658542ca886521ea153c8ab929717320e0c761864f0cae2cf294bc54f245e4a5c1c18ec30c9e195ca2191b719fd4a5e8db8b7ca45f13ec2cd94c710cd455e432915721e9488e13c912124560cf416f836f2d860dda8cac3b51579455e32f854f0fa61b6cb0a85951d86153c2ca83e30aae0f9c88750f58fa6219487a83b323293b0e7619531237e59e48ab51958db658545c550f5a462317a757c179277121963e986db2c2a16541c888651676153c75790f5181e2d0c32f83831d8543d636d96150b2a43d41d98b98a1eb0e0432f8ec29d5f153c1c88eaf070643fa757c3910a9e14cc7578b409d873b0c87a4eaf87023abc2024b3ba32a2cec29983b3172d46561d98b4496775bec1d98ba490cb1f4c59d8864a24309e446e4b3b8fa61b6c2ca87a10a9e1f4c36d96150722))))) (q (q (q (ReplayFast.packedGroup 6 0x1d9c13c82e3054e58ac9b782070c9e596448d891511be5afc30d8d54ad330f4417b878b1ab214cc13c82e32c7a08acb3950f599f2028447c8d1c99f30edcb4c8587129a49d42cc83d10ece47a437686910d2a2a043d182f70f9a0284b67854f1236245420288df10c214c41d383b502ca1604351848b090a34346518b0505c633e487a8d04ad33253493a859907a21d9c8f486ed0d2a218c2458cee90c75d74431527b85c658aa4a6c93710ba0f4417b876707020d2c11583b524f6253445396cf07665964050864f0b265814b75873f0eb62b04b4c8653258a2b0ab75c94d126e229cb6780a10b261e743e39605076a49ec1e88b0b2d062c3ab4ccac52d322b02b0ac6cf0f8e1e7a93dc94d2c2a50fc2c98937114e49eab0ac9350ece0bdcb0a96eb07665afc3008b8cadd724dc453894d2c0a164c93d5615ac2a58961d98b88ac2b24dc453894d0dba16343d087452ee649eeb6780a0929b0edc17b894d23120ed449b88a7126a1d9c58996bf2cb218043279624a3130ecc5c9494d9a3a5bac49b885d07a21d9c17b80a107020d3493d812f0b0e05ecbb9973f03d616ac4a681a50a7614e48c4857d03aa1a8c248805128124d1c01a527b8f460f44b0a87cb10ba0bdc3b38381069608ac1a6812f0f161bd42c3817b2ee65cfc0f585ab175a25340d285310e9614ec29c81a3231215f40ea812d0d461acc248805128120204153803524f6086432692e3254d58560f59614add724dc45396ceadd3193c5238390977f06f45df54f18da61bd4a7856e384f21b64bb256cf8a9e4882b66c6f309d95b2627d870ead8b13fc35e870ead871b94385548d89f6336a9b7c6ef26dd35d648a89130fbe45bc6ba537d8de64df29d7ca47291a5212786cf0d2d7d45f635484ba91f31d9c47c490d8eb61e7241ec877107923e617b878b0b3a14cc9d7486387a20bdc3c583a711f245f443186911219529e27f8b6697031e34a53453f970214fc5be56c18a2a16bc2fd56bb8aba5ade368851d08e211a4b7894cca61b4c343d65495aca21684a4a56b58dde27aab57c6dd272924162c28904ace71c04b3956a18e024e3a109c1f104255a7e22e87eaad1f09e437a82e3058d5a3635982c8aceb1674922567381a60b22109c847107608bc98d8212acbb153c050517b8b3e45eab28c6ed0b421eb2980c57b0afa1d1498056158b0e5852b27c279059158562d5817b2c2a17e40ae81a2ac4b291c69956158bf258dc2fd55c7865606a2accc10f2dc553ae3778648a803164428e85fa8cd719ac0d284f52801277e3be870b0a9a277a243c0b9090e12e2a70c153027553561d0868ca98f1b6c2c4879ea95f1b34314c75d0c511a2e299868aa94f1c04850547ba3a24d329cbc023294d1a2e9cb868b0d2251ec3cb54ab8d761e5aa53c06b025952862cc87bea8df09a48e2534b8db64d2a2b6d2070a6615b434b96bea6d718049b5934ca8cb014c02881d2a80b1cfcb6749eb8d9a19cc4f554018152127a92fc4850b12497c3a28578a2fb0f4417b85790afe16640b2917d0f5114fe29f8a80a7fb51bc2c049eb93d6192257ec6cf0eb22bf29fdc17b17594f762378526a6a31b949a853b984f252129d7d27526ee24dc34892a6a75311dcb8b517da2fa0e9a9cbc78512164a9c49a89291ae94e2e3b1924aa6ef1e243d2893726ee24d2988c60b0cfa3c6292fc6db2c9d0c5632f86b90ec624e449b853f11be229c30d83150efd497695388bb0acd46062a391810acd14fe32f86010ec61e1c49c893711be229c29f92a6a4a3034c3809235240b1acc16550f58d864e1c77482070c9e589439550a98d7a11e429996eb2e965d340b297829e231bd43c886d126213b0e06981da9d571aac1554d8d8b165352313c6cd0c4d35d69fe87969acf194c47b4d138c064f7231dc6e90c751a3690387df0d1a5b6267ed2c125ad330e99984ba96b7473c0cf43ad8b165a320fcc7430c12470c19a40a183f202841d68b5b29c2344a5bdccc319fa13e46ba455b96f62db21d6c55b03f209f4050818107b60eb2691c5730d6907e60fc94da9a2707e45c5430b86120c2a67cc6d904f21bd4171872f0e560aac33c94f883f302840fc8ba90ab507e62ad80a103f243d2641d6ef2b2a160263dc0d903c931c613c96a096571b0c5954c1d8d66123c248955f00692ea62c6943e96f72ea427c8b7a983716dc3de4bad891616d42be4ba7a14e437a593c5611f8918a639e86288f771eec5d387be8ab702842ad8bad164e2d6e2c68b5b0e8e181a593cbad0ab602840c0858d230a36343da879d0e8a1d1c5934bad8ab602844d08b2896b7163459387450c0d2c9e0c0858d24362c96359857e95ab010c020833a8ab7156c87a87a301422f94a6d455b814252bc5928bad0142156c56a8c3d15c20efc5ad875b0b1a1e74b0287c124092b56050855b076a0ecc55f858d0eb658143d08ad50d9e2c9a592d4af01422c945d6cc8307662eb45f2c75b0b1a181a5d3c6f10fa52cae1bc841b111222849c38ee9040e1dec0b881210a952c960508a6d8b6e5ca2050c0a102f2497c05043a9a61a1ea216dc0a114da0b6c1d48b2b164705e492e4afd8dde2e9a1d4c3bf17590b6e16d83a9014129b6b7280a08c0f1e7492887a085b702842ad85970c0e29b416d9231072219a4880821b16520fa417190a894db35dc1e08bac85b7) (ReplayFast.packedGroup 6 0x1e92b79c2f112155bc62ce96e98f565b8e4878934a96b1daca5a56bf8e5a1cc436787cca51f092494752a183ca4a846d856bb88d2011402880ef25055a468688fc30a8642fab3ec3f121c959b6368872d0e5614743e656678a661512b1ec0150141583e00a87cc918f231c9744c8f8426323a438c17b10e1531e240850d09654e76481858d2739530600b882502d55216a42856ea4ef1b449a9875324ee48f2a42c165125d493628686f3249951f6b4d92bb2699508e22a84592c3150060dc82c8a7fb09e41719484a78b11e44615399a3c6096c32353878b261f42988c609262107e63a981f8a47b1e4c91e51bb8f2246ea8dcc79123714dbe366936ea687161cbb9463b8ed218ea97cc6d125f142863c690a0999b1aec66653058b6a5e22980c6c527314b8e3e0967c82330464b334b0d8f8659b2481c58d0302486c3a38b0d12054a560269304a4eb01ec297525f8da21caa91fc6c31631129637a82e3094946762c9817b0b564c0287ac46d0a4d3c3636e879e96d71dbc5b54eb98a1a13a2759c51d0b2250042fa81ef2d7535760f585b128012b160408ac499f31f0c2c99328983b164c48643a78a9e242c1d34c1b8a66347a3eac7d526992e6e36a873c9633106c58c4b3b8ca64c4ca3e916a8fab194c3ea4b2f81a6467258cc4f72c1d2c3635187a0958b01e4294453f8dc6195c29f4ac185b622ea4f5c6e709f61c2a42dc6e30e15216604794228fab4c848b542db8daa1d642a788a1114e0b6a2b6c4110c9e4c0a29fd4c122d50e9e425891511460b6e3ea916a842727ac17b876705b60e9c42d80a10a7e5b3c48a83b3076e34741c083cb122621641a5822b069a153c1098ac10b6e15b2560c3a7279515b6369856c93d70edc1d983a7172515b6b43812f149e292c4f5853102f615b42c049eb914a151c4a6c13f080924760bd81d490b7084c2d882db0426042400a83e524490e9e16d82130f821b3c1c0833f0f361d6c1c883a70142153cb4e421382120edc1098d488adb2e6c60e8129023d101608093c48427084c16d86cf076604242c683751729084e10980a10a7e042468f421382120e0419f83b7042604246a442db880a0b6c2b6885b01421f4c2a796cf0a7e24743f08c1b076e1f4c67b8d5d09f61ef4482c5990b8d216e08480150ada1a662d887bc8afb1af491f456d85b604242a8c3b71a910b6e202810905b60e9c050854f2d9e24741d983b50fc215442b6857d298e16348d1879f0f3a1b743ad8ab9158a2adcba38ac08afb15f43de85990b8e13ec5bc96af15f515f687a8b1a8adb042416d83a70ada16341d380a102120e041e5840505b615b41d983b50aa2153c19f857d0f6a155c887457dac0a153c92f85250aae15f45d48391171e2ddc27d90ee8afb2be45878b0b2e8e2bba2b6c3b3076a086c2a8c7d10ada1634303879f0dba1d6c56542db8702042419f85630a7e0b6c109c0150b26084a202c4050aa202843e9853f076e15f468e85b30f7915f61c083cb05ee1d9c2a880a12d9e244c42c834b04560ed41db83b30a7e10140848d65178e366459c87912d0e15f42c58ce32e56362c30496e28afb2ac455685b52d21154620285510b0e122c2d38109002a0edc2bc874b167635222a8c551080a0edc68e45518a660edc0848015080a0e043b382f7067e15442d69343124e15f43a68915114a5afcb9d83b525c63ae459786d91d660e422a8c5330aa20edc0848015080a36641da859103d616bc59c8ce3215211e435e8d8b07662f1c9ae8a470822193c98796590a9a246c2fe88912f1d15461db8109002a10143b382f70aa24d0c2be8f0d122915f6b2c8d410cae34ea2a8c3b70212005420283810ece0bdc19f8d99076a2ce4a038ce31e1a5cac48a91011b165ba4b2c440587960e04084876705ee0cfc1d380a10a9e5b3c48a83b50a7e10142a8858d0aae43ec1c8875b0f361b74583456d96425abc5d1455185ee1d9c08483cb074e0284b678915076a14fc202858d074e1f44084821a880b15443cf879d080a1b7439f8b3b16291546430878b0fa2086c24585b30af215f429881650d32242a29fd6cf122a153c1c0876705ee2c342b644058f3e1e7436e875b076646521d3c593021200541c0833f04271e743ad83912201042667c83a710c60ecc1c08cf907a21d9c4a691e90d221a4c34487a715020bdc3c5853f0a665afc42584052c7a216c48a88d9076a15442a9834d2cb20424127813310362154109866d270e32bcbad8b8e91f3059433543a7874e33e44a6927507a21d9c8f486e10f4e1e8c17b80a111f224149fe838107665b3c4898859076a0d2c1158b192de24d2c4f58b07252a2e5c65356f18eb62e2258ccb1901a65bae13c969985c60b229fec0a111f214fa87ad6af173924164a680a111f20e9c1e8876723d21bb467248638d9e1f1c2c2c5930f3d14fe1d383d1129a2a0468c43a799f2253493a859907a21d9c8f486910d2a0bdc1d3848b10c6161405096cf0a9e245420288610a624ff21d3c3b319f2253493a859907a21d9c8f486ed0d2a0bdc1d38585120a581443187c70a7e1a8c1ba43a799f2253493a859907a21d9c8f486910d2a0bdc05096cf0a9e245420288610a620e9c0b2858d0af533e61db83d1129a2a046a093cb05ee0f444a692750f4e1d9c8f4869119f24a0487a851507021b8434496990da6)) (q (ReplayFast.packedGroup 6 0xedc1e182f90d820a4457487971256237c63853a7a69a0be2938c4810de6147436884e90b22190ca444d918d36542a60fc2f9107a51ec9388c1f18cd31fe8b688bf274d307e63f883d289e0be4360874728c648c460f935302ca24c46bf8d9117f1518e63f944f0ed60f3cb288d27107a1d1c67693530a1605946bf8cb098ff31fc93896e518e931fe93889a12e8231faa27cd7324e25b9464b535582ca11d4b6c530b8d661384167524985a20b2a6b9cd730e7e346c893c5b710a535ce93891271ae60be441e86c10e7e345463f9249243149c61db883ca493166467e51f7a69a24a4450892b112214cc20d935b2c3216fc2a2512799da365e39f8af29ae70a4439f8d729b1b14749854d738f8a16c49244cfb82f64d52660c0bf0a3a5a8c2c894632d25320e299841b0a911f262d784ea8ce31684913466188f214cc361841b0f0e1804b92923923ca22f445d88df1122230c4508ee90942126c374854904a6116c071814b0ce115e620d949d276d0a462bc82911a3515e66cb85990e8a363469f82f9198249c43d1875b0b7a1f246cb85790b321d743308ca10a4a106c27f912902f6320a330c7450cc133062bc8d970b321d14ba08cfb0cc3122cb354579a4e2365c2cf883d0b321d1489385790cc2161c6b946618e8a0be43308d8d0e8a3302893d2711b2e167c3a28485224e33069a18cc0a24f365c938859f05f220f43a28661268635ca6cbc75b1a8a0be49a692711a7e1b94491916f24ca365c3d246618d72106c33092e8852349c414891270b3a349a893c83d24e24d143b48d978ed630249698d38907b1d6c6a242918eb6351417c934d107a16f4189850b1a7e0a446584d918a162fb241ec75b24e220f41e683b71a1e32562d09227126a481cb29483da4e21e1c17c86010eb614cc41e8d971a1e325435c86e70b4211ec6c88939126a230c903826f29093646938875b244e49941e78d9125a630c241ec6c1126233b23c2c6e50f5515be0b2856e8cc719448934661a3ee5e2a148c929114224ac44888df0a661b043c2841b2f024edc77493b30a9215140f986630cc20a440a58211107a1552938c75b24e2366cb7292e7876e325a969c75d07be5aac65b52718e7e474c911c5b110a5474e3ad873f0fa6585a8ddc6c1299534562998d14924f16e44934d158b36532a383c5330e0d0be63ae82f91a612f9e00a87d2962f24a4453892b11d61d943a3873f0c725cf43bf4ae387ca0b1a17cd74717ce0be4050875d0ec646ec68a48c78dbe231a17cd6e505f21bec5f387632e8e1d743a191d324464ba41e183b7187e2c5c57152238ec61d1c49488a72a95474e3ae91d2a42305946bf520f88ca099c34351d398c2084c6014be78eba5d1c8dc91ad17cd35feb8091d325d132de3a3873f2ebd2f9e3ae8d34918f513c911463b809e013431d471d87e61c32346c039007a152a198c7470e8a060490d86b30b0102562998929124622849148547271245b40818127012a4b4c40442f986621c74050868d05f2005447842f986621d7417c9747277a0edc64647b98da248f2346c2f906621d7434693bd2e751a36198871d01421cfc37f80150f710be6198871d01425d1c3ae82f907be0f94b9d42f987a60f6c6138d7f0c060e043b38015050626844978d5702ca1a3448a965905f2193c6c286f5299a231c667433186620f643ae920f18c12c5e9a285a12e990cc638e80a117ce0cc4973875d0e8a4ef49384331a5ce5d1c3ae8745242224d43ef92e9077a4d0c0f58cb7162e09e446e83312e1d48463b187450f4e47a43d48d4f0dda16649088cfea5cf1d8cba3875d0d164b9ca6a89350f4e34b2973c7632e8e4d142d0875d0e8e4b9c3d39213126a1b1c346816526a630fcba6c50b18a14b9e9de8c62a4e34d0c6374d238b4e48425f3c74720d21d741e68c608e3b1c746918be6a41f0edcba34d239a465d1c3ae91bba46246e61db8c609a475d1c2a794c50eca1d7468a8d2295c731bc8dd8ae29a47361461396cf122a1f7c97483c3199e4a945964d15ae8e1d746018c23ad9e0f3c6ba4be78eba34b238ec75d0e7e1c745f38d15184223c42cc85bd0eba1d6c3e98c23124648a42db85b91a9e4b5c67f4d158b7a1d6c39f821318c6483c3e996cf2642308a5f3d729243230841098c628e3b2f9c3b2854f0b7a1d743ad87470e861d0439f86ff11e25ca41f087d30b32308c4948923125a229c91487e122d61e042e485c70c9e0de41fc83ef09ea34542ab90b3221e4b9c38e8d230b2d3456b9485990dfe1d1c3a187410e7e1b4439692e70d6a46e423a916d1a29308eba3875d0e8e4ba41db92712e9a30fa5f3c54f0eca1d743ad873f17ce24a449188a724521e042de838107ca1eec2cc85b70b72303c96b8bf697cf5d1c2a794c50eba5d1c1db92e90e8e49c45f38c232e9b0f0c9528ae2a98b1d9435d86572989308e643821318455d2e37685a10f4956b62d895acae8f1d6c3ae8d32ae831d149a14be7987e084c5f353e18ec64f849c5573b984e084c64657338f460052b96c6570ca2361aa85c291094119c6a858670862b0c549c55725a472528c9db533d8a9e1d8c99e52c188c6110a922c6c70e6e4b04922572381ee0bb2b8bc3830efd5c462458b2eae1316548aa57038f82155c8ac541d82f65072492c4fb0d76171c4928796ab5b0f8cad656fb8ec6) (q (ReplayFast.packedGroup 6 0x24a445088a72c1a152c21d45538d6612ca2a5c75b0f9914d617c82910cbe07b46a1854b0a6a0be420786c10522194c32781ed0eb621143e6924d120a154c6b88d151a15154e17c829103da103c29a854b108a2414327875b0f9a493436886ef0e5213d42a949059a9a4d34476d3212d9d21162a5853505f2103c36082910ca6193c0f6875b108a356c6b88797124648a443389a11a15211639f86ef0c9e4b14368854b0a6a0be420782910ca607b43ad87cd249a1ca427a88450aa70a4417c80a12cba4d3449687e1120a154a422cb5f1831152e2a586fb05f20a44207865f03da211447683c3166524be85f861720f523b617c8291081e197c0f685351abe4d3449192290e8623b41db8c9291db147c9aa91ee908b152c0f6864f0dde0054a66454b8a6a103c17c82910ca607b46ad85331822152c68591db0b32154a2a5c2f90522194c0f6865f1b1e193c00a924c8a6b1d1467d44a19932084c61a440f83da1d6c6a4433185f2106c24a86c103da0a443ae875b0e8a583c9a6892b1122211458c80a1066213d42c3840e86630a4417c86c1269a24ac448884508ee106c25080e311be4edc01d8ee90cce199449488a7114207b418988ed0a9a15142a587370a6614d41988a6925e923b617c86c105224d344958891108a13d458c80a103da1d6cb07892f11da17f2497c2f903da1b042cc8cfd1a3d23b614884f703d60282207d1332dde10a4215840f03d617fa2a9c29105f207b43ad960f062614cc9a689291142229c2a980a10b2207ac2fc90710bf615342a39221028e2cf480781592c6d154e14881ed0eb6583c2de854f25664c221c3c1ed196a154c1c382f90d8223b42cc85b919fa326a476c73f10a50e1e17c855305221cfc1c380a1269a24a445396cf11da449c5f148ed8dee4db465343878dee07b439f8387194d154e3ad8cb2870f0054a4d43318aa61e040a4854a83db0a440f683870e8a23b449781ed070e166419882f9269a24a445382f9052207b43b183b72e82028461187d518c6359c5e64b0388361d8c372865f28fe5be446c88df22de246c8f483ed0efd24be0f68745283a1d6c677468d8d1a1e9a476c59f289d1a7632988ec8c5b476491a443b8836152c89781490c5a101480143a597ea0424626434f98ee0bee0848c1683db0bec1db81ec85f707b41c3875b05f64a041c3875b069e34ec37482910212302c2ce80a10f0e0be430083df0a1624bc5818cb311761b0c23c9701074a1a721a7c75b0522042460583df01a64b4c93f93ca85f71d6c68e41ed83da5b943ad8c6883db4aecb72829105f24d3449488a71256237c1c3859d01421684934927105f6194c0f68c6285f70e1c2cc829105f23ba4b2c8bc9179635645eb41ed8e7e1bec2d1829105f24d3449492710a6622844a889232452229c42e87630f0e4dac1c3859d014216842cc864f0cca199c5e686450c8e0f3c1c0922105f610ec115823920da154c1a78693025e012c09996d91032059462589cf0fda034c06a81d503da021295dd6e518b949c61ef82910ec6229c5818d6718c549a6360865f269a1b943b1892b1252248c45a88a722de1c343bf83ed1501499e95d92e8a0db1d8ca3d91e893bf246c4ef492f925e1e9a6b9c65f2e9135663ae92708e3b22d438e4b2584a25a6a399c6650ef6171c2e480e70a090e1e1488b2505f21b043b18d590f520e1c05087971252229c3994387870e0a443b18b251ab21e9437693450e8a1fc42858ce49ab30be4a3d8b2585220be43ad8b25079e0e049d88937114e4c6c69d829105f22c941e793b1126e229cb2c864f070e1d8c1c0968102121e8c3ad873f18d235043778d7325892c96592875b18152c9614887631ab20f349d88937114e359c592875b1a752c961ef8b249acf1d1caa54d598eb648c46344cd598b204245fd4c3ba4524cea60fc867149b14acba5468da4ce4c4a1c3cc1f24d21d6c6059231183e1d6c63483870522307c93487630eb60f3452683df0d1929365f783a9182d1a3614887630f5224dc4538c1f0eb61d1c59296a519aa0ea46ac43878e8a30ec9a18291014259741488763079a1ea449b88a70f020e1c17c916b0cce194c332864f149a24ec3f08c1f24d21d6c18985c70b92078c3468cd528862fba346c937114224e444888df0d862c643464c3b8522307c17c875b0e8a311c361934319025974a0e8c5920da2c6260fc2f9269a49a460f946305220edc3b187451252248c453916f24ca1e943d48c630792507437687630e8e5a945e54c1f983e0a443b182f90d82359c9bd4c1f85f20a441db86c124d21d8c3a38c1f268a318c61d8bcf25d24dec49483c92b2d49a6a42926905221d8c3ad83cf1a3a0ea46595485a4d20a44084875b18d2518e3a3966ea4d30a4493482f8a89f4d0c05052698ec61b041e7937aa0db49a48bd4d7385225964327875b0e8e59b415b90689acf0f249de41818e8a060260fd47b24c92c96932892f960624da0c0c58703022c944974b03914e23a414882f90e8e1cfc6b3973d263529363b1938b27aa52ea346c68d149a1f9c946880b083641b42a58535024d061e0c3823295d3510c60549a18f9a4932399c7630a9e1ccc99e483d879e2352148c83d183e513c17c86c105221d0c3a083c315d22684b428b1d126247dc5818af50506586a574c75b1ae6307c2de87cd107a) (ReplayFast.packedGroup 6 0x584490d53c78c12182c6c58d950ca6366a9d5c7490ea60dc415b941ea74f548c71d539384c60b8c1115389832e062c977537fadbe362a4d0c6ad0d4226828cdc60f0c1a466a95dc31f1ccd342e37186e71a152cce9bf8b33002a4aea9bfc7d126754dee6f985431d194dae350874303361e829aac07700de1d243a887530e9e1d0c0cc818f25e14cee304860b0cfa4b3c5995327833612ca990ce6f1d760c7c70353098e921d443a9874f0e8606d40d792f0a5eb1824305807d00f61a0228ec60b0c1a147295dd3110c164aea8cdd19b24c54b4ea7e8e52a59f182c78c92bba4d6197c3288d92a4d71824305926b1b114a163a98743067218243058f191cde3aec703831f225d49c63a48753057a0ae41b75267821a4bba92bc2ab032e488eac28e4307e638fa90cc2630445476e35386af07be54040d982ca9bd3394c6f48e3ea3ab3aec1fa8e5496672ccc5e086091b0a182c6c786a10e8634fc32991db272a474e9c387a09667474c8a18005077e2cca8e9d1d30c12361430591d51b1d47ee73486171da947de35686090d42183423391ef897210a28edc7cb2621476608a957ea3ab34fc3298f188c731d9432993270c71474e304860b0cf9450e00a87cea27f11bc482512f978a2edc3298bbca24f11b4942510f8d7624c2836c0a11a4d400e83891590b8a453a7d3c96314fe348453b4fa388d657e275cc7630b3a597461d94ce9d6759743c04d738d8e195ca5e92e89ae345347d184c5227d359e7ce84cb227135668a89143098a3e9a692c6fd090213ca691d26518c53456379805700a2120492b491f8eca247a673c6ed2df5335e37b876f0b45308e035806f0ab9304637986a309aa1ca254ed235153a2cba38ec6bb0dca1d8c38e83e707d252c238ec6bb0dca1d8c540967f0e3a24e25facd250b3a34625f1c76b079e4b3a59dc76516752f5650f8a1d00692d7e63281890b322d7ca718a3f29bd2d7e1ec8c648ebb06249bf874d0eaa1d725a2c0572bc92cf63e88f0c963316c400a87bc91eb1ba413986cb11e92c5e36e827d278e1e8247bc7a723f623da54ec46108852a663c88bd50b0129a63b487ac852314e429d86a30521294e29992a6944b16e43de49a1817212ea482c60b0c121a0a422c6c705f91fc61e894d68fab1b3c9ca47bb8c9a191c204843e861b099c1114287861a0a1c1d8475b812a0cec19b826526c5199e04a86068c8b026401a46298e061f422c1d65d1a8d0f6e3919378870f0254021804106710be69588d1e85231244242862883db120475c40958fe207b400a85830cce191404a82910e7e02841ed8213180e0be48938bfe85f30be49a6892324520a442078645012a47dc4338387246e2fca1edc2f90b060a44050934d124648a449488a72cba191404a83130e7e0f6c9108bff179a219c3ea921887b7155c17c858305224d3449488a72cba02543ad873f07b60f243dd43db8c8a025414887470e7e48845e6970707b648642ba910e870f0e1c5f445838c8a0a443ad85831063302c1098c688fe34f6c04a4009801208423eac59910891cce026928e8c8b0a4432280a103da005447880948c8b025447897290faa1ccc14882f90e8e1cfc3f89127081e345c32292d28fe316f43ea8733012a1d6c39f8d1d0f7716dc3dd47d587c20252399c0952f2e02541f082910a9e0cfc17c875b1062229c39987650fe2060469d87d50c9e4e4c65b47f190620a4417c83130fe221162a785331142151420c8547114e4794360934d29a2243c4918147119e23fc91492b72712159c07381030d26049c407889f0a0a197c38683f90f0520c617c88bb1252219c9a687f1812a1d6c8db8cee8e670a442a788a70f020be48b586530c9e1e243008533254e22842a3810529760c4c3f887330eb6510c69d47338a9e14cc2a3814923ca243c4678ce70e651fc619f82f90eb606043eacae91a751d76b7087be8ccf1c0c33391d30129199e04a873f244519169d59443048607345a24583a35a02522a5c6e71ae51476232844088771b4cb2b440f8eca1f52198cee911be246c2a7916b0e6e4bf2120c6c127f24d320c0c6c119f904f6368851d090a160c259409585220254b2e840f03020be436087971252229c3be892b11be5a6c103878306f2228439b8547024205c204ac75b03da35240f6875b2c1e1d1419887f103da347c120833105f20edc189859103d6363475996b70a9a16642ae813d012a4d32198c43b066207b42a5923117e1152e0c0853505f110ee0c081ed05f210ec29ad2671dd110ee1db8c4886630a4410981ed05f21d6c3a38331122a1f7c8ea934d19310cc614881812cb1090614881ed04820be42078c0d03024d34b938928848306040f682911a8609041ef92d31a7a1b8c58b4241a74e103a0c0c29105f2197c0f68d4303da0c4c17c8291081e060429a8331070e199c332853325d224a4450895114a60902198c6670ca619941898cd7153a2a64120c41b0a661b049748d7f125624a446f8891114220c4b0c93b31906151408580e302964bd20c0c2f90522194c0f68d3d087606040f68d1e830306042d3854a8303060439f86ef0c9e168c962840f0a6a0e1c0f682910e8a0cc46918a2518b6084c1208bfc8a97103c29a838703da0cc4678443b8eba1cfc377864f0c8a190c29a838705f2103c36082910626106c050965d0f2e)))) (q (q (ReplayFast.packedGroup 6 0x5bb40ad94849b1f2a24598838d0d4e1a840b18d931b1e058c35386a10bde5bb43964d9382c60e34af883969b1f5bb439549e99d0a18d477340b595122cc41c686a70d423c6405a8163072e5bb4041872d0bde158205ac38d13d24f5c05a49e996621a9c357826904be3a741fb83e91ca6500476440b596623b647808a89016a182c1c6860f048a2cc44f48d8f02b6474a6c7c2eb071d27a635386af00a25a62175c6a10d5e557c353808505d658ac6c982a6816b363c598838d24d6056c1c780410c1e182411180b5010a487c55840b5808201a48df812913d202d4a5e526b96623c0476c91d38a8638126c7c38d0ea618243078743000a088c9f44a898c1e18248e98265044600145988a890f963c62544c60f0c12474c1328223000a010c3058d8f24d60edc5448651153e46fc631526b8c12182c9bf4d8f8c12182c6c78d850ca634fa8e9d26b0d421d0c8e987cb24d54f1e13496d4a6f73c6476d86171cdd4b4e9d38e52a4d72cc43048f191db639bc30b926b1b09487e35786a107860edc90f89ed299a5344156521f8d5e1d4c350921b03224f1a8edd37b1d2d46fe357875327b52cce304860b08de54d2598c60b071a09b430493d70d052cb65f88ce1042631221c6c38d0d421d0c3cd860d166246fc596860916661c84ae4838d29e641b4002860f061a1abc3a995010b2a487c0c9921b29364b4c0ce91daa5a72bdc1da8c48a3b7106c19891db1d1a0a4c59b521f8ea618243a1833b2a4a55545db8bc506622dd2596c6a70d422ccc396838d29e641b4596921f1e02597491883b5192d487e236856102c605849694b2d800a182459b8b2d06622bdc2ca8f0aa37f2cc41c68005166618243a19219243e1f1c391906d237e2cdc596833126962bda8dfce6d0c1255ec8df8d89041e2f128dfd06d0c12552c5db854f07063c048df8eb6aa97083caa5557b9cda1d4c350874306ea0cec14c819d1b7d552e3a1833126962dd2a95c4711e0d487e350921f071953ce3e386a70d421d0ca79952b0e5d53ce35386a10e561cbca79944f84da44fa783c26b12092cc61c6944f0d421d0c7838b310f4144bea8b906c9663001490c86af0ea618243058743032a067490d833b225e526c1df8b30aa371a8490fc7430f353c1e1c6944f16661a843a18f070e4e1e6a783c38d0c12183478384290d5a1a8490f4f078d5a1824350860b096e546c7838cceaa370e34002944f2432182430591db2462526c59886172a170a646d9549baa162cb290cc6090c1e4862a27c38d2936546ca91860b071a001459886090d42183c1ba944eaa47182c0028b310c1218342ca8f070852106c74682971b65546e350838d0e861a9c3278b330e5a526ca8d87a0a89f44bc113944eaa371824305860d095a3c1c0cd84290836544674694ad87ee391aa4dc38d000a1abc3a98609165a52b4a4d9501032a486ca85c3b5191954061c686a10e861e82a56c609071a00143a487530c1e088c8e1826506de0dcc0da9222a9370e34945c0050c122cb49458e5b28ff0a5c6d3528b800a18245968299052636aa8edce651b4e125c730438dac1e476c1c68f18a3b74a2c8ed8b330c12182c307826d2a4a1a0c89f94ad08e251fc9e7956b290a1d4c3a1819d2352526aa3fc26d227e51faa6bc3b3193153561e083b716c951fe35386a128fd534601f86af0ea650a490d94cd016e04a48fc54ad8c12182c13694aca99f1a9c35687530d422d944ce9613159551feb07872ea517183c30491db246251fc1c5928b044610ec599528ba462522494594cd876e0f0c57654bd9b7e39b414c8b39076e2bb2a56c46b0d055276304860d2a1a10a42c891f6a93754242ff906ca9131abc35082aca90b5444703547fa3b61abc35094f7055a4e4aa27c20f1cd14fe66d28e3f052a38ea4f4c60f0c1a01c44f453c7855a25d44b99610a4af0aac11151dba3b6488c8ed838d24ae2cca943c0b70559495e92b8e530e46395292bc3f51d6e1c8c75d51db9666476c94382e3056e495c35787530e860cd4a569393956a4a2e59c83b519314a1e3a4875306de06d41b952859d3239a414a8dbaa4af0e3459992572ab2544c35386a12509495e59986090c1e4e4c3a98743066e0e3435786090d42183c943925706194a1e75b83f31d394a1639587cd29fa394c35386a10e5617cc3964d9380861abc35082ab043a03d40424aa98c12183c02182632516088a54dce590c2e39da1c6c64f16664fe41c68a9b0c1236243278aa92c1e5472554c60915362ccc327838d275605645548d9305ce4a1a6c9c6a70d4211b4a3f4aa985ca2cca54dcb3315520b94305944f1b262ccc327838d15362aa49e3957b2756521435386a12c1e1ca4942951b01f6054caf354858c162a6c35386ad0ea61824350860f04c6088c1db961318c551feb078728a89f194c6a34aa9a89e2cca54dca9b0ca62aa2783cf0719c1513e32793f98d421a9c9fc4b31966e194c598438d8c9e1a8459986a7071a4fe6b07872a871b4f1cb07944f0c164fe4599864f0d421a9c39480fb04d20e32a31c4672a190e36599864f0d421a9c39487530c12182c3a183c1225e0e3456a80850a4611b42c18f02a89f2ccc327960f278e1824a7883c316594bce3a487530e9e182c3a1846125e52a263048a8b15121a9c35687530d420edcb098c8ca7f32a7c3298aaaa7b7) (q (ReplayFast.packedGroup 6 0x13962218ece85d7182430584e484670bac1198e8c8a47035cae242eb85d63af435386af05a2072c16444e5ab46553a175c3c90d4e1abc163823382ae5bb473b804d108200e43a486a70c121a84307833f243e014c1ac815709ca1efc76d85db1db230a412782330c6a3b3c11681f11cc2010ca7b8265044600143e587cd05d6148c2318ed10e5a3b4c9e7814b1b66038c3f345db8d4e3b6c35786090c1655ac16344e5867e2104304860b09ca018c0a3814b1c8e3b4c2ed8ecf2baa3b6423895a289cb0d6475e833f108200e4304860f10662aa476c8c29138a08b40f88e61008653dc1328223269213946eb80db01ae4c72272c0530c1618348ec8e2f073e318c31a8ecf09ca111a554caa902ae014c19f804d10824da413686090c1e010c042913f08923b443f380e301d24c766d993cf1d1920ce125824f1d1a20cc76c4aa982ae014c304860b00fa4f5c124824b049e39847468ed915524c729ebc0d500fa0134304860b0fce30a4ad18ed8a6d357b4730521f867e205490f531786ba0cfc90fcdb11c292716026824f0fcd0e26026804b1cee0d7470a42d587120b540a681431c8e385442fc053021a06cc4e242d585aa217c90f824d009a1824307928f24324f3c1458db3006e1f9c3ee8f1b107e08b400680aaa51f0134730955103e24c5a42fd21f07120104126804d0d5a1abc304860f068e0d0c70a8ebd00a604348fc9401039607040538e471bae38bc9e7814d10be562caa89368a43f4f5c76d485f81b255e21c4c85f1c8e0de433283891bf2398418f81f10292551c126804d05aa0e0476d93d70fba4a3c41f828b045e487c76c86351d9e4f2423084631da23b4c2e295faa7af1824305844918524f5c76c4c2988921144544d3c91d9d217e1bc866528020e22332c7530e860cdcaac43899bf20524aa3824d0456013473081f1063e08b4420883f106a217c544838905aa20cc3ee86651db120ce304860b2ad63b6a18dc4491e0e553a16ac24d282e39840f883f31d1a30a416a8e47107e500411642d590660b5442f831aa8030d1c1a18e15036a3af218dcc291c8e505c730805d049a0c6c1f383891d7a0d1c0da8e1486df0af41f38ebc85ab505c730822b07060e04544940127a6385416a8e8d06de391c614c3ef01b255e475e436f86f21d243a981b31bae03747688c29036a0dbaa0bd41707e63a32a0bc6090c1e4f3c6d983f507ce035c7238ebd0372375aa00c379045604bca0f83810706398454493d305160b5474683f51c8e30a476880e31b664c9c06e8dd6a64f1ab43509327281130a6304860b2c823b64329865f1db61c9c61453d784d61c8c3405389828e049a99dc44527d63a94943c3f91d19478614c93d29be703640728dd098671abc3509286938b01049c449738ca6194469f43879c2204346f941f98d4e1abcb6540b592e627141c380b503f20f2c5b2838d878232621c3c97307921abc3a991e0816b07e44b983c9071a1a9c357860b016a469c163921905c61f2c99d40b5816a1d4c3a18339070e25cc1e4838d0d4e1abc9eb805527d630cc16553d7816a1d4c3a18339070e25cc1e486a70d5e0b3c0288c33825203348fc4aad8692384a0fcc005155a27144b983c9016a1abc3a986090c1e47846468aed03f2089c9eb8b6483f31a9c35787530e8607e419a9219058d309e75b83431d052ab64b983cb138b2714556960e938b0e344e24aad955a0014613921f2a35309e6138973016a0f9c75b4c27871a182c61686091866309a556c38d0c1630b43048c2712e602d45568c331d6e0fb474e4aad92e60f241c686a70d5e2ab416349c5938a271c35087430f36500461a521f8e46487a619c653186550061db91bf17b94fae305860f04ba0912944d1bf00aa4a2297ad4011c854a2635386af07b24a248df52cf8082183c306809f021e00d2933cc8f1789487e97a96dc955b182c307826104892a960ce92ee93331d4c304860f0e860e1c19a8337279e499a4b9c0b50c122a944b9802300d63f3c4ce812d2aa925ce5528aad000a25cc4cc8acb076a46fc5b24973877e0ecc4b991bf15d92ab690f8aad178e0ecc8df8c98a43f0f0490f51439c1e387c31a8e16954b0e343058743016a1d4c19a91a70d4e1abc304860f228601bc036805104460b2400282e3241a2a943e592cea28702d43a98743066e0e1c35786a127d6486ca0b8795299a534421d82ab28f24bbc15e91431d99505e3a986af27d6486c1c6860b0e8602d419a91a70d4e505c64c80052432488c16481b9058d505e9f580b50ea61d0c19b83350d420ed4a0b80050f4248640cc9222a82f02d43a983870e8651e48fc86ad0d5e2ce405b9576a803540c71e53eb816a1d4c1c38743066e043c9edc17723f14f5e1bd820f1cb949ae9358edc9b1f363c72440b5816a0e34a2d950ca6ff4dfc22e845b1dd54dfe9f58f00a51718243069506a4d73bcc31a8e7a9b271824306858b0851363e71e86351ca52cc624a842893d327a478c4a899cc2563c73b44458c16183c22240b595122cc41c686a70d42363c05a8d92a43f26641e183b7299d474e73385431bdd3b9e6d98db90a86367a05acee7071a1d4c304860f0e860e443e68005282e02d477387cd071a0e4435087430f42056c195819d2dda548c9454ee795123b9c3e3960e9dcf363c5448b31071a1a9c3508d938e56) (ReplayFast.packedGroup 6 0x364cb3085912a1a4d5424a87490d4e06d40db87bf2cc6375c05a4b558d5a1abc3a986090c1e1d0c0c6819b26d6065c90d8e011bf24ce4a0c86090c1e089c734832115732d545c283bd1571385635686090d4218348f74df98c1218342144dd79b7236dc6de85bf29e936ce30486429af30d1c4d547f58fea53d2629cef1098a3b8a614cef71e2e16fc781464580a6045432242dd8992132c76e410fa84a02aa003ced5021e001c6fc81991c8e0b740a78ed30bca3b6a16ec0071bf20664723819d1b66064c71782dd2aba3c6c41480df021e16f40f24aa981be56e2544c10702652416036806f120908ce28e8d26821f08cc08781b7039e391c1f58ebc821f38540878a891c5d043e11980071bf201040878177039207e48fc4a89800e37e454481991da92a267238a891da92a9602893749513050408380071bf206746d9808b05ba55743fb87f3102e20dc40f813102d60cfc1d983f526763a9473b954527a6398228ec6090c1635b2224c10d23f10cce390867c84673b5411980071bf213941998ed7000e37e476985c108910cce0038df90a3a3b4c0c98199033a38bc7238db3029e0cca2edc051259d147611980071bf213960ae87e484673b44272851d1c8e039c1198e2f0bb656e470a45db8a3a391c2ed83f707d62aa474645db800e37e4086804100a608cc552451d800e06646fc44e59da23b5c0038df90b8611260cc8e4686df3c6caad4333aa520b761458299052e398490c8e8c85ab59742aa4233800e064c6fc4007800e08cc752812104aa094474686651cc1001e16a8ed104663a940a480071c2a040428e8127101e0b7441c80e90bb63a3473b93ab27d50b760258ed104663a940a480390c16183440787ed08921134272400785aa3b441198ea5029200e402983331512203c1b780071bae01243f3883505ba398418f9593024e38bc07f80110422542c322c60f0c1a00fc32242dd85aa3b441b783330466001c6eb81210ea61d0c19b82330242199474680491d4a052401c86090c1e544c1138ed905160b72003ca89101e014c1198ea50292001c730804323b238bc081831d024d001e544880f18523a3416a8ed106de0ccc02982331d4a052401c831f2b26049c7178007002247643f3803f106a36cc14a8210985308cc75281210cca3984ac981bf1c5d0dbe1198ea501d20374746836f1bad2a2616a8ed110722a2407480dd0bb63a346eb82b91ced2a2616a8ed1066608cc752814900721a9c35087ed009e01340248ecf1cee375c544846308ca3b4c76c82b90ef63a3439687091a7d2a2601c82d51da20ccc1198ea502921fb40278a88866711242268a8885ab08cc75282d51c8e4a1c16a8e4704663a9461483331bad30a61f78aa9857a3af2199c2d51c8e0ccc717810304663a940a4851d024e20ce40487ff05d70364ac542d5866638bc08182331d4a052428e81271012207c35386ad0c16183441982d51cee4fac9d582eb24e2375c0db9721011e05b476b8a9d256120ce746823307e63a922ebc08b01c202aa28ec233063a3a92199c3330a3a391a199cd79046708cc19995108713022405543338a3a0cca175c5f31db508ce19982331016182430782eb1b6600fc04c93cf1cc20c840c68e47028e049c07f810123f2014c70a42eb85d608cc78d85d71066375c0448389015520ce2eb8833066608cc4058aa91852391c0a38127020206fc70a4c298ea61d0c0af91ab24b1175e19980df01ae391c0d68dd689e7170462995fa87130a2c6144333866644fc72382331e3638bc1c48db302060bac40586a70d5a049c02e814b027e56ec7698e150bae125423695a52792034c279433384663c6c71783891b660ccc90f8e8c86670384199955aa43f44fc723831302be496289fce2f071236cc17582331e36557414583331d1a30a613480fb05da1c9c76d43899c5e44fc1c48e8d243e040c119880b1851487e0af82eb01ea00fc1198835029604fc7698e1508da46f494d8e7704ca3984149956c87130bac01f81030466202c1348389024e052c09f8ed31c2a11b494d43898c1e18249e78388a27f38bc08182331016391c0a38c29824e20ce18994f707130c8473042eb85d63a34a5682eb1d1a08cc41a83891cee176c78d88331b66066c76a48338666556c717851d831e3b52199c6090c1e0a2c14a94151cc10bae1198835071239dc2ed8f1b05d6375c1998db3011202ac145921910663982199c60f0c124f3c73082eb04d20e2473b8233106a202c09086a70d5e1d4c3a1833b064255b4145851d013238bc0818127027e385419982ce8a3b1ab435080f3096606540cd8e2f1c8e040c9c442eb871239dc11988350bb62aa4175851d1c8e051c7308249057a3af4947833f069238540ab96ec9553014413482331e361824307804329ee088c9e78313051636cca1b955b027e38bc8ec8e148a3b08cc41a83891cee398428e8db310670a64ab6451d8a3a4c9a2edced10c12183c07480dd01c6039c7468dd71b66391c9e793271cc21476145956c87130bac768838901d2037474682b91bad0bae22482ea87131474222835d1c2a04fc1c4833f00721fb440c8db08a3b182430785db103220144198e8d0572375cae280c91b6612fc26293cf1d9e398428e82531db120ce222835707d23af2119c8150466176e98b8444846708cc70a881511dd))) (q (ReplayFast.packedGroup 6 0x55a40a08e1b021a014c01a848708512d56684809f000e38546f4851d17764dfca8a804517722d54966825300aa2bfc7134b55800e38546f48b550092027ca8a95d896ab00ec5aa8d2f0322389a684c09f0a3a2eec00395151bc63c040a781e5104e1ffca8680c908be342273bc7091ba213147484e2f809e013473c4df988f20f3447a46419bf2001a28ec09f0c82001c28e950d01023854a8a906d03be17dc35087490d4e1d4c717872d05725bb415e8e39839a0dda717c6a107320dd439ad7330f951476a8a81df0d4e1a842ff8d270e52147478c4641800e38546f487350c813856041950c9bd31ab4304860f0c1a088c99c84288c83027c5dd8dd526fe545400386411bc6374c6e68259007657646ebc04f1b663762320c09f0c8237560a78ab9829a3ab2320c641013e2eec9bf9515000e1ab430486a10c1a2ee455c819123dd34be01d80371b4d2ee6629809e9573012471c8e2d1c4e096401d95d88c83027c5dd937f2a2a001c35686090c1e37e4ab493392a1a190c03780830446377c0248c532aaa38dc5aa87530e860ce435080071bf2121c02291f901fe1ab499c809f177658443d08bb90c822ae2629c2d92b152eee073956e97731f9c9669583056e561255cc6ad0d4e13b46e28dfb1bfa131455c4b55807200ec6f747358e6a001c6fc87530e86183c304950d01061ab499c8223067255545aa80b91e152d5604f86a70d421cb4556c2bd2b051cd6003809f2a2a077c35386ad0c121a8430685db08524ce439a91cf05ba560c15e872d03a217dc11942dd9c723bccbaa8e1e81631d243a9860b0c1e09141608370815f39cc5568ea2813f001c04f80af0162543416e819723ed27162f989738e4e1f4a39ac7530c12183c3a183352a1a020c11142dd808a54345dd91f681ef4a44a9686570ca634ba058c09f000e02bc0cc80b08173182cab98b5512e6197c5dc40b180a20114307860d0e6a033401a40af813e0b7405c80070e921a9c35686af0ea6377c94585ed1bb6063c0cd80f72a1a36cc6e4921b26aa376427681b5036e37546f087bf073e4ac42618c4c813f02e400386090c1a372cae494631ca6271471d825300760144022860b0c1e392c22d809f2cc239340588e3f18a603a405788372c66382c08691f9012e4fe46eb825f2ac1375e71e93d30626473a057c5db1c4a1fdc72786090c1a55242148da5092a022c05740b19c96182430680b101c6375c6d24969879a318a058c9c51c760ae471e809f2cc239342ed8e531c96116c129803b00a20114307860d0162369404b803501fe043470581451bd102c671e804d1c4a394c725845b1c76094c01d86090c1a022c05887e71e360526aee8428816338940458e3d2cc239340a28e0b1bf212548e78313053202c204fce531c96116c6f68e151b4a038c4b4809f0292052c72196bb1c99027e4e28e3b057238f40268e5304a600ec02286090c1a1f9c78d809f1c4a2cc4add409f857238f4028860f0c1a027c8ec80351c1603fc6f4d2951b270d2415e8e4492d3392c70a8da501c637b4729845b138a38ec129803b00a2011435386af0d4237a439693f9055225a46c991d91c1604fc304860d166224626c9c9691b4a37b4712955b0fee1fac0a58d929c2b18343048dd7885212bc7274d93acc23932629ce431ca61dec62949c59ca62714721825928c6392c22d86090c1e1834b308e4d02a21dec62993cf2432369414584290c86038c24a8e49009e2462629c6a70d4237a43968d3e938b394ca318e4b0c12183c306826529ee551411183131bda5984726814b1852552401c828b08b61abc3508da50556038ca1b89c5057238f2614c6ad267237e216ec0b905ba39525ddc60f0c1a014404b8bba85bb001cb3082dc977700d43a88753036606b408f473580a21d443a98aff0366047a16ec00728960b746f281bb0e692d563058bbb2ae51cd60f586a10d4e1ca478c8c2904650b76a31800681ef364c93140b9800e03dc39a80072a1a119c30584bf23920b74629860d0c1201bc21480c3000e2d5402287490ea21d4c3a7874315fe06dc978811f017247e2684cef3098a3b92682c4bf0b3e53d2580cdb5099636f239ac60b097e472472484c51ced03de003860901ee1cd43218e488e6b001ca31873495ff05d49ed4735800e182430695c916fa030c35386ad0d5e1d4c304860b1b6613b47728dd71bf212540c680bf26d638c490d8aff0e6a342463183bd16012bfe6828aff077a314239ac45b01ba194439a85049baf36cc6fc86ad0d4e030c2768dd696fb18243218edc81ef001c7178e7728c603dc5aac1970332385207bd44b28c63bcc228842d0d4e030c3578dfd16aa2df40af8ebd01ee0b3c02291bd27d611a419f835d1dd63864a1e88151e363a9275ec0c30d4e1abc1654b7d9d821ab421686a7018613b47548b7d07da3a4a5becea91bfa3bcc3a986090c161d0c3328e6506720c7c5bf8b7d0ca62e0a5aacdfd0d5a1a9c06184ed1d7a0adc935860b143601145aa93089d7b00e4779804901863a4caab82572cc23bac0a587eb0fee3a96304860d08523bbc24a84af2be636da730c6090c163982746c44f2c5939dea318e4a9cc31c949064e4786ba1112717c0071c5e393c06e86090c1a10a424a84af28423692717c0070d5a10b435380c309ea13b4304860d16aa10a46ebc0c31c2a) (q (ReplayFast.packedGroup 6 0x39cc73e82692bd1052604f82bd00a20ae43078609279e017c40d884702920b741f58e7485bb183c30493cf007e017c06a8349068e397c75181f104d22ccc0ad822f010a3b2423086351d7d052642383eb1cbe57b473a40b190322214219409f81ca039c3a887531be614747498051012e00fc8fc809f025e3a640ca819d023d027e70886450ea61d0c3a48751039a2a64028803f012e47e41c38121000e10448ed8e99095a178ca0480050b2d019e304860b0665018e22687ec801711443f64007800e5984003944b000e117c945809f03be18243078067048e002c78080b104ae088c74b8005279e0d7421d85bd0fa65422005c00708be1824306954900ce0b7412781490016001c22f928b013e10a473d85c500c510a604f814900ce0b74129800b048e095c222805f000e117c94581df0c12183c72384290b7a54242e28e650446001421d87d2888b1abc30486a10c1e495c72d4429888a0cfc00382b906ba37bc6d38e0d1b9a57148c18db086bb1824307822308765274119406380c6017c12386090c1e37c46d492cd29ee088c189828b08510b760a4806700c6017c123800b000e117c945809f0c12183caa18e0505ba53dc111831305160d746df8429a86e577a1aec1491c0a027c22f800b00ce001c945954305ba182430793cf07ee3a7216ec06300be027c9668445067e0d749508e1e8293019c005800708be4a2c04f9545259a064c222835d01620524aa182dc82935514966844506ba017c1298b551c1a389c2e295b881633c041298e6680cf002c003845f25164dfc04f80450c1218340338eeb1e02039c05881492a925514a8684291b72064c03e8083092a38d4aed95bb1c361ff4224887518661424381870905da3a5a0a4c06716fa3b7c058809f000e117c9458eeb01ce3c04ab48dff0072511428140b1800e1824321800b06f226645dc80671b72027c003845f25163bac073937f1b66190424a950d016238d46b595ba8163001c22f928b26fe019c4cc8db900160de45dc8db30c82125404f8eeb01ce18243078083032655a43f38f1b01660a2c11182991ccd019e04f806703c6027c033800b000e117c945937f16fa36cc614814f0c12183405880390fce3c6c214800708be4a2c04f85c51dfe053c24a84af1b6e0524af981c71bb502c604f80670b8a002c003845f25164dfc5be8db3029e0de4304860d2a9210a46eb8bb91b6e1254056d5f70fcd019e00386090c1a2cc4003845f2516027c304860d1a5e117c003928b26fe002c6148b7d015a36cc04f814f06f237a40588bb910ee1f9c0338f1b10ea56ec6e48dfb032638c26e4d28b1baa5514a868dd7032601f40418509098a389c6e487030e1238ac17682b9051619647144dd59bfa37ac26284c31b8a071c70148779b66027c0a783791772019c43a88771ba902c605880069bd3117c003928b26fe002c5be8db3013e053c01c87eb0a0720ac2814dd5813e053c003928b1b6e36d4ad38dbd1b82174c16a450383ca027a056cdb3013e053c1bc8007251618243068429095e55345dc87e700ce3c6c43a85031dba36dc8d280ac977300e401d80371772367a6d9ce2f1c8e547a697d5492a9930a600386090c86027c003845f25163bcc0739543029e4dfc772804f133236fc01b95d89333001c22f80b18c121834aa4400b800e117c304860d0162002c4cc95491b7d2666003845f0162002c04f928b0c12183421484af1b7236dc6d7877b0b8a164469340b18e921abc3a986090d42182c30782471332095c12c8253049e3a2472e8e73044a088c3328055057202c4ac34999848e1824305860f1d6e095412682511d3a3a0c7368055048a0ae41128665275602c60c98998801702c404f8dd5000e117c945937f00163c047798eb7013e037c01b80070c121834a8684290c8601f404184951dca013c7468919113a53f414585090e060bb2005c00708be4a2c0058ea90162027c06f80371baa4dfc6d98ea7009e511444e86090c1a5434214807d0106125448c850905160b5c38182ed1d11002e058809f01be00dc6ea800708be1824306800b1a5e37fc2148643092a3b7ca2287f71851375e6fe81931c6534be3bd8d27000e182430685910851002e058809f01523754003845f25164dfc6d9800b0ef65274693400b80163b7a058c09f1baa001c22f928b26fe1824aa18d2f2a7602c4756800b0c863b7a005c259013e037c01b8007009e51143fb80370fce202c304860f0c1a54342148083092a02b448c800b0516049c11192ba8163027c003845f2516550c06f80371baa011430585c51d521dec12c814916fa3b74a2287f71d4a54346ed806f01064764058926b1a712df66d980068293027c003845f2516037cabe8b7d011600dc304860d288a1fdc0a44d2f813e037c01b8dd5000e117c94586090c1a10a43218495032655f404580ad0fee34bca228edf0b8a3b72697cb5504b255c2684c26d24a530a605695f3011637742ed8e349773369caa28dae96ab09641298ea92a8a3992224c0530891117e00386090c1a5724003946308bd147607280df1b55121e0a781411c35117e04f80072a2a4dfc70a8de90a3a2eec68484871bba37346eb814f0076094c03388751bb6385461486090c1a543403e845f0852125428485030e060bb473b4487813e001c02286090d42183c3068b55029e) (ReplayFast.packedGroup 6 0x17406a800708221d443a986090c1e047c02f80b11bda372c08080dd01b6392c71f846d279e05240988e3b25a638f419081271022563a058c7510ea6047c057801102c2066c05880dd0abe3bba058c05f0336377a057c011015e066c02ccefd00b23802057c00d013f393402c8dec80bf00fc307860d154901662a18006802300340038411013e038402c80111c7e3a640cc91da802308c4058809f01ae00340578011067e4fac0af8e0b1b96364c71e401180b2027c06b800d000e004415c8dcb1bba150c6e281991bbd0046057823102924bcc058809f01ae003402e806100be001c15a815f1c7a363c72483ff086e574444380112b21057e0af837d2dda2ecc6f2437d8e921a9c3578727278e00145df88530f9d0ad6118814925e6027c06b800d0e921d4c3058e0b1b8e450c0dc8377180902be118814900b24bcc058809f01ae00349d593eb015e0ad41be8e42856b4eac9f581490e864bcc35082b508523024a8e89c503321e821bec60b1c9a394c6c7877b18550ad690c8005275605244e2951d181102be9d593eb02924bcc97a80af056a486400289c51c420d1c74242b58c12182c1be8e1b1c3e450c20282b486fb0df422240afa7564fac6e981b9015d0df600384110c120d1c7418a9b06f9111675683471cf910a600386090c16474c22093e708523c02220d65d181108c604f80e101ae038c0068e4b1bb63a4c15c8e7b1c321d2435386af0ea606e47608377037606b41a487bf07622f341e680b480b354fc118809f01ae038c02c8ddb001a392c35386ad037613a2118c059013e038c0708e9301ae376c15c800d1c9602c406a87490ea608c4041847108c649ac22081b906ee56ba220c09f01c6038474980d71bb60ae473d8e19000e104435686a1096e18243058ea927560d1c610841b17d108c615c8e7b00a2058470c80070c12182c306844104624a0c0428ea92756098c13583471cca3bcc93584298c2e3082118c7490d4e1d4435787530e862efc42981ad1de202d454c8d0514210166058823100b1101600384110c2e2a6ca7d83471c19016604f80e101ae00346e58e3f00b200340a482b91b1e394c028846d01aa001c20886090c1634b451d93a72506098c332815d224d02c604f800d080a02c4214800708221ab435084bb0bd617a472a442981c2035c00680070c12182c2148dcb1c7e052415c8d8f195a106c69644298be617ac78740b1813e038c00680b0880b027c071800d25e602c60f58e4a813f027c6da800d1b4a02c40dd8d9d01ba4bcc6db40b1813e02c46da435d811e032a058c6ad0c1618349799235088d027e6d0809f1b3e04041ae84050b32001c1ff842d001a36943a486a70ea21d4c3a180b1160236740dc81ad0f7e2a6468280b4880b367c080800707fe00346d284110162130c6db85f11dcd0d760068da51b7a0d740dd8d9c86bb027c6d080db1b56367c02e840506260c84aac8da6846305843f2409f801a36940cc8dba801b018400380df01b2027c006954d1b3a052415c8dbf1b5201646da83ff0c6a08c46d0835d1b46041c21b84f12a410d7600380591b6a0ffc2ed8d9f05bb573c477423181be003404f954d029236fc06c8d9d057236a402c8db50c6a0b7402891d904610b7600386090c16010c53b86171b4d08c611880410892003406f80d9019a3672118d18d001b039c006809f17760af41f58ec0801b183c04f8609279e03640038149001a378c6e686170462377416e8055056e0d747238dd306fb1dec698435d9bba077c00385431b8a50a40e942dd81b2003411892f31bb2001c04f81491bc6183c30493cf1b9a185c6e7863505ba09a43078609279e1a9c35787530e86379439393c727d2001416783e10f950b766ee8de30c12182c6e982b58ef635ea118c0d9001a4bcc6ec8007013e05246f1860f0c124f3c6e68617007e0354305846d0462371c0988dcf0c6a29e494193ab1ba60d1c610423188da001c06c800d25e637641ff809f0292378c3078609279e373430b803f00c203540298159250602146e9825d1b9e18d41188887086d08c60f8806100be211c41d88550462563c1be866e826301549f59283275502c602e80610161016626c8386801b0034028803f012e05d48fc400d80a200fc04b91f9013e0ae40a4860f0c124f3c02c87490ea6182c09880d3057a0ad41ae838705ba073400688531cb2398c72f80b50c6a25a216ec0ff000e1ab43a887530c16382408f8e0d1c1e385c8a1819d03e20ffca348c630afe0b7442043878c161834b05400d800e0d7430b809701a6027c01f82b90e921d443a986090c161d0c22481cd1532214c97980b5001a380c6f883871bf5003604b874910a602d4003861700a200fc8fc80ff05720c840064387a52618d46a7400d80ba017c30481271012203c40f88392b1e08547148e81001a4a4c0b6435d813e025c15e813100a200fc8fc80ff057205243078609279e017402f8e1f1d0639b476484491c0a3c64393835d024e2024407883f107257b49e98c2705164f1a1aece050c1e18249e783211cd90cce423946885bb001c01e86090c1607c430b87d902d2353a0a4c46f1cc102c605881328263027c04b8051007e47e43a88753025e047c15e814901fe027c15c805100ba035409882dd06920d1c751966504d2056c8938ec485bb03fc73a83452cca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa548514619960626da214d72b080a259a207c41b00ea01cc18c8397008a01dc968840f12920e0487587c70ac25974873440f80ea01cc18c83970082010c0b8841b00ea01cc1cb803f008601142078977070241f414c8f3a881f010c022820f081e41f218cc07500e601c403b813d086e18e4214868124621b5c331807500e601c403b813d247222ec45088bd11be14cc00c87630f0e180420d86c32e4a4c4c30c8c83254e193c18c86b68daf261c1d989d28d6f510c4c54681886e29fc4c88a612e4a083c320c40512d518e621b8073008a01dc00f84050852163431c85610c825974895841b0cc727641d989888c83010c0228a7f12d6264420d820f20fd18e6214807500e601c403b813d0b56163421b807300ea0e640208043008a421c7eb913121fa106c18f89888c5745ec8bf8ce68bb7287496889548a831cdc92545298b3e339a28ed2d114f5140e214968a89bf103c4c8837b1375103e1c0838312ed0e8e82c90671f75007e141890280330064528401d80e6010402280771f8e43ac8818543220243ec2e7856080370e0c7e24019948a498400c801d003e0f9400d9729236e59c42d881c3142228ec1d192d10f82292c1e1895887471bacb2e807300ea1f4c21b842907320db411586391465006e522926100350ad606996292cbd00669308019003b2914478801b9352084c4e74019948a498400c92d10f82006c33189a904260f0c4a7401b8f8a028403980770f824b440388075027a007400d82b4803b007415ac9e3076a25ba00ec01d25d20f0c4a9401d8142597449687e10b92077c020803f033d006e3b8807500e601c403b813d07c25ca43e2965d25a21bfc01f8043008a1b4497c801b056a18aca2f873d003a0e643a381cd06e10ad601f80450a061e5c491892d24521f842e384f5096e12c423a857322da29642078a56803b1b4401f80450e421c8c90284b68037007cb384019a4c201cc038803f008a01d403b851d13ba084c4db972907c204f400a8561014259741d18437154200644ff82b50dae45948da84df096d006600d8019003a007c9ad92af14ba16cc5ea43a3842626dc3c58041008a01d403b868714f6510c3008a8d0eca194c8b58fd5225a40a488989150a820e8c485451dac7a49840398071007e007c022807500ee16f428e88bb125252ac29486850d0e184421b86452e5204f48b290d3236a299429992390ace281423a899e8a53498428e892929562404468807300ee16f42b0854f0a52197c81485db0c81198e4e0821313c5190601f8f4d008642140208fd500e601d43e9839721f25a2c202831f0532251a2edc03f1e9a022c0208fd50206010c8428045225a01cc038807500ee04f42e485c7028e56f43fb880d024e564c189839921f114a602180450c8a510c29486b70d7e18ac4b18405150914a62a7803f008614a421b8a771f4e195c37182790dba272c386452980ea01dc54a8a850eca14fc15a84ff1409147645385290a3a176c32f86410c8b191410989d9086e278a322c9b1086e2702320c5bd0f2a1f4a2edd16b0ece26a2294c7650cae45aa28ec51d147601d403b94430d0e10dc525451d80ea01cc0388077027a0f842a786bb0f2e24b43f085c709fe14743c183791476510c65b86870e7a1b5c4f8451d80ea01dc327865f288629dc15a89fa8a071b04364896288bf11d45c0410f8112035c08795c4888b034c38083df05960b14359824315390ad602180450dae117a09ec2b5010a111428e85992e5227c409e85030d0e510a281c01f0b32140c2408a9c8a071664281934f145104f6528803f008a4be42818a111452167c09e8a2c8a3b111415a80850086011421b89f114961b5c315945f1306147434292d1078a256228ec6d70e7a010c022945f07be0e6465b444587be0ad4042801f0b3256a4ad584450a3a14a4069848b153a510c12186732cbe0b142afc27905d914a621b8495003e1664b94967114a228445258a3b0a5228fc96894af12b20f144c14529886e292c37684f91ae6291228ec5992e5214a428e45038a062942294c43707be1664b9480d314a228a4525859d145a14a4a2182430ce6193c1628a3f05a247ca294c0d3003e010c0228443153a4b54351845f8d0a18aa222c2b5010a007c2cc9729088a110c528845f0a52034c59784750b3213ac27a8a29146628ec2ce841b0d86527c516865125aa28fa294c45f0b325ca415a80850a3b294451485038b42284222fc5992e520ad4042844514a21e1c00f84432e2228445198a3b08ee106c361845f25a225642818d1311b24c4c522450384de09cc3eb89ce88bf28ec5198a11092a01142948681147e13e4331444587be007c2cc94430df6459412196712616034cb2f9235058a09e439282ec886f1d645cd4429812a0bfc56a440584f21b74aaf42b58b325ca415a8a54870f015402987550e960dda1bec05500a21acc35482ce856b01440298599056a0f7c0ed8a130b3e07ac51842b580ae015402885990e0258a4bab40f181e20ad20c1c183061e4d4a15ac46109b214a2118c0dd2bd5057e2cc87bc82631b0ca6c405f80be4494262911c80bf132c264911a80230034008805f1c16066c70e40d5800e1044a4240b18ec635d43bf40af89ae0e1a02fc011001a017c0cb819d1c9d017e008800d00be06340ca8e4e80bf02bc008803f001a) (ReplayFast.packedGroup 6 0x13fc42d436583b20d940ee4a91953a0f7c3598a8d931208f4b2f4a858b462a4a313c6730c4d0c2e121830a880f101c2134a7f811605aa53dc26904ca0a9253bc6cf0de21f043944a6981ae556a532c03701c21fb2456c1450aaa22b4b32462b8b3e18aa4ded21b28d61d4c18789f090cb16349ab46918d261a4492e416d820e05b23fdc61d0b3a4cda3d6c61d0b3a219234bc59f0f551a5612c8b248cef0bfc19a42d981ae0b64291430b8df2593421e80d307be0b3c1428281061600d409c977c8cc31dac30e88bf0b3a1e1c29985670d261a5c3d696f3126918762ce893b27621e1430e8d3e89b3118426c961c8c3b18742ce893b276224b4330461d8c3a167449d93b10b7a1e8c30380952c0a235433b8c672462302233bc8d507660ed45a687fb158d19863d586890f2e351230ec59d12764ec449686771a8a14cc49d859d0f521eac3498567117622844a886950ec2235453287852762238430e859515fa29a45f689bd0cc129a6a21864f1a623ba4658461d8b3a4ec430e8d3894cb24ec2ce93b10f0a34fa33bd3a52de119863308c248c3b1ba453443178c020c8418b96f70c3911162cc97290889026e04d80c0847708ec33b952692c709fc05b81771f691626237852e888b16742cc8d3d25661dcc37c85a328864594121843d07be1114069965f12c613bc13c85889243147c13e8301270a1b6410f97188c7b18f48d3471f89021c7c077892109d929863c493c4884303ec92784210a59297605f972f26711dee01b803d1e8a3cec3bd8f4294b34224840863520e9295e1e7949494a71bd43944323807600e41bd82f106452946b469630949714cc4a888a9112200dc01e86c7276529161e083b716a528fe083816a947755b41908839101e1f6200cc01915fd112600c8448946700648934a2d80324a22514c0192611287600c91be942300648cd4a0580325952500c019168927fe00c8cc0918f006446349fb803249da4fcc019273927c600c937c93c70064a6f428980320a22185c0190615277600c8f1093b30064b4a451b8032146a4e9c0192e6d273e00c9696875f00641d749cb8032596a4e0c01929cd26ee00c9620936f00649414185803206124d8c0191b0115de00c857693530064975499f80324bc24ccc01925dd264600c91fe91cb0064472498b803245a24c4c0192429261e00c9200930700648fc4909803224224bdc019237916a600c91ae806b006401a408580320212052c0a5092514de2d4853692ef1804b79496fab121e6a4b5c5bd1d71086e3d1821a80c7013c031407788b201da4b4c78914a51cce01d87328a971ae42a542f98b7a0be24b3c68f1b21133627c84cc8463012411847bb8d521eea4b1c701261515e6361857892bb1b0cb7a47d9827e1f62184c6ff06112566081943a86b7112c1ad407588c601d24aac2492bd9254e2da97108ebb0f743ae494f812a35424a4c09528f1251e04a9492866b025419a433b812a0cea19bc095066d1d7e04a875e8e831d043a187450e7e0cba481c095264523463e090fe8a7f1d9429f488b812a46a223ec17b08f9221e3c4978090ef1d8cb40485599a2001a420c095296520463e28d5c8fcb53bc2e182d88fb304040934621812a1882031c0e700c5190624b8502858704fc08082c32a6d01de2df807686130c241f18281047a190416747d7891658c239ec4812c611cde34f86a309d91b5e20d91228d6f015c02880531eb213147ee46818daa0dd233fd23929463ba20acc1592a71139e27384e30d690ce604a83388cc74a8c16a4645812a473a320d7290ee238e231cc2970bad02b601b80ac8c33036462942c3900a2214161432784be056c193838e8bb70574adf458980324684392867e8a3b034c38083d92649140e06f95ba899b11dc37384cc89bf137c82b83ed209d137e1fc967c886f00ec9dd4429acba319a207c4ff09f2313a112c6dd054a0aac1008224880b006428d93388633411c7b284c5208901de0a582d5115a23ba03ad4350c3d01ce1a28db080e3132c860405f9e720a6483d4045a47e222c433404380be3e347c784c31f1501062999494807f1b94386401d8dca47f200cc01d0786256400c801d007e1e543d18073008a01d403b92d10f96010c03886df0db227fc0208687083614d43298a8d28860e5c4db838121d501c613c955e808709e4aaf92d10032007401f807500ee1b7c36c868724d2006400e803f13f24ba438e89230cae45bc53b96ad288626c2020c51d12c500fe00e803f078625aa01fc01d007e010c13c804125d253945004041803a4b4469f86bb00321b9413c807300e201d403b892b124622d48b796ad137604f4932878515220f24b3b401d881e10a43208041081e10a428184df00ea01cc1cc80190ec610dc1c1840512c616244a9840f12ce10a400c803f008a0c644ae92f90bb6168460f801d0f8e41b22c4c38300321d8c039807100ea01dc18a9681027a4b6226fc405128d10a62078041007e010c502896f04f25392207c3bf081d0c6636d803f008a0c62207c503076a49844bd4319890a162425d42958b261582020ca4b063210dc0208a7f24c21912020c2950c820a5418c841b00ea01cc1cb8043008a010426f8991041e41f2020c041008605c214ac41b00ea01cc18c8397003201c4207861908520a2c1768381007e010c022907d1e76)) (q (ReplayFast.packedGroup 6 0x3ae638b8eb89d8b1b4c90b4ec184664c4275fc007082202fc70b46918b3a1a421b6c3df06d91a4629986909d7b058c92c4eb98e361ad2756d007202218d47f4434f9ac20d3c6b24eab87020e0c59f44a18942366a63fcc7f121e1a4c49a87aa9d53014402b84ea91eb14cc8c042e788f223d2172c2e505ce021252bc76b14ad3a9e379971d09d13a9637a925e9d4714cc8cc88669d3b30ec4664e97879e198225cc6b92961120e24184b89d2757cca1285229d233e94807902d282641c21ebc6ff07ae0a0c12e82ce8907120cbb042b385660afc35a4e8d811e1f92744c5c303c937366e68f269d03166ca644d67820e54823f2c0e70fc928a60dc8a2896fb0b446b34b0396fa2c0a1ebc77107ad036e07280da8277051c09d4e7d849251720f6c6f303d91d762db875c8e0f1b0c38340ad81be02b26b9c6e31ae5272e35989ca9cf70574b254e7981f214b26c8c69f0d4a0b2226fc4df1b2139de402852282db023c0b648d791ae186a73acaed04262b5a6b3c6a90d664ab2663ccc71acd39b66a38d1b0b4233b2731d1eb23e200fa730c0e701ca406a72fd0f107ea418a72ec2e105be0212724c48d2275387e35c86bf16152bfe57f82289acf554c6654d599c9244d2612cc5907662e12488d409122203025dfcc251ace3562317c2190c5d03a606e80e91efd18965df86249bcb379470f87bc9cb707ac2ab4e319c62427272cc14702823eba724c4cb1f3139064dd833a9c730fd48724e3581b2037c7914e31868e401a717c10f1f3938ae25886db265212e424184269c4f389c86c499f8e861d4c3a8899e9c531b7c1554e27a12218d48634dd78d3e45f2388c7111bad38861a4834721c9353e60e8f0d1a9e04b21dec3bd18c536ce1fa91009b0336046d94e1f8b62155a497c92f21b1386e236852e9c331bfc8504099813203022bac5750b2d080e8d38203067101c60388f7889671a8435684b29c2f1a8435684ba95ff0cdc57f81709bd31d4c3a88de89c2b09ec4844def821a53825dfcbbf08d25b9a6f2d7330aad01f603e80790ab9310662090608d0b1a146f242a39be637ba12ec25d04050a7614e82a30d69384635086af0555251ea9989472e19383635193649c131a7c7554cc78cbe195c6634e0586f62fe2701c6df097137fe35c94b72975342e3728d0a9bfb2ad4a054dfb931213b21ebc3d7277d2ace16b8ac707022aca569cad30e1d37ce1fa83eb21b93686a5f8da107f20fc486e428d851a043a6bed72d2e1635f26f8d30308e2099a6d3c6d52d6103866d380e08ab71c0c2ad84fb294d37be82883e7208d369e0728da681c3369c07480e11e5d37ae96993f9161536ae00382a51b563a745978e5a8cd319a46934345868a43747fe834721310d161a28ff906863f9a1a2c3450692424a2a9c6a50aa537a608f8982806318340184de787d642c2620d03d0e1241ba342c3f507ee4292133c6850cfa099c6204de5a0720fcc8234de38dfa110e27784eb0912110a388c0e50e21376642786ff2e524c526ebc0db0e21375607380d91f05036e07480da9ba7013448c4dcf82fe00d26e6cfeb092e3fba6e4c4ff09f627ba6e3c0e301ae3e72389c0e70e25370e7508e9f0ead0e267a583891f3936fea9780ab01123e426dcd5a9018136d602a80849b6741041fa90ac9b5336a48a98451227136a622d844d2289369e6d380df01ce3cd26d3cf2d01c640e26d1cda31b4e038c06e8f1c9b4f3cbc06b8f669b47037c07380d91e3d368685283ef216136761f281da9b27014407580848e2703647ce4711a7ea4fc47bc411d88ce0472344c7130d121c426c8d0ad20820fbc85b411d81ea04722d1c6fb0b4536061fb83f3209d34be0a38d2e81b7036c7b34d6b8d0a335c0424d5d84ca0cea6a8c1572c75353e01480c09a5f052c09f8fe0827705040a78fac823b56a408e400b809e002a08ac115027534b636894c69a0b041c40b952096632cc45ca43a5874a33d2668cde7021e370a660c7b50f9932fe35086ad096d32de1b4861e897b1314ace84bd06b532b614b810e865302541948756993f0a84079425584aa327c12b824b2129327e12a908b049e42aa12ac24d04b2095484748c584b22312629c53312d51fee29987fa989f4594b38933300665ac261ecc9f197e219c65c4c33889a130c1614c29a29e3d4424b9132984f3dfc26290c6984b356426484c31f29308679184c51e8d307e7ab84c51fa1017e798805e8d231a449bb497792ee24d22b6c6bd116a224424d856d0e152fa604a860b0ee652425dfc6090db21ad25ddc6fb214128ce0288a3284030a7c10082208003012c16680c700021f725dcc0f508ce5702572c5c515c92e6e080952086bf1804107835e971715d40e94203840609125aacb5516112df617982f716a12d5658a859d160d2d3624086f909d92d16029805506d92cce46685c88a2f462cb8045118a2e14440424b31971616745c44b2f8532185c585440f881e4e8c63e440f881e30f427d8c36964b1a9434f96ca8feb1dac1a542f9a5621fd417c8d4c96072f741788b6496030254180914885631bcc1584aff8606088a57ec701231d2b5644488a70c361dfc103837906692a9672092b695431af427f87128a6f197c29b4a9b8a6611e420d93b72e4a2a5447085bf1126126a54ac41b25f64eda3cec79d0f3e1d1c9e1485b8d7a) (q (ReplayFast.packedGroup 6 0x39141f38e429cdf287455a4e07aa8a0674a4480070c123c646e08b2f1cdd31b670383211cdd2db6003860918da2db2719ce331ca937d6149947e955b051c0a68df484a34b740948aad133100267758007007a0034a9d957d1cca040c093880f101620e400482512ae9002600487e6890f559c6fa44379cf2121c0088efd1cd23c2c70e843710325992831cdab07ee38ea733c2690e4e5b5271dd489000e182471d4e659cce17147324e9f832a18241fb8daa9c670fdc74f4dd1801a00041fb8dd08aeb15d40ca8cbe8093001caad952f1c6500060248007007a1f743ff800127a137766e58ddb0b8a3772830d22b0b2d3b9e00384110d42183c13293789d0b001c30489f3083628da73cce79000d3936357875324362ad2705ce6f0e663a126fec007082250dc7734ac98ea60cec35786a1054e2ad655a8dfd1591121e2438e0a9573418455c8e4c9dd7001c22984551dd53bce3a4874f00aa0ae4723899e893355a424c4db79b6e3bcc5978e649c7738ec6d28b2f1ca541860a8814f1c85382e72681451c15383e026804b1c1d29463808a50a0bb01bc034852ea0b3155c33350538d9e52e2828d6bf01fa16a4b664fbb8c6a28f275cc6a70d423ae43954e139c26390c0a18e0a9c2705040a68e129d73513c3974e759cea2cda26ec4dd0a49135637986b509aa1cba710c4d51d7110d62268435267e141a015c02b004200a413f89f090ff426c71090008f3321fc3cc4fab895a149276fcd3f275a028276cc4ad29f139e622584551dbd392626d8e789adb3b646714b83998e13fc6b64b439f7631e2005c24f0015290e3b38a42819f033c7244669968619a42cd8b8280835b6c5a1804117053e4e9889321017112f625e90cc9ecf31cc2d08c54897b431c7bf90bf097a4082702c4cb27e5290e3b28c2c827704ec5214d5981ba13249f94d2f9a5e35625c1cb831d563812697c4c309923e4a521cd2f1ece05147d5477b8ef6290a822c04d211940c69c791cd05893dde26484c31eed2af65658abf0b3a2af2817c3cf0ed64aa4a5a502987be075a80bc4590aa940465a083811721156e2de855b27012e0e7558b829ffb119c73c4ffb8b6e1f4c3de4fe986f60e0c6044fb59f6a594a0c1c18903053f9e036806b07322d12569cad30b952cce61d8b329fc33f8464d84ff19d53f8627d93c09693318c1098b489a2709cc3c58d129fbb13dca464fd78b324e2a16dc2db176d3ee6069927e91af1ae446b4f2b86ee0dc4a98897a973f3cac80b8497203513be28884ee96873ee45a18381173d3f5658383bf17113ee61c18fb89fa3062414445a38ed6168a7e3c65f16152ffe5ff82131a353eee6b1821318313ee65cf837b18293ed645f893b19cd3eb61e78bca9f4f11ec23c8c36959f2bd40848ace97bf32840848bde9dcb1b3c3e387989bff081c32f8dfe906320c46a24d8385023b926becd7d1b0504560ed811503b10bee6b082fb1ac93e3e1098be097870b8cb15964f26de264a31bd7391919168e3b18c08899f0f3c5e7430b8ee60c2a15ac6e30cae133c31b822b085a0ad2185c5a306152d3e5a781091785335666a8d0e945b32c40848be0847f1bec11f864c93f7102405247b9945a0f643dc837d13f5060e516818307b248f41438f8e9f33197c9804f8f8922123c1be803493c7538c4f14a9186162a427c6d3dd29e12a361ef8279151a2e02270c4e122c53e2e37a82e32d5106163a887490ea6061454c46a98d461aa43944c1198225b326b6cd6d1a4d3e0e2a78cec87df0fbc87d4f67827634bc7dc4f6580724d7c4ac4cbf800e104465f45778aee15fa7acc54f1a892bfe57f832d04513d363a99219067501e604080790a593b162a78cb08cf73b1482983e7209105ce0818959073e202440f81728cf319ec33c80849e8b119cb734f438116023c791479f8d9e1e7a79dc50d0de656c4a824f3585fe0cda5d3cba7214e414c1fc90b29c133b5c3e7472581f61c942c446ab9c1258aa352c6a50d561cb2798c1032c0209da797cc9f054200acb214f2187ee0fac85b4f1f82da534c9f94ec587d60fd486f4e158f22122c70a8ec49207023c0458f208c5f039c07290c8859b197c48140038db218ba000c2cd00021f74401800327d914660a681411ff5144e289851923893c765178c6a9e2340bc82e4f0188ce12ea210c4210a493bfe04a94909de330341098d469dcb08fc1644ee3817603f276ccc4719be04245f74e918ec651d43bf4667a0da49847488ed91dc631ac3338ee318ba2d5c633896b8a660e0c4b54ee38cce5dac77186db0f423b5c04a96251dca0ecc1da8aba9dcb0f3430e88bf2ca60ecc94b8b769dc7199c1e696250b3a187445f92391db70ecc5b44ed99db231ac76c96bd18d650fcbb54ed990e23b64b0286070e8a50c476d4ed990e2181c3a2809528623b6276ec17b0afd3b6e6258c3918c2319c29491d7247d3b661d98b6917222ddc315c54f0c553b5e3e8879e9dab0efc1da8b568f030fd41f595650f013a46748906c946b05ec51a4ed3a9a605b2748ce910ac61f347698ed50392073c0e89071205a403c7d281e110b13b5683891590b824572769d07107d64462768ced107d20f9c8184ed1adfa0fcc8194ecf87d64452764c459257e141a45cc47b11725942748d06d0f9a41c48ac83eb0b8244648ae85bb0392073c0e884bf1d21) (ReplayFast.packedGroup 6 0x12b406885968467094400080090c12183c9e78753067649640b180488173182430793cf019a1d4c19d82332aaa02e46b48e528467182430793cf0ea60cec92d40d58ea61d0c3a880010e92065454c82510012182430793cf0d5e001446e8596819b54ac0a48049aa7a41b2004c6af0c121a8402480090556121c8314009a446012400082510e921d4435787530e86065454c8009019a121a004c6af0d420a9c353804900121cb425680f50ea60cec00082510c1654c44888ed8801300243a9833b000209443e897290721012606a860f0c121abc35082ab061a012206ac00104a21d243a886af0ea618243078743032a2a64024830d019b00148304049a4461d4c5b940098002094435386a1001201243958ac9090e384407a84ad1c360352024c7430e921d443a9944f1b860fcc75d40098d4e1a843978ec11e2e3bdc2e18e54800301240668001001209448ea80fb8e4e25cc002859524d9033600080090292094406889731c0e0332068c6a10e8603ea066c001001203441288007082225cca424009801201260cd8199031e1d3a004c0010466001490c8753019a0cd430586090d421d0c3cd956b000e104418d8009033a064c8e78e3b27564fac7398e0f1c860044003803d1c261f7440f81d1133201241fa80ff076a38b453f8dae8013000411980052432033430586090d421d0c3cd956b0b2a001c208831b04a2390c15b8a6d1ce61d4c19a955516da0654a0495410aae2ae40048521136e37741fa8f6501ba392a066c0010c1e18342ba819d032603322bac7430466000400292190ea609a49f485951e9a279c2ba8a6d8032067a2bac19528120f7c0e942338aea2874000825114da08cc6608e42975f1d4c19a948915692b2678c800708221d4c304860b26f60cec6368bae8aeb09440008a1d0aea06740c98dfc8aeb18243078ac9279e15d40cf4ac994da08cc3e986af0ea60cec9058ab484671a9c30486a10c161ca472a8f191afa08cca848e83076e54fc15b89e918c529b6304860b2a5655aca84906c936f55f471240fb800a399c3cd40d181f611b44db4001800206740cc80d10bd729b491140d1800217ac35087430f3606640ce858d04a21824305867d00ce414c911860f0c1a549456481290b76034401a4ac98c16182433e86a70d5a056c13690510b7517ae000819924460944000819d143a17ac536c6092a8a418a2f5c6af0d42067415587530c12183c18685eb289e215619a8ab48bd71a84304860b0cfa1a9c3978499998229b472283e91c7d121e3a986090c1e3a6c1134001800209442ab40018bd60002004c487000d0006911800904a2027c42a80af0ea60014773833b0b2a18241c895332a6214bc293961f097e00040ca9062800339e424c86af000249f2536c3eb07ee3a2a000c33f06b20d5c0088e71000237446e548558012001406a809f0b2a094435086a70e5a3b9c3578d9f2a325024165409f800a37a2004d22300121abc350809f032a0aac7738e9f1c75027e00480d504a2067c35386a10f9a1f4c39684ad0b6e165a004c49901aa094400384110ea6019c2ba8855066e544caaa809f20da0024732829323b5215606a82510c12182cad186af0f9a37a4a2d922b14da165a2f5c18f03361d3a2f3c5b70f991486a9d8dec84a3179c1288ac901f6052435385e90e9217443db85e30bd61a8465f8521259651bca8e858710a932fe35087430f36001c304860b1caa3c0c78c800d08aa053c8ea8e831afa551415b83c10786382a564c2510bd217ac71948559cda3c5a2f3c2510bc617a406a4251959232fc35382510bca001c30486a10c16179ca9587291e323bdc6e08855092e3322564c19d04a2179435386a10bce182430793cf0ea60ceca9587291d7a3e4a2f3c2510bca179c719425184a229162f6819901a909466e28ac9032629142c98eeb000e37ac6fe8ab91c9a0a2c96e812913320ae473982511c96369471e80e3092e374a128c593148a2b240c98dc51bfa0944726c75324320cd47264dfd8c1e1834066c15b019a49626f5c6090c1655ac8ea8f070c1e183406695309b8b2b2452286af0d420aac0c985930c1e183472680cd825200d406689989b3f1a8435782ab000e10443048dab07ee37aa564c593148a28743a98ac9066e4b7455a4ac98b26291450e819f159216f406a85d31b3e10ec7a68ab49b3f126400384110e921a9c3e587bf03820af4008950f2bbe367c7a6925a9b3f0a2c96e83131bfa3ad46cf80891b893ad678d8dfd0156367a741c3eb1d992b2635786a105561d4c564833715692b2635786a1055637a47738ac89bd31d4c304860f061a2dce19d9524948b16442c9819d032a3a0c3a986090c1e4f3c19d8a1d156a1d4c304860f279e0cec50e8007016e37a44f3955516e6291420d92989d07164c0ce8195143a1d4c304860f1d062b2455a830d1d373b9c19b4e838d5e1a8405b82a71bd2558c91186a70d5e09949f282c69993331c6644e6b9d620fcc74c4b73800e18245b9841b176936f65988b55077228ba597c0070c123c4c6de8b2f1cd5267e65f859687db3a6c75a83ed1d8d1d3e3a4874f133d0aa635786090d420aa49428b0a933f06ec0db899e8093001c01e80111c261f9c78d804907ea36ba739ce8304b2093c7394e839d6e093474143398cca1d4c19c86af143a237455a4e43ab06)))) (q (q (ReplayFast.packedGroup 6 0xaa274cbed14ae3282273cacf15b11396644838117a51356976830c8967523c24f44a7876e315a015cbdf186d0006000802a89470004710449980021352243c0011c2911c60008afe86530004194429d80020a72224c0011dfd0ace00082b2888f00044a3409b8002026a21bc00109cd10d60009432880b00044f843f9800248f2051c00101450fb60008c00870b000440343538002500a08dc00102350cb6000832c86a300041a8432f80020cba19cc0010e310c9e000884086370004253411180020442186c0010d690b96000875685571b243638af6855316847da42938b42293496b425197fe31720a9c1531a7d08ce4288506844f1bd493d402d805a00cc247890883f31bb4a5a4197a3a2339a0c2c765070a19743bf41539abe304c0848c728293325c4988c5681ff510c631408788a6021a07dcfe9202103de60884ea81e715dc92040d59e761cc2068c5bd0b0503362ef8e488193035cb7f40b98ec6290a05ac6fb1b0502be0a7851880b30d4c193404f89463d12024d1ed248a492a00cc5931a9d00460a78662801b143c38f40098f2626f2003c591080900163ac8df0800300640578557001a00040038411000a385c0cb8008800b00045088efd015e0034350874300b23c2c8368009032e1e840028049138a217c77780111c3a16fc02581452cba013a024c00100925514735405980023bf400680070d5e1824350860b0012065c6dd80591dde125c787956b1d320aacb2e829715e901660008058815f07ac0064087892e038cade929d0a11019e30b8a78801b006400640498002001c20891fb05510036024800d0aad013e0038609009e106c6c3935b1aa5013e0038457007a18243058cc719be334c6658cbb0c26195467e928c8093001c208800100ce0034304906d2a2e01243078e4f1dfa170478480af1dc2013c2a18e011d7e26844c1844901fe04a4113843680cf00040068609000e3bf4033965d083634c2033c001001a41b47628efc80930004024805980ce3c3a024c00d000244ba006c00d0033241402b80550002182c7858e7f1f763b82006c0010e8600347728058801b006400685ef0009003600080190c161834727800d0092021c96080011e121ab478580071dde114c2de86a70d423b8427483ff098602d4381872d0a0e10d444c86350ffe39fc15c80c91bbd02d60008eef09863c2c0038411096615342de86090c1635f405a8cc70836340ca628cfe816b001c1ff86091a7e10d43298d00810f00042ec8f0e80930004304860b2a5611c474c95a307f23ac200cc0050092000472780190e4e0fdc74c40198002182c30685f7003216bc22340198002393c77e814f000e115400280490b7a104435386a1001200640a991cf0626021c396847305c9021e00680010c12182cab58e9907f23ac4aa28e471cd239fc1498732803300040068e1d2b72006471b40598002182c304867d01ee3c2a024c735000900260008058800b3c3c000c00100de0014157800100120004002890500ae015403686af0ea61824350860b0c1e01240438199033602d44e282ab04460cec6d58df516522594a2693e6816b00143a880070822063c0cd808700921ab435084b70b2e179c2c04049948a0016000800500131654742400580020014035806f0ac20014004808712e60004002808709320122043c001120a015c02a860b13d228f2004c001000a00240248cc103f10126482805700aa18243058df7149228c451b8a3d0ca656046c74009aa1228c2002c5911d0a000630486a10c161d0c1288001001201240ce8199010e00143cd92192ad638ec07d8005165e001c304906d0b8636da043c7530e861d4400087490012064c54c8199033a012412880b909ca25cc0a487490d4e1edc04380b5029209a4aa2851329120be45974087810e3b0205cc009033a02e205ad51d010e349a024c00903320024024819d0bd5027e04192748093027c004800104a21a843a18e7b0f36019c024409f8012066405a8009013e17aa05ac09f0172019c05a40b98ea61d0c3a880010e9200240c98a9904a2267a05ac09f0d5e1a84155860f0c120c34305867d143a1d4c75c8854813f0674004c00104a21d2435386090d42182c3a18009013e02e40029219033616340c7879b1e9a02d4ab5955514521efc5988b2e8173027c00480b9031e287405a8665175d02d64728ef328b628a45d989b0813f002400082510ea6182430580cd000a066c04f84871b560cec6fa8b2f161616542c680b52aaa2b1c5618abf16762ada05ac0050d4e0e44b908b54813f094400480cd03361d0c00280010e921d4c304860b0c1e19f4186809f26e60cec5148185143a02d46de83ec819b1abc3a986a101720aac06884870199034635786a101720aac3a986090c1e0c34066c33b1cdd02e60cd8009801229b2043cf171caa170478140098012000412887490ea21d4c3508743032a2a6406a80b9010e1c9c256879b0b2d021e00486090c1e4f3c068955504a200040ca80d501721d4c3a187510e922a6450e80cd0676001c208831b04664dcc2ca940901e641b47218087056e39ccaa083391ca24b4c55e83f3876a2d7219cc007007a003455687dd0ffe03146f085c31bb508ce12880010012065406887530e861d443a48a990672165a068c7530e861d440008749032a2a6400482510466) (q (ReplayFast.packedGroup 6 0x181a337cf71068e3d7a332c467075a1492331c02b0bf1195632b8651191111bea2c846f0c7f11845b5442f885e196c9ec463b87c212d231bd21d07bb0f743a690688c2719cc962825b2be9183e06c80e709a118363e186988c17086c3de460987062aca2f3d605270e468a2bac4a7196a179c2778cb30886164c2538cb50aea1f1c65786e519622a0449c88b50c122da4a1f868115de5c7c655460989de32cc221857519621f1c65784a7196a164c1c188772c0a32aa2bac57509de32cc2218c1d0b2648c45b48f0d2c0a2f843cf8aef195632c4b348cae8aeb13bc65984431872307476d44a7894e110a277c57516465e52221c443196a32a42f586091966025465886070ec616342778ca71d8a16743c04609876e5b9461c44438c1230e42218cb08c1346b42f5cb690bd60f0465945eb96d232c42f58cb524c230e4221c6ff08864e347c745eb99620e0c65489f3076630e44fc8c53194d179e1e783cd17c248c461c44ef995216346538ec50a663abc64d84ef196a1d8c27344ef88862892273c59d1665129e65886990887129c2218c39196646b41e08b68894f139c2538c3889cf1f043ae821a894f3e3c37f84430f824db410d4443876e32ca1d0c6ef0ce64e621a7cb6104262d2a17dcbb10766321a0a4c6f3088503c604a968880831b3433c8728805708f401587c50d3100ae2c9802b01e200ac2c385930082305c61882a917f60524418404180560104b7285931061010617d8533005608f438185930b7a0e4402085e910620f641e78a572406410c86f90dd029e039c76440418a661dac2c385930a320d3c1ec83cf07220104872434f94ae335217dc02b0b0e164c1a78179270600ac2c98587047a35841c0834f02f20bec1e7839117420bc41d085d30bd20f640a490e321ba075c67b84c7025e40ba1d0c3810a32408c8278cf702261bb44118d05205d00ae01583a10b22129c273968509de0edc5ee44ef965a1b1c97383b70f2e35fc495892902ca224445088a70e0e18dcb2c44e7adca0f0c73a44a7894e0f045a844a7991e0f045e243a18056161c0d3cd63191e3062015c1a7005616441d084a70ec60f249de817924f24d142cc81d9281215da253c4a722ee05241e78bf8874300ac0d3859109ce1d8c1d044e78742129e3b58bed241205245fc43a182f2321434541a78b22161c01581a702f20e841e4960687432c8c3b184ef0f2e248c8b791e90dda05e40a48afb078a4e0c5bc41a799763054974876b079e248c8b791e90dda33d40a4c1790eed00ae11e85870b2209440d3814907420f2493f80d3005648242f543a18ec61b4c9a291770d16166417783a104260bcc25385150de609e417180d3246a0b2439687c90d62193c2168bc313264f642528b48894f14cc0158b3f25d235fc495892902ca224445087070b9a2fda1d0cbcd0ec61a2c6ba86d305e20e8428a86f305c6034c39687c90c9e10b45e193d918c50e863b1917700563e9c97496591256193c13c88df11224bdc31f41498bce0f2493f80d300561b1c1db8148834f16442c3823d04a2129c0d383a107925acc90885748743139c491916f24521d8c34591e90d265b641d093fe8bd70f347d641a78552069c1098bf2894f129c28a85af01a648d423a84e7124648a4b6c816503b20f242f3cc6718121dac17b868a894f00ac90484a689cf0f0c97484e68baf444488285431f95133e1e684ce8aef2d6c0eb44ef8d921b1c578423d847a105e3d18b18847b161c2c980931a3a024c2c98d41082e024c2c385910b2615dc2eb8cb307be31a41da83cd1626148413c85992502597c06987012d663b0c11b823d02ea04dc4c484ee8baf024c2d2c5931a9115de20b80930b2616442508d6d0d7a1b946058c692d5a0ed449c8937126a2c4c44888b51142481c1d982792e022e4c0b28707275e34ca20bc0930b0e164c20b817916464e0c58f83bf1741105e91881790126161c2c9859101e214cc3bb841717de295c6514417a50248e445f893b107a302a078cc35191e366a049c587012603c46af8417076e31ca20bc5870b2232e40bc92e9124645bc20b92311825105ea5a86ed0eee33ca078c0930b0e03c41db8c5c81e348c4049858701e22d0ca55892322de105c1e687f11502305220bd6ad179d03c62c3817916464e0c7ea40938b22024c20b80f11a8632bc363893125d233ac4918c6522de0f343d3830b1a6d03c620b859101e215d61db8c3881e303c48878417012635fc0b283df2d660edc62540f18b2232d404985870b22164c1bf83df26b635fc0b296b303b21f2c73685fd09ea03c46b991651a79105e91880938b261f2c0499261076e3192049c5870b264b942c8926104ae52ac491916f2d5a024c5168bc8812752ac491916f2d5a443c6bf809302ca2a041db83c92d662f2a12bc3b718d5024ea55892b116a23ac448892312521b9435d85bd009235fc2cc85fd09ea2114b0c96c30e1e105c20d82570786175c3fb88830cde18ec04945558b4a21ac3fe441391e2174cb94437f8b324d6a0fdc37f049e1fd2085c17d1b9d033e05b80ce8127228452586c708f214cc30187692c124a9c1db809303f6042c0b594c11046104c45885450a92508c0a585548a4348e445f893b0f09146628a92c28a270c2c627450f95523ce2274c5af09122a421afc2f106bd00ae29984e90552) (ReplayFast.packedGroup 6 0x4342074c07520820bac04780e900ea41047e181471006203413b88011042040c1d9816a81d3030c16283df00be020c856815b072d02b62278010810701d4041409982824fda03dc8210b76158c0b6407780aa0b1203ac1551fea01dc86b81b12042041c03a90d12cca206440281bb1efe148c056407580ee435c0d881bd0376017c0b081ab00ea03e40ac407580ee435c0d881bb0356017c03a8057140901d603b90d70376433407481551fea06c47bf8061218e12f403d844d058601d203bc1551fea017c03b90d102c202647bf805101da28cc5008085219a431c23490bf2bfe21a440e88ef288d0266061813300ee434404c81ab88da11a423184bc8133017c502813302aa3fd4810810700ee43440308057218e132c0d5881901324c7c85641ab900a2214ad9959d06b63ce4866809b217d04ce26b81ad1efe04cc86680e900ee43440b081551fea017c0308c33218e467c5004133835e06b403b90d102c2017c07c846d02b101de09990210316079c03b413382aa3fd40839665102a3c6c410835d1e72022c099816b03723dfc1da8a6880ef06bc0d681551fea017c0308fc300ee433407c81ab02b336d416240f5a1aa12bc0ce969080bf017c07a808381064102099d0b702aa3fd4045868a81eb017c0aa8ff521aa06647e180c5863a2532056c35d1e7102660aa8ff5028604ca041c1df06f2360203dd0c7184e130c0dd90d680bf01fc03d8083215a25ec132826d212241ec86c81f1083e410402f80ad0132031486380f5092a435425790bf125e0ffc20e833310f903d6866826d015a099483d807b010601fc4bd909121aa091c0ca902101ea051c0ce8fc281eb039c01d804d0fce1f7441a87ff2b3a3dfca04819d051655b47e140c5a15a09b402f80ad04ca41ec01d807b010601fc4bd9091009a107c8208099219a039c12380c500c257642e2931f21a103160308141029e031204cd0ad04da017c0418061013253e47529454813342b402f809b0106018420f90410132515c86a40d58322408204cc4bf04ca09b485f80ad20f600ec03d808300fe25ec848804d21b2091c03092db0de60ba404c80f5281240847bf93f3100621cc3f5959b0282053c86380c59fea0564868409b80c22ee4a7f86f3013502b686c806108b6115c22890cd217e431c5dc94ff0806035202fd0ad083e4104132907b007601ec041807f12f64244026826d21b23ce402f822d018a435c0e781c903a23fd48108f7f015a116c22b8451219a12dc85f40ad81be091c03d808300c21f74aed80ad0ffe433424a95b3097e149a062d0ad083e410479c80df04ca41ec01d807b010601fc4bd9091009a09b486c8247018a43440309366845b41040a081471fea3f0c1ac8dee818b053c22e84f280bf42dc20f90411e72037c132907b007601ec041807f12f642440f8804d04da4364123806100be3fd40a08349045a20fc42387dd1036117422b8db121a242fc03ac5db1f85017e123807b010601fc4bd826d04ca41ec84881f10076107c8208f39216e03147bf81bf204201d40a7814721a23f0c086805f0fee210c116833f0c3d017e79c805f2ab901d6123807b010601fc4bd826d04ca41ec84881f10076107c82090b7018a3dfc0df9021039a435c06f90d900c201d441587f703ca140c2e085c3092a434486680d321e901d602688430fd65114116822f08ba431c19f863100ea4342062c0df2122013486c8089018a200c421822d045e0cfc1a486311c4e3fd403a90d1029e5a7a20fc1551fea099483d807b010601fc4bd9091083e3f0c51d805f06bb066c86a41ab88da119cb484155836a06cc7bf841f1f86055485b81ab036e408486b8103011e07a41cf816b10462094406880512b242b41ae84c909964334863846112f60b1220fc19921a90ff62678b4280c3435403081eb208103d606f80d91e7250247bf406180c23fd407a81cb1e4103d60ef80611fea014c7bf80f520420ff420f90cd0ba2178c0ec802b06b2360220fc19d1e7201847fa91cf011e107c2e790d70fca13240a680c9084242b220fc4f51e72077c0308ff500a616f4868823d029e2b94398816f083e017a1fecf7f01ea408406c85910b7a3f0c0a381e5104e1ffc9f983fd219a132461390d72b86173cb4843fd897e17442f190d72d22132c25540f580c203d47fa42dd828e3a32030c1eb21aa1ad486685e321a241040a085bd0b22143c7e1810117362534409882703ca31ecb48806101be3dfc23395c3084622b479c8051218e0ff41c1802b047a0b748568f2106ae026c38a8e268a1f064c0ce850f20411ad635a81eb2082039c86a85bd2b72064c81046b583d6410407381410b7a1ac67e181012b6d135e0c58fc2896f431c26b933289574ccc86344218656017a019c0332c5d107e24a8497281e42fa1c4c2c1212103d60e08f20813712ac23396e71d4203d4255846706a6026c366964683df371c1c48dc71b7d05fe2e290f682fb170c2e090ee800f001c085c17928d5001e003830f02fa4c62003c9cb245a1b7c3c98007056645d2003c0bf04fa506c00389cb245a1b7c3c9817f006a4a941c282b3083e41a425b87470841001e4e591df04fa23749168263017e001c2c881ef1bae069420f810a8d5f499c5a846ad8d9e1f049ca46a780de589a350c0431eaa150c7cf468b873e28fa303ccc10f6a))) (q (ReplayFast.packedGroup 6 0x56606983e50b7249448748de282ab0554381810d0b722bcc3b787610e7e0f948db86fd02b218dc0b6816117b22f3c566878902b505b6069938f04f21b749ab82df059e469c12282ad005e06541b241618b720554579876f0ec20f948db86fd18121e2c568815b8d7e03e4602415582aa46dc60585b90f7a46dc3e08c0682b3163451a41558c6e46dc1db8bcc82671e8c5f3411d812a26ec172411980a2015c7548d2520b9045e37e83e5232104362dc87a317ce1ef207cc2b511d2240406980f90ad209bc92440f98c061b8c32b82b511ce23a41c9890108ea18b2000c6d30f22000424340f5891605ec2da890881db02b48c480ad18d103a62da934e815b0f0405640e58dce11dc27c84d081bf1b1c376859f25d224ac44888972326035608792e0818b5354a6b40b3a9aa2f1a056c3b716ad026e36982e32c9e07fc1534099a0aa063479f40838b164a5a03ac53308f24cc2039c59d117a24e42a0856680cb365c9a54063847a17da030c8bd127223ea01cc78d0d9e1012005c00b1ed200e40cd8fa48073002c7b480c51e46026c7c280571f2a01547b880531ebe01ac0128f5700c23dac01c80631f9e58bc8d18fa90c6a245cbb4898d07822a5a031c02700de109c7ab80531ebe0c4c3ec880f119201547b880611ed6026c7c28325027e002c7b480571f2a01b408b8611270a188c7d4824f0c6a1144532866d00221c0cb914061853228ea01ccf9100163da403785431f4a0abc7d0400b80ae3e5402a8f7100a63d7c012806d03be050400580391ed608847e7828b0c2201847918e35272e3d5c0d480631f220ffc039824f049601947d48011092a125c7ce80750e4a178c7d0407380ae3e547c8844b0516014c7af814100d601bc08b8919092e150c7ce94391f41018e02b8f9500aa3dc408b86231f52093c2288919092a1a9a030c00b00723dac036802504420a841fb80108073002c0298f5f0282015c7ca80551ee201ac036803b049200e47c88073272e3d5c51d80610516203c08e80631f3901ce02a8f710016014c7af8f23053228ec041403980aa3dc4124803b00a63d7c0a080571f2a045c22580391e4638d414c87e714763c6c7ab8fa52aba064c7b0403980723d5c0059396807301547b882490076014c7af814100ae3e54035806900da01bc51d80610516203c6dc806300723e72005c0551ee2014c7af806b00d201b403780ad1eae002c71a80e50e2600440398f6b14760a2c01c8db880e7008464f8039895a3e92005c31300a63d7c0568f570fb2203c43d87f9101600e40a0809b1f0a015c7ca80551ee201ac034802700da01bc08b800b1f5202cc7b5832501321f9ca168f9107fe03543089385083a01cc24a8f9d1b72125c79140d580aa3dc41258011004a01b411193cf05163c8cb2081ee8133015c7ca802708960262059c31300a63d7c0568f570fb2203c41c80390282015c7ca80551ee201ac0368117049207c48f0821500c61fb479186111f3a112cb118f90815b0c4c0298f5f0282026c7c280571f2a01547b8802700de0cac7b580d5015a3c8c14c91e10e6620dc22587f71f22574c05940d59c6a02b60ce8fa4813701540298f5f0cde026c0568b991ead02b605680c583323e92056c3f51ed1026e04d831d1ead026e1899396813350b47c84083a72e3d5a03ac2491ed6150c7c88fa50952503a039c5431f423e940b185e32c95018619087d880bf0cdc79a874d266a080a02cc645033d00460308075208201647bf805f21a201cc79c80df013243340419021038e435486b85c10136136425490bf08aa004204dc05f21a201647bf80832042071c86b8075208217040398f3901be018405690c6810701647bf8075208201cc79c805f21a2020c7fa8aa90b8203a204cc05f21a2116403a90410b8a01cc79c80df00c20042039c05f21a201d482080831fea050404c8813104e01cc02c8f7f018a502404c8819110a03ac030809b09b242fc863835b097e43547c68faa818b017c07a409981063fd403a904111de359c06a8fc280e7433407395e280bf01d482080591efe01cc02f90cd0b8603a202fc0591efe017c519815d02c642b47e18083018a3fd2039c0831fea01647bf805f01324334519815d02c63f0c85680ed00e636c485b8347071103b60418ff51f8604048568815101650ea04cc0752082020c7fa814101ce1ac403a904100b23dfc04c80e9a1ae0744790409980b23dfc03a9041013240840e28f208133057403a904101063fd40a0806101323ce40b784970bb642fa04cc0831fea01647bf80752082017c0758d93140211a486390bf2bfe13c46b3408380b23dfc03a81cb01d1016603a904100b2408407681c11fea05040e490d70132018486a81951e7202243f290cd08da4c7c04140ed80ea03a679090408133016481080752082026486b81c91e41026603a904121a2053c2e08059204243540ca82d91e7101ee0a080d9067e0f8c04c95cd102a12fc03d408380ea360202cc07520820bac401881700b2359c7fa405981d201d482082eb0ffe209c75080ed01f2073c86b8083215a016408690d1029e04ca086c10d0e82046465b82e48267170463d40f981da03a403a84df021a3542076c0e900ea41041758803101a3f0c0a38277062603b4a3384de81db01d48208fc3028e186403081cf21ae0b742e090cd2b42) (q (ReplayFast.packedGroup 6 0x7c602b80550e623a1c35482b2830b43cc26290ec82b3288c1e18f8b12ad02be05781850f2a1f34524815903e21ed43c787b10406093c0bc8cd700aa0144029970707ae0b12127cb45135601540298381068a284c12783cb13a1080e035806d072e0e641c3844883e316e40ac41c5877a25920c2ca49149e02bc0ac805700a2061436787c1038a07c47f383750b1a16ec1be96cc83e31f04035806f0ac241b4367805700aa008c012802700a201b41cb82c524fe0df40ff87232d9a16ec0bd858d0afe0dd43a2812d044207c4af785531f8a15d43158eaa83ff015402886f5059d07c664789c6838b02bc0ac818520da1f043678023004e01bc0f8975b06ea108c2c6853d0b76071402b8055004a01440368a5105c60f6a0e2c05100ae5b3423a86cf06ea16343c6859903fe0714090854f11ea29aca6e89ac83ff02541a8867683e306140ac802300d604b40e2c06900aa008402886f5037a07240d1819f0b2a5bac060418582b206142db821a830b02bc3e8401b884e006a06dc52b10cd02be1018265015e34fc3e38aa6815f05642d7820304ca036c0c281590ba6009403680af06f20e0452787c7287e1a044dc82230ced036e51187c7143d02be0ff81590b3200549328937114e1da43bf81ff02b2080c13281f10bc217642de806b00ae0154023806d0c9e197432d80af072e0cfc06d81c51e2209b40a287ed103204d20e2c0472bb205040a781c481b707fc0ac8599002a499449e87e31272225c37485e100aa014406d80e701b2134c31a8f6e81b7014406d8da3067e0c4c02b83fb079209b45cc8f5303225192136c0530d6e3f7a057c057008e01440298319015e3754aec41f1928a1f1c4a1418584ca080c0ac81ff002a16649328937114e24e444b86e90ed217842e985bd00d6015c023805100da09b44a28a23132a0e640c283832e2e07c48b883190cb60514aec85ab0c1e11ec533426d8f8e263c1c1931b2c0a29f2132c20302b207fc00a859924ca24dc45387691492195c1329717130909962e98a4f0e0601a402a805100da50fc1ba82ed1b2108b62d38a41145634548f689f2840705640ff801504061664b7192648407166493289350fbe28ac1e1895b26b24ba44f941ff82b207fc10180150b32015c02a8a3d035653ac32785af1442269c41e93d52cb1080e0ff81590406335c52a81590ba6015c02a826504da288455386f9045a1922136c02300420094013826d0b5e2f52136c7630ba6166402b8051271624dc453826d169a288cbad8981055e5c5a136c599271624e445a85d304da288c4f786bd04de0abe32f9605143109be02a8051007e007416891b112ad09b62cc938b127222d402b805500a21be432484ed0c9e15d435e8b7d007d099666b92328407174c2cc805700a2286c5478a930b5a1cdc54f8763271624dc453820324662a5a101c20306ea5c5c4c641ff83fe28f2101c7c7151e197cb028a7883ff05642cc805700aa335c0ff82650c9e080c3e381ab0dde19cc326874d04da1d8400a86ed19ce3a4449b8383070226cc4bc86c115a909b655889c30dda0e04748420382b2174c1328cd700da01bc10187ca849f015c028824e84cb015c02a9648849f436c2628f8083ff174c02b805503fe2a9c3e3822d0c96192439f869f26ae0dd44b68249877e2e42116c06d00de080eb02868683ff335c555859900ae01543ca87cb035653ac4df8673107a51ec54141f180d6015c028805300da0c4c1c183991ff23fdc2628f5a838b015c028805320123d74262900482b30564b99805100ae13ac509815903e228ac0bd81c483e307c42cd8a30838b0f94a71415994aa080c0e281ff149e08b402b805114aa4824277859102b107fe116805700a209242de8159049e07fc535424f804e01bc2c58423049e167c52a424f80de01ac2de855900ae014402986a10332064c0ea4249a0da28ac117c05100a607ac48e422d80a2015c10ac4eb142507160e28215045a1f0452a422d80a2015c2758a130fa241b411681f180d601bc02b80510ac207c2116c06b00d201b40378d6b045e290452484fb0cae08b2117ccd7147908b602b8051226e132c7cd4215838a080e028805709d6284c83681ff80ae01ac037856100a2167c0f8cf9f03df597452441c580d601bc2ae81c483bb045486241c58b264aaa0d5c05700aa1bbcb26418d831a34ac0d58d4922aa16342ca8d1f0aea479491c8d35117648a446681ab1a921d6436a85c91a8e0fd48c341ab8f2a583c8ad418d831a352452a81ab18d60ebc1e083c31a3e2e5458a88c70a3e24842ba81650a2e34d20d5c551031b164c0f580150bf105be37396c882b334bc6b84149834a56640d441159efa131486540818f1e0e14032c081246e019204fc38106f62e42032c10d00ca020604085b915e61ef4306876f0f82027c93681588103055408a85b9021a18dc0b791b70dfa2bcc1f287bd01a61d843b7808103be05241c093e282930f2c17b83fb10de21b442e8861069a0d2c097822b03ba0b3c0b29340822b18dc56e83c3031902060698115010201fc0a487272629063631b8c6882df05bc31b8155035606340d5816f0c6e0ed463441ab878618dc1db8adc831b2bac1098b3482df05bc3e08a2482df16e43de810d05a21f0c04fc5b907ca034c6ec809f24a10586a2683b50851056e29785890c7d) (ReplayFast.packedGroup 6 0x1c040a1859907924e7c0a840f781ee27ba0f8c13d008e2904887809113e90126010813d008e290402a8051058a46c41e481f10d76484c02441f1815e008413c805500a2593c34f81f100ae29445038091144507c6012806d12de0a9a0e2c5951c5504f6057804700ae0144520813d038a2efc0c1806900aa01b40f8858b26b20bb400882c51bee0b5c0de900312c107c60578047148204f40e284bf030627dc6e4914f0b1a13bc50341c580ae01440e287d713dd07169ac81f4827b060c05780471482015c0288495004202443eb80f78d7a1b94035806900ae0154036806f142e13fc84f913901ee0b4438788fd22de5ab44d3813d22ca499450d40f78dca015402891b1058a286c1e487a70c6a51b2048c49500420a2c057804714821af4028800b00ae2efc07b847709f2166477a8091038a15f2048c6e50f0e23fc47e839322de02440fb96ad0f0a499411a83cd10861fba0e2c0af00ae01445df805505a20b140de83f720bd061632c9082804302bc0238a4100a2002c034805700aa008403682ed0182004416b8a5112ae043c0f84183815e011c0338a4100d2015c02a805100da07140c1818505da080c00882d70aea29444ab9209045e257a0c2c0af008e019c0e28a41030608540c2422f8b5608ba10ac587042a015c0288a0f14d64d6c2cc84eb177e289a10ac58700ae015410a80492c92193c38e8a48842b161c3b483b7042a2c8c4ea42158d7624c49a2805700a2166427589cd03d60f64b6b404980ae01444fe8a5b009248242cc84eb1435060e520824d042a164c2c38ab1140e299c12782d10305093e02b805500a246c45288a9714461da41494215849a2904028800b00ae015410a8f0d140e1af40c182d1236229441628a9714460f243d384f9127244e445a82652ecd060e372805700a2060c5118bbf0afa166447e916f296a49944e19165152d060e75481830286166453383c90a41093652080690042009c036806f05da030400882d70aea25c42c99329084a30a2116ca2304473a4c0f8421584063c34558420380d201b4176897505ae00420fac06900ae014403682ed00220b5c39e895683e3015c0288c211e9507162c880af030b07ac61185fe8307169c75441598b2a15d20a1c05700a20df4b184067815e019c3de85b91425019e057804700ce015c028800b07ca0562033c3c90f1e01a402a805100da0b141be8b250dfe157c1864047808e019c0ff805700a21accb668a1281bb0f344f24067808e2c941be83f9015e0144005805702b2060c25f806713ca03741e681428307011c057805700a2002c0ac80f700d601b40c192c7072e06141a189aa83070144005805702b22efc25f818303d616aca328179038a27544f68c23241236344e441c5879a29520c1c5bb164a060c52a8187879a27420acd10d098a4422023c0af008e015c0288599177e085206ecaa7258e03744e141439562019c51340f780a2002c02b8055213a131484f4047808e0f9452a40dd80a2002c035805700da0cfc1cb83810309011e05780470e060f247548d1500a2015c07b864f2d9a122c06e814282a3298c50191ed24ca1ea43b08a848287050c5538a6326b6280a0a1d3b10ec624dc49a88a7240e1df40a1822d2cb9050e503923914cd0376028805701ee1bcc39b805500da01bc8d186832cf61932023c3c9015e011c0338a21276224d4903879f0b2a16344f792391429019e05786cf272a468c0378027084e008c035812d00a2002c02b8067098a307c88f8543227a0a548a0406781ba009c03784271f9e44a4033908281bb0144005806b00ae01b40d5839502860612033c05722720144005805500da01bc341915304ca019a023c0af00a2002c1e4805500a601b40378159244e24e449b88eb114e05440fa81f1008e2a1c06e84c52016427c1a389c303561a0c1278a9681bb015c02a80531c621a744e181ab152d011e3b188df015e014400583c900ae0154029806d00de080c06e864f0d061df40d58143098a116484e8e31049a24fc023414380aa014c8058d79213d037602b805500a636a4a758a3914f21a54023900b213e0d1c4da8c7107a60712023c0510016015c02a804700a603742629007213a38c40a18186840723ac3c380af00a2002c02b8055008e014c036806f0c6210bc98386831d5a050c12789410406099489c80dd098223143f488031076088c05780510016015c02a909d0e6200941458e7d14b24f3c2918f468447015c02a802500da4f341118b0b2ee20a3c52c4265898a18d484f420384064f62127c6530d3a080e262915283e307c455341f58792489c49a87df126e229c3768051001601ac02b806d030a07d45538203152606ac1cb420380d601b403786310d061cc4b7683b707aa27820fac06b00ae01543b181f51d22193c39894eb2dda0edc101931b07aa276a101d34d14f107d602b8055150e1dfc98d864f29d62a5a0a8ca4f015e52a40a88a9304060de41c083c3070626d44b281f51319080e36686ed1d22193c529415182a207c60578f8b078625b20a8c6cd0792489c49a87df126e229c49c88eb015e05443768e910c9e07c20a8c0af260e0f2421787690d9a52a430880510016014c0f8864f27b21df447b84c5086205448059717068e080c84195cb2252093c43c92e90839093e409883f28a5080eac7942712a9))))) (q (q (q (ReplayFast.packedGroup 6 0x16dc3a2857a83df07fc0fa81f10b2a16f40f78533040648e41104203840607fc0fa81f10b2a22fc1118cdd042a1872111c5bd1dbe4792101c20303fd08862b3845f187908561e483cd24f2310a101c5bd1a7e1f44b5791a3176225ac6c241ff8b7a07bc68c41f787920f3493c8c7283eb16f40f785bd17ea350a0f8c5bd167907be2c68b3c838b5d6c05f91cb04f20c24a0d41ab822204b20c7cac50bfd062e23c84ff0ad9061e1ef81eb0a2a16bcb59923502ea04f20c1c27900d105feb428006826b050495c813482fb13d48b78fd70be905462e985e90bda1794031411d8f8223c2005c00b02390006005800081eb002c07a40638016018a0a1c00b0cc5001e00580068073002c01c413d801613a2020c00b00810466005823c8057002c015402d801600b2084c00b1bf504060058fd081ef002c54640f3801619e206ec00b01e5035e0058e5c819b002c72040c780161442004c00b001102660058d088113002c502408580160a4203bc00b13fd01d6005828880df002c4ee406d80162762035c00b0a3501a600589d280cf002c4e740578016270202ac00b1321014e00588e480a3002c4c540498016262201ac00b130d009e00591c4804b002c01a402380160212010c17d02fe43c200dce9d0b8d002e01280670092008403380250036293c005805100a616642ef85ab03a616bc51583c914261bb4b74401b804a019c010801b00a2014c2f985dd03a9006e037806b0aba29242c98023004e01b460e9329025a006c4c2404983d6014402981d4804b41b40058057009201d42ca858d00d20084037852700aa00941e8810919621eb453140258016015c02480750b2a1634034802100de149c02a83cf004a275c4e487ad13a90096024802100ea165482e86cf004e01bc211805700ce01a4012806d00ee4e54180851f01e246cc9bc40778016012401080750b2a01bc83680570b1a01a42938055079e027c03b8c53145501de5c8866114c5015602a89af134a26b43d683cd0a3a268a03ac0570092019c03a807712f202244d18b17077e252a044c075076625e203bc00b00921e8c0448109076a01dc4b640898112012403a809907b225f204cc05700da01ac0248075071e008c096802700de0decb028427164d0226033804900ae0224036806b00ea0e3c8c28099018e25f41bd90e0818f0264005804900ea0424057c3b3172102660248067230a01d402b89790766268a044c00b07920f3c1e691851345015e01080c70092002c918805714de318c1e680cd00ea5d6c2c689fd0f5a296a02bc0490016008427a86e90ed2033403a858d20da07bc02b91970f49015e2ce8a2a8093019c005802109ea0144029809914e202bc0638a970dd21da402480571446167c3d2893b0fc20f7c0e981df0b95015e00580210a1a281c02b805500a24b244a9808913ca037453382e712e10126057802100d201bc29683df0e020122063c06900ae0154037964d0356031a057c09900161e8c4e183cf154e02bc08483d913c9031e37c852c8133026406380cd80da01ac1cc805500a60db2063c3b700ce002c010805100a603341e483cf03a6538c4d18283018d0336036806b01320e6400587a30f9a015c02a83c1172225e43b1809f26a235d484b90ed0efe263c327863529d6263203dc07b2019026604c8a4f076e2742063c05500a201bc16781ff019902be035805500a601b43e6839710fd0266033938280eb01d40104091926e229c759408984f20b8c37a92ac80ef0084012806d26ae3c3436e95891c121c9c38b9441214101d6486975b06ea1c6c82e40678042019c03a85d10bba07240bc89d100160f3488c40759462019c2cc800b00ea20f4932817b02ca1e8c01084f500ae01542dd84db03de171c467920700ee1a4c2b58a5b2c9a26b203bc7a50ec6292203ac0670b32008427a893b0fc207bc2e3406780ce077c0c5818f00ea06bc02b805100a602647e491171ffe441c7c3808901ae040409f84cb2822031a03ac00b02f2061a033c17913a25b5c1e4817b02ca002c03a80670b2641b43fd8a2a80eb019c1d983b5130a50fc4ad4067876e293a005c00b002a019c005802100ea2a7c3e8805700aa1c84a75407580ce2aac53a800b0042015402887cd0fa21c9c38b87212c9e0094013806d00de25d403a8a8b23c64c0c110975b084501d63b2865306625204507975b1339019e005802100a2014c03385dd0be63672033c067004201a4037852d02321bf43da804880cf008439383e500a201da005c00b0d322952024c05500a201b416282cf04f25b5200dc3990035011e361807480172954034802100de289429380470b163b64035906d0ac228ac034802100de149c24a8051001613d40f78e812cc63d3a023cdf703de4562010c06714aa02bc0238a4100ae014409e80210e7a012404880f7076e2c8c4e640f7804202bc0238a41027a012404880bf00a21254111800a81231aec034806d05da07d400882d71262257a024c05100ae008439e813d030602bc02380671482012405f81f50b762efa024c05100ae008439e8495015e002c03781c5045900860c180af008e2904010804902a2050c07b80910ae9050e75481430b320f243c28939116a15d435e82d10dca015c02a870f007e193cb248a4f23462e0a0a8c021027a060c057804714821aec0f880f71d52) (ReplayFast.packedGroup 6 0xc40218d56806300243818b3d0b1a35342ca8cbd1416358a013c089054500162b180090e06001401391a30436010a013c1f70b7a002438180270062056459e403183ee0014013804f001248bc3c68031070a314410981c517ed00c6004922f00623272027c6ff214211d400281f70b7a5974299856300121c0c32f804f07061e0c48a92070ace1664305404f800a07dc2de965d001248bc013807f0e0600c45b3804f22421d946ff404f84f22d9c5bf80bf2242506c3b7823f067a483c1014027800a07dc03f8009004e282c69a402783ee001400484ff006248bc013403187ca1bfc57991b709fa16e439f816c804f33a47c18046800b045c69880050c9e09e40fb856300121c0c3c687592396468c02193030dfe1044ae190a10c4a2dac23a96e7009e54c42ba86bd09fe126c44888d303fe056c3424005822e001401391cb0ae9009e5c883b31911001608b81f70012125423c86bd09fe089405d88ff120e22343f0849f093602a42088d310dba4e4417082df03ee16f42b1878d0eb2010c10c93030dfe1c9485080050ede19d406b81e7022201240138055014a27ec8b28030804f067c01383e505450446088811b033d00162de93030e4a010c37f91a30eb2158c00487030dba53a413380052a62056c0ffc1df0b960f942cc859b19da5ca40b6415b8b7a0a8ca8c83e1057a397c01084eb0cd102ee0fb800909fe125408b82790b7a1c0c36e8aa110b60b449c880bb1a625814021819b1a7218ec0ad83910d09045e0fb807f00121b743c686b903fe08941038a9b00121ae43c686dd00fe07dc0ff8225040e186c444890113d6184411a974519c2045c6504235801227ac19e85bd0e061b743c682d12c8a1c3434486e10dc613d42f5859526960e1424184b10e7e341c2358646844b09e400486dd11ba0ab415380a905a215d423c84ff09662a820ffc6b9172209e41128207055a07fc054847909fe127c44788a1045b0c8464142258ca2193c35c86110b7a1c0c54d81ff067a080c6639745070a0b44683886719b205ba101d44311820e44b6d85570b061f4487d41ff972209e446e83b3188907de03f906d03df164c00a8f0c8353164c3e18f0c8323062c45e4153916a224435e849f02a61c3a0b1c36f115d054e05482d1272101fe03f8c6700fe02ba07bcc3f07662dba03fc0f70766002436e807f0f46010c63040f78dba002403f87a300862e3203fc07f16ae0f3413c939a80ff197c35c87630dca0e0c13c948328e652c2021c0090e06179a004c0430012080c0ba81a703de164ca1f8f0d002a07fc9ab8745268601fc5c783b301ee3d9a03fcd3f069e0ecc63240438012069c0f78d3f0b2650fcb028f0d002a07fc9ab874526861d8c3c387c30086054c1a7853307662f5c64383cf12ee2352021c2030012069c0f78593287e5814786801503fe4d5c3a2934303d601fc0e181c1026e06fc8e7970f0aea34fc3b181630a9a17bc15d855d08d20bec275841b23ca010c679416383d65c3c03191570bae08b40fb407f840607fc0f785931e1a0054b029357287e00240d3807f0176064405f8d3f0e8a4d0c3b187470e7e07ac2c9822506e23cac0b19531085615d40d4822d87520fac1d142259a7e1d149a183c90ec615d41d481a9973a0ecc639407f840605d40f7859326ae1d1c3a2873f2c0a50fc0f5878d03520cbc096837106e601fc15b8224840700240d381ef0b2650fc786801503fe4d5c0f596a30346473c10181eb0b26068c3a293430e8e1cfc3e18575045a0f7c1b8837704be5632116cd3f0ec60e440a9834f07520e0c82542038e8a4d0c69f81eb0b3207540eb80d31ece0f7c1d9834e83ff580c0f7c00920d9069e431906c831b3e5c0648f48823f3cd40ce843a8043008482490470b7e413204dc685174e1714768400983de07fc11680090136063408f86af2eb65a145a18b2d1a8e5cec2de965d0a66106c9878c0c823f026c0ff818d034e36245cb8ce128e2047a0d3c1ff191e30320c6c09b03fe1b743c687590406129435781a716460632101c7590dde189c85082e3009e4dba0c6c313160614cc3c4811f191e02e46168603074d047e1d98c968137088404d40db8716087433b409b83fe16f42ab80d105f216ec0c640398ec602449d84009807216f40f78557045a1b7404d80db023e080c0048215a54a15d2004c62b18ba0024672420383de16f42ab80390dba08b404d80db1a36047e2ce91550b2a15d43d6923907d64bfa06dc5bd2cba10a468d8779001214cc2208a571f05026e0f785bd045a07fc1e6811f05f2026c7c1965d244e036c68d409b845a07bc0ff85bd023e0be401c855701365c242ba409b879a16f42ab911107be026a08fc1ef045a08542ba822101370f343d68bfe807307bc1168038801305e413e8008807307fc2de85bb044207fc2de85bb0de6166436e878d0b4609e459190a105c610ec06984990946080c23a967328821cb493f809b0f52098412286210ce618f430381cf039200e4a768935033a0c1408f92070a62159c128422f8b7a10a2116c1ef03fe16f4432858d02f61d1482c857b037606f493f42238b1a4fea110c27905c60f7c069927c842b165494b420387923ee20ffc3e525c507be2de81ef2e2634fcb2e855703ea5abc9d092b50e7e249c292914b081e0ecc2ad41f5843607c6432858d02f6)) (q (ReplayFast.packedGroup 6 0x1457b930111b2237c48d8ce10c021e241e3891f088a2fc202dc03719c614cc9a6947d125222844538547063e1e0c6704037acba338200bc53300be18043c4847908361b0cbbb867f1dd24bf409888d911c211642df922911565c0464180a30116048c01b8a73002e22cc16a403780be3ba447088ab1906048cbbb88d924525c04045841b0a66028c33f92fd08f204c42df84f508b215342cc80e3006e1b0c300878900b601cc1e2807f155e005c95e882500c501fe00a932a80e73ba447088ab1906048cbbb88d924525c040458533014619fc97e8479026216fc22c80e3006e556c3fb87f30fd6207c55181a7155e0eec0b5405b80be3ba447088ab1906048cbbb88d924525c04045841b0a6619fc97e8479026216fc22c80e3006e1b0c300878900b6005c41280732ab61fdc3fe88750a0e131c261816b11e6100413a87da80e71e24300853308f2106c36197770cfe017c0988ee911b2238497e84590b7e22ac91497010116320c091805b002e209407180630b7e11641194063a4525c0423c878900fd005e0718037113e1fe428380ab098e130c479840104e2005a02fc6110c021e245ba899b132e11e420d86c30a6601cc2de809b0b32017cbbb8ee925fa04c407188d911c2153422c84f5245222acb808c830146022c08182771012203c40f889f0ff21fb405582470516082c11480630a0e01fe263816b04e623ca031c28b048e1c0c16980632e4641e4a4c907680bf2dd4039807f12561b0c974805f178d01fe361841b08f2237c44893b709364ecc12980e308b602ec0468967285e01fa05dc41b0d8622449d984790936038c46f93b7013616f44cb899b0c02298444384c70a0e4af444d8f1b0146228c91496d90532556a051c5330836320c0a5854481371b0c20d8479132e266c30092390cfe4794b9288bd117622fc327825308ba2244450892d09364ecc64184f501c6052c3f3883500fe298444386e11782026c9a68bc681370054367872880ff07cc4b3821080e701cc5ba856316624792039d65d1721017e20d84790b2600540f5805f0b3248e48f288bd0a9a2244bc785fe80bf17e42fd854d09ea011a02ac6e508f2062c039404980fe31a402f80490f82319427f8c6700921f0463286bd01465ca402a83e5109e318c37186570e1624044538bcd0702026a052c7c10435009e0138064814701fc634804901461f0463240a398ce1c0c02480550fa6028c2d9870300aa12542928de500be13fc2c6822f228d028e381821b0091026eb2e878280ff015462f807f0b6e026a03fc07f0137319c9748929114e5ca4b678bcc80ff0dfc62e405fa0da0156b99804880a717542e7802a809f194c32b8c868093013c0248c6918ce317c8d18c61141631943cf90530b1a1cfc4688c5c809f01246348c6711e22f343b38b0d18ba14cc3c48c1d19f200145ab8c6106be2b72024c69918ce23c45e68c5f11da4ba2021c76b0f0e1a441a08c52805309ecb8a4009af0e1512002c0270dba00141ba8593272a18a400440278dba00141ba80270e9a00a410e94870676067453d4029800a1b7401480270ee2013cb4383750b2641b4004975b0aea13fc2ab93950f5e1ecc3a68ba90e0603c4103821f0cfa09e485082c7059e11d4b77964509c2010c19b805302ca086c68d970112ba22f46bd86e302a5010e095812901ae01242928472804f1bfc0134031833a0cea013c02900121c0c3c680052eb61b74013804f04f211245d4830d0062010cb69802f12920c9c02a83572c8a5a8421b9728809f469c13c82a7238209740784031889209e426a40278dba00243818005005200c403f975b06ea164c02f804f17521e3470c83e52e5e0874b7787030cfa14942ab916325da11cc196802680ff0254523821f2d7209ac152405f800a5a1c0188ba90dba5d6c3c686fd00862e0402ac6fd012a5cbc70684890092017c4a4811b0f7e0f8c029404384fe010a027c6dd000a0dd42c9906d2eb6002427f857480871234186403180121c0c018829f2c8a1bfc57140318dba00141ba80a92d0e00a42c9906d272a2ea4bad80090e061e34193803105a21bfc8508475009215d435e84ff093e224c483857d2d8a1b8c10d8d0680631b74a2440298dba00141ba975b00121c0c3b786f70052230432695c308ca4d74b3c963f241e490a014c031109e1bdc36e800506ea2ea4bad80090e060a2c3c6827903062eec11c824300860ae402782ad00aa017c01480a3019e01fc04481df0e06164c23782d10b3241b499785750d7a13fc56986e71f06063203fc76f033e5b4c19440538656516c029819e80bf16e424940558e06164cbad846f05a208e442785990ede1e34206840906520cb402f864f0b2641b42ba84ff1542241c3f08df30b95013e05b819d2c8a03340b8840928b64cb2021cbbb04f200c4427876f0dba00141ba859320da2ea4bad80090e061e349c882a7206202dc0cd84dd09c6124c2068557065a026a018c76f0dba00141ba8593272a0024381951910a5001659180090e06001401880430b1a013c8d1821b1a35013e00280430b1a00c40d4906d001201540278b9080ab1634381821b00aa31bc10988f1181d01562ca8a0b0ae9010e018800500123c3402181f10e06086c027c3b318e9010e0188b911e1a002438181f4806301fc0f7800500fe00243818b3d0b1a) (q (ReplayFast.packedGroup 6 0x72c85883cd103e220408985a10866003c009816a8117039c38881cb1bcd021e01981eb0056037c2c881690e0616f481f903b2072404c22c8087206a570c81b84c3002a04d42838711039640cc918839f0116312a09ad5c3206e40e481f889d113221cc3ff881f2bfa356400780131ec605ac0e583cd2065021e8099039026a06740438f2c826b150c7d9403383d6164c2c881690b7a05b4015833f006640a2045c6f31f463a9a019c703032606540bc813b01c2022c1898ab505160a94355803302e207944148f1b026a3fbc793952f1fd505c681d8fb30a8640d2045c0e10276022c7ed8b991f65022e0f2882d113e04d47f98fef1fe2116428485071b9a130cae18fec810f022c043416d8bca0042038c1dd1eee01c20b4c151002104ce09987ca82cf11e447c8d7e82c71b9c8f340e3817e0e44b9880e282b705dcb9a40f186065a1c10b833504be03c20acc37907ea3b420a9d71b1ee5052e76883eb2df904f6b2e81318ec6167405d853318a60bbc61d8379066e228cbbc41298cbe1b947cc820f11b205f446b41258c9e195407f40cd841e0332091c2610b51046e32f84b88133291c04c935c823304f491a41178a1a1cf2088c7630a662b04b3a40338066567a03cc70300f1038e53d83968013002466740df8bfe014c2fe40d7acba3aba029c0530826037c06b85a481bf037c06b85d300a656b407185910b324d6c6528cfd03020aac66783b7078231244908b7481c7161c06b85b11a3d035e2c385910baa173c2e9859901ae038c08c85190aea346c672819725d1038e2c380d70b26347206bc0d701bf17542e985cf0a32046206bc0d70b26036667782a91a89035e2c8859926b615d206ac67d20e500d605f8034819f0f3c0fd40cd8d862a6a062c703021902f63c594a481771e2434840b39b16001c6b240358dbe00d4780933881574a7c25040a384c63cbcb2282010dea0c6a04dc0d91c0901fe0738e8880c70b8c292828b000a2c8c836807f0f9e026c05180631926315406f8c9080c70014171828b076e3664686859f09ee0f348a8910d056e0af40de81c9213e3e740319065204e0a84175908310060ecc41b93d28147001466d83b71885026e591800505a2026c051892b124622d48b780ab186e311c35d816e81570edc0468ce319460f3434b40a381362c8c00282e305160b4405194ab011a338c65183cd0b3e3f7488687ab22a20adc15e81bd1272427c0319065116a0a840f081e3030a1a22051d4ab188d026e5918005014623fc47e87df112a026c05592e918b102ae3ef888d09fe1af414580ab1f3a043c8c940ab9646001406180e50b3e4ba464c409b800a2c8c05188ff015613fc77a8ef90d7a026c88680b308ee0e741c940b3879a0edc68840ab8dca1b9c04683b718b5028e27f8b2305a215f4b628aa10dca342c3278c5b2886026c5fe83cb2219026e27f8efb000a0a2c16882bd057e3e74031810f053a11d404d88ff2d8a0edc046409b89fe1af4446849e811b1b943738d1080ff41b400282e305163fec03f8cb319de0b446a084f70d7a1b9c0b788ff11fa223444a8d1d0b36035417e407f9646129c039c3b70091018e7178f4a80bf035c13c86df1c520a9c05e821d0045016e23b86e70d7a224444b88b51186127c970828d02dd011e5f4944322ca0c2c205843e807714ec012403798d60ee458a4007800e005e00b83bf1729005e0028acb166e323c1d98ad724622bb2003c0370012001c00b9392800f001c06280b2806f00dc00486db0b2a4ad400a8ed6806f5dac635803707820a0c01b8d9923ba14cc30087891b3614dc61a4037aed62d9414191dd0d5d005e0bc87b88013017c01d85330836005c01b8009008e15142a486c30f12016c3ba831680b700dc0028d9b0782017a023c27d000a106c36184790a66193c30087891152228c45088df11225c149148929276e4ecc34f86d32e02081c0548165054a4c648ba82ef0e9a0c1c42582b70c8e011c328876d185d011e9748d948013017c01b800500120e3201dc03700be00140314009806e017c039803b11460024116805e8077016c02f8017006e002403992292e0205a40b382f30c021e24299884b247211e430b82090c2a00ec145807f008e151422d88a911224ecc1dd80e32ab62abc3fb88730fb621242618633087101fe02f801705e618043c485331096016c3ba83bb1b35016e00280368013017c01b807300fe016c34d868f00be0bcc01b828b002e18043c4853308362a6c4ae93b70af2212c00488e10eea224c455849b0146038c0b1901680b714cc02d807f806e017c46c93b700e5016e02f803700b601ce00283bb19c5016e00b86010f1211e436188f308362a6c9db85792e4a2a54470845d1126126c0718705098e08ca01bc0371629005e65a80172eee19fc23c813101c613fc77488d924525c0427c80370aaa556a01bc3bf00bd005e01b801700be016c031c3c119c5016e66e86cf002a161201bc017006e005c02d8cc514122834299805f00c6338c36094cb269a51f41209273121e24a41068419119e22842e3854701ce0494946406394122834299800515ee1b1410793010012236447088e30832105491487e11156213443385670a8e1a6c23f8125024617242e380e70a0a4a3444e889b0fb63c6c17a81fd2b7a092c14d405b998a14cc02f803700b6) (ReplayFast.packedGroup 6 0x2c1c045c5b702f61634043c3e524dd01f69178af8806f0c4c00983830012597401b803d800a2c3a01bc0090f821bc49c683912d39004e1d980130706001401e8009006e498456f8c5315c100de9308013007a0024517803700260e0c004807d079e00e203ec0090706004c01e8bcf18a62f4201bc0130ec648c401b8015290100de004803d002648c45178383006e3a449f086e90dda318c1858061a88631443398c54806f002401e8013246228bc1c187630c9e510c631809124c90056327865301fd004e0098759070600141898009002a41b4b2e8eb30f061d843b2864f23c64c0c12d8411006e179c9188613017100de004965d007a0ecc63c8c631d46027462d4015802a245401b8411114a00240308071acba599a01bc0130eb200141898da7021600da030c313191e245400987590daa001401e8c19246231e43c585131ab6180c3b28c1b121500561c180090e723acc48a88a505e61cec0098759000a0c4c004965d0a8a10446d3810b18d5004e01e83130026005201ec01f003a0024111803d18d600740048005044600f458a801d0012088c01e80d104e60024109878b0b1a05ec1118c0d19e2297c69e86030eca348437591711a86246c03793a9088500f61d987632cba45c4489916f0a52312a00ec00920d9006600487592652184c3e84015802a498404340158772001458340098c1a218c00a91f50b260014004801d03d617fc2fd81490b5e01f44d480610031002693080050011004e0038d348013164cb0a801d002a5b44009859323ea455c00480712265002627a800901ee025470f803d011617c46228b5302522b6204acc4307662dc2038c41b05f62c2c16b801124b65904880915f013e01c4601403d801203dc01e808b879a03dca4580ae807b2d4c56c803d188901860ae818e802700548ce801300c231e400a8c1d174600141dc8b208027004c030c0150b2605e43ce4013802a467400e80130dda1b9403089330115018600a859303d65b0462683b316f1004e00a8c1d012a0f34b688863015e1d8c8f48937114e018400291950ec65c5c1dc8012812b0074045c061010f2d641df800515bd018600a919c803b307400ac01500c200743e38151010e05e45808248810f0074030807f876a319a030c01d00670014588401d800a00cc3e3801d161d00ce3e381512c0a00740198005079a5a0c5854033800a1f1c0a89605003a1d8c3c3878d1616387c32f8061012a163c3d0869f00fe0bfc01982cd15aa2b649c58901008e0f7c2cc854b18c603e456d407f80fe5b94566407f87020f3c43b40618f8e0544b02801d1616021c03083cf24c201fa043d231003a2b7203fc00515990186a3b860910ed007693080610f8e319403087c702a200741c083cf10ee58149308c60803b01fc1e496c7003a01845e6407f85ae00743e3815100fd018600e87c702a2084c1e6806105ae01fea3b9605180501863e38213180e0076918801d0f8e01361da8c64803b1f1c0a896050d7e1d8c02682ff00c2197c00e8ad512010186918806080e30ed40924061876a3182026d231009a018416b86e50ec6046c1bc847c80c30efc1f9404d85ae1b9402683f30cbe5be400e83b516a622d45ac850b00c22dda026c6bf05ae1b943b1838307660494a58403d8ec61b9432f8f99062a222446f85991202277a019c3d5238d004e58d8fc71639003e00785d30021003e00785e90021003e0b6803303d6161c2c9859102d21c0c2de80df001e064c0ca81c1037e038401e80132b8613ac038801500fe40fc7968f63009a4a0203fd4c3250201fc02683eb1e6501fe1f58f72809b0f0c064403d9bce40e2009c013207e3cb47b195b52069004e9f7801310ea20bc0f2814f028e3f02009c50707d6054a007c03303d600ac0b485930b221c0c2de8087001e570c009814f007a407c80d8e6100fe1164416804d113e2e7c284403d8b0e00cc0f5802b0272003c9da80870b7a05a438185912b86004c09b803d1d2a42e40458449025a150c7df408b86d20d846d0403d8b0e00cc0f5802b001e021c2de81690e061644ae18013029e164c073845903ca20a44168f1b113e141c25f804d007a072c045809b06d61dcca2886a5248d026e09c93b5089215da045ce8f0c8236b201ec5bd01ce1c0c0f2882d113e141c25f813701fa07641ac8367007a514411d85a8807b039c2de877b04aa576401e9044809b039c38181e5105a227c28384bf2b8604dc0ce808b03b20d641b4836306ce3cd404d8255007a3dd426490bc807b039c0f2882d007a5764118804d1ed9026e232843f28a2102c9b7823b0ebe008c1728ee32819022e0e5940901d61b4cb4786f502461cb2009d0cf219218bc85d901d27de022c28384c90025022e44d88751e3620bc32081e51e6e051c0ce8fc0801f021c0f5803302d21c0c2de808b001e433c864901d2186130c226850711321ffc6ac80139ef6072c1f590b2801f07ac0198087011605a406f87030b7a053c0f28827105a207c44f800f2196407c86284590a0e142408a81cb216a004c08983cd0029004e2c98015097e482406c400f83d600cc043808b0b7a053c0f2882d113e05a4381800f2036406422c84c30a0d003e2de814f03ca20b444f8827006605a4381800f08b2141c261807103960fac857400f8ffe00cc0f580df2182113c04d8f79002a)))) (q (q (ReplayFast.packedGroup 6 0xbfc3b18929002a2b5203ec07304ae01f40c680ad076e020452380570ce615d48b38c62810301f48dc8763031a02b41db86c1010241b43cb939f1aea24a42cf8eb318962cac041857481031b0446585750a6a1a349cf864f0b3201b407f80f080fb063403980ad076e03f403e8c9316be4ec449a87df0ac901f635d80fd076e01cc3cb892322de2a046354073831e062c05683c3076e01cc5738c7d00fa043462a936100ae31cc643859b030101ce04093df00e60852040c18f01420edc0398575078608bc040891515ba1f7c05683b700ae4d34630408181020edc039857526c21e3c056922118ba4ffc5e6859b00ae1dc42248c610a6246ea040c3b700e615d40408c4a831f0edc0c7819103160edc9528c648323062c1e183b715ce01cc40885748317105c1db818b18be13ec381810d1895063e02485748317062c0c6c3b727fd062e1db80730aea1b7c3c783ed04f25d1437f8385061a11d4a5582d10d7624ac49188b524521c3c34486e30dce193c6318c4d11821dbc8b682b7294106163fb817d902e2a220bccc9f111505de2ce80e081fb05dc63383b701f905de07e8b2307862c420b8c33f02ee18dc0b84177867e057a0b8c0fd082e05c43ae815e82e341b408a96cf122a481c0b6c86701c1029e18383aa80771e4401d800a811b0a140534005800a0232059c00501650436002810c818b001406240ed800a03b20b4c00519a9057e002883082bb00145a74159800a3d620a9c005094105460028b7a829f0014612414d800a2ba20a5c0052c1d05260028ccc828f0014901413d800a4f2a09dc00525bd04e60028fb6826b00149724133800a4a7a094c0052501049e00287cc824b00140994123800a2f6a08ec0051815046e0028c58822b00146774113800a2e12088c0051b0d042e0028b34820b001468740fd800a351207dc0051a9503e60028c6881ef00145b140e7800a31da070c0051a39037e0028baa81bb00146b740d9800a35da068c005190103360028d288193001461840bb800a366a05cc0051a7502be0028d488157001464c40a5800a365204fc0051a8102560028d108123001459c408b800a33da03fc005178d01c60028b9280cb00145d04055800a165a028c005194501160028b1e80870014589403d800a2c1201bc0051aa9009e0028d32803f0014645401d80a20a1c06e83b1091e1244187802480372e2c0ed4019800a3f4c6a4401797222d5c1098b40802700140554009800a2ad2003cdef03a5001600b8007000a007c0048b0716120064587801315765d6c2ba808b1621004e0038005002500660038005002e1f043ea8abb0027004c5884017800a00240038b09003e2c1c00b8b11002604f455d4017800e001458a4007802e5d6c12480172eb6165400e800920da1b6c0028013003600dc3b08765004e001c00c8bbc804f009c00b800920da00742ca975b0026597401e8b8f245e2dda01ec0092e0500de0098009006e245490388a510ce01c4208803d2eb60014032801316ed00f6bad85950012001c5c393291a5a1f4201bc03722d6193c004965d00265d6c299922f10ce3a0445d84f5007a29dc5c74037aeb6165401b8013004e5814003403780265d6c5bb401bacba14cc62982a90ec6167405d84e71876006c0a688a3122613d4073807112a2151c8b5841108a60414093825924aa203c4bf87ec803b005cbad801c802f005c00f8037076a317201bc0172dca007600f8b89003e004c68d4017802e48c401b40178aea007402280170f5a0f3404f4017808a010c00b4045803a010c01b8575008a0ed4635404d8eca3aca022c5330f1a1eb42ce9675079a22fc02380908087002483680370ee215d4002804307c6019446d8ced1a7e166c02292d70dce06446984043823a013201bc575003a00dc0218055012a1ab403f804d8116013204acef118d501569c191ad02ca5c0445d88a71a8e5b3c606404380121eb409e83cf181100de00e85750a66001404a859d2cea22fc49d80430026033474b8c0324ca015469f80371855010e00e80950aea2e442ce87ad0012597402191e502222d1a04ac01f00120efc35783911722597405280fb2d39022e27f801f154a02940af4007800e2eda01ec00705b500ce0ac814a803f21c401e8033003a022c11180090a4a110c7f080050b1a007c1ba86810d463b74aca86d7012a2c2a00fc58d003e00140198223003a3f8400484430a4a022c3d18ed72c0a1a8c76e95950dae3b54585403d803e00f40198c64807b0ed401e803381161e8c0048be50066088c057801319d902be1118b76806702e4045801d006618ac057857480672e441dc80328173007c04587a300122f9404f40af82f601ba04fcb570026319a045c00920da05ec057806f02f6163405786db090a1e64045809e815f022c1118cf10b1a007c002808b0446002458a8c6b088609cc365878b09ee11dc05786cf06ea005a057c5251a863bb4373963502c500de3ac86d5006d027e00487d0813b45343da910a81370f34068409587860ed41df809519165b945da4095876a02549188c60812b002416b86e50f461c0c60183bf2d5a24e445a91e7012a2e94b62949716dd0256bad8575001213fc83640919276348a03ec049188500de1d094052d69004e930800500260efc56e401387720024836801304260554002803700fa) (q (ReplayFast.packedGroup 6 0x24e445a91e70b3e016c015804280b713ec2de85752bae3bd402d4023801e498407c4015801e008c07c800f004600549b080c500e901e614580d3018a142c314807880db0f7c0f585af00da5d0a03cc0bf19a20e1203bc1df0b8a19ea015d359075a119c05f84850b161e440bd801719f603a43a2874b080e00ac03c8057022d01b6761965f02ea046411b8137018d014698680770aea0594b514049815e005620b80cd0aea105c0af80c500a203b4b9485b70126166402480e50aea1af44f5864f0afa0b4437f85b70b320314aeb805102c6010c13c806d00aa00541f88c4081cb1af447f88fd111a225426680e5085a459405c80e11a26043a076c0c50229024e23b8479011501f6aeb8051221901b60dd81bd0595014602880ee8067049c03e402f82ca01da00bc5ab03d601b4017803302f604040eb81d507be0b0404980ed002e04b2076d6870249005e09580170782057a049c17b0b0e068a019c17b0b0e00cc6f781a2802b0154aeb8014810f0ecc0384075882e021c03a80fd20da48bc08a408781c201d603a808717fe03f435d820507c641b4b2e84fb0a7e249445b8d16810f339403ac0fd00ea084c0868bf280eb03f420b922f20d900860078158801716dc005817b07ca0082005c17b010e05ec03a809300161d540cc80ed07c61d6a005c17b005a1e3c2c084910332050c00580ec82871d343b88142812705ec04987bf22c2278c937874d0332050e3ad80ec828311e424e410b801e0f6408580f882630ed4021411f9da60baa085c3b5023e003c109810a824b07ac0bd85ab2e7e0754a0485870349047e1ef8ad0821f043c17e411783560682086c09f11e1033e35e876b079e47ac49b885d127222d437283f702821c3c731845b0a02033caec40238e06008a015c703005501a608b80688213088403440ff830e01a2000c00100d10106020806881e703cc03440f1856201a2077c70302a1038e0f6806881b74934034406f80de01a206ad2f900d102de1a9806881630ce403440ada5b601a2050d27f00d1027e3818124813b1bd403440998de601a2049c6f100d10226368806881071b3403440818a1a01a203ec72900d101de2d088b880e7153c098406b801e053a034c00f013d00ae36f8e031ffa12ea011c3dd024a585a010c021024a1ef2010c1d7082e1bc48b087bf1bde1d343a58023004241b2011c157088e0e44a2d8d5d0045008620b855703ae1bc48b087bf0e9a37bc19b9225001e051c0158020800f064c003406782c241b2031c76301f9018606883cd01b1014e00880531e820a5c79090571cb6445403081b3035a40048128145030a18e2030c10f1f11014e790905703364462028c4ff09f6014200ec1890039013e0ab825f2bc100ee0ac906c80730a04142803a806705ec2c393430a76019c0f5847d062251840d1402b8e4e00ca012c41720d9005604e914e801f498400a806300e60edc78e800f005631fc012402b876e01cc6354025802a41b41db800f00c631d401c83f5267900560078063031a01cc1db802500a6005407185750d8e4ba4030892b1252248c04088911142229c914916f0056347c1d281f9179d00ae2cc85751f4e013c5e585332e0248840b2854d03d600ac335404f8b3216840a58bdd244207ac2a68142802b0edc0568073031a018c007802500a6013c2c8857500c207ac00a40618d8e01a403b401580c60edc03980ad031a003c0128053009e16442ba92e9124645bc04080151a3e31343b19638802b248c8b792291252228449588910d8e0bfc0359213150200542d0806118c501ae29997010b9a05943838c8c809f0de40f5806b0aea013c03e808198ea325c2d08c5680d7036c4a780bf00d6571c52e407d8d8e013c03bcc7519fa315a027d2e91252229c450892b11221b1c0348599009e484c3b1917301fd013e0278d1e80d31b1c9cf935b1a3d014e1db807318d6003c0c694070aea4ba4491916f004a0de40c683b701fa02c4540864f18ca1454113404f8d8e14cc0b3402581fa07ac02980690ec60edc0c6815b015a2524007804f024a1b4c03b85750d8e4ba4909892b1246318c8b786ef23d21a4c376827905c64ff4b82934718a2009428a80d3087a0422027c1eb00a6013a034c0730296013a029c1eb031a02b403480530bca047c015405383d63604029806983d61644007818d00e602b41e181250126360403490e5057a3e140878f3d016e327c91d4069824a36041db8575001e063405683f520ae395c13c83df057e01a42728beb0836416a029c2e30319013e6d99070801f0f9c1f483eb0792018c0c68073015a0edc04081eb001e347c0a58011209e41c402985910aea4ba46bf892b1252059444888a103b2075c38380ef02ae01f2007c08103d60f9c1f483eb00c6063403980ad076e0f3c00782e3024a413c16f80fd03d6049472b804f18c61bec023818307fa038c5eb8c03215215d2027c631009e291c8bc935c809f18c402780d4801f003c81e408187d201cc093801120da0f9c1f58063031a02b41e183b705be155c1178f1d1e0a43ec835915b26c616ec0dd82ff12c60e147d0817900aa043c7a8407d81323232031c18d00e60edc03e83eb07d20204093801120da0b8c16f80630aae08bc83580890cca11844a94081831a02b403396a701e1018e9ac930500c501f603e80fc802b) (ReplayFast.packedGroup 6 0x49c0088007000a456a008c00b001e0062003c00b0022006c09385570326001c014906d0b76158c010906b2056007c767401b801600742ab8011000e04bc0148127000641b42dd85630f2205ec2c585730042067c815801f003602dca04401f8016049c0e8811f1f41007600585570052049c836802120d50046005802920b1001e00581270022001c0e18faf0326403a003c00b0022049c003906d0aae008480640078052007c0d2801d003e002c09381cd0052073c2ab819f00b216ec00387910ae210d471c802707dd007600581270052073c2ab905720d63ef400e8027839e0734014906d000e029c015401d8016049c01481cf0aae41ac82b906d0b760074015401f8016049c0148557003e3ef40ce8026803f00a42ab801f004f002c333401f8016049c0e7819d07d63f32008c00b0052049c0088027039a073c7b483eb003d009e00581270022009c090802900063d7c01a819f1c46048404b80eb00de068c0608573016d009e0e181c71ebd00460058029024e00440e481c31fc60fac8004011801604840148127033e068c01381cf1fc63f6472c83f7002200b44198276805b388c189832101463f92013c00b024200a40d1819f0186049c0e98027202a0fac8124027801604840148127005a415c1fa90e5004e014a016c00b0206023c06181210052049c1cf816b104620344ac802d07d6413a016c04f058a009e005815700065bb492c826906aa0d8419d85bb05421e442b8802708e100a60058127037a06ec0d881b7005206640cd802d20023d7c7d78fd91e520e7c081802e805b002c014819b033206c40dd81bd024e00b47ab8fcd1f623c941cf8107005f29fc73b8824805b002c014819b036206ec0de8127006e007c7b0802f1e8600b201bc00b027e00a40cd81b1037606f40f38127006a158c2ab8005222a40ac7a7890302e632b479890fb00220c4c92c4035801616ea014c00b005216ea017ce5b1f4100b6345814502fa208a014c1bb037a00a2015c00b013608ba014c00b0aae007409380030142019c8ac40278f2202742248539007200963c88083010a0c32000c17b0b6a000200fc00b024e3e22005c0fd003e22ec012800f0006002c013816d02aa0452013c00f02e1008e0118b23010e03e200fc025114e5b3c0018417001e0554b2e800b003e155c08e80e1022a0f8c06b80771d01007e01296cf082e59741bc8783009a193c007814d0171005600a926102bd005600180fe800b003c01d40038046000c00a800f000a036400f96e500925a8c36f80bf2e6216440ba8029006a017a00fc015000a000c00780d9002e347c299802300fe02cc36c8b230156012405f94070b22054c05d801f014a090c8b287730f76330a00fc6030cae1d9405e400580462c8c00f800f00e200140118003001e03e4066801701c207ac1e686e50056501c2ba802723d200b4185813a804f1af449c8937126a224445a88a1240e00fcb80864f02ca291c38380268057045423d85a10a6619c429089350aea481c2b796a2803f008c00f8779001e0ecc07c401f803e008c0078b230766048a00fc3130dca00140118003001e5ab43b583cf06f60bc449b893d205e0ecc42b87e300960c8c1fd80cf0aea05fc01594db01ce501cb518533005e01aa002c037002a00f400b8135000a008c5918279003e0b4400780450246039c07b96ad0ed60bc42998937126a242c9b8885d18c62f8c37d822b2c9e0b1cb3981d10236027c2d08f14808b007c00780050766057201ec0231646007c00194da800b008c5918279003e0b440018015001e0f7c57e84b5000a18a406c80d100c2037406f8ecb00fa1da43d382f3005624dc4b480fa800b008c591800f000a00dc1e680f8806f00540118b23003e003c01b4005802a008c591801f001e001401bc0ab076601fa002c00f004609e416883df096a04ec00b801515fa00140708129022a14cc028401f801e008c16896e5007a007c49b802d001e005416896e500060f7c01b862900c2014a01bc02305a2003cb728037007b5d14024401f803e5b941688003002a003c01e862900c20f7c029403d803e00de00b802305a25b94007827900da5d1407080f9025215d41e68520803f222401196e505a2003c9dc8037003e300c1098110806f5b94007802305a25d1402481330aea181420d8ee9276e1c2410382a501525b9400780232e8a01249dc81490aea000c836801701925ab449c889102820382016d6ad0239008e09e80228007003c00a85bd0c52008c1cd8003005a002404881530aae02ecb2e8d211e0a011c052402d801e008c1cd8003009200540158d1f005a01e404a402da45e02ea001c0230b7a003c1e68003005a04e43c28935240e00f4022886700b61af435c83b30aea00dc02b806480b7008c1e685bd0006003c01681390f0a00543148939007a011445a878b02de0b44ba2805a808b022c1d9811300e6041201ec3cd0b7a04e43c28935240e0ed401e8867008900b6011800f026201e40018023079a003c2ba87ad01c1000e01183cd001e05ec03a85b5175a5074074802d0e8a0ed4021896301ea4c142ba942b0006009c30280fc80eb008c1e680150b7a18a40078075021644642c5807c80eb003c0118075079a0e6c00a85bd0c5200ac03e83df02d101d601183cd0dca1e2c00a85bd0c52003c27d859f244e))) (q (ReplayFast.packedGroup 3 0x262ce915d037606c40db81bd1f4a40b48079119011e0f3451f94d3019500060028003000249840048003283a14e43a587550b6a05ec5d6848b000202643c880d301e200e454e80b1004a02d416480f5238600c40464015801e0384007800724c2005400e80630526006200ec00f022a3254003401b81c203e46fc80b880330f3408d400b83d6015400181eb00160204002400b8016066c00181eb03d2079c00880050132038c06a80410c85002e0cd800303d607a40f381bb0032022401a80990102120406a84ed0c8603cc005401983d60152005c00b0065004e00580128023002c0934007801602ba002c5570016) (q (ReplayFast.packedGroup 2 0x424185800b0aea001c00d80428017000c04c8089015a036c034800d04d6253c2d44009800241b400381770012002c2ab803b222a41ac8ad81c903a2073c815807b1f41002eb72815e80130014000800b000e41b425f8009003244640d781b5037240b48078fa510b2017478f4019800e0f241e693bd01cd) (ReplayFast.packedGroup 0 0x1002e0054000c011001e008c00180012dca0014004801301a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36998 : (runProg 6 (evenMask 217) (s36998,get4 s36998 0) p36998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h42 h43 h46 h58 h64 h78 h79 h87 h96 h106 h107 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36998 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3384,(R Z7264 u64 64),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R Z4502 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1680,(R (R Z5474 u43 43) u107 107),Z1680,Z1680⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6154 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z172 68),Z3642,(R Z7551 u64 64),(R u68 Z172 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4683 u124 124),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u117 Z1900 117),Z5570,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2715,Z6438,Z2715,Z2715⟩⟩,⟨⟨(R u1 Z389 1),Z3828,(R (R Z7729 u46 46) u64 64),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),Z5143,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2046,Z5739,Z2046,Z2046⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6682,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u78 Z635 78),Z4272,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1401 32),Z5369,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2347,(R Z5857 u124 124),Z2347,Z2347⟩,⟨(R (R Z3075 u58 58) u64 64),Z6983,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3443,(R Z7342 u64 64),(R u65 Z24 65)⟩,⟨Z911,(R Z4544 u124 124),Z911,Z911⟩,⟨Z1750,Z5494,Z1750,Z1750⟩,⟨Z2601,(R Z6230 u64 64),Z2601,Z2601⟩⟩,⟨⟨(R u65 Z214 65),Z3696,Z7634,(R u65 Z214 65)⟩,⟨Z1114,Z4714,Z1114,Z1114⟩,⟨(R Z1949 u46 46),(R Z5660 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2738 117),(R Z6492 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z440,Z3868,Z7803,Z440⟩,⟨(R u30 Z1305 30),Z5171,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2073,(R (R Z5796 u43 43) u107 107),Z2073,Z2073⟩,⟨Z2902,Z6726,Z2902,Z2902⟩⟩,⟨⟨(R u78 Z700 78),Z4315,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u30 Z1453 30),Z5395,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2415,Z5962,Z2415,Z2415⟩,⟨(R Z3209 u94 94),(R Z7030 u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3500,(R Z7433 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z958,(R (R Z4608 u43 43) u107 107),Z958,Z958⟩,⟨Z1814,Z5527,Z1814,Z1814⟩,⟨Z2658,Z6305,Z2658,Z2658⟩⟩,⟨⟨Z277,Z3741,Z7667,Z277⟩,⟨(R u87 Z1172 87),Z5082,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1981,(R Z5690 u124 124),Z1981,Z1981⟩,⟨(R u53 Z2758 53),Z6578,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3950,(R (R Z7829 u46 46) u64 64),(R u4 Z551 4)⟩,⟨Z1342,(R (R Z5318 u43 43) u107 107),Z1342,Z1342⟩,⟨(R u42 Z2145 42),(R (R Z5812 u43 43) u107 107),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z2931 121),(R Z6855 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z743 79),Z4362,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5414,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2461,(R Z6026 u64 64),Z2461,Z2461⟩,⟨Z3292,Z7113,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3591,(R Z7475 u46 46),(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),(R Z4638 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1851 68),(R (R Z5553 u43 43) u107 107),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2678,Z6370,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z346 4),Z3782,(R Z7701 u46 46),(R u4 Z346 4)⟩,⟨(R u87 Z1211 87),Z5108,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2016,(R Z5706 u124 124),Z2016,Z2016⟩,⟨Z2806,(R Z6638 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z590 68),Z4164,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1377,Z5336,Z1377,Z1377⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5835 u124 124),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z2999,(R Z6931 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u32 Z777 32),(R Z4412 u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u87 Z1597 87),(R (R Z5445 u43 43) u107 107),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2490,Z6090,Z2490,Z2490⟩,⟨Z3337,Z7197,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3412,Z7278,(R u1 Z10 1)⟩,⟨Z873,Z4509,Z873,Z873⟩,⟨(R u65 Z1698 65),(R (R (R Z5478 u43 43) u107 107) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6170,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z176 1),Z3651,(R Z7566 u64 64),(R u1 Z176 1)⟩,⟨(R u117 Z1069 117),Z4690,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1909 117),(R Z5574 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2721 53),Z6450,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z401 1),Z3833,(R Z7781 u64 64),(R u1 Z401 1)⟩,⟨(R u121 Z1276 121),(R (R Z5158 u43 43) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2056,Z5745,Z2056,Z2056⟩,⟨Z2878,(R Z6690 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z641 79),Z4290,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1418,(R (R Z5382 u43 43) u107 107),Z1418,Z1418⟩,⟨Z2382,(R Z5861 u124 124),Z2382,Z2382⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7008 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3470,Z7390,(R u65 Z28 65)⟩,⟨Z916,(R (R Z4590 u43 43) u107 107),Z916,Z916⟩,⟨(R Z1763 u106 106),Z5499,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2608,Z6242,Z2608,Z2608⟩⟩,⟨⟨Z228,Z3712,(R Z7639 u46 46),Z228⟩,⟨Z1125,(R Z4726 u124 124),Z1125,Z1125⟩,⟨Z1961,(R (R Z5673 u43 43) u107 107),Z1961,Z1961⟩,⟨(R u117 Z2744 117),Z6510,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3876,(R Z7807 u64 64),(R u78 Z472 78)⟩,⟨Z1322,Z5176,Z1322,Z1322⟩,⟨Z2079,(R (R Z5800 u43 43) u107 107),Z2079,Z2079⟩,⟨Z2906,(R Z6763 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z4334 u43 43) u107 107),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R Z1495 u94 94),Z5399,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2430,Z5978,Z2430,Z2430⟩,⟨(R Z3234 u64 64),(R Z7036 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3517,Z7439,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),(R (R (R Z4612 u43 43) u107 107) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1818,Z5531,Z1818,Z1818⟩,⟨Z2662,Z6322,Z2662,Z2662⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3756,Z7673,(R (R Z306 u15 15) u23 23)⟩,⟨(R u87 Z1178 87),Z5086,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1986,Z5694,Z1986,Z1986⟩,⟨(R u53 Z2762 53),Z6594,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4130,Z7834,(R u4 Z560 4)⟩,⟨Z1358,Z5322,Z1358,Z1358⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R Z5816 u43 43) u107 107),(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R u121 Z2936 121),Z6869,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z747 79),Z4376,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1553,Z5419,Z1553,Z1553⟩,⟨(R (R Z2477 u46 46) u64 64),Z6038,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨(R Z3311 u124 124),(R Z7141 u46 46),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3603,Z7481,(R u68 Z160 68)⟩,⟨(R u68 Z1013 68),Z4647,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),(R (R Z5557 u43 43) u107 107),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2683,(R Z6386 u46 46),Z2683,Z2683⟩⟩,⟨⟨(R u4 Z353 4),Z3787,(R Z7708 u46 46),(R u4 Z353 4)⟩,⟨Z1221,(R Z5112 u124 124),Z1221,Z1221⟩,⟨Z2024,(R (R Z5719 u43 43) u107 107),Z2024,Z2024⟩,⟨(R u53 Z2817 53),(R Z6652 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z619,Z4175,Z619,Z619⟩,⟨Z1386,(R (R Z5354 u43 43) u107 107),Z1386,Z1386⟩,⟨(R Z2318 u46 46),Z5839,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u57 Z3010 57),(R Z6945 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4418,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5449,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2494,Z6102,Z2494,Z2494⟩,⟨Z3352,(R Z7226 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3418,(R Z7292 u64 64),(R u1 Z15 1)⟩,⟨Z885,(R (R Z4518 u43 43) u107 107),Z885,Z885⟩,⟨Z1712,Z5483,Z1712,Z1712⟩,⟨Z2560,Z6186,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z187 1),Z3675,(R Z7577 u64 64),(R u1 Z187 1)⟩,⟨Z1082,(R Z4698 u124 124),Z1082,Z1082⟩,⟨(R u117 Z1917 117),Z5582,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2726 53),Z6466,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3854,Z7788,(R u65 Z421 65)⟩,⟨Z1282,(R (R (R Z5162 u43 43) u107 107) u124 124),Z1282,Z1282⟩,⟨Z2061,Z5752,Z2061,Z2061⟩,⟨(R Z2884 u64 64),(R (R Z6700 u46 46) u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4302 u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R (R Z5387 u43 43) u107 107) u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u78 Z2389 78),(R Z5866 u124 124),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7015 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3477,Z7423,(R u65 Z32 65)⟩,⟨Z941,(R (R Z4596 u43 43) u107 107),Z941,Z941⟩,⟨Z1777,(R Z5506 u124 124),Z1777,Z1777⟩,⟨Z2613,Z6266,Z2613,Z2613⟩⟩,⟨⟨(R Z253 u14 14),Z3727,Z7654,(R Z253 u14 14)⟩,⟨(R u87 Z1156 87),Z4732,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1970,(R (R (R Z5677 u43 43) u107 107) u124 124),Z1970,Z1970⟩,⟨(R u117 Z2749 117),(R Z6518 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3880,(R Z7812 u46 46),(R Z514 u15 15)⟩,⟨Z1334,Z5186,Z1334,Z1334⟩,⟨Z2083,(R (R (R Z5804 u43 43) u107 107) u124 124),Z2083,Z2083⟩,⟨Z2910,(R Z6805 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u79 Z735 79),Z4346,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1499,Z5404,Z1499,Z1499⟩,⟨(R u79 Z2437 79),Z5994,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3243,(R Z7067 u64 64),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3553,Z7455,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z4618 u43 43) u107 107),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),Z5536,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2667,Z6338,Z2667,Z2667⟩⟩,⟨⟨(R u87 Z323 87),Z3760,(R Z7681 u64 64),(R u87 Z323 87)⟩,⟨Z1182,(R (R Z5093 u43 43) u107 107),Z1182,Z1182⟩,⟨Z2001,Z5698,Z2001,Z2001⟩,⟨(R u117 Z2782 117),Z6606,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4135,(R Z7841 u64 64),(R u4 Z566 4)⟩,⟨Z1368,Z5326,Z1368,Z1368⟩,⟨(R u42 Z2256 42),Z5824,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u121 Z2942 121),(R (R Z6880 u46 46) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4388 u43 43) u107 107),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1566,Z5424,Z1566,Z1566⟩,⟨Z2482,Z6054,Z2482,Z2482⟩,⟨(R (R Z3315 u96 96) u124 124),(R Z7157 u64 64),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3619,(R (R Z7485 u46 46) u64 64),(R u68 Z164 68)⟩,⟨(R u53 Z1030 53),Z4668,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1864 68),Z5561,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2691,Z6402,Z2691,Z2691⟩⟩,⟨⟨(R u68 Z367 68),Z3799,Z7720,(R u68 Z367 68)⟩,⟨(R u57 Z1239 57),Z5130,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2028,(R (R Z5724 u43 43) u107 107),Z2028,Z2028⟩,⟨(R u117 Z2834 117),Z6662,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4184,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1390,Z5359,Z1390,Z1390⟩,⟨Z2322,Z5846,Z2322,Z2322⟩,⟨(R u121 Z3038 121),(R Z6970 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4478 u43 43) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1614 32),Z5453,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2498,Z6118,Z2498,Z2498⟩,⟨Z3359,Z7233,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3427,Z7336,(R u65 Z20 65)⟩,⟨Z897,Z4532,Z897,Z897⟩,⟨(R u42 Z1726 42),Z5487,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R Z2581 u58 58),Z6210,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u65 Z206 65),Z3689,Z7599,(R u65 Z206 65)⟩,⟨(R u30 Z1093 30),Z4705,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1943,Z5586,Z1943,Z1943⟩,⟨(R u53 Z2732 53),(R Z6478 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3861,(R (R Z7793 u46 46) u64 64),(R u65 Z428 65)⟩,⟨Z1296,Z5167,Z1296,Z1296⟩,⟨Z2066,(R (R Z5792 u43 43) u107 107),Z2066,Z2066⟩,⟨Z2895,(R Z6710 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u78 Z691 78),Z4310,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5391,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2401,Z5871,Z2401,Z2401⟩,⟨Z3205,(R Z7023 u46 46),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3493,Z7428,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z950 87),(R (R Z4601 u43 43) u107 107),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R Z1790 u43 43),(R (R Z5523 u43 43) u107 107),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2635,Z6286,Z2635,Z2635⟩⟩,⟨⟨(R u78 Z263 78),Z3735,Z7661,(R u78 Z263 78)⟩,⟨(R u87 Z1161 87),Z5077,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1974,Z5683,Z1974,Z1974⟩,⟨(R u53 Z2754 53),(R Z6529 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u79 Z531 79),Z3884,(R Z7822 u64 64),(R u79 Z531 79)⟩,⟨Z1338,Z5192,Z1338,Z1338⟩,⟨(R u121 Z2126 121),(R (R (R Z5808 u43 43) u107 107) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2922 57),(R Z6828 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z739 79),Z4356,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u30 Z1505 30),Z5408,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u79 Z2447 79),Z6010,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3259,Z7077,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3572,(R Z7464 u46 46),(R u4 Z144 4)⟩,⟨(R u4 Z990 4),Z4630,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),Z5540,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2672,Z6350,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z339 4),Z3775,(R Z7687 u64 64),(R u4 Z339 4)⟩,⟨(R u32 Z1200 32),Z5103,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2010,(R Z5702 u124 124),Z2010,Z2010⟩,⟨(R u117 Z2786 117),Z6622,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4154 u43 43) u107 107),(R (R Z7845 u46 46) u64 64),(R u68 Z581 68)⟩,⟨Z1373,Z5332,Z1373,Z1373⟩,⟨(R (R Z2290 u106 106) u107 107),Z5830,(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,⟨(R u121 Z2977 121),Z6902,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z755 79),Z4398,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u87 (R u79 Z1593 79) 87),(R Z5428 u124 124),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2486,Z6074,Z2486,Z2486⟩,⟨Z3319,(R Z7187 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3632,Z7510,(R u68 Z168 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4676,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u53 Z1879 53),Z5565,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2704,Z6422,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z378 68),Z3806,Z7725,(R u68 Z378 68)⟩,⟨(R u57 Z1250 57),(R (R Z5139 u43 43) u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2033,Z5732,Z2033,Z2033⟩,⟨(R u117 Z2844 117),(R Z6671 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4256,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1394,Z5365,Z1394,Z1394⟩,⟨Z2342,Z5853,Z2342,Z2342⟩,⟨Z3062,Z6976,Z3062,Z3062⟩⟩,⟨⟨(R u1 Z825 1),Z4490,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u32 Z1623 32),(R Z5461 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2503,Z6138,Z2503,Z2503⟩,⟨Z3376,Z7242,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3385,(R Z7271 u64 64),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z4504 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),(R (R Z5475 u43 43) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6158,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z173 68),Z3645,(R Z7556 u64 64),(R u68 Z173 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4684 u124 124),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u117 Z1903 117),Z5571,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2716 u124 124),Z6442,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u1 Z392 1),Z3829,(R Z7731 u64 64),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R Z5145 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2052,(R Z5740 u124 124),Z2052,Z2052⟩,⟨Z2859,(R Z6686 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4278 u43 43) u107 107),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 Z1407 32),(R Z5370 u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2376,Z5858,Z2376,Z2376⟩,⟨(R (R Z3078 u58 58) u64 64),Z6986,(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3445,(R Z7352 u64 64),(R u65 Z25 65)⟩,⟨Z913,Z4548,Z913,Z913⟩,⟨(R Z1760 u106 106),Z5495,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2602,(R Z6232 u64 64),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z218 65),Z3707,Z7635,(R u65 Z218 65)⟩,⟨Z1118,Z4719,Z1118,Z1118⟩,⟨Z1951,Z5661,Z1951,Z1951⟩,⟨(R u117 Z2740 117),Z6498,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u42 Z450 42),Z3873,(R Z7804 u46 46),(R u42 Z450 42)⟩,⟨(R Z1312 u58 58),Z5172,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2076,(R (R Z5797 u43 43) u107 107),Z2076,Z2076⟩,⟨Z2903,(R Z6730 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4316,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1459,Z5396,Z1459,Z1459⟩,⟨(R (R Z2424 u15 15) u43 43),Z5966,(R (R Z2424 u15 15) u43 43),(R (R Z2424 u15 15) u43 43)⟩,⟨Z3211,(R Z7031 u46 46),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3501,Z7435,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z961 87),(R (R (R Z4609 u43 43) u107 107) u124 124),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z1815 u107 107),Z5528,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2659,Z6306,Z2659,Z2659⟩⟩,⟨⟨Z281,Z3750,Z7668,Z281⟩,⟨(R u87 Z1174 87),Z5083,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z1982,Z5691,Z1982,Z1982⟩,⟨(R u53 Z2759 53),Z6581,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3958,(R Z7831 u64 64),(R u4 Z554 4)⟩,⟨Z1346,Z5319,Z1346,Z1346⟩,⟨(R u42 Z2151 42),(R (R Z5813 u43 43) u107 107),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2932 121),Z6858,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z744 79),Z4364,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5415 u124 124),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2463,(R Z6028 u64 64),Z2463,Z2463⟩,⟨Z3293,(R Z7117 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3593,Z7476,(R u4 Z155 4)⟩,⟨(R u68 Z1008 68),(R Z4640 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),(R (R Z5554 u43 43) u107 107),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2679,Z6374,Z2679,Z2679⟩⟩,⟨⟨(R u4 Z347 4),Z3783,Z7702,(R u4 Z347 4)⟩,⟨(R u87 Z1212 87),Z5109,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2018,Z5707,Z2018,Z2018⟩,⟨(R u53 Z2807 53),Z6642,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z592 68),Z4166,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1379,Z5338,Z1379,Z1379⟩,⟨Z2295,(R Z5836 u124 124),Z2295,Z2295⟩,⟨(R u57 Z3000 57),Z6934,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u32 Z778 32),Z4414,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u79 Z1598 79),Z5446,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2491,Z6094,Z2491,Z2491⟩,⟨Z3339,(R Z7201 u64 64),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3413,(R Z7282 u64 64),(R u1 Z12 1)⟩,⟨Z877,Z4510,Z877,Z877⟩,⟨(R u65 Z1700 65),(R (R Z5479 u43 43) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6174,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3671,Z7567,(R u1 Z180 1)⟩,⟨Z1076,Z4692,Z1076,Z1076⟩,⟨(R u117 Z1911 117),Z5575,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2722 53),Z6458,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z404 1),Z3835,(R Z7783 u46 46),(R u1 Z404 1)⟩,⟨(R u121 Z1277 121),(R (R Z5159 u43 43) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2058,Z5746,Z2058,Z2058⟩,⟨(R Z2880 u64 64),(R Z6694 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4294,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1422,(R (R Z5383 u43 43) u107 107),Z1422,Z1422⟩,⟨(R u78 Z2383 78),Z5862,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7009,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3471,(R Z7391 u64 64),(R u65 Z29 65)⟩,⟨Z917,(R (R Z4592 u43 43) u107 107),Z917,Z917⟩,⟨(R Z1764 u106 106),(R Z5500 u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2609,Z6246,Z2609,Z2609⟩⟩,⟨⟨(R Z249 u14 14),Z3713,Z7641,(R Z249 u14 14)⟩,⟨(R Z1126 u94 94),(R Z4728 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1963,(R (R Z5674 u43 43) u107 107),Z1963,Z1963⟩,⟨(R u117 Z2745 117),Z6513,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3877,(R Z7808 u46 46),(R u78 Z478 78)⟩,⟨Z1328,Z5177,Z1328,Z1328⟩,⟨Z2080,(R (R Z5801 u43 43) u107 107),Z2080,Z2080⟩,⟨Z2907,Z6767,Z2907,Z2907⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4336 u43 43) u107 107),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1496 u94 94),Z5401,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u79 Z2431 79),Z5982,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R Z3235 u64 64),Z7038,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3521,(R Z7440 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4614 u43 43) u107 107),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),(R (R Z5533 u43 43) u107 107),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2663,Z6326,Z2663,Z2663⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),Z3757,Z7675,(R (R Z307 u15 15) u23 23)⟩,⟨(R u87 Z1179 87),Z5087,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1995,(R Z5695 u124 124),Z1995,Z1995⟩,⟨(R u53 Z2763 53),(R Z6597 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4132,(R Z7836 u64 64),(R u4 Z561 4)⟩,⟨Z1363,Z5323,Z1363,Z1363⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z5821,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨(R u121 Z2937 121),(R Z6873 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z748 79),Z4379,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1554 32),Z5420,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6042,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7142,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3613,(R Z7482 u64 64),(R u68 Z161 68)⟩,⟨(R u68 Z1015 68),Z4648,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),(R (R Z5558 u43 43) u107 107),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2684,Z6390,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z361 68),Z3789,(R Z7711 u64 64),(R u68 Z361 68)⟩,⟨Z1224,Z5113,Z1224,Z1224⟩,⟨Z2025,(R (R Z5721 u43 43) u107 107),Z2025,Z2025⟩,⟨(R u53 Z2818 53),Z6654,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4178 u124 124),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1387,Z5355,Z1387,Z1387⟩,⟨(R Z2319 u46 46),(R Z5840 u124 124),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u57 Z3012 57),(R Z6958 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4419,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5450,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2495,Z6106,Z2495,Z2495⟩,⟨Z3353,Z7230,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3422,Z7295,(R u1 Z16 1)⟩,⟨Z887,(R (R Z4520 u43 43) u107 107),Z887,Z887⟩,⟨(R u42 Z1717 42),Z5484,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2572,Z6190,Z2572,Z2572⟩⟩,⟨⟨(R u1 Z192 1),Z3677,Z7582,(R u1 Z192 1)⟩,⟨(R u30 Z1087 30),(R Z4700 u124 124),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1919,Z5583,Z1919,Z1919⟩,⟨(R u53 Z2728 53),Z6470,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3858,Z7789,(R u65 Z422 65)⟩,⟨Z1288,(R (R Z5163 u43 43) u107 107),Z1288,Z1288⟩,⟨Z2062,(R (R Z5789 u43 43) u107 107),Z2062,Z2062⟩,⟨(R Z2885 u64 64),Z6702,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4303 u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5388 u43 43) u107 107),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u78 Z2390 78),(R Z5867 u124 124),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7018 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3488,Z7425,(R u65 Z33 65)⟩,⟨(R Z942 u23 23),(R (R Z4598 u43 43) u107 107),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z1787 u43 43),(R Z5507 u124 124),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2621,Z6270,Z2621,Z2621⟩⟩,⟨⟨(R Z254 u14 14),Z3729,Z7655,(R Z254 u14 14)⟩,⟨(R u87 Z1157 87),Z5073,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1971,(R (R Z5678 u43 43) u107 107),Z1971,Z1971⟩,⟨(R u117 Z2751 117),(R Z6519 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z3881,(R (R Z7814 u46 46) u64 64),(R (R Z515 u15 15) u43 43)⟩,⟨(R Z1335 u94 94),Z5189,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R (R Z5805 u43 43) u107 107),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2911,Z6820,Z2911,Z2911⟩⟩,⟨⟨(R u79 Z736 79),Z4348,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5405 u124 124),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2441,Z5998,Z2441,Z2441⟩,⟨Z3244,Z7070,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3559,Z7456,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z4619 u43 43) u107 107),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),Z5537,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2668,Z6342,Z2668,Z2668⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z3761,(R Z7682 u46 46),(R u87 (R u79 Z327 79) 87)⟩,⟨Z1195,Z5094,Z1195,Z1195⟩,⟨Z2002,(R Z5699 u124 124),Z2002,Z2002⟩,⟨(R u117 Z2783 117),Z6610,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4142,(R Z7842 u64 64),(R u68 Z574 68)⟩,⟨Z1369,Z5328,Z1369,Z1369⟩,⟨(R u42 Z2258 42),(R Z5825 u124 124),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 Z2943 121),Z6886,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z752 79),Z4390,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u87 Z1590 87),Z5425,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2483,Z6058,Z2483,Z2483⟩,⟨(R (R Z3316 u96 96) u124 124),Z7160,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3620,(R Z7488 u64 64),(R u68 Z165 68)⟩,⟨(R u53 Z1032 53),Z4671,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1865,Z5562,Z1865,Z1865⟩,⟨Z2693,Z6406,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z372 68),Z3801,(R Z7722 u64 64),(R u68 Z372 68)⟩,⟨(R u57 Z1242 57),Z5131,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2029,Z5728,Z2029,Z2029⟩,⟨(R u117 Z2835 117),Z6666,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z624 u14 14),Z4186,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1391,Z5361,Z1391,Z1391⟩,⟨Z2323,(R Z5847 u124 124),Z2323,Z2323⟩,⟨(R u121 Z3040 121),Z6973,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4480 u43 43) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R (R Z5455 u43 43) u107 107),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2500,Z6122,Z2500,Z2500⟩,⟨Z3372,Z7235,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3428,Z7337,(R u65 Z21 65)⟩,⟨Z899,Z4536,Z899,Z899⟩,⟨(R u42 Z1729 42),Z5488,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R Z2582 u58 58),Z6214,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u65 Z207 65),Z3690,(R Z7604 u64 64),(R u65 Z207 65)⟩,⟨Z1099,Z4706,Z1099,Z1099⟩,⟨(R Z1945 u46 46),(R (R Z5654 u43 43) u107 107),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2735 53),Z6482,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3862,Z7797,(R u65 Z430 65)⟩,⟨(R u30 Z1299 30),Z5168,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2067,(R (R (R Z5793 u43 43) u107 107) u124 124),Z2067,Z2067⟩,⟨Z2899,(R Z6712 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u78 Z693 78),Z4311,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1447,Z5392,Z1447,Z1447⟩,⟨Z2403,(R Z5872 u124 124),Z2403,Z2403⟩,⟨(R Z3206 u94 94),Z7025,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3495,Z7429,(R u4 (R u1 Z38 1) 4)⟩,⟨Z952,(R (R Z4602 u43 43) u107 107),Z952,Z952⟩,⟨Z1797,Z5524,Z1797,Z1797⟩,⟨Z2639,Z6294,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z268 78),Z3737,Z7662,(R u78 Z268 78)⟩,⟨(R u87 Z1162 87),(R (R Z5079 u43 43) u107 107),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1975,(R Z5684 u124 124),Z1975,Z1975⟩,⟨(R u53 Z2755 53),(R Z6530 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z543 u107 107),Z3885,Z7824,(R Z543 u107 107)⟩,⟨(R Z1339 u94 94),Z5313,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 Z2128 121),(R (R Z5809 u43 43) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2928 57),Z6831,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4358 u124 124),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u30 Z1507 30),(R Z5409 u124 124),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R Z2448 u107 107),(R Z6014 u46 46),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3260,(R Z7078 u46 46),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3574,(R Z7467 u64 64),(R u4 Z146 4)⟩,⟨(R u68 Z999 68),Z4632,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),Z5541,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2674,Z6354,Z2674,Z2674⟩⟩,⟨⟨(R u4 Z340 4),Z3776,Z7698,(R u4 Z340 4)⟩,⟨(R u32 Z1202 32),Z5104,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2011,Z5703,Z2011,Z2011⟩,⟨(R u117 Z2787 117),(R Z6626 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4156 u43 43) u107 107),(R Z7847 u64 64),(R u68 Z586 68)⟩,⟨Z1374,Z5333,Z1374,Z1374⟩,⟨(R (R (R Z2291 u106 106) u107 107) u124 124),Z5831,(R (R (R Z2291 u106 106) u107 107) u124 124),(R (R (R Z2291 u106 106) u107 107) u124 124)⟩,⟨(R u121 Z2979 121),Z6906,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z756 79),Z4400,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u87 Z1594 87),Z5429,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2487,Z6078,Z2487,Z2487⟩,⟨Z3321,Z7190,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3637,(R Z7511 u64 64),(R u68 Z169 68)⟩,⟨(R u117 Z1056 117),Z4678,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1885 53),Z5566,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2705,Z6426,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z379 68),Z3823,(R Z7726 u64 64),(R u68 Z379 68)⟩,⟨(R u57 Z1251 57),Z5140,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2038,(R Z5735 u124 124),Z2038,Z2038⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z6672 u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4258,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u32 Z1395 32),Z5366,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2344,(R Z5854 u124 124),Z2344,Z2344⟩,⟨Z3072,Z6977,Z3072,Z3072⟩⟩,⟨⟨(R u1 Z828 1),Z4494,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5462,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2504,Z6142,Z2504,Z2504⟩,⟨Z3378,Z7243,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3386,Z7273,(R u1 Z8 1)⟩,⟨Z859,Z4506,Z859,Z859⟩,⟨(R u65 Z1692 65),(R (R Z5476 u43 43) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6162,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z174 68),Z3647,Z7559,(R u68 Z174 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4686,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u117 Z1905 117),Z5572,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2717 u124 124),(R Z6446 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u1 Z395 1),Z3830,Z7773,(R u1 Z395 1)⟩,⟨(R u121 Z1271 121),Z5146,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2053,Z5741,Z2053,Z2053⟩,⟨Z2865,(R Z6688 u64 64),Z2865,Z2865⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4280 u43 43) u107 107),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 Z1412 32),Z5371,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2377,Z5859,Z2377,Z2377⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6991 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3446,(R Z7369 u64 64),(R u65 Z26 65)⟩,⟨Z914,Z4550,Z914,Z914⟩,⟨Z1761,(R Z5496 u124 124),Z1761,Z1761⟩,⟨Z2606,Z6234,Z2606,Z2606⟩⟩,⟨⟨(R u65 Z219 65),Z3708,Z7637,(R u65 Z219 65)⟩,⟨(R Z1123 u94 94),Z4720,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1957,Z5662,Z1957,Z1957⟩,⟨(R u117 Z2741 117),Z6502,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u42 Z456 42),Z3874,Z7805,(R u42 Z456 42)⟩,⟨Z1316,Z5173,Z1316,Z1316⟩,⟨Z2077,(R (R Z5798 u43 43) u107 107),Z2077,Z2077⟩,⟨Z2904,(R Z6747 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4324,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1461,Z5397,Z1461,Z1461⟩,⟨(R (R Z2426 u15 15) u43 43),Z5970,(R (R Z2426 u15 15) u43 43),(R (R Z2426 u15 15) u43 43)⟩,⟨(R Z3232 u64 64),(R (R Z7033 u46 46) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3503,Z7437,(R u68 (R u65 Z65 65) 68)⟩,⟨Z967,(R (R (R Z4610 u43 43) u107 107) u124 124),Z967,Z967⟩,⟨(R Z1816 u107 107),(R Z5529 u124 124),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2660,Z6314,Z2660,Z2660⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3753,Z7670,(R (R Z302 u15 15) u23 23)⟩,⟨(R u87 Z1176 87),Z5084,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1984,Z5692,Z1984,Z1984⟩,⟨(R u53 Z2760 53),Z6582,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3966,(R Z7832 u64 64),(R u4 Z555 4)⟩,⟨Z1347,Z5320,Z1347,Z1347⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R Z5814 u43 43) u107 107) u124 124),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R u121 Z2933 121),Z6861,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z745 79),Z4366,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u30 Z1518 30),(R Z5416 u124 124),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2472,Z6030,Z2472,Z2472⟩,⟨Z3298,(R Z7124 u46 46),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3596,(R Z7478 u64 64),(R u4 Z157 4)⟩,⟨(R u68 Z1010 68),Z4642,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),(R (R Z5555 u43 43) u107 107),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2680,Z6378,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z351 4),Z3784,(R Z7704 u64 64),(R u4 Z351 4)⟩,⟨(R u87 Z1215 87),Z5110,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2021,(R (R Z5717 u43 43) u107 107),Z2021,Z2021⟩,⟨(R u53 Z2808 53),Z6646,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z599,Z4172,Z599,Z599⟩,⟨Z1381,Z5339,Z1381,Z1381⟩,⟨Z2310,Z5837,Z2310,Z2310⟩,⟨(R u57 Z3001 57),Z6935,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4416,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z5447,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2492,(R Z6098 u64 64),Z2492,Z2492⟩,⟨Z3341,(R Z7214 u64 64),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3415,(R Z7286 u64 64),(R u1 Z13 1)⟩,⟨Z879,Z4511,Z879,Z879⟩,⟨(R u65 Z1703 65),(R (R Z5480 u43 43) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6178,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z181 1),Z3672,Z7570,(R u1 Z181 1)⟩,⟨Z1079,Z4694,Z1079,Z1079⟩,⟨(R u117 Z1913 117),Z5576,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2724 53),Z6462,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3837,(R Z7786 u64 64),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R (R Z5160 u43 43) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2059,Z5748,Z2059,Z2059⟩,⟨(R Z2881 u64 64),(R (R Z6697 u46 46) u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4296,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1423,(R (R Z5384 u43 43) u107 107),Z1423,Z1423⟩,⟨(R u78 Z2384 78),Z5864,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7010,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3472,(R (R Z7394 u46 46) u64 64),(R u65 Z30 65)⟩,⟨(R Z938 u23 23),(R (R Z4594 u43 43) u107 107),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1765,Z5502,Z1765,Z1765⟩,⟨Z2610,Z6250,Z2610,Z2610⟩⟩,⟨⟨(R Z250 u14 14),Z3725,(R Z7642 u64 64),(R Z250 u14 14)⟩,⟨(R Z1127 u94 94),Z4730,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1965,(R (R Z5675 u43 43) u107 107),Z1965,Z1965⟩,⟨(R u117 Z2747 117),Z6514,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3878,Z7810,(R Z490 u106 106)⟩,⟨Z1329,Z5182,Z1329,Z1329⟩,⟨Z2081,(R (R Z5802 u43 43) u107 107),Z2081,Z2081⟩,⟨Z2908,Z6781,Z2908,Z2908⟩⟩,⟨⟨(R u79 Z733 79),Z4340,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R Z1497 u94 94),Z5402,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2435,Z5984,Z2435,Z2435⟩,⟨Z3237,Z7048,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3534,Z7441,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4615 u43 43) u107 107),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),Z5534,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2665,Z6330,Z2665,Z2665⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z3758,(R Z7677 u64 64),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u87 Z1180 87),Z5088,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1998,Z5696,Z1998,Z1998⟩,⟨(R u117 Z2780 117),(R Z6598 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4133,(R Z7837 u46 46),(R u4 Z563 4)⟩,⟨Z1364,(R Z5324 u124 124),Z1364,Z1364⟩,⟨Z2242,Z5822,Z2242,Z2242⟩,⟨(R u121 Z2938 121),Z6876,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z749 79),Z4380,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u32 Z1557 32),(R (R Z5422 u43 43) u107 107),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6046,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7144 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3615,(R Z7483 u46 46),(R u68 Z162 68)⟩,⟨(R u68 Z1016 68),Z4651,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1862 68),Z5559,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2689,Z6394,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z365 68),Z3795,(R Z7717 u64 64),(R u68 Z365 68)⟩,⟨(R Z1234 u96 96),Z5114,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2026,(R (R (R Z5722 u43 43) u107 107) u124 124),Z2026,Z2026⟩,⟨(R u53 Z2820 53),(R Z6657 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4180 u124 124),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1388,Z5356,Z1388,Z1388⟩,⟨(R Z2320 u46 46),Z5843,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 Z3014 57),Z6959,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z791 79),Z4420,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u32 Z1611 32),(R Z5451 u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2496,Z6110,Z2496,Z2496⟩,⟨Z3355,Z7231,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3424,(R Z7306 u64 64),(R u1 Z17 1)⟩,⟨Z888,Z4524,Z888,Z888⟩,⟨(R u42 Z1720 42),(R Z5485 u124 124),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2573,Z6202,Z2573,Z2573⟩⟩,⟨⟨(R u1 Z193 1),Z3680,Z7586,(R u1 Z193 1)⟩,⟨Z1088,Z4702,Z1088,Z1088⟩,⟨Z1924,(R Z5584 u124 124),Z1924,Z1924⟩,⟨(R u53 Z2729 53),Z6472,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3859,(R Z7790 u64 64),(R u65 Z424 65)⟩,⟨Z1290,(R (R Z5164 u43 43) u107 107),Z1290,Z1290⟩,⟨Z2064,(R (R Z5790 u43 43) u107 107),Z2064,Z2064⟩,⟨Z2891,(R Z6705 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u78 Z687 78),Z4308,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1444 u124 124),(R (R Z5389 u43 43) u107 107),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u78 Z2394 78),Z5868,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3158,(R Z7021 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,Z7426,(R u65 Z34 65)⟩,⟨(R Z943 u23 23),(R (R Z4599 u43 43) u107 107),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1788,Z5508,Z1788,Z1788⟩,⟨Z2623,Z6274,Z2623,Z2623⟩⟩,⟨⟨(R u78 Z256 78),Z3732,Z7657,(R u78 Z256 78)⟩,⟨(R u87 Z1158 87),Z5074,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1972,(R (R Z5679 u43 43) u107 107),Z1972,Z1972⟩,⟨(R u117 Z2752 117),Z6522,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z518 u15 15) u43 43),Z3882,(R Z7819 u46 46),(R (R Z518 u15 15) u43 43)⟩,⟨(R Z1336 u94 94),(R Z5190 u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R (R Z5806 u43 43) u107 107),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u57 Z2920 57),Z6823,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z737 79),Z4352,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5406,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R u79 Z2442 79),Z6002,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3247,Z7075,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3560,(R Z7457 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z4620 u43 43) u107 107),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),Z5538,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2670,(R Z6346 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z334,Z3762,(R (R Z7684 u46 46) u64 64),Z334⟩,⟨(R u32 Z1196 32),Z5095,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2005,Z5700,Z2005,Z2005⟩,⟨(R u117 Z2784 117),(R Z6614 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4146,(R Z7843 u46 46),(R u68 Z577 68)⟩,⟨Z1370,Z5329,Z1370,Z1370⟩,⟨(R Z2267 u43 43),Z5826,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u121 Z2944 121),Z6898,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z753 79),Z4392,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u79 Z1591 79),Z5426,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2484,Z6066,Z2484,Z2484⟩,⟨Z3317,Z7165,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3621,(R Z7500 u64 64),(R u68 Z166 68)⟩,⟨(R u53 Z1041 53),Z4672,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1871,(R Z5563 u124 124),Z1871,Z1871⟩,⟨Z2695,Z6414,Z2695,Z2695⟩⟩,⟨⟨(R u68 Z373 68),Z3803,(R Z7723 u46 46),(R u68 Z373 68)⟩,⟨(R u57 Z1244 57),(R Z5135 u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2030,(R Z5729 u124 124),Z2030,Z2030⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z6669 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4188,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1392,Z5362,Z1392,Z1392⟩,⟨Z2325,Z5848,Z2325,Z2325⟩,⟨Z3060,Z6974,Z3060,Z3060⟩⟩,⟨⟨(R u1 Z819 1),Z4484,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z5456,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2501,Z6126,Z2501,Z2501⟩,⟨Z3373,(R Z7237 u64 64),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3430,Z7338,(R u65 Z22 65)⟩,⟨Z901,Z4538,Z901,Z901⟩,⟨Z1735,Z5489,Z1735,Z1735⟩,⟨(R Z2585 u58 58),(R Z6218 u46 46),(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u65 Z208 65),Z3691,(R Z7617 u64 64),(R u65 Z208 65)⟩,⟨Z1105,Z4707,Z1105,Z1105⟩,⟨Z1947,Z5657,Z1947,Z1947⟩,⟨(R u53 Z2736 53),Z6486,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3863,Z7800,(R u65 Z431 65)⟩,⟨(R u30 Z1300 30),(R Z5169 u124 124),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2070,(R (R Z5794 u43 43) u107 107),Z2070,Z2070⟩,⟨Z2900,Z6716,Z2900,Z2900⟩⟩,⟨⟨(R u78 Z696 78),Z4312,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u30 Z1449 30),Z5393,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2404,Z5954,Z2404,Z2404⟩,⟨(R Z3207 u94 94),(R Z7026 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3496,(R Z7430 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z954 87),(R (R Z4604 u43 43) u107 107),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1803,Z5525,Z1803,Z1803⟩,⟨Z2648,Z6298,Z2648,Z2648⟩⟩,⟨⟨Z270,Z3738,Z7664,Z270⟩,⟨(R u87 Z1163 87),Z5080,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1976,Z5686,Z1976,Z1976⟩,⟨(R u53 Z2756 53),Z6570,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z546,Z3886,(R Z7826 u64 64),Z546⟩,⟨(R Z1340 u94 94),Z5315,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5810 u43 43) u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R u57 Z2929 57) u58 58),(R Z6838 u64 64),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u79 Z741 79),(R Z4359 u124 124),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u30 Z1509 30),Z5411,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2454,Z6018,Z2454,Z2454⟩,⟨Z3261,(R Z7081 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3575,Z7469,(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),Z4634,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),(R (R Z5551 u43 43) u107 107),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2675,Z6358,Z2675,Z2675⟩⟩,⟨⟨(R u4 Z341 4),Z3778,Z7699,(R u4 Z341 4)⟩,⟨(R Z1205 u23 23),(R (R Z5106 u43 43) u107 107),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2012,Z5704,Z2012,Z2012⟩,⟨(R u117 Z2788 117),Z6630,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4158,(R (R Z7850 u46 46) u64 64),(R u68 Z587 68)⟩,⟨Z1375,Z5334,Z1375,Z1375⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),Z5833,(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,⟨(R u121 Z2981 121),Z6912,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z757 79),Z4406,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u79 Z1595 79),Z5430,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2488,Z6082,Z2488,Z2488⟩,⟨Z3323,Z7195,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3639,Z7514,(R u68 Z170 68)⟩,⟨(R u117 Z1058 117),Z4680,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1888 53),Z5568,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2713 u124 124),Z6430,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z384,Z3826,(R Z7727 u46 46),Z384⟩,⟨Z1256,Z5141,Z1256,Z1256⟩,⟨Z2040,Z5736,Z2040,Z2040⟩,⟨(R u117 Z2846 117),(R Z6674 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z631 78),Z4260,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1398,Z5367,Z1398,Z1398⟩,⟨Z2345,Z5855,Z2345,Z2345⟩,⟨(R (R Z3073 u58 58) u64 64),Z6979,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨Z833,Z4496,Z833,Z833⟩,⟨Z1659,Z5463,Z1659,Z1659⟩,⟨Z2505,Z6146,Z2505,Z2505⟩,⟨Z3380,Z7259,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3390,(R Z7277 u64 64),(R u1 Z9 1)⟩,⟨Z864,Z4508,Z864,Z864⟩,⟨(R u65 Z1694 65),(R (R Z5477 u43 43) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6166 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z175,Z3649,(R Z7561 u46 46),Z175⟩,⟨(R u117 Z1067 117),Z4688,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),Z5573,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2718 u124 124),(R Z6448 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u1 Z398 1),Z3831,(R Z7778 u46 46),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R (R Z5157 u43 43) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2055,(R Z5744 u124 124),Z2055,Z2055⟩,⟨Z2866,(R Z6689 u46 46),Z2866,Z2866⟩⟩,⟨⟨(R u79 Z640 79),Z4282,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 Z1413 32),Z5372,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u78 Z2378 78),(R Z5860 u124 124),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7005 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3469,(R Z7387 u64 64),(R u65 Z27 65)⟩,⟨Z915,Z4552,Z915,Z915⟩,⟨(R Z1762 u106 106),Z5498,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2607,Z6238,Z2607,Z2607⟩⟩,⟨⟨Z225,Z3710,Z7638,Z225⟩,⟨(R Z1124 u94 94),(R Z4724 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1959,(R (R Z5672 u43 43) u107 107),Z1959,Z1959⟩,⟨(R u117 Z2742 117),Z6506,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3875,Z7806,(R Z461 u14 14)⟩,⟨Z1317,Z5174,Z1317,Z1317⟩,⟨Z2078,(R (R (R Z5799 u43 43) u107 107) u124 124),Z2078,Z2078⟩,⟨Z2905,Z6752,Z2905,Z2905⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4328,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1473,Z5398,Z1473,Z1473⟩,⟨Z2429,Z5974,Z2429,Z2429⟩,⟨(R Z3233 u64 64),(R Z7035 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3505,Z7438,Z88⟩,⟨Z970,(R (R (R Z4611 u43 43) u107 107) u124 124),Z970,Z970⟩,⟨(R Z1817 u107 107),Z5530,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2661,Z6318,Z2661,Z2661⟩⟩,⟨⟨(R Z303 u15 15),Z3754,(R Z7672 u64 64),(R Z303 u15 15)⟩,⟨(R u87 Z1177 87),(R Z5085 u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1985,Z5693,Z1985,Z1985⟩,⟨(R u53 Z2761 53),Z6590,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4126,(R Z7833 u46 46),(R u4 Z557 4)⟩,⟨Z1349,Z5321,Z1349,Z1349⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R Z5815 u43 43) u107 107) u124 124),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R u121 Z2934 121),(R Z6868 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z746 79),Z4368,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u30 (R Z1525 u14 14) 30),Z5417,(R u30 (R Z1525 u14 14) 30),(R u30 (R Z1525 u14 14) 30)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6034,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3304,(R Z7127 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3601,(R Z7479 u46 46),(R u4 Z158 4)⟩,⟨(R u68 Z1012 68),Z4644,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1857 68),(R (R (R Z5556 u43 43) u107 107) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2681,Z6382,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z352 4),Z3786,Z7707,(R u4 Z352 4)⟩,⟨(R u87 Z1218 87),Z5111,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2023,(R (R Z5718 u43 43) u107 107),Z2023,Z2023⟩,⟨(R u53 Z2809 53),(R Z6650 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z618,Z4174,Z618,Z618⟩,⟨Z1384,Z5352,Z1384,Z1384⟩,⟨(R Z2316 u46 46),Z5838,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u57 Z3003 57),Z6940,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4417,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u32 (R u30 Z1607 30) 32),Z5448,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2493,(R Z6100 u64 64),Z2493,Z2493⟩,⟨Z3351,Z7221,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3417,(R (R Z7289 u46 46) u64 64),(R u1 Z14 1)⟩,⟨Z882,Z4512,Z882,Z882⟩,⟨Z1706,Z5482,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6182,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3674,Z7576,(R u1 Z186 1)⟩,⟨(R u30 Z1081 30),Z4696,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u117 Z1914 117),Z5579,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2725 53),Z6464,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3840,(R Z7787 u46 46),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R (R Z5161 u43 43) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2060,(R Z5750 u124 124),Z2060,Z2060⟩,⟨(R Z2883 u64 64),(R (R Z6698 u46 46) u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z682 78),Z4300,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1441 u96 96),(R (R Z5386 u43 43) u107 107),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2388,Z5865,Z2388,Z2388⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7013,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3475,Z7418,(R u65 Z31 65)⟩,⟨(R Z940 u23 23),(R (R Z4595 u43 43) u107 107),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1771,Z5505,Z1771,Z1771⟩,⟨Z2611,Z6262,Z2611,Z2611⟩⟩,⟨⟨Z251,Z3726,Z7653,Z251⟩,⟨(R Z1128 u94 94),Z4731,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1968,(R (R Z5676 u43 43) u107 107),Z1968,Z1968⟩,⟨(R u117 Z2748 117),(R Z6517 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z493,Z3879,(R Z7811 u64 64),Z493⟩,⟨Z1330,Z5185,Z1330,Z1330⟩,⟨Z2082,(R (R Z5803 u43 43) u107 107),Z2082,Z2082⟩,⟨Z2909,Z6787,Z2909,Z2909⟩⟩,⟨⟨(R u79 Z734 79),Z4344,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R Z1498 u94 94),Z5403,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u79 Z2436 79),Z5986,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3242,(R Z7052 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3550,(R Z7443 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4616 u43 43) u107 107),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),Z5535,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2666,(R Z6334 u46 46),Z2666,Z2666⟩⟩,⟨⟨(R u79 Z322 79),Z3759,Z7679,(R u79 Z322 79)⟩,⟨(R u87 Z1181 87),Z5090,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2000,Z5697,Z2000,Z2000⟩,⟨(R u117 Z2781 117),Z6602,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4134,(R (R Z7839 u46 46) u64 64),(R u4 Z564 4)⟩,⟨Z1366,Z5325,Z1366,Z1366⟩,⟨(R u42 Z2254 42),Z5823,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 Z2939 121),(R Z6877 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4386 u43 43) u107 107),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u32 Z1560 32),Z5423,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2481,Z6050,Z2481,Z2481⟩,⟨(R Z3314 u96 96),Z7155,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3616,(R Z7484 u46 46),(R u68 Z163 68)⟩,⟨Z1023,Z4656,Z1023,Z1023⟩,⟨(R u68 Z1863 68),Z5560,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2690,(R Z6398 u64 64),Z2690,Z2690⟩⟩,⟨⟨(R u68 Z366 68),Z3797,Z7718,(R u68 Z366 68)⟩,⟨Z1235,(R (R Z5129 u43 43) u107 107),Z1235,Z1235⟩,⟨Z2027,(R (R Z5723 u43 43) u107 107),Z2027,Z2027⟩,⟨(R u117 Z2833 117),(R Z6658 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4182,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1389,Z5357,Z1389,Z1389⟩,⟨Z2321,Z5845,Z2321,Z2321⟩,⟨(R u121 Z3036 121),Z6965,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z797 78),Z4472,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u32 Z1612 32),Z5452,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2497,Z6114,Z2497,Z2497⟩,⟨Z3357,Z7232,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3425,Z7335,(R u1 Z18 1)⟩,⟨Z895,Z4528,Z895,Z895⟩,⟨(R u42 Z1723 42),Z5486,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2576,Z6206,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z202 65),Z3684,(R Z7587 u64 64),(R u65 Z202 65)⟩,⟨(R u30 Z1090 30),Z4704,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1937,(R Z5585 u124 124),Z1937,Z1937⟩,⟨(R u53 Z2731 53),Z6474,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3860,(R Z7791 u46 46),(R u65 Z427 65)⟩,⟨(R u30 Z1294 30),Z5166,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2065,(R (R Z5791 u43 43) u107 107),Z2065,Z2065⟩,⟨Z2893,(R Z6706 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z689 78),Z4309,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5390,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R Z2395 u106 106),(R Z5869 u124 124),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R (R (R Z3179 u46 46) u58 58) u64 64),Z7022,(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3491,Z7427,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z948 87),(R (R Z4600 u43 43) u107 107),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R Z1789 u43 43),Z5521,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2634,(R Z6278 u46 46),Z2634,Z2634⟩⟩,⟨⟨(R u78 Z262 78),Z3733,(R Z7659 u64 64),(R u78 Z262 78)⟩,⟨(R u87 Z1160 87),Z5076,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1973,Z5681,Z1973,Z1973⟩,⟨Z2753,Z6526,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z525 79),Z3883,Z7821,(R u79 Z525 79)⟩,⟨(R Z1337 u94 94),(R Z5191 u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u57 Z2102 57),(R (R Z5807 u43 43) u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2921 57),Z6824,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z738 79),Z4354,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5407,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u79 Z2443 79),Z6006,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3258,Z7076,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3566,(R Z7460 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z989 4),Z4626,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),(R Z5539 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2671,(R Z6348 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R u4 Z335 4),Z3763,(R Z7686 u64 64),(R u4 Z335 4)⟩,⟨(R u32 Z1197 32),Z5101,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2008,Z5701,Z2008,Z2008⟩,⟨(R u117 Z2785 117),Z6618,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4148,(R Z7844 u46 46),(R u68 Z580 68)⟩,⟨Z1372,(R (R Z5331 u43 43) u107 107),Z1372,Z1372⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),Z5827,(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,⟨(R u121 Z2945 121),(R Z6900 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z754 79),Z4396,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1592,Z5427,Z1592,Z1592⟩,⟨Z2485,Z6070,Z2485,Z2485⟩,⟨Z3318,(R Z7167 u46 46),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3629,Z7504,(R u68 Z167 68)⟩,⟨(R Z1044 u23 23),Z4674,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u53 Z1874 53),Z5564,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2699,Z6418,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z377 68),Z3805,Z7724,(R u68 Z377 68)⟩,⟨(R u57 Z1248 57),Z5137,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2032,Z5730,Z2032,Z2032⟩,⟨(R u117 Z2843 117),(R Z6670 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4254,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1393,(R (R Z5364 u43 43) u107 107),Z1393,Z1393⟩,⟨Z2334,Z5852,Z2334,Z2334⟩,⟨Z3061,Z6975,Z3061,Z3061⟩⟩,⟨⟨(R u1 Z823 1),Z4488,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5458,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2502,Z6134,Z2502,Z2502⟩,⟨Z3375,Z7241,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3441,Z7340,(R u65 Z23 65)⟩,⟨Z908,Z4540,Z908,Z908⟩,⟨Z1744,(R Z5491 u124 124),Z1744,Z1744⟩,⟨Z2600,Z6226,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z212 65),Z3692,(R Z7622 u64 64),(R u65 Z212 65)⟩,⟨Z1108,Z4708,Z1108,Z1108⟩,⟨(R Z1948 u46 46),Z5659,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2737 117),(R Z6490 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z436,Z3866,(R Z7802 u64 64),Z436⟩,⟨Z1302,Z5170,Z1302,Z1302⟩,⟨Z2071,(R (R Z5795 u43 43) u107 107),Z2071,Z2071⟩,⟨Z2901,Z6725,Z2901,Z2901⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4314,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u30 Z1450 30),(R Z5394 u124 124),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2409,Z5958,Z2409,Z2409⟩,⟨(R Z3208 u94 94),Z7028,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3498,Z7431,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z956 87),(R (R Z4606 u43 43) u107 107),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R Z1813 u107 107),Z5526,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2649,Z6302,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z274 78),Z3739,(R Z7666 u64 64),(R u78 Z274 78)⟩,⟨(R u87 Z1164 87),Z5081,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1977,Z5689,Z1977,Z1977⟩,⟨(R u53 Z2757 53),Z6574,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3914,(R Z7827 u46 46),(R u4 Z548 4)⟩,⟨Z1341,Z5316,Z1341,Z1341⟩,⟨(R u42 Z2138 42),(R (R (R Z5811 u43 43) u107 107) u124 124),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2930 121),(R Z6852 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4360 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5412 u124 124),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2459,Z6022,Z2459,Z2459⟩,⟨Z3263,Z7112,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3581,(R Z7473 u64 64),(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),Z4636,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),(R (R Z5552 u43 43) u107 107),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2677,Z6366,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z345 4),Z3780,Z7700,(R u4 Z345 4)⟩,⟨(R u87 Z1209 87),Z5107,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2014,(R Z5705 u124 124),Z2014,Z2014⟩,⟨(R u117 Z2789 117),Z6634,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4160,(R (R Z7851 u46 46) u64 64),(R u68 Z589 68)⟩,⟨Z1376,Z5335,Z1376,Z1376⟩,⟨(R (R Z2293 u107 107) u124 124),Z5834,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6916 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z758,Z4408,Z758,Z758⟩,⟨(R u87 (R u79 Z1596 79) 87),Z5443,(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨Z2489,(R Z6086 u46 46),Z2489,Z2489⟩,⟨Z3331,Z7196,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3641,(R Z7542 u46 46),(R u68 Z171 68)⟩,⟨(R u117 Z1059 117),(R Z4682 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1891 53),(R Z5569 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2714 u124 124),(R Z6434 u46 46),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z387,Z3827,(R Z7728 u46 46),Z387⟩,⟨(R u121 Z1265 121),Z5142,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2044,Z5738,Z2044,Z2044⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6678,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u78 Z633 78),Z4271,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1399 32),Z5368,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2346,Z5856,Z2346,Z2346⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z6981 u64 64),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4498,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R (R Z5473 u43 43) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2506,Z6150,Z2506,Z2506⟩,⟨Z3382,(R Z7261 u46 46),Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36998 ok36998)
