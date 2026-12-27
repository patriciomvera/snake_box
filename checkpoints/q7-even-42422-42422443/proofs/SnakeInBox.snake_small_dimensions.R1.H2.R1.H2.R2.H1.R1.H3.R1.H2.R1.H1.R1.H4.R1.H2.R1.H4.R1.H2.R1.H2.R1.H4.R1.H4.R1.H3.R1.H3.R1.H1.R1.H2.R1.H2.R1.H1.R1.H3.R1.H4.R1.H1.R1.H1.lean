import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s36105 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375461) (lf 90117) (lf 90117)) (node (lf 55528894275619) (lf 837768497341087796) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026932878448541828) (lf 8855473106447699329120) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789388457) (lf 14765162516) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1384593) (lf 139646432673799) (lf 1384593) (lf 1384593)) (node (lf 12684976293) (lf 123156980039726) (lf 12684976293) (lf 12684976293)) (node (lf 112713566560397) (lf 1022408385884373028) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372026984762097385646) (lf 107762877497376) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 792721505079378060) (lf 17046757502) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 3959840803) (lf 8486466143189543338036) (lf 3959840803) (lf 3959840803)) (node (lf 52232775720983) (lf 7231790286609372577804) (lf 52232775720983) (lf 52232775720983)) (node (lf 1121530463204868280) (lf 12348801080) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 102815008776331) (lf 963865983540641820) (lf 102815008776331) (lf 102815008776331)) (node (lf 103916399648923) (lf 8855355991966666555450) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101296856) (lf 8560081961807954444302) (lf 15101296856) (lf 15101296856)) (node (lf 3309861) (lf 15570108510) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1138823) (lf 3441009) (lf 1138823) (lf 1138823)) (node (lf 10846892702916925472774) (lf 16644292728) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 118211393151171) (lf 1022408384273760268) (lf 118211393151171) (lf 118211393151171)) (node (lf 811051) (lf 103364159832086) (lf 811051) (lf 811051))) (node (node (lf 11476787339) (lf 1035923580733145134) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877965000844) (lf 8855355985369596788782) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 52232104501263) (lf 1022418282294476848) (lf 52232104501263) (lf 52232104501263)) (node (lf 811059) (lf 96768029491236) (lf 811059) (lf 811059))) (node (node (lf 1946361877) (lf 963883575726948357) (lf 1946361877) (lf 1946361877)) (node (lf 11363464594523139899412) (lf 113262180548666) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1108004270018969750) (lf 720652911562194956) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 140204243271870) (lf 990910677894496316) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10478020867438799962132) (lf 15301640220) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1548469) (lf 8486529196882861523002) (lf 1548469) (lf 1548469)) (node (lf 134705812644037) (lf 9530114062) (lf 134705812644037) (lf 134705812644037)) (lf 3506485))) (node (node (node (lf 1220741) (lf 3391869) (lf 1220741) (lf 1220741)) (node (lf 3825541157) (lf 1080977170870698062) (lf 3825541157) (lf 3825541157)) (node (lf 5973352521) (lf 1022408384810631188) (lf 5973352521) (lf 5973352521)) (node (lf 925805) (lf 103364428267546) (lf 925805) (lf 925805))) (node (node (lf 9961448974183116652550) (lf 1116991671687872519) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403519221927) (lf 9372026949020989390894) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192783) (lf 15235268670) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443547829) (lf 104464745218086) (lf 16443547829) (lf 16443547829))) (node (node (lf 711652314142883974) (lf 1026943867054456839) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9002857885867424759956) (lf 117661569302606) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136904298930329) (lf 104463000387596) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260685) (lf 891820483728162884) (lf 3260685) (lf 3260685))) (node (node (lf 855771900802154638) (lf 1035940071326973980) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819308705) (lf 8855464088253328293964) (lf 12819308705) (lf 12819308705)) (node (lf 135805324288199) (lf 7010483405318030360596) (lf 135805324288199) (lf 135805324288199)) (lf 3227973))) (node (node (node (lf 598021) (lf 98965106622492) (lf 598021) (lf 598021)) (node (lf 1400875) (lf 1144040759793533030) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 124804636852246) (lf 13758980291) (lf 13758980291)) (node (lf 8523735143) (lf 91270202834976) (lf 8523735143) (lf 8523735143))) (node (node (lf 1140973581) (lf 14362001415) (lf 1140973581) (lf 1140973581)) (node (lf 1450159) (lf 8855274923874838855732) (lf 1450159) (lf 1450159)) (node (lf 680003) (lf 14496325720) (lf 680003) (lf 680003)) (node (lf 2039929) (lf 11811815472) (lf 2039929) (lf 2039929))) (node (node (lf 10268893333) (lf 1144050653250650117) (lf 10268893333) (lf 10268893333)) (node (lf 136901614280857) (lf 136354475212896) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332690001999) (lf 8559955861018387841038) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326231) (lf 120959567380550) (lf 3326231) (lf 3326231))) (node (node (lf 15100813465) (lf 1035953265466703900) (lf 15100813465) (lf 15100813465)) (node (lf 14161584323) (lf 8486529207877977800782) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738633) (lf 101165002326036) (lf 66527500738633) (lf 66527500738633)) (lf 3424597)))) (node (node (node (node (lf 155655) (lf 3506533) (lf 155655) (lf 155655)) (node (lf 10773348927599102173188) (lf 1026919681690992692) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 56630687899719) (lf 9372026976508780085344) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803241) (lf 6789122477532624715798) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1646761) (lf 1294469) (lf 1646761) (lf 1646761)) (node (lf 11879620749) (lf 136351119769646) (lf 11879620749) (lf 11879620749)) (node (lf 1062970472097464516) (lf 1022424878559035428) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13577312605488510992432) (lf 87967239110688) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812127763) (lf 1026922976333217797) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 8855446060660679245876) (lf 12148170899) (lf 12148170899)) (node (lf 103367511405016791359471638) (lf 666609716973174796) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 25502253116) (lf 104466221613116) (lf 25502253116) (lf 25502253116))) (node (node (lf 12550627467) (lf 12080021532) (lf 12550627467) (lf 12550627467)) (node (lf 855787295844221082) (lf 8265069188806141919290) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709823844512) (lf 101164599672846) (lf 123709823844512) (lf 123709823844512)) (lf 3227943))) (node (node (node (lf 1204363) (lf 3424627) (lf 1204363) (lf 1204363)) (node (lf 127005338427555) (lf 1116994972773449786) (lf 127005338427555) (lf 127005338427555)) (node (lf 7896134315035445444742) (lf 1022435872064864268) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941731) (lf 10066984982) (lf 1941731) (lf 1941731))) (node (node (lf 7453250302387237781643) (lf 12080021509) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 8486430111093989425198) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644899552838074382) (lf 1022420481854636088) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007267) (lf 103365099356196) (lf 2007267) (lf 2007267))) (node (node (lf 83572884127876) (lf 1117005965339246597) (lf 83572884127876) (lf 83572884127876)) (node (lf 103915996995749) (lf 126456320278586) (lf 103915996995749) (lf 103915996995749)) (node (lf 8120901719) (lf 990882087370522636) (lf 8120901719) (lf 8120901719)) (node (lf 3293443) (lf 14765490236) (lf 3293443) (lf 3293443))) (node (node (lf 88521357615247) (lf 17046683676) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819325087) (lf 9150666026733141884986) (lf 12819325087) (lf 12819325087)) (node (lf 9003074085041039229124) (lf 9530228750) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227961))) (node (node (node (lf 188423) (lf 3506557) (lf 188423) (lf 188423)) (node (lf 7046897705) (lf 1026938373388664918) (lf 7046897705) (lf 7046897705)) (node (lf 14564270279) (lf 124804502519828) (lf 14564270279) (lf 14564270279)) (node (lf 893005) (lf 1044919782925271066) (lf 893005) (lf 893005))) (node (node (lf 96217938927759) (lf 1144013270459334708) (lf 96217938927759) (lf 96217938927759)) (node (lf 7010555477762724118670) (lf 117659824472116) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843418185) (lf 124807857963078) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147495) (lf 11140841510) (lf 8121147495) (lf 8121147495))) (node (node (lf 963857191810515078) (lf 1144037459580928096) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1515577) (lf 131955220676686) (lf 1515577) (lf 1515577)) (node (lf 1117012018962432152) (lf 107761535320076) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3260687) (lf 107758448410692) (lf 3260687) (lf 3260687))) (node (node (lf 53328528777233) (lf 1008919572671741980) (lf 53328528777233) (lf 53328528777233)) (node (lf 12685025441) (lf 9150666036628746534988) (lf 12685025441) (lf 12685025441)) (node (lf 9076870068535266394278) (lf 720657310548230164) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260743))) (node (node (node (lf 335897) (lf 1105948) (lf 335897) (lf 335897)) (node (lf 10994520702000933650442) (lf 98967723868206) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1695947) (lf 1022420479841370138) (lf 1695947) (lf 1695947)) (node (lf 8523735087) (lf 96767761055776) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731789) (lf 15301640197) (lf 2214731789) (lf 2214731789)) (node (lf 11879702673) (lf 8265060178308352278580) (lf 11879702673) (lf 11879702673)) (node (lf 14430134419) (lf 1859678) (lf 14430134419) (lf 14430134419)) (node (lf 1693419988264353848) (lf 11811930160) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 10805780629) (lf 1294364) (lf 10805780629) (lf 10805780629)) (node (lf 1531963) (lf 136354743648356) (lf 1531963) (lf 1531963)) (node (lf 1576312652513853518) (lf 82472901722126) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3277083) (lf 118753564754000) (lf 3277083) (lf 3277083))) (node (node (lf 2617548835) (lf 1080990361923141660) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 8855446079352376918102) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 846758100114833428) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227993)))) (node (node (node (node (lf 286739) (lf 3228009) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 12483543098) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821732469624815622) (lf 9372026978707803340900) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150634525732254580904) (lf 91269531746326) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2885787659) (lf 113260301967438) (lf 2885787659) (lf 2885787659)) (node (lf 15906250893) (lf 8264979110216524578862) (lf 15906250893) (lf 15906250893)) (node (lf 1062970472097415308) (lf 1022413883576811558) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1085498367919587504) (lf 120957017243680) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14161191059) (lf 1144016568860000314) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 9371972909123995729972) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 6493947545257412608012) (lf 119311441649815) (lf 119311441649815)) (node (lf 1720444884563640382) (lf 107764756545596) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 33537319477275) (lf 1080962874132037660) (lf 33537319477275) (lf 33537319477275)) (node (lf 1548349) (lf 9371873833230728282170) (lf 1548349) (lf 1548349)) (node (lf 1892579) (lf 103363622961166) (lf 1892579) (lf 1892579)) (lf 3359023))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 1035923583082487942) (lf 1026932875830526028) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1646665) (lf 1022413881966198798) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 10067099670) (lf 1958091) (lf 1958091))) (node (node (lf 9887580933094851559428) (lf 927840484519739397) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 34637770743847) (lf 8855401021365870575662) (lf 34637770743847) (lf 34637770743847)) (node (lf 113813011087502) (lf 1044959920468590648) (lf 113813011087502) (lf 113813011087502)) (node (lf 2023635) (lf 11006623780) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 1035945571099918422) (lf 1237015) (lf 1237015)) (node (lf 134702859493557) (lf 113263388508236) (lf 134702859493557) (lf 134702859493557)) (node (lf 8120901657) (lf 792710505600253964) (lf 8120901657) (lf 8120901657)) (node (lf 3178761) (lf 990899682912272446) (lf 3178761) (lf 3178761))) (node (node (lf 105014166282383) (lf 1008908577555300380) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325151) (lf 8486430127586663841868) (lf 17114325151) (lf 17114325151)) (node (lf 9003074083391570215076) (lf 82473304375316) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359035))) (node (node (node (lf 1237127) (lf 3408255) (lf 1237127) (lf 1237127)) (node (lf 15637749927) (lf 1144031963700510806) (lf 15637749927) (lf 15637749927)) (node (lf 15638143177) (lf 9932922900) (lf 15638143177) (lf 15638143177)) (node (lf 15906676941) (lf 14765211674) (lf 15906676941) (lf 15906676941))) (node (node (lf 113811198697611) (lf 12483354682) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781505959783715618958) (lf 131953475846196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192777) (lf 15235334214) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798679) (lf 846773493277622320) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410071) (lf 1117018060839911524) (lf 3825410071) (lf 3825410071)) (node (lf 1405189058262892568) (lf 125358687682646) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 14832722075) (lf 120955675066380) (lf 14832722075) (lf 14832722075)) (node (lf 3227925) (lf 118760409858116) (lf 3227925) (lf 3227925))) (node (node (lf 1297089471455658000) (lf 1117005965339246620) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 104466222612640) (lf 8412679181188222074958) (lf 104466222612640) (lf 104466222612640)) (node (lf 62129454243941) (lf 990882087907393556) (lf 62129454243941) (lf 62129454243941)) (lf 3359055))) (node (node (node (lf 1253511) (lf 112159246352412) (lf 1253511) (lf 1253511)) (node (lf 1400971) (lf 8486313017503677579310) (lf 1400971) (lf 1400971)) (node (lf 1679437) (lf 1044959918455324698) (lf 1679437) (lf 1679437)) (node (lf 16175194319) (lf 7010609512704666730528) (lf 16175194319) (lf 16175194319))) (node (node (lf 5436088337) (lf 15436128358) (lf 5436088337) (lf 5436088337)) (node (lf 16174686377) (lf 7896134304032744914996) (lf 16174686377) (lf 16174686377)) (node (lf 5973254165) (lf 639588118269378572) (lf 5973254165) (lf 5973254165)) (node (lf 136905641238745) (lf 104465953177656) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14563942553) (lf 117658348077084) (lf 14563942553) (lf 14563942553)) (node (lf 34638576115755) (lf 139653412798566) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690018337) (lf 720654011073822734) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178785) (lf 1802320) (lf 3178785) (lf 3178785))) (node (node (lf 11208532131) (lf 1144050653250650140) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 9371972927815693402198) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608659657) (lf 104463537258516) (lf 128108608659657) (lf 128108608659657)) (lf 3244383)))) (node (node (node (node (lf 1138821) (lf 3457387) (lf 1138821) (lf 1138821)) (node (lf 15369412773) (lf 15033679968) (lf 15369412773) (lf 15369412773)) (node (lf 127007083520195) (lf 1022398488668962828) (lf 127007083520195) (lf 127007083520195)) (node (lf 893027) (lf 7305757412386998288406) (lf 893027) (lf 893027))) (node (node (lf 10403029131) (lf 136350046027781) (lf 10403029131) (lf 10403029131)) (node (lf 15906349197) (lf 7600977388355065577518) (lf 15906349197) (lf 15906349197)) (node (lf 52232238784583) (lf 124805710479398) (lf 52232238784583) (lf 52232238784583)) (node (lf 974947) (lf 91270471270436) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 1026932874287022156) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286613) (lf 9150666023434607001652) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108004270019068102) (lf 84671790792716) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17114775790) (lf 108864268189756) (lf 17114775790) (lf 17114775790))) (node (node (lf 18143888187405) (lf 13690830876) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094074909) (lf 9150548933142830039098) (lf 4094074909) (lf 4094074909)) (node (lf 57731139018789) (lf 882783597659455502) (lf 57731139018789) (lf 57731139018789)) (lf 3244337))) (node (node (node (lf 172037) (lf 3473785) (lf 172037) (lf 172037)) (node (lf 3288670247) (lf 963883580558852174) (lf 3288670247) (lf 3288670247)) (node (lf 7047028807) (lf 15234875406) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 87971265249306) (lf 1663147) (lf 1663147))) (node (node (lf 13758472331) (lf 1026919677798285317) (lf 13758472331) (lf 13758472331)) (node (lf 97318524510375) (lf 9371954891426951331886) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071970524325265550) (lf 1022435875286089788) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1728691) (lf 96768163708966) (lf 1728691) (lf 1728691))) (node (node (lf 1252047976952643590) (lf 1144031962022789206) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 103915996881045) (lf 126457528238156) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622509721) (lf 7010609501709550452748) (lf 123709622509721) (lf 123709622509721)) (node (lf 3293449) (lf 990910678028714046) (lf 3293449) (lf 3293449))) (node (node (lf 105014031999119) (lf 927853678659469340) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819341497) (lf 9150548943038434689100) (lf 12819341497) (lf 12819341497)) (node (lf 108203214782563847118798886) (lf 990876590349172756) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3350935))) (node (node (node (lf 204807) (lf 8925708295) (lf 204807) (lf 204807)) (node (lf 12416589993) (lf 1080989265498603620) (lf 12416589993) (lf 12416589993)) (node (lf 5167996939) (lf 1022418280549646358) (lf 5167996939) (lf 5167996939)) (node (lf 7584211047) (lf 6789149504627947126816) (lf 7584211047) (lf 7584211047))) (node (node (lf 7600842263877932630150) (lf 13825515598) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1369121227842846736) (lf 7600896326860307644468) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 101553901350691461298454544) (lf 127558583386192) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114783975) (lf 107763951239216) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972893717) (lf 1080990363332509798) (lf 5972893717) (lf 5972893717)) (node (lf 12416622761) (lf 139652339056726) (lf 12416622761) (lf 12416622761)) (node (lf 120960373571738) (lf 127552744914956) (lf 120960373571738) (lf 120960373571738)) (node (lf 3211543) (lf 127556503011396) (lf 3211543) (lf 3211543))) (node (node (lf 123705863954585) (lf 1117010363385823260) (lf 123705863954585) (lf 123705863954585)) (node (lf 1597507) (lf 8412724217184495861838) (lf 1597507) (lf 1597507)) (node (lf 62129454243881) (lf 6936768486617095995412) (lf 62129454243881) (lf 62129454243881)) (lf 3244369))) (node (node (node (lf 1253509) (lf 131950321729564) (lf 1253509) (lf 1253509)) (node (lf 12550758539) (lf 102266258800686) (lf 12550758539) (lf 12550758539)) (node (lf 12249124497688531386436) (lf 891800693793931296) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040911023) (lf 8560136014899087638560) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456911) (lf 16643981319) (lf 11879456911) (lf 11879456911)) (node (lf 16174686377) (lf 8855364995867386429492) (lf 16174686377) (lf 16174686377)) (node (lf 186922882859028) (lf 5903624713299868942348) (lf 186922882859028) (lf 186922882859028)) (node (lf 1121531563521933496) (lf 972878680890736696) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10404224881745549475850) (lf 131951999451164) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 11584825526706189451290) (lf 7600977394952135344186) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1585320401457315872) (lf 90169483231246) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326241) (lf 14496284760) (lf 3326241) (lf 3326241))) (node (node (lf 12013854883) (lf 1035923582410866734) (lf 12013854883) (lf 12013854883)) (node (lf 125907840344261) (lf 9372062999808240975958) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835915977) (lf 81370169344020) (lf 136904835915977) (lf 136904835915977)) (lf 3375457))))) (node (node (node (node (node (lf 155653) (lf 3391845) (lf 155653) (lf 155653)) (node (lf 10773132748219717271556) (lf 918833290633904180) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1026932878649892996) (lf 9150621011627589025888) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136904835899593) (lf 9932881940) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1646737) (lf 95668115906606) (lf 1646737) (lf 1646737)) (node (lf 11476967565) (lf 125356003328046) (lf 11476967565) (lf 11476967565)) (node (lf 121509793849485) (lf 1022413883442593828) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 891800692518862880) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 918836583665713157) (lf 1204243) (lf 1204243)) (node (lf 3959840787) (lf 8855401024664405458996) (lf 3959840787) (lf 3959840787)) (node (lf 48934106488855) (lf 7305577262904345001996) (lf 48934106488855) (lf 48934106488855)) (node (lf 3113068) (lf 127555697705016) (lf 3113068) (lf 3113068))) (node (node (lf 10671579275) (lf 1008901980485435420) (lf 10671579275) (lf 10671579275)) (node (lf 103916399583387) (lf 9150503897146556252218) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709823844512) (lf 96766553096206) (lf 123709823844512) (lf 123709823844512)) (lf 3326245))) (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 17046945918) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007486173379) (lf 1022418279878557708) (lf 127007486173379) (lf 127007486173379)) (node (lf 614443) (lf 104463671476246) (lf 614443) (lf 614443))) (node (node (lf 13624270987) (lf 1116988373152940037) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877562298508) (lf 9150503890549486485550) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 100949364644900102929465414) (lf 124806381568048) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 679987) (lf 7010591500505180471332) (lf 679987) (lf 679987))) (node (node (lf 3557007381) (lf 963883575726948359) (lf 3557007381) (lf 3557007381)) (node (lf 103916265447603) (lf 117660227125306) (lf 103916265447603) (lf 103916265447603)) (node (lf 1108003719927611542) (lf 990879888347234316) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162371) (lf 972880879913992252) (lf 3162371) (lf 3162371))) (node (node (lf 10478020867438799962124) (lf 15435874332) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564735) (lf 8855464078357723643962) (lf 1564735) (lf 1564735)) (node (lf 128108474179749) (lf 972855591146553358) (lf 128108474179749) (lf 128108474179749)) (lf 3522869))) (node (node (node (lf 1351813) (lf 3416479) (lf 1351813) (lf 1351813)) (node (lf 7046766629) (lf 1117005967889727566) (lf 7046766629) (lf 7046766629)) (node (lf 7047094345) (lf 1022418280415428628) (lf 7047094345) (lf 7047094345)) (node (lf 7584194637) (lf 104463939911706) (lf 7584194637) (lf 7584194637))) (node (node (lf 9961593089371192508422) (lf 1144013269854748677) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 105015240155279) (lf 102266661453876) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750412305) (lf 124807723745348) (lf 53331750412305) (lf 53331750412305)) (node (lf 136355885383860) (lf 11140726822) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 7895918115861830975622) (lf 1026943869403299936) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002839869819446395028) (lf 123159127523406) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867454570696) (lf 882782498147827724) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3162383) (lf 891820484667686980) (lf 3162383) (lf 3162383))) (node (node (lf 855771350710796430) (lf 1080976068271767580) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819243169) (lf 9150611993433217990732) (lf 12819243169) (lf 12819243169)) (node (lf 128108608413863) (lf 7305631310497920057364) (lf 128108608413863) (lf 128108608413863)) (lf 3293509))) (node (node (node (lf 204817) (lf 229381) (lf 204817) (lf 204817)) (node (lf 3959808043) (lf 1117024659587399792) (lf 3959808043) (lf 3959808043)) (node (lf 1679563) (lf 15234940950) (lf 1679563) (lf 1679563)) (node (lf 7449927759) (lf 6936768493214165762080) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731791) (lf 14362402902) (lf 2214731791) (lf 2214731791)) (node (lf 16174686383) (lf 9150422829054728552500) (lf 16174686383) (lf 16174686383)) (node (lf 679955) (lf 15235481688) (lf 679955) (lf 679955)) (node (lf 66527500640313) (lf 972874282844225584) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805780631) (lf 1144050653720461432) (lf 10805780631) (lf 10805780631)) (node (lf 16711622825) (lf 139653010145376) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701911) (lf 81373390077966) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162395) (lf 14765572166) (lf 3162395) (lf 3162395))) (node (node (lf 15100813457) (lf 1080989262411497500) (lf 15100813457) (lf 15100813457)) (node (lf 13624729795) (lf 9371981930616901648462) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738601) (lf 7010609506107596963860) (lf 66527500738601) (lf 66527500738601)) (lf 3490133)))) (node (node (node (node (lf 155659) (lf 3359079) (lf 155659) (lf 155659)) (node (lf 11342749859) (lf 1080962877219536948) (lf 11342749859) (lf 11342749859)) (node (lf 56630687948871) (lf 9372063005305799114848) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150666052579048063176) (lf 990879889018322966) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7379454317793767374980) (lf 1294343) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 15906250917) (lf 139649654702126) (lf 15906250917) (lf 15906250917)) (node (lf 990904631520952460) (lf 124805576261668) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13577312605488510795824) (lf 10738073632) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10134659219) (lf 1026922978548154426) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 8486529193584326639668) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748167) (lf 81373255860236) (lf 119311441748167) (lf 119311441748167)) (node (lf 25502253116) (lf 882808886426894396) (lf 25502253116) (lf 25502253116))) (node (node (lf 837756402512576650) (lf 963869282075574300) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 855787295844155546) (lf 8412643141396086767674) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 827491) (lf 846754800640425998) (lf 827491) (lf 827491)) (lf 3260711))) (node (node (node (lf 1335435) (lf 3506547) (lf 1335435) (lf 1335435)) (node (lf 783718705347707014) (lf 1144016570537721914) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486430125394151096454) (lf 124803965763596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941707) (lf 972859989193064470) (lf 1941707) (lf 1941707))) (node (node (lf 1155085) (lf 12080685108) (lf 1155085) (lf 1155085)) (node (lf 34637904994343) (lf 9150512897748741242926) (lf 34637904994343) (lf 34637904994343)) (node (lf 113813078204559) (lf 1022425979412856888) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007251) (lf 108862657576996) (lf 2007251) (lf 2007251))) (node (node (lf 810731505810817156) (lf 1144027563976278094) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 99517816152213) (lf 131953878499386) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769431) (lf 990883186882166796) (lf 66526963769431) (lf 66526963769431)) (node (lf 3416479) (lf 1044938474623057980) (lf 3416479) (lf 3416479))) (node (node (lf 105014166282395) (lf 918836583665713180) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325179) (lf 9372026955618059157562) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229092) (lf 127552879132686) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3277113))) (node (node (node (lf 319495) (lf 3539325) (lf 319495) (lf 319495)) (node (lf 11342766245) (lf 1035945572643422294) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 1022435872601735188) (lf 15638012103) (lf 15638012103)) (node (lf 16175177957) (lf 10335420442) (lf 16175177957) (lf 16175177957))) (node (node (lf 113810124972175) (lf 12482723845) (lf 113810124972175) (lf 113810124972175)) (node (lf 8781505959783715651750) (lf 123157382692916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192781) (lf 1022435875957178438) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147479) (lf 127554489745446) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253401) (lf 1035953267547095140) (lf 1253401) (lf 1253401)) (node (lf 66524279119913) (lf 136353267253326) (lf 66524279119913) (lf 66524279119913)) (node (lf 9150593986187843141784) (lf 990900779068473356) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3293455) (lf 1044942872669454404) (lf 3293455) (lf 3293455))) (node (node (lf 1297054836503805968) (lf 1026933971449659420) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12416589985) (lf 9372026965513663807564) (lf 12416589985) (lf 12416589985)) (node (lf 9076843046387410583718) (lf 87970862596116) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342663))) (node (node (node (lf 598057) (lf 102258473926661) (lf 598057) (lf 598057)) (node (lf 1433771) (lf 6862999539014284247086) (lf 1433771) (lf 1433771)) (node (lf 13893197963) (lf 1022425977399590938) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 990893083829141536) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473613) (lf 15301910628) (lf 3288473613) (lf 3288473613)) (node (lf 16174686383) (lf 8855355988668131672116) (lf 16174686383) (lf 16174686383)) (node (lf 1728707) (lf 15571116136) (lf 1728707) (lf 1728707)) (node (lf 1693419987324829752) (lf 127555160834096) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 12416393365) (lf 102265185058844) (lf 12416393365) (lf 12416393365)) (node (lf 34638710399027) (lf 139653278580836) (lf 34638710399027) (lf 34638710399027)) (node (lf 12913288357932668993614) (lf 8559982882616152113166) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3440925) (lf 1044953867785797712) (lf 3440925) (lf 3440925))) (node (node (lf 2885984291) (lf 1117019159478976540) (lf 2885984291) (lf 2885984291)) (node (lf 5167980613) (lf 9150593984532266614870) (lf 5167980613) (lf 5167980613)) (node (lf 108807751488355205487591464) (lf 8560136008302017871892) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3277145)))) (node (node (node (node (lf 548883) (lf 3342697) (lf 548883) (lf 548883)) (node (lf 12148088997) (lf 13691502668) (lf 12148088997) (lf 12148088997)) (node (lf 98531217821735768226848774) (lf 9372063007504822370404) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9150666052579047833768) (lf 96767089967126) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5033271307) (lf 117658348077061) (lf 5033271307) (lf 5033271307)) (node (lf 12684927117) (lf 8412553062806469427246) (lf 12684927117) (lf 12684927117)) (node (lf 1695823) (lf 1022418281623388198) (lf 1695823) (lf 1695823)) (node (lf 132507124990128) (lf 14765260832) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10403111059) (lf 927853678659469319) (lf 10403111059) (lf 10403111059)) (node (lf 31339638579221) (lf 8855473082258443518004) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415255) (lf 6936669403027247153164) (lf 135804250415255) (lf 135804250415255)) (node (lf 1720444884563509310) (lf 891816085681651772) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 15944730714125) (lf 1116991671687872540) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064504349) (lf 8265105217603160948794) (lf 33539064504349) (lf 33539064504349)) (node (lf 1859779) (lf 8560145012202737745934) (lf 1859779) (lf 1859779)) (lf 3457327))) (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 1035940075085283404) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899528773) (lf 124804099866638) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 127553416003606) (lf 1958059) (lf 1958059))) (node (node (lf 81000833945388945089052676) (lf 927840484519739399) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637770743823) (lf 9150548926545760272430) (lf 34637770743823) (lf 34637770743823)) (node (lf 1071970524325265550) (lf 15235219512) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023603) (lf 127554355527716) (lf 2023603) (lf 2023603))) (node (node (lf 1252013892092182534) (lf 1080981567239487574) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 101716973625493) (lf 117661435084876) (lf 101716973625493) (lf 101716973625493)) (node (lf 103972048137830297584074776) (lf 990888684440387596) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3211529) (lf 107764890763326) (lf 3211529) (lf 3211529))) (node (node (lf 87421577519247) (lf 1026922976333217820) (lf 87421577519247) (lf 87421577519247)) (node (lf 140200551866527) (lf 8855365009061525962828) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892455) (lf 5903651739295679725588) (lf 1892455) (lf 1892455)) (lf 3391803))) (node (node (node (lf 1368199) (lf 3441023) (lf 1368199) (lf 1368199)) (node (lf 11879653541) (lf 1080987066475348064) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 15234924564) (lf 1663051) (lf 1663051)) (node (lf 1941733) (lf 10335535130) (lf 1941733) (lf 1941733))) (node (node (lf 113811198828687) (lf 13690830853) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959233624260750) (lf 136351522422836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192721) (lf 124809065988176) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114800375) (lf 103365904662576) (lf 17114800375) (lf 17114800375))) (node (node (lf 5972893719) (lf 1117018059967332359) (lf 5972893719) (lf 5972893719)) (node (lf 11511308765289616048152) (lf 126458199326806) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14765670602) (lf 1044956069225103372) (lf 14765670602) (lf 14765670602)) (node (lf 3277077) (lf 120959433162820) (lf 3277077) (lf 3277077))) (node (node (lf 1297089471455625232) (lf 1008923970718318620) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 104466222547104) (lf 8486466157483194499150) (lf 104466222547104) (lf 104466222547104)) (node (lf 66527500755045) (lf 90169885884436) (lf 66527500755045) (lf 66527500755045)) (lf 3457359))) (node (node (node (lf 1384583) (lf 123151744991239) (lf 1384583) (lf 1384583)) (node (lf 11745452195) (lf 8855247898978539700270) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921925) (lf 15234973722) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194287) (lf 846764696245076000) (lf 16175194287) (lf 16175194287))) (node (node (lf 5436219409) (lf 16107217008) (lf 5436219409) (lf 5436219409)) (node (lf 1450129) (lf 8265069185507607035956) (lf 1450129) (lf 1450129)) (node (lf 186922882973764) (lf 990869992742436876) (lf 186922882973764) (lf 186922882973764)) (node (lf 136905641107641) (lf 107764488110136) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14564139161) (lf 123155906297884) (lf 14564139161) (lf 14564139161)) (node (lf 11584834534455804051498) (lf 136355548954736) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 53332689952801) (lf 990879888481452046) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211553) (lf 770128) (lf 3211553) (lf 3211553))) (node (node (lf 11476967587) (lf 11678236718) (lf 11476967587) (lf 11476967587)) (node (lf 112713432342723) (lf 9371981935014948159574) (lf 112713432342723) (lf 112713432342723)) (node (lf 136905372803303) (lf 107762072190996) (lf 136905372803303) (lf 136905372803303)) (lf 3277151)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 15302115428) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118211393167559) (lf 1022401787203895308) (lf 118211393167559) (lf 118211393167559)) (node (lf 892971) (lf 846759198686937110) (lf 892971) (lf 892971))) (node (node (lf 11476770955) (lf 139648580960263) (lf 11476770955) (lf 11476770955)) (node (lf 846773498378748044) (lf 7896125293534955274286) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 44535523106831) (lf 1022435873809694758) (lf 44535523106831) (lf 44535523106831)) (node (lf 974931) (lf 6789194542823244169252) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 1080976069681348684) (lf 14161240211) (lf 14161240211)) (node (lf 31339638464533) (lf 9372026952319524274228) (lf 31339638464533) (lf 31339638464533)) (node (lf 972895731106496662) (lf 6493974566855176880140) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 140204243271870) (lf 972880879511273532) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 33537319477269) (lf 13825064988) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685107381) (lf 8412724206189379584058) (lf 12685107381) (lf 12685107381)) (node (lf 13134568226422340206660) (lf 882783598598979598) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3260721))) (node (node (node (lf 303109) (lf 3187075) (lf 303109) (lf 303109)) (node (lf 3825541159) (lf 1008919576832639054) (lf 3825541159) (lf 3825541159)) (node (lf 5436416069) (lf 1022401787740766228) (lf 5436416069) (lf 5436416069)) (node (lf 1071986468854513834) (lf 90170288537626) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 13758505101) (lf 1026919680013271092) (lf 13758505101) (lf 13758505101)) (node (lf 97318524510351) (lf 9371972905825460846638) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750412365) (lf 1044959920737026108) (lf 53331750412365) (lf 53331750412365)) (node (lf 1108019663920054450) (lf 8560118003799113007142) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 118207768879251) (lf 1144031961552699399) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702322458773) (lf 131955086458956) (lf 134702322458773) (lf 134702322458773)) (node (lf 136903762043081) (lf 990895281510252556) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326217) (lf 118760007204926) (lf 3326217) (lf 3326217))) (node (node (lf 720663361889681550) (lf 963882476215304220) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12819341489) (lf 8412724216084984234060) (lf 12819341489) (lf 12819341489)) (node (lf 108203214782563297027211302) (lf 84672327663636) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3547567))) (node (node (node (lf 335879) (lf 136348368306183) (lf 335879) (lf 335879)) (node (lf 15637815465) (lf 1117018062517633124) (lf 15637815465) (lf 15637815465)) (node (lf 5302214723) (lf 1022425977131155478) (lf 5302214723) (lf 5302214723)) (node (lf 8523751535) (lf 7305658338692754096160) (lf 8523751535) (lf 8523751535))) (node (node (lf 7600842271574581174406) (lf 13825531982) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11216124826914795094032) (lf 7896044232040197341236) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 101553901350691461164236816) (lf 1859664) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114783959) (lf 8560181059691454447664) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825475609) (lf 1117019160351539302) (lf 3825475609) (lf 3825475609)) (node (lf 12416622745) (lf 125359358771296) (lf 12416622745) (lf 12416622745)) (node (lf 14094516378) (lf 5903624714399380570126) (lf 14094516378) (lf 14094516378)) (node (lf 3227927) (lf 13288210502) (lf 3227927) (lf 3227927))) (node (node (lf 10805829777) (lf 1026943867054456860) (lf 10805829777) (lf 10805829777)) (node (lf 4765294659) (lf 8855446074954330406990) (lf 4765294659) (lf 4765294659)) (node (lf 66527500754985) (lf 990888684977258516) (lf 66527500754985) (lf 66527500754985)) (lf 3260753))) (node (node (node (lf 1384581) (lf 136347495137285) (lf 1384581) (lf 1384581)) (node (lf 11879669925) (lf 112161863598126) (lf 11879669925) (lf 11879669925)) (node (lf 12249124497688531386380) (lf 87967574769696) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17114718415) (lf 103364830920736) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805715085) (lf 17046683653) (lf 10805715085) (lf 10805715085)) (node (lf 16174686353) (lf 9150512901047276126260) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 6051198665889813790732) (lf 1761367) (lf 1761367)) (node (lf 1121531563521802424) (lf 118759604551736) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1270030489893355530) (lf 136350046027804) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 11584834533905444192282) (lf 7896125300132025040954) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1585320401457250336) (lf 8560036925811680657422) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178789) (lf 127557845188696) (lf 3178789) (lf 3178789))) (node (node (lf 12013887651) (lf 1116988375703683118) (lf 12013887651) (lf 12013887651)) (node (lf 918844288368394372) (lf 8486529217773582450784) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136904835915945) (lf 9932767252) (lf 136904835915945) (lf 136904835915945)) (lf 3408225))))) (node (node (node (node (node (lf 548869) (lf 3424613) (lf 548869) (lf 548869)) (node (lf 10773348921001831055364) (lf 927840489888661556) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630279) (lf 9371981940512506298464) (lf 1630279) (lf 1630279)) (node (lf 136904835899561) (lf 127553281785876) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1384601) (lf 95668115193863) (lf 1384601) (lf 1384601)) (node (lf 12684976269) (lf 126455514972206) (lf 12684976269) (lf 12684976269)) (node (lf 121509793800333) (lf 1022418281489170468) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454063665) (lf 891800693458386976) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1543675923) (lf 918836587491065914) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 9150548929844295155764) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 666609716033650700) (lf 52232641372183) (lf 52232641372183)) (node (lf 25502253116) (lf 7305766440476973973564) (lf 25502253116) (lf 25502253116))) (node (node (lf 12550660251) (lf 1026916379263352860) (lf 12550660251) (lf 12550660251)) (node (lf 105015911211163) (lf 9371864826031473524794) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101296800) (lf 828740402130911246) (lf 15101296800) (lf 15101296800)) (lf 3162407))) (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 10847144904496058220550) (lf 927843788423544890) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127008023044291) (lf 1022420478901846028) (lf 127008023044291) (lf 127008023044291)) (node (lf 13355938164704931299370) (lf 107762206408726) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 11476885643) (lf 1116988374025961518) (lf 11476885643) (lf 11476885643)) (node (lf 1062952877964951692) (lf 8265069182209072152622) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 100949364581849158054887438) (lf 1044959919931719728) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1666396739890462770) (lf 8560118002699601379364) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 83417800140907063963435012) (lf 1026933971449659399) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973740197) (lf 123157785346106) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 720652912501719052) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 118759872987196) (lf 3195139) (lf 3195139))) (node (node (lf 10478020865789331144716) (lf 16107044892) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 69823216705583) (lf 9150611983537613340730) (lf 69823216705583) (lf 69823216705583)) (node (lf 130307497435301) (lf 118756785979406) (lf 130307497435301) (lf 130307497435301)) (lf 3178809))) (node (node (node (lf 1613957) (lf 3441021) (lf 1613957) (lf 1613957)) (node (lf 3825606697) (lf 1144027565653999694) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 1022420479438716948) (lf 7047159881) (lf 7047159881)) (node (lf 893029) (lf 891797394923503642) (lf 893029) (lf 893029))) (node (node (lf 9961593105863934074886) (lf 1144013270325116980) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 131403519221903) (lf 112162266251316) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434513) (lf 1044959921273897028) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023543) (lf 118758396592166) (lf 2023543) (lf 2023543))) (node (node (lf 963853893275631750) (lf 1080987064931844192) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857884217955877012) (lf 125358150811726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008925627905540248) (lf 990899679556829196) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3211535) (lf 108864805060676) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 1117004865827602460) (lf 1318945) (lf 1318945)) (node (lf 12685090993) (lf 9150621000632472748108) (lf 12685090993) (lf 12685090993)) (node (lf 135805189808295) (lf 720657309608706068) (lf 135805189808295) (lf 135805189808295)) (lf 3162439))) (node (node (node (lf 335889) (lf 1089564) (lf 335889) (lf 335889)) (node (lf 3959775267) (lf 1144046257351671920) (lf 3959775267) (lf 3959775267)) (node (lf 13758980235) (lf 1022405086678351898) (lf 13758980235) (lf 13758980235)) (node (lf 7449927727) (lf 792721500716531744) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473615) (lf 15033475168) (lf 3288473615) (lf 3288473615)) (node (lf 11879702697) (lf 9371783757939645825076) (lf 11879702697) (lf 11879702697)) (node (lf 1761491) (lf 1802339) (lf 1761491) (lf 1761491)) (node (lf 1693419988264484952) (lf 118759067680816) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12416393367) (lf 95668115193884) (lf 12416393367) (lf 12416393367)) (node (lf 16711622809) (lf 126459138850916) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701903) (lf 6124994650483552600078) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195163) (lf 13288325190) (lf 3195163) (lf 3195163))) (node (node (lf 1008894837821472912) (lf 1117018059967332380) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14161600707) (lf 9372026966613175435342) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642281) (lf 846758099175309332) (lf 66528037642281) (lf 66528037642281)) (lf 3424599)))) (node (node (node (node (lf 286731) (lf 3424615) (lf 286731) (lf 286731)) (node (lf 12148056227) (lf 1116991674238566452) (lf 12148056227) (lf 12148056227)) (node (lf 98530627489893313900199942) (lf 9150621013826612281444) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150666052579048063144) (lf 87970996813846) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1006739467) (lf 1294471) (lf 1006739467) (lf 1006739467)) (node (lf 12685025421) (lf 7600896323561772761134) (lf 12685025421) (lf 12685025421)) (node (lf 1062962225558880396) (lf 1044959919126413348) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507124990184) (lf 972865486751203360) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10403094675) (lf 1080966174076698682) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 8855464075059188760628) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 82472767504396) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089087) (lf 990899682778054716) (lf 2089087) (lf 2089087))) (node (node (lf 18143888236565) (lf 1008905279020367900) (lf 18143888236565) (lf 18143888236565)) (node (lf 846779546229620890) (lf 8855364999165921312826) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 843875) (lf 846754801579950094) (lf 843875) (lf 843875)) (lf 3309863))) (node (node (node (lf 1597579) (lf 3539315) (lf 1597579) (lf 1597579)) (node (lf 8486285992611741450374) (lf 927853684028194892) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 1044959917515800588) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941675) (lf 118757322850326) (lf 1941675) (lf 1941675))) (node (node (lf 42333143932939) (lf 837768495663366196) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941189316623) (lf 9371873826633658515502) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405532684431) (lf 124806918438968) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007219) (lf 11006509092) (lf 2007219) (lf 2007219))) (node (node (lf 98966046916740) (lf 1144027564110495822) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916265447589) (lf 136351925076026) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120967257) (lf 91268860657676) (lf 8120967257) (lf 8120967257)) (node (lf 3514795) (lf 12617236540) (lf 3514795) (lf 3514795))) (node (node (lf 88521357582479) (lf 927843783054671900) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819226783) (lf 9372062984415078187066) (lf 12819226783) (lf 12819226783)) (node (lf 8707908163813707907236) (lf 5903633724897170210836) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3309881))) (node (node (node (lf 581639) (lf 3359103) (lf 581639) (lf 581639)) (node (lf 11879653543) (lf 1080981568917209174) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 124804502634516) (lf 14564270277) (lf 14564270277)) (node (lf 16175177933) (lf 118757591285786) (lf 16175177933) (lf 16175177933))) (node (node (lf 96217938911371) (lf 12483338298) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781442908838841073806) (lf 125356405981236) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750395921) (lf 124807858077766) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523800679) (lf 8560118009296671146032) (lf 8523800679) (lf 8523800679))) (node (node (lf 1677910037) (lf 1080989263820882020) (lf 1677910037) (lf 1677910037)) (node (lf 66524279119897) (lf 139651802185806) (lf 66524279119897) (lf 66524279119897)) (node (lf 1117015867454455960) (lf 108861046964236) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3326223) (lf 13153992772) (lf 3326223) (lf 3326223))) (node (node (lf 10625756950164750401552) (lf 1035941170838618140) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 855787295642878112) (lf 9372062994310682837068) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 9076870067985174806694) (lf 7010501419716539875348) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457357))) (node (node (node (lf 79791760605869320014184452) (lf 102258473926663) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1400995) (lf 7600869301964008489006) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 124804905173018) (lf 1663171) (lf 1663171)) (node (lf 16175194343) (lf 8560118000500578123808) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957261) (lf 15301640199) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849681) (lf 9150503893848021368884) (lf 132503030849681) (lf 132503030849681)) (node (lf 1728659) (lf 5903597691702104670220) (lf 1728659) (lf 1728659)) (node (lf 136905775456473) (lf 7010609525898806263864) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14563877013) (lf 112160789856284) (lf 14563877013) (lf 14563877013)) (node (lf 34638710399019) (lf 131956831289446) (lf 34638710399019) (lf 34638710399019)) (node (lf 1843297) (lf 84671925010446) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 14496235600) (lf 3490077) (lf 3490077))) (node (node (lf 3422855203) (lf 1117024657037197340) (lf 3422855203) (lf 3422855203)) (node (lf 6778593349) (lf 9371954913417183887446) (lf 6778593349) (lf 6778593349)) (node (lf 132506789404901) (lf 103364025614356) (lf 132506789404901) (lf 132506789404901)) (lf 3342681)))) (node (node (node (node (lf 548899) (lf 3359083) (lf 548899) (lf 548899)) (node (lf 15369314469) (lf 13825720398) (lf 15369314469) (lf 15369314469)) (node (lf 113812943986883) (lf 9372026979807314968678) (lf 113812943986883) (lf 113812943986883)) (node (lf 9150666052578913616040) (lf 101165136543766) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1812062219) (lf 117658348478550) (lf 1812062219) (lf 1812062219)) (node (lf 15906349221) (lf 8855274920576303972398) (lf 15906349221) (lf 15906349221)) (node (lf 44535523139655) (lf 1022420480646676518) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507124957360) (lf 10738188320) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 12013723795) (lf 1008918475777507404) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 9150620987438333214772) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 7010456379322219577356) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884026638398) (lf 7969885255928744820796) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 33537051025429) (lf 1144013269854748700) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124085) (lf 8412679170193105797178) (lf 4094124085) (lf 4094124085)) (node (lf 1859747) (lf 104463134605326) (lf 1859747) (lf 1859747)) (lf 3178801))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1117004868378099788) (lf 1384489) (lf 1384489)) (node (lf 5436416071) (lf 1022435872199081998) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 6936696432321592819738) (lf 1859787) (lf 1859787))) (node (node (lf 9887797105876965343236) (lf 963869282075574277) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34637770711055) (lf 8412724199592309817390) (lf 34637770711055) (lf 34637770711055)) (node (lf 130855776895118) (lf 1022425979681292348) (lf 130855776895118) (lf 130855776895118)) (node (lf 1859795) (lf 6789194543922755797030) (lf 1859795) (lf 1859795))) (node (node (lf 10256777027746147745798) (lf 1117010363385823237) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 134702591025317) (lf 123158993305676) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622509769) (lf 96766418878476) (lf 123709622509769) (lf 123709622509769)) (node (lf 3227913) (lf 891817186132803646) (lf 3227913) (lf 3227913))) (node (node (lf 105014032031895) (lf 1080966172666970140) (lf 105014032031895) (lf 105014032031895)) (node (lf 140200551768223) (lf 9150512914241415659596) (lf 140200551768223) (lf 140200551768223)) (node (lf 57731273252903) (lf 6936669407425293664276) (lf 57731273252903) (lf 57731273252903)) (lf 3440955))) (node (node (node (lf 1630343) (lf 3473791) (lf 1630343) (lf 1630343)) (node (lf 12416524453) (lf 1144037461258649696) (lf 12416524453) (lf 12416524453)) (node (lf 5302231115) (lf 1022405086409916438) (lf 5302231115) (lf 5302231115)) (node (lf 1941709) (lf 127553684439066) (lf 1941709) (lf 1941709))) (node (node (lf 6420178585566483398790) (lf 13691297868) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1450033) (lf 139650057355316) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 14764761168) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130791) (lf 104465416306736) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214797333) (lf 1144039658604183652) (lf 2214797333) (lf 2214797333)) (node (lf 1405189058262794264) (lf 131955757547606) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 14765670554) (lf 14765096972) (lf 14765670554) (lf 14765670554)) (node (lf 3293461) (lf 14765555780) (lf 3293461) (lf 3293461))) (node (node (lf 10625756950164750401552) (lf 1026938369496236060) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 104465954111648) (lf 8855401038958056620110) (lf 104465954111648) (lf 104465954111648)) (node (lf 66528037642343) (lf 990883187419037716) (lf 66528037642343) (lf 66528037642343)) (lf 3178833))) (node (node (node (lf 1646727) (lf 125351036682245) (lf 1646727) (lf 1646727)) (node (lf 12550791339) (lf 9150395804158429397038) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 1022418281220735008) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 7969840204539308245024) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956877) (lf 16107044871) (lf 9731956877) (lf 9731956877)) (node (lf 1974449) (lf 8412643138097551884340) (lf 1974449) (lf 1974449)) (node (lf 186922882973716) (lf 78074720927756) (lf 186922882973716) (lf 186922882973716)) (node (lf 136904835801273) (lf 108863999754296) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7969822190145161576596) (lf 125354929586204) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11584834534455804051482) (lf 139654083887216) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332287299617) (lf 87970459942926) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244321) (lf 15570108496) (lf 3244321) (lf 3244321))) (node (node (lf 12013838499) (lf 927837191353778222) (lf 12013838499) (lf 12013838499)) (node (lf 125907571876035) (lf 9150666042126304673878) (lf 125907571876035) (lf 125907571876035)) (node (lf 132506789404873) (lf 891794096388620308) (lf 132506789404873) (lf 132506789404873)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 15436333158) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 1022405085738827788) (lf 127007486189767) (lf 127007486189767)) (node (lf 909411) (lf 7969840199041750106134) (lf 909411) (lf 909411))) (node (node (lf 13624254603) (lf 810743599364210734) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877965000868) (lf 8265060175009817395246) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 52232238784527) (lf 1044959919260631078) (lf 52232238784527) (lf 52232238784527)) (node (lf 974899) (lf 792723699739787300) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 1117004865827602437) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 9372062981116543303732) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108004270019068054) (lf 6936696424625011425292) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17114775742) (lf 103360401899580) (lf 17114775742) (lf 17114775742))) (node (node (lf 33537319477261) (lf 14362001436) (lf 33537319477261) (lf 33537319477261)) (node (lf 1548475) (lf 8855446063959214129210) (lf 1548475) (lf 1548475)) (node (lf 13134568226422340206628) (lf 107761669537806) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3309873))) (node (node (node (lf 565253) (lf 3219847) (lf 565253) (lf 565253)) (node (lf 7046766631) (lf 1026933975342153806) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 1022405086275698708) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 96767358402586) (lf 1941613) (lf 1941613))) (node (node (lf 918813498284261508) (lf 1026919677798285319) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015240155303) (lf 8855473078959908634670) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843434573) (lf 15235252284) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712114405) (lf 101166210285606) (lf 16712114405) (lf 16712114405))) (node (node (lf 118208171548823) (lf 1144031962157006934) (lf 118208171548823) (lf 118208171548823)) (node (lf 6936804533563976614036) (lf 136353133035596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136903762043033) (lf 103363488743436) (lf 136903762043033) (lf 136903762043033)) (node (lf 3195149) (lf 12751454270) (lf 3195149) (lf 3195149))) (node (node (lf 855771900802187414) (lf 1008918473160097820) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12819341473) (lf 9371954907919625748556) (lf 12819341473) (lf 12819341473)) (node (lf 131407277777095) (lf 6789122476433113088020) (lf 131407277777095) (lf 131407277777095)) (lf 3178821))) (node (node (node (lf 598023) (lf 10603429895) (lf 598023) (lf 598023)) (node (lf 15637881001) (lf 1144039660281905252) (lf 15637881001) (lf 15637881001)) (node (lf 5302214667) (lf 124804636737558) (lf 5302214667) (lf 5302214667)) (node (lf 7584211023) (lf 990883188224344096) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842271574514024582) (lf 14362001413) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1369155862660448272) (lf 8264979113515059462196) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1728595) (lf 124809066037336) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 108863462883376) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972959257) (lf 1144040758250029158) (lf 5972959257) (lf 5972959257)) (node (lf 16711622837) (lf 126458870415456) (lf 16711622837) (lf 16711622837)) (node (lf 15101305037) (lf 990873291411587086) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 972886377472131142) (lf 3277079) (lf 3277079))) (node (node (lf 123705863954577) (lf 1080987063388209180) (lf 123705863954577) (lf 123705863954577)) (node (lf 13356277955) (lf 9150593980134220103758) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642341) (lf 96766955749396) (lf 66528037642341) (lf 66528037642341)) (lf 3342673))) (node (node (node (lf 1646725) (lf 136347495137287) (lf 1646725) (lf 1646725)) (node (lf 12685025451) (lf 113261375242286) (lf 12685025451) (lf 12685025451)) (node (lf 12249124496039062568972) (lf 124805307940896) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718383) (lf 990896382364074016) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456909) (lf 17046741118) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 9371873829932193398836) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 6936642381429482881036) (lf 48934106587207) (lf 48934106587207)) (node (lf 9187586568371679461560) (lf 120958627856440) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 102815008776339) (lf 139648580960284) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559987) (lf 8265060181606887161914) (lf 105016045559987) (lf 105016045559987)) (node (lf 1585320401054597152) (lf 91268994875406) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195173) (lf 1802334) (lf 3195173) (lf 3195173))) (node (node (lf 8338730055520019054755) (lf 1144009973467955246) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 8855464099248444571744) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803301) (lf 972858889681436692) (lf 136905372803301) (lf 136905372803301)) (lf 3490145))))) (node (node (node (node (node (lf 90119) (lf 3457381) (lf 90119) (lf 90119)) (node (lf 88255274414891845003001860) (lf 1008905283181477940) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630151028807) (lf 9150666047623862812768) (lf 56630151028807) (lf 56630151028807)) (node (lf 136905372803273) (lf 84672461881366) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1646745) (lf 1294341) (lf 1646745) (lf 1646745)) (node (lf 12685025445) (lf 131953073193006) (lf 12685025445) (lf 12685025445)) (node (lf 130306960629901) (lf 1022420480512458788) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312605488510992464) (lf 108862389141536) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812111379) (lf 1008908580172857402) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 9371909858729212428340) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151174) (lf 990873291277369356) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3113020) (lf 855787289602146364) (lf 3113020) (lf 3113020))) (node (node (lf 12550627475) (lf 1080959575597105180) (lf 12550627475) (lf 12550627475)) (node (lf 855787295844221098) (lf 7896134307331279798330) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101264032) (lf 8560117990604973473806) (lf 15101264032) (lf 15101264032)) (lf 3211559))) (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 963872585442574394) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023109831) (lf 124803965648908) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958125) (lf 108861718052886) (lf 1958125) (lf 1958125))) (node (node (lf 13624369291) (lf 1144009971790233646) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 8412643134799017001006) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 15235153968) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023669) (lf 7010609514903689986084) (lf 2023669) (lf 2023669))) (node (node (lf 810731505810817156) (lf 1080977167783411719) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740181) (lf 125356808634426) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288983) (lf 87970325725196) (lf 6510288983) (lf 6510288983)) (node (lf 3227907) (lf 120958896291900) (lf 3227907) (lf 3227907))) (node (node (lf 88521357615255) (lf 16643981340) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325103) (lf 9371972912422530613306) (lf 12819325103) (lf 12819325103)) (node (lf 134705543946405) (lf 14765113358) (lf 134705543946405) (lf 134705543946405)) (lf 3211577))) (node (node (node (lf 122887) (lf 3473789) (lf 122887) (lf 122887)) (node (lf 7046832169) (lf 1008923974879150166) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 1022425976996937748) (lf 13490512069) (lf 13490512069)) (node (lf 7315693645) (lf 8560181047596826542106) (lf 7315693645) (lf 7315693645))) (node (node (lf 113809185431691) (lf 1144013269854748679) (lf 113809185431691) (lf 113809185431691)) (node (lf 131403384938639) (lf 113261777895476) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395977) (lf 15235317828) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523817079) (lf 14765309990) (lf 8523817079) (lf 8523817079))) (node (node (lf 963857191877664902) (lf 1117015860944044039) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9002857885867424645268) (lf 126457662455886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1117015867454570648) (lf 8560172032700990390284) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3244303) (lf 972885277557784644) (lf 3244303) (lf 3244303))) (node (node (lf 53328528777241) (lf 1144026463994478620) (lf 53328528777241) (lf 53328528777241)) (node (lf 12685090977) (lf 9371981929517390020684) (lf 12685090977) (lf 12685090977)) (node (lf 9076870068535266394310) (lf 990879888884105236) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227975))) (node (node (node (lf 598033) (lf 229383) (lf 598033) (lf 598033)) (node (lf 3959775243) (lf 1144050655398183032) (lf 3959775243) (lf 3959775243)) (node (lf 13893198019) (lf 1022418280818081818) (lf 13893198019) (lf 13893198019)) (node (lf 8523735119) (lf 990888685782564896) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957263) (lf 15033491552) (lf 5435957263) (lf 5435957263)) (node (lf 132503030849705) (lf 7600977391653600460852) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134467) (lf 1859804) (lf 14430134467) (lf 14430134467)) (node (lf 1693419988264484920) (lf 14765391920) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 14563877015) (lf 98966650126364) (lf 14563877015) (lf 14563877015)) (node (lf 1116994424494424216) (lf 131956697071716) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 69825364418639) (lf 7305586271203111387150) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244315) (lf 127556637229126) (lf 3244315) (lf 3244315))) (node (node (lf 1335331) (lf 1144039658134208540) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 9372062995410194464846) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108807456308923179341512744) (lf 990895282047123476) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178841)))) (node (node (node (node (lf 548875) (lf 3457383) (lf 548875) (lf 548875)) (node (lf 15369281699) (lf 1144013272002838580) (lf 15369281699) (lf 15369281699)) (node (lf 98531217785703672605851654) (lf 9371981942711529554020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8855486620552901755048) (lf 90170020102166) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1812045835) (lf 112160789856261) (lf 1812045835) (lf 1812045835)) (node (lf 15906349233) (lf 7896044228741662457902) (lf 15906349233) (lf 15906349233)) (node (lf 1062970472097464460) (lf 15235055652) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1085498367919587504) (lf 118757993938976) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013707411) (lf 1116994970222804997) (lf 12013707411) (lf 12013707411)) (node (lf 837768498751226002) (lf 9150611980239078457396) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804250415303) (lf 5903651734897633214476) (lf 135804250415303) (lf 135804250415303)) (node (lf 1720444884563640414) (lf 882808887366418492) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143888236557) (lf 1026919677798285340) (lf 18143888236557) (lf 18143888236557)) (node (lf 855786745484361882) (lf 9150512904345811009594) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876195) (lf 8560136005003482988558) (lf 1876195) (lf 1876195)) (lf 3162411))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 1035920284480454790) (lf 1008918477321011276) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466157489772093574) (lf 15234859020) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958115) (lf 14765178902) (lf 1958115) (lf 1958115))) (node (node (lf 42333143965709) (lf 918833285130780677) (lf 42333143965709) (lf 42333143965709)) (node (lf 34637904994319) (lf 8265105211006091182126) (lf 34637904994319) (lf 34637904994319)) (node (lf 130855776895174) (lf 1022435875017654328) (lf 130855776895174) (lf 130855776895174)) (node (lf 2023651) (lf 14765293604) (lf 2023651) (lf 2023651))) (node (node (lf 98966248267908) (lf 1026938369496236039) (lf 98966248267908) (lf 98966248267908)) (node (lf 103916265447573) (lf 139650460008506) (lf 103916265447573) (lf 103916265447573)) (node (lf 8120901705) (lf 7231916387398939181068) (lf 8120901705) (lf 8120901705)) (node (lf 3383707) (lf 127555966140476) (lf 3383707) (lf 3383707))) (node (node (lf 105014166282391) (lf 963872580610506780) (lf 105014166282391) (lf 105014166282391)) (node (lf 17114325167) (lf 8412643151291691417676) (lf 17114325167) (lf 17114325167)) (node (lf 9003056068993060733092) (lf 6789077440436839301140) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3326265))) (node (node (node (lf 1171591) (lf 3383707) (lf 1171591) (lf 1171591)) (node (lf 12416524455) (lf 1117010365936238678) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 1044959918052671508) (lf 15638012101) (lf 15638012101)) (node (lf 1974509) (lf 120956614590490) (lf 1974509) (lf 1974509))) (node (node (lf 113810124955787) (lf 12482723847) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781505959783715651726) (lf 126455917625396) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843418129) (lf 1044959921408114758) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523800663) (lf 101166881374256) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797335) (lf 1117018059967332357) (lf 2214797335) (lf 2214797335)) (node (lf 1405154423310975000) (lf 123159664394326) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14832787611) (lf 9395896332) (lf 14832787611) (lf 14832787611)) (node (lf 3195157) (lf 8560262135479863541828) (lf 3195157) (lf 3195157))) (node (node (lf 1297089471455658008) (lf 1080977167783411740) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 104466222612656) (lf 8265105228598277226574) (lf 104466222612656) (lf 104466222612656)) (node (lf 1908841) (lf 7231862348601457147924) (lf 1908841) (lf 1908841)) (lf 3490125))) (node (node (node (lf 1187975) (lf 112155286536197) (lf 1187975) (lf 1187975)) (node (lf 1532075) (lf 7896017207143898185774) (lf 1532075) (lf 1532075)) (node (lf 1663115) (lf 1022435873004388378) (lf 1663115) (lf 1663115)) (node (lf 17114734831) (lf 101165807632416) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288604689) (lf 15435874309) (lf 3288604689) (lf 3288604689)) (node (lf 1450153) (lf 9371864822732938641460) (lf 1450153) (lf 1450153)) (node (lf 5973368901) (lf 6493893502061884063756) (lf 5973368901) (lf 5973368901)) (node (lf 136905775325369) (lf 103366441533496) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12416458905) (lf 113260301500444) (lf 12416458905) (lf 12416458905)) (node (lf 34638710399003) (lf 136354877866086) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690018385) (lf 6493974567954688507918) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522845) (lf 14764720208) (lf 3522845) (lf 3522845))) (node (node (lf 2886000675) (lf 1144046255204073500) (lf 2886000675) (lf 2886000675)) (node (lf 6778626117) (lf 8486529212276024311894) (lf 6778626117) (lf 6778626117)) (node (lf 136904835916005) (lf 990896381558767636) (lf 136904835916005) (lf 136904835916005)) (lf 3162463)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 14362591318) (lf 125906229469349) (lf 125906229469349)) (node (lf 118210990497987) (lf 9372063008604333998182) (lf 118210990497987) (lf 118210990497987)) (node (lf 909421) (lf 7010609507207108591638) (lf 909421) (lf 909421))) (node (node (lf 9597722763) (lf 126454441230343) (lf 9597722763) (lf 9597722763)) (node (lf 15906152589) (lf 9150422825756193669166) (lf 15906152589) (lf 15906152589)) (node (lf 52232238784587) (lf 1022425978204897318) (lf 52232238784587) (lf 52232238784587)) (node (lf 132506990739632) (lf 127554087092256) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 14161207443) (lf 1026932874152804428) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286629) (lf 9371981916323250487348) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116066455) (lf 990876589812301836) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093884494345342271550) (lf 891816086621175868) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 33537051025421) (lf 12482723868) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094124061) (lf 8855401027962940342330) (lf 4094124061) (lf 4094124061)) (node (lf 1876069) (lf 7305793436785970806798) (lf 1876069) (lf 1876069)) (lf 3211569))) (node (node (node (lf 106501) (lf 3449251) (lf 106501) (lf 106501)) (node (lf 2751782949) (lf 1144026466142371916) (lf 2751782949) (lf 2751782949)) (node (lf 5973286983) (lf 1044959917650018318) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 7010483408616565243930) (lf 1859755) (lf 1859755))) (node (node (lf 9887797112474236461060) (lf 1008905279020367877) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 91277957943850287122169894) (lf 8855446057362144362542) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130855776862350) (lf 124807186874428) (lf 130855776862350) (lf 130855776862350)) (node (lf 1859763) (lf 8560081975002093977638) (lf 1859763) (lf 1859763))) (node (node (lf 1252047977019793414) (lf 1117010363385823239) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 134702591025301) (lf 125358016593996) (lf 134702591025301) (lf 134702591025301)) (node (lf 136904298930391) (lf 101164465455116) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260681) (lf 12751339582) (lf 3260681) (lf 3260681))) (node (node (lf 105014032031887) (lf 1144016568389681180) (lf 105014032031887) (lf 105014032031887)) (node (lf 1144019321196232862) (lf 9371873843126332932172) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 108203214782563847118798918) (lf 7010456383720266088468) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522875))) (node (node (node (lf 139271) (lf 3506559) (lf 139271) (lf 139271)) (node (lf 15637749925) (lf 1035953269224816740) (lf 15637749925) (lf 15637749925)) (node (lf 5167996995) (lf 1022408384944848918) (lf 5167996995) (lf 5167996995)) (node (lf 1957999) (lf 90170691190816) (lf 1957999) (lf 1957999))) (node (node (lf 7600770206283894702214) (lf 13825064965) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 62125695688721) (lf 7527109350565335220276) (lf 62125695688721) (lf 62125695688721)) (node (lf 101553901283135817486237712) (lf 15234482256) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130775) (lf 882802289357127728) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825410069) (lf 1144039658738401380) (lf 3825410069) (lf 3825410069)) (node (lf 11511308765289616048152) (lf 136353804124246) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14765605018) (lf 9396011020) (lf 14765605018) (lf 14765605018)) (node (lf 3162391) (lf 13154107460) (lf 3162391) (lf 3162391))) (node (node (lf 10805829785) (lf 1080981565829988380) (lf 10805829785) (lf 10805829785)) (node (lf 103366442483872) (lf 9150548944137946316878) (lf 103366442483872) (lf 103366442483872)) (node (lf 62129454243913) (lf 91269397528596) (lf 62129454243913) (lf 62129454243913)) (lf 3211601))) (node (node (node (lf 1187973) (lf 125353386082332) (lf 1187973) (lf 1187973)) (node (lf 12550758563) (lf 9371756733043346669614) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 1022420480244023328) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 990895282852429856) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715087) (lf 16644087928) (lf 10805715087) (lf 10805715087)) (node (lf 16174686353) (lf 8486430114392524308532) (lf 16174686353) (lf 16174686353)) (node (lf 186922480205844) (lf 5682263784414951669772) (lf 186922480205844) (lf 186922480205844)) (node (lf 1121531563521933528) (lf 12348686392) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1269787) (lf 126454441230364) (lf 1269787) (lf 1269787)) (node (lf 11584834534455803985946) (lf 139654620758136) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1585320401457315920) (lf 8560027918612425900046) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277089) (lf 14765719640) (lf 3277089) (lf 3277089))) (node (node (lf 11476983971) (lf 963865988372807726) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 9372026971011221946454) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789404841) (lf 108861583835156) (lf 132506789404841) (lf 132506789404841)) (lf 3342687)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 16107421808) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023060679) (lf 1022407284762116108) (lf 127008023060679) (lf 127008023060679)) (node (lf 909355) (lf 846759199626461206) (lf 909355) (lf 909355))) (node (node (lf 10403045515) (lf 11678031918) (lf 10403045515) (lf 10403045515)) (node (lf 1062946280492531852) (lf 8412634127599762243630) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 52232104534087) (lf 15235072038) (lf 52232104534087) (lf 52232104534087)) (node (lf 811091) (lf 8560081973902582349860) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 1144026464464650316) (lf 1220629) (lf 1220629)) (node (lf 11363464596172608782356) (lf 112162668904506) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 9076770979996205891734) (lf 7010483400919983849484) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114710206) (lf 12617121852) (lf 17114710206) (lf 17114710206))) (node (node (lf 33537050976269) (lf 15033171996) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107381) (lf 9371954898024021098554) (lf 12685107381) (lf 12685107381)) (node (lf 13134568224772871192612) (lf 108861181181966) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3424565))) (node (node (node (lf 1155205) (lf 3375485) (lf 1155205) (lf 1155205)) (node (lf 3288670245) (lf 1035941174596911182) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 1022407285298987028) (lf 7047028805) (lf 7047028805)) (node (lf 7584194661) (lf 101165404979226) (lf 7584194661) (lf 7584194661))) (node (node (lf 1171471) (lf 1080962875541815348) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 9371981913024715604014) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434569) (lf 124807321092158) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712114357) (lf 103365233573926) (lf 16712114357) (lf 16712114357))) (node (node (lf 118208171532435) (lf 1026943869269082208) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759972) (lf 139651667968076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136904298930377) (lf 990896381021896716) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244301) (lf 127556100358206) (lf 3244301) (lf 3244301))) (node (node (lf 855771900802187406) (lf 1026932871938015260) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12819308721) (lf 8486529206778466173004) (lf 12819308721) (lf 12819308721)) (node (lf 131407277777063) (lf 6936696429023057936404) (lf 131407277777063) (lf 131407277777063)) (lf 3195205))) (node (node (node (lf 204805) (lf 98959536390149) (lf 204805) (lf 204805)) (node (lf 8560118009301034123428) (lf 1117019162029260902) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893214411) (lf 1022435872735952918) (lf 13893214411) (lf 13893214411)) (node (lf 7584210991) (lf 8560036935707285307424) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 14362386518) (lf 1187857) (lf 1187857)) (node (lf 11879702697) (lf 8412553066105004310580) (lf 11879702697) (lf 11879702697)) (node (lf 712787) (lf 1044959922616074328) (lf 712787) (lf 712787)) (node (lf 1144050661371723990) (lf 1044931877553176624) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 5973155865) (lf 1144046255673950320) (lf 5973155865) (lf 5973155865)) (node (lf 136901614280873) (lf 131956428636256) (lf 136901614280873) (lf 136901614280873)) (node (lf 15034196172) (lf 666610816484802574) (lf 15034196172) (lf 15034196172)) (node (lf 3293463) (lf 118760544075846) (lf 3293463) (lf 3293463))) (node (node (lf 15100813471) (lf 1144037459110920220) (lf 15100813471) (lf 15100813471)) (node (lf 13624713411) (lf 9371954909019137376334) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227497) (lf 7010591491709087449108) (lf 62129454227497) (lf 62129454227497)) (lf 3375445))) (node (node (node (lf 1253521) (lf 139646903238684) (lf 1253521) (lf 1253521)) (node (lf 11879669901) (lf 117659421818926) (lf 11879669901) (lf 11879669901)) (node (lf 12249124497688531337228) (lf 15235022880) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16040714415) (lf 104464342564896) (lf 16040714415) (lf 16040714415))) (node (node (lf 11879587985) (lf 17046683655) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 8265105214304626065460) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 7010429357724455305228) (lf 52232775721031) (lf 52232775721031)) (node (lf 1121531562716496056) (lf 14765457464) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10671579283) (lf 11677319196) (lf 10671579283) (lf 10671579283)) (node (lf 105016045559963) (lf 8412634134196832010298) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709890961569) (lf 792711605111881742) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260709) (lf 15571058792) (lf 3260709) (lf 3260709))) (node (node (lf 1351717) (lf 12080889908) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 9371972933313251541088) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789388489) (lf 118757188632596) (lf 132506789388489) (lf 132506789388489)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p36105 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x114873910512a94476021803f2231446e3228704a2231644888511985ea09bc14f50f38da643ca88bcea91bda0c6c7775115832631927cac2631f29444e6e581931a4d44462f986d521d9443e13e863aa21b087416a82b6a217372c884cd27032638e2883c6710d2540ae2f9866d0d1d38d6382884da05621323e9c8250fa534766898d1d032638d2689c18d0332344a882c6451222229c13182ff0f630dcc397c72f0f61440e28586baa2030c3c35d50ff807e010c171826b053d43f61ae90fb87420cf287cc6330d2543de2cc8ceaa1a308dc64e40b780da434405b50f58ce21a32879c66f0e3543c601f80430d1e18cc14f50ef8cde0ec438d50ed8cda1722875c67321d30bac34750e78b1e1af42fe85a8900f209440340c3808e030a872c77703a5438e33085b68e6b20bc39a806c8ef31f740e687b90ef1438626c90b7a16e01b285dc06d2176080a86fc6450b160d0c1a081ff0722167486ec70521b7201441b8844a1b314440e050c783a6431c29950d78fce1d5e41d8756a1ab150404550bf82de42fa869c1cd218b43143ad474f907a1d3a868d0c30e65433e3ba81d48e971e743fa874aa19b041409a501982ce050239ed0190e7920a641b88290d49432e3a387e9905e1fa2864c7710e8720ec3a150c78fd243164178774a18720f439e50c182e242fe07f808a92871cf441e87588fbf1f7c27a493f927e250c04550bd80da081485dc77d0e6542de85b8734a1731fa485bc82f0fb142d61e2868e92af25544ab808aa16705cc04542f985f60be404550b185c619cc16750af89ca0f9421450ad8d62154a850c5570aaa18c485050ab84da00d2854c6d90cea1c6a853c26504051f9641b87e48f6f1eec3db480f904a203a426c84d0f621c4434e8372a14b3f2c41f50a38ab642863588720a13f413c31d509d90861fea84dc40b19a11f4642787d0a067163481950998d9a1984387509781f2035a84ac40b0b6d417622f84889f0b113c0454f839f060e347c2830b20b91d8e3b8883b0ec5424e3bb87378e6e01b27c1c63904ee09e47c150918eea1ea641787a88f5b1fd43d6508f8b861842846c64d0d19422e32d870ea11319cc349481990321892843c66f0e314216327846920e5420e36d8718a0af1ae4185830d20ae156a395c72b1081420625e868a8e5f1cbc41f8704a0ff034c25a507d8d661c827dfc18908de3efc83dc27903120e3283cc083010e079283bc6670e29408e337871e8ffb19c4802472d8e5a1ff22a3c06d20460d5a0a4c1130291150e2a180870a8d1e468158790a0eb1b6c1d5871c8a4306147c7451b8a421ac428d50738ce218ea838c46b08ce00d2837c36707ad41b6381903520d71b3433087108b7716342dd506988be40fa833c251049616aa832c5910b2a08b240ac72f102a1892831c70920c3189441f884f1029417e17583d2a0bb0c3482dc46f20ad4166053818720af11b401a505588ca118401a50538ba216e2828c80d10a5413e2c98595006941361d4838ea0971b3c2b3870ea093211c3e6c8250f99411e1d481850715411634490439082210c40f50419f0e207281fc655200940f632d8710a07739fc6f881991a8140e613a82cea06f163c3299004a06b40ac426480d906e2032819c40b0b7540c626f8506a05f13942a9502d89ca148a815c84f107d1e4e4128792a05308ac33c822ea04f014c11586791fc140961aa806d20471eac39bc81b0e6d40861ee842aa03f014c2df82c104590d1e021824b03e2086a19ec33d0d5a0d1a15ec053049a0af4115501d82aa041c09281cf20371d3c80cc83d0ee5405e2728554a02b03a40e5410f8222043c35d5013860a0e1a808c0410d7e04ba807c6b30d7214627fac5c308963fd2806c05507c6117c214500b8b1e164c1fe5009849a092c14e5007888e1222802c26f0c75400e33b845f0c753fce1358ff29feb014c7fa500180a6093c0454127821a049a7ffc245069d3ff6086816b024d3fee13586551ff3118c31d4ff7810602040378ff5845e00cc2164ff38cf20b327f8c0550896022a7f7ce970d0a3a2a7f6c3bf1cd13fae2c886d90d753fa60868333024d3f9e05e865505393f961bf818a9fc70f041e58ed48efb20f43be4fe18496014c0f8822e800f014c12682308003003c003800100da103439887c590761f127efc6d31fbb19f41d7871a9fb70d8c1b2808a9fb31b3c26f87b58f6a1c2441f872f0f62209c1b986210d491ed630c861b0d4a0dcc41488370f693f5e0c283a91f6d3f56085812c9fa701fc2a24fd18cfe12e27e7c17f030600d27e6c4e51f22156c236842a9f97213c3d84fc5909a1cbc7e24fc983b604027e3c5651ee53f1641f8fc09f8712ec22a847a9f830e5c3834fbf8d72156a7dec38f1f7718e413b82790c1b18342ad4fb9897615ea7dbc26f073a0e2a7dac3a50cd2098c38a8f9706ed3ece18283449f6306f416181ba9f5f149c2bb4fad8b1e16a27d5c75b105e1d1a7d4c4630ab13e9e1ae83409f4b113437b4fa39f0e1fe27d0c61b06e53e7e1fb80349f3b13947cdc4690aa53e66234855a9f2f21443d9c8430f653e5617f83729f270ddc30d87048fab1d0c41d87d49f2311a47c7c4e50ab53e3632487049f170ec438f4f8987ba111c35e83fe9f0f213c4264f858ab21ae41c64f838ab2183627584ed0069182e30580890c19) (ReplayFast.packedGroup 6 0x19e42e351a582460e6427b870923471f8c42451a183e216aa8cfc3dd085145268a984bb229221228cec705214a0dd28cdc2510c29466629f85f90ded465e128822aa32b0e6438451938892112c37b51919076463e372918d8ffe20c28c5ce8f1d0e140c70645a98c0616a21fcc65107f23eb28c4c349067d461e04f80d4a30b1cac419518388aa418a8c0c165028145fe0b9854ca2fb078c7ed517b84ba183a8bcc5d30dcd45de16782d104e608ba3cec79d0e6545d60b5812aa2e709d41c35171861e00ac0c5516f813e037216dc7330f3a0b6a8b6c5d3220b191c882516b84320cfa84ad0951f0145a609a87570e51446636b80850a7a1bfc88c86faa2cf048c5685097813e425a8b2c09f01ad458e089818aa2c31b4c38c515d8da221548ae8852a2bf0ba4172808aa2bb203c3f288270a0e173c29286fea2b70ebc8acc67d0e3d455e2cd915589e61f8c40451538c921c0a8a8c6db1fb9453e13183970e1245368528376a29719ec84151498e5a15da8a3c55d0aa5418e131839720c545160e283d4a287096c307514185e60bbc045513982260502898c52d0dc9449e399879d05b94486324906ca2331af4307510587de166a871c52b0dc94386131837aa19b096c30950bf8da63fb2853c0f901b512c631884b0a12b3c043718f78a03b0f742164fed8cf61c627f4c15b20493f9e39187289fcb14a43724fcd809a438205bc037016d344e0279138909f163c8824843831a407241ec03f1fcd16a62c785a890771b4484a483780aa3f3241ac58d226120be3589120905b066c689482b80924332413c58d21c5209632791269047193c88c481b84b242fa40cc03b214d205e0b58fe890230f047f6480b81323f922cdc58b0b35049601c81248b6f16342db420580760812103c03b040d080e01d820287e300f41f840b5806e02d2058c037016102ce01b80b2826b012409a4139809204e209bc049026d04ce02481328183011c06040c5808e0312111c04b0445089602582248443012c110420980760822207c04d081d10460268410881b01342064413809a104a2dcc58d0b71200e42188028e73213c39c47ff909e202a3c5c81b0f151dfe40d877e8e83206c3a0479b90361e6a3a4c81b0e911f6e40d87da8f93206c3e44727905e1c9a3e3c82f10211f0641787c08f1320bc3c4475b905e1d6a3a8c82f0ea11eee41787c68f471eec3d1476f8f761dba3f1c7ff0fc51f3e3ff87ce8edb1ffc3b64813904a2062402c82510451fde41b88348f3f20dc3cf47e1906e1f823fac83710091ee63dc87f68fdf1ee440947ed8f721fb23eec7b90fb91f2e3dc87ca8f3b1fd43ce478d8fea1e323c0c7f50f011c9641e87248f7f20f43df4765907a1d92134c83b04d11c8e41d87228f1f20ec3f7478590761e12352c82d0d491cee41586a48e73209c3524625902e1892134c78f04d101b639d806c8e671ce403647318e6601b2394c73100d9005e39480168e4f1c9c00b47258e4a005a89fc3ef0c8e11f405582a303fe167a829c6590b1a414a2cec58b0b39167e2c5859ea24b013c89250f38c9e43ca86ac59321a940660289018a12f013c84b50ed8b2243b289ec64d220d42be02a90aea16309ac858501f849a407a813c24b204d40a60299028a0cf163c833502180aa40820a4c0510291412e333904a9ffb01047fe4ff584a23fd2093c041024d08ae029822a845b014c116422f80a608ba119c053046510b602a842c88570154215442980aa10a2217c055085d08c60298230817b00fc05e41fd8b2a07f21f3c59307cd04b6020812c8253010409440d9809e036206ec04f01b917362c885cc9fab01047ea414380a2050a0a2c0510289051e028814681b7013c06d40d5809e035206bc04f01ad04ae020812a828301440a0412f808204ba2d5c58f0b5516be2c785ae8b9716442e545c98b2217222e3c5910b8d086e021821a87fb01141fe43fb808a0fea200c04508010ffe02283fe8807011420145ad8b1e16b22d8c58f0b6100960218024a1ff193c87f506580a64192805c04520153e260228f88a27711a431d47238e46005a870c0f3086a438289cc0d50142028e051863aa26f3bac77286e31d9d0f96216859307ca1aea89ac63704f209dc35d84e989ce13a401a51339cf63c7c2ba8f24a26319842dc512f9fc20a7a894c6a90d5e1bda892c0a301ad447e35e85fd0ded1c06380911d80aa146a882c5950c6e086c14f50fd88aa12ec25350f385ee441a7d2cd95055a3b022d4c6bd1f4a16a2873ce3d031e34d26f7c6d70a3a1aac37d47018dae146c28e83e508551bfe37f86a70e0134fe69f8def033239f286ac449089a0f9a71ac53f21a9345e0c681991a2d37e62a085869b8719c46afc45f096923166e28d5b0936370a012c073004a086a45dcdf91abe126c6fa48ad8ce2181c346489da1fe010402190fd223a01148739129223e43cc71a889d117622b44628645213b098c84e4e35a23e44a471a509d874a449271ac04521ce23ac71a889e908342744204e35a1e6447471a88cd074a23f271ac64521e6447401f8043220a19a417a829f04c238d488e88cca25b077c1ea511fa252447a895c6d3210d44a601f80430722449e17a82a4a24b19a471a512382ae409288fd11d223d4486355850d0df5447e45583a3008a439c46688eb113e3e54322872ea20b)) (q (ReplayFast.packedGroup 6 0x161c0f081e326e6181c9bac69507961bfa9b9cfdb0116182437f533387de4cca98dd31b10614dc636e9012a6df0bd481551898c8a174c8c4536d8e921da29b5d1a90e1d1a5e17c86958d2e189c34a483b8b1a20ea9b4c70326cf461437253658db61c729b1c02f04554d8620284aea32319742c685d523214d7e3ff883ea6bb211c4028686a0af156c2379056a6b7139428c5359884e1b7428c50cf8e6a433a9abc65305414d5622a84a2a6a714840c28639071d4d462ee86e4a69f06141c450038b22400a9a6c8530fee1b929a5c4631f1d4d2623484aea68f03ac16c80b121861e5a8c6c6e5231a16da9a2c7110c3e0dca9a1c6e70fee20829a0c6dd0b8d4cfe2f6866d0d194cf60ec933b8a72161a99cc66f21054cde37184f2a66b49c438853338b3611e43e78808a663113c201532f8b9e0b54344532d853a0a8c17980bca65711b41fe518990aa214c40387f70b3a1b9c0ff9188a6531acc19f4fb3860a3eca993c1871f673ecc19f816b0251207e10c86530539200e401881e9e373c6c42953258bba166a991c2a5054208341388034a6430e5c385531f8d621bf298ec6410e054c6e7c3870ea6330e543824fa39f461c3a98bc4e50d75482e329920aa62b4c4480c53138c1222740455311822a045c93cc6f10dda1aea09dc02f005204ec93c530f821e4be2986c0e303954c2e0b286f30dde4c260a29307822e045435d5305812e03d405e929d01aa4c0e22f867f24614c0620692ff8f961d3290cc6270c621232248c60f24321852245c4910c56122a97ec487090618ea3bcc0f10ef2135297dc125069e1eb43aa52f982d204a2163c2c72461088e2da8222a5ef194c2d552f582ca4bce1278366a5e31d5c09952ef806e03b439452ed82de03dc7c252eb8dea114430885b125d31bd496692e78c961842972c6c10b6112de3e58760896312c425b52e38aea3de2970c613010a152a96fc07f0a954b76099801104414b6e225842e9abf19ec6af52d98cfa0ed438f52d78c4e18c424752318caa48c296ac5051c594b4e0b8854aa5a31a147c050bd8076175c2e890bca59f17441f852cd8dea184a965c11320314b2693481290a9a1afc08750458c824112963cee9258b15cc77052c388721cd2960c62b0c720a7295fc241007601240a88736a57b097422886f50c294aee2818134a573168c1ff52b782321aea95ac1f50435092e125822aa567168c30a52b1824a002c05852af8a220512956c4fb0a894aae0868128a5531bd41b352a7813202f2952c3dd203a17bc1ff52a3811a030c05992a1a1861d1292bc12524ae04d294fc10902f604d43ad8766a53b025c07a80d6a5371a6435092998e223e5c1b9529784a6086a822d0450e054a568389254a527053c94181090e8e1d6c09a4f85808a3e12009c73700da1d743e5813500261032948c5a308054a3e272851c9e371fdc3734e759e463c6c2b98e74a51b185c388528b8e7220c2944d0db0b354a1e0848132a50b03940718e64a5070254061528181e2039c6b7527f807200f401d8dcea4fb110466c527ba30a1c1a93cc4e90a3949de366906b20a2209a93ac6b30d72147280ec447203949ce136863aa4e31fdc429526f83d2080a936cfad07f24072935c045007e1232934c16d025d499e137838aa4cb05c42a2808303c9498e186838ca4c340d4383525f8a4e048c92ec4df09e9496e0b1814681b703dc06d5259824a495e3a78758a4ab19dc31d52538cd21c5a928c123063d493e1218736a49b191c917524b8226050a924c6450e25491e5c684bb170149163638712a48719dc36e84270b8d490609189eea47f162c414523d872a3e5291dc2e107420f4a91cc39d23a948de07f81e4a46b09ac150523384d60b3a918c26b0c7548be1f7859ea26b2bac25d8af8a0270c1489a9012a45b0e0435d522ba0e218ea914c7990f520d5a8b5c6c122d51c4e38190350e25489e15184850b61489617083b6a44714dc90a51e98e3a1c7c35991e8a4431b7435d521f88be470633b91c0a0cf1af4833521d8da61c7290dc0970069486636a85cca42f1b549074275874e09d290ac6d7241d484e369920ea42314a4279520f8d7e0d7437d520d82c20502905c2190b55482636e85c8a40f0c141c4427984f20e2a13ac275237548161cc8706a407186438152018e7220fa8ffd093039547f639a8746a3f70224042854ca3f3212c3844fa78d7e3e9a8fbc639054147d60b38146a3e703ec24651f187320e5c57051ef849e08c28f6c081010a07928f5c6a70d5a1c6c8f4c633070d427e0c48187070a427a8f3c61d0e1d47961828340852b0a5431d51e382c605028d0c3992341478610c91df8ca616c28eec65107fd476e17f8378a3b3137c27951d79f4615e28eac26f070d474e18286ba86271f843fb882909ea0c4c37451d18886092485bd0b709ad473e428872b0e0547363228702a39709bc8dd51c9841a0a728e3c16f0115451e2319146a38b15742c250678daa419a8e1c47710921db40d151c1884e12ba8dfc6cf0a4e46f63fd8578a3770e6c80951b98bde1bda8dbc3e107f546d636c86750e3145ce1d39172a3670d7437c51b18f761f623fdc7fb0ff21cac7c391af8e06185c38751ad8b9e10142e350678bde419a8d0c1230341419e2e385cb0c4e19e483391a1045546ae2e785250dc946a681a8704a34f) (q (ReplayFast.packedGroup 6 0x492a9ffc03f01f6022a3a0c7690e8202ca9fec67b0e414fee32590f4858b12ac256863a85770aec162863aa7f3021404385c30c254fde11d834ea567113c95953f580964fce39987ad069d4fc6041808107fe4fbe019821aa7db053c08490d302654fae0b681289fa7020c7e94207846e07a410340058f921cdc002840ca55f03bc95740a181420aec06c4cf7866e4e3a416c82d19ee064467e496592fa25ac1d28964a7d3027c827529381c64a4a9f2c63727c930fe61f8c8519520c7462153e781c630ca9f2c2a3252e0a82868c31902ae0492662c14d020a04ca5e2c5d11789330e2c78591161f2c2c58785d5161932366618cc508763362640cc8121a232329f1c31d24dd4f860ae815518954f7e07a809701a94f76654819d18454f6e07493d9811e02c294bc58f0b2a4a5a9ebc16d0a99311607980e518652c660b0810b02512c5658c8b14987f4f5c6228317187d4f5e18c831b190d23061ed88c09903090c11e8c80991300f401d8c889987110c21f8cc2a7ab07a485d4c6998d2066c0c88c3a98d331140c68c68a7a703a40788c26a7a31cd4398873f25631d3c9584ca5890a1002612cca5184a06646224ca5833632929e7c02100de02f29e6c33318014f2e66c857519bd4f2604b80d8a78f40241174ca5833a3062648cc91194a08e464e4c91848e08f46484cd7a78e334c2b88cd6a78f15d42b98cdca78b05cc224854ca7871d7409a49ed99d6163c2c889ec95eb2bd409189caa78305a409748c189fe23029d5c10d025927b64f693ab277f17542ee89e09633174458c53bd81c21cda9ddc74301814ee639e81cca76f4bc43b84c018b1e16546664bfd97fa2fec2ee8c0097fb174c2ea8bfca76b00a405e53b3829e04d29d8cceb19c61b8c65953af88a218429d6cf971f294eae2c7859113d327a42e989e2a753032c25a53a78b22165411753a58b1e165412b821aa747095c14f51578c8e0fbc8ab53a1998e13c467142f785ee1a4a9cfc58f0b260ffa9ced0c301614e6e6718cdb0aea31fa9ccc2f104ba1a3a6cec0411b3927b62c7859113d727944f685d113d54e3e0b5812ea5eb163c2c8807500e6183a957c7350bd1482e3ce82d8a3270d1c165508f8d5e1aa48c94ff78ace28ea7fac18302fe413a666c255043531866668cdd0a0631826cec10d0132413a4a9c58f0b22251e04380850c1d250632d86c70e2124de360920a801301240048d68918311042b78499081a46c426a48bd8e661eb47ff485b8c4e18b4167485983f20c3a2e2c3470b4f194c7d6433b82ce4aba02cc1670a22015e2248548801300240268d9f00ae14446d280590676358c2e28d9d1f120f7402e86c10b42169c6d545c58676358c0268d9f00ae14442788da4867701640268d9f00ae14446d28009009635f47ea833b066e1afc3608d791b1201746ce85c51b56094484745c58dc616644a9405d87ba0ffa02cc04d1b3e015c2888da51b5200240258d7d0112107c22584471fc208bc6d58da11b3a35e4017856f0b3213c46b18fd525f21b042c3894080af01346cf80571b4a01640438447028a367408584f11ac5016602b8da5009a367c0258d7d1fea36ac02c814502c605946c486ff0dc624dc2938587128d016600480310216358c02e85a70d820ffc02c45a78012012c6be92f51b121b8c46084f1063636746bc85a707fd01760268d9f1f1201662788d9c80af01346cf804b1afa3fd46d5800902ce11240a2854902161afc7c486f30d7a358c6ce8d89068e35e418d8599117900260258d7d009a367c61c800902ce1444224814500624c1c2e2842c8013012c6be8009049e094437f8d891b4a36ac37188f8801330e40268d9f009635f40048d7502c601646c48057028a00bc98385c5045d015e0258d7d02c601346cf8c390a2e015c98381f9028208bc0d39391083e35b497a81db078e0c9c8008d911ac6065442c4059801235d40b1804b1afa01346cf8c3900b2017428b930703b6050202ec1451fee1714983405b88d212d202cc0091aea058c0258d7d009a367c61c8059045e00bc0fc8057028901666d2804b1afa01346cf80511872170c2e293911b564c1c371814510b6107c04540578a2a145c35d4009838a012c6be804d1b3e30e402d85150a2e1aec98381f9001208bc1198085049a093c0a083ad07a900260268d9f1872145c28a86bb09f636949c7804b1afa002402b80590b864e446d5805d0dc6362497a831106460c9c6c88d6303a6066c9cbc7730e9e049202ec05700b2017486347c78fd217a202dcda5009635f40268d9f272e16cc2e185c52722016c6d545e98eea074a02dcc39260e4e3c0258d7d009a367c02b805900ba016c9cc8d890dc6051404381611ac6074c27887751b3a1f1c1ee85e90b2e0ffa9ccc16525ea051418481170d754e5e6d2804b1afa01346cf901d1b3a4e5c7f08ff51af216bc6d58599125e14a44a953979fea4e5c0b286fea72f05147fa802f0dfe4e56127822ea727042c0b08144a723170c2e286f6a71f15c46d4538d861609dc1c351978b9a465c2e3538b8b62095c7d653898996130454c53878ca20fdc2d853858caa0a8a9c1c18904f14e060b681269f4714b43638fa30af14dfe07b9186a6fb014402781c29f7b061482b8fbca6f73eec1c6537988c615742ab4fbd830a3ef282bc6b920ad4dde1d59022a6e7) (ReplayFast.packedGroup 6 0x184c7d6553b9f76415c1c7553981a606fa7cfc2111f3d41fe33f907eaa6f0bd43278692a21b19b4348910d21d94ca63539328a39309b48e4414382ca050a997c67905964cbc2e45535819612c29bdc18526f554ce08581428b3b19142ce505b8d720c2482d855aaa6311a484f552f884612baa96c5550aae13b4a95c46f006954a6275846d0aa540fe231903eaa4f08340fe55258d6a18eaa91c67109695486327826f05393c6e78d8940aa3f09ac327863aaa3b112c21447fd8c9e11a43fe551b89ca451aa8cc6270d4e1c6aa8bc3d307a20b541a49343a6861a22a8ac02b04da4cb2a89d1a90e21544698c90a52479543e0ef83ad07a553ce12d94f2a17b176485e53138c0e4c4a94ac5912529004e0248012a44f194491347d781da1f5aa4fc151293d0c9e0b58326800b013400252fb82ae4bea8c8c6d123214c2e2c8930a87cb01541f255038d82540aa86c07f2555538622094e0a1a70424869550b8d8e4daa09dc07902754c360ad930ca41b042c90652eb84ba4baa970c45125c149b6328926ca537187494d5119810e4462427c629109d210e01c8842a9770964a5d548d81ce5232a04c0e72811503e073940ea80b10fca025417888e505a95dc153257552a623694a8a7c708dc9f153998c9e4e62951c0e125454bb612e92ec844708f411152e988a24ba2966c25d25994a9622792a4a3331b548cc51798d9245e2a84c44d0a9153de0b394f6a8f3095ca3c54e78896539aa71c25729c502a623280a8a8370954a0d52b384ae4aca954c25d255150462279410a8e70944a39541f889a507a937c23724dd4c9631f9324a7cb18a49f253db831e4f6a41dc66310754cfe325933ea50b039c942528181e64a0241ac6cd106920ae0a6882a904f1b3441348178082205aa83c16925550026023800880bb111c02e53c981ea4f22a82c44d273d478636091e0a33f111c8cf502783e2409a810c44720410b4e33f80d305a5533618494ccaa0708648f08485270912069188481053d54063db94ff90961c1aa7ec6170c364a62a7dc4510a9953e6231902ea167096485954f78a26051267bc16b19ed52661fd949907fd53d622080f30e5153ce17c8612a8f3113ca3c4cf799ee0cd2a77c1b329de53c633f9186a9df06cc8b254ed8dba172a009c013000a000c9e154eb847a1664a74c1e90409028e35e85aa814303e406c80a10145539e2e1842aa9cb18ac25a5291889e4a42a71c5a3043553862b7849d09a9537e3278690a9bb03e48c354db81c2023424e8573281e1f563ea84d4a9b318cc31c84b88e7b1cf480a54d78c4e18cc14e54d585ba534e3cd8776a9a31b5c29154cf814e029431d54cd860e00d2125c1f10495532e338845f0c9a18eaa64c60d030e00d21dac67d076a1c6aa63c307061241c2a62c2bb01f2344a23cc45508f1530e821868aa9831aac35886fa905f146c36b882f0a3152fe33e87190d5e18eaa5ec0e30bd152ee12a83c7053551f6941810928f94b7e3a187570186002c09942d181064b7a164c2d10c660b22554c67b0cfa19d455454b98b1a196440a54b7860a0e6c7d354b58caa1222a59c4ed0aa552c610781fca95f477424754ad908e201c2cf54ab81ee45922acc16902524aac0888558a95300b401884eb031615627b4c6d10a5246427aec641263102a605c82710151368e6d18f6909363d72a53c66d0b8d52962318556a87f10ec1ed8499287d1f5ea1484990fad528e39b87eb0a6552861fd945d07be12baa4fc353293b513c09954158852505421652b782364adaa4dc08d01c202caa4cc6510b550a0e141863a802b0054102549787b65152a4ac49928a9524e0f48220a92300f421d8736a7734ee4059548f8892022aa46c095281150960c7803701e2053ca12548b8dde1bcc0875489809a433aa43c47109a947f68fe9282a90b1ddc0e654838afe52060b8854c854b1144a3d429b853618b4152547f86220d3aa3ecfab026551ee0b893fea8f3168c308547783524c12a3ac199256307549588772a55305cc95454738b8608ba9cbd397039951c69d9946fa18a074aa36c19328ad51ae22783fea8d3112c21654678b4e086aa32c0fb28c7121405e546182e61bd42288548a76f4edc0e5545f81f602f280dc1252036072aa2ec3dd088e0feaa2dc44d0a89516607684770165515e04780b2a86b1b6c9fe47d78fb21f5c3dd90c3286a515621a840ca1a7053c8698134a8a70544124945182660d54a27c7ad0ebd51360708477093a4a8a925c1a72495512e04680e1018551262fe864b0d1d511e2248428a88b044c0a25443812e03d405e544183665002a1fc505081950f612b8ff0a877042c19d54399f564a0aa1bc67b0e3d50d600780b2a867026441e5431821a4faa961c04d258550be00d8023011550b60fa830ea8570064010808aa02340440944335821e04a2192c335064a1aeaa14c43509321352958d0c32561509e03f80830a99509602491fea847002c059542182564046808810ea83f12141fd541d8dae1b54216541b864a086aa0cc25d0c210c9e0958327066e1aeaa0bc3dd203a10a4a0ac6770b91504e1978ffc8137026c04e863aa823168c1fe540f893a030a95cc44f2571503615a80c0a8171dd40e554098936030aa03c1ad2609263e4d98395131d50161ed85b5081d500e0db918685ef193c17b540182ce)))) (q (q (ReplayFast.packedGroup 6 0x54ce4cf8b63072e3f04363883f1f0e3f2c388861f0cce0ddca998b42ad2343acb47c2c904a245dab06c64b2c195a3637096578a86595ab45c26b103d595eb2b8b4eab87211c422880f0fee570c8548b5cab87175432c8fe50b6e1b945a784050a4a570aae9c5dd2ba55a2636e842726b25a1e9658522ad0b09441185683830a415c9a956818baa16dab3fc6c7211559f63f184f4acf70bd489e528b89be4a2ab3ccf97128159de2c8860b19d5577e26f95deaceb0264a2f567385fe0c82b38c34907a959be0bb855aa1130bac84447df8d961f7ab36c2ff0d8e4a661d2866904c64a62b35c17f00691f7e26f85290e721f7ab34c7db0f55599e2ee858b0d8e215442988070fee574c414566581a619fc83f8639059d48be323922f220a07fc2e794d70d1d598e6e1855e902b1dc40e9466b8cd6115440a566185ea0f4ab2fc0d3038159768628136ab6f18cc15047878246596a392c757080a56da22ec64b1f59116e327829e860319842c683a5101e0dc418183011026117422d849f0e4a593c4138787047a0882b2dc8450fc213d2946d28d0e0559669e481beacaf14a479d565587ee0f9a1a6c531069a1ba2a95d5292a56154a9a2c83f1f0e3f2c9a251aba48646ac9ac565384924beab28c64f0541593e33085baac9b0e94b16556d873255b28a6d14d0e0d592e17f95f0ac930bfc8d6c26306f12fee2ee8bfa917b091445e45078d9614a426f87e50fee141c8d68fe4ac430e54b10564785fe480498c56458c7e204a06bc0f701ad2bce5798ae8ac87137c99b5641a05e18c4841563f9e4a3cbc3718eeeac7b18c47c74af3961212f4579563b830a405aaafc6db0d7541862c6866320c14b96aaf92e4ac730ca435d56378abe3e72afdd5fb1f1d56260218041068954ce0bb8f9082c30584a99513f8f9a201c2c586472b1244fa391c30306021c8c3bd8202ac6b38047bb84f11ea958ce135864f05c6550ab18c6e109f614a42a18efaac5f19c4348562d8cd21c42b15cf8712813fde7fb8a46ac53196c94dc6412a251a963398ffa8c43188435288290f6e214c9a246218c424a6ab13c1231c01589632d9512ac4707040de809f01b15886a808f94ac3f4984388561d9e4a3c442788decac37023407080b4aa3f19cca8f5619889a1532b0bc44b0a3558569e481baab5b06240c3904ea99f533cad656138cfa3feab08ce931c0206646aa438f876606141c7560f89da062ab06c5ed0d21582e22f848ca4b304140a692589a1f067c6875609aaa6465aacbd4fb08a2565a945c6cb25163f92b03c44d0805557e02280430b614b96aaf92e4ab17137cac55397831a4e5ab02c463091d4cde88283ef266d577e2948fe52bbe13cab01c5cf0d21580638387a38f46212aaffc289067957f622f86710c9a12bc6e1805d091a02e405d80d4abf7416cafcc6350d7557de0c29378abeb1574aca505b860e416aaf9d4cd0d7557c626f958eabdf18843508372abdb14dcaf5c6d7251d4cbe114932eabd316641f8531f8d564c7aaf3c4430e69579649b8ba6abc70fbc23c55e18cfe12d2aefc5cf07d23eb2aeec6d50b8d576e0ab84f4abb31ab435986fcabaf115440951838c9219ac8c155d5893216daae9c6e509de4c92ae8c18d09e9573e02980550b99573631c829eab9708843c5875ca147196485141798eca05e2ae4d1e1164d571e32c85d50d9216e2ae2c8072b39570e36d935aab83194c2d655bfa19207329dcc08f01d2063c9dc55bd8ca23eb2addc1070249496692c8132a72f041c0aa9396ab7300e401e84f6ab6f331428455b58baa1b24373558f8b1a563aad9c10f0259005e3c68016ab6311a42ab5101806200cc88055af897a11e2ad6d2b7031556ae234907eab5311bc23694cd006a083419f55a788c6566241cc839101e20eaad2c0c90201568e36485b6ab431f8c39d559f8b1a198c409521189be4842ac9c65d2b2544ee33f913aab3b0fbc992559b8fb250a2accc67f095d3f963658fe4ab2f021430a5595a6f254a47e75593897a1a1a401c65d0bba18fc1f784bd264a200c343554584d65514aa19027053956469d58b190379563e3688828ab1b173c49b5527860e549aac5c52909e956261308812ab0f11341fd552784da549aac2c62b0c720a8a240c3e12afd0f7e13583df0caa09ac2c791e1043212021efc58f0ca647841ef957eab07010c01f829aa5cb4b94abe85aaab0300b4018818aaaff478449b957d889e0feaabdc45f091d55e611495789ff319347fc55798dba43b273bc45508f934ee6f38d3b033239daabbc19f1ced3f3624c8fccaaeb084c19e557382d64aaaab8c26f060a0e7c1c650818cba4202851c5d50d113eee7dd905707193e7e3608f9e871f0e3c3198639214555be358855aaadb048c6f3556b813602f2996d32d01320a8aab4c45f20fd0f7e1ef863aaacf189c3188488aacb0f7c2005563889a0ffaab0c6d50b913e7e3288fad1f3e16aaaafc211006955761ef83faaab701b43ee84d4aab307fcaabc6bd0bde419c2d585af088e0f7432883faaaab1b2c29486e8aaa701542128034aaa3093c116554f8c62156aaa6c7ff1039552e16582c90cfe4592aa4c22900695496a928552aa8f175460755458542510c16455438542510c9195541a32e18c41f3553f80a2013c0e0553da8ba3eb4225938aa483490458d538ba716) (ReplayFast.packedGroup 6 0x44fa139c27322755ce681a9152ac8705c4045844909614f5606984691f9e10847e842e385c61f8442291cd267e2c9a171d2431646137c29484f305c619343258b1f07de2c9a171d2431646137c29484f307d219dc34893d5164e3eb42d686a70b920b8c12553d58cee1a449218b2309be14a427a811f09e60fa4365858b239a0fbcb458845163e0bf43fb831328361ba4561834927aa0a241a153d58cee1a9c2e49003057309340fb82b904551c96363852522a61c9442388450cc2196c40387e10fee2ca459586e50dd24cfcb218b268e4b2c943638525119e232c8a98649108e211441f8807100a1f843f287f71f0e1b9437487110b9e09249ea84432c862c9c9fd8b2b0baa133c59492430cee2c8c26f958b02ae11a43948725095d590e2e785d3266e2ca426f924316454f561d18349119a23447b8857f14220f5416a868b16564fecb548b272c862c8a96ec23727a91e263ad878925b95cde04680c0ae6b153c35d530788e251720a3c14702821b5c98357339dca37742788ed8824f05a4093567d8a1e12c23d0d67d0f415cc62928586ae5f14ac8a4572d8b3a436c8e653998c9a1a4a178c2f1273159de2c79676abd310fcaf45577833255daa70c0e729c104ee038813aa61b0644986566b874259aab61c6cf2d85593e366964ea8371934b0552ed809e4bb2966c451259907d60fa941aae573fc4045804f09614fd601d93f4ae2b0d64b8a572981021852b93c64d0d1d5c962e98c10ae47588c07c81c0ae43191cb7e50ada15a1c621efc67305c60f7ab8fc1450052044c06c81beae3b0ec4811571b8c62154ab8cc6a7210d417e1d6905eae2f19dc02d571584ae0cf2b89c6d91fd95c463538718ae1f19bca9b570d83324a8a586c5d50ba62c32440c881219d5c2e02680490a115be6b7c91ccae131774b7d570785ea0e8410c96d4adfb0fbcb7e570580ba171ab81c5ed0b595b4633b96d0adf3174cb7c51c188d24702b80c65d103d5bfe0698fd0adfb12ec23c56fb8cba1304343529f812a4a7ab7cd18522615bde1d890a8a01f1b6c35d8523201e059c9838140adeb1b6cb79c3b10e3949ee93d86e8ade35aa434a5257820a495a1b9c26306e542063219080ad8f1b74b6356d1ada20742b77c5cf29bd5bb6136822a87fb0f741fe56eb81960402b74c55f2b615b9e2b18f78adcb130434556e38cb61a1a7dcc5651f714d5625d9354a51b1fec2bb4831906620c43958f87251948ae338922aabaf1924aeb56e18b16191cb6e56df85ea193c88356dd8cd2098c4094baf8982132c5d756db89962b9ab6cc56520ed3e8e33385651f455b5e1a3960d1fc14ba612e92e8aa8709acaa156d5a9ae54dab69c52b0aed5b462139696aa67077ca9956cf85d65b361d6912cad9709ac33982e305955b262028826ad8f109c291508d8ce24232b62c565098215dab61c6670ace1c5ab60c3ad03795afe6f68dcb032206746dd92a71a155af681796bb8c5618c434756b98dba19e42e456b7810201fc1b356b58c9a4222b59c27b051618eab58c1971a4d5abe1db83d2ad5b193c84456ab8b9e1a52b54d33d0b0e14d417c56318bea1b74336841f0b8d543e175950eab8706ec0de83ad279154e63cc82d8aa670eb4a9c53bb8d56451a9abc26f26ad4d0636e851c903f115425e90810d0e11ec12385cf015e02b49a082d9080a1e549dd84a48c43139436e92212b8614622f4c6c12bbd029605296a9014a207c1dc83bb077a0e441d186e116c61b1c1ce8b252a66150c5a784df0a5258c43108e8f1dca0bfc0ad80ef048a0d3c3d485e8903f029440f96a98762286240fcb630d8e02941d196a9074e2a04334871110a21cac4cf92050e064734565864116b609bc40f8b5ead531b8459295330a862d3c2948f25072e267aa99cb25014a0e8ca99563dac7a420ab53c64b25cb1b0497255d38fee162cae956a58b7a148ab51c11f0679207e17a881eaba7574c41452218b224882b50c21923c2121414d53418cf24d02b4fd57104321b04993431f82460e4c18f569d90a25a6e39591ccad33544c30f87b0aadf11a4ab78fecac1b19b4b0648e58c821c0cb458847108a201c3fb95d2814b239c47280a52d322b2c4cf839902461c1c42287e12b162d3cb418a18ad330e6c1828389030a2862993c305264d5a2e2c5920123995a2621083e6acdf05bc0f2566b85c25a2ab2bc4532cdd570e183905b084a3f3a910c4e5244155161709544a7330954a6b9398a25f00bc0c541d189ca5a247c840a5acae029459241cf839e018c0e840a5814a59ac5a786cb20462d7cae1912eacd702945a78b63074a2a0450c912f107e3e1c825966aa25f3f044cf40a5a6ca1b8405288e511ce2d8c5af86c7074a190432d8a8114321c0c423883f101e20147c3908b225e2d742ea85b70d0e1264b35d5ab168544be36e8679265e5a5c2128fcf2d25029637088e511ce2d8c1d28a8114320bac33980a52d263fd4b35855f205e18ac31c82cf0596510c897566b874a1a9454040a585d602927fdc5910cf23feaaa4d153206a412a997c273265d029633984e50b225a5c21280a50abe154c80b863908de05fcaa482ca814b19cc2318ff91f1e0294139966aad2f1b7427285230a32171cb46c13d29f5595e370968d26ca595ab46d68d2a662c92b4ac1772d273e3c80b84630abd4d161cb93451f81)) (q (ReplayFast.packedGroup 6 0x115c01d87228b772f7449283850d7e1aac2b285670b762fac5fa9147153e2ee22ddc92517ba199c2b283850c8a162c35f83110d56417c8e68847100e1f34407913f180e298c8a3852117922ea41f784552bae441492684792dc209941218443103212643bd87830f0a1fbc2f586cd044216ea89fc6ab070a1afc54f91ab228e2d8282fc6bf08c62cf4229862b124a199c1c29153227e211a601c6ab0d4e203c4138405095e148c258953529dd2f761c291cd124a40fc32d86bf107e3e1c38786cf16ae249481f865b107e3e1c38a83a3213221243968847100a1afc82f8385232e46ac9ac8a9f17ba406c6015359870a18fc265868b0af60b540e283d526a70cc41e951ab8d7e2cf28cbc3a3213243745e0510d8d7e2cb286ec6bf0d5a4d4c5b789a7165a21347fd8a88a0bf249481f83850d7e417c86e8a9f167a1afca8d8b56953f18fc1f78a9f22a543a61f78f52a1bb417c824904aa0bf196c82f904990a21cac824505f8d7e1c3c3678b4b0d7e417c8e08b56a0bf426435f8b6ea09347341c2503f8d7e2dca80dc6bf2da13ebe35f8b4a9f27196c38a4925924a2f0635f8a209747130438188411f5d2dfe3538fec953f4124ad74a938abe3e6a52cd0dd220928f62938ee49463575434349bf820e26160aa901a925f108c8cb49258d7e2ddc48cc6a72de51e4e1d6976920bd186e3d9872b1f250e1635f86c1070a2da22f3c6731ff1127e3538fdc870b1b0435f849f2ca60e14052852d0bce1904381883f10923e1c39697472d8a2d44b688b448bcf186c24f86c10d522d9c33685e722a61e4c54f903f13091e4eb298385014a179c38186170c7a127c3608b670cda598c363870f10a61fdc89885cf21d1179e2f387928f5f0924296857708865d923c9c61b1525179eb2986c7070a029429688450fee1ba489882490fc22e84424872d107e3e1c24f86c116ce19b42d986bf0d4e598cbad870f0aee141c0ad866701e2110c2f387ef00da2494b68892e8c37594c1c280a50cd21b1c3d7871110a21cac38186410c7a186c42a8793106244c42e7849f0d821a9c48c8fc1221a278a48cc5cf0d821a9c8868a591746245e0c295708f5f594c3348385014a14b4363849f0b660c441d289172eb61c3c3fd885310a215dc3fb872b22621ba438182490886056c32085e7069e1fbc3d74917aca60e14052849f0d821ab42b28563122e20cc3959153123228c248bc385014a594c2b185650d8e127c36086ad122e2466bb18b26922f28f440f8a48870b1b041c289a0903f1aac8d54385aca60e1441f8f870d8e245c360881f1505245e3608669109a1c441d191cb164d0e161c2839f137d0e168a9849f0d8226fc8e5957116fe246448b87030c7a19041c2866d17812dfe36089bf2ae2061424f86a9207e19b4381864114b126fe3609653103e454c9dd8b7f137e213454f481f8d82207c1d68a1a903f1b0424f86ab2eda594cbb783492aaa2d4436386e90a4a4d645a28331054e451c59b864922a6211c3e687d3100a286ca878b670cb6207c4d0576f8d82286c0ef82e107a95db636088330e56454c59b96b5263a2d9abb5c44b04ae1852b63c4630ab55a36246855eaca75dac8da849ea13f490c9ac968d2d8d28c65248a3d243e28c21c2c385213e4cb41069058860714b4422883f0fc21fdc7e5837b0d461a7418184f52262594c374576b8d822daa9a7c6ad2ec521363348263074a0e5c4268fc09f470134025964e974300e401e84f88d4b0ea49a7449f8d4a127c1d486c114351a968e5849f893e1a943608fa3181e2e843638669074a1c44428872b1f8227827d1c6c1164e1b047d1849f16d53e8e35286c90d820c4435583a520d6214c42887f70e56454c7e0976b014a14b489887032ece1ba4124863d1f46173c4e590f513c53e8e33486c70e22215c396852d0aca3e8c2bb815b01e20d3c3d4940a893f1a9c38c86c10d7e19bc30586570d4e3fb43528b6716ca19043818847101e163436485d51f024d7c82282a9168a204c24f85b6aecb15e42bb815b01e24fcaa8bc39b071147ae8c291528d4b1a945494be187560e6c8f546a597c21a943608b6b0d4e19f438d4be18d821a941d78b6a8d4b5d940528a932a2e0e8c3608be104ea1aa45d0906d0c8219245d186a516fd2f863608be110a21cac7e091530d525db44df951b0d4a4c0c4ea89e31ed2272abb6c6c113c12f86363906b0e22199c5f0846920fe295aa8bc6c12a2e2d92bb5d147137d545e5499765014a1b0450d86c103be545c5b3950f2ed30cc4bb455178cc21b1c32085d5208a545c16a833107a95da6175912caecb5d94549c6c1150526165498fc113095d96bb297690a5a5d9c36486c116d61984b31870f10a621443fb872b22621c0c2e7863d21d62d9ab31c56d0d8215942b18a1b16ce2d145a88f9d01a6598abb4c6c116c95d9636086a72ec95d9e36486410baa4da2bb2cfdd15054d7e32095c726be1c0abb1c3a907364d3a556c65d0cbe2ab2bb0d14713315d7e7c396c2aebb17f434a575b8a5a1b1c8de57598cf612ba8b1c09f22c55d5e2579755889210b2ba9c09f03155d4636b86fcae9f0bd4b28574d8c9617f4346574b88d25bfaba4c67b1f155d1e2b1908b8d9e422aba2c641239e422aba1c5fd2e830bd434a573f898219042bb88410e055cf61d8921cae771b1c387513f8742) (q (ReplayFast.packedGroup 6 0x11a41c286bf228e077c3c99523036e12bc2c386a5080a1494547872500ae05cc1e883910c8a427453f8b3d14f51c962349523009e077c8e088f12d510b8e35584930d5a5d8c22b838506221a9c8e68847101e27e449387ef0e4a0b8c8e08523165210142e988268e4b1aac1c291cd108a1fdc356976308ae1b1c2b691312df22a4c2e782b916510b8e17186ab0d5a5d8c22b80a5228e077c5bd87250b0d0b8e1c291cd108a1fdc356976308ae3f942e785d305c62ca2493c6ad2ec6135c22b83850d56249c5cb85290ac62cf40529147170127e68e688450fee211c40288070d8e17748988be6924f0e1435591cd108e3e6423486ad2ec6115c8e08b290ba6300a0e8c4d7207e115c1c286ab13f228540e88a170ac6406c49349f988ae135c1c286ab0aca02948a38a1322a62f3442389f9143d40fe22b86c7070a1aac50e91cd0ba6211c42288070fee45b48988927924e284a80dc52916793ebe24b8812900355a43c98b3b10022db25facb490f2629f259ec3ef22a6468c8ec4a8f8d8e2cf2546c5d3231920061c284570ba61aac353916d22ae200429287ff2d92146240fca8d103e2a3a38ac4570d8e1c5440f8b8c97d7141c1a74be78c8a1b1c32d85dd179a4c94344868726a2167437383ed047e03cc29884d52cd20d3a5e6d59d1753436c8a94b3d8ba6463c41349f783920682283c5e30482167226bc457070a191428384710d8e0c44824967f0e1e199c59e80a517821c0cbad88450ff615dc3fb80f10dd21b940ad85e10bc60d3cb3484d6924f451c052491388c63f3c7c747af88c63e3c0c1817f0c9a1aac35486a70fde532c338805b0a4649ac0278bcc8573193435486a70cda43b47fc82b90d211a960ef93532259141e22b86c7070a141c334969d0e1d141e1c289f70d4a141c3d787930d821a9c53d8a8507de19b47ab93312e091ebe352868308ae1b1c1c283110d5602945e091cd2eb6211c422883f0ff6201c3f087e50fee3e1c2bb8ba122621ba438780f10bc2178c0ad866712262a4c3d784df2e164cdc85b47af8d8e1c3c33389230f5d244e22b86c7014a0e148e6883f1f0e1c3c33386572eb62f0442287f70dd2056c3fd857701e227dc352850712261aac5498b469227115c1c280a50fee44c42f185e10b9e2f043f08ba10d061b0435f86ab0d4e171c84f805d1752244c85b46a588ae2cf40528bc10d4a1b1c1c283110d564734422883f15261fec3f087f71f0e2e8489886e90e1e199c49387ae8d4b2cf422b83850d4a2f0629680a4967b141c0ef856d08ae1b1c1c28e95167a2f042928f7301e24734422883f0fee3e1c374870f02b6199c0e987770fb61b942f084d89783141c5b7c1df0b0d2cf6b9886a493f3201c5e44507870a141c4fbd69d21311c565588275172d141e1c28507108a4732283c3852d3a1fdc22b86c70e2a1a9c38786570cce19a44fc850708ae2cf440f8a2704ea27da59eca2504ea27d24fccb2904ea27e2531c421095d259633386691519249635586a70a311c5638a8457070a1a9c322911b2a16211432b86610cce285450e85072382285a404c4692a451c561c8845706d21c341c2839710120e8c1b5871512f2259432782f50ce65ad4aa1480988ae1b1c92483848e2b599cb3f46a58d8e59fc938935088af2f04352880916de0e5c2b684570d56298c49287830e2924964928385239a20fc7c3904b1f5d298e59e8be7070a19143528925239a20fc7c386bf1696159483b8a6321320e8c86e4be796de0e1432286a5101224942b68397213a115c35f86ab0f062a225e6c42121552dbe35f910d269e288259ec6bf16ad298e42387cd2dfa2cf23c1c0d30f051c561c286a5124a446c41f8f870d7e1aac2b68a890cd20e9438a906b0aca158c5b78b4b213e2d5a404c6bf134d1fd617a94de8f9f149c92e46a58d7e298c352838517ea2f341f784570c8a193c17a83a11792441c40487f517ce1f3c42289f108aa11f4384839701562fac5d64c078aba1222352c6a517eb2fd422b86bf05ea0e84a9b86952daa18c433694790aba52d25fac6bf16c11a9635f8b61070a1a9442391cc97d709bc1504bdd8d561aa435382f507ae0c94b6a46a58d4a201c22b83851793193c17a83a1245d2a8e07e92a68d4b0e1432284570b161afc4e286a5170628d43c98aa3074a2f223c9c1df0f252f26355914f2cae5b72352c6bf0d5a0e6c3528a349753157c8744a63ae32115a47cc6110d29206635586a70a451fbe2348f990366548a3c1cdc3152517ae3bf87aa8b7707fc05583a105c20a6a22bc6bf0b762d2c3558457228e1afc2f58b608e47525c8d894288bd7249481f865b070a2f74355845708c64734423880f228e191435f85630bd6293c80d8a5f0ba21b348369053208a209c15584052b3227ea2f5cbdd124a158c355845708c6156c35f86a9030a17ac5cc89d9109a4c0c55945eb8d56115c231855b124a40fc1c291cd108e451c35f901b16de174460144cf8abe3dc223fc5d114bd115e2dd86bf08ae2d2a22cc4cf08fe03ac3454457870a4734423880708ae470481f86bf16de174488291aa88af1afc5b986bf23562d5c35f8a21124a0e148a98847100e196c88285df0b761afc35584571f322d2a22bc6bf070a454c423880711f2249436784df2d1620fc7c38711249a19142c58311030a44341b8881308b2) (ReplayFast.packedGroup 6 0x167411f859b07da00ec39287350fb2135429684ef0dd5141e29895db0dd513be32286890d0e03cc2ce823f124e166a0f6c783070a191415c8847100e166c1f6859d08ae21143fb880503a20c4437286e709de141cb4581ed0f5e220482286e50a622f047f288e52a3624ea493d4910f562faa472c68701e600ec85d47af88ae21143fb82b90dca2f043c18fe5066207443d7488186620ae42dc8457108a1fdc3c18fe503a2200c32e8b4d16b2207e90f8b70900707445ba45b98f060e1415c8457108a1fdc7f2833103a20e0c05285b90cb21eba2dcc38508ae21143fb82b9108e201c32286c90b361b942988383014a1e0c1f68fe5100a0cc40e885b90d0e1ebea8d8bf68b73115c36482b9108e203c2dc88450fee0e1440391790a0e16740e8831127ea03cc8228b748f070e1432282b9108e201c2cd83ed0b3a21143fb8805101e1c9419881d108ae0c445e585bb178e1b2432c905322f21b943448687046e14c407993f486630ae41c2872506610e0e36496f88663074459f845710060fa43d780a5070a1e0c19882b903a21aac32287ef0e06211441f87f71f9644c434e83910c7209842ad817707060de4515480385720e14400c64525121c0a3c1c7830572115c1c293bb0fdf2f0405286450e06211c42288070fc21fdc2ce91310dd607fc34d83492d4613d23d7c64d0f251e0e3c183850572193432283912236211c403859b07d21e4e2318c068f070e1415c8391223621143fb86a90662074422b80a522621b247fc866d14c10cc61c282b90c8a115c1988703108e201c2ce81ff178221143fb86eb06921f84372869b09ea047c87d4331a7760cc2392cba922091afe422915286630e1432282b903a20cc41c88a59167d0cc60ef8bdd03a22dd4198838508ae2f340e886ab228e2cfa198c331070a191415c81d108ae1afc35580a517821c0c4239767100a5bec5b8909f16990cc619886c183a22d62198c38508ae0ae47f2969b10650ae622b83850bba074436082b91796174c60a86450b9e454c80d884717ee1f349218be52dfa0cc405246c185720e1432284570ba607443928bc70d8230145e08703167a211c5f987cd2dfa58dc5f146c1870a115c2e981d10e4a1b04b6f8be28d830e1422b85d303a20ae43928331178d11f676c85991d410ae61c284570ba607445b88457070a17740e88b750b9e0ae219bc1a929550cc622a838507de11c43228457239a200c80d8847108a201c3e687e1220a45b423e95e30b9e1e4c0768385249a00ec22b91050bc6178440183ef08e2074436086ab0f061ebc7a886e31de60cc419b8f111be6067c5e489ee8f5f15b4292857f09f23a040cc815511011e4e0e886c10d560174ab2840108064354353892517ee529c5f947839eaa5594200840321aa1602352d1850e0916ee0e88b3f09af19d4b8842e39646470459041d183a20b8c26b84570d8e0e1435585bb0d4a1e0c33385650ace02948a391cd108e20fc7c38711074a1e4c5aa8bcd16651e4e40383850f262f2454d47838d56115c26b87830ac602948a3852905c616ec352838506222cf44dc884d13f22a643c98bb28f070b8c2dd8b408d4b1ab4bb184d708ae1e0c05285650ac62e1a2ddc5bb0d4a1e0e35591470d5a5d8c22b8385239a211c4038b1f179a45b4594910516561c962e787158cda1fd2352c5bb0d5a0b8cbb184d708ae02942b28b208b771a9402882e309ae115c36383850d7e0c442dd80a50aca2364322870313f25be44228b49168e1fdc3369697226210943c145bb88ae0b8c26b86c7070a162c18886ab228e191439287af108e20fc4028f870b76196c2ee88e513f21a1c4a083711f5d16ee38a87cd100e0e1432286ab228e2fd459d8a8707de115492685bb08f91c5640386ab228e0e143c98bc914f51a9635682e32ec6135c22b86c7070a1aac353851d0a4614942028a8f0d4a2ca45a389a30aca3f0442680a5108a2a143fb879326a22db2352c38505c6135c35386ab0a3a1494291805508ae191422486c70d7e0c4421287150d4a02942a685650e0601e44fc884516921fdc37287838b9e5a4c4cd8fcf109a55e453e46a588ae1c5435386ab0a46109428e852500aa0e1422486c70b16451c0ef85390e4a1a943d788450fee4d443c196c1150d1ebe8a98fc113311e0e9a886e511e62a1c2e78fcf04525ae2352c6ab070a162c22b86c70e4a19143c9889f14fa25fc17c8667072e1a941d195128e4b19a41d2884d04c61c444cd97612bae215238ac6ad09ae1a9c355851d0a4a0e1422b97630d8e4734422883f0fee3e1c37483490e2a0a9c334871116420e8c392471588ae1b1c26b86a70d56147429283850d5a5d8c2918055239a21143fb93510dca173c41f8f87084a112427d8783152a1c5448683ad2d72159411480a51f9e077c0de478388ae1b1c29286e906921b942e786ad2ec6135c35f86a70cda17243c18229075a1e4c2a6807902e23f3c0de47838d8e259438883a3103e1c962b280a503be5c8c89642e38f064704171872508ae124c3638385062219148e689f9108e21144d28b6d100e1fdc42685d32df2166c3728a87014a13bc400478385c61c9424984d708ae0e1418886ab0f06158c05291470a5227e459e8b3a8f0727e45aa472588ae1aac26b8725014a2a4c3c185630f5e29fc426899c8e4b19c435584571f32))))) (q (q (q (ReplayFast.packedGroup 6 0xa7227ecc1306ba427c2ca858f06c6086c55d86370d6e164427e83bf070e2b041ca8bdd174d2b0665e8abb85f633ac64a917b07720f1417d90b515762afe64f918f19812aee2c78591157e2b042e88abaa2f718bc31b83c507720b2a5ffcbff0ba2302284dc49320413056609858f0b222dccb928c14a11f423c222844319a5423e93e8cde991332246754cb58c8a52b48e64c958b2216549ca4c89993e16d46684c87865e4e3a4aecceb198e1664647493d82fa060482742fb85f6461437a918d078e161a17dc2fb230a0d749d284fd8c6e18a414e42fb85f64bd482f825d12a63e148c2835d274a32242c7859122f6423c218918d0dea1b842ca822f0c6e1adc1df83cb078a0e1c5ba84fd192a24b656a863f872a2cba27ec6b70c6e0e1c2c7859100962dac5b88ad5165e18fc17f8395190e32d411b84fc85f7461437a8629232e24b41b282fb262524b6357862f0c6a1ad42c88051009e01544ae84b30a3e24b484d893ca32f18bc3148692a31b46345b1518f8556329a8c6d18506ba4e9437a86370c524e6c1e383cb053946162c8858f0c1645e63179536a2db11448ab50e9a1d230ee0cc818f1875455e12d881ea27f300414e50b58c5e18a485a51158c6e18a417a829ca21b191452c5105a742314a877c32d05411a9635286e6a1db094411650e9a22a30f2871c6af0d521bea86ec3a107ad42ee12280ef05b9427e2c78591213d42de18d92faa157095c5d484510921427e58885d1162d32e632c865d17c513f665b8cb90ada31dc078815d0e12528c42284fd2b1d42466478cb30636314a82fc58f0b22414e04180810c1d304e2c88c130bba174460b4c138b1e1644aa38c12a0931a14653503f8ba659da819c6fb08a2450a809c11327d13fe6228860e93e327c40918b1c9fcf0744ac490129fbb03a40aa819903953ece0528b609f5f3a4c7b885731ef93dde7498f770aea3dc2790c62729c93c366178c53033231fa605cc0b1aa9379e0ed95a49a73181c304808a98173a4c0cc818f1c024aac7284c079b4212847ad4c039ee63d9424d8da897f31b5c2a64bf580e201d42a24bf38db613945bd4beb8ce20154027845f09652f9e6a78e4b032637ea5f0c6672e752f762e88b28979311242574bc7aa523f3ca964bb387321eba5d8c399240a1e8c1904ba9808650f25c0c44906761444018842896ff194c107951496f7014402a8522949b2dec50f4a41949a159c5204b7b965606145bd937d11e63ef25bdc3a9165508061f791a4815b048c2dd88490eda069405680af034221143f08847100e19241f78a59249a469427c8243088a080427084e302ba3f9a2dcc2e1053d0e3e0c2838f0d661ae42dc4abd89fe140c7184aa980aa523a550c3052a2d2a3e0da92ca951b3c346f384f11e4128ce810851a93f3066469c49ef81aa461c13c493b88be5782331c6d10cc5249e0e8863508de57ca48cd5f90ab523960e884e50db657ea38bc6cd0e2d0c0e27584ed0c560c0a235c46b019e12e23dac58b2c891cbe39783788d3f1a7c34c86a10f69220614985b0903f16442c78610900742440ea47efa2a6436c92647af8c821c12390c6412a211b060e88fb28cc7198c819466588da0f9a2f1c1230641178609693ab24c516ee3249194873f0e7cb4f459d813200d2283c64520d9135e351861f0c2e1ec222bd4fd2d310fb65e08c0b0a4e2fe21c2c1bd013e07021c1c1d1060a56249b8430388de118c97242e38b9a5dac2e441d1870607448da81d10d560b8c8a38457014a0c0c1c286a71fda1b02171c3ed0b3a0b8a24fc56d0abd0fb626b81d085c7115c1718529070a2cf40e886a7210e115c171852917625d9c5d94383870a115c171852906220cc40528b3d09de0c0c35591470cc90cc62b084df0d9614a432291cd108e211442488070fc21f943fb872d07da2e84b858fe52aaa178cbb2430392320742171c5e1070a115c39080a5239a211c40283830c8a141c0e8830306622ca499c82e32e12287a181c5e1070a115c39080a50706074418183a321522872181c5e1070a115c39080a5070647343228507093e0744188830302ee4ce49a58a1f179a16ea2f0c38508ae1c840e886a721de02941c196f716da17742f0478388be12ba390c457070a141c0e893390d4e5bcc50f8bcd0d56451c50945078a0e5c640e8450796aa115c1c285dd0a0e17861d087ee8a0f115c1c28bcd27762cca24fc507093e29fc99c81d08a0f141c5aa81d108ae0e1435385e1014a3f741c18675157917860e88457070a1aac8a891b5157a174c3929147154116ee2dd8b388a0f0e1422b8bcd0bba18fc2f08721014a141c8e6472183a21aac3538fdd228e29ea2f0c38508ae2f340e887210d561a9c7f68fdd0bc11c8622b838503a21a9c052838315523fb48418b408dd7012c96e45e1a28e2a62181c263229e0c0a1f6c3ed0bc2166a33ac67521051b061c18a3e8ccb16ec51945b9aa9e1c822cecb7f03a1141e82196fa893f127c0e844ef8d96102c3318a8c86632f840e842b98d96438a0f6c6650b6d07461c291cd0662200c22b85b90f060ae442287f71fca07b436081d1103e19740e88b4c83db115c423880505720e1432281ed2df602943c188450fee3f940e8951b16b107b622b81ed0d360ae442287f70fc2211c402880703a20e14188850711fe1914344868701e6) (ReplayFast.packedGroup 6 0xfc35786b50b22164c1618b1528d23fc40b6851c8ea703c460982891916330c027803f012e413c081828d00c61dec3bf8753183e4bc462e4c1f996e00fc616420581e2304c1448c8b198640cc64c804f007e025c8278103051a32dc03182050ef61dfc3a98c1f18ba30b62ce8ce318d2312418e8124983f018c978420583d20194102406780c6019c60f813498530f6c2064c23ab9604ca60fc75d0f921032609c0ef194d21f612382490486308c650459b886a1cda05bc4390e6d00066639505198e163c2c9946b000101a635786a92491000605b800100d2337c11e8c95193501a600080b7183e000443e823d182602dc2cd8c29193215d40344c29992a02da611c6370c52320c8778c0098433eac662406980d2019464a8c4118423204600831128e921f6609800100d2019405b859b2796313c43e8c0106220cb465d819b18464ac46164c2781f232a2611c0b70002307e43e8289192a3242609c001016e4f3443ecc95190107560c790d2800302dc6638ce7211e166c2c785930002334c0ea8ca502d630a49558c6f284a2c6462f41d58002304c665909f0b36331c6738cd301e2337c2c7859327c2312c01c92c30eea100424281d51851000684f8cc70b1e164c6308cc719ce166c6118ce7211e02dc60980011886166c0ae834910fa309c60f8c2f0e62430c6338c33188e55cc6354c33986605ac9558c729867312424c8c4c984f49c4663487d99ce331c84780b71826310c2cd815d0b1e164c01c87350eea07546528c2e83ab166c0cc81d48003310c2cd815d0692331c022858f0b264e7c2008075010e12149e98c1f0e6201b486187dd09aa33246138c6710fa31b40cc80b329360004619850320263172633c18f28ad307e01c803b006e307c60c4c43992a325a611c0df19864f4c04b94629827498c66340b7998e339c2c78593182602dc6118ca51859308e6638ce7182602dc35786a90dfa166c2c78593080212146148c2718461b8c2ba855d16c1304e31b86290b22165460982470492090c11e8ca1190a324c14393c6982708d42c88595196208ec1178c9c816f427c2cd8caf211e02dc609859b01d200dc663858f00ba52246674c138b36331c0cc818f189e465c63840b78b36331c05b8c130332063c621919718cd304e66380b7213e166c0748037195e423c9319489195502de84f859b01d200dc35786a90dfa32bc6638ce70b1e164c05b912918964e7c200805d010e11c466592ab258631bc39f818f182544a666386e316c2163c2c9855d080121f662492ab18d902de84f859b01d200dc35786a90dfa32bc663908f0332498c05b86e310fa433a05bcccb0492166c0cc80e9198e01342c78593080211c405b509f99ae166a61ac25d1f09304e059949b011e30d46098c6e983f307c9e68c2299c7014484f4cd1a9a60b6264bc04d0096325a657c15d02b632ba661c0f127cd2c563178635095e4f2252cc59119862c5452c85dd1625318623884008b3731fc663912918c25414357862f0c6a1ad42c78593080201742428519095e334466d8ce319d212642cd4c61aa0a16048d88c60a4fb16542c9804f012e49f2894ccc72a0a44a293ec0350d6a1adc0d681a9023944a666391b124f92c562c88b1519853186314862f0d1a44a46758c6117fb2ff45b0527d8c5e18a493e528984720ab49a35257829a495a430cc3f10c124c66448930a4fb1a3489489ec89ef137c27b52718b1e164c652526ba7622dcc824cceb2092336a931c58f00b9166e27f859aa4bb05c409d524b8d5e1ad435b86a91231492637d862f0b1e18a42c8860b22ae1a4a630ccdb19d215bc671459b998e54142cd4c5b98b631822cdc6370d6e18a42cd839707222e1c1c383c30541316e92484ff0a02316a924cccb0a0a317a917c1632495166e317858f0c5216445e88bd30c8a1c2442388070b36173c2e885d30d1a44a45b9459d80a2044c2ce521b82e207928ecc0fb03c946c62c7859328d5465e0869196a35718d435a8552a32f4e7c0438128a31f069c0f2518da54202c28c2d36d02f545ee35786b500a2015428f50b5809e486a5fec58f0b222ff284fc10b209d2afe1b789968f17054455f83550f161eaa609c04f182541965e08532a07f18bc31b85910b2a4e9c8f681ab03520b3c119459d8b2a164c01f859ca067093415f906499830e849d24ca98586500a2f5c3530bd6080a560c6b70d520a1c1a09296957f08ec1104a598ba617445b948ff8d12410c3d742fba06623fc1d185910b2a0bec1198abf15150bee17d88ff07461abc31786370c521aa41658ac10df21a3c65448ffa06618bc31486930b1e2dac3229033207e427c1c886af0d520bec37c86fb08a2173c370859111f623fc314859316ea183c11a8cc1216a2d8ca358a590f262cfa85acca7196631fc66d80ef02b613448124cc1a06640fc84f83bd1981427e35786a905f61be437d84510b1e18dc3148591232e183c12b829ca07f16445b8858f16d62ddc2e99677232e40ce17d903305ea3052819c2f5195316445b8858f16d640fc5bb4c158d5e163c2c886a920661be2609c0410b2a164c04f810d00692f7638486410c8a3042560c5910b2a09441174abb8ee2072a27ecca918ea066c9ee8d9d18850bee17d8ceb15760bec31786370c522b0427e82f516e92b062c785950d1e30541b1835d0436)) (q (ReplayFast.packedGroup 6 0x1f603c87ef215209a403d807d0db2183a432cf3f056a3b2a03bc0790fde42a43da8269121a007c4ad85d112a1007e3f7921d00f100663f7801900ee006c00f80d91b26007403d801b00f21fbc854822d003201dc00f80d9115601040218d7b1aee3584155831d063636046c783c51b0d1fbe03c83b111111ed613488f28db3010c022807b00fa31ac32986130b5901e600f82690b72006c03c807700f601f4453895f1256197c32087ef12921304432891f08aa454c42388052df61a2c44186d912c6244463582630f6a255a432c5b90c82006c453865f007e010c022931d108e201434582d50caa2192411c63909191fbe2dc826912be007c4958823108e201443f888312c61fbc43c85b9153e31ac4aa47ef8b7209a44af801f12561fbc48f84bd1ee11fbe2dc826912be007c4958823108e201443f888312c601e403b8043008a01ec03e87ef12ae3d542cc8eae90ff16e4320801b114e197c01f80450d0e21fc25e848b123d220e2dc8043008a173c2ee95c112a921fe2dc86410036229c32f8687097a21e62ae891e904716e4134895f11562ecc43f401f8b72007c47e438f87660e3a36cc2d5007e010c43c401f84d223cc00f88ab00361b641d888828db319041d195110756233200fd3fd00fa1b6400f9435085a19ec9a443158b9e5702134c26910460e7444e88ab0b72010c02288eb11ee23f4466864b062a16b499c82ff11e2173c46f858d2515227648d889d1156208c2dc891104c60bfc2dc864512c60e4401f80430c9e0bd414f86390e12211441f8fcb06f205dc7c789390d96137c91f491b8b2e01ec03e864f05ea43c48da8610921b24344a54205840a36646cd84991b2d24362ee85d312b1242e3389348920b064c71e48d585fe4a6244fc39521392196ae6848c8b7316e47eb88888b73006c44f88cd0b72190484e839710c922fe091958a913b006c44f4879873a0a6a412c4cb1ee11e563678794904700fc02188248f2b158c38745b991e609a42dc43158c960c522dcc01b007e010c44f88f70cd21b1c2dc8711074a208c46645b9807e0114428872b22a623543268463091911d61d2923c862b010c022970284d3193c44e4201a06a4c7200dcc430742006c4328123115507ae02090fa803707ac01f804304d643fc62183a10b7218f432a801b04d224cc4a68879123622fc26f820084d3310c1d08391121631ac3d78845115623ac46f82ff09be563c18a88f08037010c0f58369007e09ac2dc86550c560b84485801b003213942a9855b0abe062caf683ad0366216a0f5cc91007e010c13590ff18860e742dc890d0caa2414630865b054e010401f80450c924c7442388051a1637cc628847508ee204c345809103d609a411f80eb0f2a0b624a6c90b190a1af44a647ef8d7a1fba648c0410086374a46cc1d123651fbe02180450ca216c218ac3151ff6235218ad1cd108a1f842c58c6107de1fbc3928a9f0b9e236492188df0d9e137c27b83151051322e32d868898d7010c0228c6a990b010c02291df129931b60c7818d1a15242e636890b0722310a485c8f7007e010c642826b21fe0b84486829f0f5e19543298847120a57144854c8598c223dc363803f008609ac87f8c4305c223cc1d0829f0f5e22ac3298847108a0bfc47588072ba5320e0249168990335647ac84771ee931c62b28be098df1594333936a929717544a546a5863a0c6c352494da1fe2532636c39d18852e8e3208ba298d71af48ef4c61a2b623f262fccfd1b7e063c6da42d381a653641694c5d8db64a3a5d1c5611745313e04680e1231a5cda625c42b0a4531268f58fe4988f2f04bb34c4588e2157a621c2e12b052256320906c912322542b3889098830f6c03687cb255a103200ac599002a57a261bc2510896170c3074c3399a2074a1fec44707f930c601b8047277930b615682d885b71a1422182da983f40a4919822a9827039ca484b15a4d2074419a4843829e4eda3bfd0c503951dee4228853235d1d569218b288c8f191c99943e5ad8e157a102c2051e92126c7a14205894212747a04069840a1d5406f877f00d22c5401f800107d218a4a21927d0f2659ba034c75501be18d435a8069254e156a034c00107d218a43c98068823b00041f4910480d31dfc35b86a90eaa163c3bd82890686081401f80df0b2201a40f283c924fa30fc17a8c150c16296461b80e719b101a63bd87550efe08140b88071010e1adc354803f0d5e1ad42c880b9209e04740bf925d07ca0bd462d8c1500d24ec4527477b8efe08143aa803f01be1abc31786350d6e164435488430ef649f494e8c1303ca41e40b8813b07ca12ba609c00107d218a43c9477f8eaa08143bf8c13021a492a609c1690d6e1aa43bd812b10860a241e4833e8eff08143aa877f0ef62c561e58843988a30c40738ca28eff4f34102875501be18dc01483c7079620f23bdc03f0b2a164c85a47558eaa30ba102c20518fd1d560768cda8ea705a40f24205a7a6304c078806300020fa42c886a9007e0a24661828d1916013c04b9033196e413c64c8103040a166466c87530efe31b43bd8ce3183e31243aa831d0f5a210c9fb8cad25d6335a3bfc289191636749f18c488ef703c460980010512322c102859919b2330c027803f012e413c1468cb701be1ad431b86b718da0e3408e81910ef62afc65f477b84b6) (q (ReplayFast.packedGroup 6 0x5e025801718a1217e0ed81d701151dae23083e68b5700dc01d803d0072374467d84851b9d069602f839d11960e841c881a510be58047a041a591de16ac1d08391007600e40d281770ed62ec42c68039116e118c7c788b50da2137cad087ce8ed70bfc45441a5806e00e40d2876b0f3e3d0445447a38b1a1b44469925e8b6b19048d497468b570e842af886f072216ac2cf87a28b5723bc01e8001006e00e435e865310ea22bc7d685ab1fc20a4c6958d071aa616d45278d4b2842407420d8421283922be01d88ae90eb23bc01b803b10ea22be45782931d5d22be01b803b007a34a42d18d4490eb194c35e8fad0b5640847f082931a9634ac2da8d528f4721d448488b90b761e8c7a0486f807600e443788af1e36240a469c4df2b41228e7598eab0b6a3a6244cc6d30df5224e2fe8936911f174403046bf8132062a190c03b00720c822cfc6450b3e446a27bc64f21e634e487a406190764144825405f80be0184443973d11f5018602f8cb509ee23a446b80610d7e077c8e288a28d7f00f400088930d7e226444748a380c2237435f88d2913319442ae905d2a3640748e2855d26f25814a3b84b090f717f49fd44f7996a23a402f84f72096214c3f08f4289ef2374030c537123614dc36b86bd0df61bdc3018cad0b0d017e47784f7126a018402f8960884f192c87a91070bfe109c99d82f88fdf0ea466f4061adea226202fc93500be1f8442291532a36247202fc9350ada017c030951b123a19248a98ba1108e20fc29987cd1f0e1f9c73b90990f1e15a227bc03d00721fbc494887b12c2412c42987e109ed21ee7a187e1108a454c48e91470d625bcc44c47ef996a253c35f891d0ca213ec2ae91470f261ac480e8fed0fde569c4b095f7114621ec426890e8d7f3d0c3f086be9e8700f401c84f6996b00ec01e8cb49e8300ec01c83952ce50c863f0879f2b721a8c190459fa1b6167a78dc2ff1761338e32a84630aba49cc6714e77806e00f473b459f807600f42cf4e3582a23244a278ffe9bf308c41198089006610aa00cc019202524f600c893c9a73006469c48e580322392493c019124d2aa600c8aa89bcf0064a9d4bc780322f1a489c019122536fe00c96f09b6b00649ea469780321a5a6cec0192c85366e00c972a9b3300649154d9780325822310c0190c41364e00c8fba9b1f00647e74d87803254aa6c0c0192d0535ee00c95f49aef0064ad44d618032554a67ec0191f3d338e00c959499bf00647de4cd98032416a66bc0192a61334e00c937a99a30064a634ccf80325332665c0192991332600c90b2998f0064a794cc380324dca65fc0191fe932ee00c9322996f006482b4cb180324a52657c01922bd32b600c917c909f00644274cab80324502654c0191c69329600c90c09037006440d42f980320be2651c0191f05328600c9070993b006482c4c9b80324152306c0190c19326600c9000992f00647f84035803200d2045c019011532560e881ab077a0f0c1e095071f4e30b419e86b30612483c37c817104ae181c3278c952856062a64ac01900de03ecac0932299272a241d28b2c83b307646fc4c9182a204ca2cdc04d0b3500fe220803e914f05c445348438212210a00ac24300291e2e11d878a990b0c147f346eb80761baa38dc4bd0e35304e0238c1298d7058c8c74c6785d2379a630c563237d23c608388f0985310cc614401f8892007a628c23729252ab632d8aac98870384b9b4c2d83a247925d9c1d123a50cfe0e8833e868b07441a2434183a20d02361c1d10d852c560d4937e949f05ac0b686fe92c70bd41ce952092bf07448c4495b806655024acc1d121bd255e0e89326863f0bfc18f49558d8e3c6a4a8c6432b5d253600c845104b643024a5d40f0ae656fa4a4c245255d166e078859a927311dc43f4933829a0414282800f278500fe2b7803e92570e5c8a6491f8e561ecc17f8fa126311e7611c879d1859246e02a805109ca1b5c28f491182ba056c374490d80aa014427294d091fb451c23190af0caa401a47bd31d206a5d1a479c16d27ae23cc36b854491e705b496448f1832a43421a1c1d1068523ae5e08b610a4e293a46fc09728bd233600c8fda9157141486948a7a0f2152a007c7490f92030c007840c914b055c18d834e914300dc0708728913b11c41ec83fa911303a40788d4e9017044c0da880a89d3020c040861288d7006435886f7298209748e344278032078417c4229803219fc36e84270b9a5bfc235822920e213a409f852291074de4a21487f81d2319a43cc16d1629219600c95ad262d1fbe2c786512af64c1425847b58d9614ac9a8471b88aa197425146d984761a961aa85b9a89e04da2d7c2e124660b2481394d684d337b40cc8d3c845b195413880b9053d07ae00c86b30d722decb44803480fb00ec927407baa364a9a03cc153026901de26584bd1711011600c808b2166096c37c40438c9617f4051403f82b2140483290d71055007e288833b006210b200ec5f50d1900662dc801911fa007c1d0801903a25624359803f008600741df871b0083189c31982a2803f006402181ea803b00641d09582803721946d5401980f222ac00d804100861ed43f790a900fa007403b80191142190400f88a50d9238143528eb2803b010c02285af2a3216b200cc07d003a01ec00d80790fde42a411688650031) (ReplayFast.packedGroup 6 0x59740e5524381e6490a2e2c247047e09142e28ea4a4fb519c01981f12829351e0469015273a1dca6a1cd470d0a350a938c5c51d3d498e2ca86ba8b8b171475a4e9f8482092474f5259863649626b2c04b008e3592803c053049a022a6adc0e701e2356a688d44b250634427ddcfbb200d334666890d49cbf03b40788d2697f72fec5b04e0982ae05540a68e089cb3396472f4c0d994e1aea2efc5e50bbe17646065057809e415a49cce3d1a6a24e476c525384260d6419e4e659cca3dd421c8f5a9ccb110c21a8f669aff03840768d7e9adf360c9518d349a6307441af86fc9a37360ca468edc99e333c407480f11a6133c668d80ed1cc933be6778d6f01c2346a676ccf119da494a92ec4cb098228b2676c0ed01ce33b2929cd2101c235c2678c0e901e2038c6784daf82b6053c6d7524f809e03d4045524da50a4a046bf4bfb8baa2fea677c0e901c633ba47fc64111fd49261838309199e35841f3522982a236c2838c2452452054483852478cf2573a914d22905b14006341938920022a72921c0e51ae1111e02a8447011548fe0aa81caa3d7014c8f54d67808e359a918c0e501d633b28c6d18d289548ae1578c4e876b0ed406c416582ca51128f5cccf006a07c41a24abb81861d0c55d40b7809a02da71ac1091c6947961ee8034a3a7194c8e8c6bd1f59471e238946ca37f1d5c2a284fb105546c6224851102ce152a8d7c17128b546a624d948d25fe30a275dc0ed0e521cd43a1873f289612ec0594eb7836a4832195c1d106561aea72dc04d0096396a75aceb71d6a091c11c8eba9d6b3adc75a823d1d993ade11d8249048a3ada736cebd04723b3a72cc23d0492396272fce5f047639b215ec1f105793a8e18c831d1d45465e12495e6a31f140c95d84b708254626126822aa2fb03d4136883c960f2b6c58383a514dd34760a68cc5289e0d3a13cc279006920b662f819d10592ed65b984cb09822ed267cc195032e33e262fcd1d18bd0036156800c92671284499508fa11e394a8bbc1510db1457e21a84991265434625090d09eab3dc46aa84771ea945566c1849b1db9367e601849d0932367a8a6c241048a3a82482c9051a694506182899690d30c144348996a25304f40ba51058c16112c810938a90d31acc43483a30e3943c635986ad0df2180c302808a99fb0d741e8486999fa26944d483a512fe0e8c434864f07425512434c9a9074a25fc67e89a50ce621a418383090d6e326c9184cfd935243c4434830706121ae467e855f1b0d33f64cf83a512fe44144b485cf10d20c1c18486b319b2060c67e89a111ee17444ce89a31ac2469a882c869060e19041d2897f12d2336438188f7108e26744028db52df6266a87fc6cf133943c64d483a512fe21a44b486b30d5a43c44d3835d0df643ee29f8e36a1e326a41d2897f10d225a41838d7b13322f34b3589a08ccb199401a4eed9dda31c2877c26b21bf163c329863aa1b70744b1c50ad8c7218cc85650d181c224ca3e0c3db0f761f04967840ea18b04242208bc1121d4306124803902ae4b0a13ec27d051e0b1285bc03927a1407e2fc808a8b471214953444f83e2407c029844f0b465acc64d932a8287044c0a150b582e21512859d25f234648123d0c2ff02461e842f14e7185aa0f5271bc541195e5b326dbc67f1ce134566db8e370332345284fc1f9045d423e72585731c7141c60ab815b1b5941b617f8ad4a0bb1b343678b52a0b70bfc59250598b1a2dc26e0c193031e37020bac1d702e9415e07c808a929f372c6dd8d0b129e36c282ace6f1df615d477b505181ee03e41ea504fa6fa070c0de80f7011540d602982510115404e701818d1d2939c606991769293056c4a44dc9833e06746e44cfb836e06a41e949f993f2347c738819f1b8127e64fc819b19f5401e9718f72a0032adc25e8aa49fef132c25d89ce9feb27744de84bd1391200e124815b10060d5a787c35d26520cf443c920e9bd33c3c6f484f11e453fc6280890e80ef01dc9238b9c80ef01dc5be84c116f13f9e71e8e4b0d0a39527edc08318d6156a7e7c0d310b53ef65ae8b4308162d3a7d5c6d71f553eee2b985711ed93eaeb0b86f69f432d8c59283a515013e7e5088f83874a288a51ccff70aca158c51c4f49849250927a1c089010a151238bd6c30e2e2d4a78dc6d716453bb642b872d1f713aae1c988d49d4f075c0ed8d389cef3a9c776831b1bc527e64fc8de29ba30e94b104dcf83c607846e78d390a7e1a5a6e7c1e303c234e49ba4d5389ca557a6a5c263074a0dda6a2c46d124d21062bd88410e1534a60cd8d2682fb0c340be838899f737040ce8cfe996b08ac12782510df132b61f791552499321617f8fd898a338a423b8d0c9847342c23b8dfa9763095c12e8342949f0bfc91f496184da52c21f0c44f07c20ffa4a7c18f108524d612c8255053524a608390b6923f0cfc183822a923b0414868491b83a64314648490f82a614cc86b8078921303b4a364903872a247a47dc0f10dd21b9448891d0813718ac31884830136517a477c10902f51e262c786bd0d750b6e1cd8c848147194c05140c1848e0b6a006c2390f121d1c060800b001a308a46bc16d28b5234e24e80c491730e9492948b78daa17bc45ac6bd0df11c5e3308716915f057c9f9417982f21d12454c11f06920d0243ac0cb03b60702437cfab2895)))) (q (q (ReplayFast.packedGroup 6 0x59cb8f426984d239ea74cd3d11a25280e8858c6d26ea36ea06ec0dd06ba280a6c5ce651c52353c6fd8f5b1ee643446d04a0381ba074450186d3236a1a0c19e86f904ae114410c860e9ae30414a4f4d039a1a06646d84c0b848208ec74c4a038742037606e921d07620efc1dd83ab22c2280c90c86310c661b4c96b855d17ea4e1445a802d0066560430640dda2c2280c90c844d181603741eb81730a8a157496b40dda2c2280c90c8d03181648741dc83b10756458431986271fbe42fc369829f116a00b4ac080dd07624dec4b448b5aac64ae445a4cefa46233ba681c6d302ce05140188117022a4f32605c6310c4e302c8d7848c981715fc96b4a038da64f4c90e83ab27ce3f7c7898c0b2e7a0f0c87483bf1b5a46d41dd8c27217e0a541d189f519da157c4b4856d118a074c3bb87db1406306c0ce819b097a22eca148d02940733b46c584bd142523164628d71097a048c50153e7889a46dcb0395870d7a44029f1c19d0336342a9e9d21d181642fc1e191718b0a36e2605d3d31e263f7c85f921d076245bc60583ab22c218bc8da829507461b4c4fa89690a9e4f8c9e886f50de249e41eb92b722e14f8e6cf8d709817487485f83b127a636e42a08c0b12d1382e7058e2ea7c305540a78db0a7a748748b086330c4e0ef41504a2d8afe154a512c15502b637824faca2d13ea281451286432a213c4e9e98f130afe4f84b9e882d12d14f869e98f130afe15048b08631243a156c276814507620eec4b493dd99e2253a9eace511c02064c6aa53d38abe3c4e8b08f0b8c62155a6c5cf131b1610cc78553a3a746022a995c25918bd12ce1fe932b09654f46992819926454f363c49562a77f4efc1e853cb873a45c61d09170a78f066469a400d9cd235d4706800d1cc14f0e1858034a77f0a341ea53bd81320e040c553bb9d1639266a781991bf536e67498d551ee236e47004e47804e32a26b5ce491ad6126c72353b78d0a3d32884d1091c014ec63b887730e86430c941887f19e94e9e3428daaa74306340cd8e40a5bb1954142863aa3bb05340ab8e1489173ea4245960509d611348ee52c39a263f9c961818d25b94e768a68e6c85070e84141537b929e4b24918c0ef24614426749818d1ca1253e4a7937b22114e260c981951a794dfe32a82a0a6f7253c0c69375833234629b9c14f02b638529b8ce331c261a14714535d8d0a3cfa926c65504da0a7a921d24d2485005e0f48016a6b33b847618ef71c524cec6d053539d32375c75e8e11269f0c6c68e534981ca003299dc0e5221d4cde14495c0a6670d7419f5331a79e32aa994cf291ca2065c6aa42c38586429a993ce931e520644728404581fa0112412c96d104a25ca6f5c191031a37aa992cd351ab21a146a753239bba38143428dfaa4b338346e58e6f24b2395a735c3c51829382e0a78d551a8e369a3c5ce671c1635cc72e8e6b055a1e2a98cc1d1065e1be27bfcf711dce1a147bf531388fa3baa3b1c76302f54bc634185910b1e3fe482452e59a9e351c6d04d6d9ada351c68c52e381f2011296ecddd0d0a3812725ce8b1bf6063472552c99fde39a267cccf91d254b0e7f38d13031a37ea95dc5fb01153fbe6ee818d1c79344e7f78e6881ab344c06a862b005a5d5a92ec97712e225bc7b4897aa21f054400650e9836a500284fc48b005a1194a574823859e216c4114e799fc2427c1a14ddb9bb6399a6aec96f097a25b2679ccf31ab9376e69981991bb5398e7318e7884f34e340be82788f2711343c94ff584da2f1a76dc26d0c19386e66783409b8b4b0425a4d8b9b163c747898e1b12663792141c341067a1adc1414a2fa4ba28bc25e8a3a9b7306647fa4d678092359a6d9c44d2ab934be18383429a43020c03f85489a2f00f401b8d2e9a1f114430980850a91341e21a84431db53416147910e99f3345c6dc818f1a0d317e0b9836692d725ac1ca8966987737140cf8d20905b20b462f8cf91a1e36ca60dc19b033a341260cd0e9183a30ec60c818d18354ad6329938aa56326341ca89b08a8f056c2a352ad943a174450d42a38c5218dc15152a184fe0a4431d5295876206f2947c6290c6e0a828fbc9770baa25ea739d4b5017913be4bb897512e225bc277897a9cc7398c3428e729fef18ac8fb4dc7810245926d7c6272b6d34ee69d8daf1b8d34ee69d819d0336341a6d7d5771a452efe2ee85d5177d27ae34189ea9b5b36bc6d64ff58d063fd47fb84c1137127ae9df89ea852b1124217428185020a52375c31b0dd5123e32a848e99e706646795263820250aa744d445038132e632d8cb885070a5c1414b0d8c565732585c683161a17745854bb5976a2d82741c167288935c67448d7109423a0a704c64126ba1eba680c039007a00dc6804dbda8ce4ad49314cf199e24a3a6b3c04d1acd36b67048dad02a236f2517d25d145d49c63418af309825b6a2e2c6830c1617126a1c23504623ad22efc42d2eb117162e285df1d9a17149384d2f9a8634ba678c0ef19e14a3e67880f301d63482942c4b108924a1252bc17304aa0d9a23fc47f14b6175452b447f8bba11fa880c59322014a2e0788049029e5244a4243b581ea025c1da929c80cf141408480669acb01246b252858cf6119e25a84b108ce10b276fc0ef01e23b7a926c0ef2499490e921924c9b0b03c40718d849b5f05546d75281829e) (q (ReplayFast.packedGroup 6 0x1b5c29d86d909f6079407d80f710f22094272848b20163d5470548259f524f544124fa988e2382e7058d55219a369a705ce01105638ba1bec3bd0dae1b6427288791efe1bc498a927906fa3ea499b92b72ea6382a7d4d1091f5220929dac0e30399252e078894a9b6b36d47c84233a3de08ca836d06d165d075607481d4a75319c49d441a58dc20692469c0e711a54ec60a7813691fb157447e535d8c825bea450c0471141229612088a4980f03ec6034e9f848a3a7a929c3a124a54cc60b491d8a13f08dca74446188c259523c1c6710f052fce358887891cb2fcc47242158c0a085200cc04f0031167e321970086031a7418040ad8b3e02b23cec04b0f391166321845892bf1b244af501182da4042060c0f3018117ae12085ea9b2f1b746cb4d7783a235da310c1d10c412f7e4be896f12e615949ae4bbd97be12f45de448b8916427c99853a386fe0f529c2c75710554dd61d092689c175844705535d92de5cfc4b9534fa6ba3cda9a4c6f31f914cde35d92b727794cc695b922d0315402e8059587245a52a27e4c53d028d1b6636c81731f921b6437a8f7e9c1733bc70552e5809a47fa163c4bf23fd097e92793c905260b1c12f46d98db2405a96bd65b0e150b6636b92d70df218141f082d889cf558c02e84e70a4546de8db945d0a451b6636c81a925c306dc1ea492780aa143c4934d9f9bf63ab477b934f1c511d2e260874a986f367c81a8e468e9712747d08d948db350c434184fb09ca3e74a7c95290e964a9cb3a8083284e1b8436b83d5036a36b4291842b116e3dfc61b86d88e973e74a7c817f28621d2c6dc81711f9353ec7bf474ba05e18e431584e50a7614f44868d87053e082c7e4808a85b3017429140c581ca03143a582d890df35547008da710de38ba36cceff1c5e1b64763486f90de20aa96bc6d70d563e242914d6f9dc245546b752d1836a0f52705ce0b1d254a562589103250b18d431784b4a4bb1124215523180064eca8fbd0cd1055456641587570ee248fa866c7592143430cb0d50419cd235d4072800c9edf3d649db8ed891df02544774d6d9ada4ec40e54f53a6e64b92795cd752546349a785c45f2ace12ba683cd070ef13b4695396109c9f3b8424c8edc9c8f3dcc9688ee89b3f38c47018da91dd23b240a693489ad73dbc6a884771ea5324e1228d1c977f324c5bb42c3977e0b0a6aed03d2082322a687c5930b2218d43179756978b189c31682ca930719044c14bc382024e8a51fcf271c9e06447484a2f9da23cac3428f1c8467092c1198307067d263635f8d3a842b0854051498393be260c4d8889f13190a960be8aa1025507de01581f71079009e013816d054a42fc33d854908d22f224face931aaa063c72842c3978a2f0a152c027272646d42928295054a27d45179431252a0b0c51f4a2f93ea0a9401395070a8615fc1e190a093eb0a948da8295004e05b42928a2f255627d458c8d0f253a28fa687d2d92c29301e9da92f8945f0a940138683236a343c99289f51a2650c47f3818f24ba4e4c94a49f5854a4b5a462c451076b4e2c30542a5a2c218bc3698879004d03761ae83d681ab28bc7b84027a36a009c06a943723ea06e494240d5804e47d406a8027054a009c06a80dd02ce014407d922f0afe07940d781450e3e00bc01486310c190a961d8915923ea3a0cb2c40dd804e03741d891f481bb0a9406e802702ce1c7ca849566854b03746cf802701aa03ec0b393b502890376013921d22c243a47854027854a009c1da9374804f037406a91b51aba009a277c4512199009e06a80dd004e301c1528e470d060b0c8da8295051a03f49538525017a0a4413f82891a1e00b404e941f297e4cdc86891b508fe13bc2ad86b90d620d1438e83a313ea23146f58d6a9c8f301c06a8e470a8214fc9984e478abe0a9615280271b3f16142a14c0781ba03548da8c071abb3fb435793052509301e60383b526ea0ed406a8d5d1a424a9a6aec0dd004e0ed43418d5c947f300c51f4d5da36a343c96191f71aba3dd2603c3b5004e46d4341858525c23dfa1dad0bf01aa1b4c1da91b5052a0374516cc0314290a968b0863101aa487406e83ab0aae0264a59818a804f009c1e1921d01ba229c1e1871d0d621c7c3188a2c804f1a0c01391b51a1e037491888a6804f367c8b086310c4e035490e83bd01f605c406e81e50afe122460394d72572095c01382a4980f367c0b880d501f603740f290bf22c218c42bf921d0da60f043138489236a1b8402f8471052a456c9ef8c069b3f035406e91610c6203ec0b892a703ca15fc2ab4c079ace14fc2b693230df239948ee93cd0d7a4e141ff82351c8d300e6cf8c071805037606a80dd07624b64a1b93c903814f4e90e854281bb5cf406e53d181ce457a9e6ce651b423d6c7148f731dc2039449953859b3e556c9bdc0e701e6360a9bac55d0a8543461d5839d23d13c4e353871c9b17082c92640dd83be150a06acf1323ea46d406e8f1322b6362c7f686af0cf64a1469080d494bf17942ec8a5e9b17037478990d10d060b0c8da82950a4a343c6c58d9f147d43468da8f1301ba1a0c68790d101ba4b5e2a18683236a343c918c57f1efd442e38e871f0d625c6a161c2c322b2429a868ce9924b928fe5219767147d3f7e07580ed1dc135fe0758d7e9e27037496c85431a420ec4a1b81df2c46) (ReplayFast.packedGroup 6 0x1bd496882c688230f6c2198410890710d48ff42d9a1b650b20fcc2451cd907ae1be855f06fa0b6405b806f0a7a11443418cb5038207ac24196f5075a24340fc80bb011507e62fd868125b907ae1638cb506fa0b649218483090e121404c80b70dea50c46d686f10dae1b84228868309f6124c90f84b10a161aec95b829303d616ac2d881f90c1e08d4268cd6526b21bac678882b0eba1d84a4887370f723d5c26885688dd736c470a8e251c1e384421d86ea8b7f16fc34040a7814e072a16cc37d05b2157a2d6c1991a6d0b6605b86f500de0b1ca18847109f6220405b84510a7a1bd403782c728620b642d686f1196a0704080837f206a340c36b86e109f640b42728c97046a17ec2159101062233c40cc8d711a6d33c66f091771bad32d605b82c70dea4b8403748a3a78e37722d6c37d058e01bc05b855f08e21bd4a1884fb0b5a22066e58d271c1a0f548fb81b71ae916b66788dad09f60f540db80a70b5a3d4c3ebc57303990b6622f96eb1b360b6490c92e109690b1e1be825fa696157a0fdc1f91969031e74091a91d0d029e3b887730eae430c053949b219a35a2053cd0b10563432037c1fb016e1bc429e86d708a201bc3eb934a80df02dc3788fc9016e1b5c378806f2d2602641c0406f8dae02dc37890110dea095c2d582510bf608d4037847108a2031c12f838109ce00b40539219096a216212fccf11b5a253c12f40c78dae02dc3789011018e027c1c040c799e202dc23886f509f63e444a780c684bf35946789359001a0b1c12f47d7870202643eb406f816e1bc4037865106fa1214440406f816e1bc47e4806e90b310ac816406f816e114403788a30c0a11c437886f50a7a1b5c27d87d710b1228e36b901090b34f7406347d78702027c9314381a56e062c1c09316818f36b4678897312de13047458dfb1a9e382c714406f816e18147c886f10a7a1b5c2288d9b256e01bc08080c703160e0443245ad99de355c6a38da88a43352474b425f99de35b479540b7816e07ea04ed2a7013907ee2af837c816f097c05b88a306fa1f5c341813f0a1a059cb0c91b109060f9c243851300a20f9429081830366202c14984b126ca16b43619317199e21640fd48a3816e2c6499187d70916344c0aa803904be059cb0c91b108e213ec2a684311f66344c7238573260a3b847ba8f4d1eb6490c12388a28faf367c05b825f1c8e46c458c84fb0fae069c9a547d788e21f5a6cfc0b704be46c458c8e4708e2509c90d84fb0faf1f5c6894d6f9eb63d9c3428edc8eff4dec6cf45c583263f9a05bd3710efe0df412f80b71a26520c224937509f64dc4991882b0eba053401c8431078e1214024902d26961a9c35986dd28ee0a4c1fc83430b8a4f349bd8736816f053c1be8485009213ec7b7934b007a50c4149932310561d743ab93b701de02dc6b7823f1d6535be7d487288eff097c6b7837d264a4dc423884fb0efe520c224844d269650c40d493231afe300c41593cd1b561d7434287492896360a3bfd32526e213ec6898cf10efe053ca1893231d32382e8668fdc9adf4c949b884fb284e486c6898cf10efe50c49918e9922b1097e1be855f06fa097c8b8850d1ade122c0d383e49adf45c4288825f1c9e300c23886d71c164c8c9928e9b1dd6360c2888edd1fbe300c6b7944b120a1d1c0d390c126923b3a74dce9b289642843a25171a2e24b3c12f52e59056003c3ae52cf8dae148c35583c70df145c69b8837d04be393c36b8e0b264614f429d84fb00aa391c0a68049007245c47708eeb1b0612749bd844310561d743a48737289608d49ff9324a2e30534024847100723a6c07291f710564c943ae80b7262a3dd274dd3a71b41393e29e80f703ca06a49a5425f84be344a451c04d0e6201b43df87cb114537de12182491d6a0d1c74d4dab9ab23d9c7ac8dab1852023497f80c29a933564702970d1b55341e6a481991be5228e1ed92cf08211c8e6fb81991a99097e8b8851106fa1b5c705853d0a7613ec12f855e813b02f404e8f8e84bf399499181550072391c23887d7090a120c7b7825f1dc2393c7758edd01e215cc3e0959a84bf11c472380ef04be3dd47b3857309321c8a12fc4711cca091c3428f5b009a31041ed87290e62124c60187c50f7e097c92784112bd2095412788a28faf3994991815500724c946788e990fae4b947708e4f0ae6341a3ebcf751ece15cc3eb52e5848e1a149728f5aa2e3344c36b8e0b26464dc40a7804909f620ac3ae9171276e4c6276bc0151dad4ede7708eeb01e2110c03e933785263a8298cd17126e213ec36b8e0b264620ac3ab8771029e33c474c81cd1dc215cc7235171a6e213ec1be86d71c164c8c41587570ee21d7401c814f01de45c49b88049016e3dd42af9315890a3d64a48823f05263aca05bc2470d0a02dc39b8f5b087e3dbc242945ca2e3053c9928e99202943363b887730eae430ca118134a017053c0e54fa9a92210fc7ba4e0ba63249a23bfcd1309f63f9c0c79371029e04243bf8134913704249d94897a1b212c20fdd42d061e07ec0fc924d25fa172c340485990b20b22412c89b1f46225a36cca150aca288a1becce706fa3dfc36c845129011b661be86d9202e509ca7c92a68db33dfc1be94fb02da3e74a7c9170891703ec90d437d86fa3dfc378853d0db2051a1bec37d1efe1bd41ea86f10a7a))) (q (ReplayFast.packedGroup 6 0x864abf9585091d200e4018463091d200e7488f271aa23bf40ce80e91006276c39289bc931b3ddc6cf8a5508d2154c27693ab1319367e7bb8d731e4d366e327966121120eda52aca3914a935f68649282931b26344b94d73a5620e5c1cc8adc9ae30e5c0534d6d872e42726b1c6bf023204346b0cfa71f65260e4c189dc9a930e5405344038806100404493ee9a8f149c4ec498586322612699c869068134c60718319137d34ae7d397150d6634c2691ce9303363802679c63f072e2b92678c399158533068f88991072a26d2489c0832e5109f682e870e812709f44894091812602444094abb81c62aea65ad20f0d663e9a653c2f501b9265631f8994986f1b1c296928c97f7093cb764bdf8d8e4c6c3734bd98d9e2d3a5e5c18519452ef613e8c089777083c021436188d23fd4574435f86c20d7a5dbc2470e6d2df6324889e95d3193c839450b83a213942854ab58c56216254ecbfd2ced24f631b86b7127a413252fc56523ae31c249fce031aae066474a493b99e635ca48acd2b1baa066472e4913979612ec5f249059ac60ab46eb48f98cda22e2462d67d252922e62d688f8910319ccb4844b98ce212e2427c84f1cce03ac691484f81de03a4699480b82da58622d6c4510d29165e32685ac891318d465f8f8e86eb12248bc837489130dd4317908306ea14ec9cf86350c52202c2448596901714ec1ba8e6b0abe0e84486884f0b2a164c48996930b22004c5b682fb0d521b5c37c880b20be486a427c363119a02ec427480b9cd61ad431b86290d521b5c37c83d50b9e33041d1829f1016148c202927685db013c02a84b085cf0b9c176808a86eb0dd448684d090cb3cf473f85731e6d216631886928f573e1c83b477f8c9a58ba2e4d3a90c56441a2d6d2190d250d7e1af808a8afb01440dd437586ea15f42af96408afb0dd483a96f522961b5c29d934b26ca46d4ac08a8f10b10dd61ce83a10b5a0dd42be855f2d7915f61ba85ad0abe172436b88790a7a14ec00983910b9e17f4b56857d0efe1eac43290f311022a748868ab491030e9434f88811776460c5ec48818c8a4434a888ae890cb17f430485cf1a7224fc88689148f5726f488689da8eff2df48868b9a8afb1bd437083910a4a1c1c7738e011dfe21240ab82450e5a0d543d5879b05ba42ec079857c8dd73e5c45c45ad874216b22e4c3a10dae21e42d685c88c2700ac89745c98abe26a4b138ad48b5b14f41ba890d0d2a193c2fe8d39017654dc90c863327e20a7a2cbc3a1002649a42af8e0122ce26921bac3a100260e441ba81c515a21c1c424876d134a048cb4a81a086eb004c5688013149a0e441ba83d506920bfc3838845134a1e7c92843758722004c52683a305fe1c1c41f8fcb2d2a0dd2290c3d501962332037c6452a21004e03780130d060f141e48c150b1e16443418c7f2cee336c5fd857319d113be6818e0c89cf16b46f04465809e4b8a1c0c42100690b6623280d885771724625427d85b22ef42608bb681ab1d2c72440a78c824272009c0d52c6e01bc06a8013014e0f141dd905108be3e44a6e809f05ca19fc15d84af0ca2143c55483810a7a1b0a053c01301aa24ec037849323823e4402d84b1051a50c490c80550a22143c273859709f601bc1e4847119da0f146d680a700121a0c14384d10b5613bc7d980070a421bac2218a5f0e964d4c3998e570f02427a009c0d508be01bc24983bb07920f1434184fb112e487ca9f907f051a5a4ca1881b31b5a1344277828704fa39940038fb30dd6397c309874b1c1a3a1c72c80128c27184c92c44d18a7614f465540d580de0eec1e483c509a20a3406a90510efe425c89285578abe155a3bfc77f02da2c6495581bc8eff157c6dc40d589a21dfc2af80d48eff01bc1dd83c9037e4364268828d0abe50c46018faf2c222722268c06f09a21dfc84b96928eff01bc1e283c907761344828934b03660b84b11474b8ae6380c0cc8d568dd73a2c71488891c924a02309ca25039615cc70187751e023d948608f8089a31344226806f051a48642318d04814f029c79544d189a201bc1e483bb0382285403783c907764d940e0969328620a342928c0300aa32ac29e8fb309824eec5ef44d189a201ba2d8c64129861eba268c16700a232aa037c06f20921a0c03795050d5218a42c888c50dc2254c228905f206a163c31790ab25ea4b3435786370d6e16542c996932862420c4328d8f24360a7c1ea859d00d20edc1538ca719664244838437d86363a8216cc4cb17790b1e7d282ab055e35f205bc43525c901be1be806f016e05c4a7d82c70dae1bc480886f508a2157c72784e508c648b416c921b0702560432a822d257247ca16cc6d709ca48b495b890d262e157c1de871d0dc213ec0d381db0a4640d4878808b05b2017416482350b5630dc3bf93590e9613448ee8cf11b6116867678e131a3a37721bfc9051bb901be1be8683016e01bcb49837f08a2509ca7d9597254e168c149808502ce19442d882850c261a9c35596a525f9142e924922086ff0df42af9693016e01bca7d817307aa0dfc3418451010a184c36e81672b2e194428584e508c6148c2de848d0b42533a285c06f016e1144b49868329f60214309959702ce194436e902d08c605fc0c185bd24e6358204ed34b0139121e7c78f9108de03620f5c095129501be03781eb016e) (q (ReplayFast.packedGroup 6 0x1a146f241658802059406c83b91bad100606c81b702ca208c20083d702e60d8c7e98aa90961100606c83a902ee0e8c1c883a1070b2d7c1c286410d3a58948364385945e2d7a0b2c0d907520eb4411816502e60e140b2816d02e603641d483ad0746208c0bb83d707220e844c18df71c161bc432093230802453c72c8ab882cb03641d483ad104612a437786f307720d744c1816524d220b496195c3128a35ba0b2c0d9075a0ea425483b906ba35cc4c1836302ca06dc7fe8fd3155236347059371264636ac20044a981b20ea41d6882309520e161c283d68b8f3f9c689818f26490e169ba8384895312a406c83ad104606dc1eb924307424e046d68875116e1b547e98f430a8a2aa4218844d1ace171c2e5902724fe2dfc39a877503a6344c5af48759b5a490c6a1829516be359c9918d130072074c732909285830b041cb86f0895303641d483ad10462a3c9c983d7070b0e8c1c883a113064b0c5f48c09156e2c245ce8bdb275a5b0a06cc4a905ea036437a84a9070a208c0b393bf02da0f4443a965f073a0e844c18fa1207521d64118b9a8de32e4c7278b9e870b036441184a908a21bb43788465051f3a240df40d981b20a3c8468bc902e636e454941fd84ee0c2c0fe428f81b212a4411953f1a1e0a3c0b986ef0de60d745ff83c508ca034c0678449271e21d4984838490eb05f49c692391942397401a43859f423012147c8232a7e337c06c8d0f0952208c147816702da0704b2f8fa1070a21d419e828913f2267a43ac983180a27e425584ad25410e167d0828d074240ec4c1428f81b212a4411828f037a06fc9c980d317da0f42147c0d90952208ca9f8e83070a0704b2f88751f423d0c2a292ab155211341478c051ac2386c35c8cd0980b35cc4c18f071c2e378c782850508010a3e14683a1051e260cb058c0497db0a341d08db91a7e260a06cc4a910462fb40de81bf02ce051407c802905c2036269fc3e519f12fb641184a91d062e6e17097228953208c25486f507a912a6411953f17da05cc37786f306c60d741e98bff0952032c68788cd155211346438b9b261206f25cdc3d301a61a541c8953f19be3e844c18c051e165cd45cd8b5e980b510c2af8d3e97ff06fc0b281c089532fb437986ef02e6208c25481bd028a045c08a89188953208c5f68165038202fc1e9869507221bcc37781732a7e337c65f8bff1fa61514b11844d09512ffe34a855f1efe2d7a5f6c82307a92e6e17e8fa102ee28be320919d1649223e74196228953118cade94b52e6a12a47fd829489530bf46028177234e12a45c98b9f17362e244478b2889532d7465c86410f5e1cbc42388450c462d0c7de87d3101e28bc254869b1c922ffc2db4a2f8b1a20a4ac786cd17d9208e411854291cf1adc65f89189047208c0ed83c10796487451785ad11ce2332517c17103b6208c1b18aa906ba0f2c1e083c70de61bd4377938f17ea337c6b98f0916be28bc7d092f126465994160840126124dc46d5c5051e31208e41183c31cd6150a6c6cf1d145e3c5c6d58d8c9cd739ac2d690b49cd7208c0d590b508a236e47358b5e9d3736e4b5d855a979319c41768e9117921a5a411c8230a853a4631586310d19208e411974111ce3a9a747d37d1bcd208e9e98d63104539ae1f28f7e9047150c4118db905da076c7cc81a91e8636726ebcdb91f31208e6eb81851045399e0e883411aef1acc37c4823a16a375c0b892ab17ea208c0bf81831aee0f3c78482e11f4135de6b983411c3635dc72ec6b921a939662b38b89213a2a92727c567171139265a18567169d35be98481450b2a18d4014860c980b30244ee8be917b62e745e7cfc52095208e6eb81850792375c0d4922f179e42d47a191af089206a49178b5f1bee3dfc160855f0c8235bc90c95dd24324c944118d7f180935be0bb8391038a02ac0d1876f23f12f3e969844918062f3c5ed93711c8e14146b74e0b98122fa42b38bda9bef391c5af4dd78a8636e46eac3e50aa936e635586b10df130161188fa11daa388c6ca8ef1221e3b025ffcbff180936ae24d8bda9b3f3cbc6f68eef1c42445c1248d1c96ff3a7c5bf8ea5047e3b326cdd34f1da9358e22890b48b8b4c8c2e293249aa338bc77f8ee71c6a3942651c62b0c62118cab5452d8a5a2f5a4e9c0e128f923be04692888e8308ec1228eb88977025407389d311de12ec3a04bcb88964fe481a4b7f848e37da546c52d0a4e2c124efc9df15192bfe877826b2325277e7dd89de951b3eec7474a558c0217fc0454a3f811e025467a4a07895e53c425849df9d2a15bc745412582b204924e9c0e111de4db494149c988d23b6c57449bd811a463214ecf77053a3df46518bcb0312061ca948a55006a11a418585531f661ac44b989bd241e4eaa4decfa72ada281a4c6c26f2e9d0a767bb829d131a56c499382c18582277a4c6cf77053a28fc4cf480399b20d02247c4ff086e14ca200c12315fd0b064e9856713910a76247817f03062f1ca94829d060e549c10691eb2ae60cfa14ec48f178e09b4a948f772756100423186550aa6549435c8fb31006083c4b09557053a0b0400348039ae64eac5468fb308c6154c35886ab2a5251ac37b44019ae62dfc2008a8c891f366ca948f771f661b844c6831106ba358c247880314aa11a42a986b909da4c7c7d3818b2556027cb8b8946891f) (ReplayFast.packedGroup 6 0x12f44a8908116a25b8c1f483eb048e4784057834d15912e4e5a08b230daa196c3208397213a29fc4718717075a211c3e68805265e35ec5c6cb33097a2a7c4a896e316a20fa45c645998b32034a468c55d11fa23449bc4b8d8b9e474a4acc65d0c8212f454f86872b1a2e9a468cf631efa14142508e2f0366369a3d8c2192aad16664688b2f11a216641d683a315162dd45928ad50c820eb4545826307462ddc0e883970b221b541ae9217116e1be443c8b6b0b9e256417e87b0964b1c845ba48d18b320eb41d18b2503be2e344688b2b16422594320856717260e445cd924516592e6e0e89217233203742a08caa97272cac367929a971b1b3c5bf8b89909a2a1a5bfc20120792c963678ab9164a2cac59089650c822b2a592c6cf2c521b3c5688b49150e159c3754b0996e62d745c740af8c82115425e908108f602bc90545998b322c245928b2f16ea2dde5bb86cb0e2e14a442287e10fee48449a883e923c22daa592cb2516562d745904b25964a2d3e5e78b48964b0e5c36786410cb64dac2b38b4b0e2e14a442287e10fee48449a883e923c22d12584c599164a2d3c5728bab175a0e645844b4f8b322c945a7924116e63f048d1958a969f0e5c3208add96ee2b7456a4b25964a2d3c8f88aa516bb19048e7904a969f2d3c930904a969f2b645c68b09171d2c961cb8bcf16922b1c5a58b098c822b7626f81230a524b5a3efc1230fbd293e26f8a4e8b33137c2cc4acb8ace4daa552c399072e2b622ccc1df154a16642f7c3a119f916662f78ab90b322dd45958ad116ce1b3c17f858b155d2ae61cb8cf08bdf1b5435e90670bde555c45b9199233e095493e45998cba19043d78845107e1e7c7c3904b20da2b545b591a524a2178c2cc83491ce24112552cb4d16422d2446d86cf072e213438b8a7d108a2a9456381d106ba485c8cc8e36954b1e7c17f8a4f0bc655645a24a91aa9a428a3c1d41b203a1e0a069c0d315035cf47d949638cee558213dc3a504f5241e35986fa81a7034c4cf47fd8752472c4b182f5073a48e41e983cf0d66075c17881f5223e0d9a3eac1850ffa1ad47cc466381ce1f5494146098746061474744019e4a38842808f2c81a73f5c06940d985d6198c41d821d0b9e2f1487540d381a603642008b9f1726241c5408fb30c121c1c41f8f87209656ac5c44a8188022e7c5c986cf120e034c06c8a911f661824383883f1f0e3e84b164609872235cc1ae82f515020372200c40116c5181e33982eb2891100630383ad0801181e06980d908022a947d98607242e3eca303c2eb0ce60d7437f83d50c0e1824b4781d7035a06a48274aa597b2034c20086731f662d3c5658fc109be2114527974d16b52a0675386fe8803213454040d396c6034c1d18401173a2e4c32d86cf04021c42200c39701a60eb420048278c82196c3d7936b108e211440787f705951bf61d296791a950b2e2ea882709fe1b92069cfb316c62a941ae8d730596100406986fd16bd034e1b180d31b6e0f2c5ff4aa5945e2a945b14aaf89be48047e04aa596be2a942e78aaf08012a9616580d908022a9498f81d1155e1bf45ae974b152617449368b5a954b1ebc4228aa517262b74594905b2be12a965a78acb2c962d7237ec65b0c822f64724936a8847414c64b84b0879b076c0648bfe85972a941658b5f16c6196c5ec864106ba35cc9b595ab1c910b2e55286790daa491c06c84231ae60b84135923303a20f3416580c90dfa075c113901e88472d7c55280d916c6196c5ec86410daa491c3d78aaf26d6211c2e78e49100a469c98f932f08462ade6c78f98955f196c5ec86410f5e4dac7248847100a322c16a9664954b1004517c397164910065af8fa1080127e62118d8e93071a7c8c14945a6ce1c1a47cc8f90d25036606c8542927731b48894915833e34a2473c3a9154121d66348c76909f37b473d818d1c811bae1d286eb1f29208e26f812325ad1e2e8738e688e2f0e5c3d7469d829e074a1e6c3911ae60d741e6461b8dde0f5206cd73d01b112a663e8c4d033230aa1f0cd151b82347c0c68cfe870b404c72942c18d6a1abc473427bac5a3e5c6a541e7914639a20b2cd231e5103660b282f502ca208c2d680d917ea3f4c2a288cd02ce05b40f3899f19f20f942af8db90bfa0f842cb41e78376570c89e944281b3267c41181650b5a2fd47e988cd07ae0e8406c83ad1e86059441185ad17ea3f4c46683d70752193c8158231072215140a59431036e43a41d186e102fe32fc13d9529178e079c5dd95630582118ca5a42c1a54e213c49d89150f16376c11c82ad186509ee327902b02ee157c2a7913d05822eec592861b10a20e148a7827b155e2ae42b38716870b19145ad42c1861e49e434a427ba29e2a920b2c0d907520eb41d1882302ca0efc1dd8c1504f60b044cf86f117e63752160cd73095109ee5fa83bb077e0e8c3708177184e43a44cf83852862399c7d3833d08a204641838289051609ec10c914319621a741608dc91a4a066c684469d86221a721c2cd7307091bc6aff882c8d3b39ec7778d9126e6038c0e987750f520d5c11d82411d7e092c754416581b20e8c41181650dea0f5c1c884a996be10063d7883f1f0e2d8c5ec903c82cb03641d483ad0746208c2008bf502ca12a406e9268895312a466c8fa6895335cc4c18b5f070a398c0c68deb1bb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19742ea8a308bf7510c1a38b0c8bdf21248ca86190e7517a61ce96608baf066c701458b9fae017a298c185196e334a24ad2a700fe0a3a239c0ed2ab51076b08938113e90fae3638b56879b12c42258e9086ef39ec69e818f1c810dceb5f891504d10dc66aa8f29033e38021a6d46909610b2e33b841d0bf25772155cd8f0c19089e11385fb2ac1017e02f974900be5b7c1558b750556034c02f82cb165d0b4e1d08cab01b90b2e5ac95ab1516077c16591c5167d0b2e1cb8717108a077c32082cb07460b4c5bb8adc85a71e7c26f85ef20da2b54af891a5063e2dc41f78349116e2daa165c717107e3f2c131839703be0bec592837715aa05dc5bb83a11f320d7406e86f10d6221e4a6042ab80be0aac59595ab17110ac61d28a868557017c15880d300be2c8c0ef82ab05a64c74ad586cf108e211441f880f0fc21fdc7c3908b207a0e8c5df953f05962ca42c8867719c633c458f9211179a0fa4ae442d3ab561ebc42287f70fc21b3cb148bbf0a52562c908935102460fa459391e115850aae0ef86cf05560e4498e883f1f0e40f41d18cfd19e10aae36796292b56077c8e282d316520e8c53c8b1f055617bc56142d383be471423486770746077c3208b1f09be17bc56195910b22048c8d28ded07de0a04aab8b26856319041cb909d01a60ac4ad58a7e85630ac4ad583970f5e21143fb87e10d9e58a4320909d177e14a4ac58fe526a2048c2e78a83126e29a2158c2b103be1b3c1cb86412c5256ac1d186cf072e4274542858d09be591c2f78a68856319dc36a95cf03be47143678641072e427432d96290f5e0e8c4238845100a0ac4a99974b265e27e2158c7e114f60ac42928b6e8563137c27a8b3d02462a0c3d88a6885571ebc423880f107e196c366864126d6225426f8123234a4b5c27f964f05560ac42d884732971087636486590baa571c2db821d080a0b4a174c84d156102be5bf934505fe2c0a02fc05f2e3a017c05780d283b319cc327826b2d9648cca2196d7053d036658b82f52d5620ea057c1d92d6a02bca8783ad05d20e445978b2305d60dc4324834d0ace0c041b98709174a211cb06880f01b22ca21b8cb8316f2159c18041d983b2077c8e241d9815e2cbc59181d903be2c7c3248b210ace0f341b8866d2a6d0f362b383010e122efcbaf883e83b3077c58f81d905ea5d0c5ca837307220e6406e8ada86e75aac88641d983b20e8c32481df1642159cb6188510e561c2417283719652102c1f541d983be54fc66181d90a7e0be434b946122590d363248b8f0a52406c26f915325ae2e2c42281230c961f843fb85e915b102beb5680ae860349845f042e98ce6077cb6783ad06ca0f34a9f8d390fe902be1748a7f05d2077c8e28b59074a2d040578b3285d30ba41808a8b03be47141a686670ace0e5c53d86492a162a221a6c39715562a6426f85290c923f0480d92d7108a2a9c09187e10fee192c2f48a6c86030ba40ef8a7d151647141cb8a7b0c9211541728709150a211c422883f2b3e57c47c383712d850ba618081df238a0d34426837305d22cfc1cb864908aa137c8c187090b1a1a844238845107e305c3e687e11f9614a4ac591ad0326574423d8c79093231ea203c2ff0fbd0dce59f91830b164cfc5b5434d909a2d32180c1df238a0b94180834d167e41648c1434d872e1b3c1d285672d861bac42887b306e657bc351918316722b14205835d22b90c065a683970cd20e947ec869f16620bfc3248ac7229e418c1ae817708a6156c6dc85cf0bfa44345a242e58cda17cc3fa40af872e260a02fc0d300be5cf40ef8f8b07625bcc5b786310cfa1ac4690888f0ab5017e172805f16b1018e2c686410baa1b243d788ff108e211440788050fee571c2db86872b6a1b9411c8407098a12540af873310261e3413182650441017e172834d01a6198402f8b97170e2ca45cc8cb90c821754403931c80bf2d5465c8b530a621b342c683970c8242743d78847107e1f3440788051f0e3e8c84c906b100e17542ec85d700be0c0446e84dd09c2138c8a38bb92102575c057826704ca018c3939538900f20fc7c39099108e201440786cd0b6e1264b7145318c820e5c5eb892312421754a85871711fe15a4bb3935f108e1e3c2988239100a53d4b71466196462d4c5aa86e100be2d0432086cd0cc216341cb8fc126d6544c42388e10f9a201418088dd09ba451c5c642e581a60d341728b75100e2ca43208703108a57c44238805172223448368959170923769008716900f201c5a648279e2e3c542808e18900f2dc420586d10b1a0e5c0ef82e91e322abc1d0906c8b331ae44b043eb85d23a140c8819b1c8a37d40bf93eb0b0d0b96172834d07d629345948b2100c2175458443eb969e0e5c3678cb90c822b2c1cb86cf168e209c5a542e581a60d341728b291642159c20581df05d23d92172c34d01a60b945a485670cce0e5c0ef82e916da16342058f610aba2cec32491830e122a1c4238845075a575caf883711e690ba614a858685cb0e5c172904b10a21cac3d742e583be190436783eb075a54fc5a3858d09be591c563835d07aa0b941748ca90b0d0fae1cb8641213a29f21a6c0d30b322d645aa8b23172619041cb909d0cb61c5c423884516ae2d0453f88e3100e1f3440287f7075a0d3459991471af61ac4997434d8d8e238446e86412b3a) (ReplayFast.packedGroup 6 0x9b65d18b1b119209b2155c19b0f9d09f6053858b00860b941748561061e412c42a885110ae1f34395872d05562bb418088f7072e2bac13e8ad6861f1584577972f16390ba657e88b111662b9c57d86cf0ac6454c29588450ff615dc2bc87f7099a131c0e382b90dd209249f942e58b162b1c172904b10aa214442b87cd0e561cb456282ab8c920aaa172caef0c922b1c22a88c905f60b9413682e905ea193c6798ae514ee40ac385826320c22c5a172cac70b162e8c58d42ab9f863e340ce8fb88087029c021827b16b2162c902883f1f0e2d042b286670cf909f61d482aa808709ec02180a70b16481441f8f8716821594333830f05ca09f218ac5cf26b90c3e053858b00863f5c13d8b2316821b845aa9205108a1e7c7a086670aca21243968847100a0e6432084c126ba5b1442085b1088a072412388e11fd20c7a13dd0b30b15010e5ac8fd719e6162c021827a85d30bd41d6867321625b2ca8f94490bf5010e59782e505fe149c26f925f0f421f843f181ff108a17bc021911b0da2303a13dc27b0b163f5c18782e905fe2e8c3d18b6c861f162c13d8fd719e60ba42938ba309be497c3d087e103fe2114aab911b18210ba65d18baa84f73f5c0538b9105fe162c13d8be505ca1e8c5f1427b9fae029c5c8858b04f63d72155c26f073a17a493396752e9d09b61d4826f073a17a417a87fd2e9e0f3c0eb85ad06c64ffa118d767159d029eba480a681ab14acbb340af8d8e5d12053c0d5015e19c4053858b05ea56ac1188beb0efe173c13682ab05d22b6c4268a6e85d34814422883f0fee3f2c17486c722610ba65cc847515650aae40480cf0ada150c5f5856321662a3466e908513921a8c9d581a90f0637f4746828503363c8a13dc69f108909b649e9068846356ac2c5856d08d21f54b74823102ee32fc842826104da09ec56d8b07125509ee2b696e902ee09ec3638b2305fe0e4c7558a9b0c921cba13dcb9917722df4559426d830611a41188cbf210a09b415581770faa56ac17a86710d9e09ec20a82e90ac619c41cb830f1f6a4264a978a7085d3158c3678a6b0cd20c3c387427b8ac61b3c2348231197e421413081770faa56ac17a864f0ce20ba413d430f90a61fdcb7782b885d3481442287f72c060ae213dc399240a20fc7c38fcb0e1e19a48ed8a9681ab02bc053858b1fae33cc06a8beb05f615b484288090a860fb413889c90d4606a43c182851ce903562c58fd719e60bec2b690852dd205dc56a8261165e0bfca808378815f02bc06a858b1fae09ecad5830f05d22e5a187d5ab0c822c8c1cb909d14fd09ee2b1837d19d24c0a06ac0af014e3f5c2c5856d07da150c67080d516362fdc1878baa81ab162c2b6854307da33cc7928b5919e60bec22f827b01aa1c1cbb38845162e1f843fb867724221ed415c828107d20c54588427b93e2190426f92d681ab190441140af8b1615b420380d5014e5ba40bb95ab08c209ec5828adb160e1b1c057427b893e1b1c25c8b97198209ec55844b996460e4c37e8a7e893f2dcc5cc8d49156511861be858a882b2b8c53a839704f5101e0c296e8861f101c5b940d59fae56ac2c5856d2dd205dc6798ad5240a20fc7e58b2f05fe46b454540a7861e59ec23080d51fae029c1cc839715b5029ead58fd7082a2c0c56d80a714dd10567eb95ab240a20fc7e5841514fe19047eb909d164511862c580d51fae56ac1bec37d08c211ae1cc839714d511862da90b314e50df62b186cf0cd21c3c428872b06fa4c748f8437d8d9e158c33492610e1d0c3e2c580d5061e15b4b748469046232fc0c28177275219c432782f5210a1fd4456902b04c2173c75388cd07aa0e8c0db84b9080a49dc4958b2886c33ba47648f011b524cec718430f81aa162c2b696e9030a56ac187836116062b6c6b88a6e86c315b4b74818502ee0d8447b91f086c31b3c2da8ae104f629ca187c0d50b160c3cad59205107e3f2c1be856d06c25ba220acab108ea2e5a1bec47514fd0d860c28b22861f56ac2c5856d2dd206140bb85630d9e0e6490288f7107e3e1c7e5870f0c3e19a48ed8a9485971af430183f8846f13fc2828e1c81ab3f5c67980d4834b0df476740d596b211a42c580d5034a08c60278055097106962b6967b05f6157c1b040d59fae0b2cad5858b12021a8410a82310b32162c7eb846b05961a8410a86bd12021bac0bf82fb0a9e0354378830f1b1e0fdc23085a7082a49e442f89de81ab3f5c375854f059656ac2c5846b0d42085411886bd12020bec0d28237156e258435980d4846f11a41fb938705020a4c90c40d58a9e56ac10a82310d7a4eac32a817f0dc25cd488085a9285a0c3c216885f23be121492680d52a6a4eec4ef8cc91cb6398472b8d271cde3a1c6e580ed086a08dc891446b85962404375858b093e3e6c23586b10d42194c2d4449f893e162a165c6d50dd60b2c33b95cf0d4611ae2c5856d0abe4eac549846b1eee3f4c768446b8d56076c85a846a8dd711a4ad5858b0ada5ba42ad86b109d61bac38b855b0d722404350860d042a08c44b04717819e02a2378c26d041e489a375c65508d219dc80195cf04e209b415545999f3616645e346a38caa11a433b900304da54bc6c746a1a0da1a844228bdc8d431a7caf88b168d3f1f8492f467d87d61c3a330d2a71a42161a1f5c6cf07d5186626f91a48bfb)) (q (ReplayFast.packedGroup 6 0xf541d483d700fe06d402181d900ee4eac6d68797036e15b41d685852486031c0e987710eae0d8402a8043013205dc1c884fb080e546c05e84890aa20a141c285bd09d10e16991882b26e10d8603b83d500fe06dc258856d248606d402181d9275636b41d483d7018e074c3b8878f0b0a05dc1c883ad2dea13ec60184072a364f3c24485510ad20a1472385bf06c1031e03b804307aa01fc0da81d9275636b43cb81b702ee0f5c1c883ad075213ec063800da486003420385ef1a25031e92180b79d16372c7438d751c1a300c05b407f80ee0f541eb804300fe3f540dc813d027e01442b684fb14060e1488492c90526161c9218e4b067614d460184871f1e15a4aae878f018e1dc451281d2890f002424280bb0b56022c11a80c7144a4abc21a843b1e89031e71c80c71ae901fe03b83d5075a010c0dd8883090e01fc06f812f129d01de1eb839107aa0eb41d481d9008601dc0bb81b50efe1ecc2cbc013080f101c568407787aa0f5c0ec804300ee1cbc16ec25f221101de1d483ad0746010cb7a82dd1c964d2c7c8807685bb0e440218fd505ba49a428e86c513be2d7cb148b6285bb1aac35886b52b65076616e87b103b2069c28fc2f507a905d628d81750b5112e60ed81d7192e1a520ecc2f503b10b1e29186d72c3212320ecc2dd07aa010c1e7851f03b244b40eb85ad0a990ad61638ed51d720ad46c141d985ba1ec4021851b275605d425c81df0b2e59d42af81d907920dc20ecc2dd0086146c3d893ab02ea12e40ef81a90b2e157c0ec85c90f45165e17a82dd0f62010c28d93ab02ea12e43268def21121724380859700860b7428d87b1275605d425c83cf072207140bb81a38156068c3b794fe897301541ea82eb2e46106c17c42dd85ea0b72187c90d09710b761d687b1036e06d40d5868300861724187856d05ba4eac6d68cef2082079c0e981f929a90b760da83ad03560f5c2e481b727560b723cbc5371bdd0b766d682930ada1a0c27d91c5254e037c8208361273a4d640e987710eee1e3c3cd856905ba12746c145c98c9e1ed2187c0430f6206d40d581b70d0613ec18793ab0b911dfe1ba8dee8b9358446228dad19de41040f38d0303f20b743cc87970eb6430c9d9882b001602d468545978f9e165a187c7b103560f5c0da8043061e172405d82f70cda1fe42af877e861f1ec49d581ab07ae06dc0da8043254e44f43f186d706ea444418747e39b5a1f8c7d947f98dae0dd418747e3a0820d842b993588fbf3c24b1f8bbe8f630bd43d847d59dba360c76c91a91c791f3e31690f88e0319b438092088a3f077c36b83752982147c37f80551d4d16863388f210d2506962d081a51bb91cee2c1873a8f6b1a4c34a866d2d09165e34a864f0b2e51e414f47b393be3eca3d8c64f008621647c747ab956a3e3a3d1ce2f1d8e3bfc773933b1b4d1e862a7851c855703f4155956a8f3b170c87647838eb601e23bfd4270e773ddc7d946a58dc61a92399c24f183d1cbe36b813a8e4f1b8ca29471789ca146c28e86dd106d1c0636e96312b9e17dc42f46fdac3228ca378cf8f0dd71224651463999e635cc55285651ae633cc552857914be1fe45df87aa88c3146c28e86dd08550b3e36b86e1205e18c431c963b29f2405c27284fb0a3a14647bb81b3036a490c167945d1f423cc479c8e7d087a1182368cfd510591a8e0a886a48d432b1c2b28ad4870318d465142998836107c3404285850a0a6431d42ed85da0e04258469f8d4e1aac28e467d893a4a0a2f4c26b0bd20a7a2fdc50f220517e602487710eea1d5c91887348b3347ec62f44cd8b3213347b5843f1e8d17be5e585c309d1166622085988bd348cc81382c8845b2c3432a822d249a479424645b1a9ae3712158cb2b05622dd22d4c41b20ad0b962608b4c80ef01dc17242d9ac160b6424645998876110c7a745338496409c81c44cd887a11147a544c38882135485c83ec897314f429d808a872717e495d4093983630ea03bcbb5012601dc363839311aa4004543449f80e601c41b3446182ba431a22fcea31b9a0c5c6ef41f783e207da20ac5bd0d01024e0498bbc880f2a1c902883f1f965924595413b825e04b4934813a87db110429942e585ca2bca1bec43d01cb03943ce430f8a361c0428e844b263d0ba679185031c3d0b962b6927122690aae13f92fc84fb05cc2a2427b8ce658ca06cc4c1166103562a1852b0ac23de2053c56109825b4a021c58b0086036405380d484db175498e904326b90356b7b8b01076215b4b8e921d1606311c58240a781b2010c2c580a72dee5cf45d180d4838f173c41c82b881ab15841c7971d23e22dcc58987070d9614ac20588450fca40c2053c0a70b16036402196f715ee0ec4b8e921d15f2035457d40d98086029c13d80d90b16071c1d8826d2e3a2d52136c3990cba130470490a916a617545ab41c7ae7a010a06cc58b2e7a2f5c1d8971d21522f545e9852d2ecd010e06c80431591036602180a70b162b1c06c904b10a621443f0872b038e3f5c383839715c614ac1558a5e838f3f5c82588510e5647345ae81c70e0e0e5cba18ade838f3f0457040d9814e162c021827d158e158446388c301b22c74365852b1fae33cc383884510921fdc39682b90dd215dc2bc84430492130c0e393f281b3162c5638ba3163619341368ae51f82211c407936f01b1) (q (ReplayFast.packedGroup 6 0x40dc10d449f87561acc91c441d944214ac50b440794421b1c5114271984a307463b819f187900860158021005209c46cc418f88fe063a0bac02d2af901fe427817500fe372a167ccf3059e11aa1bbc69525ce1a4a1b2d42724350b761cc839714010b3e1d2839914010a7634986950cda184213cc543053909662c8846924a9093e0098026834703fc3a9418f9ab23a5c0c78e548277165c1bb407781f659ba021cf9f13e50036021813b0e5e003403b83c703be076c1b181a306e2010c03b813b03be076c0068363034640bc48686ea8347097c0d3830f0df9060613c8181006904ee006807702de0d9ca5d813b00ee003407d8043093e53e495386f0827701dc0ef800d0b32010c03b800d078e0f0409d83cb03be5bd40b7836704ba093c12a938f04be3ecc0bb8cfb0d2a0b242d881a31c8e4c8c09186a0834747c4203413b8afa03be0d38fb680f71b1c99a86e880ef010c03d872f00ee14dc1ba816500ee01ec02185370e5e0dd414c804300ee01ec29b800d0a76243446680bb0abd01ee03b80ef083a010c09d807b2a36510a0b5cc511056308a077c0ef00ee010c006932b271e5bd4292834925521a5474c816b07a60e4411840ef80ee010c006932b027601ec9c785350ada5bd40b98525069213ec1b0924f2886097412a8471090a068c1e9839104624b0c6899323036605541c2875f0eb21d5c3c087bf0ee2074c07780f11dbe3b5c74e423196e62dd4363927a8347003403d804300ee4cac09d853502e6493c12e8361271e06dc1d483b9034501ee03d82cf02ee003403b817300864cac09d85352d6e3264954938f0d2a3a640b583d305920e447eb840680f7010c006813b04625adc03d4231801a01dc995938f037e4aa41d483b90d2a068e96191f1109d04ee006859900ef161c09d804300ee06ccaf587b280ef04ec0c2813b008600341188ffd034609640da82dd078a01dcb7a903b13be3e8216ec13b001a08c42f4425983821bf41dc8d3a83470034021813b1ffa08c40d1813d06ce097412c89df1d321a545af41a3801a04ec7fe8231038205ae1dc82988277010c118813b0346280a09dc231008605ac36b813a82d708c45018231001a3f540b581bd06ce0efc12e85c70d2a277c5af42cf801a06fc0dd83b90da108c62c3800d008608c402780f5059e06cc34f87b31f562332167c0430bde0b72118c7b300865bd4006823106ca53e455182ce86cb18e40df42318f66277c006836306ca010c36b86e12dea17bc27d825f0dfa01442ce81b50aa24d6c118828d2486157c05d88cd192e10c4ba08b5f1a264c8c0aa90c71dca079e0f38f6c846359841e9823125411bf636b87a08c730ee499345ef801a010c7ea8ffd22ea06ec01180f50de117a67fe829885cf19cc17386928baf477491445c9888610ec7ac45bf9a0e3a0209dc0430276280a2d5c56f1ded16a601c803d1be5165e2cb96b11c71165e0c8819d1a31139e078949088431084273828d1ddd15f628d80550a61139e2738e6e884339bc0cd8de086c3510cb5a913d27910b1e4178c970dfd0766b3b909114b105d69d081951c7100360ba81df001a010c0ec93ab058e0eeca9f8b6f0a6a14e465542c783be0a6407e807a8533106c13441d982ea077c00680430346280c99e858705de14d4927857d1955068e99e812e82eb3f5c0ba81a3034e4f0400683c903b6075c021829906e2157c272855105de19540ec8aa9058d0a6600682ef02ea076c02181d9061e00340d181d90a4a0a2417082ef02ea06a40d393c10792076c0eb81c500865bd42a694fb00ea367431c8d9e83b3003417082ef02ea068c0d393c107920f0c0ed81d703b2010cb7a8def0a360d847d98c970fbe2a9467991f109823f1a0d1c175008600341e493c1034508c617082991955068e12f80c682eb010c00681d903460b740ba81b507a24efc0c2817720760e4402196f505c23e842cb89de82eb010c0d182dd030a003402181d9034608c420d82690776070407c82dd02ee0bbc1709623080e004c0ba441ba7c6349c0cf8dca86c344a428d8055083632aa118c04303b200340d196f5277e0a341d483ad05de0d8407e8043061e14940218fb3091247c421091c1073208c456944899cf63cb4243c5731e3d10866798aa50c7215942eb43619bde1eca0d1d3ab24d21cbc12f873a82030a34501407f832236ea006c07f001a077c0218101079e068c36b83750efe20bc37d81a71f12097cb1a41a380fe00341b081a7034638047738eff1c5e09140918d1c83470d840c2800d06c206a40bb8101079e0e440e28421034601da210c101079e00341b081a702ee077c0ec80430722075c0e284070abe13942a880130caa146c28e80550dba121c244841b0842217c6c58d8e89131bf4246448782ee0e440d143618086405c00681df04be010a0fcc56f03cf1a147bd4101801a06ac0ef96930085031e7008e51032a3ca205bc7d51dc101fe9e0800c80ef216c2f4400d80ee161c1ea807f036e031c0808043267a02dc554823519de06d40ec93ab1b5a1e5c0bb856d07520f5c1c883ad09f6079c203800d18663a640e98d030bde1dc49c28904816f01dc02185870a6a0f5403f81b7018e040499e8cef036a07649d58dad02ee15b41eb8391075a0ea427d81e7180602dc9dd840703a61c8c74c8777086a40d40fc8004818f) (ReplayFast.packedGroup 6 0x18a434681d8804b0aec000804500461aa48ab82c120f1000600082df0c5218bc3489049033232f400cc3971499000615d8045004a0b7c0118001007a1abc31786b50d6e18a4354871903321a3c14f82fb19d230346298ceb185e32cc21f887d17fa03ac0c981570aca158c639903f193e012c39a87370e8e1d74a25882b187200646314025808a1aa41e380fb004a0b0490d42318d1a08c215dc04504e20bd4118428d8f321cc2138c0450c5e18a4349823180462a746748cdb0ae631fa0eccceb004600041f486b70b1e16444ae83450dfa2c3a0ccc0230c5e18a434789ec823b18d435a92ab0ab50116022846503b218bc022857f004618a408e916d0d1a066413889ec8333008c8b6857f0c5e18a43468023033227b208ec1d90c5e01142bf86290d263c3408e41d9808a11940228629046218bc01186b7051a0a248b683450d1a07640228231051a0a2435b834500464caa146c045046215fc31786290d260f5c01185910b1e182c8248595272a0a342ae859d00461abc31786b50b26510c9538661250a020c15d428d8e5e2692118c04526ea0a3431786290d2608c4011829307420762118c349008a0b7c824862f0c521a4c1c886af0e321494011823085bf008c317858f0c521644349860a823b008c2c785910c1627b2034c1ad241901162c380452a0e492a022c76f0b0e011435b928f27ca0f2c1a04045878e0f24012c0230c5e163c31485910d26182c935402385be01a408e802325f2011435b858f065a3e9c0128860823b047403486af0d5218dc254894d0df112a616f811d0c6e011435b84a9067e49a461f89888c6f01a41e586f50c5e18a4346804500020fa42c7904913c60d74600895c89fb0914457432d80d20f2c27e406985be1a8403486b7065a0cfc14486372e9e3052196c6a100d2305416f9297222901a608e806919ce1a8416f86b70e020d14144862900020fa431a848d0abe047435082df0d6e1c041a282890d5205cc357853f06591c0608e86f505be1a8494b804500020fa435b858f077e48e465e895d131d1bf665e8c53063a323a350c2df07ae13f61ae82df0c5218dc89f44a98d5e18bc2c786290b221aa434987a30df10b7e16f91aa88cb50c492543758a6e0dd216fc4a90d5e1aa437c811d0952114427e800107d218d4314828d091a0b7c00083e90c6a18a4146968c865b119419642df982a047402280010b1e150416f82f889fb0474317858f0c5216443498ff909fa160e1ba8f4289fb047431786290d26417c97a89532496114429b8d0f0aba32fc95387a0865b000463f8cdb19d230e4617843b08ee536a14fc32d0c6e18a414f44a9823a1bd4196804500020fa431786350b1e18a42c885950b261a3427e837509525d542c189e113c63224824955120660a347e8848d175e336a2c1c00121ee323a27ec11d0dea18bc314868d065a05cc022800107d21abc2c785910b261aa429b853f0e325d5468782fb19d213f48248465180625744e544fd93ae159c4e744a98dea0cb4022800107d2163c4ae89da865b00041f486af0d6a163c3548255065a36f216fc87707de21c2022c0450c5e0b7c1e5953718290b7e314862f0d2612a41ae82df023a1abc35b858f0b221aa43d886f8895312a40228583001a4cc435044a985be047402281710b061adc27e80ff095113f635b8583023a011416f84fd251d1a8616f928e89fb05c407d84a983ca3e9c00642df823a160c1ba80450d5e1aa416f8d630df10b7e31780450c5204742c183c90d260dd42c885932eaa165437a9395209232245b6406986ba49a2022c0690d5e1aa402286f906ba1e6a034c069001a011435786a9236501a600083e9008a323408e85830dc200f435786b50c6e18a42c8859309520dd45bd853b0a7a09c4397859d00d2148c215928527be03d492782df046a4024a19874104aa1a8481284fc895304742c1862f22c21f7c17d4045808a1abc35a86b70d521c0448c4045823a1bd431786b70b1e18a42c886fd023a18bc8b082fb0b06011413884a906ea343c51c4045823a18bc8b082fb08a21bd42c186af0d6a1adc35487df06ea2dec29e872f0682011404c93a50e751f7e68787b5947233a23d8c33f0f47095c7fc479ba4d2047237ec00d17620d0c7fc8ac10d250476871811d06ba4e3a2c1c6af0d6a1adc35485830f361bf42c345838c6a1ad42a98583023a15fc25486af0c5e1c6417d85371a1e18a460c82710ada162c44887a30d1a29040cc90488f4714fc2a086f50f420be460a47a18afe18bc31b86290d26417c8b28bc28dfb160c37e479ba86224623ccc77d0f7e00522c1c6b5228e160c29b924b0d5e18bc38c82fb1a1e15b49538aa301020bdc978858b148233a22c1d24b013200041f486350ede160c07d8e728b07160c3b7d24b0b0e1574b3a47418096012462b473b8c5e18dc314869320be20f2397c87518d231940ca8c3c8e031abc35494312ae61bea37ec6a90d5e1bec1e383cb251d1bae08986be80e3008c03846d180ea01cc40f419998fe314c0cc828d185d1a863508c7502a23152350c14f02b63162038c071025118e61258d2f0455184642d88808b83170430545efa29a4fca2f4ce4d1c5a3bec71a8ee48b7305440ad8e0c8a5b16e47ff45278a4e14b22d8c26f0bc116663a08e6c8b2f3c946ff81951c9915f66d7829b1fee)))) (q (q (ReplayFast.packedGroup 6 0x1bc2ae81bf14260fac2929153108a1fdc37286e90b9e0d2450b9153107e3e1c42287e1167a412cac5811f0d6e13dc9fd8a14837f0184510406f8aba1a0c2c391f500c215b446a9587037e1c341f5806f00860edc7118f3d1cfe3cdc799814f01e210ec0e98a170eee159c368406f8a4a0bac844806f0d2a18f42e79368837f5c3c511406f85d6422434a864b0b9e51841eb83910d51018603087ef0b0e0184147855d00de14dc0138525037e0b7a100ca370402283a16fc9a9167e2d6456a84df04010a3e1ae861928621ada100c7870b7506fe29b85250cb64c74422883f0fc23e1c50b84df0d9e13d438883a312d21ad409189fe80df01bc03087ef143d032608f86b680c301bc2c3853700c246d41008637134a14dc31b85410a7e06fc1d1828f01920ac64d48227932e0e944bf40c98a7e43ec06488cc840308044b441bf837e089c1698994844f43fc5bf42018b0e01848da82b105be0e8c113820106a72a2c7c18a2a844f150429f8caf044e19e41ea8ca90dea48cc07a85c685bf0ac42c38061236a288c29b859f10a21cac3d7839117360b72158c06f143d01862c385410a7e32ac03042018c821a42030c55d00c106fe31489a880c301bc2c385410a7e14dc030973d0c6e0b4c0df8391198226541e9865b074608041a941bf85a61d040df95ab13520ac41d18521051d0ac63148991136a54444c341bf8e820b7c1d181bf07aa23346338709056226a441f8f8711610b7e4d48629132226d464289d680c301bc2c385410a7e14dc46a95872eaa0b4c9348061072233041eb86f51a264c8c0cd896880c314dc03082a1804e287a030d26907de018423484b107f612bc3d183b70c4e18cc150861b07aa1bd437991d305be0f843aa846512f10fbe1d18a1f07a6186c1ea86f50de6474c16f92c30ba1018693483ef0d7a474c8ef85cf0dea1bb41eb82df0526280c4d4858f00c10fbe2c883ef143d0b7e16f883687df0fbc82e96288b2316444d445c78b8e50c474c45f384863aa2037c06f0be6161c29f85410d2d119e33884668eab0fbc4be406f8b0e150429f82f90d2e1bd41eb839d00dd13de504812312e901be2c385410a7e0be434b86f507ae14dc895975d0b9e0f541d08391074615b4b5684f7076e017c4d4899b107626bc4c0898b00de27522ffcca114c600d22f6c64b27f617b488385ff198d0ba62e785d50ea908de413823705d12076b15881c91ab560437e48d187ae0f541c883a32c3d23264ec89c52a92274230cc39b1b250fbe1f7861890775b0c42a8851101e1cac41d911b13c1231e1d082989187044c89c9181223122ce36b81d10df60c8c41c43ef94ba0fbc51b48b18cb643fc387899b0ace2672010d3a307ad000600080208bf700042fd42ab80020aaa456c00113910cae000832a84e7000413945e78002179a448c0012541223e0008ae891030004ab5487d80023412140c001050121e600090da90ef00046a9444f8002113a43ac0011e1d026e000809a90e30004a3b486180025aca42dc0012abd21660008bf2909f0004479484d800221e2420c001298920e60009316828f00040a3483780025cd2416c001201d208e00095b2903f0004b09480780024c0a3fec00122751fe6000951e8143000405047e3800233da3efc00117651f0600094068f6b000495b433580020cd2162c00105890c960008324864f000419347b18002522a3d1c00126091e86000930e8f3700049884799800249e2087c001021d1e5e00090048c77000431d46bb80021aea3bfc6412dc517f636485fc8edf196c47f47418c8219244e1473b8d8e269a397c4e91d311c661cc89fe8c3328dc5288a0f0c921862380c44112911bf6016803308da1832043c12d025e00c404346d18fb613621fdc4692b31021e04383fa8d6f0e6c61646b5873633f20c0d38d03011abe8e18f8c8d5328d48868a5a83db1b242ea8a9103d91a8636486348d2328446b689f28d1b47aca9346378ada162a31ac6592d0118be0068a1e892b091c90541bfa88612540df46298f5e20fc7c390ff207917464b6897512ee1744886459f8cb6167c3884101a586040403f45d7810a4aaa2cfc6cf142d167682195928b2b010c203903c8b2728d425e8a4284b311a47cc84b51e4213ac31982588b2325c44bc86cf2c51163e32d8667139d12a6356890680c30d4c428872b22a626e44dd806113811196b1488950d9e292a1a6c3ef0409096612c834c86a74174388428580020a12196c7970efd0bee0c689be85bf04649e542c1829e246a15dc3490bad0a9607089bc833313940cc405382a2014a012c53b00490a8e1ce898c844f19e4113429f854e167a138c03d188108c60238eba83b30ea415241a383be36fa0ccc3e3124d0476015917c80eb10dc8c7405384760d4a022c43f0f81009634f8faa802f00ec00b4023848224a2000c6350d6a154c00082bb0d6a1abc012857f004601d45bd92d2804b00048bd80230da2015402980510b22316c4984001804a000402286a903460474022862f0c5208c208ec11d004a000402280230c5e18d43549157089612bc0cc939b03470b040d141998d5e1ad428c862f0e320bec06987b4804b0004138816900490476000804500461abc35a854327ae112458c8522804b0474000c025057600041e58ac107920a8a012c2bb00020a241e480250c5e) (ReplayFast.packedGroup 6 0x39a477480151c26059c08794451c79043e0aa818d03d501c600a8e130a4a161c774807109f613fc76e9393002a384c9178e3d1dc2110477481630a4a377401c8159021e34d407d87c10012360c9bd849d25061d1c39a8235088e5cca087c039002a384c9178e3d1dd23b840b18fdf0326043c0ee81ad0012360c24e9283289a1d1c76c8735046a111a087c01524b6384a038c0151c2614942c3816300e2069c89c4071821e14942c3834b00e238f469a80151c26058c7708ee91bba056408385252e6615046c180f7035a023c7ef803710ba0fb43b3817a87db110400a8e1300a215b43dd87e90e6a0fb411a84471f0a3b7477584990bb6104a2a0c49d05490d2e71e810f002a384c29285871dc21104774856d0f8200246c1937b093a025433180c30e8e1d343a887e90fba1ee426c856b0c86196c0388ddd0072056439a83ed2b761b1c2f2834b2685043e00a8e130a4a161c77084411dd215b408787c10012360c9bd849d0b8e38f404a8663018611c43a3945f00524be46ee85410072056476781951da60a4c8a687348b8f59d4a8d922e821f005470985250b0e01c41bf80b38226069c8f140718b8e00567708071002a161a038c0b31b0601c400a8e69286205b47748e3d093a4a4c27d85051dba4fac426844900ae00c4a0e40b380e2005473480f11dce15b405987a3288603d42c39269090a50c40b695711db23ba471e810f00be4a2c45582350cf32aa476e410f802a3b9c05980712886121476c803d0b0e49a40e893eb021e040c0b680f51cd2053c27d85350a1e04d4a178edd0eba08d42cd40b380e2005469a80b30cf21e2a059c071002a39a4078814f0ada07343b990c30cfa51640598ed908e2517476e8ee90b0e22ac348d4311c7919f600a808f1c7a19e6a18858680e3005473480f1029e15b46ee8071114618760e683618ee21d5c66240719bba005473480f10ada01c47728361031a4fb21b0c0151dce3ba40828e6901e215b41b084fb0a0a3b7430e87a3288603d42428ed905823b3c0b98aa9046a18dc945461d802a3ba471e8e6901e2053c2b68d83093a18740e692df0ee1187600a8ee906c2141476e84fb1cd215b40cd8ed3073a017cac080d1288d0d8600a8e6901e2053c2b6946f105501d68af8679285101c6b9880159dc2187471e81091dce15fc7748ee50a0201e43ac875d21861d2400a8ddd2e6601c469a9465090a025ca2e8d1a80e33f7c0c993d8802b3b9c2bf8ee51dd2140430e8e3d021201e43ae87490ada3b840b48071002a34d47ef807501ee19f46c140758882054c024850100f21d5c97782350eba1f6c487836108ee3b642238f851dba3bac24c85db00e90d8611a942909b63b742f28c971dd50056773857f1dca15b430e8e3d02123ba42808ee1088205a409781d10f424be401480790eba1f243ed87590f7e1d7c3c0890f0dc2517ca3284711db24784a70943f1b063b741b085c11dd644dc00a83331d4119e66c184712885198676e863da8ba3b62317d5071bb9187677395071bba187476c8ee10ada15fc7748ee50a0211043178d8326f624cc4158edd0eba51743ed847129c118be77495071bba3b844388b15066e34d42498fdf0c5e11c4a2e83fa8c5f1104280810509aa18a63c187d88c3b0fa4a8397330afe3b9a30dcd830c3312747744617a886360a2e8d1bf0ee1171e58c8e128b7711c423b92911db1167e90687a3114516560a781551c2648346ee45419bba16542a08e3c8b2b37740b780fb013259d44388d831dce51947708ed91dd24dec21d8591001a069c7099733126615fc76e835d278916462ae81e48a8306541e38ed289ef097464b44f583c60784045446588ca14dc2c344658a6e11921a6ca45069a2972232c4651b9d081610288bb09e2368a277c7c720c9135e857855489a33f840f890292bb912be046804701d200dc11890ce875f3084a0642eb88a25c54045420189ae12bc1df83bb07620ebc1e182012256287c17584ef09a2009a100d1b5095e0efc1dd83b107560f0c27b820109ea1b6cb1e8a1909ca0f0c2c38535151e235462544f59432161c01384f489ef0efc1dd83c309ee080633d956f08d2080425a44f7876246d41e189df09ee4ce450f8a210a4328541368a1c89ef15b42a144f585ea287a277c2d524261bfc2e78a1922660e54822865f14d1135e1d883ab14210bae2c38537004d0aae12682ea85230a4415544af8762223224dc6d70fc637ba232c05122391176473800c8837009c90943ef83a221da1f5c6d710710f862728d451f1d0dce17c869286a30544a4e835085d7092c48f42df81ce126c00742cd8a6a14e417c42a187ae0e441ea83a30d8e234430b861d0cd2199c4b284d72c8e29b2147c7cf0599034602d84b10cee5d52037c96900c2161c03780d11a4243442ae8a23051e50c4330839d06e50a3e2038de70c320e8c38c96290c5d08061e88c2707ad034603785870a4a47d4030856d0aba2354ac382010e1a0fac50b8a1f12d24c74422883f0fee3e1c8258595142a19fc51083fb00b60344509805728861ba40b68a03127613bc9dd85bf0836062c72f86af02060b02100c2a1144506fe95483d480df15740379377037e28dc0df858700de4ddc2ae852500c225f452884df040207441cd861912ae50c40ff86b7195a05cca308a5d2a1211720dfc0610b0e)) (q (ReplayFast.packedGroup 6 0x38f201ec085011200542a680731c7a0764a188ddd007a384c08282350dc2088a01ec0731c7a00f4089833a80e700540398e6900a2384c13880d309f6065477290c51dc106560398e6900a2384c08481d902a2005413880d309f604d43ac874f032a0dfc01e427180e639a40288e13021207640a88195007a09c427d81350eb21d3c77483551dca0dfe287837f077a3b4c478884d1bb90dfe0ec8349046a0f3c149884d034909c61388ee51dd20d562b78ee084e300547a142239c260544a284073a58e01cc0bb80152696034a103c4851dc2139c76c419580e611c40bb81d91a6a0654734878b02b61cf443f41959a6a023c0ec823500a2384c0a88109032a3242039c03d03b201cc0048d83044639a4071815b02ee08d4042808101123b841038355017a09c4014849325061d1c39a8039025237721aace691a6a1e2c25742719dc239a40ad8095002a02f4016842909f609c470985111dd23b944ef940f21964192138c0e302b604249d985f90eba4c3495f93371da5088e0398d83001205dc01e81d9046a020404480511c26054408482231a6a02f40168ee126f609c421484fb026a1d74a48863c84e33b849bd81d900a2384c0a88d83092651f2111cee101c202ac01b81d900a2384c0a8803d046a081c39487430c323442103c43b0c7901ce0ec8235010a0054a218d351dc200dc7ef80731cd20144709804902a20424648875f0eba1eb4a48873706aa3b6422086e12c323b92039c03d1dc2076411a8085010201cc033944302ee439c0ad80151a6a3f7c01b8ee12772073443984770eea433c8cb8ed909923bac1fe8a5513b900f676e803d044638f41038e6903b20144709810904ba1d743a482711a6a237c6c1831da91a3b82138c2231c7a00dc0ec8edd040e39a40288e13021209743ae81511fbe013411a8737086a3b8212ec0511c26054409a85051dd1081e1118edd009a076411a815b040e34d4873803701d2120c77042078446020403980150de23b840698575040d088e12e803d1dba02140408015254e34d41388e69044610dc21984391dca3b6477596190c0a581a138cd351dd203a4709850503b2384c0a8823527624a043af800d0f5a51fa12ec05103b20d240da91451cd100f601e8ee6840f3d0c772403d9dba01340ec8235007a34d401b82071cd2014470981511dc23f7c21a873704461d7471e81091921088e0ec80511c26054411a81a91b063ba407088a109424b7a103c03d1a6a11c40ec823502b63b8407480371dba013421a82232ab6019e2b98ee8807b11c476e81d9090a3b8476c80671cd2056c07882070079019e76e83db03b201447098151044600f49bd81a91dd2019c71e42239dba081e24c8ee8807b013421d803d046a1ca43e2808501120054a4b955b04e228f20ecc085010202247678c9904aa097475c8ea11dd607a40ec8e69063a0fb477082071dba0dfc2388ee7090a3b6498983db07e21f0c3de878d0f8a088ca0282a709264f248aa437f9dc209741f682551d420204044808519323ae411a8081254e38f41bf80f10076012c3948743291a185a103cecf03b239a477080f104ba0fb412a8ea100760204044808519323ae40258235087e1cc43be820728ba3bac75094eb1db1081e767825504ba0c747738eeb040e121423e42079d9e09741f682551d4200ec0408089010a326475c804b03b239a477080f1046a10fc398877d040e0c4400691fe887f053c0ae81551c263b94a1d8ddc87db3bac2218ee0863b3b3c0ec83ed063a3ba21f6cd351cd2228c3c5819d28263b4a18ececf03b239a469a80e904aa3a8401d80810112021464c8eb9009609747758235063a3b941f6843f08723b6476e83dd002a097412a808501121534379949887db08d476780810112021464c8eb900960954750803b03b239a469a80e923fe39a41bfc14f02aa384c1a5cb191bb90c760ae84450ae2433a0ecc2551d4202141e38fe306b23b4c0068989063a37747fe8e3d03b22afa0cac75f0eb21eb43b2834f062200340bd417981c24fca028c0511dc1050612b8eea80a307ac6ee8141078e3b3c0ab80b31c7a00e40b18051002a05e40f281ad1dd200246c1937b093a4a0c3a387a9232e3bac0ca8257114a3a820cac08b1f0a325c22887d51dba13fc772417983d637740a083c71d9e055c0598e3d0072005404180f701f6076c30d8d83147e34d41bf92a312e625bc23884770996131c76c89790462441c338914d0b4a12ca0a0c05103d605e40d781631bba07144088ecf1da602cc71e8141006200a470d8319032a259a0bcc1eb1bba02cc71e8ed3032a041c76a836f069606b46c1937b1dd2025424e817925050d2e76980b31c7a058c0a0811507123b541b781eb1bba06544cb42df853636bc7fb8afe83d7042c97c41dd8a261434193410f81c635f49da40c3834e405a038d1850185005677380151c2615b40388ee50afe2c647348ee11bba03c40aa81eb03ba4b241a58d83021e144476e843505be43921a5c1b30b3d07760f580711dca15fc73480151c262c646ee81551dc203c4774856d039a1dc43bb87c50fb6077429a85111dba1264a4b94952852227476c41eb89f607760388ee50afe3b8400a8e13163237740878d8328824b242b68e6901e205540e6877321863b842bf8e69002a384c02886fd11061574ac38938821f) (q (ReplayFast.packedGroup 6 0x4141e38ecf19221d7c3d688a51d420a4c69a8ee1007a39a41e380511d9e384c0828c910ebe1eb44528ea10eba1d243ac90c3008e3b943938eeb0072054c024844101da1cdc2cc81f100ce360c0398e3d066e2c5433f8469050101ce2dd890880cf0234a048c431dba0a9c3ce4047807a39a40288e13001e00540b880471d9e079483c8ee101ee03ec6c18d35109e37740828c910eba1d2430c944a808f0054007803d1cd2011c6ee817100a2384c0f2907900ee3f8c1e083c701be03dc69a8ed31b06067c046829b0a9a0ebc1ae8eb90a6625aa023d2f90f620d92022c361247d00f601e800f002a3b840338972807b011471e803d1dca003c2ca801528623774451819b0f463b4c7748ee11b0612742b98a3b0b42294c00994011c2652f43ad8cc4808b00f4772800f0b2a071400a8177031a01140c8878b1fde1e8c9348ed327d6002419c8c87109e00a47508ecf010610c42268451017a00ec1208ed91dd611c4146404582ee00f4772800f0b2a0054023807302e601d47098109008a150c2a69619278a13ec76c8edd016e04d477083db253a1d7424987c928a9011603980751c260424024803d1dca05cc023818d001e165400a86f51dd60fb4022827d09f604d43ae807d1d420954927929f1b0501160238073007a3b9437a8eeb089a16b42248ee11db23b74007801512e61e8c4bc8d8322aa132ca4680450e8d01d601e8ee5001e02fc09c4073807a3b9400780751c26483409c8ddd00e60dd48fa4075831a210a039cecf031a3b4c18c82fa808f00f4772800f002a34d403a816d241a384c0238ecf026601cc2a24133807a3b9421884511dc23d247754047801e00f47728075241a384c0848d350b2a005409980890862114422480471dc23bac9d99425048608f427d8ea11d7213442a14133807a3b9400a807304f901d66ee800f0b2a063403a8e132816041c3ad813280eb377403a803d1dca0714007801502ce04e405f8ecf028615141ba83d6828706340bb803d1dca11442248ee11dd63b7449c90c10e7d04e600a92c71f6502fe0b386f3028d01d669a8ee702ee00f47728015089a01d470981670a8a14341f240758272042404787590eca05ea039c109001e165427d8135008f1d5c3b89014807f4c04941403d838a003c774803d09f614047098161007e4b24451814300421baa01fc00f1dd215c400a8972807b3ba42b88015001e25cc00a8ee90ae2003c5238525007a384c01f849b1f6500f600780150b3e02fc6c1400f9dc2003c77280731cd2011c7098015040d003e0398e69258e3b840398e69008e384c0a7800f1b0600f407881d91bba041477482c11d9e05cc111882b0eba1d5c3ed8771039a228c07a80750cf1088e00a822283b33ba4348816d00e639a40238e13029e00540ec8d3503aa4ee427d847711ae3b620ecc0471c26003c6c180731cd200f407a924f1552113476e8ed90a0a50fc25b889a808f0d2c0398e69008e06360788ee0808f011c0078d83036638f40398e69031a48fa023c0731cd2055408f800f1b063ba40d98e3d002a1dd43f480471dca5ccc2b88bc11dce123c76e945d08e212149dc8d34808f003c6c180731cd23ba40dc80151dc215cc0528b6101a60dd41e9400f80e6076471e800f008e384c12ec1b507a5011e774800f00e639a40ec8e3d04ba50c46ee8155008e038c00a810504e205cc18e85d1258a073218ec431089224cc76e400f863a13ec0398e6903b238f412e94311bba011c0718ee9001e4564709400f84ba0c741ba84fb03b238f40398e692862377402380e3002a059c28896191dba3b642508433001e1ddc91f431d9dd200540698073258a39a2138ced3008e01cc73480e3130a3b3a12ecee900e639a4772815d008e00542b893b50eea1fa4770844120ca088e27d80d2808f01cc73480151dd2011c772857101a613ec05fcee10ae2057422090650fd252f2023c1d91c7a011c7098ee9036a01cc73480bf002a3b842b9849d01a6225c5a14047801a07440398e691dce076471e80e3002a011c7678ee104463b94a188ddd03363b4c1918ee922be15cc41b8edd0a1e034a111c0731cd23b840a780e3002a15d422080d309f613ba023c0731cd2076471e8015008e50c47728ee1040f053c2ba844101a613ec09b90d720c9011e1a480731cd2053c7738ddd114600e4662875d1dc21d2402382230b31011e023859b040e304c33042239dc2003401e8639054e234c77441d9817e01cc0bb81bb163201cc7348ddd02ee4b24071923f1bba01cc0bb92c9020e02543b14139829e4a1a039cee900a2384c01e80731dca05c40ec8e3d0212088c6c1804f01ee2aa40458ee11dba11342828ed9287e1f2c3b08138844701cc77280511c26005411184fb0a0a3b7422490b4844702fc0ec80731dca088c05bc44d089202da111c03d10be076402880bf0386384c71e810900aa3b74111875d04ba0f0476742238e920c720ecc62f0352360c770937b00e63b940288e13007a457c76e80550892217a039c0511c2600540398e3d032a3b820d2c4a118510656280856f218905060f8947280e7541c0288e13007f005401f8ddc807b08d40ec8349007a3b940af819500e601447098ee90a020694352814080e701ccb3881d880e706546ee803d1dca01cc71e8015036a384c774803f807e3b820cac0730bae) (ReplayFast.packedGroup 6 0x113e7778241089e3aa2195cea906563f522ffc2411ddd17e658c807e8a9703c478f444f9dde08ec12282491d7e3b4c797844f00624ae2281c309067d0afe2a584af1e4a03fc1298169021604345d48e211c824d8c78c8f1f057e140c8d48d908a9712bc1f4961c82e705cc1af854a83830eec0e042f984a60be22e8c6d50dba15222cec4850afe157a2a2cbf90a89133e27d87e920c912ce12d834a894b03c43eb424d8afe486a0f9c24d05f102ae22684af29c6095c01981f309664dfca08403f894200fa048c091133602ac25297390bf23ecc82589690bde2672252c0ab0122266c22a865d0ba2190c23888c922a62a7c2ce84cf108e20fc4f285cf0f9a1f4c4028f8708f211ec34583e9016e19742d38925080a1294915873b207917e62b280ae8157176c4d440918bb6266c2e880910c86454c54f859d108e279c2e787cd0d7a11e41f485a681235ce44b4899b0cba1744321859d22a6412c42388050d16091c4ce85ef08aa1f3423d80ab08f20fa4238855f19aa35acb1d8813012215944d88263268d17be0ef85ed816e161a251c6d70cba1f4c251840526b5176e2ed84710abe0acc4b4459d8c8616748a945db8ba23dc22ebc1df12d1174625e899a8b8f1824388400581e2126400245bb82123fc22d2c4ed006906060be81808b430ea44b4459fa4d24f042c340c9869203222cdcf7b1c6614047c0445b8a5615848a444278afe01ba0c4c18906fd0d5605c835482c305847d94373978201ea181c677125d0b5e5858132843f1b341d2962d10aa20144078641113e175435095c7214607c44aa821f05ae10dc457401d803a19b41b9401d8cda007217bd07b09d60c0c1bf42b383be5bd4150c0270b0d02de05b81bf9fae25a205bc0b72a36266205bc1bf236a26a48a9883f1f0e21143fb8537134e02dc0df91c10b1e14e429a85250d8e1ba4388834912d2089c19c96cc816f06fc15085f7016d0a8629c8535037e19b417b808a837f167c2cd85390a6a0acc99c8537016e116c32584270c0213d417397070b4206fc1dc82a113511686300906e88b7166c272951b016e14e429a82b30a6e4ebc04082570f9e2ad42ad92a708b5166e2cd859f8a6e269a2cdc9a513461494bb34595824613e20c5d6b526f223f48b78c02809f013c0c54119809e04620c6c04f031900060278000816f013c05b42eb809e0baa27ac04f09e90b6e02782da87c3013c1f04575809e17b2173c04f05cd0b3602782cc8ad7013c46a4373809e0dca037c04f00dd018602780608a83013c37e4181809e0602299c04f100509e602782788727013c1c9422d809e08b2298c04f0a61142e027885e85a7013c16944e7809e142a1afc04f06bd13460278e1a8993013c33244c7809e373a25dc04f1d4d109e0278426896f013c61a4229809e08a2259c04f28f512be027894c894f013c69c449b809e3512181c04f0605120e0278bc68707013c1c141a3809e068a240c04f1b6911f6027869688e7013c3104453809e5a9a21fc04f1b2510e60278d8e8867013c6c343fd809e36021f8c04f19b10fb60278cd6875f013c667437f809e332a1b0c04f19910d560278cba86a3013c65b434b809e3e1219cc04f195d0c760278caa85f7013c65442f9809e3292160c04f10350ace02782f88553013c6504295809e3272147c04f19350886027860c806b013c01a408b809e022a0f7c04f119901f63208703108a1fdc4238805101e163432c85d526be5d9c36490a32b6a0a3c03e868702be114ca7a88130f0a0aa40f78220851f4d8431a40558c82452c85f956f236a285c0a48a21143a5d9c3818abd108e203c350404f809e01542588c0311b50a3636f87de85030e84006427781a62862138cf79157a3d92023cecb02a2011a11ec673051d08c61d383c3162a36bc7fb84b484471974b72418b9f2206240c384690ce2192c31d82770bfd046608c93c30315081e32891d083e31b1c9a6894083bb12048f041d9926e2c9a0c6c1d1199e1aea0b0cbc11a8d000632780011159051e32e8455097a129a0a1c6490cce15948a98847107e1f343e98f871f8643f483b870f189e0acc34c866a82730a5496d86f68267264c0068a0c825711a440486711082441a08fc47708e502fe2428c06816f14e429a869680fb0914124868880ef0dd4459407587360c1499940738b9e1494ba8406786120d02028c10b03ba0512023c23b190500f60cf90b6802b509c1ba8fd2801f00f473480511c26011c77281530092003c00a80731bba05a499887531a6a037c07b8ee1006e360c22080671da60f1c7678075024e04ac71e80310206274c6488727092645543ae8eeb29ce1664618407586220ce42f74067807a39a400a800f00e637743a993311a6a0e4403381972a1a38f2033c015001e00f473480731bba4cc469a875301ee360c04680471dca3b84220803700a2384c0a98973053608c403a83331d9e166412481f11dd6019c3a290c30b76526a03ac03d1cd20054007875301ee360c77093311a6a01447098127097638f2039c03d1cd2005400780471dca014470980731da601d469a819f12e60a6c03b83191d9e59bc7f183c101be03dc6c1808d075e3ae40f8873280ef047c4b39257196a14ac4bd407580e63b4c007803d1cd200540238ee500a2384c03b8ecf063204145e0835080e700f473480511c26))))) (q (q (q (ReplayFast.packedGroup 6 0x7c00287a30362499c7968401133a15bc02f403b9e523c9400f8169046a01940368d3d017e3c44043847100763cbc64b8f1911823cb2043cc07003d01b611a801f02d201b423884771e22021c227834b066617cc797406d80ca3c9422080051c420134720810900da023c26d84010c51023e0478f2480db3c94036808f8ade3cb2036c0651e4a11040028e21009a3904084801f02d23cb420085bb00f217943ae92f91e5e1f6c15f84f728523c62028c01f2a0e0144788806d1e4a10f40028e2102a613ec00f8e4102123cb403c875d0ec21f6c3f680a520ca3c7c0478c0708e253846c881df0f45023e0368f2509f600147108e41021201e40288f111e3e1d648618d3d011e11dc07680b4814b01b4792809d9e5a15bc78f406d803e541c03685351e524be4038c11107c901b6018801e80a3007c028844d00633ca40b4857f0061014600f80051c423c9479680512a0e3c7c0ca8e4080a3007c0288d3d017e1602028c56d000a1a7c28d8f2509f6007c0b48e212a0e51747208471021201e43ae87db1e3e0cd422080ed09aa1b7484d404daa0e007a01fc7290eae01e201dc2470486181200fce7b1e5a121c00f40318a8a213200fc01f02da00147108e7b1e5a152c01d84fb025250c442680310206390428793b321a63c643ae8f2902761f24a0f8f1f1e221264a4b403b9cf6152c00f8f2d02da00147108e7b025250c442680310206390401d8f191156141409d93b31e521d74a0f8f1f0f9250fc788403b88921744baa401f8b0e39ec78f80051c423c94200814f01e211042774005807e39ec7968487000a3c9401f8e7b0a96013402c844902ce00ec01f8e7b27263a0c0a28b81003e37b472080310052045408b879b0ba2258c9cb8789261606341a39116809b00fc73d854b000a3c940368167007601c478c804d1e3e10d49c98e83028a01446f68e41006207343bc8039021e1dc43bb8471219e36443e287db2b0e08d426c8f1107b611dc2078d3d0bb2493c2288f2e80db00ec01f8e830bf1001601f85250b0e00fc73d815d0a4a00ec0388f2d014a3ecc9c9961d00da3c6421b84ff091e1f9c3f587c50fb6104c20683d9000a3c7a036d19f203a3e24952939112c500ee01f8e7b1e5a027401d8f250ae201b478c85170a2a0304052961d1faa2d8408581d1064e1bea060cf2d007e39ec01d8f250ae2027427d8071018211c478f815d01e2029426140c180da517478c406d9e3e13ec038803b1e4a10dc01f8e7b02ba0274796857120ca1f9c3e28413081a0f646148f110fd61f6c002c0f1000a136426a85d908e255f4797403b807e39ec7968051090e3c7c04e8a19013a02945b0807109f6144478c85130a1a00ec01f8e7b01e201b411a830f2a6a2d0a01dc03900760cac6f6406d886a0134036409d89f601c401f8e7b0ada3c7c2c380f10a223c640268435013a37b401c8155018601b6aad806d08e21f2c06040c3807e39ec04e8ded02aa161c2888f190a6a059c78f856d09f608d404580e1018600fc2c392cb0bf1038601f8e7b013a37b40aa85870a223c6478f856d09f6030c2fc8299036a03f41e940c3886a01c401f8e7b1e5a12943bc877108e21f14060d49728aa3c441ec9586813b00fc2c38513109901460b3803f1cf6056c0aa8eef00a237b2038c03f00e2124c7968f1f0b0e12640bd407180e20274069803f0911027601f8e7b1e5a121c50c4071807e39ec796809d00e23c942b88a1880e301c4796409d807e39ec796809d0ae23ca4792850d091636440d983e4813b2c6479680a516c20274038c51100e1027636b84932c3a027402e90211f1246e204ecf2d00e33c6424c8f1e807f07ac0388ded018600fc0d38e41271203ec04e403f9e3e3cb401f8f250ade286478f8f2d01c2364424e803f0b02078c06040e1818637b43e080e0818300fc7928ded02b200e478f844102c600246c880e7020e34f408980c1079658742d1844f23fa3902060cf091e4a37b40ac8039001e0f3c15780c11e5e12dcb0e4113807e3c946f6815900723c7c2208f2d0ade01c427d83c107863bbc00782452946556cb0e963f08e205d4a324107818637b40c9860081c34e2430040c38bae00fc7928f1f1e5a15bc4cf4071a4b648bc01f8f251e5a06b40d7939300e23c7c2b780d280e315b47208ded020e3c946c88f1f0882039c24e92830cc61d1c238875100e200344cd961d28ba12c2038c311240e017c092403f807e077c8fa803f0afe030c90691e3007e15fc08980c7016d00fe0598e4100e2144478c84fb1e5a3c7c21a80e1035a04fc6c880e7291a46a401f87451e220f648618f2925f216746f68d3d238e561a070cf2d00e2144478c8f1f093210d4026850d0a2613ec0b19019241a00c408a8ded007203841e1800f01e605cc7888c290f960f0477782bf02ae01b20b9c44d2ac61e242a640e19e5a4d9450c86d901c212c2038c163028a01c48fa40e181ee486a038d22f1c8205cc69e808f021637b49c481031e5a06b46c880e100e1122e7968493094205ee5c08f1880e3267c4ce856100e105ce081922f1c823cb424581ad1b2202540b9817b0ed21d244cf899d1e3e1584073928282e7045c24580fb02160454917800d018e0d040b9809b1fb50afe777823b048a0924120844f1d7e3b4c7978ea9057e3c42302ced305123aa2300c0b31c81) (ReplayFast.packedGroup 6 0x3fc003816303ca003463583c907962c642994063872e29e200dc6d300362262020c4a90d5a1acc00dc4af0df1001e0f081df079203fc1e583c3000e0bbc17d82c70dfe12a492d8c972472006c11b8a168037023c4b44007800e0f0c88583c30792077c17a80072a52037c8ea8fb727060462003c3c30afe0104031809d000e408c0364007813a018c020857f0786001c97b8f1300d9001e04e8063008215fc03382e103be0f241e1806d286e42a48538007000a33044b4846b08fe006a036c1e100ce04bc17081df07920f2c1e1804300da02fc099409d85160b84031804103be0f0c04e80db286e43d405a409d80c6077c05286130786027403180410afe019c17081df07920f2c1e180c0814b077c170806307860bd406186a70149030e03382f504a6086c27a8063008207841e480ff28ce0fe422384b1000a030c06f8063808215fc03382e103be0f2407f83c3271a27bc8c4806301da040c06286ad061a478c28e941701c23c847d6810704a636f2083c3c907864e340ef80c5061a038415480ff05c227bc25a863307163c840f08591265903861e4843f07864e3414a938306fe03b4081804105c246240ef80630afe031418691e30a3a505c35691e906d2078416a831d05ea169c20c80e081db03b4081c6b3018903b6062835107860f249c6806327060a541bf83e701fe0f0c1e481df05c24e348c480410b9627bc8f4836903c20b5418e82f507ea12c4070ca4d155a11fc82240c5878648e2031c6b900c501061e483c300821ae406280638a9e0e22020c25b09ea03fc0f08c970966019c17083c90786018c2f880c5271a3edc91c822b04361acc18685cd0082256c04c8034818b0b8407f8063078642a40f084b30afe019c09781df008637c479d84f11e65018e03180ff04b6078464b82e103be0f241e182f50c16031406fc2e103be02d2062c9ef1f6e09bc25886810aa2437a031c2e1000e03fc12d81e1192e12cc2bf8067025e077c1e483c3286e4d948f490230e3a1c7c853925b0c161a9c32b8d6523be0a24680921900c6030e66080c30bb62662061cc031549018e11b8a1f16a62d5c5a08063164503060028969059e021c05fcef11e761b8c79f406d88be39da033c2e103c2077c1e480ff07960f0c03392ab00da0bd461683410d66029638e80b480cf0bd405283c315420f2c1e481df00ce0b840f0856d01fe0b5405a86e100da04a4281825309ea0bec21886ff0b9e02fc4b48353011e1dbc50f40bf9c46390c79e85bb1e7502d60218a23080e2dfc50f40ab83a21e8429940a58786027638e871f0d62553a033d20d00ce478a047c3971421021e1cb8b2c80f302444cc40718a7e180c37f406d996a399cb8a82fa80d7177432d86450d8e4734400972d208a4da44238845087a08fc40287f70efe1b9c0798317115d01a616e896880cb1b1c1d28053a4c258b200fc01f00775294a21401f9ca24f544fa8d55032e007c01d8311065e01a41e48d508077003401d40518dae0dd437d404d8aaa1ac43d0403f88a240d201dc0f72b6244942ac40319d2a03a46ab4005800a00c46c880e71e3d00c600280df0062007c01d80971e52518cb0e403b800a34f40768f1e800b00c4792809d00620014200803f00a6014402687d900623c940028e21003e37b4082961d121e2f042c38f2d1e3e019401d8d9080cb00c4792801f1bda0014710893329c24c1c78c403ba5da00ea01fc05100623c940028e21003e37b4082814d0072012401f405380a200c479280051c42007c6f68105029a00e4024803f0062007c227961c80a300c479284411e3d01360028e21003e37b43ad882a80773cbc12383cb1da500c60028e21003e37b40a680310ada00ec73d854b0c3a01340288f18809b00c401d801f1e5a3c7c134804d00d639ec2a5856d000a38846f68105029a1264282915f026a36443ae94430fb6521a028c01f007609a4026844900a20a2407e83610bfe3aa2028c04d001e08e4123823f1d7e3cbc0a08ea8809b00c401d8e7b0a9615b40028e21003e37b40a6803900923c7c02687350eea1a72026c031007639ec2a5856d000a388400f8ded029a10d421d8f191e220f7430e803b003e09a4a0f8164807700c40ef896900623cb478f857f02e215b40028e21003e37b40a680390092031c1b880fb10e259d46c8847101ce457c24e8f1908922aa418e8235001e556c0628443055a3cbc1288ebe80630014710801f1bda00c422684491e3200ec41585051e5900ee7888f1f000a38843ae87c9287e3cb2018cf1f000a388400f8ded020a05340188171216a153427d86e1026a1d7c3ae87ad009a3bbc01d80531d7e07cc007824506ad01360028e21003e37b40a6803900920b0437a800f1e5e03cc2218bb680770c440028e21003e37b40a6803900923bbc88b82f9001e03cc12287372922110c78880ab1e5d00c678f8e7b01e20014710801f1bda04140a68f2d090e09dc27d9470803f3c7c00f803b009a390406f80f71b2200c479280051c4204247968401093a50e403c4031803e00ec04180308077013400f803b00a24be42bf807080a3013401d88590aa900ee7928441000a3884024803b02a6014469e92ef0eae0134720810900c9014601d801f1e523c940028e2102a601347208109017e3c440288d9118261d74032c40100f10146792804d00a2)) (q (ReplayFast.packedGroup 6 0x10a20bcc7df0ad606320bac00d1311052e003800e826b09143514127856a27ca042c3c7001a0214072c08f000902161e380070035011e19b809f2c1e3e6a01ec59b1c66011c781401b803609bc012803d010a03eca19967501ca4e348e58069199a0b2c0f740e5803609bc012803d010a03eca1983c10752541ca6083a7049659d44388381024e154c8ec85a30296039450c408587160e341e084a8807b10fc00d80fb04de50cc01e8085041604d482391d8826b006cb3a80fb0702067c8a3403d830e00f2075d0951c8e2dca01ec01b01f609bca19803d2cea01a41d49507074e092c438802501d600cc107812723b241e47d9814b07fe0392093c55d0b0103ae00d80992cea03ec1379433007a01a41d483812a0e1adc1d3824b10e2009410d8035033e0fdc8a391d91f66052c072c00f0b52049c0758f731d9236a422080e4824f3d447628da51eda10ec07240eb8ade3b0c7a6837d1b41030677d85ab1e0100f60b783c104aa472c1b34025803603ec1378025007a0f0493391cb14ae50ca01ec01b01f609bc01e8fbf107900f621f8069003659d40b883a923b203ec1269529052e00f43c9808a804b05c400d80fb04de00941c3838d075250cc8ec824d05f654a401ec20b01810096185830d0d7210cc00d80fb04de411c126401b81d6006c01e826f26fe3fdc14d8531087e4e04012855302ea067c29f820b09ea34ec4b44025887e03ac00d803d04de59449bf93570536581c2a780250afe0f5c49a86ef257a1bcc6de402584de0a6c7fb937f02e9006e00d826f26ae0a6c0fa8387078209bc9ab829b003607d41c6858713be205c14c899e803700f4012801b07ad009614d938d239647542be82572bb1006e137803d09520e340d5817702f60a6c37f82570b9e0e8c0bc965126fe4d5c1b480eb22e6078427a823103c602cc1a38127162a0d2c1c98c97004a35940c9801b1bd208140ca8968803729344b481350036115425e864717e222545f7401b95e2006c5e84135846e04d40cac3991409064e59982370326081409ac5670269064e5738399133505ee01e826f2ca236bc9ab829b0dfe12a412b838d035603ac11880b3068e086c6f780332a3a41e424840eb807a0374ab8803d2a0e52da01ec03d02f630b413781930d660e34a8383d6807b09bc0c986b3071a05ec0d7826f03261acc1c6817b07ae02cc14d9357068e45cc58a800f032a0aec00281ad1d6a3594358937f1fee03ac2a9855f0afe100c68084cd224e4c949918319007906b613781930d660e348b9817b07ae2c54059829b26ae0d1c0ff96510b9e095c959976b0c2a340421884b11aca16640078c0301d6065415d920b2e5a2bd448241959a6e3af40ca88ef1b11064e0d685b1032506be09383d6835b3fdcab8829b041a1f7c0cfcfbf06fe153ca944195800a34dc0cf8de0832705ec616826f2ca2064c0068a1f02f630b414d93571b5e09bcb28834705c6065416b8399000906560bd8c2d05364d5c6d7826f2ca20d1c171860b000a35640cf8e04832725a41d48068831327ac4f48b7282f70a6c9ab826f03ea0e1c1c6881707820ea414c89688107461c8b780830bbd05e66d783ab20fa47520bac43f030e3efc2af95290aa600d435586b1041a208c1b8853112d105ce326848c82c70804811415982b2045636b83e100ee04520acd6f5135217bc7eb800d133e265c0068989072a1c1c41f8f871f9611d44bf95ab133615940a1909913323fec4d1415581f2401a0a9c00726fd05062328636826b0d3451b40eb81e603ac6a7412f90a621443fb872b22a623ea094d6b512fd04960d3825c822b1b5c0bf920f11b24fac29d853d2e2a142c16941139eee162450c410f86ba0bd41d083d700d2325489582a7021e0edc18287cf0719043e1d0835d00d20bd41eb8c9509763a6a083c2f507360372081c4eb07cd03fe4ef8a1881df1ab46bb40ed8d5a07ea070c6b905ed037e7c88258818b001c25c40c3876647a2060c29503110156ba48054817f56c426b40ad80660c0a052c87b0ae9027633787f480db06cc8b14069879e001c1e84067861e0b1a020c9470845006e1cc80ac800f0f0c02090a90792001400383cb00ce5d249b291e901a601a400681d100360bd4043839716522c841368b2a80d30f0c020806726ca267485483cb00d2268cba4899b0816074400d89a705aa0b8417a897f134a19040f6406980820f0c1e491e900d5019e02083c9078647a407f80070ea601041e483cb0786019c1a086b30e39019e1e4806900090106033804112d101ae05a800480cf01041e48005011e010407f80070ea60f2400283cb185a1c62020c067001a01041e191ca8083019c00683c9000a001c1e58a2f05c20bd41cb8b2f000a074416a839714f22cac334806b010e010419f916b03fe2c9cb9685cf11ee3c6c37c406b919e232c822806b0b9e0762033c1d700ce0f24002800707960f0c4cf89a910ce218c7eb8997016a0e5417082f5063a089c15589a508623bc47118ec102a208ec9f984d31e6d019e170806700da069c1e48005013a0f2c05280b507e20cfa052cb1900da094c285843100ce06b41e48005013a029405ac997072a2622052c28907920f2c1e18311041a34cc8c480091be23bc47608d411b2a00e40ab823b02f102760b1800701fe0f0c07781e480db058c003923680cf) (q (ReplayFast.packedGroup 6 0x415c0aa8d011c5234347128e111c1a08d42e4804b27c2047a07cc03d019618ac06b9431205e15fc29c8535032a546c05b829901f2070405040f9a12e309c07c83392c4500c631384931e42528407c905706c208d46d6813700921d743b087b90ad23dcc01894911ead048601e80cb0c56035ca18902f0afe3a6405b40d7819600f40ca95ed2a36139428e851b0b0e5174a8380d7000e003c7b7932309e2079a06bc6270c5a18ac34190df0b81032e01e81952bda1a0ca8d84e5019659d406b93410d3e147428d950728ba54f42e081212a0e320409386850295049e6fd8f4d09e23db2090c2c31ef638142788f5881af00f4a8d80cb2cea065427d857f28623e7419b8f711b4e3df424e886e819700f42c394310a7214d40ca95ed2a3615b42c285510196510c5518099017a490c2f680d724861a0c272812109d246d42e885230b8616f47f981270f2e0eda090d43109f60e1499193711a261d5c0a6881481af1a0c27d800d01ae040427491e10ba246da06bc3852646344c3ab81211029032ea8d80cb00f2035c01e85872862231c0064101ac0e139c30540cb807a035c0c1817f0b0e50c429c8535016e003408080cb0116494c006410183a20bb418388c481af035c01e85850aa2161ca1881952bda546c2b684fb020202dc8e0868302d60b1425688411d3209ac274918682d71a0c1fd8a0729ba1cba080c49319da12c4a2e8969277624fc2df856908761fc43f9875b0fb605ac26a40d7807a161ca8d8969286202869dd8205142500f60ca95ed0d06546c2728f990ab658f4315803d0b0e14d46d980a112d2035c0809269109a07440cc86dd2716063c3d18a2c81af25a429286830b9e035c2038e4b00fe164c1c8894481af49a442681d10dba0ed2050c4e50ab6546c341803d0b0e36cc29a86310c563e640ca95ed0ada13ec0dd94430142035c0cb800d03a20fc491083b4832f13947cc951b00f1035e9b88fe7264a075468940a183763ec4050403d89ca156c237862b0d06405c7cc81952bda546c2bf93410d3e146c38b90212a7a4414044843100a6517c2bf896901ae001c2e293711a2e3f9c992859f25f2065c0848d7f005e11fc002822f065e00f20cac19509ca07ec7cc8969241a06cc10582051c95082e0d9951b032a13940fd8f9912d2156c237920d28be2f9c102c4bd142906cea8d8a13032b17bc0ca9017205e02cc09f84e5001a126ca7b8586832b04fc341951b09ca15b427d82050306154405981b3036a161c9b290d90a4a53dc44b8195001a06341ec83e707d2082c6018b4c8417300c598865b22a6211c422883f0f9a20143f08f8708b213cc27c869b02421c3c2b487f10f1e1eec3b881d31d16525474342058d063e3c237854109ca3e6409f951b00a6161c0ca94f7031a00320fdc0b32596161a0fbc183031907d62e785dd126e07320ecc64513c504d642c8dd48107004c2a14063a2b65d248a5867b08d255bc2b5808300b5014e029806300d206ac80b805300c601a40ef81ab04bd018e09a8053000e075c0ed83c103b2018c00692f30325018e00291cb0b5e07d415a8063032507d6399824b03e907660ef81d900a6001c67d825e83b3014c0038cfb202d04d60ef813503565a4a09ac05300d20d74006815880a7001c1e38117065a0a040ef899f077a4d9409a81f7072226a439d856513360764029897e83ef267c9b28fd7056207dc2b281d9133507de9b289a8826b001c1e381170502077c4cf83bd26ca003c27d81c51c623c0409a975b135105160a8852c822f069c0ef81d72d26051408b8dd483eb07dc14d41cd943607347eb8b26839b07344d041f3801a07b61d0800483b312047e78272803707640f58b6b1342158c36788e911da006c5b4852b0ef61fec2bb91bd0fee244407886e50dd2286c2218249001a0c449f9401b9342006c59381cd872e00141408a1a803707345b389a105ea07b41c88399159a006c06e41ed934200141cd81ec83d707345b3971d1435076650d84fb03b107360f58b5b039a2dac50d96f516a201545a28561004e0ec490e8f790a562da20f5c1cd16d60acc50d41cd83e6286c0e6883f263907364d081eb03a23e1c3ff8fcb039a0e8c0fd8b5b03ea2da436b864105b62c9c9908397074a211c4248a8307d60f8439682fd060e05dc1bc84810c462d142b284c12d8a149425141f5839a0e8c32d86c718e22d142e381f5164e0e9454141fb9f0e07341d187d10ffe26840f5922316d259fc7eb951b0c822c9c59b83a522a62a0c42381f50f9a20145a285fd053e2d920fac229043a2d920f9c9a103db003450d41eb96a2162c006974710a21cac3209321122e2c9a0eccfd700be26820e6c65b12823e4c835871116d22d943678b5123822d142b28b5b0a6e11cc00689a0820f06bc08385870f6506be17a8107060a1f3c1c6869503a250c41a09461176248841cf88b8835b0d6c1ac808a833f161c4ef80d2832b01e44d240fb81f622020a1c5d7078e00140a191ed06b23f5c05a416f872a265a0a1c9690dc205bc1b385d7078e0f04003899f069206540cf80050b5e59acad58cfb1336050c333856513323cf47298bdf0caa0dbc2e790eb136617744d2419f8dc2175c0b7800706ce06541a4897f044e19a41b941958782239c13a91bb162a25fc5fd82b483270b2415a897e830f129c34a417baa52) (ReplayFast.packedGroup 6 0x1c1442287f70dca17545d189cc82ab19040ec4153a256265cb56897f0562043cb1089888253043c094414d898e01842c2414b84da2ca2039d6c500e65bea03cc065133e05bc4c481d100f245044d68877029501e603c816f1312074440f897f029a21dc47282fd10d205dc98e90a521c10536032899f1336052e5d1899c80cb265c0a5899b10c601e40b78989135204fc43381f51ff60ac4032414b856601e41c89379009615748a384ed0d7e42b40a940658d8e190403289551aba07c426284bf09f903ce15895ab12d101e603c816f131203cc4ce86410e0621143fb81f51fc903ce079914b238204fc4d440f38c8205bc4c481d1072245044d59153179a211c42289b3100a1f843fb814b133a03cc0ee885a8297562c454955481e726dc363865b0fee21b443582e926d24114b7186e702be14bc07988bc827f196c43188671346175409f90450fee56d41a486c70baa1b940af865b101a568c21b95c70476190410f920b01e6019470483a3072201a209fc6410cb6219c431821f12fe17542c68821108a214c851877f0e0a2504b3f82d507460db44b486252cca125c4cd40879442003448b800d0742021c00241358402017a093c8eb143e287450b8a152322288202fd365024e1c7424f9023026a15b402f89a4824f4d9490e910b024e01ba09ac2b3026a001c90e803c826b4d941504127800e00f2092c3d3162a0ad2090d1bb07361f3c06483cb00d1047e2b297448203041c42c857f0201041ea188134820305a4955855481f30c4418d80851dfd00be2d2818c805700ac017868c81eb16bc07a82de81af05a499892372ca100fe0b8803e819705d44ff403d944200f400e8a16807b13ec06591b522b6287c50e80271ed2161c01e8a148197288433793992672285c5098c492036173c347864b03d503261cd8106816f0e7c52e40ada286183c10994d6814b1acc3778340814306b403440818daa02b203ecf8723ce1ce2036c7231d0d019632d881d0d0d00a601780290f6a0882010c021144500c61cc8968804300c451086410e0620fc7c3967f00ca01b401086d9143101b63208703107e3e1c50a904b142d019651086410e0625a442287f70fc2019450b88bf2b16555406489fe80cb28843208703107e3e1cb3f8847100a00848e08a19143a1754bb3856f2dc5018e1cc839d000900c64b48a210c821c0c41f8f87128221143fb87e50fc2211c4078031142a018c8e08825110e284450e839700ca01f433f89f280c711a44b484071442285c02188bf2b163f9429484df2aaa19fc2f28d1d26c21422018d67f2096159450b8031143101664b4839703d900f601e8062809700c4150403d9fda1ac4a1b867b1f320fb458a8f20803b0074272804b00b200840fd803d0a3615ac0188587000e078c0f083bd143e1a54225903508c21f3caa58b15101100f6025805903f6007428d803d009600c42c38069000e078c0f084f70d2a287a01ec059003a012c2c381fb007a008402583b700b20074018858703f6541c1e0927506825ab4660800480b300c4272855b0c6218ac00e8587000e1a4c0258a1e804300740108fb7087e0ef42c34021803a546c2c396750546012c00e858703f6146c0188369000e57b4010844b2a365174272851d0d3e4d0495a85c080431a54526401d803a01640258031004240bc2c28007156a287a010c01d073a15fc00e803100da06bc010406d86d2293202cc39d087d008629c8535059a11f49548020803b14d402584e50ad6007436d8fed236a1c74b1e842b151e2064416401d809615ac29c85350a6e139402c806d059a1eac0fd8523003a10ac05288090d86027c08c8838803b01b429c864f003901b60258031143d016602580310dba016450f85390a6a0b3455a902f0afe11f4b5783d725d20b9a02cc50f0dba012c29c85350a6e00c402c806d076e0eec50f890b0f5619cc1bb808122ca11f4128823c80db012c0188a1f059a0f542bf8ab5205d016628786dd0a6a14dc025803107720f1402c8a1f0086242c3d586730c22371c1bb4059990e0f1c1dc80b720760f1429b804b0062546c50f87ab254e0e84b5b404b80a6012c2c38535016e0b3400687ab030605fca1880590d661b7428783a108ca014ca8d83d7068a068c55a94192522040c22940598096014c2c380b7001a016416687ab0306074429a951b09ca46dc24d84e703460e841eb832525d501660e882cd0f56144c09281b510720c8c896404b9fae00c4025813f014214dc05b80590a2600341f081d1030601b441c830705da300c5a440a180a6161a025c0530b0e00c4b7a95ed134a00345b980532a3614945ba8b3b0d8e19248a99369108a20fc3f087f71f0e2e8437480a1009606f2050cb730d8e0e8c1d6962d150d012e1248349062200c4a8d94310576012c9dd8e5f088623d49f9404b9546437201ecc5d0afe5902018c68301960654af68031007a18b431586272382437c305403d8d06032c315902f01ae15fca8d81952bda00f4018804b286214e429a86270c5a02dc05090df0d86182c8cd8101244217442e6800d084a0462050c1830141012e04c80bd0ca6244a018c03d019618ac06b9431205e15fc313951b00622a8c6899323050a02dc0cd8004806300f4065862b01ae50c4817857f0a7214d431381952a3615b427d812101f2124c79094a10062)))) (q (q (ReplayFast.packedGroup 6 0xe41df80071cde38fc0578e150372362478080e3012a02fc06a8abb250628943a3874302164e4c3dd8771067613ec0e78ef50ada06944058ef281ab124c2508b811de902fe1df80071cde3c0477d85870ae2267a057c3bf000e39bc0a781311c7e25a40578d371e0206ecae180bf0ee21d5c44d85051dea12b42558890817f0efc0038e6f094a3bda057c3bf000e39bc05f81cf0ee6430c73780e9015d02fe1df8007017e3bda01cc3bf000e39bc1dd8005007234dc0ce80e901aa072c5128b1926e503567378d3701d206743b990c3015f4f640588e3f011a309c6c4403985de0a2407e83bb077e039c05780392bfe0cfc06a84a901ef05b418e40e7800e0bec2c340af85120efc1d483bb000a02bc254833f1ae502be07e830f01a500e6006856d075202d40354009800e0efc6d68201016a0bd4002829900fe059421080fd254e1214144833d007237ec613927f1be6374c0068dcb1ab6002421d8317048228642b98547141e02bc505403983363a2c18c8e0d1cae3a040ba8a0f087628643d18241020a00e40048d7501ce31848b440f581ea00141cb89a9134a1cec32082e112fe473cb2640f581ea0b5407b8b75175a190498e82e1108e29e4402865f0d12173c2ee95e481ef03d459582d50cb641140fa8b2c81eb1b044ab8503077e2a82076c069016a0f52068c05300c9030e3369398817f3c042b98e6e816b0eec05a936502c6030c8549437243a4d9409340b585ea034405f80b50722287c06dca230b6a285a068c0b501870e741408064817f09dc05ac0b51f660e741d083bb000e0b8443282b1001a010a05ac4e5078a0eec003851f0dae0dd402885190dfe1af4225825b0c1e16f405a846310f900960428053004a0dd41b24085804a499401f80479fae019201fc0250a8600fc006802d0202076c02383a100d101ee0d583bd0a65015e60180c2808f00b40b883bd05d6399a01fd265004b078c02b82fb046a1b842bf81df004a00740328101000e00b40078eff1c02055c0238f7f007e095c7638eaf03d203e42f54047805a15fc77f81011c02055c01c8f711efa14fc2b68fcd1ec605eca5480bf008e034202bc01d020215fc2b68007005a05c42a4805708a211347bf800f1efa3dc477f8e011ec616a412281571f9900960038024805b00b42bf800703be0f1c2eb8101004a031c1b886bf2cea046c8a3402d805a01ec453802d028e25a203dc08506ba03d41e38171005a48dc0b083c1069227cc076807b2152452c8f780db056901ee7cf807a81db0e0c90391ef024901ee0b892370d2a14946cd8b7314ca19a403d4085810a03d40b8802d246e0f0490d80f72d6e1bcc377819301da0faa07ac17d078e05c40169237078203d40be8171030202241b1854c83030c3c62f417d82e200b40f2835d284d00b6029802d0a85030e15a8a7c805b030c1e08171000e076c1b181ef028e0f1c2d680d300ca2aa4226817d271a0604016818f0abe02f47aa818a831f0a3c081418b93862ccc47b89c68187150c0a383c7018601920b5c1c30abe4f2416c416188a205c437a854c828f0d74042412b829a00f601e812b142a00740a38a2102c2285a037c3111f6e25a40bb93ab02460e640d08e01038a01ba0b0d153108a1fdc3f0864b0d9614a426f95492bbe1a9c0e881610626421c507416199ca109c670403d82c204ac50a801d028e2924aa4803d14b905860a3801d1442406c39285cf0ba61c54525412b8c9e04aa0a3c1470256193450941479426062c50a4025873a00920a1c35d073601a209ad63d236a230a01ec135007904a625e8455108e20fc3e687d3100a3e1c23c847b028e1c6c840907721320abc62192ff0821044e41f8f87108e1f4c3e6870d0db2285450990990cce31c49aa9721143a28842029067039903ce2c191fa81ab12a422880ee816b02d40e880d5001a267c00389de81ab02d42af8007022502d60038586812315b400e858a80f34264428872b240a25a2032c99d003701e44d480650d9e01e44cb8091131202d417f929908ae25fc079899b0cce159c9b586410c8a2694303801a8123019403c8091025203544d2409180ca1b3c03c899902a6269404880f32e7240f201ac65523920d5401a40d581aa23dc4cf40d58aba54a406a855d08c619541ae83a105c248d41eb80b90ab2134206ac35d074201a443a83b7041a077c030848280cb269c06a814303be05844cb806512fe0e9436786690e222144481898907420f5c1a4973100f5050e0b0899700ca25fc1d286cf0cd21c444288079120626241d080d5076e050a0b0c99700ca25fc1d286cf0cd21c44428890313121cac42a880505aa0bd44d286411916173c49b91cd0399050e2eb83d281ab050c17a899f0ac61b3c4cb806512fe0e94334871110ae1cb4428872b00f213ec48189890742058406a91cd22a609e40afc1cd2d4226620a1c99f11ee2692032c969028601944cf8563075a3cf20a1c14300ca267c4b495ab04d6269c4cd845b0bce26620a1c065133e265c4b495ab0b1e1e54428872b028626241ca870682870e8c1d0923b00d2050c4d3406592d256ac36796ad0b1e26944d3899b0c820194565407980f225a206ac1c50af101e6b9e83b12e3a5d2427d805f133e01e45b980d5139d01e602f899f2e9201e45d189d080f3190402f899f21525d24365852b00f2) (q (ReplayFast.packedGroup 6 0x1c341828275073627cc027810f14422f040189221002e287436c909912be0e7c0e6403184ea27cc0e88305009e043c510870d080e19a4443888b07360c4450b80310ac631843ca81cd186e0cc4097404f8e1a008447b83eb142d00c60a8827501fe0a3411980e1042207f200bcf9d009e03dc2af400193fe2864018870710921cb4422879f108e201400b870d024637447a080010c8216d406d91c1025228547fd85652d8a4d74260822312d22214222857b0392057424a41298c82470450a85650252284a000ca190062005c05681730002470450a856506022882000ca17143227fc09182ff00621c1c41f8fcb1f0e412c3ca8a150c3e0de40bb80008247018c5084031806227fa03cc4e52d0e4d6a00bca1d13fe01e450e86cd0b1a018c4ff8a190ac6159450a8469002e00047c8855b0c82289c26e9646802f05dc50c8565142a158c50e806313fe1c344b49205108e20fc4078f87104a41ac00b8a271f3a28640318565142a1c342af88070085005e4ff8a1912d24814424876d107e3f2c7c388450f3e211c40780631572159450a84690d9a163417f964d06f220a4130826704ca04d418f81230bc6138c27091a102b627dc00b90bd1069018e4ff806312d1060653095f114a1019e13587fd142900660338018806f1a0c01b412b8256006200dc683003505360a68018807b00f400c40c3818600620bed6d5003105eeb568018824f1a0c093415382a600620b9d36f00310326064801881af035c00c4171853a00620a0c141003105b60b9801881d71a0c0754163830e00620b0d12b0031043e0878018813b027400c400180020062027c04f00310126024801882af119c00c4155994e00620a8c2f50031053e47c801882931f3c00c40c5818a00620a1c27b003104ee811801880831a0c0204137ae9e006209ac88f003104c64498018825b16b400c41258d064412090c4bb0031046eb878018821b5c9c00c410baa6e0062084d70700310416b8e801882070f7c00c40ffac1a006207ec2f1003103e6844801881ef57f400c40f5ad6a0062078c7f9003103a699c801881cf370c00c40e3a27a006206ed0b1003103568438018819717dc00c40bf8bea006205ac673003102c63378018815f19b400c40ad8c9e006204ac64d00310236325801880fb1a3c00c406b8d2a0062033c121001901762a7822080930f34a91404588da040a01cc77b00fa20a441f92028033269400c8a1f03e6269201bd21d075642fc369813509ca31748da85230ad64972005c00b07ad000e1cd94b70286000c06e95072ae1008e3678a4e803718cc0e895030dee112c05640118d72451c05a800300d2004400686b90d660bd4001835d064a1c7407a401180220e3c008800326ca0192008c2e10006001c7eb80650bda267c15888648017000c034400980ba403424640038046000c15e8253001208041df83a305aa00e41d482f305ea019409e8067063a002c10c89a502aa26a439d8d5d0b9e062420f94ec801700e41dd8009075201aa001c04500460a2417a82e1000e006c2dc800907760014100809519da000c6938d75006e023415280b109261cfc3a8875b123a04dc6e584fb00163a5c008918b082a54741f188608023114407b400b8092465c745400380920a2480587710eae1e140058cf52502324496f80030022124c05784fb047608948ff85b3081210c42178d4c812b008c14480951112008c1448007012a397c7454095984e011401182890012006c00380951a4e38e408493d91286324204ac09510863462057c24b1a590256805800b8ee6430c3b887570162002c648404580460a24003801b0b7200247068d0d01d2072c3b990c301624f6c0468e07184e35a201cc00912d1008e00485a100360eec0028007012a008c7068e5702a20c5c120834f0f4a1e9c3ab877d040600446484023808a006c04a8023184e0bd417082ef00120eec10083bf017e00e400d83bb000a0c5c10082e105ea0e8c16a80af15a902fe0ad80051c1e35e475880e320161dc43ba87a9017e302c94092df069e159c31f40bf821a247c0964045812a008c613800900360eec002815b008a0c5c120834f0f4a1e9c3ab877d0406004497d8c911b6101167078d791ba6038c022409580460b8410081b5076d008e17a802300730eec01c4023812a0bd4170800900360eec00282010746001c16a892d017e06e47ea8023015e38ec6bc8d311ba502fe1dd8005040224b417a82e10012006c1d1800705aa032c05780bf01e23ab2057c31715a22b0c534865b04c602ba065ce57062e032a05fce0f108638ea011cdcb1c72008c72b40af8482056c1a787a70efa082493791cd0f220ada004c3bb000a001c004807f027602fc057827f0bc22ae205fc3bb000e0024144813a815f0eec17a8039840221d407a4009800e0eec004858728620a640b2855d1545002617a83bb077e001c01c829902ca0a2419e800d0522002496589df1f66052496586ff118616f44174039800e00e4a1880fe807300e40039431033d00e60038038812b08049124039a86203fc00692150f65006e1dd8005077e001c737801b0842064471f8c271d6e50c49b990551dee161c6c28efb03a609dc22084cf0ee9006e1df80071cde25a41d48039184e06d46c48f0126e6385407181cb0ee21d5c00d93b30016252c77b403992d2) (ReplayFast.packedGroup 6 0x22d41a140358002009c008801d001a01dc0698107008a00b435c854f211e0d741a18293127500a635c801108c6017400e800d06ba00a2016c107003a00341f28183087206341d786ef005308341a14011803a00342318fb313be150c08384e52d26060c0bf801122fe4f1422690d509920ebc0148083078a04b2014c20d068900467d989df0a865a4c0c184e5020e00740068011005213443b58485053100a62a1969302fe060c27291fb020e007400680830052586409e85230d661b741a19479050e01aa014c4e508c6139c2648e792a4d00467d989df0a865a4c0c1801d001a13948fd81d10a1e11242fd818d0016004443c8083270e02540b840278002075c01392ab25f204446ea4027800e00d40138029000201ac07180c325b6075c0ed809501f2058c00e800d01a6071436f806100b601640164061812a076c0eb8117003a003423183c1096e05b40b580450132153c0c6405b922e0c4408b8085000e01ec79e803d1dc638ac77c8c931bf901662b0856516b1015602c8dd480a3007400683411a5614cc35c8309060e57641a58183192e132201ac0290002034c260801d010a009c021803500a201a40a3852705ca5b9c5a04051803a00340038463035606c432a80a9239201746ea4035805200040698043003a0034042800708c600d40d581b10caa02a48e4805d1f3100d600681db03ae001c034800f006a06a425884f7009707e472340359f3215042768034805b2d346308b408053014c0004027804e1b6c0254027823600a4016846300aa156c0288fb3098200045a0802725b2067c8da8a7d245e0cdc00381ab004237e415a40558d62012eb798000805b00b46af804b0236009c23197592e9243447cc9581013e005c08c805503a23fac369842d1f6641e44ef404bae92434436d8f9109ca027c02a402d8d623fb2014d0d1005a5d2433d805b08d2005c2af96e903a2154cba986b1005100b60008a810236132c0304025804a00b200ec04b000200741d483fc803b000400b801d02a2019405680432392120c037807100ce268a038c01d0746089c07a814280df13940e880af0dba48841f0849b0612060c0788d9680cf019400b91210a0e057a032c01d023626a200ec01d0097012c032401d80ce00744cf806f132e26a400081590e76269c08f813f2382266a037c01d09ca37540c2800080cf19048a890d126ca58f44bf8017132e0e8c1f7817704c60bf41bd87b710961c0a010c02104e2389c2808f5e80c7077c0004047803a0004048804680c3036459a402d805a01a202fc0cb017e022a02cc6b10156005a02ac179002d00de0008f37006e034c79e856f1e7500de0008053006d01460b0841b21a2005a004c6550011012e02581bf009f0034000404b922e0002021c3a1073a005a01ecbc1177d00e605681510742042400580fd029e161a01bc1bd0001005e00b80008063156c2aa802381363fda00bc00d00ca005c068817507225bd4011801d133e004c4ef4023804605ec4bf4023932e0a9c1588f950f6e212c3d78153132e269cb3689a8802f0014006816f02e9000e1d880018006000402f90d1002e0ef40728968802f005c000804b000500862028abd25aa09c200bc12b0001000e0008003004200f2001c0030046005a001c96913fe00dc000814d00462ae43d78847101e2114001879f0fc20c8401c925100620d2445b882480730bfc50840318002053432d82150d7a15b49288031069207fc03880a323be13d42e783e900c23a4c3b78e090e02165201bc001029a008c55c87af108a1e7c00280030d7a283c51582ff063e0d2445b80510301008e000800300c60d741cd807500e2002c10b84f48007000400e8a23004600040a6800312d2190438188490eda27fc50b83990d9e58a41d1806e804725a4000814d011e005c3d789ff108a28440e68023142d005e4b4808f03d9000600090d1002e286401b89691572010c4ff915b007242a41d18a110e4227ca021d0d1013a04ec07480d522b6173c1d186c50e0e20fc7e58043083a2512021c133145248f44fd4037943200040b08641243a434400b8037217e009c50a896915721c2c00288470772201418a86fe80630e642f140018002288a00bc031002e05440008059145609d44fe810f14ce101c02188450fee013c1a486e70b9e01aa027c0010062016451580170d6e0e6c0a880c90292035a021d1cd016d00c68da8017016205840a88a19143a2884021804f142e00c415c8a151066038c39591531425013e00b80e88087173c2e9807d011a0732018c161144202c40a8845b1426071c0864017802e00c4021804f00aa049a027c043002e288450c804f142a4c74424872d014e285a027d7130061010e0188017143219d401cca2100aa1482018c021002f000400b841b1445005e00080371445000650c870d0002074400b83690062190432d931d11ee211c424880f100a1cb4010804f142e0d743598073142a47047c88a1d00f21b3444a8405008616dcb3592ac80632864000801701b60da40568067142e0734367856309be1914018871306d600e206dc3690e1a036c0e691cd01c211a48e080f1143a010c28340e1907e3e1c3868a1502265b6407a804281b70da4033c70d126e04c408185cf080e28840218831226100c60e68645213a31bc03389f2802f284400081d11432))) (q (ReplayFast.packedGroup 5 0x1c0b4800d03a2000c05a800900be1b7c3d04009800604342af40078012001c0059331001a0744026400b80c6002600390172726000401d81ba800f00044fa8053003e4e4c0e183bd2651001609086fe8007011c0008009000600441e3800b049e43447d980c1077a1c7c313808726ca50dc8da8007002e07441888117008204940108b4104da2d4a001c0050006002a002c009010e00140058013001643441cb8b21001642a40074013ae920002007c009001643447d983970295002e0088001022e001c007800d0086002c1e081c3004a083419980c70046004c06682208027010c00880070012003c0058001001a004c08b8053010a0f0401283330b2e00f401b402583860a6c9608097023a0882005c02500860024008800100a6021408b80071f660034034833f03620eb4109824b0a16002c9ac40258002003c1f8800c80271174000400f800200440d481a700123ecc0128027000e014c0058e291ee6004c7b6400b801e1304005844b00950096000801103560092013c043004d002e010800a804f000400881ab001a006e0ed80a0802300440048fb3003600b40138e4a802300040048fb30022277a009c50117822d5a008d4310022002404182988023006ca188009004e060c0088e8b1bf602f40cd82d10026001200dc0091f5e3eca005c4b116810026021800900160d7402740098002051c004801b000e06ac08094c10061002600480008037051c03440098012014c0eb81db028e021402840098012157c0b24009800200cc0cf8033001a01fc0b280090a9e001436b851908e6016420b809308c602ec00d835f050500ce03f8183001a05942a78463000a00cc86a8035008a02ec1af9575061d01160048092806b118c03f81650a9e00340c1803321aa00d2019c0a5031900ae019802a808301ac00780eb26e2079c2808144805b041c4ef4029801604b48bf40278012157a00ac04300150026013801d000200340088009242a067a004c0270002004400e800d002a1124014802d07ba002408a8449006b09f4005402da83a0162004c449003a003403b827d01e605fc2a7810708c600b401a80ef040e0d0c1498008806b0074006844903a21e643768329270e00d4022907f010201040ab404583a204e42de887d050a08b201ac1b701d900a6224810700225a4c2a08dd504fa511c6dc80df019e00a200ac107004e0004008801d001a00540528035090a011403f80598a9e07da01ac01d020e009c14c8015820e009c0008011003a003400a80f3006a1214226835f0116059c02c83e5003a003403b80d30e9603b40db806d127e35d470693d11b95016635c86b109d6) (q (ReplayFast.packedGroup 3 0x6ac00b801b0112001c0d48053016607147d980030a160314024802116ae2ccc5a08eed16b1001e0018007009e002401c8063000d0026003800302820002003c00b000602b40048043026e013c00380fb0c62155a003c0030016001c92980010a1600341f984eb018a1daa006c003000e002c000811b00a6010c01f8cb5015a002409b80b9001a18ec05786df005600ba006c6310215002e003804300fd002600186330215001e023800100060034003832f066600241e5817c80130034003835d005a3eca003c007001a239c02a8014800f041c00a800d11ce000c002805303b6045c082815106220ef401b85e9007a) (ReplayFast.packedGroup 2 0x1d000a000c00083a90031001602180470006001400b81551f66054401489de800b000400381a9000600140738095002e06ac0a880dd00864724a8392530456031402b40058006005c029803f000a077c004400586ba0012004c0030236010c0298085000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36105 : (runProg 6 (evenMask 217) (s36105,get4 s36105 0) p36105).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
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
  intro h15 h27 h42 h46 h62 h64 h78 h86 h91 h96 h104 h106 h109 h111 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s36105 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3775,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z873,(R Z4938 u15 15),Z873,Z873⟩,⟨(R Z1763 u106 106),Z5843,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2705,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u68 Z169 68),(R Z4047 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1107 86),(R (R Z5215 u27 27) u91 91),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1957,Z6350,Z1957,Z1957⟩,⟨Z2857,(R (R Z7467 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4368 u27 27) u91 91),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u57 Z1253 57),Z5385,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2196,Z6740,Z2196,Z2196⟩,⟨(R Z3104 u128 128),(R (R (R Z7731 u64 64) u111 111) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z639,(R Z4775 u78 78),Z639,Z639⟩,⟨Z1479,Z5528,Z1479,Z1479⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z6980,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3495,(R (R (R Z7852 u64 64) u111 111) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3828,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z938 u27 27),(R (R (R Z4963 u15 15) u27 27) u91 91),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1802,Z5978,Z1802,Z1802⟩,⟨(R u53 Z2732 53),(R (R Z7256 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4234,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1126 86),Z5254,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1995,Z6450,Z1995,Z1995⟩,⟨(R u57 Z2927 57),(R (R Z7511 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u42 Z453 42),Z4517,(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R Z1313 u58 58),(R (R Z5420 u27 27) u91 91),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R Z2240 u111 111),(R Z6787 u104 104),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7759 u46 46),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R Z675 u46 46),(R (R (R Z4807 u27 27) u78 78) u91 91),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5572,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2600,(R (R (R Z7026 u64 64) u104 104) u128 128),Z2600,Z2600⟩,Z3569⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3874,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R Z5008 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1836 4),Z6118,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R Z7361 u64 64) u128 128),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R Z302 u15 15),Z4303,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1162,Z5309,Z1162,Z1162⟩,⟨Z2038,(R (R Z6598 u64 64) u128 128),Z2038,Z2038⟩,⟨(R u121 Z2981 121),(R (R Z7604 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4651,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1337,(R (R Z5455 u27 27) u91 91),Z1337,Z1337⟩,⟨Z2287,(R (R Z6855 u64 64) u128 128),Z2287,Z2287⟩,⟨Z3376,(R Z7797 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R Z756 u111 111),(R Z4844 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u96 Z1638 96),Z5694,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2647,Z7073,Z2647,Z2647⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z3988 u78 78),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1023,(R Z5050 u15 15),Z1023,Z1023⟩,⟨(R u117 Z1903 117),(R Z6222 u111 111),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2817 53),(R (R Z7422 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4335 u27 27) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z5336,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z6685 u64 64) u128 128),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z3052,(R (R (R Z7677 u64 64) u104 104) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z574 68),Z4725,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1436,(R (R Z5491 u27 27) u91 91),Z1436,Z1436⟩,⟨Z2406,Z6899,Z2406,Z2406⟩,⟨Z3430,(R (R Z7827 u46 46) u111 111),Z3430,Z3430⟩⟩,⟨⟨(R u96 Z803 96),(R Z4889 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u65 Z1694 65),Z5738,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2680,(R (R Z7127 u64 64) u128 128),Z2680,Z2680⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3782,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z890 u22 22),(R Z4946 u15 15),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1773,Z5849,Z1773,Z1773⟩,⟨Z2710,Z7191,Z2710,Z2710⟩⟩,⟨⟨(R u68 Z173 68),(R (R (R Z4062 u15 15) u27 27) u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1114 86),(R (R Z5219 u27 27) u91 91),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z1971 u104 104),Z6370,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2881 u64 64),(R (R Z7476 u104 104) u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4397,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),Z5399,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2213,(R Z6745 u111 111),Z2213,Z2213⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R (R Z7740 u64 64) u128 128),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨(R u109 Z645 109),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1496 u125 125),Z5535,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2506 u104 104) u128 128),(R (R Z6991 u64 64) u128 128),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3837,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z956,(R Z4976 u15 15),Z956,Z956⟩,⟨Z1813,Z6010,Z1813,Z1813⟩,⟨(R u117 Z2738 117),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z225,(R (R Z4253 u27 27) u91 91),Z225,Z225⟩,⟨Z1130,Z5263,Z1130,Z1130⟩,⟨Z2003,Z6494,Z2003,Z2003⟩,⟨(R u121 Z2932 121),(R (R Z7530 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4541,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1319,(R (R Z5426 u27 27) u91 91),Z1319,Z1319⟩,⟨(R u42 Z2245 42),(R Z6802 u46 46),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3325,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z733,(R (R (R Z4812 u27 27) u78 78) u91 91),Z733,Z733⟩,⟨(R u96 Z1582 96),Z5581,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2607,(R (R (R Z7035 u64 64) u111 111) u128 128),Z2607,Z2607⟩,Z3583⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3878,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),(R Z5023 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1853 68),(R Z6146 u104 104),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z7386 u104 104),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨Z315,Z4312,Z315,Z315⟩,⟨Z1176,(R (R Z5318 u27 27) u91 91),Z1176,Z1176⟩,⟨Z2042,(R Z6630 u104 104),Z2042,Z2042⟩,⟨(R u57 Z3001 57),(R (R (R Z7631 u64 64) u111 111) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z545 u91 91),Z4670,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1394,(R (R Z5460 u27 27) u91 91),Z1394,Z1394⟩,⟨(R Z2292 u106 106),(R (R Z6862 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3386,(R (R Z7805 u104 104) u111 111),Z3386,Z3386⟩⟩,⟨⟨Z773,(R Z4852 u78 78),Z773,Z773⟩,⟨(R u96 Z1646 96),Z5702,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2661,(R Z7079 u111 111),Z2661,Z2661⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z3992 u27 27) u78 78) u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1044 u22 22),(R (R Z5193 u27 27) u91 91),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6254,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2821 53),(R (R Z7433 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4345 u27 27) u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1216 96),Z5356,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2125 121),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3075 u58 58) u64 64),(R (R (R Z7686 u64 64) u111 111) u128 128),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R (R Z4736 u15 15) u27 27) u78 78) u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1447,(R (R Z5496 u27 27) u91 91),Z1447,Z1447⟩,⟨(R (R Z2423 u15 15) u45 45),(R (R Z6916 u64 64) u128 128),(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨Z3446,(R (R Z7834 u104 104) u111 111),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z814 1),(R Z4894 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z5798,Z1712,Z1712⟩,⟨Z2690,(R Z7134 u111 111),Z2690,Z2690⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3795,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z899,(R (R (R Z4952 u15 15) u27 27) u91 91),Z899,Z899⟩,⟨Z1789,Z5859,Z1789,Z1789⟩,⟨Z2716,(R (R Z7226 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R u1 Z181 1),(R Z4080 u15 15),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u86 Z1118 86),Z5228,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z1976 u104 104),Z6402,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2908 u104 104),(R (R Z7483 u46 46) u111 111),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u65 Z422 65),Z4418,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,Z5407,Z1288,Z1288⟩,⟨Z2224,Z6767,Z2224,Z2224⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7747 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z655,(R Z4795 u78 78),Z655,Z655⟩,⟨Z1500,Z5541,Z1500,Z1500⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7000 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z968 u91 91),(R Z4996 u15 15),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1818,Z6054,Z1818,Z1818⟩,⟨(R u117 Z2744 117),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z249 u22 22),Z4269,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1140,Z5281,Z1140,Z1140⟩,⟨(R (R Z2025 u104 104) u111 111),Z6526,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u121 Z2937 121),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z493,Z4604,Z493,Z493⟩,⟨Z1327,(R (R Z5443 u27 27) u91 91),Z1327,Z1327⟩,⟨(R u42 Z2258 42),(R Z6823 u104 104),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3351,(R Z7772 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z739,(R Z4819 u78 78),Z739,Z739⟩,⟨(R u96 Z1589 96),Z5658,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2611,(R (R Z7052 u64 64) u128 128),Z2611,Z2611⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3882,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),(R Z5028 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),(R (R Z6165 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2785 117),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z323,(R (R Z4316 u27 27) u91 91),Z323,Z323⟩,⟨Z1180,(R (R Z5323 u27 27) u91 91),Z1180,Z1180⟩,⟨Z2047,(R (R Z6650 u64 64) u128 128),Z2047,Z2047⟩,⟨(R u57 Z3013 57),(R Z7649 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4682,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R Z5475 u27 27) u91 91),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R u109 Z2330 109),(R (R Z6878 u46 46) u111 111),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3415,(R (R Z7811 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4856 u78 78),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5719,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2667,(R Z7091 u46 46),Z2667,Z2667⟩,Z3680⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4004 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5203,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1924,Z6286,Z1924,Z1924⟩,⟨(R u117 Z2835 117),Z7444,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4350 u27 27) u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u86 Z1221 86),Z5364,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u42 Z2151 42),(R Z6725 u104 104),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3092,(R (R Z7704 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4742 u15 15) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1458,(R (R Z5502 u27 27) u91 91),Z1458,Z1458⟩,⟨Z2461,(R Z6940 u104 104),Z2461,Z2461⟩,⟨Z3469,(R (R (R (R Z7839 u46 46) u64 64) u104 104) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z840 65),(R Z4902 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,Z5806,Z1735,Z1735⟩,⟨Z2695,(R (R Z7144 u64 64) u128 128),Z2695,Z2695⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3806,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z908 86),(R (R (R Z4959 u15 15) u27 27) u91 91),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1794,Z5958,Z1794,Z1794⟩,⟨(R u53 Z2722 53),Z7250,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4109 u15 15),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1122 86),Z5247,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1982,(R Z6426 u104 104),Z1982,Z1982⟩,⟨(R u57 Z2920 57),(R (R Z7500 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4492,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1300,Z5412,Z1300,Z1300⟩,⟨(R Z2236 u111 111),(R (R Z6778 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R Z7753 u64 64) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z663,(R (R (R Z4801 u27 27) u78 78) u91 91),Z663,Z663⟩,⟨(R u62 Z1519 62),Z5556,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2576,(R Z7010 u104 104),Z2576,Z2576⟩,Z3547⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3862,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R Z5003 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1828 4),(R (R Z6098 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),(R (R Z7306 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u86 Z264 86),Z4289,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1156,Z5297,Z1156,Z1156⟩,⟨(R Z2029 u111 111),Z6550,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2944 121),(R (R Z7577 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4618,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1331,(R (R Z5449 u27 27) u91 91),Z1331,Z1331⟩,⟨Z2275,Z6839,Z2275,Z2275⟩,⟨Z3357,(R Z7787 u46 46),Z3357,Z3357⟩⟩,⟨⟨Z748,(R Z4838 u78 78),Z748,Z748⟩,⟨(R u96 Z1633 96),Z5677,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2635,(R Z7064 u46 46),Z2635,Z2635⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3895 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1013 68),(R Z5043 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1881 53),Z6190,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2807 53),Z7412,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z330,(R (R Z4326 u27 27) u91 91),Z330,Z330⟩,⟨(R (R Z1203 u22 22) u32 32),Z5329,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2055,(R Z6666 u104 104),Z2055,Z2055⟩,⟨(R u121 Z3036 121),(R (R Z7666 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4694,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1431 96),(R (R Z5480 u27 27) u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z6883 u64 64) u128 128),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3424,(R (R Z7817 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨Z791,(R Z4873 u78 78),Z791,Z791⟩,⟨Z1659,Z5732,Z1659,Z1659⟩,⟨Z2673,Z7108,Z2673,Z2673⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4034 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R (R Z5208 u27 27) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1945 u46 46),Z6321,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2845 117),Z7451,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4359 u27 27) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1226 96),Z5369,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z6733,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨(R Z3100 u128 128),(R Z7724 u111 111),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4747 u15 15) u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1472 u61 61),Z5521,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6958 u64 64) u128 128),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3475,(R (R (R Z7847 u64 64) u111 111) u128 128),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z851 65),(R Z4932 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1750,Z5815,Z1750,Z1750⟩,⟨Z2700,(R (R Z7160 u104 104) u111 111),Z2700,Z2700⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z885 u22 22),(R Z4940 u15 15),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1764 u106 106),Z5844,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2706,(R (R (R Z7171 u64 64) u111 111) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u68 Z170 68),(R Z4054 u15 15),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1108 86),(R (R Z5216 u27 27) u91 91),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1959,Z6354,Z1959,Z1959⟩,⟨Z2859,(R Z7468 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z387,Z4373,Z387,Z387⟩,⟨(R u57 Z1254 57),Z5386,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2198,Z6741,Z2198,Z2198⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z7732 u64 64) u128 128),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u109 Z640 109),(R Z4777 u78 78),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1481,Z5529,Z1481,Z1481⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z6981 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z940,(R (R (R Z4965 u15 15) u27 27) u91 91),Z940,Z940⟩,⟨Z1803,Z5986,Z1803,Z1803⟩,⟨(R u53 Z2735 53),(R (R Z7264 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4241,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1127 86),Z5255,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1998,(R Z6470 u104 104),Z1998,Z1998⟩,⟨(R u57 Z2928 57),Z7513,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u42 Z459 42),Z4519,(R u42 Z459 42),(R u42 Z459 42)⟩,⟨Z1315,(R (R Z5422 u27 27) u91 91),Z1315,Z1315⟩,⟨(R Z2241 u111 111),(R Z6789 u46 46),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3317,(R Z7760 u111 111),Z3317,Z3317⟩⟩,⟨⟨(R Z676 u46 46),(R (R (R Z4808 u27 27) u78 78) u91 91),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1553,Z5573,Z1553,Z1553⟩,⟨Z2602,(R Z7028 u111 111),Z2602,Z2602⟩,Z3570⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3875,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R Z5009 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1837 4),Z6126,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2756 53),(R (R Z7369 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z303 u15 15),Z4309,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1163,(R (R Z5313 u27 27) u91 91),Z1163,Z1163⟩,⟨Z2039,(R Z6606 u104 104),Z2039,Z2039⟩,⟨(R (R Z2998 u106 106) u126 126),(R (R (R Z7622 u64 64) u104 104) u128 128),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨Z541,Z4652,Z541,Z541⟩,⟨Z1338,(R (R Z5457 u27 27) u91 91),Z1338,Z1338⟩,⟨(R Z2289 u106 106),(R Z6857 u104 104),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3382,(R Z7800 u111 111),Z3382,Z3382⟩⟩,⟨⟨(R Z757 u111 111),(R Z4845 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u96 Z1640 96),Z5695,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2649,Z7075,Z2649,Z2649⟩,Z3639⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z3989 u27 27) u78 78) u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),(R Z5051 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z6230 u64 64) u128 128),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2818 53),Z7424,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4336 u27 27) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u86 Z1212 86),Z5337,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R (R Z6686 u64 64) u128 128),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z3072,(R Z7679 u111 111),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z577 68),Z4726,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1438 96),(R (R Z5493 u27 27) u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2407,(R (R Z6900 u64 64) u128 128),Z2407,Z2407⟩,⟨Z3441,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3441,Z3441⟩⟩,⟨⟨(R u96 Z804 96),(R Z4890 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u65 Z1698 65),Z5746,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2681,Z7128,Z2681,Z2681⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3784,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z891 86),(R Z4948 u15 15),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1782,Z5851,Z1782,Z1782⟩,⟨Z2713,(R Z7198 u46 46),Z2713,Z2713⟩⟩,⟨⟨(R u68 Z174 68),(R (R (R Z4063 u15 15) u27 27) u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1115 86),(R (R Z5221 u27 27) u91 91),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z1972 u104 104),(R Z6378 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2883 u64 64),(R (R (R Z7478 u64 64) u104 104) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4398,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),Z5403,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2217,(R (R Z6747 u64 64) u128 128),Z2217,Z2217⟩,⟨(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R Z7742 u104 104),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4790 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1497 u125 125),Z5536,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6995 u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3840,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z964 u91 91),(R Z4978 u15 15),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1814,(R Z6018 u111 111),Z1814,Z1814⟩,⟨(R u117 Z2740 117),(R Z7284 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z228,(R (R Z4254 u27 27) u91 91),Z228,Z228⟩,⟨Z1134,Z5265,Z1134,Z1134⟩,⟨Z2016,Z6506,Z2016,Z2016⟩,⟨(R u121 Z2933 121),(R (R Z7551 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4550,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1322,(R (R Z5427 u27 27) u91 91),Z1322,Z1322⟩,⟨Z2248,(R Z6814 u46 46),Z2248,Z2248⟩,⟨Z3331,(R Z7766 u111 111),Z3331,Z3331⟩⟩,⟨⟨Z734,(R Z4814 u78 78),Z734,Z734⟩,⟨(R u96 Z1583 96),Z5583,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2608,(R (R Z7036 u64 64) u128 128),Z2608,Z2608⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3879,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),(R Z5024 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1854 68),Z6150,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2780 117),(R (R (R Z7387 u64 64) u104 104) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z316,(R (R Z4313 u27 27) u91 91),Z316,Z316⟩,⟨Z1177,(R (R Z5320 u27 27) u91 91),Z1177,Z1177⟩,⟨Z2044,Z6634,Z2044,Z2044⟩,⟨(R u57 Z3002 57),(R (R Z7632 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z546,Z4674,Z546,Z546⟩,⟨Z1409,(R (R Z5461 u27 27) u91 91),Z1409,Z1409⟩,⟨Z2293,(R Z6865 u46 46),Z2293,Z2293⟩,⟨Z3388,(R Z7806 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4853 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1649 96),Z5704,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2663,(R (R Z7081 u64 64) u128 128),Z2663,Z2663⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3993 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5194,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u117 Z1913 117),Z6266,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2822 53),(R Z7440 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4346 u27 27) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1217 96),Z5359,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z6710 u64 64) u128 128),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R Z3078 u58 58) u64 64),(R (R Z7687 u64 64) u128 128),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4737 u15 15) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1448,(R (R Z5498 u27 27) u91 91),Z1448,Z1448⟩,⟨(R Z2426 u15 15),Z6930,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3454,(R Z7835 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z817 1),(R Z4895 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u42 Z1723 42),Z5799,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2691,Z7135,Z2691,Z2691⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3800,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u86 Z901 86),(R (R (R Z4954 u15 15) u27 27) u91 91),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1790,Z5861,Z1790,Z1790⟩,⟨Z2717,(R (R Z7237 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u1 Z182 1),(R Z4085 u15 15),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u86 Z1119 86),Z5229,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1977,Z6406,Z1977,Z1977⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R (R Z7485 u46 46) u64 64) u128 128),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4471,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1291,Z5408,Z1291,Z1291⟩,⟨Z2225,Z6769,Z2225,Z2225⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7748 u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z657,(R Z4796 u78 78),Z657,Z657⟩,⟨Z1506,Z5552,Z1506,Z1506⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7007,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z969 u91 91),(R Z4997 u15 15),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1822 4),(R Z6078 u104 104),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),(R (R Z7292 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z250,Z4271,Z250,Z250⟩,⟨Z1143,Z5282,Z1143,Z1143⟩,⟨(R Z2026 u104 104),(R (R Z6530 u64 64) u128 128),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 Z2938 121),(R (R Z7566 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4606,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1328,(R (R Z5445 u27 27) u91 91),Z1328,Z1328⟩,⟨Z2267,(R Z6825 u46 46),Z2267,Z2267⟩,⟨Z3352,(R (R Z7775 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z742,(R Z4820 u78 78),Z742,Z742⟩,⟨Z1595,Z5659,Z1595,Z1595⟩,⟨Z2613,Z7053,Z2613,Z2613⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3883,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5038 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1871,(R (R Z6166 u64 64) u128 128),Z1871,Z1871⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R (R Z7396 u64 64) u111 111) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z327,(R (R Z4321 u27 27) u91 91),Z327,Z327⟩,⟨Z1181,(R (R Z5324 u27 27) u91 91),Z1181,Z1181⟩,⟨Z2050,(R Z6654 u104 104),Z2050,Z2050⟩,⟨(R u121 Z3026 121),(R (R Z7651 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4683,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1418 u27 27),(R (R Z5476 u27 27) u91 91),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z6879 u46 46),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3417,(R (R Z7812 u46 46) u111 111),Z3417,Z3417⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4869 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5720,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2668,(R (R Z7094 u64 64) u128 128),Z2668,Z2668⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4023 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1062 117),Z5204,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1925,(R (R Z6290 u64 64) u128 128),Z1925,Z1925⟩,⟨(R u117 Z2836 117),(R Z7447 u104 104),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4354 u27 27) u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z5366,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R Z6727 u46 46),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨Z3094,(R (R Z7711 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4744 u15 15) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1469 u61 61),(R (R Z5503 u27 27) u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2463,(R Z6942 u46 46),Z2463,Z2463⟩,⟨Z3470,(R (R (R (R Z7841 u64 64) u104 104) u111 111) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4922 u15 15) u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1739,Z5810,Z1739,Z1739⟩,⟨Z2697,(R (R Z7151 u64 64) u128 128),Z2697,Z2697⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z914,(R (R (R Z4960 u15 15) u27 27) u91 91),Z914,Z914⟩,⟨Z1796,Z5966,Z1796,Z1796⟩,⟨(R u53 Z2725 53),(R Z7251 u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4119 u15 15),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u86 Z1123 86),Z5249,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1984,Z6430,Z1984,Z1984⟩,⟨(R u57 Z2921 57),Z7501,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4498,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1302,Z5414,Z1302,Z1302⟩,⟨(R Z2237 u111 111),Z6781,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7754 u104 104),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z664,(R (R (R Z4802 u27 27) u78 78) u91 91),Z664,Z664⟩,⟨(R u96 Z1527 96),Z5566,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2581 u58 58),(R Z7013 u111 111),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3548⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3866,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R Z5005 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1831 4),Z6106,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7319 u64 64) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u86 Z270 86),Z4290,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1158,Z5302,Z1158,Z1158⟩,⟨Z2032,Z6562,Z2032,Z2032⟩,⟨(R (R u121 Z2945 121) u125 125),Z7586,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z523,Z4619,Z523,Z523⟩,⟨Z1334,(R (R Z5450 u27 27) u91 91),Z1334,Z1334⟩,⟨Z2276,(R Z6844 u46 46),Z2276,Z2276⟩,⟨Z3359,(R (R Z7790 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R Z753 u111 111),(R Z4840 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u96 Z1634 96),Z5687,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2639,(R (R Z7067 u64 64) u128 128),Z2639,Z2639⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3963,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z1015 68),(R Z5044 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1883 53),Z6206,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2808 53),Z7416,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z332,(R (R Z4328 u27 27) u91 91),Z332,Z332⟩,⟨(R Z1207 u32 32),Z5331,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2056,(R (R (R Z6670 u64 64) u104 104) u128 128),Z2056,Z2056⟩,⟨(R u121 Z3037 121),Z7671,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4698,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1432 96),(R (R Z5488 u27 27) u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),Z6886,(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨Z3425,(R (R (R Z7822 u64 64) u104 104) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u96 Z792 96),(R Z4883 u78 78),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u1 Z1663 1),Z5734,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2675,(R Z7114 u46 46),Z2675,Z2675⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4037 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1103 86),(R (R Z5210 u27 27) u91 91),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z1948 u46 46),(R Z6337 u111 111),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2846 117),(R (R Z7452 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4365 u27 27) u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1228 96),Z5370,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2189,Z6734,Z2189,Z2189⟩,⟨(R Z3101 u128 128),(R (R Z7726 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R (R Z4748 u15 15) u78 78),(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨(R Z1473 u61 61),Z5523,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6969,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3488,(R (R Z7848 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z854 65),(R Z4934 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1760 u106 106),Z5838,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2701,(R (R (R Z7162 u64 64) u104 104) u128 128),Z2701,Z2701⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3778,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z887 u22 22),(R Z4941 u15 15),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1765,Z5846,Z1765,Z1765⟩,⟨Z2707,(R (R Z7172 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u68 Z171 68),(R Z4055 u15 15),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1110 86),(R (R Z5217 u27 27) u91 91),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1968,Z6358,Z1968,Z1968⟩,⟨Z2878,(R Z7471 u111 111),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z389 1),Z4374,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),Z5387,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,(R Z6742 u104 104),Z2207,Z2207⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z7734,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4778 u78 78),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1487,Z5531,Z1487,Z1487⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),(R Z6986 u104 104),(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z941 u27 27),(R Z4968 u15 15),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1805,Z5990,Z1805,Z1805⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7271 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z218 65),Z4242,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u86 Z1128 86),Z5261,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2000,Z6486,Z2000,Z2000⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z7520,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨Z461,Z4531,Z461,Z461⟩,⟨Z1316,(R (R Z5424 u27 27) u91 91),Z1316,Z1316⟩,⟨Z2242,(R Z6790 u111 111),Z2242,Z2242⟩,⟨Z3319,(R (R Z7762 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4809 u27 27) u78 78) u91 91),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1568,Z5574,Z1568,Z1568⟩,⟨Z2605,(R (R Z7030 u64 64) u128 128),Z2605,Z2605⟩,Z3581⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3876,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),(R Z5011 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),Z6130,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z7380 u111 111),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R Z306 u15 15),Z4310,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1165,(R (R Z5315 u27 27) u91 91),Z1165,Z1165⟩,⟨Z2040,Z6622,Z2040,Z2040⟩,⟨Z2999,(R (R Z7626 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z543 u91 91),Z4660,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1339,(R (R Z5458 u27 27) u91 91),Z1339,Z1339⟩,⟨(R Z2290 u106 106),(R Z6859 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3384,(R (R Z7802 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z758,(R Z4846 u78 78),Z758,Z758⟩,⟨(R u96 Z1643 96),Z5699,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2659,(R Z7076 u104 104),Z2659,Z2659⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z3990 u27 27) u78 78) u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1041 53),(R Z5053 u15 15),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1907 117),Z6234,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2819 53),(R Z7428 u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4342 u27 27) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1213 96),Z5339,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R Z7681 u64 64) u128 128),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4734 u15 15) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1439 96),(R (R Z5494 u27 27) u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2409,Z6904,Z2409,Z2409⟩,⟨Z3443,(R (R (R Z7831 u64 64) u111 111) u128 128),Z3443,Z3443⟩⟩,⟨⟨(R Z806 u78 78),(R Z4891 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u65 Z1700 65),Z5749,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2684,(R Z7131 u104 104),Z2684,Z2684⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3787,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u86 Z895 86),(R Z4949 u15 15),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1787,Z5854,Z1787,Z1787⟩,⟨Z2714,(R (R Z7201 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4064 u15 15) u27 27) u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1116 86),Z5224,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R Z1973 u104 104),Z6394,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2906 u104 104) u128 128),(R Z7480 u111 111),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4406,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),Z5404,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,(R (R Z6763 u64 64) u128 128),Z2219,Z2219⟩,⟨Z3211,(R Z7744 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z653,(R Z4792 u78 78),Z653,Z653⟩,⟨(R Z1498 u125 125),Z5538,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6998 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3841,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z966,(R Z4991 u15 15),Z966,Z966⟩,⟨Z1815,Z6022,Z1815,Z1815⟩,⟨(R u117 Z2741 117),(R (R Z7286 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z237,Z4258,Z237,Z237⟩,⟨Z1135,Z5267,Z1135,Z1135⟩,⟨Z2022,(R Z6510 u104 104),Z2022,Z2022⟩,⟨(R u121 Z2934 121),(R (R (R Z7556 u64 64) u104 104) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4552,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1325,(R (R Z5428 u27 27) u91 91),Z1325,Z1325⟩,⟨(R u42 Z2254 42),(R (R Z6817 u64 64) u128 128),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3337,(R (R (R Z7767 u64 64) u111 111) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z736,(R Z4815 u78 78),Z736,Z736⟩,⟨(R u96 Z1587 96),Z5585,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2609,Z7038,Z2609,Z2609⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3880,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5025 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),(R Z6158 u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2782 117),(R (R Z7391 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z321,(R (R Z4314 u27 27) u91 91),Z321,Z321⟩,⟨Z1178,(R (R Z5321 u27 27) u91 91),Z1178,Z1178⟩,⟨Z2045,(R Z6642 u111 111),Z2045,Z2045⟩,⟨(R u57 Z3010 57),Z7641,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4678,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1410,(R (R Z5463 u27 27) u91 91),Z1410,Z1410⟩,⟨(R Z2294 u106 106),(R (R Z6868 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3390,(R (R (R Z7807 u64 64) u104 104) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R Z780 u15 15),(R Z4854 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u96 Z1653 96),Z5706,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2665,Z7086,Z2665,Z2665⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3995 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5197,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z6270 u104 104),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2833 117),Z7442,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4347 u27 27) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1218,Z5360,Z1218,Z1218⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6716,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3086,Z7688,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4739 u15 15) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1449,(R (R Z5499 u27 27) u91 91),Z1449,Z1449⟩,⟨Z2454,(R (R Z6931 u64 64) u128 128),Z2454,Z2454⟩,⟨Z3456,(R (R (R Z7836 u64 64) u104 104) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z819 1),(R Z4898 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u42 Z1726 42),Z5801,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2693,(R (R Z7136 u64 64) u128 128),Z2693,Z2693⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3801,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u86 Z903 86),(R (R (R Z4955 u15 15) u27 27) u91 91),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1792,Z5865,Z1792,Z1792⟩,⟨Z2718,(R (R Z7247 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R u1 Z186 1),(R Z4088 u15 15),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 Z1120 86),Z5231,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1978,Z6410,Z1978,Z1978⟩,⟨(R (R Z2910 u104 104) u128 128),(R (R (R Z7487 u64 64) u111 111) u128 128),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4488,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1296,Z5409,Z1296,Z1296⟩,⟨Z2230,Z6770,Z2230,Z2230⟩,⟨(R (R Z3235 u61 61) u64 64),Z7749,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z658,(R Z4798 u78 78),Z658,Z658⟩,⟨(R u62 Z1507 62),Z5553,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7008 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,(R Z4999 u15 15),Z970,Z970⟩,⟨(R u4 Z1825 4),Z6082,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),Z7297,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z251 u22 22),Z4277,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1146,Z5292,Z1146,Z1146⟩,⟨(R (R Z2027 u104 104) u111 111),Z6542,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u121 Z2942 121),Z7567,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4609,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1329,(R (R Z5447 u27 27) u91 91),Z1329,Z1329⟩,⟨Z2273,(R (R Z6828 u64 64) u128 128),Z2273,Z2273⟩,⟨Z3353,(R Z7779 u111 111),Z3353,Z3353⟩⟩,⟨⟨Z743,(R Z4822 u78 78),Z743,Z743⟩,⟨Z1599,Z5660,Z1599,Z1599⟩,⟨Z2623,Z7058,Z2623,Z2623⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3884,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5041 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1874 53),Z6174,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7397 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z328,(R (R Z4322 u27 27) u91 91),Z328,Z328⟩,⟨Z1182,(R (R Z5326 u27 27) u91 91),Z1182,Z1182⟩,⟨Z2052,(R (R Z6657 u46 46) u104 104),Z2052,Z2052⟩,⟨(R u121 Z3027 121),(R (R Z7659 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4690,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5477 u27 27) u91 91),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R Z6880 u46 46) u64 64) u128 128),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨Z3418,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R Z784 u32 32),(R Z4870 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5721,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2671,(R Z7103 u46 46),Z2671,Z2671⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4025 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1064 117),Z5205,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,Z6306,Z1931,Z1931⟩,⟨(R u117 Z2843 117),Z7448,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4355 u27 27) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z5367,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R Z6730 u64 64) u128 128),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨Z3098,(R (R Z7717 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z595,(R (R Z4745 u15 15) u78 78),Z595,Z595⟩,⟨(R Z1470 u61 61),(R (R Z5505 u27 27) u91 91),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2472,(R (R Z6945 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3471,(R (R (R Z7842 u64 64) u104 104) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z845 65),(R Z4926 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1741,Z5811,Z1741,Z1741⟩,⟨Z2698,(R Z7155 u111 111),Z2698,Z2698⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R (R (R Z4961 u15 15) u27 27) u91 91),Z917,Z917⟩,⟨Z1797,Z5970,Z1797,Z1797⟩,⟨(R u53 Z2726 53),Z7252,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4190,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u86 Z1124 86),Z5251,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1986,Z6442,Z1986,Z1986⟩,⟨(R u57 Z2922 57),(R Z7506 u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z436,Z4501,Z436,Z436⟩,⟨Z1305,Z5416,Z1305,Z1305⟩,⟨(R Z2238 u111 111),Z6783,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R Z7756 u104 104) u111 111),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z666,(R (R (R Z4804 u27 27) u78 78) u91 91),Z666,Z666⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5568,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R Z2582 u58 58),(R (R Z7015 u64 64) u128 128),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3868,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R Z5006 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),Z6110,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,(R (R Z7342 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R Z276 u78 78),Z4291,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1160,Z5303,Z1160,Z1160⟩,⟨Z2033,(R (R Z6566 u64 64) u128 128),Z2033,Z2033⟩,⟨(R u121 Z2974 121),(R (R Z7587 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z526,Z4620,Z526,Z526⟩,⟨Z1335,(R (R Z5451 u27 27) u91 91),Z1335,Z1335⟩,⟨Z2278,(R (R Z6847 u64 64) u128 128),Z2278,Z2278⟩,⟨Z3373,(R (R (R Z7795 u64 64) u111 111) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R Z754 u111 111),(R Z4842 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u96 Z1635 96),Z5692,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2645,Z7071,Z2645,Z2645⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z3975 u15 15) u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1016 68),(R Z5046 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1887 53),(R Z6210 u104 104),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2809 53),(R Z7419 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z333,(R (R Z4333 u27 27) u91 91),Z333,Z333⟩,⟨(R (R Z1208 u22 22) u32 32),Z5333,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2083,(R Z6678 u111 111),Z2083,Z2083⟩,⟨(R u121 Z3039 121),(R (R Z7672 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4708,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1433 96),(R (R Z5489 u27 27) u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u109 Z2376 109),(R Z6897 u46 46),(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3427,(R Z7824 u111 111),Z3427,Z3427⟩⟩,⟨⟨Z793,(R Z4885 u78 78),Z793,Z793⟩,⟨(R u65 Z1689 65),Z5735,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2677,(R (R Z7117 u64 64) u128 128),Z2677,Z2677⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4039 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1104 86),(R (R Z5211 u27 27) u91 91),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R Z1949 u46 46),(R Z6338 u111 111),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2847 117),(R Z7457 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4366 u27 27) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1235,Z5372,Z1235,Z1235⟩,⟨Z2191,Z6738,Z2191,Z2191⟩,⟨Z3102,(R (R Z7727 u46 46) u111 111),Z3102,Z3102⟩⟩,⟨⟨Z637,(R (R Z4750 u15 15) u78 78),Z637,Z637⟩,⟨Z1474,Z5525,Z1474,Z1474⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6970 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3489,(R (R (R (R Z7850 u46 46) u64 64) u111 111) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z859,(R Z4936 u15 15),Z859,Z859⟩,⟨Z1761,Z5839,Z1761,Z1761⟩,⟨Z2703,(R Z7164 u111 111),Z2703,Z2703⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3780,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z888,(R Z4945 u15 15),Z888,Z888⟩,⟨Z1771,Z5847,Z1771,Z1771⟩,⟨Z2709,(R (R Z7187 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u68 Z172 68),(R (R (R Z4061 u15 15) u27 27) u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1113 86),(R (R Z5218 u27 27) u91 91),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1970,Z6362,Z1970,Z1970⟩,⟨(R Z2880 u64 64),(R (R Z7473 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4396,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z5389,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2210,(R Z6744 u46 46),Z2210,Z2210⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R Z7738 u111 111),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4780 u78 78),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1495 u125 125),Z5533,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z6990,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,(R Z4970 u15 15),Z950,Z950⟩,⟨Z1808,(R Z6006 u104 104),Z1808,Z1808⟩,⟨(R u117 Z2737 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4250,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1129,Z5262,Z1129,Z1129⟩,⟨Z2001,(R (R Z6490 u64 64) u128 128),Z2001,Z2001⟩,⟨(R u121 Z2930 121),Z7522,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4539,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1317,(R (R Z5425 u27 27) u91 91),Z1317,Z1317⟩,⟨(R u42 Z2243 42),(R (R Z6792 u64 64) u128 128),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3321,(R (R Z7763 u46 46) u111 111),Z3321,Z3321⟩⟩,⟨⟨Z732,(R (R (R Z4810 u27 27) u78 78) u91 91),Z732,Z732⟩,⟨(R u96 Z1581 96),Z5576,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2606,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2606,Z2606⟩,Z3582⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3877,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),(R Z5022 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),Z6142,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2759 53),Z7381,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z311,Z4311,Z311,Z311⟩,⟨Z1174,(R (R Z5316 u27 27) u91 91),Z1174,Z1174⟩,⟨Z2041,(R (R Z6626 u64 64) u128 128),Z2041,Z2041⟩,⟨(R u57 Z3000 57),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4663,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1340,(R (R Z5459 u27 27) u91 91),Z1340,Z1340⟩,⟨(R Z2291 u106 106),Z6861,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3385,(R Z7803 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z771,(R Z4848 u78 78),Z771,Z771⟩,⟨(R u96 Z1644 96),Z5701,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2660,(R Z7078 u46 46),Z2660,Z2660⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z3991 u27 27) u78 78) u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1043 53),(R Z5055 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1909 117),Z6250,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2820 53),(R Z7430 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4344 u27 27) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1215,Z5352,Z1215,Z1215⟩,⟨(R u121 Z2123 121),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R (R Z7684 u46 46) u64 64) u128 128),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4735 u15 15) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1444 u91 91),(R (R Z5495 u27 27) u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2418,Z6910,Z2418,Z2418⟩,⟨Z3445,(R (R Z7832 u64 64) u128 128),Z3445,Z3445⟩⟩,⟨⟨Z811,(R Z4893 u78 78),Z811,Z811⟩,⟨Z1706,Z5751,Z1706,Z1706⟩,⟨Z2689,(R Z7133 u46 46),Z2689,Z2689⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z897 86),(R Z4951 u15 15),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1788,Z5856,Z1788,Z1788⟩,⟨Z2715,(R (R Z7214 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u1 Z180 1),(R Z4073 u15 15),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1117 86),Z5226,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R Z1974 u104 104),(R (R Z6398 u64 64) u128 128),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2907 u128 128),(R (R Z7482 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4409,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1282 u91 91),Z5405,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2223,Z6764,Z2223,Z2223⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7745 u111 111),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z654,(R Z4793 u78 78),Z654,Z654⟩,⟨(R Z1499 u125 125),Z5539,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6999,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u91 91),(R Z4995 u15 15),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1816,(R (R Z6026 u64 64) u128 128),Z1816,Z1816⟩,⟨(R u117 Z2742 117),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z243,Z4265,Z243,Z243⟩,⟨Z1137,Z5278,Z1137,Z1137⟩,⟨(R (R Z2024 u104 104) u111 111),Z6514,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u121 Z2936 121),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4599,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1326,(R (R Z5430 u27 27) u91 91),Z1326,Z1326⟩,⟨(R u42 Z2256 42),Z6821,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3341,(R (R Z7768 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z737,(R Z4817 u78 78),Z737,Z737⟩,⟨(R u96 Z1588 96),Z5657,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2610,Z7042,Z2610,Z2610⟩,Z3587⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3881,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5026 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),Z6162,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7392 u46 46) u111 111),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z322,(R (R Z4315 u27 27) u91 91),Z322,Z322⟩,⟨Z1179,(R (R Z5322 u27 27) u91 91),Z1179,Z1179⟩,⟨Z2046,Z6646,Z2046,Z2046⟩,⟨(R u57 Z3011 57),(R (R Z7642 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4681,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5474 u27 27) u91 91),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u109 Z2328 109),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3413,Z7810,Z3413,Z3413⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4855 u78 78),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5718,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2666,Z7087,Z2666,Z2666⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4001 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5199,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6274,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2834 117),(R (R Z7443 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4349 u27 27) u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z5362,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R u42 Z2138 42),Z6719,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3088,(R (R Z7696 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4740 u15 15) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1450,(R (R Z5500 u27 27) u91 91),Z1450,Z1450⟩,⟨Z2459,Z6934,Z2459,Z2459⟩,⟨Z3458,(R (R (R Z7837 u46 46) u104 104) u111 111),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z823 1),(R Z4900 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u42 Z1729 42),Z5802,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2694,(R Z7141 u46 46),Z2694,Z2694⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3805,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z905,(R (R (R Z4957 u15 15) u27 27) u91 91),Z905,Z905⟩,⟨Z1793,Z5867,Z1793,Z1793⟩,⟨(R u53 Z2721 53),Z7248,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4103 u15 15),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1121 86),Z5232,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1979,Z6422,Z1979,Z1979⟩,⟨(R (R Z2911 u104 104) u128 128),(R (R Z7488 u64 64) u128 128),(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4490,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1299,Z5411,Z1299,Z1299⟩,⟨Z2235,(R Z6775 u46 46),Z2235,Z2235⟩,⟨(R Z3237 u61 61),(R Z7751 u111 111),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z660,(R (R (R Z4799 u27 27) u78 78) u91 91),Z660,Z660⟩,⟨(R u62 Z1510 62),Z5555,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2560,Z7009,Z2560,Z2560⟩,Z3546⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3861,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R Z5001 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1827 4),Z6094,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),Z7298,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z254 u22 22),Z4285,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1151,Z5294,Z1151,Z1151⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6546 u104 104),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u121 Z2943 121),Z7576,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4611,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1330,(R (R Z5448 u27 27) u91 91),Z1330,Z1330⟩,⟨Z2274,(R (R Z6838 u64 64) u128 128),Z2274,Z2274⟩,⟨Z3355,(R (R (R Z7786 u64 64) u104 104) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z745,(R Z4825 u78 78),Z745,Z745⟩,⟨(R Z1605 u91 91),Z5662,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2634,Z7059,Z2634,Z2634⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3885,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1012 68),(R Z5042 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1877 53),Z6182,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2806,(R (R Z7410 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z329,(R (R Z4325 u27 27) u91 91),Z329,Z329⟩,⟨Z1192,Z5328,Z1192,Z1192⟩,⟨Z2053,(R (R Z6662 u104 104) u111 111),Z2053,Z2053⟩,⟨(R u121 Z3028 121),(R Z7661 u104 104),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4692,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1420 u32 32),(R (R Z5478 u27 27) u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R Z6882 u64 64) u111 111) u128 128),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3422,(R (R (R Z7816 u64 64) u111 111) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u96 Z790 96),(R Z4872 u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5722,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2672,(R (R Z7106 u64 64) u128 128),Z2672,Z2672⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4028 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),Z5207,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z6310,Z1937,Z1937⟩,⟨(R u117 Z2844 117),(R Z7449 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4358 u27 27) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u86 Z1224 86),Z5368,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z6732,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R Z3099 u128 128),(R (R (R Z7722 u64 64) u104 104) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z599,(R (R Z4746 u15 15) u78 78),Z599,Z599⟩,⟨(R Z1471 u61 61),(R (R Z5507 u27 27) u91 91),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6957,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3472,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z849 65),(R Z4928 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,Z5813,Z1744,Z1744⟩,⟨Z2699,(R (R Z7157 u64 64) u128 128),Z2699,Z2699⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,(R (R (R Z4962 u15 15) u27 27) u91 91),Z924,Z924⟩,⟨Z1799,Z5974,Z1799,Z1799⟩,⟨(R u53 Z2729 53),(R Z7254 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4194 u27 27) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1125 86),Z5252,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1988,(R (R Z6446 u64 64) u128 128),Z1988,Z1988⟩,⟨(R u57 Z2926 57),Z7510,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z440,Z4510,Z440,Z440⟩,⟨(R Z1311 u58 58),(R (R Z5419 u27 27) u91 91),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2239,Z6784,Z2239,Z2239⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z7758 u64 64) u104 104) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z669,(R (R (R Z4806 u27 27) u78 78) u91 91),Z669,Z669⟩,⟨(R u86 Z1531 86),Z5571,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R Z2585 u58 58),(R (R Z7021 u64 64) u128 128),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3873,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),(R Z5007 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),Z6114,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2754 53),(R (R Z7352 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z281,Z4298,Z281,Z281⟩,⟨Z1161,Z5306,Z1161,Z1161⟩,⟨Z2036,(R Z6578 u104 104),Z2036,Z2036⟩,⟨(R u121 Z2976 121),(R (R Z7596 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z532,Z4650,Z532,Z532⟩,⟨Z1336,(R (R Z5453 u27 27) u91 91),Z1336,Z1336⟩,⟨Z2285,(R Z6852 u46 46),Z2285,Z2285⟩,⟨Z3375,(R (R Z7796 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R Z755 u111 111),(R Z4843 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u96 Z1637 96),Z5693,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2646,Z7072,Z2646,Z2646⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z3985 u78 78),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1018,(R Z5048 u15 15),Z1018,Z1018⟩,⟨(R u117 Z1900 117),Z6214,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2810 53),Z7421,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z334,(R (R Z4334 u27 27) u91 91),Z334,Z334⟩,⟨(R u86 Z1209 86),Z5334,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6682,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R Z3050 u91 91),(R Z7676 u104 104),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u4 Z566 4),Z4718,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1435,(R (R Z5490 u27 27) u91 91),Z1435,Z1435⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z6898 u111 111),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨Z3428,(R (R Z7826 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R u96 Z794 96),(R Z4888 u78 78),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u65 Z1692 65),Z5737,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2679,Z7119,Z2679,Z2679⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4046 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1105 86),(R (R Z5213 u27 27) u91 91),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z1950 u46 46),(R (R Z6346 u64 64) u128 128),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2848 117),(R (R Z7460 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4367 u27 27) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1242 57),Z5383,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,Z6739,Z2194,Z2194⟩,⟨(R Z3103 u128 128),(R (R (R Z7729 u46 46) u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u109 Z638 109),(R (R (R Z4769 u27 27) u78 78) u91 91),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1476,Z5526,Z1476,Z1476⟩,⟨Z2493,(R Z6976 u104 104),Z2493,Z2493⟩,⟨Z3493,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨Z864,(R (R (R Z4937 u15 15) u27 27) u91 91),Z864,Z864⟩,⟨(R Z1762 u106 106),Z5842,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2704,(R (R Z7166 u64 64) u128 128),Z2704,Z2704⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36105 ok36105)
