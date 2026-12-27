import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s23151 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9297942734051098345516) (lf 286725) (lf 286725)) (node (lf 7583703081) (lf 1044959917650018318) (lf 7583703081) (lf 7583703081)) (node (lf 14564335777) (lf 8560036935707285307424) (lf 14564335777) (lf 14564335777)) (lf 3195179)) (node (node (lf 5301723147) (lf 9298140893534214635566) (lf 5301723147) (lf 5301723147)) (node (lf 4094042145) (lf 1044959920737026108) (lf 4094042145) (lf 4094042145)) (node (lf 109412288176133264657432618) (lf 7674728336952530599984) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375461)) (node (node (lf 270353) (lf 15435956326) (lf 270353) (lf 270353)) (node (lf 14698504331) (lf 140746884349964) (lf 14698504331) (lf 14698504331)) (lf 679987) (lf 1116987274648551468)) (node (node (lf 90067113590792198824411146) (lf 9372062995410194464846) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728707) (lf 999889287296827428) (lf 1728707) (lf 1728707)) (lf 14020088513050675347548) (lf 1135009369000722437))) (node (node (node (lf 1105927) (lf 837764096207568940) (lf 1105927) (lf 1105927)) (node (lf 1396180759429439538) (lf 127558583763048) (lf 1396180759429439538) (lf 1396180759429439538)) (node (lf 107598678076773038304280612) (lf 7305793446681575456800) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359035)) (node (node (lf 5435957261) (lf 819254) (lf 5435957261) (lf 5435957261)) (node (lf 13758931139) (lf 1044959922079203408) (lf 13758931139) (lf 13758931139)) (node (lf 7584194661) (lf 1153024871048380472) (lf 7584194661) (lf 7584194661)) (lf 3375473)) (node (node (lf 10773348921001831055364) (lf 7516897334) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1062963875027697860) (lf 6493974567954688507918) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2007157) (lf 442375)) (node (node (lf 90673421238059478307651620) (lf 1144052852273938518) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 66526426882073) (lf 101165136838712) (lf 66526426882073) (lf 66526426882073)) (lf 141304358953183) (lf 1035941173053407310))) (node (node (node (lf 1384593) (lf 9150566939844758159404) (lf 1384593) (lf 1384593)) (node (lf 1531963) (lf 1044959918857977888) (lf 1531963) (lf 1531963)) (node (lf 9076870067985174806694) (lf 8191183121224739258404) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342663)) (node (node (lf 1237126) (lf 113263388508236) (lf 1237126) (lf 1237126)) (node (lf 4899528773) (lf 792716007184924684) (lf 4899528773) (lf 4899528773)) (node (lf 7584211023) (lf 1153029269363392572) (lf 7584211023) (lf 7584211023)) (lf 3219847)) (node (node (lf 1035923583082487942) (lf 9298140900131284402234) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912858300559) (lf 891790797719519246) (lf 114912858300559) (lf 114912858300559)) (lf 7986798647) (lf 15435874309)) (node (node (lf 1433647) (lf 1135033558256975974) (lf 1433647) (lf 1433647)) (node (lf 1126021967331868874) (lf 17181425814) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 141304291885304) (lf 139647037456470))) (node (node (node (lf 13624369291) (lf 139649654702126) (lf 13624369291) (lf 13624369291)) (node (lf 8389107771) (lf 1022431476434206768) (lf 8389107771) (lf 8389107771)) (node (lf 136355080093896) (lf 1153043561538371622) (lf 136355080093896) (lf 136355080093896)) (lf 3490135)) (node (node (lf 1269901) (lf 819286) (lf 1269901) (lf 1269901)) (node (lf 14564335817) (lf 6789194529629104635916) (lf 14564335817) (lf 14564335817)) (node (lf 13577312605488510992464) (lf 8191291226307494019142) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 136348502523909)) (node (node (lf 15637749927) (lf 1135019264605814860) (lf 15637749927) (lf 15637749927)) (node (lf 1712209) (lf 1044919786012475418) (lf 1712209) (lf 1712209)) (lf 9445854497302812360888) (lf 119855827861558)) (node (node (lf 96218744414351) (lf 1022439170599796748) (lf 96218744414351) (lf 96218744414351)) (node (lf 69825364418639) (lf 1044957169407819870) (lf 69825364418639) (lf 69825364418639)) (lf 3195149) (lf 126452897808486)))) (node (node (node (node (lf 548875) (lf 113261241024556) (lf 548875) (lf 548875)) (node (lf 797232803100295312) (lf 124805711052838) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122060287901856) (lf 7674674284960909033504) (lf 122060287901856) (lf 122060287901856)) (lf 3506477)) (node (node (lf 783705509597364358) (lf 1144009971320258606) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 175925887369248) (lf 127558584090728) (lf 175925887369248) (lf 175925887369248)) (node (lf 1941707) (lf 8560181059691454447664) (lf 1941707) (lf 1941707)) (lf 3506533)) (node (node (lf 3422855203) (lf 16643981424) (lf 3422855203) (lf 3422855203)) (node (lf 51132727140421) (lf 792716007319142414) (lf 51132727140421) (lf 51132727140421)) (lf 2007251) (lf 95666571755566)) (node (node (lf 11611234443) (lf 1135026961187029078) (lf 11611234443) (lf 11611234443)) (node (lf 1777861) (lf 140748629655590) (lf 1777861) (lf 1777861)) (lf 114852565098911132447113276) (lf 927853682484691020))) (node (node (node (lf 1171591) (lf 918828887755554860) (lf 1171591) (lf 1171591)) (node (lf 3825655849) (lf 140752723329050) (lf 3825655849) (lf 3825655849)) (node (lf 57731273252903) (lf 1153029267484344352) (lf 57731273252903) (lf 57731273252903)) (lf 3506491)) (node (node (lf 9731956877) (lf 16912449590) (lf 9731956877) (lf 9731956877)) (node (lf 47834058006599) (lf 140752723837016) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389501029) (lf 8560172056890246201400) (lf 8389501029) (lf 8389501029)) (lf 3482023)) (node (node (lf 11544076450) (lf 1117019159478976566) (lf 11544076450) (lf 11544076450)) (node (lf 1062963875027648652) (lf 6789194530728616263694) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 16980582645) (lf 12483354682)) (node (node (lf 103915460059301) (lf 1035947768579670106) (lf 103915460059301) (lf 103915460059301)) (node (lf 2040025) (lf 104466222334012) (lf 2040025) (lf 2040025)) (lf 141304358756543) (lf 1135020364855738446))) (node (node (node (lf 1138699) (lf 1135001672419770412) (lf 1138699) (lf 1138699)) (node (lf 11585104750433446215706) (lf 124805576359972) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 66528037642343) (lf 882795693092667428) (lf 66528037642343) (lf 66528037642343)) (lf 3490125)) (node (node (lf 5973155865) (lf 13691125836) (lf 5973155865) (lf 5973155865)) (node (lf 5436416069) (lf 972859992280072204) (lf 5436416069) (lf 5436416069)) (node (lf 7449927727) (lf 8560289152679581302844) (lf 7449927727) (lf 7449927727)) (lf 3441021)) (node (node (lf 3288670247) (lf 1144016568390123578) (lf 3288670247) (lf 3288670247)) (node (lf 122609573945487) (lf 999877188910809102) (lf 122609573945487) (lf 122609573945487)) (lf 17114783975) (lf 16643981317)) (node (node (lf 11142328842871013457958) (lf 1135043453861691504) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 9224371956382669815962) (lf 972886381230227526) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3449251) (lf 1135026961187028997))) (node (node (node (lf 9887797105876965343236) (lf 1135002771930923054) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 139100906021037) (lf 1044931878828441648) (lf 139100906021037) (lf 139100906021037)) (node (lf 1117020816129196200) (lf 8191183127821809025072) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3277145)) (node (node (lf 1548449) (lf 16912449622) (lf 1548449) (lf 1548449)) (node (lf 5302231115) (lf 7969786150348663422988) (lf 5302231115) (lf 5302231115)) (node (lf 13577312605488242360368) (lf 999907975236386886) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 11543830572)) (node (node (lf 12416589993) (lf 1135020364117229646) (lf 12416589993) (lf 12416589993)) (node (lf 62127843418129) (lf 792721505414152224) (lf 62127843418129) (lf 62127843418129)) (lf 9445854496202495295672) (lf 136348502523958)) (node (node (lf 131404458745999) (lf 1022401787338113038) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967070927) (lf 6936768489915630878746) (lf 14967070927) (lf 14967070927)) (lf 3211535) (lf 138547525812336)))) (node (node (node (node (lf 1597575) (lf 126455380754476) (lf 1597575) (lf 1597575)) (node (lf 97318323159184) (lf 12751913059) (lf 97318323159184) (lf 97318323159184)) (node (lf 1859683) (lf 7231970441589584003104) (lf 1859683) (lf 1859683)) (lf 3457327)) (node (node (lf 927837190347636870) (lf 1135002771931398190) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 13356277955) (lf 140752723673156) (lf 13356277955) (lf 13356277955)) (node (lf 1958091) (lf 999895880608481328) (lf 1958091) (lf 1958091)) (lf 3457383)) (node (node (lf 12013838499) (lf 139654620758136) (lf 12013838499) (lf 12013838499)) (node (lf 100344827939109294114947140) (lf 882787999866716174) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2023635) (lf 981880385338818606)) (node (node (lf 12550758563) (lf 136347495727190) (lf 12550758563) (lf 12550758563)) (node (lf 48934106587207) (lf 936845489583292464) (lf 48934106587207) (lf 48934106587207)) (lf 1153060609606910140) (lf 112159246647372))) (node (node (node (lf 335877) (lf 9150503889449974857772) (lf 335877) (lf 335877)) (node (lf 66524279136281) (lf 1022418281220735008) (lf 66524279136281) (lf 66524279136281)) (node (lf 108203214782563297027211302) (lf 8560226086891635212320) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408193)) (node (node (lf 10805715085) (lf 12482953274) (lf 10805715085) (lf 10805715085)) (node (lf 98531217785703672605851654) (lf 1044959923018727518) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315497005) (lf 8191327247407931654200) (lf 7315497005) (lf 7315497005)) (lf 3424627)) (node (node (lf 88858040197222780681601030) (lf 9298077849736501100602) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535523139599) (lf 1153018271159943182) (lf 44535523139599) (lf 44535523139599)) (lf 8523817079) (lf 704517)) (node (node (lf 130304812916909) (lf 9372081016405773746266) (lf 130304812916909) (lf 130304812916909)) (node (lf 51133398212635) (lf 999902481436360764) (lf 51133398212635) (lf 51133398212635)) (lf 9445881521099734106334) (lf 119855827861590))) (node (node (node (lf 5033271307) (lf 112161863598126) (lf 5033271307) (lf 5033271307)) (node (lf 105015911276699) (lf 1022418281623388198) (lf 105015911276699) (lf 105015911276699)) (node (lf 66528037642341) (lf 8560081975002093977638) (lf 66528037642341) (lf 66528037642341)) (lf 3490127)) (node (node (lf 6107389979) (lf 119860592590926) (lf 6107389979) (lf 6107389979)) (node (lf 7047094345) (lf 6493974566855176880140) (lf 7047094345) (lf 7047094345)) (node (lf 17114718439) (lf 140753059168360) (lf 17114718439) (lf 17114718439)) (lf 3359103)) (node (node (lf 3825541157) (lf 8486484170782192386124) (lf 3825541157) (lf 3825541157)) (node (lf 131405532684431) (lf 792718206879268890) (lf 131405532684431) (lf 131405532684431)) (lf 13872496543863466164280) (lf 16912449543)) (node (node (lf 11142328842320922066958) (lf 1022405085738827788) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 191323345494092) (lf 972891878788366416) (lf 191323345494092) (lf 191323345494092)) (lf 3383707) (lf 126452897726564))) (node (node (node (lf 13758472331) (lf 927837188266770478) (lf 13758472331) (lf 13758472331)) (node (lf 140200551866543) (lf 1022425979412856888) (lf 140200551866543) (lf 140200551866543)) (node (lf 893003) (lf 846773493143404592) (lf 893003) (lf 893003)) (lf 3473755)) (node (node (lf 6375612443) (lf 136354072559706) (lf 6375612443) (lf 6375612443)) (node (lf 13893214411) (lf 855785093665849356) (lf 13893214411) (lf 13893214411)) (node (lf 958547) (lf 999913472794525776) (lf 958547) (lf 958547)) (lf 927836086473162757)) (node (node (lf 1400875) (lf 9298140911126400680014) (lf 1400875) (lf 1400875)) (node (lf 14027448525) (lf 882793497961725984) (lf 14027448525) (lf 14027448525)) (lf 1007675) (lf 139647037456438)) (node (node (lf 8781505959783715651726) (lf 1022413881966198798) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 139652943790286) (lf 828747000005984282) (lf 139652943790286) (lf 139652943790286)) (lf 3522847) (lf 1144050653854679160)))) (node (node (node (node (lf 106663500660870) (lf 139649520484396) (lf 106663500660870) (lf 106663500660870)) (node (lf 3959840803) (lf 124809066496088) (lf 3959840803) (lf 3959840803)) (node (lf 1859779) (lf 1153024869437767712) (lf 1859779) (lf 1859779)) (lf 3424567)) (node (node (lf 3288473615) (lf 13690830902) (lf 3288473615) (lf 3288473615)) (node (lf 1613893) (lf 140752723689542) (lf 1613893) (lf 1613893)) (node (lf 2056395) (lf 7231970454783723536440) (lf 2056395) (lf 2056395)) (lf 3391851)) (node (node (lf 8338730055520019054755) (lf 102262098051126) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 82472902295566) (lf 114912724082829) (lf 114912724082829)) (lf 1859795) (lf 1135002771930857477)) (node (node (lf 26941055082509) (lf 138546787516502) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104422856315822162) (lf 104465953898552) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 1720444884832141422) (lf 113258758062158))) (node (node (node (lf 79791760605869320014184452) (lf 94565516886060) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1515688) (lf 1022431475360464928) (lf 1515688) (lf 1515688)) (node (lf 9076870068535266394310) (lf 855780697229885476) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227973)) (node (node (lf 14027071633) (lf 12483166266) (lf 14027071633) (lf 14027071633)) (node (lf 8486430125394151096454) (lf 6493893502061884063756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 138554371571884) (lf 1153049060304551992) (lf 138554371571884) (lf 138554371571884)) (lf 3424633)) (node (node (lf 127005338427555) (lf 981886979388653626) (lf 127005338427555) (lf 127005338427555)) (node (lf 52232104501263) (lf 8191183109130111352846) (lf 52232104501263) (lf 52232104501263)) (lf 8523800679) (lf 14630469639)) (node (node (lf 8707655931444491223180) (lf 138546787516516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 104576584816600607743361050) (lf 118760007712856) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 141304359002361) (lf 138546787303429))) (node (node (node (lf 10403045515) (lf 126455514972206) (lf 10403045515) (lf 10403045515)) (node (lf 9224218816401005428890) (lf 140752723427366) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66528037642281) (lf 936853187238428710) (lf 66528037642281) (lf 66528037642281)) (lf 3342673)) (node (node (lf 119859250946186) (lf 136353267253326) (lf 119859250946186) (lf 119859250946186)) (node (lf 14564270279) (lf 7674566187574735667212) (lf 14564270279) (lf 14564270279)) (node (lf 17114718383) (lf 140750642446404) (lf 17114718383) (lf 17114718383)) (lf 3473791)) (node (node (lf 7046897705) (lf 9371927886321861476428) (lf 7046897705) (lf 7046897705)) (node (lf 8781587041621250719886) (lf 891797398681600026) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 141303956185305) (lf 17046757502)) (node (node (lf 97318524477583) (lf 1022420478901846028) (lf 97318524477583) (lf 97318524477583)) (node (lf 6376087639) (lf 999917874599149656) (lf 6376087639) (lf 6376087639)) (lf 3260681) (lf 136347495727109))) (node (node (node (lf 13758734477) (lf 95665028513838) (lf 13758734477) (lf 13758734477)) (node (lf 139650796044462) (lf 1044959920468590648) (lf 139650796044462) (lf 139650796044462)) (node (lf 909355) (lf 891817191635730480) (lf 909355) (lf 909355)) (lf 3277149)) (node (node (lf 1288081172622163982) (lf 917604) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 13893198019) (lf 1153024868095590412) (lf 13893198019) (lf 13893198019)) (node (lf 974931) (lf 1153043564893814872) (lf 974931) (lf 974931)) (lf 94565516541957)) (node (node (lf 3020251147) (lf 1117005965339426894) (lf 3020251147) (lf 3020251147)) (node (lf 941365585509941392) (lf 87970997305376) (lf 941365585509941392) (lf 941365585509941392)) (lf 2056379) (lf 981886982408585274)) (node (node (lf 3288719405) (lf 1022425976594284558) (lf 3288719405) (lf 3288719405)) (node (lf 17248805073) (lf 1153035864151556122) (lf 17248805073) (lf 17248805073)) (lf 3162407) (lf 7527055302971760164908))))) (node (node (node (node (node (lf 548869) (lf 11543167020) (lf 548869) (lf 548869)) (node (lf 7583703057) (lf 124804905746458) (lf 7583703057) (lf 7583703057)) (node (lf 17248755873) (lf 7674638256163890004000) (lf 17248755873) (lf 17248755873)) (lf 3375405)) (node (node (lf 5301985295) (lf 1035923578652753966) (lf 5301985295) (lf 5301985295)) (node (lf 3825606689) (lf 124808529952848) (lf 3825606689) (lf 3825606689)) (node (lf 1958125) (lf 882802290162434096) (lf 1958125) (lf 1958125)) (lf 3391845)) (node (node (lf 1319057) (lf 136354877866086) (lf 1319057) (lf 1319057)) (node (lf 1679437) (lf 1153049057351761932) (lf 1679437) (lf 1679437)) (lf 111830139851395718072385586) (lf 1135001673158066220)) (node (node (lf 11745468587) (lf 9372081009808703979598) (lf 11745468587) (lf 11745468587)) (node (lf 14698569923) (lf 104464745938982) (lf 14698569923) (lf 14698569923)) (lf 14020088513050675347516) (lf 1135009369000722439))) (node (node (node (lf 122887) (lf 9297996777246626889772) (lf 122887) (lf 122887)) (node (lf 1396180759429439526) (lf 17181728918) (lf 1396180759429439526) (lf 1396180759429439526)) (node (lf 107598382910851810972958756) (lf 7674728328156437577760) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3391803)) (node (node (lf 3288604689) (lf 15435874358) (lf 3288604689) (lf 3288604689)) (node (lf 13758963909) (lf 140752723771472) (lf 13758963909) (lf 13758963909)) (node (lf 8389533805) (lf 936853188446388280) (lf 8389533805) (lf 8389533805)) (lf 3408241)) (node (node (lf 95119098552483) (lf 136347495612470) (lf 95119098552483) (lf 95119098552483)) (node (lf 936861435992506508) (lf 7674566188674247294990) (lf 936861435992506508) (lf 936861435992506508)) (lf 8389599349) (lf 1105974)) (node (node (lf 90673421238059478307651596) (lf 1035947767908565082) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1549287205854838808) (lf 999900282413105208) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 141304358953151) (lf 113258758275150))) (node (node (node (lf 1646737) (lf 1144008871808630828) (lf 1646737) (lf 1646737)) (node (lf 33539064487979) (lf 140752723378208) (lf 33539064487979) (lf 33539064487979)) (node (lf 1908841) (lf 8560118002699601379364) (lf 1908841) (lf 1908841)) (lf 3375437)) (node (node (lf 1237126) (lf 13690912844) (lf 1237126) (lf 1237126)) (node (lf 5436416071) (lf 846759202713468940) (lf 5436416071) (lf 5436416071)) (node (lf 7584210991) (lf 8191291220809935880252) (lf 7584210991) (lf 7584210991)) (lf 3375485)) (node (node (lf 1035923583015338118) (lf 102262098395194) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 122609573945543) (lf 1153030365788028942) (lf 122609573945543) (lf 122609573945543)) (lf 7986667575) (lf 15436144742)) (node (node (lf 26941189349391) (lf 1144040757645934694) (lf 26941189349391) (lf 26941189349391)) (node (lf 1126021967331868826) (lf 936856484699570244) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3162371) (lf 1035947770123173978))) (node (node (node (lf 7453250302387237781643) (lf 95663283421230) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 68723570860077) (lf 124806381666352) (lf 68723570860077) (lf 68723570860077)) (node (lf 136355080093864) (lf 855785096081768496) (lf 136355080093864) (lf 136355080093864)) (lf 3539287)) (node (node (lf 1548443) (lf 15435874390) (lf 1548443) (lf 1548443)) (node (lf 15638077641) (lf 6936768482219049484300) (lf 15638077641) (lf 15638077641)) (node (lf 13577312605488510992432) (lf 8560226107782356140102) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 783720902222528556)) (node (node (lf 11879653541) (lf 981897974504931406) (lf 11879653541) (lf 11879653541)) (node (lf 62127843434573) (lf 140747824349210) (lf 62127843434573) (lf 62127843434573)) (lf 9445854497302812229816) (lf 6711328773)) (node (node (lf 105015105904783) (lf 1044959917515800588) (lf 105015105904783) (lf 105015105904783)) (node (lf 6376054863) (lf 140752387752030) (lf 6376054863) (lf 6376054863)) (lf 3244301) (lf 1135033558995271782)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543429164) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318457409704) (lf 124806382141488) (lf 97318457409704) (lf 97318457409704)) (node (lf 140752388292768) (lf 8191183119025716002848) (lf 140752388292768) (lf 140752388292768)) (lf 3359023)) (node (node (lf 927820697673220230) (lf 1035923579323858990) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 175925618933792) (lf 1022431477776384068) (lf 175925618933792) (lf 175925618933792)) (node (lf 1941675) (lf 936845485690978352) (lf 1941675) (lf 1941675)) (lf 3359079)) (node (node (lf 2886000675) (lf 16912449648) (lf 2886000675) (lf 2886000675)) (node (lf 44535388872717) (lf 828744804338171918) (lf 44535388872717) (lf 44535388872717)) (lf 2007219) (lf 927837185984806917)) (node (node (lf 11745452195) (lf 1144034160575987798) (lf 11745452195) (lf 11745452195)) (node (lf 2007257) (lf 828759098526203952) (lf 2007257) (lf 2007257)) (lf 141304224719085) (lf 112156897542149))) (node (node (node (lf 1237127) (lf 8043699245025388494892) (lf 1237127) (lf 1237127)) (node (lf 3825655833) (lf 1022407286104293408) (lf 3825655833) (lf 3825655833)) (node (lf 108203214782563847118798918) (lf 8560181050895361425440) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522875)) (node (node (lf 10805715087) (lf 17046683702) (lf 10805715087) (lf 10805715087)) (node (lf 47834057990211) (lf 124809468690524) (lf 47834057990211) (lf 47834057990211)) (node (lf 7315693613) (lf 7674737348549831868472) (lf 7315693613) (lf 7315693613)) (lf 3506545)) (node (node (lf 11544101029) (lf 139646433361974) (lf 11544101029) (lf 11544101029)) (node (lf 1695823) (lf 6936768483318561112078) (lf 1695823) (lf 1695823)) (lf 2040053) (lf 13690830855)) (node (node (lf 103915728511141) (lf 1135026961187209306) (lf 103915728511141) (lf 103915728511141)) (node (lf 16711885001) (lf 882808891124514876) (lf 16711885001) (lf 16711885001)) (lf 140204310388927) (lf 1144027563506122757))) (node (node (node (lf 1006739467) (lf 9372062976718496792620) (lf 1006739467) (lf 1006739467)) (node (lf 11585104749883086422042) (lf 1044959919126413348) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 62129454243913) (lf 1153029267752779812) (lf 62129454243913) (lf 62129454243913)) (lf 3408207)) (node (node (lf 1269787) (lf 136353133035596) (lf 1269787) (lf 1269787)) (node (lf 5973286981) (lf 999881590044344332) (lf 5973286981) (lf 5973286981)) (node (lf 8523735119) (lf 1153049060572987452) (lf 8523735119) (lf 8523735119)) (lf 3473789)) (node (node (lf 3825541159) (lf 927853680941187148) (lf 3825541159) (lf 3825541159)) (node (lf 131405666967695) (lf 1153043559927758862) (lf 131405666967695) (lf 131405666967695)) (lf 2039929) (lf 16643981319)) (node (node (lf 91277957880799342247591950) (lf 1022395190134030348) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 68725718605901) (lf 108861718233158) (lf 68725718605901) (lf 68725718605901)) (lf 3482023) (lf 1135026961187028999))) (node (node (node (lf 81000834017446539126980612) (lf 9371783754641110941742) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16980091067) (lf 140752723509296) (lf 16980091067) (lf 16980091067)) (node (lf 136355079848104) (lf 8560118009296671146032) (lf 136355079848104) (lf 136355079848104)) (lf 3359067)) (node (node (lf 1548429) (lf 17046683734) (lf 1548429) (lf 1548429)) (node (lf 6107537483) (lf 792710506405560332) (lf 6107537483) (lf 6107537483)) (node (lf 13577312604388730732592) (lf 8560289158177139441734) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 94561624227845)) (node (node (lf 15637815465) (lf 1144027563506188366) (lf 15637815465) (lf 15637815465)) (node (lf 12396576851988690042896) (lf 828750302433181728) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1024123) (lf 138546787041285)) (node (node (lf 7010555477762724118670) (lf 1022405085873045518) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 17114587355) (lf 7231916395095520575514) (lf 17114587355) (lf 17114587355)) (lf 3244303) (lf 139647037456496)))) (node (node (node (node (lf 1335435) (lf 11543642156) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 124807724318788) (lf 1466419) (lf 1466419)) (node (lf 827491) (lf 7674692299359418548256) (lf 827491) (lf 827491)) (lf 3522863)) (node (node (lf 1187857) (lf 9298276001523035996206) (lf 1187857) (lf 1187857)) (node (lf 13624729795) (lf 1022435875957178438) (lf 13624729795) (lf 13624729795)) (node (lf 1958059) (lf 140749300269104) (lf 1958059) (lf 1958059)) (lf 3506535)) (node (node (lf 11476983971) (lf 139654889193596) (lf 11476983971) (lf 11476983971)) (node (lf 100344827885064449117683724) (lf 891795199121473550) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 2023603) (lf 1035923580867362862)) (node (node (lf 12550758539) (lf 126451354222678) (lf 12550758539) (lf 12550758539)) (node (lf 52232775721031) (lf 999895884366594096) (lf 52232775721031) (lf 52232775721031)) (lf 1139548161054703804) (lf 1135019265344110668))) (node (node (node (lf 598021) (lf 927836087010312236) (lf 598021) (lf 598021)) (node (lf 8120639529) (lf 1022420480244023328) (lf 8120639529) (lf 8120639529)) (node (lf 131407277777063) (lf 1153035864554209312) (lf 131407277777063) (lf 131407277777063)) (lf 3522881)) (node (node (lf 11879456909) (lf 119859250413626) (lf 11879456909) (lf 11879456909)) (node (lf 127007083520195) (lf 140752723886174) (lf 127007083520195) (lf 127007083520195)) (node (lf 16980484301) (lf 999900278654992440) (lf 16980484301) (lf 16980484301)) (lf 3252619)) (node (node (lf 88859811084653856798556166) (lf 927843783591706682) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 52232238784583) (lf 7305739393590442262542) (lf 52232238784583) (lf 52232238784583)) (lf 8121147495) (lf 704519)) (node (node (lf 103915460010125) (lf 1117019159478976612) (lf 103915460010125) (lf 103915460010125)) (node (lf 104576584825608357357961290) (lf 140750106050620) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 9445881521099734106302) (lf 126452897726550))) (node (node (node (lf 1812062219) (lf 113261375242286) (lf 1812062219) (lf 1812062219)) (node (lf 9224227824150620029098) (lf 124807321796646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 62129454227529) (lf 8560118003799113007142) (lf 62129454227529) (lf 62129454227529)) (lf 3211601)) (node (node (lf 12550627467) (lf 13825245262) (lf 12550627467) (lf 12550627467)) (node (lf 7047159881) (lf 6789122472035066576908) (lf 7047159881) (lf 7047159881)) (node (lf 16040911055) (lf 8560181070686570725444) (lf 16040911055) (lf 16040911055)) (lf 3383707)) (node (node (lf 7046766629) (lf 981896876469731404) (lf 7046766629) (lf 7046766629)) (node (lf 131406606491791) (lf 828747003898298394) (lf 131406606491791) (lf 131406606491791)) (lf 13872496543863466033208) (lf 16912539772)) (node (node (lf 105015240155307) (lf 1022407284762116108) (lf 105015240155307) (lf 105015240155307)) (node (lf 1826911) (lf 114359276372048) (lf 1826911) (lf 1826911)) (lf 3178761) (lf 7517011973))) (node (node (node (lf 112711552835723) (lf 9298086850338686091310) (lf 112711552835723) (lf 112711552835723)) (node (lf 12819316910) (lf 1022431476971077688) (lf 12819316910) (lf 12819316910)) (node (lf 892971) (lf 8191201142220318539824) (lf 892971) (lf 892971)) (lf 3490139)) (node (node (lf 6375612431) (lf 138553095848026) (lf 6375612431) (lf 6375612431)) (node (lf 13758980291) (lf 8191183108030599725068) (lf 13758980291) (lf 13758980291)) (node (lf 958515) (lf 140751447752784) (lf 958515) (lf 958515)) (lf 927836090298646572)) (node (node (lf 3154485291) (lf 9371927887421373104206) (lf 3154485291) (lf 3154485291)) (node (lf 14027448465) (lf 891800697216483360) (lf 14027448465) (lf 14027448465)) (lf 2072827) (lf 918836587625283642)) (node (node (lf 8781505959783715618958) (lf 1022418280012775438) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14967054545) (lf 1153022670011826202) (lf 14967054545) (lf 14967054545)) (lf 3178789) (lf 1144052852273938437)))) (node (node (node (node (lf 106501) (lf 918828887084285996) (lf 106501) (lf 106501)) (node (lf 12550824099) (lf 15234941020) (lf 12550824099) (lf 12550824099)) (node (lf 1859747) (lf 936853186835775520) (lf 1859747) (lf 1859747)) (lf 3473719)) (node (node (lf 5435957263) (lf 13825065014) (lf 5435957263) (lf 5435957263)) (node (lf 11953832472922519257092) (lf 1022435876628267088) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1663147) (lf 7674692312553558081592) (lf 1663147) (lf 1663147)) (lf 3457387)) (node (node (lf 1351717) (lf 981896874993221686) (lf 1351717) (lf 1351717)) (node (lf 130306155323589) (lf 999881590178562062) (lf 130306155323589) (lf 130306155323589)) (lf 1859763) (lf 1135002772669693998)) (node (node (lf 33538393350157) (lf 139646433362006) (lf 33538393350157) (lf 33538393350157)) (node (lf 12618104422856315822150) (lf 882806692101259320) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 1720444884832141406) (lf 981897977524863054))) (node (node (node (lf 1187975) (lf 1116987273641639980) (lf 1187975) (lf 1187975)) (node (lf 2031801) (lf 1022435873407041568) (lf 2031801) (lf 2031801)) (node (lf 9076870068535266394278) (lf 8560081973902582349860) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3293509)) (node (node (lf 14027202705) (lf 136351925076026) (lf 14027202705) (lf 14027202705)) (node (lf 1035937878814244998) (lf 7674485122781442850828) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1957999) (lf 936853188714823740) (lf 1957999) (lf 1957999)) (lf 3449251)) (node (node (lf 783718705347707014) (lf 102262098280506) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 100949364644900102929465414) (lf 1153022669206519822) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8523800663) (lf 14630838362)) (node (node (lf 8707709976289488486540) (lf 139646433362020) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 104576584825607806998102042) (lf 12751913052) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 17249067261) (lf 138546787303431))) (node (node (node (lf 11476787339) (lf 11677859886) (lf 11476787339) (lf 11476787339)) (node (lf 9224227823600260169882) (lf 1022418282294476848) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108807751456828358694338600) (lf 1153030367398641702) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359063)) (node (node (lf 1319067) (lf 138552290541646) (lf 1319067) (lf 1319067)) (node (lf 15638012103) (lf 720652912367501324) (lf 15638012103) (lf 15638012103)) (node (lf 16040714415) (lf 1153049061109858372) (lf 16040714415) (lf 16040714415)) (lf 3506559)) (node (node (lf 11342766245) (lf 1035940071327170636) (lf 11342766245) (lf 11342766245)) (node (lf 8781650092566125297806) (lf 936833394955386906) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 141303956185273) (lf 102263641554998)) (node (node (lf 105015240155279) (lf 124807321583628) (lf 105015240155279) (lf 105015240155279)) (node (lf 69825364451407) (lf 122055857782876) (lf 69825364451407) (lf 69825364451407)) (lf 3293449) (lf 136348502524004))) (node (node (node (lf 918828891648401546) (lf 1116988373153267758) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 17047216302) (lf 140752723574840) (lf 17047216302) (lf 17047216302)) (node (lf 811083) (lf 999903582692818992) (lf 811083) (lf 811083)) (lf 3342685)) (node (node (lf 157236471218190) (lf 16643981412) (lf 157236471218190) (lf 157236471218190)) (node (lf 14698537163) (lf 882809989965053964) (lf 14698537163) (lf 14698537163)) (node (lf 974899) (lf 140752387293276) (lf 974899) (lf 974899)) (lf 94565516541959)) (node (node (lf 3154468899) (lf 1135020364117442638) (lf 3154468899) (lf 3154468899)) (node (lf 1728595) (lf 999887088273571872) (lf 1728595) (lf 1728595)) (lf 2072701) (lf 102263641899066)) (node (node (lf 62125695688749) (lf 1022431474152505358) (lf 62125695688749) (lf 62125695688749)) (node (lf 14966988961) (lf 1153043560733065242) (lf 14966988961) (lf 14966988961)) (lf 3227943) (lf 783720898934194220))))) (node (node (node (node (node (lf 90119) (lf 102266124582956) (lf 90119) (lf 90119)) (node (lf 97318524526761) (lf 124805308399648) (lf 97318524526761) (lf 97318524526761)) (node (lf 17248690337) (lf 8191147090228696973344) (lf 17248690337) (lf 17248690337)) (lf 3440941)) (node (node (lf 81605370723237347941498886) (lf 95665028628526) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 175925887434800) (lf 118760007295064) (lf 175925887434800) (lf 175925887434800)) (node (lf 1941731) (lf 8560172052492199690288) (lf 1941731) (lf 1941731)) (lf 3424613)) (node (node (lf 1335331) (lf 138553901154406) (lf 1335331) (lf 1335331)) (node (lf 51132727140427) (lf 693636815516811278) (lf 51132727140427) (lf 51132727140427)) (lf 2023669) (lf 1144008871808172037)) (node (node (lf 11611234467) (lf 119854284357718) (lf 11611234467) (lf 11611234467)) (node (lf 1777875) (lf 891803995751366694) (lf 1777875) (lf 1777875)) (lf 14020088513050675216444) (lf 1135009369739460666))) (node (node (node (lf 319495) (lf 9371783753541599313964) (lf 319495) (lf 319495)) (node (lf 1396180759362289702) (lf 1022405086678351898) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 107598678076771388835266596) (lf 882793494069411872) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440955)) (node (node (lf 5436088337) (lf 917558) (lf 5436088337) (lf 5436088337)) (node (lf 112163609419970) (lf 999917871176597592) (lf 112163609419970) (lf 112163609419970)) (node (lf 7584194637) (lf 140750240546872) (lf 7584194637) (lf 7584194637)) (lf 3441009)) (node (node (lf 94569275629730) (lf 138546787303478) (lf 94569275629730) (lf 94569275629730)) (node (lf 1062963875027697804) (lf 6494001589552452780046) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8121131109) (lf 12482723845)) (node (node (lf 90673421238059478307602444) (lf 119854284439642) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1549304248486395928) (lf 1044936278686892088) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 141304358887647) (lf 1117005966346223694))) (node (node (node (lf 1646761) (lf 1035922479812231212) (lf 1646761) (lf 1646761)) (node (lf 11585104750433446281258) (lf 1022408385884373028) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 62129454243941) (lf 1153024869706203172) (lf 62129454243941) (lf 62129454243941)) (lf 3440973)) (node (node (lf 3825475609) (lf 119860458373196) (lf 3825475609) (lf 3825475609)) (node (lf 5973286983) (lf 104463672115212) (lf 5973286983) (lf 5973286983)) (node (lf 8523735143) (lf 999902477678247996) (lf 8523735143) (lf 8523735143)) (lf 3391869)) (node (node (lf 1384489) (lf 1116994970223149114) (lf 1384489) (lf 1384489)) (node (lf 114912858267791) (lf 936826793993306126) (lf 114912858267791) (lf 114912858267791)) (lf 17114800375) (lf 917509)) (node (node (lf 26941189316623) (lf 9298276032309361573990) (lf 26941189316623) (lf 26941189316623)) (node (lf 1126021967331803290) (lf 999906879482871876) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3219847) (lf 119855828041818))) (node (node (node (lf 1155085) (lf 1035923578652377134) (lf 1155085) (lf 1155085)) (node (lf 8389107757) (lf 999895880944042032) (lf 8389107757) (lf 8389107757)) (node (lf 128108541313192) (lf 7231952435987167510576) (lf 128108541313192) (lf 128108541313192)) (lf 3211609)) (node (node (lf 12684845197) (lf 917590) (lf 12684845197) (lf 12684845197)) (node (lf 15638143177) (lf 7231916387398939181068) (lf 15638143177) (lf 15638143177)) (node (lf 111225344864161882050265136) (lf 1153035867104346182) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 11543085061)) (node (node (lf 12416524453) (lf 113257214558286) (lf 12416524453) (lf 12416524453)) (node (lf 62127843434569) (lf 738678309885607968) (lf 62127843434569) (lf 62127843434569)) (lf 9187586568371679461560) (lf 126452897726518)) (node (node (lf 105015105872015) (lf 140752723214348) (lf 105015105872015) (lf 105015105872015)) (node (lf 8523604055) (lf 140753058840680) (lf 8523604055) (lf 8523604055)) (lf 3326221) (lf 1144040758250029158)))) (node (node (node (node (lf 1138823) (lf 119858310889516) (lf 1138823) (lf 1138823)) (node (lf 97318457409680) (lf 124806919012408) (lf 97318457409680) (lf 97318457409680)) (node (lf 140752388227232) (lf 8560118000500578123808) (lf 140752388227232) (lf 140752388227232)) (lf 3408175)) (node (node (lf 7600842263877932630150) (lf 9150620984139798331438) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1597507) (lf 124807723843652) (lf 1597507) (lf 1597507)) (node (lf 1958115) (lf 8191291214212866113584) (lf 1958115) (lf 1958115)) (lf 3408231)) (node (node (lf 11208532131) (lf 17046683760) (lf 11208532131) (lf 11208532131)) (node (lf 51132727140365) (lf 846759202847686670) (lf 51132727140365) (lf 51132727140365)) (lf 2056439) (lf 927837189810274350)) (node (node (lf 12550791339) (lf 126450683117654) (lf 12550791339) (lf 12550791339)) (node (lf 2007237) (lf 104465417027632) (lf 2007237) (lf 2007237)) (lf 1153060609606975724) (lf 112157702848517))) (node (node (node (lf 1368199) (lf 8486421102795223040044) (lf 1368199) (lf 1368199)) (node (lf 8120639543) (lf 1022408385615937568) (lf 8120639543) (lf 8120639543)) (node (lf 108203214782563847118798886) (lf 936836689597956128) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3350935)) (node (node (lf 11879456911) (lf 112162668904506) (lf 11879456911) (lf 11879456911)) (node (lf 56630687948871) (lf 127558583386204) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389501005) (lf 8191246182614638837816) (lf 8389501005) (lf 8389501005)) (lf 3359091)) (node (node (lf 1368103) (lf 1135043453861691446) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 855780695753490446) (lf 44535523139655) (lf 44535523139655)) (lf 2072821) (lf 13691314252)) (node (node (lf 97318390243469) (lf 1144034160576168026) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794139) (lf 936852086653059132) (lf 1794139) (lf 1794139)) (lf 140204310257855) (lf 1144027564110495822))) (node (node (node (lf 1812045835) (lf 11677384750) (lf 1812045835) (lf 1812045835)) (node (lf 105016045559987) (lf 140752723410980) (lf 105016045559987) (lf 105016045559987)) (node (lf 62129454243881) (lf 6789194543922755797030) (lf 62129454243881) (lf 62129454243881)) (lf 3440975)) (node (node (lf 3959644179) (lf 138552156323916) (lf 3959644179) (lf 3959644179)) (node (lf 7047028805) (lf 140747555831820) (lf 7047028805) (lf 7047028805)) (node (lf 8523735087) (lf 140750777466950) (lf 8523735087) (lf 8523735087)) (lf 3506557)) (node (node (lf 7046766631) (lf 112157702930508) (lf 7046766631) (lf 7046766631)) (node (lf 113813078204559) (lf 1153049057485979662) (lf 113813078204559) (lf 113813078204559)) (lf 66527500640313) (lf 16644104312)) (node (node (lf 11142328842871013457934) (lf 124804637229068) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 191321265094732) (lf 999907978994499654) (lf 191321265094732) (lf 191321265094732)) (lf 3514795) (lf 1135026961925505114))) (node (node (node (lf 9887797121270128132100) (lf 918829989012013102) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16980091053) (lf 1022420481854636088) (lf 16980091053) (lf 16980091053)) (node (lf 909421) (lf 1153022671488221232) (lf 909421) (lf 909421)) (lf 3391835)) (node (node (lf 103364831690892) (lf 14630551642) (lf 103364831690892) (lf 103364831690892)) (node (lf 6107553867) (lf 1153018271025725452) (lf 6107553867) (lf 6107553867)) (node (lf 974965) (lf 1153043563685855302) (lf 974965) (lf 974965)) (lf 837764097751072812)) (node (node (lf 15637881001) (lf 981897975981359182) (lf 15637881001) (lf 15637881001)) (node (lf 12396716465226540187664) (lf 846764700942696480) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1040507) (lf 138546787041287)) (node (node (lf 8781505959783715651750) (lf 1022407284896333838) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 17114587343) (lf 8191147086930162090010) (lf 17114587343) (lf 17114587343)) (lf 3408159) (lf 1135043453861691397)))) (node (node (node (node (lf 1597579) (lf 136350985551916) (lf 1597579) (lf 1597579)) (node (lf 3959873587) (lf 124807858536518) (lf 3959873587) (lf 3959873587)) (node (lf 843875) (lf 8191201133424225517600) (lf 843875) (lf 843875)) (lf 3359031)) (node (node (lf 1140973581) (lf 9372062977818008420398) (lf 1140973581) (lf 1140973581)) (node (lf 14161600707) (lf 124807858061382) (lf 14161600707) (lf 14161600707)) (node (lf 1859787) (lf 8560289146082511536176) (lf 1859787) (lf 1859787)) (lf 3211625)) (node (node (lf 12013854883) (lf 102260353220662) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939107644646129676) (lf 936831195395260430) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2056419) (lf 95666572230702)) (node (node (lf 1417261) (lf 1117019159478976598) (lf 1417261) (lf 1417261)) (node (lf 65426915254343) (lf 1044931880640380976) (lf 65426915254343) (lf 65426915254343)) (lf 2089087) (lf 1144026463994478597))) (node (node (node (lf 335889) (lf 927836088755142700) (lf 335889) (lf 335889)) (node (lf 8120639513) (lf 124807321747488) (lf 8120639513) (lf 8120639513)) (node (lf 128108608413863) (lf 999887084515459104) (lf 128108608413863) (lf 128108608413863)) (lf 3547567)) (node (node (lf 14026940557) (lf 12483067962) (lf 14026940557) (lf 14026940557)) (node (lf 127007486173379) (lf 140753059471464) (lf 127007486173379) (lf 127007486173379)) (node (lf 16980484269) (lf 140749837140024) (lf 16980484269) (lf 16980484269)) (lf 3375481)) (node (node (lf 88859811120682653817520134) (lf 927843785336537146) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523106831) (lf 7674674275065304383502) (lf 44535523106831) (lf 44535523106831)) (lf 8121147479) (lf 1106006)) (node (node (lf 6936768500368374268044) (lf 1135033558256894052) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 104576584825608357357961242) (lf 108864403062854) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445881521099197104318) (lf 9060614230))) (node (node (node (lf 9597722763) (lf 11677646894) (lf 9597722763) (lf 9597722763)) (node (lf 9224227824150620029082) (lf 1022431475763118118) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 62129454227497) (lf 1153022670817132582) (lf 62129454227497) (lf 62129454227497)) (lf 3244369)) (node (node (lf 14698111115) (lf 126457662455886) (lf 14698111115) (lf 14698111115)) (node (lf 13490512069) (lf 6936696424625011425292) (lf 13490512069) (lf 13490512069)) (node (lf 16040911023) (lf 8560226106682844512324) (lf 16040911023) (lf 16040911023)) (lf 3408255)) (node (node (lf 3825606697) (lf 9150566957436944203852) (lf 3825606697) (lf 3825606697)) (node (lf 8781650092566125297862) (lf 104463940632602) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 141303956300009) (lf 17046683653)) (node (node (lf 97318524510351) (lf 1022413881831981068) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232909938767) (lf 999913476552638544) (lf 52232909938767) (lf 52232909938767)) (lf 3211529) (lf 7517011975))) (node (node (node (lf 11611021453) (lf 9371873826633658515502) (lf 11611021453) (lf 11611021453)) (node (lf 139650796044462) (lf 1022435875017654328) (lf 139650796044462) (lf 139650796044462)) (node (lf 909411) (lf 8560136023695180660784) (lf 909411) (lf 909411)) (lf 3539291)) (node (node (lf 6375563279) (lf 139652607492186) (lf 6375563279) (lf 6375563279)) (node (lf 14698520779) (lf 8560117989505461846028) (lf 14698520779) (lf 14698520779)) (node (lf 1007735) (lf 8560289163674697580624) (lf 1007735) (lf 1007735)) (lf 94564711235589)) (node (node (lf 3020251171) (lf 1035941170838798414) (lf 3020251171) (lf 3020251171)) (node (lf 14027432137) (lf 936836693490270240) (lf 14027432137) (lf 14027432137)) (lf 2089211) (lf 927843786880041018)) (node (node (lf 8781505959233624260750) (lf 1022420479036063758) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 17248805081) (lf 8560136011600552755226) (lf 17248805081) (lf 17248805081)) (lf 3195173) (lf 1144052852877934716)))) (node (node (node (node (lf 303109) (lf 1144008871808253996) (lf 303109) (lf 303109)) (node (lf 12483715234) (lf 124809469149278) (lf 12483715234) (lf 12483715234)) (node (lf 57731139018789) (lf 999903581619077152) (lf 57731139018789) (lf 57731139018789)) (lf 3522871)) (node (node (lf 2214731789) (lf 704566) (lf 2214731789) (lf 2214731789)) (node (lf 11953940559313576148996) (lf 124808529150032) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9224444023323630321834) (lf 8191201146618365050936) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3539307)) (node (node (lf 10773096719422698307588) (lf 981897974504865846) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 114912724033677) (lf 1044917586452348942) (lf 114912724033677) (lf 114912724033677)) (lf 1728691) (lf 1144009971924451374)) (node (node (lf 33538124849165) (lf 1135043453861691478) (lf 33538124849165) (lf 33538124849165)) (node (lf 12618104422856248672326) (lf 936849887629803576) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1720444884832075870) (lf 113256409186309))) (node (node (node (lf 1384583) (lf 8486484153190006341676) (lf 1384583) (lf 1384583)) (node (lf 16644513960) (lf 124805307924512) (lf 16644513960) (lf 16644513960)) (node (lf 8781695141208057757862) (lf 1153018272636338212) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3342661)) (node (node (lf 7674638256168252850316) (lf 138550948364346) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1035941177416278150) (lf 693636815382593548) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7584211047) (lf 972881985733853244) (lf 7584211047) (lf 7584211047)) (lf 3473785)) (node (node (lf 8486285992611741450374) (lf 1135009369000951866) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929465358) (lf 8560136005003482988558) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8523800631) (lf 819205)) (node (node (lf 8707709974640019669132) (lf 1135043453861691492) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122610245066907) (lf 122058542596190) (lf 122610245066907) (lf 122610245066907)) (lf 17249067257) (lf 138547525812310))) (node (node (node (lf 13624270987) (lf 136351119769646) (lf 13624270987) (lf 13624270987)) (node (lf 1548349) (lf 1022420481317765168) (lf 1548349) (lf 1548349)) (node (lf 136904835915977) (lf 8191291208715307974694) (lf 136904835915977) (lf 136904835915977)) (lf 3424599)) (node (node (lf 10805797005) (lf 139651802185806) (lf 10805797005) (lf 10805797005)) (node (lf 14027399365) (lf 6493992581253686394892) (lf 14027399365) (lf 14027399365)) (node (lf 1144045712428351662) (lf 7969930297422576746566) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3539327)) (node (node (lf 11879653543) (lf 112157703045196) (lf 11879653543) (lf 11879653543)) (node (lf 8781650092566125265038) (lf 84672462422042) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141303956054201) (lf 113258757996598)) (node (node (lf 131404458762415) (lf 1022431474018287628) (lf 131404458762415) (lf 131404458762415)) (node (lf 6376087631) (lf 127553416003676) (lf 6376087631) (lf 6376087631)) (lf 3326217) (lf 138546787418117))) (node (node (node (lf 1171471) (lf 1135002771931185198) (lf 1171471) (lf 1171471)) (node (lf 4094107697) (lf 124807321976892) (lf 4094107697) (lf 4094107697)) (node (lf 811051) (lf 140750240481328) (lf 811051) (lf 811051)) (lf 3318163)) (node (node (lf 1318945) (lf 16912449636) (lf 1318945) (lf 1318945)) (node (lf 13893197963) (lf 1153029266142167052) (lf 13893197963) (lf 13893197963)) (node (lf 811091) (lf 140753058463836) (lf 811091) (lf 811091)) (lf 94567060602924)) (node (node (lf 3959808043) (lf 1144027563506401358) (lf 3959808043) (lf 3959808043)) (node (lf 6107619411) (lf 1044923084547358752) (lf 6107619411) (lf 6107619411)) (lf 68727329235005) (lf 102263641997370)) (node (node (lf 7583703087) (lf 1022435872199081998) (lf 7583703087) (lf 7583703087)) (node (lf 17248805025) (lf 1153049058291286042) (lf 17248805025) (lf 17248805025)) (lf 3309863) (lf 8043564137036567134252))))) (node (node (node (node (node (lf 548871) (lf 112161729380396) (lf 548871) (lf 548871)) (node (lf 97318524526737) (lf 124805576835108) (lf 97318524526737) (lf 97318524526737)) (node (lf 140752388292816) (lf 1153018272367902752) (lf 140752388292816) (lf 140752388292816)) (lf 3457325)) (node (node (lf 113811198697611) (lf 1116988373153382446) (lf 113811198697611) (lf 113811198697611)) (node (lf 175925887434784) (lf 124809469476958) (lf 175925887434784) (lf 175925887434784)) (node (lf 2056429) (lf 1153029268558086192) (lf 2056429) (lf 2056429)) (lf 3457381)) (node (node (lf 2617548835) (lf 139653412798566) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921869) (lf 720658413281083406) (lf 44535388921869) (lf 44535388921869)) (lf 2007267) (lf 11678048302)) (node (node (lf 12550774955) (lf 1117012562409111638) (lf 12550774955) (lf 12550774955)) (node (lf 1728709) (lf 999890386808455206) (lf 1728709) (lf 1728709)) (lf 14020088513050138345532) (lf 1144016568994218042))) (node (node (node (lf 581639) (lf 7600977387255553949740) (lf 581639) (lf 581639)) (node (lf 1515577) (lf 124807321698330) (lf 1515577) (lf 1515577)) (node (lf 1892455) (lf 8560172043696106668064) (lf 1892455) (lf 1892455)) (lf 3473723)) (node (node (lf 5436219409) (lf 16643981366) (lf 5436219409) (lf 5436219409)) (node (lf 1630279) (lf 1044959922616074328) (lf 1630279) (lf 1630279)) (node (lf 7584194605) (lf 7674728341350577111096) (lf 7584194605) (lf 7584194605)) (lf 3457393)) (node (node (lf 11275640994) (lf 136347495727158) (lf 11275640994) (lf 11275640994)) (node (lf 1062962225558880396) (lf 855775198195269646) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8389566565) (lf 12482723847)) (node (node (lf 103915728511147) (lf 1144034160576069722) (lf 103915728511147) (lf 103915728511147)) (node (lf 1777865) (lf 140749837615160) (lf 1777865) (lf 1777865)) (lf 141304358887615) (lf 1135020364117164037))) (node (node (node (lf 109962438246534) (lf 9150620983040286703660) (lf 109962438246534) (lf 109962438246534)) (node (lf 11585104750433446281242) (lf 1022413883442593828) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 66527500755045) (lf 140750240383012) (lf 66527500755045) (lf 66527500755045)) (lf 3457357)) (node (node (lf 5972959257) (lf 13691027532) (lf 5972959257) (lf 5972959257)) (node (lf 7047028807) (lf 882787999732498444) (lf 7047028807) (lf 7047028807)) (node (lf 7449927759) (lf 140750105575484) (lf 7449927759) (lf 7449927759)) (lf 3416479)) (node (node (lf 2751782949) (lf 1135009369001164858) (lf 2751782949) (lf 2751782949)) (node (lf 131406606508239) (lf 1153035863346249742) (lf 131406606508239) (lf 131406606508239)) (lf 16712130791) (lf 1106032)) (node (node (lf 25841409253391) (lf 9372063008604333998182) (lf 25841409253391) (lf 25841409253391)) (node (lf 1126020317460381850) (lf 936857584211198022) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3416479) (lf 1117012563415990362))) (node (node (node (lf 9887652990688889487364) (lf 1116988373153005614) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12685107373) (lf 1044959919931719728) (lf 12685107373) (lf 12685107373)) (node (lf 1117020816129196200) (lf 7674674293757002055728) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3227993)) (node (node (lf 1319053) (lf 16643981398) (lf 1319053) (lf 1319053)) (node (lf 1663051) (lf 7674638245168773726220) (lf 1663051) (lf 1663051)) (node (lf 13577312605488510795824) (lf 8560262136579375169606) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 11543085063)) (node (node (lf 15637749925) (lf 1117005965339312206) (lf 15637749925) (lf 15637749925)) (node (lf 62127843434513) (lf 747685509140365344) (lf 62127843434513) (lf 62127843434513)) (lf 9445854497302006923448) (lf 9060614198)) (node (node (lf 131403384938639) (lf 124804637245454) (lf 131403384938639) (lf 131403384938639)) (node (lf 8523604047) (lf 6789194537325686030362) (lf 8523604047) (lf 8523604047)) (lf 3162383) (lf 138546787516421)))) (node (node (node (node (lf 1335431) (lf 11543543852) (lf 1335431) (lf 1335431)) (node (lf 97318457376912) (lf 124807187447868) (lf 97318457376912) (lf 97318457376912)) (node (lf 140751985574048) (lf 1153022670414479392) (lf 140751985574048) (lf 140751985574048)) (lf 3440943)) (node (node (lf 927837190414786694) (lf 9298194936729743179822) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 4765294659) (lf 1044959921273897028) (lf 4765294659) (lf 4765294659)) (node (lf 2056431) (lf 8560226095687728234544) (lf 2056431) (lf 2056431)) (lf 3424615)) (node (node (lf 11476967587) (lf 138555109113976) (lf 11476967587) (lf 11476967587)) (node (lf 51132458639373) (lf 104463672131598) (lf 51132458639373) (lf 51132458639373)) (lf 2023651) (lf 95666572017710)) (node (node (lf 11745452171) (lf 7517012054) (lf 11745452171) (lf 11745452171)) (node (lf 134154915823812) (lf 882802294054748208) (lf 134154915823812) (lf 134154915823812)) (lf 1153060609606975676) (lf 112157702848519))) (node (node (node (lf 1630343) (lf 918828889500385324) (lf 1630343) (lf 1630343)) (node (lf 66524279136297) (lf 1022413883174158368) (lf 66524279136297) (lf 66524279136297)) (node (lf 108202919607636519910162470) (lf 8191291205416773091360) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3375425)) (node (node (lf 14026940559) (lf 113262180548666) (lf 14026940559) (lf 14026940559)) (node (lf 98530627489893313900199942) (lf 17181728860) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389500973) (lf 8191291218610912624696) (lf 8389500973) (lf 8389500973)) (lf 3391859)) (node (node (lf 56628540203047) (lf 7600977394952135344186) (lf 56628540203047) (lf 56628540203047)) (node (lf 52232238784587) (lf 8560081961807954444302) (lf 52232238784587) (lf 52232238784587)) (lf 2023543) (lf 13825531982)) (node (node (lf 103915728511117) (lf 9372063002007264231514) (lf 103915728511117) (lf 103915728511117)) (node (lf 52233044189211) (lf 103364160094268) (lf 52233044189211) (lf 52233044189211)) (lf 140203773386943) (lf 119852807929863))) (node (node (node (lf 2885787659) (lf 102266258800686) (lf 2885787659) (lf 2885787659)) (node (lf 105016045559963) (lf 1022413883576811558) (lf 105016045559963) (lf 105016045559963)) (node (lf 66527500754985) (lf 7305703377987562766374) (lf 66527500754985) (lf 66527500754985)) (lf 3457359)) (node (node (lf 6107127819) (lf 139651667968076) (lf 6107127819) (lf 6107127819)) (node (lf 5973352521) (lf 6789095450437302304780) (lf 5973352521) (lf 5973352521)) (node (lf 7449731119) (lf 140751448555600) (lf 7449731119) (lf 7449731119)) (lf 3539325)) (node (node (lf 3288670245) (lf 981896875664425036) (lf 3288670245) (lf 3288670245)) (node (lf 122609439694991) (lf 720660612841209882) (lf 122609439694991) (lf 122609439694991)) (lf 13872496543863466164312) (lf 16912449541)) (node (node (lf 11142328842871013425166) (lf 1022401787203895308) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1567320846287716428) (lf 140750777139270) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 3547567) (lf 1144034161180262490))) (node (node (node (lf 9887797121270329483268) (lf 9298077843139431333934) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 138551150198956) (lf 124807321944120) (lf 138551150198956) (lf 138551150198956)) (node (lf 893027) (lf 7674692308155511570480) (lf 893027) (lf 893027)) (lf 3440987)) (node (node (lf 2214813711) (lf 14630649946) (lf 2214813711) (lf 2214813711)) (node (lf 6107521035) (lf 6936804511016068513804) (lf 6107521035) (lf 6107521035)) (node (lf 958563) (lf 8560262142076933308496) (lf 958563) (lf 958563)) (lf 918828887084204037)) (node (node (lf 8560118009301034123428) (lf 9150566958536455831630) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12396716465226405969936) (lf 104464343285792) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 1007707) (lf 138547525812278)) (node (node (lf 8781442908838841073806) (lf 1022408384407977998) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 140202699612367) (lf 1153018271965249562) (lf 140202699612367) (lf 140202699612367)) (lf 3490079) (lf 1135043454599921784)))) (node (node (node (node (lf 1597603) (lf 138550008840236) (lf 1597603) (lf 1597603)) (node (lf 3691405347) (lf 124808529625168) (lf 3691405347) (lf 3691405347)) (node (lf 1892579) (lf 8560136014899087638560) (lf 1892579) (lf 1892579)) (lf 3408183)) (node (node (lf 2214731791) (lf 12482723894) (lf 2214731791) (lf 2214731791)) (node (lf 8338874188302428700867) (lf 1044959921408114758) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859755) (lf 1153043562209460272) (lf 1859755) (lf 1859755)) (lf 3359083)) (node (node (lf 12013887651) (lf 102261292744758) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082885) (lf 972859992414289934) (lf 114912724082885) (lf 114912724082885)) (lf 2056371) (lf 1116988374160179246)) (node (node (lf 33538393350181) (lf 1135033558256894038) (lf 33538393350181) (lf 33538393350181)) (node (lf 103367511432038939215151174) (lf 140749300744240) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 14093884496544902529118) (lf 1144026464598868044))) (node (node (node (lf 598033) (lf 9150512896649229615148) (lf 598033) (lf 598033)) (node (lf 11511308765289750265880) (lf 1022425977802244128) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 131407143297191) (lf 1153049058693939232) (lf 131407143297191) (lf 131407143297191)) (lf 3195205)) (node (node (lf 11879587985) (lf 126456320278586) (lf 11879587985) (lf 11879587985)) (node (lf 927851487757353094) (lf 5903597691702104670220) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15906480301) (lf 1153043562746331192) (lf 15906480301) (lf 15906480301)) (lf 3408249)) (node (node (lf 127005338443943) (lf 9298086856935755857978) (lf 127005338443943) (lf 127005338443943)) (node (lf 52232238784527) (lf 828740402936217614) (lf 52232238784527) (lf 52232238784527)) (lf 8121147447) (lf 14630469637)) (node (node (lf 8707709976289488486564) (lf 1144040757645852772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 104576584825608357357895706) (lf 114361961201744) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9408965512754617893054) (lf 136348502523990))) (node (node (node (lf 10403029131) (lf 119858445107246) (lf 10403029131) (lf 10403029131)) (node (lf 9224227824150619963546) (lf 1044959919260631078) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66528037642313) (lf 891817190964641830) (lf 66528037642313) (lf 66528037642313)) (lf 3293521)) (node (node (lf 14698373275) (lf 13825343566) (lf 14698373275) (lf 14698373275)) (node (lf 14027399367) (lf 7231844329804901122060) (lf 14027399367) (lf 14027399367)) (node (lf 17114718415) (lf 1153035866970128452) (lf 17114718415) (lf 17114718415)) (lf 3441023)) (node (node (lf 7046832169) (lf 9298140910026889052236) (lf 7046832169) (lf 7046832169)) (node (lf 8191291231262545068174) (lf 882790199426842650) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 141303956283625) (lf 17046683655)) (node (node (lf 105015240155303) (lf 1022418279878557708) (lf 105015240155303) (lf 105015240155303)) (node (lf 69825364451415) (lf 140751448227920) (lf 69825364451415) (lf 69825364451415)) (lf 3227913) (lf 9060614244))) (node (node (node (lf 13758505101) (lf 1035923578652639278) (lf 13758505101) (lf 13758505101)) (node (lf 17047216314) (lf 124806918537272) (lf 17047216314) (lf 17047216314)) (node (lf 909387) (lf 1153024870511509552) (lf 909387) (lf 909387)) (lf 3195229)) (node (node (lf 157236471267354) (lf 15435874404) (lf 157236471267354) (lf 157236471267354)) (node (lf 13758980235) (lf 855787292689137676) (lf 13758980235) (lf 13758980235)) (node (lf 974947) (lf 1153043564356943952) (lf 974947) (lf 974947)) (lf 94564711235591)) (node (node (lf 3959791659) (lf 113257214672974) (lf 3959791659) (lf 3959791659)) (node (lf 14027432081) (lf 972865490509299744) (lf 14027432081) (lf 14027432081)) (lf 2056411) (lf 102263641784378)) (node (node (lf 1450033) (lf 124807321600014) (lf 1450033) (lf 1450033)) (node (lf 14967054497) (lf 999903581216423962) (lf 14967054497) (lf 14967054497)) (lf 3309861) (lf 95669054717996)))) (node (node (node (node (lf 565253) (lf 7600896322462261133356) (lf 565253) (lf 565253)) (node (lf 11437512781245968695334) (lf 138003608682590) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 107598678076773038304280644) (lf 140750240350240) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277113)) (node (node (lf 3288473613) (lf 14630469686) (lf 3288473613) (lf 3288473613)) (node (lf 11953940561512800755716) (lf 1022439175163199568) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1941613) (lf 8560136028093227171896) (lf 1941613) (lf 1941613)) (lf 3285391)) (node (node (lf 88255274378863047984037892) (lf 126450683002934) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323533) (lf 140747555848206) (lf 130306155323533) (lf 130306155323533)) (lf 9224480056518695862450) (lf 442373)) (node (node (lf 90671650296583557193433100) (lf 1144050653250650198) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1777753) (lf 972878684648833080) (lf 1777753) (lf 1777753)) (lf 14093884496544902529118) (lf 113258758176846))) (node (node (node (lf 1646727) (lf 981879284283686956) (lf 1646727) (lf 1646727)) (node (lf 16644513960) (lf 1022439171941974048) (lf 16644513960) (lf 16644513960)) (node (lf 9076843046387410583718) (lf 6936804524210208047140) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3227975)) (node (node (lf 1237126) (lf 139650460008506) (lf 1237126) (lf 1237126)) (node (lf 1035941177349128326) (lf 720658413146865676) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8523751535) (lf 882808887232200764) (lf 8523751535) (lf 8523751535)) (lf 3187075)) (node (node (lf 1035920284480454790) (lf 981886980865081402) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100949364644899552838074382) (lf 891817189354029070) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7986798679) (lf 1106020)) (node (node (lf 8707709976289488437388) (lf 1144050653250650212) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122610245001371) (lf 127556100735080) (lf 122610245001371) (lf 122610245001371)) (lf 17249050873) (lf 139646433148933))) (node (node (node (lf 11476885643) (lf 138550143057966) (lf 11476885643) (lf 11476885643)) (node (lf 4094124077) (lf 124807321878576) (lf 4094124077) (lf 4094124077)) (node (lf 136904835915945) (lf 1153035864956862502) (lf 136904835915945) (lf 136904835915945)) (lf 3473751)) (node (node (lf 12684894363) (lf 14630469718) (lf 12684894363) (lf 12684894363)) (node (lf 15638012101) (lf 1153011673955860492) (lf 15638012101) (lf 15638012101)) (node (lf 62129454063665) (lf 936857580318883910) (lf 62129454063665) (lf 62129454063665)) (lf 1105925)) (node (node (lf 12416524455) (lf 1035940071998275660) (lf 12416524455) (lf 12416524455)) (node (lf 8781650092016033906830) (lf 999883789738688538) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9445854497302812360920) (lf 9060401206)) (node (node (lf 131403519221903) (lf 124803965747212) (lf 131403519221903) (lf 131403519221903)) (node (lf 8523604059) (lf 17181098076) (lf 8523604059) (lf 8523604059)) (lf 3178765) (lf 139646433263621))) (node (node (node (lf 5301739535) (lf 981880383795314734) (lf 5301739535) (lf 5301739535)) (node (lf 4094107681) (lf 124807186972732) (lf 4094107681) (lf 4094107681)) (node (lf 614443) (lf 7305793455477668479024) (lf 614443) (lf 614443)) (lf 3514795)) (node (node (lf 270361) (lf 17046683748) (lf 270361) (lf 270361)) (node (lf 14698504387) (lf 1153035863212032012) (lf 14698504387) (lf 14698504387)) (node (lf 811059) (lf 1153049062854688862) (lf 811059) (lf 811059)) (lf 1116987273641295877)) (node (node (lf 3959775267) (lf 9298276019115222040654) (lf 3959775267) (lf 3959775267)) (node (lf 1794259) (lf 140748227002400) (lf 1794259) (lf 1794259)) (lf 68726792364093) (lf 1116994971229945914)) (node (node (lf 7583703085) (lf 124804099964942) (lf 7583703085) (lf 7583703085)) (node (lf 17248755921) (lf 6789149504627947126816) (lf 17248755921) (lf 17248755921)) (lf 3326247) (lf 9150368781461153497132))))))
set_option maxRecDepth 524288 in
private def p23151 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x160c12e8d089ae312fc0e1812d0b3e21740f281ff09ce0d841f4835a98f315e430986d90b96184436b85c90cba1b542e386990da217443508417097e15b40e1812d07be0bac2408171093a31e448784b5102a167c42e81e503fe139c1b08359054e239c1be839c98f30bac2b68a68985723ec25086130ada0b9c24482f105f6232c47883df166229a44874b318a5a15e4596c26b0b2529a636a85c70cda1b442e886c30796160427883b28c2712fc307c56d0b31173e0ff84e6885f14e420a84bf0ada04b46c985988397035c46583cb11e1070e24181c302b6072c487815d092610bc25784ad102a232c03c81b889eb35ec368442f8906070c0ad81cb121e139421789111af215ac0ae84bb0926166436885d10d86160c12e81b704ca2052272c52711f510be0e1815d008a01043a684d709b2134446c890910ba050c0098017011a0ae421785a703fa020c598442f9212136442e84d711b207f45968c79067231f42d28c7a8663173c30941cb8906124c0e181cb102a09b4615432d89b623620e5c331039635e448841cb866213d447d84ab082612ec09684d709b2134446c890910ba240c0b981fb1b1a072c305860d0c1e17442e385c90d421a6434784e509020cb421741cb89b2217426b88d9097604b404181ca8663070c0b088fb0956104c0ae84bb025a35c448884d709b2134446c890910ba240c0b981fb1b1a29a4216868b0d1a1a3c2e885c70b921a8434c860f09ca120419881ca9ae324242b681c311f612ac25d81ff0b321b4436c85d10b961a8430884e31ae2111442e81371205365e216860f1b0b1aec3474d71838612ec2498483025a167c40a8c2b04d236122cfc17303f607220e1c12d1ae2070c478859f10ba04e426d84d911b224441ed8d969b0f361c2164d979212240c29c84150976165c6c9c6d70b921a3c2168d8d888a23ea2cfc1c10b3e24443a684d10281360634886a90cbd167e0e188f10ade04b46bc859f07a60f6c46c84d3120624240fe8415097612442cc86d10dae1b642e885c90b961a843478611086207240e782a708e601f41ab836109cd167e6b88d79038623c42b7810d097604b44848d8d0b3e11fc6c04d8d9212070425d8493090636342cb86d90b9618440e48173102a06dc0de8d8f8166083a6c6c493090607dc0fd8d929af314f4453459f84ba070c478856f1ae2043425d8493090604b46bc88bb02fa167c36a86d90b8e172c31186990c2209140e484ff03ee12046c6881504da06e44878079095a232a6bcc1c311e2099c40a812d0ade12ec0b98d789b1b05cc2b78d798b3e1b642e5861103f20722219c0790379070e6b88013097604b43a68d8d120610cc26a84d309a2217448488d91222229c2b6853d1b1e0f4c2cf86d10db217442e586a10c22193c04880c301062c746bc81d109be070a6cac2150489070e239847f09ce070c19e4d8f9b1e229c29e856d0976167c36d85cd0bde0dfc248848f0792032c04180fa9b1b36342a088a69b1b23ec6c6890f1212128c20a8d71021a12ec09684450a4e10b434585d10d021a843618421094615ac25d84930906160c271825d032e07dc6c9c1b71029363620a8d71022a12ec0968d8d085a23ec6c8c4451211363634785c90dae36326c7c3e111cd363625d8491091e1234241837f0a5a147c1e0858d0b420f4c6c5c9110b2f15b42cb4d718e9a35c26c3c56d1b0d3626296858c9b0f1a3c2e486d70b2d36062cf86d90b9618446c04d859176360e0be8d8183fa07226bfc3b50b0e35f63358d7b8da61b0a6bcc56d0b3e35d40e74d778d5218426bac6110d521b626b9c5cb0db216726b8c13b09aa04fa34fc02d027613546a945d98d3e17626b7c291057135b60ad810d024d356e21a82db1ab510de20b8437093935ae08681249ad300bc14982f1056d359e1318d209863358c24e857701b130ae0ae815b036d309e6b38c27059230c2610cc2118560b046134c21858e0b346104d6785a20b346114d6585aa0b5c1904d638af2061c24e4d59830635626adc02d1ab53586016815f008d357e13984d904ed0efe1df849c9abb060c25b82f50939356e09f80170575356626a81ee986730dc26f8c329aaf105c2ba85490a3d156e171855b08d1355636085f49aa7056c016810d027d3546016815d0281353e2058407020635361ba80469a9714041dc4d498ada14f42cf4d4785c6011a237c46f0b121b0c2e886210d5a091423e850288df11bc2398503048a351635886bb0c49349e1bf857707d2349a6a1c6d30c4135062b682150a7a092c69285989a7f171c36a4d019a020f2269ec4b51a7715cc2c94d398ae609b42c94d3786fe0f0a69ac57705ea0f1a699c56d09960bb42cb84f9076534c60bb82489a5f1b7414486338b9e18ca696c0d1049534ae25a85929a53161c23982449a4f0bec1e04d218ada34842e886c31a3e188c2e386d50b361674276846d0b05347e12384f31a3d349636a8d238d8e188a690c56d0c421b4412384fb0b35347e12484730b0534762b6866b0cda17442e386c30daa160423685969a37061c12b4d198902345e36a86c70d31345629184ad0b0503060608b1a9a2715bc06882489a2318bc687c6d30da1343625782650b0d342e29685929a13035c683c3c70a3a0962682c37f078d340e1e38d0187060062231c293057d1186230804508c5) (q (ReplayFast.packedGroup 6 0x32c2b78579076234cc13589090b263784253850b0daa096447d85c702e2104c34c84809a6729942e04c1d8af212ec26584cd11b221741788bed831a1272532c0c1019615bc6e1874d0b7624244878de5094617b442e81fd17da0f2c1d888cb183a2054105826502e62994240869718f717443618c38983b15e40c38267096e095c12c85a70a36086c0e1849c97db370c3a68dd08bdb15e40c6827109b216dc289825a818315bc6e180c104ba17b448885bb1212243c2518bed1afe161c36185d10cd60edc484885d03fa370c5558c91041606c46ef4bed92120f2c4658dcb17d917b62ca80c11bd234ca134cdb30cb90306060856f1b8615e413489110bda243c6858909096612fc4658de105d62fde36a85c70cda37ba2f6c0c11bd209a607e8dc30b7637c448782690bda061c5fb83cb119601e421981bb02c6083c1bb840907120ca25fbccc504fe08ec65945ed9b8637c42dd890f04d208ec25b88cb0796331413f8cb284d3242442e81fd17ed03066e185ed04d216ec484890f0796232c6e58bed1be2030425b8bf697db370c3a6826717da09c46e34bed9b86082c63d824f17d903064848dcb0b76243c6e18df10182061c5fbc8150416099463940c19b8637c442e85790e9a2fdc2d38dbd093a0bc417b88d90122020c0604bf7983a036c5fb4df18af2063413884d904a6144c2db4dcb83ee07f40ff885d102a06341338305896e372a134c5ed0af224446f4890f12120c140ff881504d212d468543058ade12fc6f086d50b8e19b436885d10d42370c1358deb093e12cc27388cb060a37be1dd8ded86fa239a6f5c5791a1537a62bd85c09bc7061c1338dcb80f206ea2f6cdc31bc6243c6e585c70bda03da6bfc56f1b8615e40c6827109b216dc289825311ce09741be8d7e9bcf1b4c3354de58af212ec25e84c3120621742a482710b6d367e2b783b7076a11dc6cf4dcb8ade19b43628dca9bc715bc6e185790b76244448484bf1bc21b542e3866d076e0bac46584b3165937866e1859c9bbf0b9c1768d6309ae23626eec56d0b39376e13585791bb314b42c74dd7899616726eac2891ba71b1436386309ba302fc5ed4dcf8a7a166a6e6c56b0da21b542e885c70d8619b46e5c3b7076a11c427885809b8f030c5de420d87020062105c20d0082082a6e1c8e71b8e372447882fb1b8537261ec88e69b8f239c6e383d911e1371e1e98dc581ae15e41e24dc387c623626e0c6c30d8a17442e3860b0d46073c271812d025e110c6dfc43b120536f648488a710ba1d3420b841b11f6240c0a18461025e111452b4dbb89ca16026dcc0d711e136de0fb84e69b6b15b429e85989b671aec36b4db185fa0be400c4daf8ada160427a8dad8ada14e42628598886310542184d7185e235c26d5c4f50b0d368e13885b29b33105c20d813c9a3334642cb4d878cd61a5c1d984fd090134fe2e88697090119ce24081c90d321b1c30645cd8b9a19ca699c26b121d311e2bc825901960eec2788433102a09942578582965b14b45964c2b87b615b461585810d86174433586d11a6530ae1ed82ed099615b427684f10b2e06dc1d945c98d8e19b22cfc30105e70bfc00c417b9ada05ea0e1c2f705e600620dbcd3f0cd905ee096817b036e061c0c6881510ba12fc2b683e70b3a35d42cf41b782f612fc2b685c9102a30ac4658363094a0ba40e188f107b610442e886a10d86139c0fb81b7121e29a41e5859709da16020dbc269096a06da208c6d10c8d070e0bd83e71856232c25285c9102a12fc2bc81c3025a10446238d6311f612d448785271a1215b412e85830d8a34fc3234c479856232c252817b06c6172440a84bf0ada122432386d10ba21a8436184e703ee06dc12e8269188d30ae2e48815096e099c21945c982f612fc1f38647185635e42e44c2b882623ea2e4c17b1856232c6cc88f11b4615e40e1812d07ce104424e82f305ee0bb447d84bf0daa171c34c84a70ada12040b9885d0dae1724347812d0e9a361c4818139003136a625386d10ba21a846d3c1ff09c5361e222842c882312fc208841711f6240c29c84451b0d36966c286d69b47232c1f384a7097e15b432384b3121e1b442e886c31b4309946cd4d9f89f2165a6ccc0d71b31367620c841b0031366e2598c469b3330ac46582f50af23412615c4a7097e0d8c0ff84e70d42174436883e70c8f35e42cb45f58a760f842cb442f8d52191a0bdc1c30af210bc0bd885d031a15b425f88a70a7a166436b85c90c321b442e886c3185604b42fa8253042608922fac85d031a15e446c8903082e17d42b6825d04d6311e4878c3989ca160a2fac49f094a127417888ca82f735e40bd45c58d8a1b1c351417b83fa070461584bf0b2a15b4096874b0e92166436886d70db217442e485cb0d421864308859f0392073c40a817108e605ec27184e705a2026c61c8153023a17d42e285d5007236644534c399872311c0ae820f0b8202cc25a8269037930ae61588d89b3308ac1114c2b9af230aa6c9cd0f0d4131e636986a0985710bc4818417097e15b42bc81c3025a184c36886d90ba2172c361861111f612846158c79119635c440a859f10ba063424e84b3121e149c6c6c2650b0535c625b8d6298f3128420986130db2172c30886d10ba21b0c3508417038631e44788d71102a061c250856d0af2127425a890f0a4e) (ReplayFast.packedGroup 6 0xdfc060891102f622ec2b68489090e0f041e383d301960fa447388d90a76132c2cb86d50d8e188c061890f096a205412f8d308187122424383c107a60f1c06580c1122205ec45d890907d2236426588e70a76165c36b86bb0d621b64354869b0c9e0fe41fa856d093e1d346b38d21102a15f425b88fb1196104c17483630676120412185030722030c5e840c1818223c41f580c117ef23c41bf8bf69873032c1234bf78912121c1e045939a861b0a060c0c11176164c2dd890f0b8e1b0c36986210cd609842e84b2d8ae236522e8c57101a2344c123847f1a95171e2b8849f1b75164e06088bb0ae2127c2dd890f04c20f2c46584b71b36205436181770da6188468940c1893e122c24380c11b860cb40e585a9121e23c42b585930796232c25b83ed102a23ec47388d904ca104c293837d05da366c36486c30d761b4c358866b0776032c12d8213114e150c2814593865a243c2b581cb11e2370c24f859311b20bb4473837d1b7635f41d9459387da0302196c17b122216ec6ed41cb82f624441f58dbe82f7072c33685c70daa05ea0e5c1cb02f705ec4878dc31a56239a0e5c5931196072c196848902f6243c6e185790962341447841cb82f6243c6e180cb03962fda2e5c539098a165a0e5c17b121e072c2c9c32d093e05ec487856d096e20544848265097e366c27a8de089fb02b4045432d82f6243c2e58b2d0b260cb420b88fb1206149c2548dae865b15b42e5825d165a164c61c88f11b8615e427e885d031a0cb41d984f909e205ec48785850d861744368859a987305ec48784fd10ba06342b68579188e374436885d10d8637da2c9c5790b2623c461c8c7b892a14641e34c398b2623c40bd890f09fa21740c68579188e374436885d11872128c4844c478976132c24e82fb11b130e62c988f10af21a841bf83c705f60bd446c88cb0996099c40a890903fe299260ec2ad0855164e12e817b121e15b41e588cb04ce20542578593183a378463d86d097ef36e46e68d9e8b97172c596c0cb09fa21740c6856d1b8615e43a680d701a623c46ce832d1bdd1b16285821b071e184615080188b9705ec48784fd10ba06342ca856d1b7e370c2bc874d04b2146c10d88a71b9e37b447884b11196070c24e84db07e105ee2bc817b16590cb617382ed065a12720bdc26b09fa21740c68483090a122424f84b3096a232c484881511f6172c47882eb0c2205ea34cc44509c5184606584bf0ada370c4538bf71a9105ee0bd84bf09fa21740c68dc30af2096428988a703fe36ac6a445cb84d615e4684459d82d208fa27ec56d1b86133430884fd04ba15b4362826b04ce30e448744fd9b4236e4266856d0af213f4487859d0b8e1a646fd459d899a15b46e185ca89fb13f46d080cb099a370c2b68dcd0b3913f6266856d1b8613f424f8c47121e0f2c46584b7102a23ec293859d0da217443618d8c988f13f4266856d1b8637e434c86118b8e172e36a859c89fb15e427e8d0b121d13f66e18da10796232c6b9874d01a636746f580cb099a15b42ce86d10daa1b642e885c70b961a0435086c30cda184448483cb1196370c3a684a31be60c9419482e703860a641dd821b11f613c427e8c47023610926f9c4a30af201e440a817303f6138c0e6808311b20bc447d849d088a134c4814d73899a15b47048d730c9d37ae6d0874d0916126c0c881931bd6243c1e588cb00320a8407083269bd7122c6f54da19b4237f44874da19bfe37cc47884cd038216542b68dbf1b8615e41e588cb0b3a1b4436c85d10b9618bc361864f1c12382c6d080fd1c0209940fc82889b4316542b680ed00f2381c40a849f1b41382e2bd85950b8138261b0837111b20bb4041833c9c0f103c1c483f11c0b0bc41904e0385be011a6ffc4cd038216542b68dc30af2167436885d10d8637f44878dff1c0320540c3827b04ad37fe2b684af1b7537f66e184cd0ada167436a85c70d3237cc47885791bf7342c6fcc49f096612d4465881511f60bac0b98413090137de2c384ad119637d617a8d049be71d346f6c5791a060964683821b0b3d379613585790966342a6efc5d90071340e2bc849b0322064c6814dd18ada37826e5c16708d130e640a84af1871192e34c86c70c95371e1be83989b7f03046e1874d01862f8a6dec57904e216d26d9c51304a535fe25f85969a6f1a6c24043b181ae0ec2695c56b0a76166a179c5790a3a086c17983c8966315e459883c2998b15e406b83c50786126c598c51d04b5030606088f101ae03041d888f094d3171c3624a6586c6139a1d8c5791a6d030653280c1019615e41d8818704ce09642858d2b0b8112c62b782eb095a29a21d8c56f1b8620541d888cb05d612c46bf8b31198935fe40a83b1119612c42b780c10196299448885930af2120c2458d7f04d6242412c88fb097e05ec0ff85131bc236ae36885d10d42138c22184451b7d35fe40a83b1119612c4175856f1b86331648783cb198a09742c386c30ba219ac699cded076533166e1826519890ec62b780c10196299448888150b260ec425985c08b27370c2bc8417092e146c47d890304b212ac29c84c504ba09ac2cb890f0da2149c2e886c30b050ec640a8a6512220304065856f183a0ec42c9890f095e09946d58de08b27370c2bc826b1212164c6e5850b192209640c6820a876329944888c1d0182))) (q (ReplayFast.packedGroup 6 0x2fe01580be887f105c21f443d882e10f221dc417087510e620b843884a715e412942558af2095212bc57904ad09662bc82588b2315cc2c8458d8ae616326dbc0291b6d25062b589409b3315dc6fa4c7b8aee31ea56fc02d1b31170e0208464832f066c0cb8ade8017170c0054dcd8752159a6e1c283186d36ee6dd8be49b83022402d8dbf80ba12726ddcb9709be2f5a5a6cb4d01de2ff2424c449045a32e2400c84903fa07fc4004849912207e442442958576106414a851e9943125c24a80631b39306660c8ca1050631da6dcc4c5085936de05783411b5d354e0c180af016a07bc6a981b89b67141c287855e9b5f01740454dab805200b40f749418ade15c44a0496987ce0f944b44569830e099c06e81ba8acf159c28285689b470eac0234da18a560dfc28f4d9f807a003c0934d9b882a13242a0812f085934162b58d049b2f149c25485838ad6160a303c6a90c0d35ee0be8b2c8b0b15ac2c24d058b0635ec682464f8d52193a6cac3d70b2d363636786330509362e10e851e9b1305dc12f8b2c9a8b351428141cf899215040978d97039d182e369860a9b0f051c52b4d3383aa076c12d406f807234cc0374d819a8618ba347c3a90abd193634786bb0c991a1e35486869af315d42bc81db04f135ce262842a8baf1acc2eb80389acf1a1435d86c89a97075c09e46af8d8e1abc2814d338bc21752698c2151151346e11086d70c331aec30c46b18d761ac428146678d66199a2f3c6bf0bcd346629f83971b0210aa68bc6530bc31b042f04d11816e011a05cc0b9008d342e13088b49a130e942ecc0390bb219a2663c2cf018e0e941b786670d66195263ccd11050930e60bb826304912fde06483988da315cc685462b849218ac1dd469b8aee135c17d85b70a220f0234bc29505220e3a335c2671a35197610d81c28c9715d426c8da28c5718ac31a86748c8f15d42a484d10b6516662b88dce8823150c11241cb8aee36220e3c17702fe04720bdc5731b1103060608411117605ec6ed890e82f7071c2cc881504ba072c478856f082222ec0bd89111b7e030424f84870906242432383cb1196366c1f688fb0d96236420986a903fe0bb4260869b0d4e138c240844502e6240c42e85491b45191e0e3825d039623c42b78411117605ec4888dbf093e161c36186d30cd6191c17686908c8f072c478856f082222ec6e18d328b33104413388ba838f072c478856f082222ec0bd89111b7e370c060849f0916121c24284830b8e09c42d688a710ba24240fe84c30c8e099440a84b711f6232c293859905d6160436486c31b821aec36986190cd6361c1d981c709f214041124647882222ec0bd89110906121c24580c10b8e09c442e890903fa072c4788cc718ee0f2c10584b71195171e6d985b28a5f1aec32e41cb8822072c45d44118822243c25988cb0b8e23c429782e911b20fa4368452f8b8e23c424484870a5e0f4c311452f8822243c48488fb0966232c32388d906c6130424f8413096a20540bb857109021a5c36986a109c2111448184430d361aa436c84850906192c15384390a5e15246c546478b8e23c4208890f096a20540bb88fb082624242b8849f0da20f4c1f78911097e120468b86468da3171c5fb462386fe0f022e3c8e70822243c25988cb05d612d440a817711f6104c4848571093e188c48886d10b8e236426083630902138463c86968b8f127c2b88411121e242447d8413096a20540bb84b311960bac311891107da171a368c5c707a6104448784b311960bac25a881502ee23ec20989090ae2127c242848308861114481854908720a9c325869187da2362325c4c106c61204325833a8ca319fc32845c791ce104448784b311960bac25a881502ee23ec20989090ae2030424f84870906188c48885b10b8e152431389030d5212f469b4623897e0f5c29d8d188b8f104448784b5102a05dc2b888a7042a097c122458b8176011a237c6350c55104623783d30822205425b88cb0ae2162c48885990b8e1b0c369866b07d623c417580d1076d16661e583eb11e1162e23783d311f6149c4848571093e12fc6bc85970da21b4c36182610b0511be2088815096e232c2b8846f122216642e386c30da61b4448484bf0b1516661e5859906fe23c2237c26108dd188630d85898d521a42237c411102a12dc46580c1090e120c2d885110b32229c10a88e70a5e23ec2938571093e12242c4846f0d860df436988f10c4230e41e445998912121c1e583c111e110462b8849f0912121c13184110da61b0c2cc89110b8e366c46583cb11e20dfc1f583c08b33104436986c302ee098c2b8849f0b0613b427982450c5618d448486dd097e1662208c2630c4205dc59688a68187085445340c192120304488817b117615b424f86230da21b4c36184110c461b4436986c311f6104c36c86a90d36030448884bf018623c40bd88bb0ada127c175848102ee205425a890f0796171a311c0c1122212fc2b6858b9af21662208c8cb096e12cc6cd881504c6243a061c0c11222127c24484870186188c259858b121212fc1bf83c107a6104436986431a4e232c48488d905d20d8c188829907ea0e3a311c90f018224440bd88bb0186171c36186d30c4534163688621188f15b42cc84fb0489188e1bf86d1018224442448487078235e42b683d30b35090e1b08db68187) (q (ReplayFast.packedGroup 6 0xb6c15e4ee5890612441924e8b896e3a2a67fc4df19fd3b8e16385d69dc301141074ecd81523b3276fc111024d0d0e1a182b68be704d42ee85f29dbb17842f44edb8096021276cc0550152022a623cd0f1a86311a76bc6310c5e348c6878c4689ff15c427b867d0c4e1b6462344f789ee13fc76ac60f1da734941224ed182c6049a767c8bd04be205a766c05500f53b2e1788e4c9d9319dc2a84ec787ae3472762c5370a6a2492761cd67083d3b0627d82449d7f0b3c5504d79815a076c6bc8cc69d7b14e46d68da50d4d3aee0be81cc9a0f0b546834e198a7236b470c8eb98cee1b5a75bc10702393ad60d681249cb30994130880484ab096472c82549d6712bc2c34eb18156023a757c4d309393ab624582589d5709c40c6864b0a26096a754c25504ae144c24985b29d4f063412d4ea58a62166a2e3c2710b8d3a8e25685869d4305cc73c4e9f830e099c1294e9d8db61b346ee859b08da13b42c046c784c21b1a74dc2e508d53a6623f824a9d2f13ec2cb4e95899a3772749c5290ac53a4629986b09d1f060c0dd4e8d830607c2745c18309391a3e2a2868e9d13058c1074e8785da133c19f4481845a154a198c33109013a1602a8018839f020c0e74e838a8e1102310c541025e366c310821e9d03064c12b4e7f888610ea73ec2ed05d6252a73dc6770aa539e604184cf039939de10a84109ceb04b42204e73893606ea6e3c5431b8d39c61768083099e0cf2737c215048d39b60af81408b8f13640c685c69a27350c6f38d1308fe0eea735c1f905090ede6be83b69cd30a841c74e6787ce375a70bc2671c2d37b606b8dec9ccb0bd47264e6381ae34d2730c4b51a71397e12f81770491397612782769cb7061c1294e59831a09ea68ec5310a46347272bc4a90a4e160272ac1930419394e17a86229ca3188c24481ca9c9f152426885b09c9b12dc03c83249c9712bc13285829a3b34741d9847108ee160427a85969c9309a41cc46358c6a1952723c443054e10e2722c37f071d390e27a85829c83135421c4e3f825a0a9c2204e3d85220ada71dc5830b26091a71cc0e9081d38de2688549088210e40b0846a9c6b040c2074e3382c204ea718c2a5071d38be31c829e9c5b17241d94e2b853618f401c4e298a4a107a713c6bf0a9e389632d86b49c4701640444e2194d21ada70fc371080d38762948db89c3705b42324e198a4a111c2a84e17830e096270ac16d08d11a4e0b482388cc30df434986610739384e0a685d69c2301640484cf999f233fa707c4910781383613582729c130ab45e74e0780b213f2700c059011537fe1b882f106a937f626c8dfb8a8a16c26fcc2f5078137de17d86229beb13642da4df3895a16026f7c4b302f537ae2918dcf895a0f2c6d08d7d0b013706057808e9b7312cc2c64da186fa0f2c6b9c2eb0765354e26b83ed0b61352e0b1812a9a6f05ac2324d3385da0eca696c16b08d134a62a28d1f89ae16c21cbc52f072d3466056808e9a1b0ea4207435789220d5a67cccb70a9a33e2683c2910575002e00585d280df006c037462b8ae218aa680c56b1a51331e0148dc09873081c6a94c1d882a3462369c5771a011b1e2b58d1e839f10540e746c1814a331a35fc53f1839171e2ba85c68d7715e468346b98ae234b2359c4151b711ab62bb8da08d5315e469946a7882a35ca34ec02d1a95071e00e81c68d1715c461c46858ad63432219c4b708651a0e2b68dce849315c4124441f8826107a215c4150855047e00e811e82430074090411d803a047214dc01f05350a7600f829c80d7006c035406d803601b2033c01b00cd01a600d8068810b008c0424133804a04ca09ac025026904c60128130853f007c14f42b1804e0ac2157c027055d166e2b6859a885b1054216467f8d8e1a0a281c6d30a05196e369868a8c7f1b4c32d46158da6185231cc6b30c7117ee35985fa8c6b1acc31f461d8c6a18722f8c6350be1198633f86608c9319fc32445ef8cfe17ba33ec6a91a6d19ee35486a68cef1aec35c46598d761a12316c62d0cf518f6316863c8c8318b432c46378c5a19022fec67d0bf917de33e85f683031b040c046018d8219da2fcc6c10c6d002e35f800a8bbb1afc2fc45038d5a140a240c69d0901060630081808073177401c45db8bb600e22eac5d50071174e2e980389bc7046c2124de187be034412385010ada092423f84fb08f2165c6ecc6d50cdb1b1c33683ba9baf15b46eb42458ae20912125c5710495091e2b882468b0315ac2c045878ad6161a68ac56b1a290ede2b783b6877715bc1dd43b38ade0eca1dac56f07690ee62b783b88843104c21044238826108a212c413084936be0148dae89fb00a427e4dd1896e378a335c5790cd51a6e1f7869a9b7b13646de469f82b61a7a2b9c5731bb135be0178d6e8beb132c2fa4d6b82b635aa6adc1611ab5156e0b6855a827700b409d413d805a04f209fc02d027d050e0168142857700bc15d42bf805e0afa15cc02f05710ade01782b6857b00bc15e4463805e118a2d9c5750b6516d62ba85b48b6315d42d845b78aea16da0a0c02d02810f162bb83c4878715dc1e1425b8af2096a1e4c57707910f062bb83c0878f15dc1e346238aee188a2c7c5730b1d046620d8118852f106414b408d80520232048c0290121110620b8440811f00a4047408980520222045c0290115) (ReplayFast.packedGroup 6 0x10c62c484309a570f946954fd387be166a7e8c3df1bb938b66ca837d07ae38b436a4fcf88a2128434386070cf63c1c0d1830b09d53f366bb861a8663133c0fc817306613f2e1ec8be29f930854068837d1a8a39ba27dcd970d86350c6878527095238ec12484fb08f2183a7e3c4511f1525ce26189729f8b0e0c7a183c5060200621c1c38305fe0f027e1c2f500f23f0625b83269f1714dc7c543b785d60f2c1db8e569a9b0ddc6a64fbf89421144343867b1e0e0c242704fbd9e0214c413e8ec886630bb41988e789d9311447648f409e0312fc2508f4108a23c026cdc4471b353eee13085830d86350c29e8b2d08f2390a6dfc6c308f236fa7dcc3df01a237742cd847908ee13e43154fb785b60ada34cc1fd0d313b2e1b88eca9da312dc79b8ed103753ed626681fd1a5e377278ecf1d09c53ece75c8f409c87390c3074fb1888a366a362c51d0d893e9e2518fa69eeb0b047ba4f6b807a3daa73dc5311cf5389e29f8e268cc30f743304295805e0a52791c53d1e4525ce2518972869b097c1a64f1187ca03da27bc4cb1e2111d623a84f69c6713447194faf897e36d20dfc2d3037d02e601580b89deb053477a468f8b7a1a3a0d6c0b303593eb61a48dc080c70bdc0314fab82ce3dc275bc1471d6d3c1e2508f069b0f12146c346bf898e1afa76dc0951db53ad60b18eb48d6714e435946a78a721a9a34ec15d0d39079e05481e69e1316fc70e415b82b63c22777c5491ddd3ea625986d09c7b0b5471e469f821a1a7a6b7c2d51add3c8e7918b2c9c671524719406180c203627d3ce431b693e2e11685509ce30f747384ed584da16426dfcd430489195e23684731da906b60b181ad042117f60b5846a8ba70b3c05385d2871b12cc69d413585b60adc7c5832b084e0dac09a85fd0cad0e1e1c3838d0a3d079e02a8ed909b6022208fc14d083a041c08f418f831e079c6df4fa5815e0d247004fa389120d6a7d0c4db06b13e7e06485d6837f03240df4007803e18e42eb800705353e760568e229f37124c24d835e9f3338dc2304d4782d6351a02fc06100be1272188c4ad05d60f2c1884d8184be36026b1ce171ac63e5e0698d9c93171714273497383fa138a4b5c97312d60f744c5497387c60f644b941f38aea13642d8850f093907ae0f9849303d5073626181cc9f2b122c69d4f938daa348c737407387ca01ca7c8c6cb0d0e1092781c4a11e0501ce34180f70bde1b6a031c0730312018a6a0c17d1a813076156844718393e1e2f08f869ee70adc7b982ba9f1f012c04a80689f1b007c1648dde837f15341d241b5836a122c0df434385ae0d0a7c5c2db05753e26050830b00d13e1e02680689f0b0dfc1e3415f82be08e27c1c48906bd3e0616c82b69eff0dfc1e145b589ae16d2771c0271dc53df6088821c9ef700340234f7985860ccc1b54f77861e01a27bac027051e38aa7b9c4d3087506c60d8820a86830d041a5849c988f148c2c1434d82ee311a0efc34d06a212720d2c1d503be12720cfc19f08e606927b8c2df08d53dbe1a78dae9edb051c08381209a8f02ec6a34af195e209fc57b4a6d9eda29741418a6c9edb09fc1408a5a80b301646ce4d87892e361a7b5c029007607d410749fb812e27ea6c3c1bd1eca06ea69cc4df14712a3e25a85071a712a2e20b88f711f6112447c4a4b95162a3c1648aa0948b29146c38a4a9ed302a402a80889ecf01340334f6588363b427b1cd91120529160a9814d14892a2e16882cd1515295e04e80a513b9293e5278a670292295a527c157029a293a7a8c2d91ea13d86020823e9ebf137c5314eaf89423aba7aec8f9088e24027adc41b1e953d661a282b89eaf009c50a4f5588363d4e0b381269ea3105c20c82ba8c7b00e431e829e9e9f35b40f64f4d8bba174a7a5c165024d3d260b682389e8f015c6ce4f45855a2a5a7a1c0d500313d0625f85310c1d176605f8b1e874717641d14f3f822a087279ec15f027d3cee0938d6d02ce10ea79cc21b0322094a719c4411c6610e279bc4b703793c1e2928f069e6b02ac7114f3385ea0f12179c51d05e51b4e24d819103261b4a798c37d077539ee341822d1cf61b5a73ace7504451afe20a86be9afb14741de8d0304b534ce2c08d7d1a653cbe33d8da69e5b392c2e28da69c431604710854e9c4f130420a84491c4d3cae32d86c29e531b2c33d84e085e70f2418082f29b2b14ec6ca4f2788a2153a792c0d116c53c8e23786dd0c1d3c8622284bd1b4d3c7e307847904893c762a88f1b8cee1a9278cc1ff0341369e2538da69e2f0fac2d84f1582ce04aa789c4bf09fd3c4615685f507c21b64787c64f06753c3627984ed09e2148430c852f04420e64113839f0ac536061168d891b020a12785c1ff05093c26086813a9d5f12fc29884511d5e183a72ac51d1df2395412c4e0586e23812780cf010db119fe33f86a29d933b2436b4f059e0a1542783c451083d3c1633f86b69e07111420f4f018cf6138a77fc5110ac93bf66c985969bc70a646f14efb81ae3662757cd9309c135a615d82b71ad23aba194c4651d0611aa191c32909120c8a77cc21b0322096277bc5f70c753bd621481328c6f029432a836b06563b622ffc6370bfd3bce245849b06490d76147829a86af0d5c1ae4ef1804e2f32777c4d10b6d3bb602282389dd7083c0b4816b0acd3ba62f180689dcf)))) (q (q (ReplayFast.packedGroup 6 0x130c78e45d98106176285dc6750be203ea85cc0ad03b2411a7d9c5311f6637827dfcf1f0d8538b67df8e2c9b5312fc6d44eb98a62418475c8de0a16f13d46ee4dad9b5a22da760cddd0b3611e47604e958db23a5274bc56d09960ba433e86270db23a5c122443188620e7271fce3f073942d627a8d96a16712fc6ee50b1888a1afa330c53f0cc142be77090ad81760de2855c3d91b4129962228a649ba7374c7254d1584c2345216dc2db02ce11aa707c5090a0a0fac7078f169c4314cc25184491c4121d626084c310e926f62248445137942a61d490a78a56158a852c4d706a9428e25f90a187ca14ec2cb509f86aa427616c82baa13707f42cc509985f60fbc1e0504b9efe188c071904aa12f0d84732509585423f0a1a3c3470939424e02f80d8a123394c1fc8e64a11f03f4144508d8a4e392a845cd93211307fc2cc508785c6386a842c64f067d420e056820ea07b14a42c6500d8166084235dd03d0d7536061ec8dce8ce717343394b2d84c22cb2692cd25210611f46c088189a4b152c1208e7f0b823492596cd2314d22cb4239c4730b053d2e2bb900c8d1f14ac347407f8b7601fa6cdc1111e951aee13580d704b2142c6cd86baa10711f44864d2584ee349273fc26d096a1b42040c447137501fe1f5807f0b1a39fc28284911e2d01fe1f5848309123c5c28883c080170ba41b184c1067a0cec03f808100153b5625a8ed4a0671524819508186c20c92795c449088e23e26cdc4891a75299625e84e08d73395c7958d9a8a07104c2814599894a299223ec6b92102166423e86d1096a0f7c116908321023d0429b8215107e36248358624a1071ae4840859907a611f483bc6232097122436846b9a096420429b860f1e821ae482590811e8241dc4d546b9899611e435c897aa0ef41dc840c6d720ff186410a906d8a6e41b2825c261209541f614882a49d33348c2e48e989a4b152c692507b897e13826aec577082e13546ae4225804a089274cce99077541e614c8424a0ef0f7c2cc50759a4e236a7dcc491064d3c9e2b88177094e19f26f0c5251e4d349611d822d194926266f08d251f710aa61f2898880170aa4005507388de1b7431485cd06fa0f5c2cb8477077541c624d81eea09714dc291904aa0df112435f506d845a088235cc37f05f61ae223ec215045a097429b847d20d71864110506989960f6c2cb504b842a412a750c18303dd35062668d4083f707ec750506780e20bdc192504188921a9a791c6571c8539fe791858c87930fbc17d83c92081087e73f821e9f4f12fc7d34f53830a3d4a2c0c4a30b0141960b480469e4714241e046b9842a0f041e383d301961ae42cd4e4782ee3c8a6a2c2e909c2391c19d44318862197a35ccd25049511ee23f847b1a8a1ae2802c21501a24012831c449085541862988d7ea0bf06dc6ca505d897e365282dc41708c22ad282cc3e507310e5e1cb86d6a0af124c0dd5055894219f2829c0d71c2d4146088851e98530a046144e6b869a180a6e9cdd31cd5413e12d904d8a2616da339c6cd1be5105620a84c9025e19ca825c6571f75173e25385cea09313343074f1f9a1e3d0223ec6250dae3c7a23ac47d08e93a2e745826e80d7012c04a806aa08f057410450458aea13645f64ee180863b82821c57509b23572820c3ef1a3d40fe1358590a07b035c6814e6b84ca39aa81dc183060940e617680d107ba18aa81bd003064d40d60c18432a067134421c4fe983fa3fa2818c1fd0986139a817c0ab198d120629b8480a05b08b444b502b9fea16a45cc4fdd83063a347ee8ed9021a06e2748c4151d2140a613d8e9ea04f0dc4204502587f23932811c2d1204517e62fc8652a047028468bcd1700d13bfe2848efea0430b442eb501f8a86088280ec2d106d5406e2a38438a033142c2898564a02f00b401784409d77126c0dc44ab83fa130c2558ebb01de0a227f8c4bd1fe104f6022813c90b7216c0fc8812a02b20fc0fc887e9a2f345c1b54f4d84ce37b2216c4bd089214cc2164f0b9c96374c78542178442088c10b80251e9a04ca809c4490a661542785c2651e15404626084e2a01f0bec1f483c49b17005c6c544ab82fa09220d1c4ab0d0e181c80781a305320194191500f8956107a805c4c12015403626d82fb0939305e13e8283182d402e1b184e0a01319fc2704f1b897a112478d4e7f825a39fa803c4d10a9210ea802c5710cde19d4358846f08fa092a59bccb301ea2cda330c2ad0cc21afa801c489093606f27f6c2f11fd936060ff8d80a0033b640764fff831604e408c4307860e139a7fec3711ff70bc41924ff9816601ea7fbc27f161b2ec40798b0c9feb2dac7f9cba301e62c2a532c4c114c93f6e116812f1fb5272613f89c89fe311242714fef921e08b44544fed86e20d6a5f4c2710da7063412b42f38da60bcc12c49c998e603c45f449b9939226e422389c09fd711444e243c98a220f22753c2711d4d3b7676e8eda8a07140c3404f959f2a09627f4c4c309c53f9e2a3843a807300e4320836a9fcb2cc44884fe38cb61a82597cb2f067232227f0c16b04213f7e22489b69e2b135409c81191e2a10ea598c22d115526be05d8210933f2cc424d83c4930326bc4c083d5133d3f760f684fd03e93f6e29984bd089210b471285509fb3129c0d14fd783860c9278dcda71e363e2a7eac0ad0421) (q (ReplayFast.packedGroup 6 0x7b64fb85c08103218404081ed04ee0204120855d082e358c48388ff0a4e338448649f787562922040c7870756110c5248443010115763c389128103170404041ed891a125c0f6855d151121860e48860938733947f0478784ea105c4838a8f04d61e1a2aec4170836058409f427584ea157453e4787917e206447f8d890c4e243433d8f208abb09dc69c802b141d09d63ac8275151e206412f8d39117d09d6526891284b7282451084291429072620b841b0382050c0e4827514a604bc48341c9839204bc20b89068393146c24b855d04b2097412d81f7082e09ac70b8819120e23fc489817309920724728860c8abb105c20d81c10286270c0e084170aba3e5a12dc1c1075629ac12d827b0f0e297c79a81c513ed096e0e084970a3609ec12d4a6b882e106c0e08143138709ec529408181020ea46d9408181022ad21d5c3ab0a1e123428d8515090a105c20d84190a0e3bb41528239007a270c7fe82951d0a431a4e1cf49082e3bb420c82b9082e23fc483890d11ba23ac2228f44937f29ac51b4081937e105c484808113852a6e63d82d305a22a6a63dcebf154d30e616382c5154d2a460cc806e94d728b42148a40936f26dc55a4a598952149c7c88e56949b09941308d62936f29642148a988ee31464283838e8abb1dc43f2812f0e390eae7ad855d075522260b489ae8abb1464283838f0aba08ea1d5cf49075626ec421cab51522107452643ab9086105c20d8169027e3d24287851b0a2a141c63d8db307560a5455a8a91149a296454c8429083a26da421cf49091a125c242841708322ad45488a4d14d610744dd89b709be07fc0fe8aa3108622247768c391ac229640f784291eb22a6269cc4970a3634e274cc2e502d6119a728ca691b2d389e13088be9ac7123424a851b090a22fc3ac8d63103138864e88a2f033228aa538c15d15bd27d64f589f304fe27d2528ca51085229c218ec31d054936366c68d969a733e5c12c4cf581ce036c6504c5d8836106462e4cf1890a141c2c64ced9ebe2ab2674c16115bd339620b85c38086170a670c4bd1e5931ee82d89bf882e26fa62ecf4318f5271e07180eb194126fe4df8451088a271a4dfc4171fbe26fa5e9c4df14d52a3607581b894db29b45198a3104fa28ba092c41b0356058c0924a6f948234e45174a498a1e141c1d48564946b292420e8a8c8f0f29bc52f828314691dfe2578c468ef7120c7d1477984c2161a3bbc5450b7a3c5a3b9c37d1d8d131e263877b007600bc014803f0ee63c242df87770efe1de43ba477f8b7e14a43bf4773898e1dec01780290a5a1dcc3ba835707fe1dfe2c684831f051dce263803f0eee1dec01d802f00520cac3b98def0ef339441bc877907aa2d2a3b9c4c70efa1ddc3bf839f0b761e1c1f08bd2898f00a4017877b0ee631743ba839f0eee33843bc83d50752131c3bf4b4999e22d2419a8ce899c31dec729877298bb0dc41ab47738ef600bc014802b18ba1e1c3b9877506ae0ffc5f187751a4e1de41eb87768ee71df43b9803b007e0cac1bc83630ef600ac6768bd498bb1e143be8773007600fc1cf8d1d116e3174670877506f20d8c67285bd0efe148c713877699cb00bc0148b47968e0ce46724ce19a3a22dc3be87730ef600bc014839f06ae3a641ff87791a520f2c3bf85231c41317668e88b70efa1dcc3bd803b005e00b4014803d007e31743ba83571d320ffc3bc83cb19f53176195836306f2338462e8cf7085216f467a4ced87c21dda5a5ccf719da0cd45a550cd855a0f8c6764cf588d233d274cc2fb1d3130de17484f68ef70f4c1cf877b0ef20fac3c383a9186e1dfa5e5c445116d1dee5e5877507a60ea43bf839f0eee131e1be8c370f0e347445b84c70ef534762688549202d30de3be8bd39d721dea5e5cbcb07ea0fdc1f9800d07d21de406c83a917a622dc014803d007e1dfc3be846908922d3461b4bd3805e00a42698359218e12243b9817b07961e125e5c3f507e60f4c0178029073e2f2c3ba83e907da1ddc3bc878706fa433445b84d3202e0d642a384890efe05ec68e878497970fcc017802900562f2c5e983351631433629f83d307da1e1c26285970dae14bc82c4fbf89463efc62349358f460062179c2f3126a035c866900f219f0f941f38964a19b266c1f18d2712f90bce49a83ef05e5432e06b900e85e7235c17983e300fe26626e9d0c90b610bce86580d705e537162de85b085e7235c1f188a504e20f4c43c87b505e6374c48485bd1b89374e291822d1ba6099c41c4dc58a8a16c42488dc4a19724d41e98cc4926b24ec1f18d271269432624886229f9b069466341d188223f340e850c785e20dc41ac44cd899a34126f9c3cb1be541ce1f58fc49d0302247118e809d33135c1af424b87ae0df48398e9904961b5423c8596a18b0b5c15d43ef85f60fbc31143bd8a220ef42d8505588264152861c4250cb21b246cb4467882e119a7ddc5271f753b4e0bb82631a0b341486184f31da5430e30784ed1a0943062518582a17f110421d82931f6d42f60b381249e47086c0c8825a9b7f3fdc2d48bb2882b05cc0fc8414983b0df435846578a0213e427882610cae3c8c6df858285b7110416d843a898f131c60e4eb7845a128422890bc8be7041c2f98eb6a06f12dc81b50bb86fa03441dd468ba1760eea2c9c2630d16164c6cb50bd83fa) (ReplayFast.packedGroup 6 0xc744e689f7063a177c029809708320b741528303082e106c7c785e30bae05144b84049824a27dc18e84171a0e098c4e689e700a6027400d841713ee0b746838f5708320a94181831d083600a40578019008e01240a2819a84eb028c04e89d4833706fc0cd426398722a4c1698a96837f031c50c419b8baa178403489cc824b04944fb80b1047104964fb80b1037e04940cd40b1808a00f405841bf8836049a0cdc05301fa066c0df89f501c627a20dfc0bf04e9066e28785070aca27dc2468495092e121420c83930336038c07081bd064a0a9401f82d518ba3e5c1ac8263037e02e2131c4850a0e34ec460826311b623441e58a7e8bbf007400d89d2872703bc029425b828a2b7c522419b817e280a0a9c0a513f504964fb8029016201145268417083602fc09f8a21024a143c2838565141a08b420b825b1205049628785070aca105c09289290756249a092ca190a9a2832058c48508320a948338d9c80a727dc20b85df00a604940a9839303360b542f480b08727101477680b08337066c20280b083370e4c20180e901ce0b740cd4393880a02c407480ab01ce361c02282108337143c2838565153606fc5538aad14f22a0454b8aa114ce278c0648155004e029c0cd830d00dd06fe20b8a8b07260eac228890082a7014c2ef89f7080a2022092c9f700a6179c0298081880a177a029c5df00a627dc4f5841901020b7c1528029092a121420d81251d0a0c92092c41901020e2451d82df054a0c0c20b831d0bd2156c51989d108ca28dc5188a2f0f0e051401382c5019224ba040c02901020b74057812520ca0e2451d84170bd2049444a89bf1482143c2838a310aca15344814125863a2744517809f092e121409281b91c42290420b85e908320b741528303147a02bc5158153092a14641c489f110c228941e38a31009a01a46b085e3145a26fc2fd8107026620f40e083af1f5a28fa040c1250052125c242841708360e2451d808114de28146ce80551c4206e44228f3d090a10644df82d520ce0a92040ca390052106c20c8081014206fa040c125112a02b44f880290836106404081bf9d0a2742040ca2d004a0e2451d8a4114720b445158153003a02046ef86690d2606fc5184081945a041c1c48a3b148203245188169008e0b5451b89bf054628940268065092a146420b8a3d078e0c344a8806901da0ebc2ce85bd0bc6097404085fb12be3ed477a4a05946229042878507073e15342b28a08824b3d6c5188a41140a143c20d8507071227c451d85650a9a282475a812501d928265378908940b3d6c20d8a05032a04a2502ca3107122182497c09f00dd218620c82dd054a0c0c18e89d1147627c4512804d00da178c33381be8f0f106c0ca90bd1c4117a61a28d6e8bcf0b7c05845df817e288a1c9c4171ec62a2a058c495090a10640584209882e1182058c2a501ce0c92029c053140a27dc03e80b1101102e65508335152d02c64fb831d00fa21844fb8389082e0cac6b782dd00fa0fec1c98405141e33d401689b70f65014e4fb80530162293451b40b193ee02c405c807d142a00ac67a40b988320b74152841706e235ba058c9f700fa2022029c07d13ee24bc502805310120e2410480b108320b7415283031f1e177c2f38edb03820c74153807d017217a406d8ca1007a143c283823f080a157a2f4c485082e296c53c8a7114a23ff43d08cf481730e24058841905ba0a941818f8f0bbe179c76d81c10bc6025400d8023083617a405c8adf024e29145098a188bd301f401e8cf4841302c420c82dd054a0c0c7c785df0bce3b6c03e81c5063a036c3c3831d194200b450440b1863a036c4e780f507f62782029c2df00a6025404c8209063a28cc4ea40538162012c0298209063a036c4e740b18162106416f82a5060602142f485e100d20824507c50f082e141c202840108c2386c2b1420981ce2772058c41905be0a940e08ce9141e29540e28a6102d612542428325016239341044a33882e34da509c2c51f3d283e16f850f082e141c2308e1b071210142b14a05817e2812497ca0f125e28f2507c9f700fa0d844044971827e2912497c07d06c20b0c4fb892f12e220260738a0e84c722bc46d82631011283e24a848508320c94152803f19e925c6512897101362744025830d1a2d25c65098a04925f1254153848d00fa0d841ac892f08320c0c152803f12e2271c67a8a3292e3146424a80cb078e125c28d84850a0e097412c8d3b141e24dc0688970941f0f2c468492f892a032c153848d00fa0d841ac82c30136125c28d84850a0e0dac3298601141e097412c8d3b14a609844978e4d04ca207a529c3cf01a224da507c09b00a60dac32985e100d2294c05f8a0e94a703ac07489d0949b105c6834a49956a2f4c551431d88320b7418e4393943a28641c98a14942700ac7a349f7817e284a498c95701a224c24f8c02900b1270e20b8419218922560ae81d915bd21ae0ed8e2290c3036c3c3c02b1941171624b84851519157604b80a313e10eae2238d9084eb03bc4f341ed805200b40fa41c989c617148604081915602041d5850f215202041d58fe514f5020604082750f0e072413389c303d9156620b841b02ba04fa0e4c08103920eac20b855910d6349444a8a491dc234da2acc0810f0e09d428c84170a0e09bc10285c103da11942ac82df071d))) (q (ReplayFast.packedGroup 6 0x12b418a8643079610bc365858105d6379c27883b307be0f4c32486ab0c121efc2de855d0d1e37f42218fe909c20d8c3854609895a0c543218de72155181625683150c8a196421287d2816b02d41bc42dd85ba0de2189c1cf06261cda2c2c16504710c4e2c2825d04c20c4a2c2c92f0e791566130860f0daa348c534858509e63402189c6df1bda1c920e7c741039e0c4c73f86ff12121dac3ec43138ab216fc784817b096a193437a86ef0e321a043448d0f0c920c4c378855d0e0a3ebc37545598ab21e343a2801b003a07fc0cf86050c06182432c86490e320c4c687879d0aba1f7c7d787628f1b3c2400d801d0f1a15640ff819f0c0a1e2c32c87188f4f006c00e801f189606b457e41cf839e1fb23b5c7190cfe3c820e7c7b9039e15743f987410fce349c3e484c51b2a1b6434387dd0e3312844a841cf8e82073c3ee84450fcd0c4e00d801f05d212941b18312839f1f9c0e7876a8d7f1afc6d285f4839f1e9c3a081cf0e32272c3f98ebd055a1ee24e5c5bd1bfa1ee41f586610f91073e0fe81ce92e30f94724897093930fac4e3d0c90eed26fe8388fa092e30f946a443158036007c17583cb0629254600e801f088a108a497c4a91b2e359c212492787d6394a212c01d003e149c212482b84c222b2266c82b099a322c1858c82899b0c3c266482b95d62b9c1848ae48fc7198441547bd8f9a1ef43d486610fc5066657c81991889234685b90c08b170b842c5469989421a622f4c3630bd122562548fba8be7124485f4147828e17ca444c3d91b8d1e3e292878e8eff09943bf4875897e21d2005c3e3001521ae2b88fc890c3004c7ee48458a76416241ec18b1e29202614189c8866315bc1984699897a1a623eac4a71e311e662928fbc8f1f14c476447878a4a3f1a3c2c01f1ee91dc60168f6a8edf0b940b58d108bbf0c2c00385e300d2001400485de8cbf0df41ce8e870c9e197a37dc0ef16311be63c287ef08fa1dba37bcadb185a0c2c6124553818e03142a94695958e0c345e1466f979a0cd45ea41e786e237fc1ab81e71dc9194632886aa80a7006c029464d8fce12d437c433b8a6a130415684490856193419d466985920b44669465d87c23ae231dc4c10cf6193c1b18d448bd30ba4260833a8a2f145c32e8bec8bcf307c1418ca4821f06d40dd810f024d17466f38d430ba1177e00f830b059238aa2c3c483092606f22aec5450b7a354a1dcc37d0771156e63b8aed033a30f22acc25d09fb14a42df858e899b0c34640449784c205f4266445b87e60c8a21ac67b20f50e4e0ff8c791f5d0d4663c8ddc868b0d8483d431d897e138a14ec4bf1b4d09d625f8da71b263eba131cd0f1a550786251858683bf03d45bd41d99e1a19ba0dfc4b70371063e0168029093612440fa413d87ca0f9c3cc411f87be0f9c3cd4113804a008c7788b871636044c09e81d91596047c0df8d6b1ab62e045f081df1726066437d86f7031e10745ea831b1789077e0569046837f008c58d8ef1037e2f540a9c0af02a506fe08f81d9159600945c38ef11ad6356c5c08be1031e1f543c7841d037e41f45e2411f83b22b2c0898025170e3bc425b8d5b17c2047c16b81bf17aa063c3c7411f822612dc0118b1b1de241f45e281df17aa02bc08f41df9de200945c381131ab62f8425b81d91596063c185878e83b3008c58d813d1ed106fe16b82d517aa0c2c5e2413d80462c6c012813d170d066e16a907c8227008c58d8025170e044c09ec1e51779044e0118b1b027a02bc5ea80a9159602b45c98041004a2e1c778813b0282056c0898435170206e45f081990df6063e0cd84df172504f67788025170e287c0118b1b031e04f450e8351198d04f604680150026016c02e8437027a0ae20c7c023163600945c38ef1143e28740f0818f03be022a0cdc025170e008c58d81d902ba420a0a9c2d7023f0d141bc4059870a0e2c28f4055892a1214193403780920a643b84035813a00d404b89cb0052016404e8035139e00d404e819b012e272c52b89db03b63eb407889e0806b029401a819b02a6024c541805504e900d60cd8559012e06fc14e89c313f201240cd82631402106c75a89ed083a00dc01a89ef08520c741c9845b0d2a35544448195023d0e4e2a5823a863b27f4500850f082e141c2b289f30a9a26ca14ec097037e279c1708049012e06fc4e189f9051e066c1318a0108363ad44f6841d006e024c015804702ba27bc18e863b05390c762fb8f6c837f06fc0148f46849714f410a824a837f01540cd84fd033601541a481bf012603c4513827583b602220dfc19b012606fa131c2e3146506fe04481db150d066e13a855d02db00a402a8d9c809327dc1c48048824b106c5278eb5148902c6056886a80a73e1c2ea404993ee105c02482df00a60c74058846480a701244fb805305be28cc05f8a0a80a702fc4fb804905be10641528f55090a1254192819b024a014c51982750606105c0df8d0702da098c1418a7484c7105c2ad8aa88337105c0a2846482db05b40cc8a0682db3d5c03782c51429049602489f705be121420c82a5092a0c944e689f705be28cc4ea8053005604944e3828113b1049602989f705be28cc4ea80af1c0605b414189d6809302fc4fb812505ba1064152831d092e106c024807d033604a46cf89c71da1066e029841713ee341c13181bf1eae) (q (ReplayFast.packedGroup 6 0xb0c334413388a6115c22589b2820b3df428f8f5514dd02a60628b9c80ef10646c5405787ea0ea411d80e100ae0e240c683a70b7606bc03b80a9028a0ffc40489f3018a18da03bc389031a0ffc02b83a9060601e41d385bb01523b6417884d706aa06b40d7878b06560514014807100ee3da40e08b6b0f7205842308427056a00640828b6913ce2dd4164836b0caa17ec0998b66835f01e413785ed1ed106b60a281ad217205ac0d7418d8e8216ec41b818d0ef1015e070805690132d6c0788bd480af27b402b80eb101227ca00fc01f18c927b602b80eb13b72da45b5827d16d91e2e14f80a716d1015e02b8ecd074e02a41028f6880af0e9c3c580e50ef21e2c07280571fea2db413e8b688f1b03cc582441d93b6107464d478b80ae20dc3a0441d8502319a17cc9db194e1074633429f98061e3460441af853e2dd2059c4d706b60d5c17c82ba80af015c0d780b283eb0ce465541af835e1de2059c0b307520e2402b878b07fe06b40fa8b7513da363c0b5829e93db07d43c582050fa60a7a02bcff900ae16ec0c687790e8120de4f6883693ef396476747b98f722da24facb5101e22e4a10ec251043927ce5d180f116a527b61418ff493d715d42d1824d0a3d07d60a287d303e9053e0ab814f02aa27b4621445589be2bd200fc4df1951002600f85d70bc60c3c7bb80091c5500164b8800515822e445ca8455171d25c64f58970800f031426689f3003e001c71585e3001227d40348ae693eb03142ef8ac093e72b940298bea93e327c464282c1191127c616682c718fd27a64f689e88d67137c5d2441d94da07fc140851f101e327c359841d187d27be35981290836147a4f6cd6d029127ae16482d1190927a60a881591875279e13e8c1093c32df426f8b6893b709fc1418c6e8c7b305c13f8c7485270a4c15b413f827e036200ec01d083a0b3431e429183360a446b449d9804e00945c2463793b2276c16480a50612001c16483090c6d276e13f8bae93b309fc5d549d7957e177c5b8429f86c2309c5bc829f16f927466aa8120939f3d940b19051024d272e1b0832316f22afc5be8b6516e20c3420e88c68f1700b40ae8046853f2d945b38b71020e107418481211dee0a7a3bccff71fe507d60a289cb0ef106360d7820b201a09bc26c815d031a09c40fa445586163e242ef85e308aa38ba3bcc78b0ef12736570827f15c5113622c8455089a26ca375c0290dd5272e016804692e3323c1668c8092a3301c63b827f18d924be0508b908fff1ffc04e80a515cd1ffe56880a1180502563ff8b21012a2b4204bc09712a224ba423c84716d12546050809b156d24be56c80951645025e04e80a5012e2aea436cb7f16c621ae0778b1e908f2c240798b92815300a40548046906f077c5a847ff813a025c55c44eb8a8621aa274c103008d11b6275846d09d10726251852303911ff60ff81fd0ff90c96243849906491fe66cb85271d851fce0ff81fd0ffd1fb632384608fcf07f43fc47df90620d8c41b47d983ee1f623eec4d5202d1f6660c828104fa303a3e9c4691a3a011a3e4c2c319cd1efe01782d5008d1ee65be84df16e91eae2288445108d008e0118b128133026404f8ab68f4f3dec06c479d83fe203a3cac0f317c11d163a28b548dc707fc0fe86e28f1b09f4609414b9816301413e8c148293052c3c681570292314a3c6c14b189a0534635414b829605640aa8c508f1705340ac8bfe8ef330040a58c0c8ed7056481047638a7625c23a2cb6f01de2c3a0efc74103be03c458d4741969e077c583470b81d2163a382c7050e162c041848afc8a5316e429485450b1a120c2d883f70ac61c667a4855e8e170c2c1868cd88e0b335c57f830f19e5156e5a5833706662d0a0ccc2c90bbd065e2ad8197033113fe0be84fe83a304bc1f182ad03a11bfe0978b828deb0a5c00c451781a2344a125c0d104950ed61be83d90769133e28d851683a3020c267841103a2186c23f90848de3142c28e838e86b31254246835887332fdc14380c70731077e07781de827f004c10e4115822a04fa377cc23061e2b620e5c1cb09123e12375c0ad008d1b7e17884d306b105860168161008d1ace0888128886b110c21a46ab8912120c014802f06bd1a9e0ce841d101d1a265f78bf909be2ff20f6c48b090607b2340cd510231078e0f18db709390dee14c837b071d196e05f8bd68c9b02fc5e0413b8122023c00980410275192610581fd0c8b02fc5cb460f8382109c0978e6d017e2e22304c51f071e0a6402446059e1e19c2215cf931f5d0e4629a8d850cee3a4421583910a9d13fe2618d3e860f12fc0bb81ff04be0d3415784ff0d420c1a2ffc6c30ef105a60b4816503691606252867b060e19f2212c2eb097e365471686d8862b05dc793862704910c4e0ff81f910d90b7e2808246855f05dc25f81ff1cd63f620e7c4830b6100ce03c90031c9900060e7874906261d1425180010d02109439e40018e82007c00d80010b7a1a3c0188e1b05be2bf43d380eb190e039c6148cc08003196c68784bd062a00cc0008d950fbe42c43b587ab1d961c12000c7bf1a1e3ebc00084450ec500ce3ca878b088a000668784bd1f5e0002018c52b075216f4001c5450ac5000632d8d0f0006000401980310a7241a46ca90490d661a9c15785ff026110be00d801d03fe067a18ac605097a) (ReplayFast.packedGroup 6 0x144e78dba833b06741858c488deb0c341848ad68d671c1442189b712b51a9e28f825121251a561728f988cd300143264637905a209c3f18828801300241f683f707e602fc00283890d4e0c8a30fc0bf0e89028e1788fa08133028c04c45fd896e06ea2fdc38901d60c8a2dbc4b7030a06e2226c4831f7110de5928335189d04ce5ba8b1501de2d6a004c00907ee0fb41d480ed017e10dc0028ed9017e08ec09942b783b63462099cba716fe09fc6df405f8fb22542004c00907520e9c2fe80eb07ee0e141c58009000a017c32385490c6e04ca02fc0090752167407583f707da02fc1c483f3000a075402f857b1cfe352c105844d177e076c15b444d889a2f040ed80070bbe187c5eb89cb174e0314359405f80be099c0548bbf106e0ade5a68b7c81531c140cc405f84163aac1374009817e0fdc1f683a9000a00241728e9b1f32010415b8015011621b2004c3f707520fcc00285b70d1218f452486f5017e0fb42ba838907160e1443686691db216b4375805f0a3e09ac79f823b0bf6052405481d500ba276402980090d291bd61f683a90dea0b943b8846b0082022c00a8f811f311dc600283f70df702fc43646f5875208ec1c2838b071200141d483f307da0fdc37a8ed90dd6006c02f86890b6e292405f8575015219a42d6851f049a3cfc13785fb032a07547b3805d0592178a37ac0050d1216dc05f886a8dd72bb458184df15fd1ace0528f8d061219e41e8434f869e3f32353ced910d919a65c68bbf09be333a31eccf31926137c67e461f96e22d5c0778b10839b07f40e645df96ba1bec5bc45c588be011a2dbcc33180d11561868ac288971e5458e432199922fd407a8b3c8387121424a8320820b070c3088104846f187c11b44379db21d1220ecad515a209f456941d783ae083a17ccfff04e50b260a489d90bad0ad60628784853f0a0c57742979ea20d6214ac2f11f81008e0118c1a85270c2c65f425b891239ca10ec48320ad075616c82bc835b15d48039033052610da0ccc115119506360b58fd4800b100c002416189b207ba0a7c1ff102a08b4401413583fe07f43fb4133870a17ea08bc4891d750456795845111ed041e6348be701ea2ca2082c019041a0a5a011c0231945001605f800480ef2cbc64a405788a2232a00fc01d1a1609845e5401d937a3fac4da4005875200740028165047d00161fa801d00ae0ea41c480771dde02cc6b683ff074e041c00280e3020a10746b68149020a02a402f801f171900161ff805f02921ee400288090152007a083c5bb02c6045437580e30ef22dba059c2e51b9501de00e80570aea168c1c5838513de02cc0768d8700ee147a082c9e1053d02ce2ba801d0b460e2c1c2805707120ffc4f78d6d01c606ac1338575020a3df428f8f551496293c0548117026a29ca03bc2511ef9017e3538668803b0fd400e405d8266058467182c119a9008e13f8cba800f009c011400581521a9c0028971000e0174633401d875208ec00e401f89be0a0c00f819915e9017605486a7020e0ad200ec05d07520074777846107fe063202ec01d1dde16ec1d383ff00ae0e2408a805d01a6053c7ce820b0166099c0c38e9f057a3ce42c390030ee2147437a405d80ae0ffc1d385bb003a045403b8eef00be038c02e877880bf015c1ff83a70b7600741c48323022a01dc2ba820b04de12e426c85b70a1e017c2898779005242e40ea81191f8a036208aceef01da0454137805d0e89053e0718df0822b19ac2f6820a80ef0e241d4801d1dde11841ff80571396306a02ec0ad0dd60814044808f002a0174030c2bb214900762dd83a707fe015c1d485750b4e168c1c5838507120c8c3c58077022a038c0da84b9003a11847cc84171aae0944030401d81c606d42ba801d04e20944069851f1b3a1b8c0d6401d815215d42fd801d029e113412d8c6a81530874054401d836a0be4353801d052a0a0c4b8401d803e0b242ef801d15e90a56353863d003b137c2668005171e00742ef8adc822b16ec076811508d605144048295018a27ca14ac29505922e3c1418b9a852b1a9c14a8b9b0bbe2b3c0788af2856b31942ef8ae0852b1a9c1918283099a1cac0034115822a202212dc14f13d1045635385a30aea087408a827113d6093420b8049149633b412d82950bbe0c247ab89e3003a274a08ac21d0b4615d413785fb0b8a147c15a8135028a04540a442b58266112a10ec0c50d662e2a09ac6a7022e007c2ef845515c1045e14181078d4e001400340778f1601dc07189da80c3087400b8117056e1274693806080ef0ea41ff878b020e0e241c2838b074e015c7bf80ed13d601da083c41708c229ba03bc3ff0cd20c8c2d18b7513c211ac2308f991ab6051403b82b516e20b243ff8b6b157e2de45bd8b4f16ce2d9418683af020e04d411889548fff0b244eb40778aea01dc15b478b80ae0ffc1c483850716168c1d383a90bfa18dc2fd878b0ffe038c05887788fff20242fe87ff089a112a3ffc5fd0ffe20de0ed82728fff029405982bd02c2077c7fa8b57018a177c55e46378aea09c4105826701da361c31b478b87120ea41d385fd07fe015c4e58b748d4f028c3ff46698ffe029c04f8ad88c6f094428f45fba00e3cfc6ab444b96c203c45f041af86ae0b6405941ad809206d44ea8a5d14ce1a9c523418d971a2efc26f8bb682c3))))) (q (q (q (ReplayFast.packedGroup 6 0xf4233431f863e212a1dfc577077d0db609381b481df2d4c5b580ef16150ac616182b10c6a0db2308cdef0c211f2616882cf0f9118462968e30818f031c3088b76837706d47a981ba8573359415c47f3935e0114856445b8a6214f422d469f81922e2a33ec7f31211029e05383a288b714e449441eb88b60ccc19b8b4082833a3434f81ea811b050c0a0801300820232063c0c70cf91a0634081b88b8b17147f348f78a7a346c6da45c588ba171225aca8f0969220e224845111050e8e16783a290b704d442d44b5830e12d410e825b0939234644e822d11cd23067ae89088dd71bac46c410f896e043a34bc1d50d2d226e72b880e871712841c5479586fa1e52435c7f31e0e1e72417c313105d20de0fc88388c4311241168fdb09e61882416c89f045a23c222fc53b08bd1a5e34b82be9053422c2fa482789aa406a22fc53d104d07c626a81f08317389480940659e26139c03282e7210105760ae816b200d02f60c580bc803b00744dc41cd826e117c7f3417d82fa07322a7c5230a9d209e2988922904b0dc420647fb8a461fea40ec67b0b3120266b282bc8ff708543fd47ff89aa04e422047fb965a185c83647f981963a9a2b1c5130ac51b362e686cd1d4518ee221828c8a37129431d450f8a1e146a0e4c44903910b361b0846c843704b403e81ea82970b340a541918322086c08c47f7891a270c1af449b8936413a304c5130ac10b361668c9d050631ca1e3cd7d078d146e283851b0a3218223f6c169047d1f8e0c18f4e8fa3074c13c42cd850209fc63442c1859a0b04673429f939a0a0414f434786360d1a3dcc4a90a4e430a33ec0c916d518460628b9e8b2314441c74557896e096c18283270312061430845558aae155428f42c7858e3372027c051009e19f2284c591065107be2848d3c817b04e40f7407580ea02f23d5c1011a111e5625f905f07751e362958e448f1712bc76947858a1214442af4771830a00623a0c52b1cd11c2e1768dd920d11bde2e683ba8deb24244a48d2512551bbe024830f06122772082cbcf17ca10a45c4406380c60412375c22d11351a9e014802f06ad1a766d8835a8d130a0c659463d931223ba31bc9b70fa107762508f1c834b36bc0d241d383a6077424e459796f2165c5ed462d96e62d640778b1283bf077c3a0878d16bd179e5bf877117c516de25f88d086332c345b641d783ee0c620aec15d03ad077e06581de8b3f12a43fc4307894a0c1a27dc26109f5014e04e80528b2f03cc58c449984da3b32243c48709320c9a2c8c1670231162e2f38c7c85b30b6415c4117896e045c19344df979a2f842148b868973387413743cda01e36bc1e2439b99ee33fc64b438ba012108218fc8251a4a207218cc491093636ac37142fd93020bf41ed83d712cd0bf64b783e1130d0a363098d93063909a637b86f50ddd07ce6618caf04fe30ba0e7c1fd03fe1fea0d8c207040a011a0d7c53b0b2e09a41cd416f8b3e3e12054c309061a2bea043cefd09cd013625084a7101d007e5bc8bdb01e22d72004c0050012007c04380e31a3e34a411d804d0a1e144c26b85b5017e02a40d88318816702bc71140a9809a0024002801f1a5208ec3c280878012001402680bf00bb01745bf406d9b8632e202ecb6301e22f8a026c01f07de0e2400480051a3e14142da8d29017e393c20081af05fa00a4055808703ca36f40ed80db01ce0e9c074870b008e118411d868902de013419184de809b1bac0ca812300320a3402683230e0a01b449885e3105618e46608ccb059a0a6a00fc01f000a002402e80b303e6002400280a9081902ce002800900ba1a74054c0e7003f0e2400280091c9e0ea402e831f017e02a434e840d1bde1a9c0598e4f0716038c81b801f041502ce0b18d9f0b1502a61c480050012393c02e81d508021a9c19187050ab6230204fc58f0b2214140e7405d800a002402e80bf1db2027c070838a803f36f45f2801f1765027e073805d817e0e241d4800500120174191840106ee08ec04f8e010b6d027e1918055089a37bc2ba80ed0716023c6db8dbd1d15017600280090752017405f809f05c218dc1bc8f610b6d027e0028009081a01761c483a9000a0024727840101d2036c7bf805d088602cc0da84b880bb0ea406d8005080202fc1c480091c9e075431e86eb0d12027c02e80a9009a336c1878f770bc6179431c862d05360f3414783af19d5137e5f28bd70e0a137c4988e5918ed18de170863688b7116c66f478581c6017a18fc2e51a590c663bc8b7e83e70c6418f8079041637d40e981f28ee303cc58f455b8ab62d1c5a546b384fa32e22dbc8471fea0a0c5bf4105820a048c2db42fd89ae10040d780ab0112005417e909e8897112c5be41b18162076c6bc827303623ab2353c2b71bea346234ec40d074e42b234ac7ab101d19a60c18160813f027c4974637815e0de204cc4a31316430204ac099012912e638281970c6d116e19c8b448717077c5b1413f93ea2da2004c00901c204fc1c4845a827f002407083eb07120ea41f98005027e106c20b848d0a1e3d4434a85b314921a743598f65149104fe09f85ad0cd104fe1c2838b0752002400285750a3e12e409f87ec897300241c285750716147c07180050ae61dc43c28669097216bc3534785801200142c385b3027f094409f477187160e141f980bf0aea) (q (ReplayFast.packedGroup 6 0x9ac11d80550a9a3ae202ac2fd0fbe07ca011c09d09d616ec20183f507fe0ea40d088bf03fe14b4730826b1f521b4483b88cf004623741b182e1191a16740f940238912120c3bd83551d9a066c0768269099a02c42ce8d4b00462bc405480550525068627583f507fe0ea41cf8249054e079c1358fa90da241dc241848903420d5418a86d71f5e41742fa891c862b19dc29d84bf0182378447688d3118e422c6ca41e784920a9c04e84eb07ea0ea41cf83150342079c45d88af0cba22d218ac3a9013a13ac2dd83151a4e22ec2aa88b4862b22c445788291159092627583f507520e7c82584bf034206bc4788fb311d906be29d8d9507ae0df41cb41a191ce3ecc470409d89d616ec2968e6107520e7c1248315097e0c7c12f84a703fe05dc0928307069a3c4c76b801b0c061a8402882850512068414e84e702a2027406280690bc617943b58ee30c82407419782ed035e1eba18fc8151a4a200a18ac3a909d60ffc2dd852d1cc20c54488825f0a5a398418f85fb1f510c7e28f88fe862b090418f424989d616ec1fa852d1cc20ea43118f7f20ee0b9c065825d062a20640bb81ff04ba09246a1862f1fca0a1218ac4bf08ea0c54215454d87ca0f9c419442b8856200a275c52d0b1e163424484eb01c63e12275c52d0b1a163c135825d1bde39841d484ea8a3f0e7c28f44eb89d615342a8880f116a231c18388fe8aab22b445988bf084a22c22a8c39f01823ecc28fc8cf103223ac29a851e8a9b22e431e890c89d70024484854d09d622922a6c9a51286203c4c780d107b205dc1be862b05d62572275c0090826149447288ef09d622e229fc2971149147e22881ff1bc2147c35e84791e5d147e6f08fcf0d79146e1328e4b03fe375228cc5190756222c228888c8a33221c441888486b342540c4c1890ee10c5e18d831706b10c2e185851587be0f944c242e192d60b841ef896a8a1f0994406450784c222e226dc7fd20290c4e18987e7105d12764a2822d122d126644081fd135512564bd81fd10e5123678f86a085c30f9c17044859b8207a40f144678166179a1dfc27f11ed00d601a83be88c700d4817444f806a1f421a3c035068d10c601a855483a700d40e9434f806a0d3a148c0350521078e01a81e280b300d402c441b806a35c220cc0352089105e01a904287e700d47a54387806a0e1a1a0c03506810f1e01a8d68875f00d4663435f806a1ab21aec03518610d6601a849c861f00d428f42b984c20ae2172c4d70d390aa615482e4861726b41ec899a806f140401b430986fa1a2a119c5330466113c2a842e593420f644d842e187ca258a16cc527118d0b2e29a822d1c7e088a158c3df0101062e0c582b0858312fc85b81e0856314cc15842b98ba217fa15bc4d10a35069668c8035015a069215ac67b20150aa61ef82a8856312f483142af9fea112c2a68bd916ee03cc58b429b82660adc5db4297845a2422078cbbd01e22d52147c50b0ac50576020815c84130f5c3ca41cd88c620220e1c3c7133d03c60788b6e83670e043a0419d84c234820b6c4c31b05049612f82ae817b135405e40b985960b0205ac4d5039902061e584b11afe13b417584f90ce60eca02ac30d033901261ea865e806f14fc2184035806a01240408055016a00da02ac055006d020601a8049053202040e140b58806100431a835c80ab00d42018aae806b136c0248299006a00b40178467016a00dc1ff80b9060601545218125056a3d6c20d40b9816a00d401b848d007600bc24a802907e60d7c01f8378816b00d40248299038600ac05a80b905ca0c2450b40b9805200bc1ac80490532070c26d84671542280418480b90f1102d601a802b143500d628a80b519e200d41ff850e806b02d46788507090a34ec0248299038600dc1fa816d006a0b9407586ee806b136c20b846100920a6452581c3091a12545208aa1006a06cc7a883548367105c20c82d900920c2426d841708c20a3a0b6ccf107ea012414c81c309b6105c2838461090a34ec54e8aab155a0b9418589df093227fc14b833702da06cc51a416d89b6105c4ba8979089225da05ac03705360ffc5218209056200dc14d8049053212542428417083202d470282b9016a0ddc024829900aa0c0c1ff83f3092a14641e082e1082e3d1c6a68145056a3d6c6b08ab3136e28a442183ae816b0ffc1f9849505c201241ae830f13ca02d40b687f686bb136c172905a856b00d40248a99056a29ea158c03705360ffc557429b806e105c20c909d04120ac4024829903860a6c5208a3906120b9626d8417033225741d5895e85370824158835d006a012414d8309017e285a14dc495091a0d5428c83c100920a6452581c309b6105c1478aa1153e06644a6894b07aa254a147c4db0092105c1728199152e2ac41478f790bf20a6a1d7c3af13450d7601a82090562012401b83f50c6a012414c8a4b0386136c20b8ab515460664172c4db0092105c184863712ba257c32a83ab0c720d7454b420989b60822158c037147a00d4172884b081a3d445558495091a2a541aa8a9d06662ab415884db00121702158c049051e136c48482b1088e25da425c3f5155d0b9626d84171d320b945318e15050629da31bc30906dd18d61848aa28837012414c8417108618da0d9c41b036604a226dc3a9006d107626d89be853f0a7c20e4467807e) (ReplayFast.packedGroup 6 0x5fc83a89f70306097419584cb07ce068406690b30db219ec47481ef119a39946ae903b06c224140fb84f708e2139a0f7c3630b3230dc0fb81f1120905f645e817f10be05f446d900f01963504454417d90be05fc45e808311d203342fa8d7502f9075613c857705ea12dc227903a83433b6428b82071c0e36bc7c2417f9c4e244a0abc75304c21ca20a1c2fb1bee15dc7e18e6506b20d1a066c507121503060ea8ee70abd0196032800b121e03040bd400b834223c40a188bb0e921d2c13081ef1222195c23a81fb033a0a4c0fc80cb019a193c33d83e911ce2364695853b0dae1b7429786330732366446584ad1d2e05fc484836320f616642f481570556002a0fdc3e511cd07e60d088f1028622ec0ce80cb1efd07be0d088f100ca0fac19783831c9e239c15f88d9219a240a0d0c14304da22ea0b9c2611311050e0608065207e243c0b98267102a050c48881a111e2432c47388d91a561b6433d8efb1196422448441a18182019481f890f028624440b9825d0bf217fc36a41738e9a37b447880c100ca40fc487814312220f7c2c886d5096229a44658433102a09942f2414380ca1d342b5814311e23d341f580d7102a0f147278dbd095e0b9c4538903082a21720a1c0650342171c42e88a702e63be447383d90a86050c1f688d90106012415382ad1c66240a0a1c8a710ba0194727890302860e5a0b9c0cb11ce02fc03281a106fa0f642e3885d0e9a08ec0b988150866232c17590ab0d1619d403e80830be2236407b83ed0ef105ce132817303f22ec418f86908343099c40a806503423aac42e81f9039b082c32241a184ba019406080e5049e191c4738903018a232c7fe88d9039a0ab466640c5a1560f2c36640658e9a031440a81ef117610cc4658065034217ea032c0c5102a39fc4878911018a205403288f10bb6232c6e480c5102a07bc45d826709ca061c0fd82570b5202fc5ed41fb80ca23c406583b711f5031606289088343019447883df09621642062c0c5034206540fd85bb121e09940ff86850d86379c196820b18e10cb60f788bb00ca23c45f488e701960ed20fdc0c501821b442e040c583de22ec13585c10342001412e890f03fe07ec07e80c5034209740f788bb04d6243c75986c31bce019447888cb2156239a0fdcdd51d6506860ff832d0b76243c132806511e20f2c4658603000a0a2407e80c582aa031446c415587da409a062c5bb121e09940f788bb00ca23c4060874d05da0f7406286a30d421724534860b218207ec278885d0776136426787f8818b019447883dd098207fc2dd890f04ca129c301828901fa0a14062800503de22ec3a4874b01821d340aa84e706c20b7c2049067034216a43628331197a21740718ea68c0718c42ffca690bcb365c47d432d8b8207bc19688ba8527189c36c8ec083df0a4c487806511e207bc2f288ca83df0a4c48785bb122207bc48445fb9cfe243a272c06511e20f2c2ed88ca85270194478826d81a2242425182b90796232c2ed88150b2623ea061c2ed05250196032890f04da17ec46584ad1efe032c06b88bb09ca09840618e3a8bf7394c136c3eb0b8201963a686bb1176242403f891100ca232c0f7c3071cfe2052032c5950b8201942f2881511e2174413681ee8bf30f7c2c840658b2a03043a689090b8201942f288bb0d7623c22f2c5db102a03042dd8909122201946f288ba80cb12fc25381ff02ee0d3412f81250d4201922edce7f121e3b2c46c82ed0e9a10cc45d890907ba0a4e13080d105261b0c36390c10c5213c437b45d185ea40946fc45918d06229a2b1cfa9054905560aa815909c5155645785991159014e25f80531b4d154e17582088a0b14142c8455180562c7a28fc20f0c89032616780c90bb500960128e128a2f06d410e87e28a2b237c1f288f4895723f447683cb118d07d60fa8b39195e0cd465641f583ea2ccc1998b3483eb0cdc0fa44818cde2c6a219c481030e099c2198111095513ae5d3827f176512ae1338187086637440b18079095613a46a684cd85460c8a255c267030e10cc6e8816300f215e46a6832305460e241c381b10812103c2d090288903061c13380791da111563d287b70cc21f1a215c3d911850f5e5d68455175d0f260ff8694872f04bc630432f89ae0f241de9098863f39e4176866d0c190a1e13090c10d961b0c3678d771a8618cc25542358aa608d4143431584f619aa17ec33d0c9e3a5216fc36706ca3422029c30700a50a4e6a180d105be145a134c5272181092669e880e83e713643bb41e783fe201a0a8cb2904fe2caa02bce7f118614ec46486130db219ec0a8826b100e231c27e80570539054645688c30a76232430986d90cf607cc46188c90a76184c36e86330daa348c36c867b0c0e1cac0f38053897e129c12f8177024a07fc72f87d5050a139c144815105a2031402941f3853a079e73f8806835f112433041a1950a16a455240b18d86430202ac37d07b2145a011c3a90046242427585bb073e015437a892b0fd6266c35d89bb135a149424086b50c7e222202ac3a90046242427585bb07ea0e7c02a826b117202a669288a480ab41dc484851500aa027629288f880ab39ec452402389d616ec20183f507fe14b473083a9073e0274011880504d63ea4368907710321224241880f097e01541aa82a71f6621040d7883a80ab))) (q (ReplayFast.packedGroup 6 0xa401e82110c8a1b8c0ff80a30de5071601d803d1cca0414108864503fe075c379410587d21a9a04dc02103ae34740e287a1013600f401f8469005e00b4015810481370a740e2809b03ae1dd4006802b1abe1ddc06c8f250f350a760158bc081373474016802b01360a740c781c505860be437f87a085f300a40158083161d0b0e017802b0e261c3c38682ad17690a7604d8d1d04e20b0c3f08715025e00340078011053a071449a42c384e20bc404d8d1d058615740eb870c85871c4c01e803f08d21c5c11e884881371d9c04d827105e21c220f6c26b09f9026e3b38d1d007a00fc04d85b30a8a11a40f6409b831e1c2468e8765005e00a426b875d0106026c59f82ad058507b668e876905f21d920c7c18f03da106217cc44919a10b0e3af812f0f65026e017802d0052026a14ec0290aa200bc0168c5b066a317a0ebc029005e15440158bd7066a2f3a0e2c3ed0d4d067601e823d005200ac3b482b52055026e5938c57066a3162010c74705f6008414e819d07a6172c36c85890136071422487350d7e1cba0e2c7a50fb642c43db409b80420bec14e819d00ca0bec195803d0042109c14e819d007e11a40eb83d30b961b6433d8589208210b422481c51fe211b425282c300560be404d836b0ca618041e88bdc838b00bc016802903ee107417c81c50e3639fc37142f9805200ac58e41d785f6008414e8e0b033b0f4c2e586d507fa003400780110b7e075c3f482fd126a0cb43e287b5055a0be406580d7033a1df2196c5cb0dae14bc29c87b506fa0ab41ce42fd94d217241e983e90f8a1ed46d087911d961f5c84686fc83af1d4c25183d30b961b6433d84c505fa138c196900b03ee00b401481d7060a1cb475084911c990cb60fb802f005a00a4397841d03ad0bf6222873e853b0a742de8758853b0bec010829d0eb2109c2dd83ed07d61fbc3f484490f790a7601082fb1bd216a41f683eb053a11541d587da853b00f4213803f08d200340078011053a24d43e287b50cc20eac3eb429d889200ac5df402180420bec1e9829d0b7a16fc17e8743005e00b418f8547088210fc26984430f461ea438689731b2642ca17ec02f005a1eb43f284d31d050a76010802f005a00f401f87431a3a0a7419687ac853b0bec017802d053a1e9426982fd08790a76017802d001a003c008803d007e0a741968934853b00bc014829d0dbe1cba14ec3d320c21b6433d83310f12129414e84510f3d0a760168029063a0a747f481f70de635643864331805e00b401e803f065b134c194843c85fb00f401f846a85bf0d34350829c83af25cc3834021804216f42df8747005e00b439a87530eb21d0c2fa831f0a8e1b64383843f0cf6110c4b940218e6a1d1c17e81d70fe217d436c867b05f60fd419680211cfe1702010c6e1007600bc0168021005200ac01e8701047e08440ff829d0d3e2e4421b814d05bd0cb6017802900562f4458b83351791075e17d82fd07ea004401f832d06fe17042968e7f1c8a158c3ac80e30bea3e1469a86d903ae207402b432d87a61cec29a803b005200ac01e837d0b8239fc10887590bea1b5c297839d060a2e4419a8b0885fb34743a142fb85f634743a18029005e0d5c17d872f007600f401f85bd0fa600bc01680290056137c17e833906662c5217ec02f005200ac5e3833716250bee39a82fb065a00bc014802b07aa120217dc2fd05f61fd43e68f7f0676035c1d486f885f70cb417d87cf0f6200a4017802b07c2120217dc32d06621b0c6878e670f820f8c17d43319efe035c19d84c70752394c19887971a2a1fc2198cf7f067600bc0148357027a0cc219dcf7f01b61022198c0cb01ae0674263432d805200bc1ab872e863f151c3ee43058dd207fc3a342fd8b7600a4017835705fa04f43d683e30f810bf6014802f06ae1cbc17dc02f005200ac24042f9805e00a4015862c85e300ec01e81c103fa147a174c0090a8a16e474941eb83d62d2215fc9f316d507ee04181fa856b08b403242ab906e21e214ac2f11c9a0c5c123415d82ba083a149c52511f9091e03c8294843f19f40e641f19f623f8c34c41d587d60f141e184910a223c5a0bec3eb219205f43bb823b1fde068605f8ba682fb16f403288bd07d6188c2488f7f0196394c69385bd021a34c47f7817d0a92091c31386250cf6186448588db119a22a4252900b0a6e087a0bec90b11b623344548905094a39bc22482b50c4d043669380cd0342242c004817d07d60434707840b080e040c16e8e44821b033446d88e907c605f446682e912160d8c3a981a120e60fac2de890f0676188c4828549021a3bba0bec0cd0ea627dc12e81f103aa05f2121cedf086104362f9810d1e7e0be2066c0cd034309dc0d040cd84c2090c41580cd109e09b626c88b107de22bc1f183eb0eee22ec11d8897017e08b45d1424384c21ca44fb825d03e1033613088b107de22bc066808307c607ee84d865103f107c60f8818520e507c620b81f083f313041748363067907c603c8e6506ee0c147448f3683df0f9c265808305f906860be82610342349c45741a182fa098471381a1109e27dc1958e670db2033433d84a303fa40c484b8554834309844fb825d0306349c0d088af0996399c06686d9094619ec0f881ef116107c67328243207507be13088af105615541b18c3703ee07c445b417d82fa) (q (ReplayFast.packedGroup 6 0x235a18fc21d1b890446295830f070a159203bc50b0a3a09440888edf1b363cec0b380bf0b6237c40768403080a0e3c0cd835501da3ac42de8077063304544604199905a234415a8d810332229203bcba506421bac13e8076860b413472d42fd87ca230a17dc44505190be613789f705c90bc62208fb708750ba60e9820a85ab142c30442ab8ae213fa136c59504d9030e1ee80c2839f073c155407f80fe05f20b0c07902c102b61a980ac819b15ec06642918af212d20f3c2c503cd06160c28680815b02b41a741e385aa0a42051c28f0a16144c051856083af0d2c0f181d706810b9605f8bb284930654124406b9dba01aa0e8c4bf0982260a01bc1d107c60ab401b42e1829a088a16fc4bd1e390b2e26b841a855f0f6485d426d87be14520f9c19b1ee23902060c0c10b7616f4157417ba0da140416540c182f615740bd80c1116e02d42a282392151030616f84ad03e6030426c817b0a8a37ec1e98915126624e42a083cb21521a3c113844305c209b469986c90a0241aa170c3cb095a13c46b986710cf6402c49d42df85be030449e42df82f6109c06082df0a52151449d800905d2157c843840e83e707cc0bd42df8a5605ea060c17b0a5622bc2a28427018202fc704417b82f60aba161c4470892250a0bdc23b058639fc03288b102f602fc24f82df093a2e9a16fc5350a4a225c45788b9100a1304116845103fe3c72161c32f07da01944588e4f08c208ec45988b900120f6467c426d9be609b449c42af917a22c413682af0017148c00542af9b0222ca152c1390be50a761d3801c84f30f2c65a424983fe07320a8c1511641045608a80648483211c11ecff504fa0c62108c0d901d9083627c83b283df12fc16f418b8946148c83782ad0d1a36140c58a690d4a430413e8ff0839312f413081c883cf0b3c1698ce283af124c24580af075d050e0ea80db0815000e0018142838b000c21941c380060d620c4c003031106c600182e4833b000c2e2418f8006070a0b7c00320c90586001855680c7000c0314157800606c209ec00302dd047e0018fd6820b000c27440a380061dba04dc00320e5026600186ba810f000c7a640818006353202bc0031f89011e0018dec807f000c6a3403d8006395201dc0031c0500be0018da2805b000c681402b80061b12014c003041900860018d4e8033000c00c401d8006011a008cf29188d003e25f8086801b12845324003801a004401087e900061d9c44a87d6801b000c01080110482003c0068361097e055c3a984a31a0a3efc24b847f00ca1c1c18f87350e8614ec27b85590e5e0dc4807809a802300443a38003097e00341b0801d21461cd200ec6d90cf6173c374401180221d1c29583a900421d4c251800f000600341b0803d0e521cd470b853b0a26184c11c86d9086a1592008c0030b2a00842e0800f007600f4014823f0e52385c28980110c8a083c3ee845b0e8e000c0068361097e184c36c867b09ce11b4251801c8023003c70b851d0a16099c0068011007e07dc3ec8dd1080238c2014c0030b2a00842e0803b007a084418286448043003c011852d1cfe00840168003005e00a4015875a805300a4391402f8ece00a43be402d8a5a004401f826b1f2a158c378402b800600341b084bf1f5e1b6433d80651d5e173c376826b049100a623e80648043008c2df8020801f0034007802d0102015c001809900520f9439a4029805e00a47cd802b000616545de873b01ae0fcc13c4099801a00ec01f83791ca61cea040c03b007e1aac259837880af00b400680cb000602041b8805705d6000c39a82090e8d02061d6802d007600f401f808104d61e9a040c03f001a00ec7d48378805b1cd401680cb0006003404080d701320dc404d87cd0fd2154c3c9409b8e760f2c39640998102035c00780cb00061654170872f01320bb439d4099800617d436a85c9001a0d84014802b007a3cc427b81ef0f861c4418f8761047a1f1c039822d1fe50206040800f000604f42ca827700562ef2040cd27007600f401f87a6801f020406b800d07f2000c2ca802b001d020600683f9007600ac01e803f0f4e2f04127802b001a0fe41fd8bb316fe09fc1408b970d262e9a03dc23d00bd00b6016800d00560fe45ef402d805200ac2cb8003001a10140168cfb07be04f469387b0805b00ac1f28bda80071d6468e8003001a00f401f85bd07f210141ff8469007a08f4014802b055e0672001c759000600b43a382f10e0d00b6138818e800701ec3a9874700f60204137800d06c20bc401e823900061c1c01680290cd1000e004825d1a3a07dc3a184bd03920264290852700061f6a040c07b02ae00ac5d9407b9daa00ec01e821100f600bc016802907da16d47cd809f02c2383203dc00d007600fc6f78378804300bc0168011007a00fc81e861109060ca43c2400f84ee2f02006c09b0eb2003c3968021001e00343a3807b0d4e04141e980810e7501ee01081d70e5d00360068ed50ea500363a3803b001a004401e803f042201ec32281e7054a1c12007c0210e8e00ec01e800f0146084432281ff1bde1c0a051c021001e3b5476581d70f51003e010809b0e8e0bc4014802f001e1c7405181d70f59003e010809b0e8e07140178029001e0a7419583f10ab5003e0078ecb00f2047c77990b30daa3b44534825d04d21cfa14ec03b005e) (ReplayFast.packedGroup 6 0x8ec098c27b18c502a60028d25015204a60ff8f01114102a600280a8824304840cf40b383fe3c02055c8ed00ca1144477409b800a170204ac1b72141023e26c8e890b0d01fe230854905b500460e78644800b16f42dd807f000a242445287fb121500162dd807f015615c400288a90e3e1c8429182610946311c14386cb0d921b0c367884d0b1219dc319808f114612f42998449039210b41198011046a153c10185d3074617741c882190261023e2a4808f113e0fac3118d27054a026a047c26100aa2272002c5bb000a01fc055809502fa14dc2b888f311d20a4c04740ab8b7a019204ac2610a46430483f86c880ff16f403285bd0b76001403f8095015600142dd88bc8157148c44b822d1e16201204ac909128e2464410822d0a6e148c3bf86c90c3219dc7c58443058622dc8038089825a088a03fc5bd00ca001444b8005117200142dd807f0a4622f203fc005011201fc4938d27019a4304365867b115e22b484d8094811300142dd8089117a22cc4568d8111610256060884e811300142dd8ecb117a025435b8a692182097445784b70a6e08b4260808900f207dc0fe8e8f109d02563c388b4811f08541be847b055e0df48024089812a22d203ecde71e61017e800861e80b7098402a837d20721b0c239404b85da0ab41ea86051e6100462518010802b130c2608852800b16f42dd80050096016c05f805f011e20b407885a50b420fb41fa83d3177219ac3a2807d0ade005475386d30426097429f8fef0dd6234417684c106fa002c86086cb0d92193c19f839514221ac200ac7450122082c09d801505e214fc37582b5011207f45c6408f87d6267a02fc05f0b7a16ec002804b07a60fe41f58065105a23447f78deb0652034c07080e31e7202cc00c405f817e012c00285bd011e331402f408f8b7a012c29f8005017e016c2dd869b001210240aa837301c637c4740815080b702fc00283fd080a012c2de80db00b50226452886910ce21940c5886280b7267c02d808900bf017c5de408989ae126c1ad405b8bda02ac047808909ae016c827411394d2041e6cb88f881670a84191404b8096001405f8b98809716f411d401f89b6200406281ce800b16a4059804b000a02fc2de823b057d001602580b304e216a4002826701da3da409c40058b7a14fc00285bd0b763fbc02580b304e216a4204814b105a02fc105801f03be04fc1e58dc106e20c4a025c0b304e2169c2d485bb0b7a15d420284030206041c7588f6908c60f340448489002a004c1aa80bf0476012c089882d1fde23442ba827108c602fc074848b07b20df42b7853f04e2082c12c821300161bc414c8b930cfa14d43ce850310d5012e138826700963b840ae82ba8227082c5c588010cfa136c5d083cb06260c8c3df8129028a073c1ec811319622bcc6578c4107420b3c0508a90820f101405982710b5216ec2de8153030e05ac05ec20b0476041c4008313017a0f2c7bf84da82d7040c1388267017e3be403a81b11dc20574107816b057a08ec0fa418782a6040c20280b304e216a42dd85bd030e021c1338fef1df201d40d88ee102ba0af40f58328830f02cc2d481871efe16f441641878b7a14fc0a980fd030d054e20280b30b4e16a42de80bf01ce054a0ccc20b020e136c0e783d91745054e7f681990476054a0ccc3231e660662059c0db01650666375805f1c7a12020c3c5bd0b763fbc00588d1056a146c6c0881a82a73fb419182a31c7a38dc19040b384e2054c2ba85a9049e02fc2de85a304a202cc105823b048102ce05980590811054e12880d704e207140a941698a4a14dc75b41538b4616a42ba80590b7616f420480b3017e054611d85971fea20b47f783cb0651052e8078dc1027302fc0ef40bd966e2fc205cc547087d010e22e804309aa209c0ce82b30272006204ac45103b901de7828e2880eb039c025405f8dd60f74416404b80960ea402f404b812a012c204818700ea017c0da80b900ee036c01e40b9a03202e203ac4070097017c03a804b017a10142b340bd836a061c0258d9b0173036c12c404b80be01d40c380952032096412d8eff078206d414885fd0096032c1b0811b0a560e3c14c80bd01720aa40338a59029609b44d3414b85d60c443218de70772238205ec14b0552019c1e58514817330d43448c90812b05a411c407580be06d40b382e3030e11942fe804b00ea102c03b851d04a608746b6836d0a12054c05e827a80ef059c2bc824280eb0b8c0b3810480cf0bf4215895880c30bcc185405f8096061c14885c10fda0184289825901b6017a030c7ed009606d4148821d00ce35b416d846100c1019e10e81b5063235b416d40618b82019c172404b830e012c289825901b60182033c6b30c89018602585450fda012c10e83050b46017a025c21d060a06d46f8815b030e17f4148825b0af201dc12c831f01ae034c05f87ed01b60b6c230804b0082048c711801907020c3c2908ff51fde0664225404b830e0c7c0da821d1be2056c16d846104b617f4182807704b2036c3f685b1017e15e40ca836d002e0e1c0308095053e0b5c03a83ff018e012c61089f101720a041418c988097006c16485e300ce012c11e815080eb01d414e840885af3dcc84e82d7081101867118e110166010c0304329856a22620f5c82d0dd60f2c0f5432188c207d60fa8ba5022a)))) (q (q (ReplayFast.packedGroup 6 0x128c0149013081607dc35b807514d2097462341c990aa15242a281c9027704ec49141c98a9207c411e81c90c4206da0f8c54511a215142a480110596230c256852303e2247c49081fd005107c62a4854500220b2c46188e30a261884829898507961ae44c7408d8c1e31540468b3a833300142a2819784762344652416b84ca202a008c09b002104ee4ca887b121207c44c840cd819a22ca059c5271169019e05780b306920c6c16e40598cf6181c0ff847f08ee0bb41778fd90b9e408c6d34037825e132401b40238752039c07480db07121004191840307ee09447bf816b0476019c754802300ea385c09d85130b61008e20180db1d56002411d80bf07ee3dfc02c8513004501666a9853f1d620662011c40301b63aac754857907ee016412c85ab0916118c29f802280cf0e9c08283f704de0a7420083230806019c0b38705032e201a033c4010646100c1fb870500ce0e6c29f8cb6853b100c20083f70b3a0c8c3828067065232da137c07502ae0c520b5c4010646100c1fb826f08020c8c20180090e0a20ac0b5426f82fe09b43828bfb105609ba128c40305c9073612881cc81cb349c7b78e011f09007e00f8312817b1d140728ba88047008c05e401f8046007a0e8c02303a10a4e011829282ff008c0bf410d8046043214dc02309550a5601184988523008c24a4287804625a2141c023055109d601189f684df008c498426b80463fba129c0231d8909460118800849f008c4a0424580461d3a121c0230ea1026e011809a8483008c3e5423f80461db211ec023124908d601188808467008c44742258046217a10ec02310f9086601187ba842f008c49b420f8046236a101c02312fd0806011899c83eb008c49e41f3804622f20f6c0230f0507ae011878083bb008c48541d7804627120e7c0231259072e01188928393008c4cb41c7804626820dbc023133106c6011897a8347008c448419f8046260a0cec0231355066e01189c0831f008c137418b804622a20c3c023122505f601188e882f7008c47941798046205a0bac023120905ae011896082ab008c43741538046255a0a8c0231199053e0118822823316140af811882973c8c0c782ff060200620a2c2d105a60b1a09fc0230bd6199c1d2854b013504ee24884830aea0ba405b808e8273117c30941379b823ac420740f98ce219d432785f11ce203e41b080fd081d04c6002811d05ca038c7554129899642d47e84121800a035c0ea411d80460be2008c20b0021042633d82cd03450326697859a804f009c1ce40b383ae1212052c1631dbd01b626b8294804b00942f5404f809e203a034c53905f5013e03481ff094e12fc4508faf0a7a1b6436b86d5051a181c33d861914d2173c1688369014209947d3804f03c210bc1c984f302ea0c341158229044a01b2034c8a10142129c0ff853d051a12fc7d786d90cf6173c16886dd0c661b5c30c860704ca3e9c027842f07260a24279817902ea08ac11480a5044a17542f08d5500d20482050c02311f9013e0ff84a7097e15b413a83931f5e14f411586d90dae390c303867b0c3213bc279842f1fb2173c11280a10b02013c04fc76b1dd101de684876280db17544e8819e805314cc03b4023817e02cc014823b0046013629f8ba6804714b4026809f07da008c05980291cfe36e42c6858f0906032407480e3017e103c02287f3047e191408e838f07020d0c084837905c610e41e4806c821300a4011858f01d2038c05f8109081d047616e8109815e21b2064c0290b1e36e4026809f07da008c0598e7f0b5a08ec074840f0fe6162a04fc023009a00a404f80e9081502ce014804d0a8a008c055d0a71e921a3a026c04d0052008c71c8572809b14b401180290b1e01341d680e9081602ac1a483f0815700a42c780e901c61bea026c0291bb6042473f80ab11ea23b403288ef01661e6402640ab815603a427e40ab815600a4011840e8157042447a810911da0d8405580651d5e23ba055c0291e1202ac73f8109023a254c41f80c9127d047640684bf06c209240ff85cf0c8a1a844d78d0f069a02d46d640ab86c20424014903f03da127c47a80ab00ca23bc25f848d09c10116022804106f10426014857301c6072a064c30711dd02a610584db0c890276324884e80ef112416f402980ee00a400288bf013a001469280291155026614c83611e0e19fc2364077813a00a4002802304d61b4424f8483013239fc40c890d166223d447f88ab0a4a114429b87871e3601dc35a89070532185431f850511d60f640bd409d8b7e0192044c29b1721018629d83e1001d00a62df80651cfe0184014881280c339fc014880f0b7e0182026c80f009a149422886e51e823c047578fb30f1e1b6436a820304021a1c69188050dce108406485f7038e0474084824480c33c040a7878e805304e41358129013a00a445288f9120208b470c4029825216fc11d80050052065410588a510b608b409840298a5a04a409c88a5071a02a40ca80050b7e008c69d848300c20224378838f107a3e5406980288113066c0f981370881018611685310a0a066c0308ea50dae186433b8f8b0886022421e4139825202a445c4129800a16fc094822d0272070411681ff1f5e1b74319828b097e1b6433d85cf014a129c298828d0892115c22c86d70c321e3c07f873d042d04e60ff81950416) (q (ReplayFast.packedGroup 6 0x50a010c99b07c625f200fc01f004600841e98df70a9900860108023803e009440c401f901a007c40c83df0043203c00c85271b2e16dc36182631071007e0108005004a006401180450416007c3224023800a0472010c00500420fb4015802310490086002801900420b940028028804300f401088351212148c41c805b0022208201ec005003200f4098821e807b128c0108019188e1b0c01e883300aa004440f403d800a008400c80c3002204c404e402b87da387a014c0110971008601080258242012c26c812107d600143bb804901960ef44018df9004a20c43fd88ac804b200c00c84ad018239bc23786cf188e0192010c005023a00a432580a8803300641328021004a206200cc02100320994032880f0f32204a010c021038a00f401583cb00320ca411d80bf01362e9a015c02b0032019401e87730476026c4688cb4807b00ac02e801900ca23b43cc88ee8057006404d8021004a071402e88f50032233c7f2823b04f10096008802080330084008801900ba00841328025038a203440c881307be42cc36a8a691135009600c805d004a00ac46288cf07be226434186d514d2395c463402b8056017447a88eb1b02149c47f402b895a008402e808300560f7c258402b9fa614ec29e889c804b0174132880d100e206417583df1d3a12c42cd85cd04190066132802100d6071402e880d075214ac40c8813097e15f42bf825d1fa21b643438019007a09541c7802b101e0a64151819300e23c0c12b80ed102209ec05a81048033099401081c51032200c29e805d101a12fc7e886db0bde1b5c297861907be06cc372825d0196034c00c8f3902d609ec444837d00e601d410481c1073a03ec385827f0502040417782c5010a088c012828c80d715f402e802104ca15ac03d808d119e231446484bf1fa21b6c2f786d70a5e0f7c05f88990a7a02ac06580e1011e40a446181c111120df4039807504120e7407d870b02020bbc162806b010a04fc56640ab9c2e023e10988c50536230c2098c1c811b0174132807b004215fc1e58083875223d444f853d11de12fc2a580830196385c10988f7044e09f431d90188107227c46f851511ea23bc25f808300e614041df408391ea227c39c873711de237c29e868300e612fc36b827f0502040407f87630c32003c14682cf05c2342203dc80d0796201a03ac0ff01ed0176010825d008d008602e80750a0e09840668021056222b202ec261019a0084456850701820ac40bf40218a0e09d4086825d096e01e402e8e270aea0234002807b2076074c102800905ee0084108810507f6133203dc05d00eb012c713405d84ba09d402e9035023640ec0fb8507097e01e42518261019a3b2c45783db1bae30ac36c857d0d0e19ec2738361064641e4685405d84ea01e428384a304c2033412e884f1d9622bc1ed8dd718561b642be86870cf640c41b080330646378c685404b84e60232024c00503a90116138808c806f1f240a281e719dd004601b8009005200143258d53002201140e28049215e38d477540498092001401b80290242354c3258011008a071432281fd109a214c42b885510a20f5485581d91b9d004601b8029000a192c0088045841604d43224011806e002401480050c96354c0e28267002201142074011800a00dc13380bf0052192c008810307f6012c02e80e7036a056c03f8dba80bb00a400280110206012c2d98037017e192c770815d1a5a04545f2404b84ce120c2d7866b01ba023c2b44011806e002401480050c96354c090840b017e01740088fcb015100de0258029000a192c6a988a5006e21e403a8964806f048401480051aa6192c02588a500f600dc438888b0cc2110c3478518806f00dc01480051aa6235a01bc8a5009600dc480407b930a21fc4b68037135101d6480803711c9012e00288a5017e01d48038f49009501d600288a5017e057c025c031052e2e9a024c029000a192c0e68049005200143258d5300ea384405f80cb0242071410783e300f6068c11a815509820df417683630776012c33882b7046501ee1f180051aa6020c03d819d1cfa0c2203dc083000a354c00480ab052a054c03d8363215e2c52055c08307c600141be82ed01f20eea024c029000a01240db8009015501d601480050c9601d470b81cc80f702fc5844075809200a400283a90a161c641474049800a193401480050c96354c0248075081e07340e28267008b0114857807a80eb00a4002864b1aa63ac403a81b10bb2068a03ac0050052012403a85b107f6354c3258103017e04840e681c5025e0574322829103fa05541b1865a825f036c3228295052204ec09781af03fa08ca09dc21d040205a411e40db8b3a09ac5d34075805200143258d530b5e073402ec1c504ce01d48578406809300a4002864b1aa604841cf8009121222940d881b7034606741298083027608b4444804909a2198c153861d1ce900a6002808d0b5a09c401480bf081a119c02e402981b600a2026c23b009900a6090808d017e09c42d680050052144c5f183d91c2e02a209dc8a5034606c401b819a825f073c0eb81cb006e080a046c0050c9900a62a28005005209c40cb4029839215142a48005005204ec44e822d02d225944c98083025e02320b4c62102d22632014c5450a9200140cc85ad00220874431887710f621e4291822d0012) (ReplayFast.packedGroup 6 0x62c050878f1f663c047578425046208bc05340039db203843a2400180f20034000800300120a64191848707520dd401d40098012000c0fb802d04ba00cc25080150886167c0c3831d051a1a942768659083d00560018001001a00541028207005e14ac11c8564802b003400b83a90029005e004800303ee00b412e81c5006601e425b8443007e39341738ffb10ea007200ac00d0006000429586930ac900260168003034e07dc000825d038a0034019852b00f212dc0ca85750012011400b8ee100760a6400a84a1006e138c35286a30d4236146918a690c16365c0f98225041e05f401a816d1af642c40a3403b86461bc405d803f02de044201bc443088a15940d68175044e013200ec4a10826167c27181f3044a0aac3504017800600341028005047201ca001c003000200b412e80330942003403c84b7003a060c05a84d50372049c08d8d6d002e004c3ff843b0086110c01b82990f72108c32c86a5078e15d41928345030d00de12382f0803b000c000802d04ba00340198079096e00746b681a9006e091c2f98326806f046c14c87b9044a00d42218fe70172123c0f140358942108c33f8fe8803b01e400e400380f2000c00ec117037e0a840c44003801a000403c80030a560ea42c285648007059c2e1807500760b8c1914001838a003403c84b70a2215142a3800103ee007469a8e5305ea070c732800301aa0d7413b8fa50372050426e401d800207dc00685470a8a1434016852b00f212dc76583a90d2e06cc28280e901c602fc15181890372161403a8567006a018c091801c806b3b2c04083f10811000601680e9001a00b42a385450a26143403c84b71d960ea40d985050546062400081bf02ae13740c28317023d00061d481b30312141415180bf01c614ac2a38ecb0d2e1514286854b00f212dc0ca8d6d035616144ec80c70002059c03181230ace007608f831707f213740f480f080030004181801d08ca02040498149006e01bc6848ae8805b07140068079096e05841d481b3005a14442a3850505461a4c0c48d37037a3b442b38163002617440828210805b058403c802d091e161c22680a5070d00b625b802d06fe34d472981c3006900b600681c502c207dc025803300f200b4459817b11ea098402084fb0d9e032c319908f01d900b60e2800d0066012c0b081f71d96093c03c84b700aa016c45f802d115d016e765800d009605cc06188dc80ab12840c381d1041e0f6c1768dd700ba1b640ba867b20aa138c0b88443037a35b421d404b8a5601e42a28009009601b40da810f02ca1592025c04b001206cc2a28079016e15d425b8189037a058c052801d070e0dd4191404b801206cc2a281c500f212dc0768161031206f476880a500260d7c06c4033814200cc02588ed212200a2025c03311da0dfc0718d3480673b2c46980a1038a030c45a400d838a0194025800d014222d402a88ff124e3b2c47088ed00b6234a006c1c500660034032809b05ca1e640bf403389420194228804b00f2097403f8e2908420a6408d8323022e0d840fb846d0d4a1a8c33b8a69006501fe12e84a108a2196434386c90d7a00ce2c18f8b03150036250806508a2012c03c84b70066046c6b684210cb21a9400683611c9a0c8c7fd825b1f5607dc8038ff120222352006c06508a2128408d84210cb21a946b6838b001a11b425d84c303ee01fc81d900710b100ce2288079036a40dc01981f7013101ee002827680eb059c23240738a8a0024853406b832a07fc3228693023a0044124825d00e6002c652828503b63974318862f16762fcc5348d0f01ea01ac859818680e7065412481ff0c8a04740088075017e01cc72e8bc080e7065408e824903fe191403a80bf0196004434980290316061c275807302f901d608e869300ea1aa46e68fe1016e1bea03ac2d5014602fc0c6886c80e336a46ee406d896e01e40dd406783fe00646cb86cb0a4e042423c8f2c80ab00647df400b80da002c416802380460024003400b80da019c468826b0016004403880550162001a038d02d00c901b6038806d000d01c67f283e707be1bac693882c80db3f94135800b003216da035c77f00c901a6287817a80cf0064135405d894201a2011c0050045013600c8d8c8097148c14940458aea01b2020c01904d1008600c81e0800f001c01088b900222432003c8e50096001c0ee80550d86041a016c01902510086452800707be077400c868302261b52003c007013602fc0264007804201142bb854b114a0dfc4e483a91a4e02fc3c68e3d00ba052c023802d1efe09ec126835f0a8e000413380e901d604f408c806707f210c401b800703ca03940c880410255001e06380ef0bbe001c0998097045234242eb865506de0c3456440679a1a019c436405d808a035c010c0210a8a0174022402184ee01142a5864d017e2eec6938021177a0ff41fa8bb916de07740108bbd07f22edc360830d158a3b6400c80bc808b01144d6898503ba006469584f500d501161d480050aba25b4038893f008a21fc09b85d880e31a3c2218031044e0ea44c288a50a8614ac0ee856b042a088430d86170d0e269420984a90a4e107c1bd86ae80d707746cb89a480bb00141f58dd2809700640ee4049850e067c1f181c6807b02b40d2402b9b2e23fa010d0cf004100a600c82e4804b037c7bf402387d6))) (q (q (ReplayFast.packedGroup 5 0x22240be401781fa09ac145400f802e0cac002801f003600640ff84a3097e349c13685b700e20d4427681590192003c399873111be03fc08082d1056200e200bc0050b2a00941f8801f03fe128c002802504da00642db84ed001e0d8406480fd002d00960028025003216dc293804e804f422400e401b803207fc7df84a3097e34ac1f2853b0db21b5c2db807106a2003c06486070a5e13c40ac8bf705a2040421780271a12377c3b182368023001425f801100361e2c00f401b800a12fc00d8d27050e377436e86330daa348c36c867b0c0e004413a81791c8e08fc029401184ea00ac0f581ed0022129c0ff801b075a001425f8d27050e07d410b807106a214ec030836506ce0564064836301fe377c33c83cf000a165413b80bf177500ae008800500323efc25381ff003612fc00683d300e20d442db815909e213b400780c90e4e1c94458889705a203fc08080768037001413a801b03e602cc13685b68037006c4c4880c803712fc0ff84a70f1607bc1a68125060e097c0bb862f0d42006c4c48f1305120a142e7824100a203fc080809e8023007c0a74005800a004445f8187094600ac47a82b9018603441e588dd003a3b2c01a402b830e00440bf800d0066032c01583f901c2038c05f83d7003a399401ac01f0b2623fa015c011005500ce0088015005709dc32640159f0a0c042488489001a349c2bb83fd04ee02fc00a813c802300dc008802b010e23d40e2801d00320f2c13380bf175d00ae01d80370032007c01a801103fe00ac0238d271df60ec407488dd017e00741fc8363011100ae00887550eae22ac01b801f003200d404d854b03fe23d447580c5003a00ac01986c90a4e0134033852f0a3608a411584530f56222201dc037003e004406580d711ea23ac00c80c507b200ac36586c300b201f201bc011030d00d603582e48067013c47f4023801a0f4c011827705822bdc1868cba8063385c06580951e6100be1fc8bc0805b0f4c0068282803b00144678007003a054416c8151003216dc012c3d3001900760a88019004a253c293801c804b054400c83df05b216da00ecfa71235004e00c818a801b001c011800d1a4e026c0098087008e02fc5f1804900d6007a009c00d013619340118276801b271c05f800d008e0434006804704ee2ea2006c025001a349c02b8013011602bc00bc40d08120ea404d400d817e179c05f81df01ae01ec006400b87ca08f2002c017000a08ec00581a0802f1a3c7a48030801b00345de40158296017c3a2818f012200f4430400d961e03cc5b74009800e00340e2815100ca021c004400d84ce026c01440098022061c121824502f6) (ReplayFast.packedGroup 4 0x240e282c50a96007417585531ae600c406580cf04260c5414d901f0822070482a822b0216060433283a480231654016400b9f5e002c859400f8022003c0bc4011800a12fc2ca800f005a377436c867b0dba18cc30380710886005c2a5801f03fe0044009825d06a210bc14482271dfe006c6938e63004e083a00dc0050486040407f84bf00e205646ee86d90cf6173c16886d70a5e05ec684801b047a0df44224013800a1654007802d03fe12fc012822706a200440238ddd0dae14bc30c80710886005c009806902fa14f41be839d04460a9c214812d017205d2012c0050b2a0044023801f097e003c0168ddd0db219ec2e78361004a10241f8832b03fe005c038844305a21b7431986072032095406580bf018e00ac1a8842f05120564080817b0066016401c8209043100ce2a9817c8057007c0128011000a12fc2ca800f005a377436c867b0b9e0d84204801700e2110c80c8255017e031c065804707e20cac16886db0bde1b5c30c8243048a004c034817d0a7a154c788810104fe088c0a68038804b004400284bf0b2a003c0168ddd0dba18cc36d85ef00e2110c00b801f03fe03f414582272032095406580f6802f007c0ff800f000a12fc04d81390db21b7433d86330b9e005c1b0840e803f07fc00783a90136191405f80da8037)) (q (ReplayFast.packedGroup 3 0x640e28087000616dc16085270535000e0028001001e021c13640018006003c000800500120074158889f0012006400780051f5e3e9c36a852714d2008400180010535000e00780010012001400c8d270b2a09dc00e800b0052003405f83f907fa000c011400b800a165413b80bf01c600545e04009800a0024009859504ee002c00e800f1cca003405f802e8017002400980050b2a09dc00586d70c321b6433d864f0022349c0c5817d041e07cc0fd859903f239dc11281f70435004e0048087001d00260c5800500161b5c30c817b00221b542e4852f0db2003c0ca84bf0b2a15b429e817d04960df444481f3073a) (ReplayFast.packedGroup 0 0xe00140048001001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23151 : (runProg 6 (evenMask 217) (s23151,get4 s23151 0) p23151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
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
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h11 h15 h26 h31 h32 h64 h74 h78 h91 h96 h106 h107 h112 h114 h120
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s23151 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5071,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u32 Z1200 32),Z6094,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u112 Z2498 112),Z7421,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3519⟩,⟨⟨(R u15 Z296 15),Z5290,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u32 Z1620 32),Z6562,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2736 53),Z7661,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3775⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R (R Z5408 u26 26) u90 90) u120 120),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u117 Z1917 117),(R (R Z6880 u64 64) u110 110),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2928 57),Z4180⟩,⟨⟨Z1044,Z5751,Z1044,Z1044⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7212 u11 11),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R Z3179 u64 64),Z4413⟩⟩,⟨⟨⟨Z88,(R Z5111 u120 120),Z88,Z88⟩,⟨(R (R Z1364 u11 11) u31 31),(R Z6226 u11 11),(R (R Z1364 u11 11) u31 31),(R (R Z1364 u11 11) u31 31)⟩,⟨Z2582,Z7461,Z2582,Z2582⟩,Z3589⟩,⟨⟨(R u4 Z347 4),(R (R (R (R Z5321 u26 26) u90 90) u91 91) u114 114),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u106 Z1743 106),Z6666,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2754 53),(R Z7696 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3826⟩,⟨⟨(R Z888 u26 26),(R (R (R Z5477 u91 91) u107 107) u120 120),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1971 u110 110),Z6934,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z2946,(R (R (R Z4255 u26 26) u90 90) u91 91)⟩,⟨⟨Z1098,(R Z5816 u107 107),Z1098,Z1098⟩,⟨Z2252,(R (R Z7244 u11 11) u110 110),Z2252,Z2252⟩,Z3243,Z4536⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5169,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1447,Z6342,Z1447,Z1447⟩,⟨Z2665,Z7519,Z2665,Z2665⟩,Z3651⟩,⟨⟨(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107),(R (R Z5352 u26 26) u90 90),(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107),(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107)⟩,⟨(R u4 Z1822 4),(R Z6752 u11 11),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2809 53),(R Z7747 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3868⟩,⟨⟨(R Z968 u91 91),Z5564,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2007,(R Z7018 u110 110),Z2007,Z2007⟩,(R u57 Z3014 57),(R (R Z4293 u26 26) u90 90)⟩,⟨⟨Z1129,(R Z5864 u120 120),Z1129,Z1129⟩,⟨(R Z2342 u110 110),(R (R (R Z7264 u11 11) u31 31) u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R (R Z3312 u96 96) u120 120),(R Z4620 u107 107)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5207 u26 26) u90 90),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1504 32),Z6470,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z7631 u64 64),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3722⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114),(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨(R u68 Z1862 68),Z6818,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2880 u64 64),Z7820,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3962⟩,⟨⟨(R u68 Z1006 68),(R Z5703 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2030,(R Z7186 u11 11),Z2030,Z2030⟩,Z3100,(R Z4340 u91 91)⟩,⟨⟨Z1167,Z6018,Z1167,Z1167⟩,⟨Z2418,(R Z7290 u11 11),Z2418,Z2418⟩,Z3373,(R Z4696 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5077 u26 26) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1229 u96 96),(R Z6182 u11 11),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u112 (R Z2502 u110 110) 112),Z7438,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,Z3533⟩,⟨⟨(R Z328 u79 79),(R Z5302 u114 114),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z6594 u31 31),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u117 Z2740 117),Z7671,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3782⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5412 u26 26) u90 90) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1935,(R Z6905 u11 11),Z1935,Z1935⟩,(R u121 Z2933 121),(R Z4196 u91 91)⟩,⟨⟨(R u117 Z1059 117),(R Z5794 u107 107),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u106 (R u74 Z2177 74) 106),(R (R Z7226 u11 11) u64 64),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,Z3183,Z4472⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5129 u107 107),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1399 32),(R Z6290 u64 64),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2623,(R Z7467 u64 64),Z2623,Z2623⟩,Z3595⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5325 u26 26) u90 90) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1770,(R Z6686 u64 64),Z1770,Z1770⟩,⟨(R u53 Z2758 53),Z7710,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3830⟩,⟨⟨(R (R (R Z915 u66 66) u90 90) u114 114),(R Z5500 u91 91),(R (R (R Z915 u66 66) u90 90) u114 114),(R (R (R Z915 u66 66) u90 90) u114 114)⟩,⟨(R Z1976 u110 110),Z6971,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z2973 121),(R (R Z4260 u26 26) u90 90)⟩,⟨⟨Z1107,(R Z5828 u120 120),Z1107,Z1107⟩,⟨(R u112 (R u106 Z2280 106) 112),(R (R Z7248 u11 11) u31 31),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,Z3247,Z4548⟩⟩,⟨⟨⟨Z175,(R Z5188 u120 120),Z175,Z175⟩,⟨(R Z1471 u31 31),(R Z6386 u110 110),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2671,(R Z7542 u110 110),Z2671,Z2671⟩,Z3677⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5359 u26 26) u90 90) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u4 Z1831 4),(R Z6759 u11 11),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2819 53),Z7766,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3876⟩,⟨⟨(R u4 Z976 4),(R Z5583 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2012,(R Z7031 u110 110),Z2012,Z2012⟩,(R u121 Z3036 121),(R (R Z4301 u26 26) u90 90)⟩,⟨⟨(R Z1151 u31 31),(R Z5869 u120 120),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2347,(R Z7273 u11 11),Z2347,Z2347⟩,Z3333,Z4641⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z5220 u91 91),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1535,Z6487,Z1535,Z1535⟩,⟨(R Z2717 u120 120),Z7640,(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3729⟩,⟨⟨(R u78 (R u74 Z690 74) 78),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨(R u53 Z1874 53),Z6824,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2884 u64 64),(R Z7827 u110 110),(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R (R Z4128 u26 26) u90 90)⟩,⟨⟨(R u68 Z1013 68),(R Z5723 u107 107),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2046,(R Z7190 u11 11),Z2046,Z2046⟩,Z3104,(R Z4360 u91 91)⟩,⟨⟨Z1175,Z6038,Z1175,Z1175⟩,⟨(R u112 Z2429 112),Z7333,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3384,(R Z4716 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5083 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z6197 u11 11) u31 31),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2507,Z7445,Z2507,Z2507⟩,Z3540⟩,⟨⟨(R Z333 u79 79),(R Z5308 u120 120),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u65 Z1689 65),(R Z6626 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2744 117),(R Z7682 u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3789⟩,⟨⟨(R u65 Z845 65),(R (R Z5416 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1945,(R Z6909 u11 11),Z1945,Z1945⟩,(R u121 Z2937 121),Z4224⟩,⟨⟨(R u117 Z1067 117),(R (R Z5804 u107 107) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2191,(R Z7232 u11 11),Z2191,Z2191⟩,(R Z3208 u110 110),(R Z4500 u120 120)⟩⟩,⟨⟨⟨(R u4 Z150 4),Z5135,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1404,Z6306,Z1404,Z1404⟩,⟨Z2639,Z7477,Z2639,Z2639⟩,Z3615⟩,⟨⟨(R u68 Z371 68),(R (R (R Z5331 u26 26) u90 90) u107 107),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1788,Z6702,Z1788,Z1788⟩,⟨(R u53 Z2763 53),Z7724,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3837⟩,⟨⟨Z938,Z5530,Z938,Z938⟩,⟨Z1981,(R Z6981 u64 64),Z1981,Z1981⟩,(R u57 Z3000 57),(R (R (R Z4277 u26 26) u90 90) u107 107)⟩,⟨⟨Z1117,Z5837,Z1117,Z1117⟩,⟨Z2304,(R Z7254 u11 11),Z2304,Z2304⟩,Z3258,(R Z4592 u107 107)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z5196 u26 26) u90 90),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1485,Z6406,Z1485,Z1485⟩,⟨Z2677,Z7576,Z2677,Z2677⟩,Z3686⟩,⟨⟨(R u15 Z615 15),(R (R Z5365 u26 26) u90 90),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u4 Z1837 4),Z6781,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2843 117),(R (R Z7796 u31 31) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3880⟩,⟨⟨(R u4 Z984 4),Z5682,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2022,(R Z7176 u11 11),Z2022,Z2022⟩,(R Z3074 u64 64),(R (R Z4307 u26 26) u90 90)⟩,⟨⟨(R Z1155 u31 31),Z5970,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z7278 u11 11),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,Z3341,(R Z4676 u114 114)⟩⟩,⟨⟨⟨(R u78 Z263 78),(R Z5264 u120 120),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1594,Z6506,Z1594,Z1594⟩,⟨(R u53 Z2724 53),(R Z7648 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3738⟩,⟨⟨(R u15 Z709 15),(R (R Z5394 u26 26) u90 90),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u117 Z1900 117),(R Z6830 u31 31),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2917 57),(R Z7837 u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4145⟩,⟨⟨Z1023,Z5730,Z1023,Z1023⟩,⟨(R u112 Z2058 112),(R Z7194 u11 11),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4368 u91 91)⟩,⟨⟨Z1179,Z6054,Z1179,Z1179⟩,⟨(R (R Z2453 u79 79) u107 107),(R Z7349 u110 110),(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,Z3467,Z4728⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R (R Z5087 u26 26) u90 90),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u57 Z1253 57),(R Z6214 u11 11),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7452 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3575⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5315 u26 26) u90 90) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1712,(R Z6650 u64 64),Z1712,Z1712⟩,⟨(R u117 Z2749 117),Z7689,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3803⟩,⟨⟨Z859,(R (R Z5427 u91 91) u120 120),Z859,Z859⟩,⟨Z1954,(R (R Z6913 u11 11) u110 110),Z1954,Z1954⟩,(R u121 Z2942 121),Z4245⟩,⟨⟨Z1088,(R (R Z5812 u107 107) u120 120),Z1088,Z1088⟩,⟨(R Z2212 u11 11),(R (R Z7239 u11 11) u31 31),(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R (R Z3233 u31 31) u64 64),(R Z4520 u107 107)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5161 u107 107) u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96),Z6326,(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96),(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96)⟩,⟨Z2660,(R Z7503 u31 31),Z2660,Z2660⟩,Z3635⟩,⟨⟨(R u68 Z378 68),(R (R (R Z5336 u26 26) u90 90) u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1814,Z6719,Z1814,Z1814⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z7732 u64 64),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩,Z3860⟩,⟨⟨Z956,(R Z5551 u107 107),Z956,Z956⟩,⟨Z1995,Z6989,Z1995,Z1995⟩,(R u57 Z3010 57),(R (R Z4283 u26 26) u90 90)⟩,⟨⟨Z1125,(R (R Z5858 u114 114) u120 120),Z1125,Z1125⟩,⟨Z2320,(R (R Z7260 u11 11) u31 31),Z2320,Z2320⟩,Z3291,(R Z4613 u107 107)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5203 u26 26) u90 90),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1498,(R Z6446 u64 64),Z1498,Z1498⟩,⟨Z2684,(R Z7599 u31 31),Z2684,Z2684⟩,Z3696⟩,⟨⟨(R (R Z651 u73 73) u79 79),(R (R Z5370 u26 26) u90 90),(R (R Z651 u73 73) u79 79),(R (R Z651 u73 73) u79 79)⟩,⟨(R u68 Z1853 68),Z6787,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2847 117),(R (R Z7814 u64 64) u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3884⟩,⟨⟨(R u4 Z990 4),Z5686,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2026,(R Z7181 u11 11),Z2026,Z2026⟩,Z3095,(R (R Z4312 u26 26) u90 90)⟩,⟨⟨Z1161,Z5990,Z1161,Z1161⟩,⟨(R u15 Z2414 15),(R Z7284 u11 11),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3355,(R Z4681 u114 114)⟩⟩,⟨⟨⟨(R u78 Z274 78),(R (R Z5281 u107 107) u120 120),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6526,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u53 Z2729 53),(R Z7653 u31 31),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3746⟩,⟨⟨(R (R u15 Z729 15) u31 31),(R (R (R (R Z5404 u26 26) u90 90) u114 114) u120 120),(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨(R u117 Z1909 117),(R Z6847 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2921 57),(R Z7847 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4173 u120 120)⟩,⟨⟨(R u53 Z1033 53),(R Z5740 u114 114),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z2079 u120 120),(R (R Z7198 u11 11) u110 110),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u121 (R u117 Z3149 117) 121),Z4392⟩,⟨⟨(R u32 Z1184 32),Z6074,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u112 Z2488 112),(R Z7387 u64 64),(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3498,Z5061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5073 u26 26) u90 90) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u32 Z1202 32),(R Z6170 u11 11),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u112 Z2499 112),Z7428,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3527⟩,⟨⟨(R u15 Z301 15),(R Z5298 u114 114),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u32 Z1623 32),(R Z6578 u31 31),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u117 Z2737 117),(R Z7663 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3776⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R Z5409 u26 26) u90 90),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1924,(R Z6883 u64 64),Z1924,Z1924⟩,(R u57 Z2929 57),Z4184⟩,⟨⟨(R u117 Z1053 117),Z5752,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2126 121),(R (R Z7218 u11 11) u31 31),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3180 u64 64),Z4415⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5113,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z1366 u11 11) u31 31),(R (R Z6230 u11 11) u64 64),(R (R Z1366 u11 11) u31 31),(R (R Z1366 u11 11) u31 31)⟩,⟨Z2583,Z7462,Z2583,Z2583⟩,Z3591⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5322 u26 26) u90 90) u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u106 Z1749 106),(R Z6670 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2755 53),(R Z7699 u31 31),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3827⟩,⟨⟨Z891,(R (R Z5478 u91 91) u107 107),Z891,Z891⟩,⟨(R Z1972 u110 110),Z6940,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z2947 57),(R (R (R Z4256 u26 26) u90 90) u91 91)⟩,⟨⟨Z1100,(R Z5823 u114 114),Z1100,Z1100⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z7245 u11 11),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3244,(R Z4540 u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5182 u114 114),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1452,(R Z6346 u64 64),Z1452,Z1452⟩,⟨Z2666,Z7520,Z2666,Z2666⟩,Z3671⟩,⟨⟨(R (R (R (R Z545 u73 73) u79 79) u91 91) u107 107),(R (R (R Z5354 u26 26) u90 90) u107 107),(R (R (R (R Z545 u73 73) u79 79) u91 91) u107 107),(R (R (R (R Z545 u73 73) u79 79) u91 91) u107 107)⟩,⟨(R u4 Z1825 4),(R Z6754 u11 11),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2810 53),Z7756,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3873⟩,⟨⟨(R Z969 u91 91),(R (R Z5573 u114 114) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2008,(R Z7021 u64 64),Z2008,Z2008⟩,(R u57 Z3015 57),(R (R Z4296 u26 26) u90 90)⟩,⟨⟨Z1132,(R Z5865 u120 120),Z1132,Z1132⟩,⟨(R Z2344 u110 110),(R Z7266 u11 11),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3317,Z4632⟩⟩,⟨⟨⟨Z225,(R (R Z5213 u91 91) u107 107),Z225,Z225⟩,⟨Z1509,(R Z6478 u110 110),Z1509,Z1509⟩,⟨(R (R Z2714 u114 114) u120 120),(R Z7634 u31 31),(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩,Z3724⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨(R u68 Z1863 68),Z6819,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2881 u64 64),Z7821,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4124⟩,⟨⟨(R u68 Z1008 68),(R Z5717 u107 107),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2033,(R (R Z7187 u11 11) u64 64),Z2033,Z2033⟩,Z3101,(R (R Z4345 u91 91) u114 114)⟩,⟨⟨Z1169,Z6022,Z1169,Z1169⟩,⟨(R u15 Z2419 15),(R (R Z7291 u11 11) u64 64),(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3375,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5079 u26 26) u90 90) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z6186 u11 11),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u112 (R Z2503 u110 110) 112),Z7441,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,Z3536⟩,⟨⟨(R Z329 u79 79),(R Z5303 u120 120),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z6606,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R u117 Z2741 117),(R Z7674 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3784⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5413 u26 26) u90 90) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1937,(R Z6906 u11 11),Z1937,Z1937⟩,(R u121 Z2934 121),Z4209⟩,⟨⟨(R u117 Z1062 117),(R Z5795 u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u106 (R u74 Z2178 74) 106),(R Z7227 u11 11),(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,Z3195,(R Z4489 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5130,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u32 Z1400 32),Z6294,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2634,Z7472,Z2634,Z2634⟩,Z3596⟩,⟨⟨(R u68 Z365 68),(R (R (R Z5326 u26 26) u90 90) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1776,(R Z6690 u110 110),Z1776,Z1776⟩,⟨(R u53 Z2760 53),Z7712,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3831⟩,⟨⟨(R (R (R Z916 u66 66) u90 90) u114 114),(R (R Z5505 u91 91) u120 120),(R (R (R Z916 u66 66) u90 90) u114 114),(R (R (R Z916 u66 66) u90 90) u114 114)⟩,⟨Z1977,Z6972,Z1977,Z1977⟩,(R u121 (R u106 Z2975 106) 121),(R (R Z4267 u26 26) u90 90)⟩,⟨⟨Z1113,(R Z5833 u120 120),Z1113,Z1113⟩,⟨(R u112 Z2285 112),(R Z7249 u11 11),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3255,Z4549⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5191,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1473 u31 31),Z6394,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2672,(R Z7545 u64 64),Z2672,Z2672⟩,Z3682⟩,⟨⟨Z599,(R (R Z5360 u26 26) u90 90),Z599,Z599⟩,⟨(R u4 Z1833 4),(R Z6761 u11 11),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2820 53),(R Z7768 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3877⟩,⟨⟨(R u4 Z978 4),(R Z5659 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2013,(R Z7035 u64 64),Z2013,Z2013⟩,Z3052,(R (R Z4303 u26 26) u90 90)⟩,⟨⟨Z1152,Z5954,Z1152,Z1152⟩,⟨Z2356,(R (R Z7274 u11 11) u110 110),Z2356,Z2356⟩,Z3335,Z4643⟩⟩,⟨⟨⟨Z251,Z5234,Z251,Z251⟩,⟨(R u78 Z1536 78),(R Z6490 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2718 u114 114) u120 120),Z7641,(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩,Z3733⟩,⟨⟨(R u78 (R u74 Z695 74) 78),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨(R u53 Z1879 53),(R Z6825 u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2885 u64 64),Z7830,(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R Z4129 u91 91)⟩,⟨⟨(R u68 Z1015 68),(R Z5724 u107 107),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2052 u48 48),(R Z7191 u11 11),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4361 u91 91)⟩,⟨⟨Z1176,Z6042,Z1176,Z1176⟩,⟨(R u112 Z2430 112),Z7335,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3385,(R Z4720 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5084 u26 26) u90 90) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1235,(R Z6202 u11 11),Z1235,Z1235⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7447,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3543⟩,⟨⟨Z334,Z5310,Z334,Z334⟩,⟨(R u65 Z1698 65),Z6634,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2745 117),(R (R Z7684 u64 64) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3791⟩,⟨⟨(R u65 Z849 65),(R (R Z5417 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1947,(R Z6910 u11 11),Z1947,Z1947⟩,(R u121 Z2938 121),Z4236⟩,⟨⟨(R u117 Z1069 117),(R (R Z5807 u107 107) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2194,(R Z7235 u11 11),Z2194,Z2194⟩,(R Z3209 u110 110),Z4508⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z5139 u107 107),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u32 Z1412 32),Z6310,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2646,(R Z7478 u64 64),Z2646,Z2646⟩,Z3619⟩,⟨⟨(R u68 Z372 68),(R (R Z5332 u26 26) u90 90),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1794,(R Z6706 u64 64),Z1794,Z1794⟩,⟨(R u117 Z2787 117),(R Z7727 u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3854⟩,⟨⟨Z940,(R Z5533 u107 107),Z940,Z940⟩,⟨Z1982,Z6985,Z1982,Z1982⟩,(R u57 Z3001 57),(R (R (R Z4279 u26 26) u90 90) u107 107)⟩,⟨⟨Z1119,(R Z5854 u114 114),Z1119,Z1119⟩,⟨Z2316,(R (R Z7256 u11 11) u64 64),Z2316,Z2316⟩,Z3259,(R Z4604 u107 107)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5197 u26 26) u90 90),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1495,(R Z6414 u31 31),Z1495,Z1495⟩,⟨Z2678,Z7586,Z2678,Z2678⟩,Z3690⟩,⟨⟨(R u78 Z633 78),(R (R (R Z5367 u26 26) u90 90) u114 114),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u4 Z1838 4),Z6782,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2844 117),Z7801,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3881⟩,⟨⟨(R u4 Z986 4),(R Z5683 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2023,(R Z7177 u11 11),Z2023,Z2023⟩,(R Z3075 u64 64),(R (R Z4308 u26 26) u90 90)⟩,⟨⟨Z1157,Z5974,Z1157,Z1157⟩,⟨Z2401,(R (R Z7279 u11 11) u110 110),Z2401,Z2401⟩,Z3351,(R (R Z4677 u114 114) u120 120)⟩⟩,⟨⟨⟨Z264,Z5266,Z264,Z264⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z6510,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2725 53),Z7649,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3739⟩,⟨⟨(R u15 Z714 15),(R (R Z5395 u26 26) u90 90),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u117 Z1903 117),Z6836,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2918 57),(R (R Z7839 u64 64) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4148⟩,⟨⟨(R u53 Z1027 53),Z5731,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u112 Z2065 112),(R Z7195 u11 11),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u121 (R u117 Z3136 117) 121),Z4376⟩,⟨⟨Z1180,Z6058,Z1180,Z1180⟩,⟨(R u112 Z2485 112),(R Z7352 u64 64),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3488,Z4729⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5090 u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u121 Z1279 121),(R (R Z6218 u11 11) u110 110),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7455 u31 31),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3577⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5316 u26 26) u90 90) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1734 u42 42),Z6654,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2751 117),Z7691,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3806⟩,⟨⟨Z864,(R Z5446 u91 91),Z864,Z864⟩,⟨Z1962,(R Z6914 u11 11),Z1962,Z1962⟩,(R u121 Z2943 121),Z4248⟩,⟨⟨Z1090,(R (R Z5813 u107 107) u120 120),Z1090,Z1090⟩,⟨(R Z2214 u11 11),(R Z7240 u11 11),(R Z2214 u11 11),(R Z2214 u11 11)⟩,(R (R Z3234 u31 31) u64 64),Z4524⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5162 u107 107),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96),Z6330,(R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96),(R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96)⟩,⟨Z2661,Z7510,Z2661,Z2661⟩,Z3639⟩,⟨⟨(R u68 Z379 68),(R (R Z5337 u26 26) u90 90),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1815 u107 107),Z6725,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2806,(R Z7735 u31 31),Z2806,Z2806⟩,Z3861⟩,⟨⟨(R Z964 u91 91),(R (R Z5555 u107 107) u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1998,(R Z6991 u64 64),Z1998,Z1998⟩,(R u57 Z3011 57),(R (R Z4284 u26 26) u90 90)⟩,⟨⟨Z1126,(R (R Z5859 u114 114) u120 120),Z1126,Z1126⟩,⟨Z2321,(R (R (R Z7261 u11 11) u31 31) u110 110),Z2321,Z2321⟩,(R u112 Z3293 112),(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R (R Z5204 u26 26) u90 90) u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1499,Z6450,Z1499,Z1499⟩,⟨Z2690,(R Z7617 u64 64),Z2690,Z2690⟩,Z3716⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R (R Z5371 u26 26) u90 90),(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨(R u68 Z1854 68),(R Z6789 u110 110),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2848 117),(R Z7817 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3885⟩,⟨⟨(R u68 Z999 68),(R Z5693 u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2027,(R Z7182 u11 11),Z2027,Z2027⟩,Z3096,(R Z4316 u91 91)⟩,⟨⟨Z1163,(R Z5994 u31 31),Z1163,Z1163⟩,⟨Z2415,(R (R Z7287 u11 11) u110 110),Z2415,Z2415⟩,Z3357,(R Z4684 u114 114)⟩⟩,⟨⟨⟨(R Z277 u66 66),(R Z5282 u107 107),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z6530 u64 64),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2731 53),(R Z7657 u31 31),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3749⟩,⟨⟨(R (R u15 (R Z731 u11 11) 15) u31 31),(R (R (R Z5405 u26 26) u90 90) u114 114),(R (R u15 (R Z731 u11 11) 15) u31 31),(R (R u15 (R Z731 u11 11) 15) u31 31)⟩,⟨(R u117 Z1911 117),(R Z6848 u31 31),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2922 57),(R (R Z7850 u64 64) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4175 u120 120)⟩,⟨⟨(R u53 Z1036 53),(R Z5748 u120 120),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2083,(R Z7199 u11 11),Z2083,Z2083⟩,Z3158,(R Z4400 u114 114)⟩,⟨⟨Z1186,Z6078,Z1186,Z1186⟩,⟨(R u112 Z2489 112),(R Z7396 u64 64),(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3501,(R Z5064 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5074 u26 26) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1209,(R Z6174 u11 11),Z1209,Z1209⟩,⟨(R u112 Z2500 112),Z7431,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3530⟩,⟨⟨Z304,(R (R Z5299 u114 114) u120 120),Z304,Z304⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z6581 u31 31),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R u117 Z2738 117),Z7665,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3778⟩,⟨⟨Z811,(R (R Z5410 u26 26) u90 90),Z811,Z811⟩,⟨Z1926,(R Z6901 u11 11),Z1926,Z1926⟩,(R u121 Z2930 121),Z4185⟩,⟨⟨(R u117 Z1056 117),(R (R Z5792 u107 107) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u106 (R u74 Z2166 74) 106),(R Z7220 u11 11),(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,(R Z3181 u64 64),Z4416⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5114,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z1367 u11 11) u31 31),Z6234,(R (R Z1367 u11 11) u31 31),(R (R Z1367 u11 11) u31 31)⟩,⟨Z2585,(R Z7464 u110 110),Z2585,Z2585⟩,Z3593⟩,⟨⟨(R u4 Z352 4),(R (R (R (R Z5323 u26 26) u90 90) u91 91) u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1761 u66 66) u114 114),Z6677,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u53 Z2756 53),(R (R Z7704 u31 31) u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3828⟩,⟨⟨(R (R Z913 u66 66) u114 114),(R (R Z5479 u91 91) u107 107),(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,⟨(R Z1974 u110 110),Z6959,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z2948 57),(R (R Z4257 u26 26) u90 90)⟩,⟨⟨Z1102,(R (R Z5824 u114 114) u120 120),Z1102,Z1102⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z7246 u11 11),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3245,Z4544⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5183 u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1469 u31 31),Z6350,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2667,(R Z7530 u64 64),Z2667,Z2667⟩,Z3674⟩,⟨⟨(R u4 Z563 4),(R (R Z5355 u26 26) u90 90),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1827 4),(R (R Z6755 u11 11) u31 31),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2817 53),(R Z7763 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3874⟩,⟨⟨Z970,(R Z5574 u114 114),Z970,Z970⟩,⟨Z2010,(R Z7023 u110 110),Z2010,Z2010⟩,(R u121 Z3026 121),(R (R (R Z4297 u26 26) u90 90) u120 120)⟩,⟨⟨Z1135,Z5866,Z1135,Z1135⟩,⟨(R Z2345 u110 110),(R Z7269 u11 11),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3320,(R Z4636 u120 120)⟩⟩,⟨⟨⟨Z228,(R Z5217 u91 91),Z228,Z228⟩,⟨(R u32 Z1515 32),Z6481,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R Z2715 u114 114) u120 120),Z7635,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,Z3726⟩,⟨⟨(R u78 Z686 78),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u120 120),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u68 Z1864 68),Z6821,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2882,(R Z7822 u64 64),Z2882,Z2882⟩,(R (R Z4125 u26 26) u90 90)⟩,⟨⟨(R u68 Z1010 68),(R (R Z5721 u107 107) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2036,(R Z7188 u11 11),Z2036,Z2036⟩,Z3102,(R Z4352 u91 91)⟩,⟨⟨Z1172,(R Z6026 u64 64),Z1172,Z1172⟩,⟨(R u15 Z2420 15),(R (R Z7292 u11 11) u64 64),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3380,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5080 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z6190 u11 11),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u112 (R Z2504 u110 110) 112),Z7442,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,Z3538⟩,⟨⟨Z330,Z5304,Z330,Z330⟩,⟨Z1659,(R Z6614 u110 110),Z1659,Z1659⟩,⟨(R u117 Z2742 117),Z7675,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3786⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5414 u26 26) u90 90) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1939,(R Z6907 u11 11),Z1939,Z1939⟩,(R u121 Z2935 121),Z4212⟩,⟨⟨(R u117 Z1064 117),(R (R Z5802 u107 107) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u106 (R u74 Z2182 74) 106),(R (R Z7229 u11 11) u31 31),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,(R Z3205 u110 110),(R Z4497 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5133,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1401 32),Z6298,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2635,(R Z7475 u110 110),Z2635,Z2635⟩,Z3613⟩,⟨⟨(R u68 Z366 68),(R (R Z5328 u26 26) u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1782,(R Z6694 u110 110),Z1782,Z1782⟩,⟨(R u53 Z2761 53),Z7715,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3833⟩,⟨⟨Z917,(R Z5506 u91 91),Z917,Z917⟩,⟨Z1978,(R Z6973 u31 31),Z1978,Z1978⟩,(R u121 (R u106 Z2978 106) 121),(R (R Z4268 u26 26) u90 90)⟩,⟨⟨Z1114,(R Z5834 u120 120),Z1114,Z1114⟩,⟨Z2295,(R Z7251 u11 11),Z2295,Z2295⟩,Z3256,Z4552⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z5193 u26 26) u90 90) u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1474,(R Z6398 u64 64),Z1474,Z1474⟩,⟨Z2673,Z7567,Z2673,Z2673⟩,Z3683⟩,⟨⟨(R u15 Z611 15),(R (R Z5361 u26 26) u90 90),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u4 Z1834 4),(R (R Z6763 u11 11) u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2821 53),(R (R Z7781 u31 31) u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3878⟩,⟨⟨(R u4 Z980 4),(R (R Z5676 u107 107) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2016,(R Z7036 u64 64),Z2016,Z2016⟩,Z3072,(R (R Z4304 u26 26) u90 90)⟩,⟨⟨(R Z1153 u31 31),(R Z5962 u11 11),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z7275 u11 11),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,Z3337,Z4644⟩⟩,⟨⟨⟨(R Z253 u14 14),(R Z5254 u120 120),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u78 Z1546 78),Z6494,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u53 Z2721 53),(R Z7642 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3735⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R (R Z5391 u26 26) u90 90) u114 114),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u53 Z1885 53),(R Z6828 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2914 57),(R Z7831 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4136⟩,⟨⟨(R u68 Z1016 68),(R Z5728 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2055 u48 48),(R Z7192 u11 11),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4363 u91 91)⟩,⟨⟨Z1177,Z6046,Z1177,Z1177⟩,⟨(R u112 Z2435 112),Z7340,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3462,Z4721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5085 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1248 57),(R Z6206 u11 11),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7450,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3572⟩,⟨⟨(R u4 Z335 4),Z5311,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u65 Z1700 65),(R Z6638 u110 110),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2747 117),Z7685,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3794⟩,⟨⟨(R u65 Z851 65),(R (R Z5422 u91 91) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1949,(R Z6911 u11 11),Z1949,Z1949⟩,(R u121 Z2939 121),(R Z4240 u120 120)⟩,⟨⟨Z1076,(R Z5808 u107 107),Z1076,Z1076⟩,⟨Z2197,(R Z7236 u11 11),Z2197,Z2197⟩,Z3211,Z4509⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5144 u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u32 Z1413 32),(R Z6314 u31 31),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2649,(R Z7483 u110 110),Z2649,Z2649⟩,Z3620⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5334 u26 26) u90 90) u114 114),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1803,(R Z6710 u64 64),Z1803,Z1803⟩,⟨(R u117 Z2788 117),(R (R Z7729 u64 64) u110 110),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3858⟩,⟨⟨Z941,(R Z5538 u120 120),Z941,Z941⟩,⟨Z1984,Z6986,Z1984,Z1984⟩,(R u57 Z3002 57),(R (R (R Z4280 u26 26) u90 90) u107 107)⟩,⟨⟨Z1123,(R Z5855 u114 114),Z1123,Z1123⟩,⟨Z2318,(R (R Z7258 u11 11) u31 31),Z2318,Z2318⟩,Z3261,(R (R Z4608 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1496,Z6426,Z1496,Z1496⟩,⟨Z2679,(R Z7587 u64 64),Z2679,Z2679⟩,Z3691⟩,⟨⟨(R u78 Z634 78),(R (R Z5368 u26 26) u90 90),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u68 Z1848 68),Z6783,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2845 117),Z7806,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3882⟩,⟨⟨(R u4 Z987 4),Z5684,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2024,(R (R Z7179 u11 11) u31 31),Z2024,Z2024⟩,Z3083,(R (R Z4309 u26 26) u90 90)⟩,⟨⟨Z1158,Z5982,Z1158,Z1158⟩,⟨Z2412,(R Z7280 u11 11),Z2412,Z2412⟩,Z3352,(R (R Z4679 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u78 Z268 78),Z5267,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6514,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2726 53),Z7650,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3741⟩,⟨⟨(R u15 Z720 15),(R (R Z5396 u26 26) u90 90),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u117 Z1905 117),Z6837,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2919 57),Z7840,(R u57 Z2919 57),(R u57 Z2919 57)⟩,(R Z4165 u114 114)⟩,⟨⟨(R u53 Z1030 53),(R Z5738 u114 114),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u112 Z2067 112),(R Z7196 u11 11),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u121 (R u117 Z3142 117) 121),Z4380⟩,⟨⟨Z1181,Z6062,Z1181,Z1181⟩,⟨(R u112 Z2486 112),Z7360,(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3489,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5101 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R (R Z1282 u73 73) u90 90) u91 91),(R Z6222 u11 11),(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91)⟩,⟨Z2576,(R Z7458 u31 31),Z2576,Z2576⟩,Z3579⟩,⟨⟨(R u4 Z345 4),(R (R (R (R Z5318 u26 26) u90 90) u91 91) u107 107),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1736 u42 42),(R Z6658 u110 110),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2752 117),Z7694,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3809⟩,⟨⟨(R Z885 u26 26),(R Z5456 u91 91),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1963,(R Z6915 u11 11),Z1963,Z1963⟩,(R u121 Z2944 121),Z4252⟩,⟨⟨Z1093,(R Z5814 u107 107),Z1093,Z1093⟩,⟨(R Z2215 u11 11),(R Z7242 u11 11),(R Z2215 u11 11),(R Z2215 u11 11)⟩,(R (R Z3235 u31 31) u64 64),(R Z4529 u114 114)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5167,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R (R Z1445 u76 76) u91 91) u96 96),(R Z6334 u110 110),(R (R (R Z1445 u76 76) u91 91) u96 96),(R (R (R Z1445 u76 76) u91 91) u96 96)⟩,⟨Z2662,(R Z7511 u64 64),Z2662,Z2662⟩,Z3641⟩,⟨⟨Z384,(R (R Z5338 u26 26) u90 90),Z384,Z384⟩,⟨(R Z1816 u107 107),(R Z6748 u11 11),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u53 Z2807 53),(R Z7736 u31 31),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3862⟩,⟨⟨Z966,(R Z5557 u107 107),Z966,Z966⟩,⟨Z2001,Z6999,Z2001,Z2001⟩,(R u57 Z3012 57),(R (R (R Z4289 u26 26) u90 90) u114 114)⟩,⟨⟨Z1127,(R Z5860 u114 114),Z1127,Z1127⟩,⟨Z2334,(R (R Z7262 u11 11) u31 31),Z2334,Z2334⟩,(R u112 Z3296 112),(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5205 u26 26) u90 90),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1500,Z6454,Z1500,Z1500⟩,⟨Z2700,Z7620,Z2700,Z2700⟩,Z3719⟩,⟨⟨(R u78 Z680 78),(R (R Z5372 u26 26) u90 90),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u68 Z1857 68),Z6794,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2857 u120 120),Z7818,(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3886⟩,⟨⟨(R u68 Z1002 68),(R (R Z5694 u114 114) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2028,(R (R Z7184 u11 11) u110 110),Z2028,Z2028⟩,Z3097,(R Z4328 u91 91)⟩,⟨⟨Z1164,Z6006,Z1164,Z1164⟩,⟨(R u15 Z2416 15),(R (R Z7288 u11 11) u110 110),(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3359,(R Z4685 u114 114)⟩⟩,⟨⟨⟨Z281,(R Z5283 u107 107),Z281,Z281⟩,⟨(R u32 Z1617 32),(R Z6534 u31 31),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2732 53),(R (R Z7659 u31 31) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3756⟩,⟨⟨Z758,(R (R (R Z5406 u26 26) u90 90) u114 114),Z758,Z758⟩,⟨(R u117 Z1913 117),(R Z6862 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2926 57),(R (R Z7851 u64 64) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4176 u120 120)⟩,⟨⟨(R u53 Z1038 53),(R Z5749 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 Z2095 57),(R Z7200 u11 11),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3177,(R Z4408 u120 120)⟩,⟨⟨(R u32 Z1191 32),Z6082,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u112 Z2490 112),(R Z7397 u64 64),(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3505,Z5065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5076 u26 26) u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1211,(R Z6178 u11 11),Z1211,Z1211⟩,⟨(R u112 (R Z2501 u110 110) 112),(R Z7433 u64 64),(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,Z3531⟩,⟨⟨Z323,(R Z5300 u114 114),Z323,Z323⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z6590 u31 31),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R u117 Z2739 117),(R Z7666 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3780⟩,⟨⟨(R u1 Z814 1),(R (R Z5411 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1928,(R Z6902 u11 11),Z1928,Z1928⟩,(R u121 Z2932 121),(R (R Z4192 u26 26) u90 90)⟩,⟨⟨(R u117 Z1058 117),(R Z5793 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z7224 u11 11),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,(R Z3182 u64 64),Z4420⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5127,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1394,(R Z6258 u31 31),Z1394,Z1394⟩,⟨Z2613,Z7466,Z2613,Z2613⟩,Z3594⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5324 u26 26) u90 90) u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1765,Z6682,Z1765,Z1765⟩,⟨(R u53 Z2757 53),Z7706,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3829⟩,⟨⟨(R (R (R Z914 u66 66) u90 90) u114 114),(R (R Z5496 u91 91) u114 114),(R (R (R Z914 u66 66) u90 90) u114 114),(R (R (R Z914 u66 66) u90 90) u114 114)⟩,⟨(R Z1975 u110 110),(R Z6962 u31 31),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z2951 57),(R (R Z4259 u26 26) u90 90)⟩,⟨⟨Z1104,(R Z5827 u114 114),Z1104,Z1104⟩,⟨(R u112 (R u106 Z2279 106) 112),(R (R Z7247 u11 11) u64 64),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,Z3246,Z4545⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z5184,(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨(R Z1470 u31 31),Z6354,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2668,(R (R Z7538 u31 31) u64 64),Z2668,Z2668⟩,Z3675⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5357 u26 26) u90 90) u114 114),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u4 Z1828 4),(R Z6756 u11 11),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2818 53),(R (R Z7765 u64 64) u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3875⟩,⟨⟨(R u4 Z973 4),(R Z5582 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2011,(R Z7026 u64 64),Z2011,Z2011⟩,(R u121 Z3027 121),(R (R (R Z4300 u26 26) u90 90) u120 120)⟩,⟨⟨Z1141,Z5867,Z1141,Z1141⟩,⟨(R Z2346 u110 110),(R Z7272 u11 11),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3331,Z4640⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z5219 u91 91),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u78 Z1534 78),Z6486,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2716 u114 114),Z7637,(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3727⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R (R (R Z5387 u26 26) u90 90) u107 107),(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1871,Z6823,Z1871,Z1871⟩,⟨(R Z2883 u64 64),Z7825,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R Z4127 u26 26) u90 90)⟩,⟨⟨(R u68 Z1012 68),(R Z5722 u107 107),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2040,(R Z7189 u11 11),Z2040,Z2040⟩,Z3103,(R (R Z4356 u91 91) u120 120)⟩,⟨⟨Z1174,(R Z6034 u11 11),Z1174,Z1174⟩,⟨(R u15 Z2421 15),Z7332,(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3382,(R Z4713 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5082 u26 26) u90 90) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z6194 u11 11),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u112 (R Z2506 u110 110) 112),(R Z7443 u64 64),(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,Z3539⟩,⟨⟨(R Z332 u79 79),Z5305,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u1 Z1663 1),Z6622,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2743 117),Z7676,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3787⟩,⟨⟨(R u65 Z843 65),(R (R Z5415 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1942,(R (R Z6908 u11 11) u31 31),Z1942,Z1942⟩,(R u121 Z2936 121),(R Z4220 u107 107)⟩,⟨⟨(R u117 Z1065 117),(R (R (R Z5803 u107 107) u114 114) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z7230 u11 11),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,(R Z3207 u110 110),(R Z4499 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5134 u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1403,Z6302,Z1403,Z1403⟩,⟨Z2636,Z7476,Z2636,Z2636⟩,Z3614⟩,⟨⟨(R u68 Z367 68),(R (R Z5329 u26 26) u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1787,(R (R Z6698 u64 64) u110 110),Z1787,Z1787⟩,⟨(R u53 Z2762 53),Z7720,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3835⟩,⟨⟨Z935,Z5521,Z935,Z935⟩,⟨Z1979,Z6980,Z1979,Z1979⟩,Z2999,(R (R Z4272 u26 26) u90 90)⟩,⟨⟨Z1116,Z5836,Z1116,Z1116⟩,⟨Z2299,(R (R Z7253 u11 11) u110 110),Z2299,Z2299⟩,Z3257,(R Z4591 u107 107)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z5194 u26 26) u90 90),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1476,Z6402,Z1476,Z1476⟩,⟨Z2675,Z7571,Z2675,Z2675⟩,Z3684⟩,⟨⟨(R u15 Z614 15),(R (R Z5362 u26 26) u90 90),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u4 Z1836 4),Z6768,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2822 53),(R (R Z7786 u31 31) u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3879⟩,⟨⟨(R u4 Z982 4),(R Z5681 u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2018,(R Z7173 u11 11),Z2018,Z2018⟩,(R Z3073 u64 64),(R (R Z4305 u26 26) u90 90)⟩,⟨⟨(R Z1154 u31 31),Z5966,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R (R Z2372 u14 14) u48 48),(R (R Z7277 u11 11) u64 64),(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,Z3339,Z4648⟩⟩,⟨⟨⟨(R Z254 u14 14),Z5256,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6498 u31 31),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u53 Z2722 53),Z7646,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3737⟩,⟨⟨(R u15 Z707 15),(R (R (R Z5393 u26 26) u90 90) u120 120),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u53 Z1891 53),Z6829,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2916 57),Z7835,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4141⟩,⟨⟨Z1018,Z5729,Z1018,Z1018⟩,⟨(R Z2056 u48 48),(R (R Z7193 u11 11) u31 31),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u57 (R u53 Z3122 53) 57),(R Z4364 u91 91)⟩,⟨⟨Z1178,Z6050,Z1178,Z1178⟩,⟨Z2441,(R Z7342 u64 64),Z2441,Z2441⟩,Z3465,Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5086 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1250 57),(R Z6210 u11 11),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7451,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3574⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5313 u26 26) u90 90) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1706,Z6646,Z1706,Z1706⟩,⟨(R u117 Z2748 117),(R Z7686 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3801⟩,⟨⟨(R u65 Z854 65),(R (R Z5425 u91 91) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1951,(R Z6912 u11 11),Z1951,Z1951⟩,(R u121 Z2941 121),Z4244⟩,⟨⟨Z1087,(R Z5809 u107 107),Z1087,Z1087⟩,⟨Z2210,(R (R Z7237 u11 11) u64 64),Z2210,Z2210⟩,(R Z3232 u64 64),Z4512⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5145,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1418 u26 26),Z6322,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2658,(R Z7488 u64 64),Z2658,Z2658⟩,Z3633⟩,⟨⟨(R u68 Z377 68),(R (R Z5335 u26 26) u90 90),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1813 u107 107),Z6716,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2789 117),(R Z7731 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3859⟩,⟨⟨Z950,Z5540,Z950,Z950⟩,⟨Z1986,(R Z6988 u110 110),Z1986,Z1986⟩,(R u57 Z3003 57),(R (R Z4281 u26 26) u90 90)⟩,⟨⟨Z1124,(R Z5856 u114 114),Z1124,Z1124⟩,⟨Z2319,(R (R Z7259 u11 11) u31 31),Z2319,Z2319⟩,Z3263,(R Z4612 u107 107)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5200 u26 26) u90 90),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1497,Z6442,Z1497,Z1497⟩,⟨Z2683,(R Z7598 u31 31),Z2683,Z2683⟩,Z3694⟩,⟨⟨(R u78 Z635 78),(R (R (R Z5369 u26 26) u90 90) u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u68 Z1851 68),Z6785,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2846 117),(R Z7807 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3883⟩,⟨⟨(R u4 Z989 4),Z5685,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2025,(R Z7180 u11 11),Z2025,Z2025⟩,Z3089,(R (R Z4311 u26 26) u90 90)⟩,⟨⟨Z1160,Z5986,Z1160,Z1160⟩,⟨Z2413,(R (R Z7282 u11 11) u64 64),Z2413,Z2413⟩,Z3353,(R (R Z4680 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u78 Z269 78),(R Z5280 u107 107),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z6518 u110 110),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2728 53),(R Z7651 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3743⟩,⟨⟨(R (R u15 (R Z728 u11 11) 15) u31 31),(R (R (R Z5403 u26 26) u90 90) u114 114),(R (R u15 (R Z728 u11 11) 15) u31 31),(R (R u15 (R Z728 u11 11) 15) u31 31)⟩,⟨(R u117 Z1907 117),(R Z6839 u31 31),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2920 57),(R Z7841 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4167 u114 114)⟩,⟨⟨(R u53 Z1032 53),(R (R Z5739 u114 114) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u112 Z2071 112),(R Z7197 u11 11),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u121 (R u117 Z3148 117) 121),(R Z4388 u107 107)⟩,⟨⟨Z1182,(R Z6066 u31 31),Z1182,Z1182⟩,⟨(R u112 Z2487 112),(R Z7367 u31 31),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3495,(R (R Z5057 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5104,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1363 u31 31),(R Z6224 u11 11),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2581,(R (R Z7460 u31 31) u64 64),Z2581,Z2581⟩,Z3585⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5319 u26 26) u90 90) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1738 u42 42),Z6662,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2753,Z7695,Z2753,Z2753⟩,Z3823⟩,⟨⟨Z887,(R (R Z5476 u91 91) u107 107),Z887,Z887⟩,⟨Z1966,(R (R Z6916 u11 11) u64 64),Z1966,Z1966⟩,(R u121 Z2945 121),(R (R (R Z4253 u26 26) u90 90) u91 91)⟩,⟨⟨Z1097,(R Z5815 u107 107),Z1097,Z1097⟩,⟨Z2242,(R Z7243 u11 11),Z2242,Z2242⟩,(R Z3237 u31 31),(R Z4532 u114 114)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5168 u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6338,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2663,Z7512,Z2663,Z2663⟩,Z3645⟩,⟨⟨(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91),(R (R Z5339 u26 26) u90 90),(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91),(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91)⟩,⟨(R Z1817 u107 107),(R Z6749 u11 11),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u53 Z2808 53),(R Z7744 u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3866⟩,⟨⟨(R Z967 u91 91),(R Z5562 u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2003,(R Z7002 u31 31),Z2003,Z2003⟩,(R u57 Z3013 57),(R (R (R Z4292 u26 26) u90 90) u114 114)⟩,⟨⟨Z1128,(R Z5861 u114 114),Z1128,Z1128⟩,⟨Z2336,(R (R Z7263 u11 11) u31 31),Z2336,Z2336⟩,(R u112 Z3302 112),(R Z4617 u107 107)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5206 u26 26) u90 90),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1502 32),(R Z6458 u31 31),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2701,(R Z7622 u64 64),Z2701,Z2701⟩,Z3721⟩,⟨⟨(R u78 Z681 78),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u68 Z1860 68),(R Z6805 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2878,(R Z7819 u110 110),Z2878,Z2878⟩,(R (R Z3910 u26 26) u90 90)⟩,⟨⟨(R u68 Z1004 68),(R Z5698 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2029,(R Z7185 u11 11),Z2029,Z2029⟩,Z3099,(R (R Z4336 u91 91) u107 107)⟩,⟨⟨Z1165,(R Z6014 u110 110),Z1165,Z1165⟩,⟨(R u15 Z2417 15),(R (R (R Z7289 u11 11) u64 64) u110 110),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3372,(R Z4689 u114 114)⟩⟩,⟨⟨⟨(R u15 Z290 15),(R Z5288 u120 120),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u32 Z1618 32),(R Z6554 u110 110),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u53 Z2735 53),Z7660,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3763⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R (R Z5407 u26 26) u90 90) u114 114),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u117 Z1914 117),(R Z6873 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2927 57),(R Z7852 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4177⟩,⟨⟨(R u53 Z1041 53),Z5750,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z7201 u11 11) u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3178,Z4412⟩,⟨⟨(R u32 Z1197 32),(R Z6086 u110 110),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u112 Z2497 112),Z7412,(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3506,Z5070⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23151 ok23151)
