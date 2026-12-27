import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s36081 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162463) (lf 7969930289725995352120) (lf 90117)) (node (lf 55528357437477) (lf 1144031961552699420) (lf 55528357437477) (lf 55528357437477)) (node (lf 14430052551) (lf 9371981937213971415130) (lf 14430052551) (lf 14430052551)) (node (lf 128108407095464) (lf 7231799298206673846292) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1384601) (lf 98959536390151) (lf 1384601) (lf 1384601)) (node (lf 1417261) (lf 8486529189186280128556) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 1022435872735952918) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 679987) (lf 972858889681436692) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 1144013270325116980) (lf 14026940557) (lf 14026940557)) (node (lf 31339638579237) (lf 7896125296833490157620) (lf 31339638579237) (lf 31339638579237)) (node (lf 12617969311018801217558) (lf 891817186468347966) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 14093884496544365527102) (lf 120956614311962) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 50031738707979) (lf 1135032459349426276) (lf 50031738707979) (lf 50031738707979)) (node (lf 33538661785629) (lf 9371981919621785370682) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332689952801) (lf 7969732107153134878732) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359023) (lf 7969822192339821985828) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1138823) (lf 3408231) (lf 118753564753980) (lf 1138823)) (node (lf 8412526037914533249156) (lf 6862972516317008347180) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399367) (lf 1022401787203895308) (lf 14027399367) (lf 14027399367)) (node (lf 1958115) (lf 7674566191972782178324) (lf 1958115) (lf 1958115))) (node (node (lf 13624270987) (lf 138546786828293) (lf 13624270987) (lf 13624270987)) (node (lf 792728653582860428) (lf 7896044228741662457902) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436448785) (lf 855771896774901792) (lf 5436448785) (lf 5436448785)) (node (lf 1728691) (lf 990879889018322966) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 1144016568860000314) (lf 14161207443) (lf 14161207443)) (node (lf 828761849185206420) (lf 9371909858729212428340) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510288983) (lf 124808529166416) (lf 6510288983) (lf 6510288983)) (node (lf 3383707) (lf 7969741125347505913888) (lf 3383707) (lf 3383707))) (node (node (lf 33537051025421) (lf 1008900880973791260) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325103) (lf 9298167931624653324364) (lf 12819325103) (lf 12819325103)) (node (lf 1013430876934635680) (lf 120955674787852) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3440955) (lf 990888686185218086) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1351813) (lf 3424627) (lf 990910679236673616) (lf 1351813)) (node (lf 3288670247) (lf 8043618180232095678508) (lf 3288670247) (lf 3288670247)) (node (lf 14698520779) (lf 1022399588314824718) (lf 14698520779) (lf 14698520779)) (node (lf 7315693613) (lf 7674593213570546450452) (lf 7315693613) (lf 7315693613))) (node (node (lf 7527046280383705464964) (lf 1008900880973791239) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524477583) (lf 1135002771931168814) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 1022413883576811558) (lf 6107619411) (lf 6107619411)) (node (lf 138554908639412) (lf 972859988790181910) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10256777027746147745798) (lf 119855827861588) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1396149972701069334) (lf 8043699252721969889338) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 1794139) (lf 7674485122781442850828) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 1044936279357587488) (lf 3293455) (lf 3293455))) (node (node (lf 12819062927) (lf 981883680853491740) (lf 12819062927) (lf 12819062927)) (node (lf 13624713411) (lf 1144034160575987796) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132901) (lf 666610814203101198) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162439) (lf 990910676418101286) (lf 3162439) (lf 3162439)))) (node (node (node (lf 598033) (lf 3441021) (lf 598033) (lf 598033)) (node (lf 1400875) (lf 1135001672419541036) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 81370504724500) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449927727) (lf 972858889278554132) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973581) (lf 1026916381612605486) (lf 1140973581) (lf 1140973581)) (node (lf 11879686313) (lf 9371954891426951331886) (lf 11879686313) (lf 11879686313)) (node (lf 12544182333624451366932) (lf 127558583975984) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056411) (lf 738675005310926874) (lf 2056411) (lf 2056411))) (node (node (lf 5973155865) (lf 1008923970718318599) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550600218) (lf 8486466146488078221370) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766861) (lf 990874390789013516) (lf 139103053766861) (lf 139103053766861)) (node (lf 3178785) (lf 936836689732173856) (lf 3178785) (lf 3178785))) (node (node (lf 10625756950164750401552) (lf 963882476215304220) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 125907571876035) (lf 8412724221582542372950) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805324288199) (lf 738668408241160206) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391829) (lf 855780692532379696) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 127558114279480) (lf 155655)) (node (lf 88255274414891845003001860) (lf 1135026961187029020) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503777987) (lf 9298194964217533874272) (lf 15503777987) (lf 15503777987)) (node (lf 892971) (lf 5903651739295679725588) (lf 892971) (lf 892971))) (node (node (lf 1138699) (lf 102263641554972) (lf 1138699) (lf 1138699)) (node (lf 33538393350157) (lf 9371981911925203976236) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027382927) (lf 1022405086678351898) (lf 14027382927) (lf 14027382927)) (node (lf 2007267) (lf 127553281703956) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 963872583764852794) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 963869282075836468) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 138003474792510) (lf 135804250415255) (lf 135804250415255)) (node (lf 2089185) (lf 7969849208440028119066) (lf 2089185) (lf 2089185))) (node (node (lf 14698111123) (lf 1135033558861054054) (lf 14698111123) (lf 14698111123)) (node (lf 11658900734476825231388) (lf 1026932871938080844) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1585320401457250336) (lf 792710504258076684) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244337) (lf 936838887815741476) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 3391851) (lf 15570026556) (lf 1335435)) (node (lf 6912548903) (lf 9371729710346070769708) (lf 6912548903) (lf 6912548903)) (node (lf 14564270277) (lf 1022413881831981068) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 1044923084412551188) (lf 1859787) (lf 1859787))) (node (node (lf 1155085) (lf 139646432673797) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 8486340039101441851438) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027432137) (lf 972865487086747680) (lf 14027432137) (lf 14027432137)) (node (lf 958565) (lf 7674593214670058078230) (lf 958565) (lf 958565))) (node (node (lf 1220629) (lf 112159246417996) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 9298140896832749518900) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973385241) (lf 124809066037336) (lf 5973385241) (lf 5973385241)) (node (lf 3260681) (lf 792721499374354464) (lf 3260681) (lf 3260681))) (node (node (lf 33537050976269) (lf 837765192095219740) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564857) (lf 9371981929517390020684) (lf 1564857) (lf 1564857)) (node (lf 811075) (lf 990896381021896716) (lf 811075) (lf 811075)) (node (lf 3195197) (lf 990893084231794726) (lf 3195197) (lf 3195197)))) (node (node (node (lf 319495) (lf 3252619) (lf 120960775340120) (lf 319495)) (node (lf 3825606697) (lf 9297996777246626889772) (lf 3825606697) (lf 3825606697)) (node (lf 1663115) (lf 124804099702798) (lf 1663115) (lf 1663115)) (node (lf 16980484325) (lf 7010555462912068419604) (lf 16980484325) (lf 16980484325))) (node (node (lf 1215980696489771014) (lf 1135001673023848492) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 7010555477762724118670) (lf 8412679163596036030510) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102157552558725185994768402) (lf 1022425978204897318) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139654554501334) (lf 7674701301061115166742) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 14429642899) (lf 125353386082388) (lf 14429642899) (lf 14429642899)) (node (lf 466997) (lf 9298077849736501100602) (lf 466997) (lf 466997)) (node (lf 12765696389844702937114) (lf 6493920523659648335884) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227925) (lf 936836688792485920) (lf 3227925) (lf 3227925))) (node (node (lf 104464343318678) (lf 1135006070465789980) (lf 104464343318678) (lf 104464343318678)) (node (lf 8338874188302428700867) (lf 1144037459110920276) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229124) (lf 675618013457858574) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3342663) (lf 828759092486406192) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760605869320014184452) (lf 3359103) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959775267) (lf 8412679162496524402732) (lf 3959775267) (lf 3959775267)) (node (lf 114912724033677) (lf 1022431474555158548) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 7674701299961603538964) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731789) (lf 1144009971924451374) (lf 2214731789) (lf 2214731789)) (node (lf 434227) (lf 9298194936729743179822) (lf 434227) (lf 434227)) (node (lf 12544308436063486509076) (lf 882806688678707256) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 14020088513050675347516) (lf 7010510430214329516058) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14563877015) (lf 1144031962022789206) (lf 14563877015) (lf 14563877015)) (node (lf 105015911211163) (lf 8412697184591615311930) (lf 105015911211163) (lf 105015911211163)) (node (lf 1135030266232520908) (lf 990876589812301836) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3326241) (lf 120957017243680) (lf 3326241) (lf 3326241))) (node (node (lf 15100813457) (lf 117653516222492) (lf 15100813457) (lf 15100813457)) (node (lf 8412634141899923931268) (lf 9298185951520720978006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394310) (lf 990883187016384526) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408215) (lf 855785088431390776) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286731) (lf 3514795) (lf 120959030247484) (lf 286731)) (node (lf 125905692565667) (lf 1135030259721961500) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 9371981942711529554020) (lf 1646665) (lf 1646665)) (node (lf 811083) (lf 693635712783958036) (lf 811083) (lf 811083))) (node (node (lf 2885902347) (lf 9060384796) (lf 2885902347) (lf 2885902347)) (node (lf 90673421238057828838834188) (lf 810743596075876398) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130855844004038) (lf 138003474497562) (lf 130855844004038) (lf 130855844004038)) (node (lf 2023651) (lf 990876590483390486) (lf 2023651) (lf 2023651))) (node (node (lf 3422773267) (lf 1008908577555300359) (lf 3422773267) (lf 3422773267)) (node (lf 93091568007182266614972436) (lf 1035926877187506228) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 972895731106496662) (lf 127558584139844) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3195139) (lf 990910675612794906) (lf 3195139) (lf 3195139))) (node (node (lf 120409073868947) (lf 1144052852743716988) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705583) (lf 8265105227498765598796) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890961569) (lf 792710506539778060) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391797) (lf 855774095462613028) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597603) (lf 3375473) (lf 120959030509630) (lf 1597603)) (node (lf 127005338427555) (lf 7896017206044386557996) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638143177) (lf 1022425976460066828) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023323630321834) (lf 7231862348601457147924) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 80999653353768227677749252) (lf 783720902088310828) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189316623) (lf 7896125293534955274286) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206673) (lf 124805307940896) (lf 15101206673) (lf 15101206673)) (node (lf 8389566549) (lf 7674638250666331865110) (lf 8389566549) (lf 8389566549))) (node (node (lf 83418980732527781374738436) (lf 1144026464464650316) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825623063) (lf 9371954894725486215220) (lf 3825623063) (lf 3825623063)) (node (lf 123709622509769) (lf 16846127198) (lf 123709622509769) (lf 123709622509769)) (node (lf 3244301) (lf 7969786161343779700768) (lf 3244301) (lf 3244301))) (node (node (lf 10805797015) (lf 1008901980485435420) (lf 10805797015) (lf 10805797015)) (node (lf 1515697) (lf 1026938369496236116) (lf 1515697) (lf 1515697)) (node (lf 1859779) (lf 7969930265536739541004) (lf 1859779) (lf 1859779)) (node (lf 3350935) (lf 972868784883204134) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (node (lf 15637749927) (lf 8265060173910305767468) (lf 15637749927) (lf 15637749927)) (node (lf 44535388921925) (lf 127558583697422) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980484269) (lf 7231952420594004721684) (lf 16980484269) (lf 16980484269))) (node (node (lf 96216999387275) (lf 837765197128482862) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715618958) (lf 8265123225404600696878) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569923) (lf 124806381404208) (lf 14698569923) (lf 14698569923)) (node (lf 206715971371064) (lf 6493974574551758274586) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 2214797335) (lf 138547391594580) (lf 2214797335) (lf 2214797335)) (node (lf 12416622761) (lf 1008908577555513402) (lf 12416622761) (lf 12416622761)) (node (lf 121510733373595) (lf 7231790286609372577804) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162391) (lf 127554086731808) (lf 3162391) (lf 3162391))) (node (node (lf 1318945) (lf 963872580610506780) (lf 1318945) (lf 1318945)) (node (lf 55530505183301) (lf 1135033558256894036) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074083391570215076) (lf 6789095451536813932558) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457357) (lf 882802288551755824) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646727) (lf 3473791) (lf 1646727) (lf 1646727)) (node (lf 12550774955) (lf 8265123224305089069100) (lf 12550774955) (lf 12550774955)) (node (lf 130306960629957) (lf 1022405086409916438) (lf 130306960629957) (lf 130306960629957)) (node (lf 202317522370640) (lf 1044939577087213588) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 5436088337) (lf 963869285229969460) (lf 5436088337) (lf 5436088337)) (node (lf 12550840499) (lf 837768492375031860) (lf 12550840499) (lf 12550840499)) (node (lf 52232775721031) (lf 124807320944700) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980549853) (lf 828746997858500634) (lf 16980549853) (lf 16980549853))) (node (node (lf 12416458905) (lf 1144034160575987717) (lf 12416458905) (lf 12416458905)) (node (lf 1126002723126591642) (lf 8412724206189379584058) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825498701915) (lf 7010483400919983849484) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260709) (lf 6789194542823244169252) (lf 3260709) (lf 3260709))) (node (node (lf 11208532131) (lf 126450682986524) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 9372081014206750490710) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 855761998687207438) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277145) (lf 120958627577912) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 972891874627551292) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 1144039658134208540) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436416069) (lf 15571116155) (lf 5436416069) (lf 5436416069)) (node (lf 1958125) (lf 6789122476433113088020) (lf 1958125) (lf 1958125))) (node (node (lf 11476770955) (lf 123154362794012) (lf 11476770955) (lf 11476770955)) (node (lf 97318390243469) (lf 9297969756748374245422) (lf 97318390243469) (lf 97318390243469)) (node (lf 130855843971214) (lf 1022413883174158368) (lf 130855843971214) (lf 130855843971214)) (node (lf 2056403) (lf 720658407778156566) (lf 2056403) (lf 2056403))) (node (node (lf 12013707411) (lf 1035930177937129530) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 8265105214304626065460) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108003719927611542) (lf 124807858077766) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3416479) (lf 7674584212968361459744) (lf 3416479) (lf 3416479))) (node (node (lf 18143888236557) (lf 918828887084204060) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325179) (lf 9371909871923351961676) (lf 17114325179) (lf 17114325179)) (node (lf 15101272273) (lf 855760899175579660) (lf 15101272273) (lf 15101272273)) (node (lf 3473719) (lf 127558114115620) (lf 3473719) (lf 3473719)))) (node (node (node (lf 303109) (lf 3482023) (lf 1044943978355015748) (lf 303109)) (node (lf 1035923583082487942) (lf 9371756731943835041836) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6107521091) (lf 120955675107340) (lf 6107521091) (lf 6107521091)) (node (lf 893005) (lf 990882087907393556) (lf 893005) (lf 893005))) (node (node (lf 112711552835723) (lf 94566926155820) (lf 112711552835723) (lf 112711552835723)) (node (lf 61026049777679) (lf 981880382318870574) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 124805576097828) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 855766396733718550) (lf 7852433461) (lf 7852433461))) (node (node (lf 810731505810817156) (lf 117656804573268) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228276263) (lf 9371981916323250487348) (lf 4228276263) (lf 4228276263)) (node (lf 123159866687640) (lf 6051171644292049518604) (lf 123159866687640) (lf 123159866687640)) (node (lf 3162383) (lf 7674674284960909033504) (lf 3162383) (lf 3162383))) (node (node (lf 12819112087) (lf 837768490630152220) (lf 12819112087) (lf 12819112087)) (node (lf 4765294659) (lf 1008926169741606996) (lf 4765294659) (lf 4765294659)) (node (lf 64328208785445) (lf 127558113918988) (lf 64328208785445) (lf 64328208785445)) (node (lf 3227973) (lf 990896382766727206) (lf 3227973) (lf 3227973)))) (node (node (node (lf 204807) (lf 3219847) (lf 204807) (lf 204807)) (node (lf 12416589993) (lf 981879282807242796) (lf 12416589993) (lf 12416589993)) (node (lf 12249124497688531386380) (lf 1022407285298987028) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 909415) (lf 1044936278552281108) (lf 909415) (lf 909415))) (node (node (lf 1171595) (lf 963865983540641799) (lf 1171595) (lf 1171595)) (node (lf 11215841098488869093392) (lf 9371927869829187059758) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972369429) (lf 1022425978875985968) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007707) (lf 7969714100451206758426) (lf 1007707) (lf 1007707))) (node (node (lf 3825410069) (lf 139646903238740) (lf 3825410069) (lf 3825410069)) (node (lf 34638710399003) (lf 1144016568389894202) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224362949183415074970) (lf 1044916486805815308) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293463) (lf 7674737335355692335136) (lf 3293463) (lf 3293463))) (node (node (lf 10625756950164750401552) (lf 1035930175722176540) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 97926681079912863791333380) (lf 8412697199984778100822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208364209366475784230) (lf 720654009731645454) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3260753) (lf 120958090706992) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1646725) (lf 94567060045852) (lf 1646725) (lf 1646725)) (node (lf 11745452171) (lf 8412724198492798189612) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132676) (lf 124804636573718) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958547) (lf 882786897133862932) (lf 958547) (lf 958547))) (node (node (lf 11879456911) (lf 1026919680013271092) (lf 11879456911) (lf 11879456911)) (node (lf 12550824083) (lf 8486340042399976734772) (lf 12550824083) (lf 12550824083)) (node (lf 52232641470487) (lf 118755510911036) (lf 52232641470487) (lf 52232641470487)) (node (lf 69826438225983) (lf 828747000140202010) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269787) (lf 1026943869403299936) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 8486529196882861523002) (lf 68723570860085) (lf 68723570860085)) (node (lf 1576329145255452758) (lf 720652912501719052) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3440941) (lf 1044931881579446308) (lf 3440941) (lf 3440941))) (node (node (lf 12013854883) (lf 1008923970718318620) (lf 12013854883) (lf 12013854883)) (node (lf 12027736550504451858438) (lf 8486529214475047567450) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 128108541542568) (lf 855762000834707470) (lf 128108541542568) (lf 128108541542568)) (node (lf 3440987) (lf 7969849224932702535736) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155653) (lf 3211615) (lf 990906279579484216) (lf 155653)) (node (lf 55528894308389) (lf 1008926169741606940) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503794375) (lf 9372081016405773746266) (lf 15503794375) (lf 15503794375)) (node (lf 909421) (lf 7674521155976508391444) (lf 909421) (lf 909421))) (node (node (lf 1646745) (lf 98965106622492) (lf 1646745) (lf 1646745)) (node (lf 26941055131685) (lf 9298185928430976794668) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898083468) (lf 124809334931478) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13651140117477859147826) (lf 1044953870738587668) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 14027071633) (lf 1144013270459334708) (lf 14027071633) (lf 14027071633)) (node (lf 31339638579221) (lf 8043699249423435006004) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748167) (lf 1022431477373730878) (lf 119311441748167) (lf 119311441748167)) (node (lf 1148555360443678910) (lf 84668704063514) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10404369013426366930962) (lf 1135032459483644004) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723570810925) (lf 9372080998813587701818) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332287299617) (lf 738667311011233804) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440943) (lf 990893084097576996) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1204359) (lf 3424615) (lf 127557845057596) (lf 1204359)) (node (lf 8412526040113556504708) (lf 8264925065921484406828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564270279) (lf 720652912837263372) (lf 14564270279) (lf 14564270279)) (node (lf 2056431) (lf 7969714097152671875092) (lf 2056431) (lf 2056431))) (node (node (lf 11476885643) (lf 138547391594524) (lf 11476885643) (lf 11476885643)) (node (lf 1062946280693907620) (lf 8043618181331607306286) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510223433) (lf 1022421579755667488) (lf 6510223433) (lf 6510223433)) (node (lf 9224480056518695862450) (lf 720658410059857942) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013756563) (lf 1144016568389681159) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319140) (lf 8265123228703135580212) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5973401625) (lf 127558584238160) (lf 5973401625) (lf 5973401625)) (node (lf 3178761) (lf 990883188224344096) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 1026915279751708700) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551866543) (lf 9371954907919625748556) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859683) (lf 76972122669068) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 1044931881713664038) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1613957) (lf 3473779) (lf 1044953874765119568) (lf 1613957)) (node (lf 3825541159) (lf 8264979109117012951084) (lf 3825541159) (lf 3825541159)) (node (lf 13758980235) (lf 1022405085873045518) (lf 13758980235) (lf 13758980235)) (node (lf 8389501005) (lf 990883187419037716) (lf 8389501005) (lf 8389501005))) (node (node (lf 918828891447050372) (lf 1008900883591462956) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 96218744414351) (lf 1144009971320127534) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839151123) (lf 1022418281623388198) (lf 5839151123) (lf 5839151123)) (node (lf 17114783975) (lf 120956345876502) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893331) (lf 123154228576340) (lf 10268893331) (lf 10268893331)) (node (lf 1515577) (lf 8265060181606887161914) (lf 1515577) (lf 1515577)) (node (lf 50033349713947) (lf 5682263784414951669772) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326223) (lf 855771894291857440) (lf 3326223) (lf 3326223))) (node (node (lf 12819030159) (lf 1008905279020367900) (lf 12819030159) (lf 12819030159)) (node (lf 14161584323) (lf 1026943867054456916) (lf 14161584323) (lf 14161584323)) (node (lf 134705812644037) (lf 7010429358823966933006) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211591) (lf 1044953871946547238) (lf 3211591) (lf 3211591)))) (node (node (node (lf 335897) (lf 3473789) (lf 335897) (lf 335897)) (node (lf 3154485291) (lf 1144008871808499756) (lf 3154485291) (lf 3154485291)) (node (lf 112713566560397) (lf 124804502355988) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735087) (lf 120956211658772) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731791) (lf 1135002772535476270) (lf 2214731791) (lf 2214731791)) (node (lf 11879686289) (lf 8486529190285791756334) (lf 11879686289) (lf 11879686289)) (node (lf 12544308436063486623764) (lf 101161714024504) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056379) (lf 7674584209669826576410) (lf 2056379) (lf 2056379))) (node (node (lf 10268893333) (lf 1135024762768031830) (lf 10268893333) (lf 10268893333)) (node (lf 94905178115550791936065562) (lf 9298122885732774887482) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 139103322218701) (lf 5903651734897633214476) (lf 139103322218701) (lf 139103322218701)) (node (lf 3211553) (lf 1044949473497317408) (lf 3211553) (lf 3211553))) (node (node (lf 1319065) (lf 1026932871938015260) (lf 1319065) (lf 1319065)) (node (lf 125907840311491) (lf 8486511197877514797142) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805324288167) (lf 747675607495917582) (lf 135805324288167) (lf 135805324288167)) (node (lf 3424597) (lf 936845485825196080) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286727) (lf 3375457) (lf 882809985133166652) (lf 286727)) (node (lf 95119098552483) (lf 1144034160575987740) (lf 95119098552483) (lf 95119098552483)) (node (lf 127008023044291) (lf 9371981940512506298464) (lf 127008023044291) (lf 127008023044291)) (node (lf 909411) (lf 693635710502256660) (lf 909411) (lf 909411))) (node (node (lf 1006739467) (lf 5637373957) (lf 1006739467) (lf 1006739467)) (node (lf 33538124849165) (lf 9372080991117006307372) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040730767) (lf 1022413882771505178) (lf 16040730767) (lf 16040730767)) (node (lf 2007251) (lf 6789095455934860443670) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 963872583899070522) (lf 1543675923) (lf 1543675923)) (node (lf 33538661720085) (lf 981883680853753908) (lf 33538661720085) (lf 33538661720085)) (node (lf 118211661586583) (lf 104460249186366) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072801) (lf 990896381961420826) (lf 2072801) (lf 2072801))) (node (node (lf 12550627467) (lf 1135033558256893959) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 1135019264605585484) (lf 1564735) (lf 1564735)) (node (lf 1585320401054597152) (lf 7010555458514021908492) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260721) (lf 972867685371576356) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597579) (lf 3441003) (lf 7969930293024530235454) (lf 1597579)) (node (lf 6912532515) (lf 6862999537914772619308) (lf 6912532515) (lf 6912532515)) (node (lf 15638012101) (lf 828739303894351884) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 6493992585651732906004) (lf 1859755) (lf 1859755))) (node (node (lf 24740957921293) (lf 139646903238684) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062946280693858444) (lf 9297996778346138517550) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101206733) (lf 1022435873407041568) (lf 15101206733) (lf 15101206733)) (node (lf 958549) (lf 990883187553255446) (lf 958549) (lf 958549))) (node (node (lf 46731190542357) (lf 1026932874152804428) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098979476296204436) (lf 9371927873127721943092) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510288969) (lf 127557845147736) (lf 6510288969) (lf 6510288969)) (node (lf 3293449) (lf 7231916398394055458848) (lf 3293449) (lf 3293449))) (node (node (lf 10478020867438799962132) (lf 95663149137948) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564849) (lf 9372081008709192351820) (lf 1564849) (lf 1564849)) (node (lf 811043) (lf 855760901323079692) (lf 811043) (lf 811043)) (node (lf 3244349) (lf 1044936279760240678) (lf 3244349) (lf 3244349)))) (node (node (node (lf 581639) (lf 3375481) (lf 127557845106776) (lf 581639)) (node (lf 11342766245) (lf 9371783753541599313964) (lf 11342766245) (lf 11342766245)) (node (lf 14698504387) (lf 1022425976594284558) (lf 14698504387) (lf 14698504387)) (node (lf 15906676941) (lf 7674638249566820237332) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961448974183116652550) (lf 1144008872278605868) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715651750) (lf 8486466139891008454702) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698602707) (lf 1022431475763118118) (lf 14698602707) (lf 14698602707)) (node (lf 25233883224) (lf 990896381692985366) (lf 25233883224) (lf 25233883224))) (node (node (lf 963853893275631750) (lf 126452763508820) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 466985) (lf 9371864826031473524794) (lf 466985) (lf 466985)) (node (lf 12765696388194831515674) (lf 6789068428839538032652) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3277077) (lf 972865486348320800) (lf 3277077) (lf 3277077))) (node (node (lf 104464343318670) (lf 1144013269854748700) (lf 104464343318670) (lf 104464343318670)) (node (lf 1613893) (lf 1035953265466703956) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 7674521152677973508110) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375437) (lf 7674674293757002055728) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1187975) (lf 3383707) (lf 1187975) (lf 1187975)) (node (lf 3959775243) (lf 8486466138791496826924) (lf 3959775243) (lf 3959775243)) (node (lf 130306960662733) (lf 1022435872601735188) (lf 130306960662733) (lf 130306960662733)) (node (lf 2089199) (lf 7969849205141493235732) (lf 2089199) (lf 2089199))) (node (node (lf 3288473613) (lf 837768495663366196) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 9371981913024715604014) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 1022431476971077688) (lf 1761367) (lf 1761367)) (node (lf 1711436586065756220) (lf 7674593216869081333786) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10805780629) (lf 1144031962157006934) (lf 10805780629) (lf 10805780629)) (node (lf 1126004372998078634) (lf 8486484160886587736122) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 138553297944780) (lf 6493974566855176880140) (lf 138553297944780) (lf 138553297944780)) (node (lf 3178789) (lf 127558114082848) (lf 3178789) (lf 3178789))) (node (node (lf 2617548835) (lf 119852807913500) (lf 2617548835) (lf 2617548835)) (node (lf 1026930679425286276) (lf 9371972927815693402198) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394278) (lf 792711603769704462) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424599) (lf 882806686598266936) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548875) (lf 3375461) (lf 104459913379900) (lf 548875)) (node (lf 125906229436579) (lf 1144037459110920220) (lf 125906229436579) (lf 125906229436579)) (node (lf 4899528773) (lf 9372081021903331885156) (lf 4899528773) (lf 4899528773)) (node (lf 811051) (lf 1044919785877618708) (lf 811051) (lf 811051))) (node (node (lf 5033385995) (lf 119855827861532) (lf 5033385995) (lf 5033385995)) (node (lf 97318390292645) (lf 7896017207143898185774) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362766901390) (lf 127558583795738) (lf 114362766901390) (lf 114362766901390)) (node (lf 2023635) (lf 6051252714582900473878) (lf 2023635) (lf 2023635))) (node (node (lf 5570256915) (lf 1008908580172857402) (lf 5570256915) (lf 5570256915)) (node (lf 93091568025196665124454420) (lf 1135006070466052148) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108004270019068054) (lf 1022431477910601798) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3227907) (lf 972862188216320026) (lf 3227907) (lf 3227907))) (node (node (lf 120409073868939) (lf 1144052852877934716) (lf 120409073868939) (lf 120409073868939)) (node (lf 8523341871) (lf 8412679180088710447180) (lf 8523341871) (lf 8523341871)) (node (lf 15101305041) (lf 828739301277106188) (lf 15101305041) (lf 15101305041)) (node (lf 3424565) (lf 1044942876695887908) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 127556100276286) (lf 7158066364012550996100)) (node (lf 783718705347707014) (lf 8043591158634331406380) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8560262142083443769540) (lf 1022431474018287628) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 7305649324896429572116) (lf 1941613) (lf 1941613))) (node (node (lf 81000833945388945089052676) (lf 810742499852582956) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637904994319) (lf 9298077843139431333934) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085556937) (lf 127558583844896) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566517) (lf 828744798835245078) (lf 8389566517) (lf 8389566517))) (node (node (lf 83418980840614172431630340) (lf 1144026464598868044) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228325415) (lf 9298185932829023305780) (lf 4228325415) (lf 4228325415)) (node (lf 123709622509721) (lf 15571116252) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260685) (lf 792721501656055840) (lf 3260685) (lf 3260685))) (node (node (lf 10805797007) (lf 1035923578652311580) (lf 10805797007) (lf 10805797007)) (node (lf 1515681) (lf 1035945568885194836) (lf 1515681) (lf 1515681)) (node (lf 1859747) (lf 990906276626694156) (lf 1859747) (lf 1859747)) (node (lf 3547567) (lf 120957419618342) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3473785) (lf 1630343) (lf 1630343)) (node (lf 11879653541) (lf 9298077842039919706156) (lf 11879653541) (lf 11879653541)) (node (lf 42336231399437) (lf 1022401787740766228) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906480301) (lf 7674674278363839266836) (lf 15906480301) (lf 15906480301))) (node (node (lf 11745239183) (lf 918829990421299246) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 8412697177994545545262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569875) (lf 96765278126128) (lf 14698569875) (lf 14698569875)) (node (lf 206715971371064) (lf 6789122479731647971354) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 3825410071) (lf 138546787287047) (lf 3825410071) (lf 3825410071)) (node (lf 12416622745) (lf 1026922976333430842) (lf 12416622745) (lf 12416622745)) (node (lf 1126020867820241098) (lf 7674512144379207122956) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3211543) (lf 990896382364074016) (lf 3211543) (lf 3211543))) (node (node (lf 53328528777241) (lf 981886979388424220) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042054213) (lf 1144040757645852756) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 7010456380421731205134) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 891809487940714544) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1187973) (lf 3506559) (lf 1187973) (lf 1187973)) (node (lf 11611234443) (lf 8412697176895033917484) (lf 11611234443) (lf 11611234443)) (node (lf 121509793800333) (lf 1022408384944848918) (lf 121509793800333) (lf 121509793800333)) (node (lf 202317522370608) (lf 7305793440084505690132) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 5436219409) (lf 981883683739484212) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 7896044232040197341236) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 124808529051708) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980484317) (lf 7010591495007622332442) (lf 16980484317) (lf 16980484317))) (node (node (lf 14563942553) (lf 1144034161046044762) (lf 14563942553) (lf 14563942553)) (node (lf 9224227823600260169882) (lf 8486511182484352008250) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701911) (lf 7674566187574735667212) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309861) (lf 792723698397610020) (lf 3309861) (lf 3309861))) (node (node (lf 11476967587) (lf 138546787287068) (lf 11476967587) (lf 11476967587)) (node (lf 12027664485213765386246) (lf 8412724223781565628506) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 128108608659657) (lf 891790796243042318) (lf 128108608659657) (lf 128108608659657)) (node (lf 3342681) (lf 101161378480184) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1138821) (lf 3506533) (lf 120960238354492) (lf 1138821)) (node (lf 125906229502117) (lf 1135033558256893980) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286981) (lf 1022395190134030348) (lf 5973286981) (lf 5973286981)) (node (lf 1941731) (lf 720657308266528788) (lf 1941731) (lf 1941731))) (node (node (lf 13624254603) (lf 125353251864604) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577765) (lf 9371756733043346669614) (lf 130304007577765) (lf 130304007577765)) (node (lf 130855441318030) (lf 828750299010629664) (lf 130855441318030) (lf 130855441318030)) (node (lf 2056371) (lf 7231844335302459260950) (lf 2056371) (lf 2056371))) (node (node (lf 14161191059) (lf 1135009369605242938) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 8412679166894570913844) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 127558584156230) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 1044925284241145888) (lf 3449251) (lf 3449251))) (node (node (lf 33537319477275) (lf 94563637493788) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564847) (lf 9298140910026889052236) (lf 1564847) (lf 1564847)) (node (lf 123709622460577) (lf 882782497342455820) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522871) (lf 127554355445796) (lf 3522871) (lf 3522871)))) (node (node (node (lf 565253) (lf 3539313) (lf 1044949475913236548) (lf 565253)) (node (lf 1035923583015338118) (lf 7527109346167288709164) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107521035) (lf 124809334849548) (lf 6107521035) (lf 6107521035)) (node (lf 892973) (lf 1044925283435839508) (lf 892973) (lf 892973))) (node (node (lf 112711552868493) (lf 94563637493767) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943850287122169894) (lf 1008901980485746734) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107603027) (lf 1022421580024102948) (lf 6107603027) (lf 6107603027)) (node (lf 16980549861) (lf 882787994900594710) (lf 16980549861) (lf 16980549861))) (node (node (lf 98966046916740) (lf 119852807913477) (lf 98966046916740) (lf 98966046916740)) (node (lf 4228177943) (lf 9372080995515052818484) (lf 4228177943) (lf 4228177943)) (node (lf 119311374549144) (lf 6124958620587021942796) (lf 119311374549144) (lf 119311374549144)) (node (lf 3211535) (lf 7969822190140798730272) (lf 3211535) (lf 3211535))) (node (node (lf 12819112079) (lf 918833285130780700) (lf 12819112079) (lf 12819112079)) (node (lf 5033730115) (lf 1026940568519524436) (lf 5033730115) (lf 5033730115)) (node (lf 13134604257418382426180) (lf 6051198666989325418510) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3260741) (lf 855775194974240806) (lf 3260741) (lf 3260741)))) (node (node (node (lf 335877) (lf 3375485) (lf 335877) (lf 335877)) (node (lf 15637815465) (lf 1008900880974118956) (lf 15637815465) (lf 15637815465)) (node (lf 12249124496039062568972) (lf 1022408384810631188) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1040495) (lf 855765297222090772) (lf 1040495) (lf 1040495))) (node (node (lf 11745222795) (lf 963865986829303854) (lf 11745222795) (lf 11745222795)) (node (lf 11879702701) (lf 8412724199592309817390) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 1022431476434206768) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007675) (lf 990879889286758426) (lf 1007675) (lf 1007675))) (node (node (lf 5972893717) (lf 139646433132551) (lf 5972893717) (lf 5972893717)) (node (lf 34638576115739) (lf 8043744288718243676218) (lf 34638576115739) (lf 34638576115739)) (node (lf 1126020317460381850) (lf 5903633720499123699724) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326231) (lf 7969885240535582031904) (lf 3326231) (lf 3326231))) (node (node (lf 1297089471455658008) (lf 1135009369000722460) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 97926681115941660810297348) (lf 8486484176279750525014) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805726957799) (lf 7305631307199385174030) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342673) (lf 96763331969072) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1253521) (lf 95666437472284) (lf 1253521) (lf 1253521)) (node (lf 12550758563) (lf 8486511174787770613804) (lf 12550758563) (lf 12550758563)) (node (lf 8117504253868195217548) (lf 137998776107030) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958515) (lf 1044942875622146068) (lf 958515) (lf 958515))) (node (node (lf 14026940559) (lf 1035926879268028468) (lf 14026940559) (lf 14026940559)) (node (lf 837768498751226002) (lf 9297996781644673400884) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232641372183) (lf 14764761148) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884832075870) (lf 855768595756974106) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 32437539397643) (lf 1144037459580928096) (lf 32437539397643) (lf 32437539397643)) (node (lf 33539064438813) (lf 9298185936127558189114) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 1044923083875680268) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 7010591500505180471332) (lf 3457325) (lf 3457325))) (node (node (lf 12013887651) (lf 1026938369496236060) (lf 12013887651) (lf 12013887651)) (node (lf 12027736550504384708614) (lf 9298185953719744233562) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1049465172316979368) (lf 5903633724897170210836) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3473755) (lf 990896383974686776) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 548869) (lf 3244383) (lf 936849883871707192) (lf 548869)) (node (lf 55528894341157) (lf 1026940568519524380) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023060679) (lf 8486529217773582450784) (lf 127008023060679) (lf 127008023060679)) (node (lf 893027) (lf 7969669061156398088212) (lf 893027) (lf 893027))) (node (node (lf 1646761) (lf 102263507337244) (lf 1646761) (lf 1646761)) (node (lf 33538393350181) (lf 9371972904725949218860) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027415751) (lf 124804636852246) (lf 14027415751) (lf 14027415751)) (node (lf 2023669) (lf 120956211937300) (lf 2023669) (lf 2023669))) (node (node (lf 14027202705) (lf 102263507550266) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286629) (lf 8265060178308352278580) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415303) (lf 972881979761164350) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114833121) (lf 127553684078618) (lf 17114833121) (lf 17114833121))) (node (node (lf 10404369013426366930954) (lf 1144039658604183652) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 68723570810909) (lf 963882476215369804) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585320401457315920) (lf 7010510422517748121612) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457327) (lf 1044936279626022948) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597575) (lf 3457383) (lf 14764720188) (lf 1597575)) (node (lf 8412526040113757855876) (lf 8412499018511429255212) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15638012103) (lf 1022405085738827788) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 990879888884105236) (lf 1958091) (lf 1958091))) (node (node (lf 13624369291) (lf 138546786828295) (lf 13624369291) (lf 13624369291)) (node (lf 8707655931444491223180) (lf 8264979110216524578862) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223377) (lf 891800693793931296) (lf 6510223377) (lf 6510223377)) (node (lf 2007157) (lf 7674584207470803320854) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 1144016568994218042) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476296319124) (lf 8412697181293080428596) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510288981) (lf 120960775381080) (lf 6510288981) (lf 6510288981)) (node (lf 3211529) (lf 747685505382268960) (lf 3211529) (lf 3211529))) (node (node (lf 33537319477269) (lf 1135001672419213340) (lf 33537319477269) (lf 33537319477269)) (node (lf 17114325179) (lf 9371972922318135263308) (lf 17114325179) (lf 17114325179)) (node (lf 827491) (lf 127552744554508) (lf 827491) (lf 827491)) (node (lf 3506491) (lf 828753594928267302) (lf 3506491) (lf 3506491)))) (node (node (node (lf 122887) (lf 3506547) (lf 120960238469200) (lf 122887)) (node (lf 3288670245) (lf 8412553061706957799468) (lf 3288670245) (lf 3288670245)) (node (lf 1663171) (lf 1022408384407977998) (lf 1663171) (lf 1663171)) (node (lf 8389500973) (lf 6789194534027151147028) (lf 8389500973) (lf 8389500973))) (node (node (lf 918828891648401540) (lf 1026915281966759980) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015105872015) (lf 8043744282121173909550) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107586627) (lf 124805710315558) (lf 6107586627) (lf 6107586627)) (node (lf 17114783959) (lf 82469680807958) (lf 17114783959) (lf 17114783959))) (node (node (lf 118207768879251) (lf 123154362794068) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825639465) (lf 8412634134196832010298) (lf 3825639465) (lf 3825639465)) (node (lf 12765696389844703002698) (lf 5903624713299868942348) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178773) (lf 882793492458733600) (lf 3178773) (lf 3178773))) (node (node (lf 855771900466610318) (lf 1026919677798285340) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 13624729795) (lf 1035951066443415636) (lf 13624729795) (lf 13624729795)) (node (lf 134705812644005) (lf 7231790287708884205582) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227975) (lf 120957419896870) (lf 3227975) (lf 3227975)))) (node (node (node (lf 598041) (lf 3506557) (lf 598041) (lf 598041)) (node (lf 3959791659) (lf 8043744281021662281772) (lf 3959791659) (lf 3959791659)) (node (lf 121509793849485) (lf 81372115337236) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114718439) (lf 81370169180180) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473615) (lf 1135002772669693998) (lf 3288473615) (lf 3288473615)) (node (lf 797232803100295312) (lf 9298185929530488422446) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 102762974708232082422267924) (lf 124806918275128) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2072701) (lf 738675007592628250) (lf 2072701) (lf 2072701))) (node (node (lf 10805780631) (lf 1135024762163740679) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124557991190806554) (lf 9371909862027747311674) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123160135155916) (lf 693631312455745548) (lf 123160135155916) (lf 123160135155916)) (node (lf 3244321) (lf 990910676015448096) (lf 3244321) (lf 3244321))) (node (node (lf 1319057) (lf 1135019264605519900) (lf 1319057) (lf 1319057)) (node (lf 125907840344261) (lf 9298167937122211463254) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608413863) (lf 7231871352502177021966) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473749) (lf 972874282844225584) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548871) (lf 3440993) (lf 936853181466918972) (lf 548871)) (node (lf 99517145063587) (lf 1026943867054456860) (lf 99517145063587) (lf 99517145063587)) (node (lf 15503909063) (lf 9372081019704308629600) (lf 15503909063) (lf 15503909063)) (node (lf 909387) (lf 7674539170375017906196) (lf 909387) (lf 909387))) (node (node (lf 1812045835) (lf 8926167068) (lf 1812045835) (lf 1812045835)) (node (lf 90673421238059478307651620) (lf 6862999539014284247086) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13624729743) (lf 124804905009178) (lf 13624729743) (lf 13624729743)) (node (lf 2007219) (lf 693636810013884438) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 1008908577555300357) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337380) (lf 1008905279020630068) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116066455) (lf 127558584090686) (lf 135804116066455) (lf 135804116066455)) (node (lf 17047716064) (lf 855768597904474138) (lf 17047716064) (lf 17047716064))) (node (node (lf 14698111115) (lf 1144040758115811430) (lf 14698111115) (lf 14698111115)) (node (lf 4228341807) (lf 1144026463994544204) (lf 4228341807) (lf 4228341807)) (node (lf 123709890961617) (lf 7674638245168773726220) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309873) (lf 120957285400612) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 3457387) (lf 990906279982137406) (lf 1335443)) (node (lf 6912598055) (lf 7527082324569524437036) (lf 6912598055) (lf 6912598055)) (node (lf 14564335817) (lf 1022418279878557708) (lf 14564335817) (lf 14564335817)) (node (lf 2056363) (lf 738671706776043540) (lf 2056363) (lf 2056363))) (node (node (lf 42333143965709) (lf 139646432673799) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433647) (lf 9371783754641110941742) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 124809335013408) (lf 14027432081) (lf 14027432081)) (node (lf 958517) (lf 1044926383081701398) (lf 958517) (lf 958517))) (node (node (lf 46732801187861) (lf 1135019265209892940) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228325427) (lf 8412724202890844700724) (lf 4228325427) (lf 4228325427)) (node (lf 6510288921) (lf 127558584303704) (lf 6510288921) (lf 6510288921)) (node (lf 3326217) (lf 7305703374689027883040) (lf 3326217) (lf 3326217))) (node (node (lf 10478020867438799962124) (lf 963865983540641820) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564833) (lf 981902372551442516) (lf 1564833) (lf 1564833)) (node (lf 1876195) (lf 1044939576550342668) (lf 1876195) (lf 1876195)) (node (lf 3277117) (lf 855775192826740774) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1171591) (lf 3408249) (lf 1171591) (lf 1171591)) (node (lf 11879653543) (lf 918828887621337132) (lf 11879653543) (lf 11879653543)) (node (lf 14698504331) (lf 1022431474152505358) (lf 14698504331) (lf 14698504331)) (node (lf 15906676909) (lf 828743699323617300) (lf 15906676909) (lf 15906676909))) (node (node (lf 1215997189231337478) (lf 1144008872412823596) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 8781442908838841073806) (lf 9298122879135705120814) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134467) (lf 127558583894054) (lf 14430134467) (lf 14430134467)) (node (lf 25233883192) (lf 936831192174034966) (lf 25233883192) (lf 25233883192))) (node (node (lf 1253401) (lf 126450682986503) (lf 1253401) (lf 1253401)) (node (lf 466969) (lf 963872580610719802) (lf 466969) (lf 466969)) (node (lf 104576584825607806998102042) (lf 666609714691473420) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293461) (lf 120957016965152) (lf 3293461) (lf 3293461))) (node (node (lf 104464343285902) (lf 918836583665713180) (lf 104464343285902) (lf 104464343285902)) (node (lf 55531042021443) (lf 1135032458745249876) (lf 55531042021443) (lf 55531042021443)) (node (lf 8707908163813707907236) (lf 6125012664882062114830) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3391821) (lf 1044936280431329328) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1253511) (lf 3408255) (lf 1253511) (lf 1253511)) (node (lf 11745468587) (lf 9298122878036193493036) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301325) (lf 124809334915092) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718383) (lf 990896381558767636) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957261) (lf 918833288956182580) (lf 5435957261) (lf 5435957261)) (node (lf 483379) (lf 9372080992216517935150) (lf 483379) (lf 483379)) (node (lf 52232775721043) (lf 1022435875017654328) (lf 52232775721043) (lf 52232775721043)) (node (lf 1711436586065690684) (lf 792718200839471130) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12416393365) (lf 1026940570734198874) (lf 12416393365) (lf 12416393365)) (node (lf 1126004372998078618) (lf 9298140900131284402234) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138553499295948) (lf 6789122472035066576908) (lf 138553499295948) (lf 138553499295948)) (node (lf 3195173) (lf 127554087010336) (lf 3195173) (lf 3195173))) (node (node (lf 2885984291) (lf 123151745450012) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878448541828) (lf 9298194958719975735382) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8781695141208057757862) (lf 7674638246268285353998) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178841) (lf 936849882932019256) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286739) (lf 3391845) (lf 127556100014140) (lf 286739)) (node (lf 99517413531813) (lf 1035953265466703900) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416071) (lf 9372081023002843512934) (lf 5436416071) (lf 5436416071)) (node (lf 614443) (lf 6125039689778361270292) (lf 614443) (lf 614443))) (node (node (lf 9597722763) (lf 123151744991237) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292621) (lf 8043591159733843034158) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071971074081079438) (lf 1022408385615937568) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2023603) (lf 6125039690877872898070) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 1026922978548154426) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 1144013269855010868) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 1022435875957178438) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260675) (lf 120956614590490) (lf 3260675) (lf 3260675))) (node (node (lf 981886983751221386) (lf 810742494416699420) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819325103) (lf 8486466156383682871372) (lf 12819325103) (lf 12819325103)) (node (lf 123709890896033) (lf 7231952416195958210572) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473717) (lf 990906278237306916) (lf 3473717) (lf 3473717)))) (node (node (node (lf 106501) (lf 3441009) (lf 7674737355146901635140) (lf 106501)) (node (lf 8486285992611741450374) (lf 8264952087519248678956) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 972854491970469900) (lf 1663051) (lf 1663051)) (node (lf 893029) (lf 7674584206371291693076) (lf 893029) (lf 893029))) (node (node (lf 81000834017446539126980612) (lf 837764097616855084) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 25841409253391) (lf 9371864819434403758126) (lf 25841409253391) (lf 25841409253391)) (node (lf 1008921229187940496) (lf 1022408385884373028) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7852564565) (lf 7674674279463350894614) (lf 7852564565) (lf 7852564565))) (node (node (lf 810731505810817156) (lf 117656670355540) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228325399) (lf 9371972909123995729972) (lf 4228325399) (lf 4228325399)) (node (lf 123159866687688) (lf 15571116126) (lf 123159866687688) (lf 123159866687688)) (node (lf 3293453) (lf 1044931881311010848) (lf 3293453) (lf 3293453))) (node (node (lf 12819112091) (lf 1135002771930857500) (lf 12819112091) (lf 12819112091)) (node (lf 1450145) (lf 1135024762163740756) (lf 1450145) (lf 1450145)) (node (lf 1876069) (lf 990910674673270796) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 91265773830182) (lf 3178821) (lf 3178821)))) (node (node (node (lf 57349) (lf 3506553) (lf 57349) (lf 57349)) (node (lf 12416524453) (lf 9371864818334892130348) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 720657310883774484) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413527748780) (lf 7969822183543728963604) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1187983) (lf 95666437783598) (lf 1187983) (lf 1187983)) (node (lf 1450033) (lf 8486484154289517969454) (lf 1450033) (lf 1450033)) (node (lf 981902380672499858) (lf 138000520937520) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1024123) (lf 720660606801412122) (lf 1024123) (lf 1024123))) (node (node (lf 5972893719) (lf 138547525812308) (lf 5972893719) (lf 5972893719)) (node (lf 101716906541208) (lf 1035930175722389562) (lf 101716906541208) (lf 101716906541208)) (node (lf 1126020867820241050) (lf 990873291277369356) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3227927) (lf 1044939577892519968) (lf 3227927) (lf 3227927))) (node (node (lf 53328528777233) (lf 1008908577555300380) (lf 53328528777233) (lf 53328528777233)) (node (lf 55531042086981) (lf 1144052852273938516) (lf 55531042086981) (lf 55531042086981)) (node (lf 1612349146651181126) (lf 6125039686479826386958) (lf 1612349146651181126) (lf 1612349146651181126)) (node (lf 3178833) (lf 936845484885508144) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1253509) (lf 3539327) (lf 1253509) (lf 1253509)) (node (lf 11745452195) (lf 9298140892434703007788) (lf 11745452195) (lf 11745452195)) (node (lf 130305886822541) (lf 1022413882503069718) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657385143260282928) (lf 7674728321559367811092) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 9731956877) (lf 1008905281503756340) (lf 9731956877) (lf 9731956877)) (node (lf 12148170899) (lf 8043618184630142189620) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 118753900298300) (lf 48934106488855) (lf 48934106488855)) (node (lf 1139548161054703836) (lf 7674674281662374150170) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14564139161) (lf 1144034160575987719) (lf 14564139161) (lf 14564139161)) (node (lf 33539064504365) (lf 9298167921729048674362) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364451415) (lf 7969714092754625363980) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375405) (lf 7969786163542802956324) (lf 3375405) (lf 3375405))) (node (node (lf 12013838499) (lf 139646433132572) (lf 12013838499) (lf 12013838499)) (node (lf 12027736542807803314182) (lf 9298167939321234718810) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108608659625) (lf 127552878772238) (lf 128108608659625) (lf 128108608659625)) (node (lf 3359067) (lf 127555697344568) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 127557308121148) (lf 1204357)) (node (lf 6641602578041397330052) (lf 1144040757645852700) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973352521) (lf 1022398488668962828) (lf 5973352521) (lf 5973352521)) (node (lf 1941707) (lf 7010483405318030360596) (lf 1941707) (lf 1941707))) (node (node (lf 10403045515) (lf 126450682527751) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577741) (lf 7527109347266800336942) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 1022418281220735008) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 7674566193072293806102) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 1135009369739460666) (lf 10403111059) (lf 10403111059)) (node (lf 134702591025301) (lf 8486466143189543338036) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348821) (lf 972891875365814352) (lf 53332287348821) (lf 53332287348821)) (node (lf 3514795) (lf 6789149504627947126816) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 963864884028997660) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325167) (lf 9371927886321861476428) (lf 17114325167) (lf 17114325167)) (node (lf 15101272225) (lf 936825693676208140) (lf 15101272225) (lf 15101272225)) (node (lf 3359035) (lf 792724797909237798) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1155205) (lf 3359091) (lf 1044953873959813188) (lf 1155205)) (node (lf 1384489) (lf 837764094328520748) (lf 1384489) (lf 1384489)) (node (lf 1679563) (lf 124803965763596) (lf 1679563) (lf 1679563)) (node (lf 8389501029) (lf 747678906030800916) (lf 8389501029) (lf 8389501029))) (node (node (lf 774698310208405636) (lf 981879285692973100) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91277957943850287122169870) (lf 1026916379263664174) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5704933443) (lf 1022431475628900388) (lf 5704933443) (lf 5704933443)) (node (lf 16980549813) (lf 891795194289553430) (lf 16980549813) (lf 16980549813))) (node (node (lf 98966248267908) (lf 119855693643860) (lf 98966248267908) (lf 98966248267908)) (node (lf 1396149973103820838) (lf 918836584202731578) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 1008925627905540248) (lf 639588116927201292) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3244303) (lf 990893083829141536) (lf 3244303) (lf 3244303))) (node (node (lf 10403111055) (lf 98961684070428) (lf 10403111055) (lf 10403111055)) (node (lf 5570601027) (lf 1035947767908483156) (lf 5570601027) (lf 5570601027)) (node (lf 13134604257418382426148) (lf 6124985643284297842702) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3293509) (lf 7969930279830390702118) (lf 3293509) (lf 3293509)))) (node (node (node (lf 204817) (lf 3391869) (lf 204817) (lf 204817)) (node (lf 15637881001) (lf 1026915279752036396) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301387) (lf 1022413882368851988) (lf 121510062301387) (lf 121510062301387)) (node (lf 909359) (lf 882786895388966932) (lf 909359) (lf 909359))) (node (node (lf 1433743) (lf 1008901983103090734) (lf 1433743) (lf 1433743)) (node (lf 11879702697) (lf 8486511175887282241582) (lf 11879702697) (lf 11879702697)) (node (lf 48933972254741) (lf 1022435874480783408) (lf 48933972254741) (lf 48933972254741)) (node (lf 2072827) (lf 720660609083113498) (lf 2072827) (lf 2072827))) (node (node (lf 3825475609) (lf 139647037456468) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550665770) (lf 8265105217603160948794) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890977997) (lf 675616913946230796) (lf 123709890977997) (lf 123709890977997)) (node (lf 3162395) (lf 7969930276531855818784) (lf 3162395) (lf 3162395))) (node (node (lf 1297089471455658000) (lf 1144016568389681180) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 97926681115943860034904068) (lf 9298140915524447191126) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407277777095) (lf 7674566188674247294990) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277139) (lf 127555160473648) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1384593) (lf 95666571690012) (lf 1384593) (lf 1384593)) (node (lf 12550758539) (lf 9298167914032467279916) (lf 12550758539) (lf 12550758539)) (node (lf 8707800064226900869260) (lf 1022425977131155478) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811091) (lf 7969930269934786052116) (lf 811091) (lf 811091))) (node (node (lf 10805715085) (lf 1135006071070359604) (lf 10805715085) (lf 10805715085)) (node (lf 1482805) (lf 9371783757939645825076) (lf 1482805) (lf 1482805)) (node (lf 12617996333166656897094) (lf 16846127164) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1720444884832075838) (lf 936833390257602586) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 50031738724379) (lf 1144037459715145824) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570860077) (lf 9371972912422530613306) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690018385) (lf 738667308729532428) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506477) (lf 7231952429390097743908) (lf 3506477) (lf 3506477))) (node (node (lf 8338730055520019054755) (lf 1035945568885194780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118210990497987) (lf 9371972930014716657754) (lf 118210990497987) (lf 118210990497987)) (node (lf 1049465172316979368) (lf 6789077440436839301140) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3490139) (lf 855785090578890808) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90119) (lf 3277151) (lf 990910677626060856) (lf 90119)) (node (lf 88253503491431971867082756) (lf 1035947767908483100) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14430036163) (lf 9371972933313251541088) (lf 14430036163) (lf 14430036163)) (node (lf 893003) (lf 990874391325884436) (lf 893003) (lf 893003))) (node (node (lf 7379454317793767374980) (lf 102258473926663) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 9298194935630231552044) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730823) (lf 127558583762966) (lf 16040730823) (lf 16040730823)) (node (lf 2056437) (lf 127558113984532) (lf 2056437) (lf 2056437))) (node (node (lf 7674638256168252850316) (lf 102263641767994) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538930286613) (lf 9371864822732938641460) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441649815) (lf 120959030550590) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089213) (lf 7674701303260138422298) (lf 2089213) (lf 2089213))) (node (node (lf 12550627475) (lf 1144039658738401380) (lf 12550627475) (lf 12550627475)) (node (lf 68723570745373) (lf 1008918473160163404) (lf 68723570745373) (lf 68723570745373)) (node (lf 1585320401457315872) (lf 6789194529629104635916) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522863) (lf 855774093315112996) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1204363) (lf 3539303) (lf 15571058748) (lf 1204363)) (node (lf 1368103) (lf 9297942734051098345516) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 1022407284762116108) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 720657310548230164) (lf 1958059) (lf 1958059))) (node (node (lf 7453250302387237781643) (lf 138547525812252) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062946280693907596) (lf 8412553062806469427246) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396644407632368042000) (lf 1022431475360464928) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1024117) (lf 747680005542428694) (lf 1024117) (lf 1024117))) (node (node (lf 7748434236364146507923) (lf 112159112200268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 8486484157588052852788) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973385289) (lf 118753900347480) (lf 5973385289) (lf 5973385289)) (node (lf 3227913) (lf 1044926383752790048) (lf 3227913) (lf 3227913))) (node (node (lf 33537319477261) (lf 1144008871808172060) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819308721) (lf 9298194953222417596492) (lf 12819308721) (lf 12819308721)) (node (lf 843875) (lf 7674701295563557027852) (lf 843875) (lf 843875)) (node (lf 3522875) (lf 7674674288259443916838) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 3539315) (lf 127558114476112) (lf 188423)) (node (lf 3825541157) (lf 8486340038001930223660) (lf 3825541157) (lf 3825541157)) (node (lf 1794251) (lf 1022413881966198798) (lf 1794251) (lf 1794251)) (node (lf 7315497005) (lf 792714902304587796) (lf 7315497005) (lf 7315497005))) (node (node (lf 1171471) (lf 1026915282100977708) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 8265105211006091182126) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107586579) (lf 1022421580158320678) (lf 6107586579) (lf 6107586579)) (node (lf 16577781975) (lf 127553415643158) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429659287) (lf 125353251864660) (lf 14429659287) (lf 14429659287)) (node (lf 3825639449) (lf 8486421110491804434490) (lf 3825639449) (lf 3825639449)) (node (lf 12765696389844703002650) (lf 6051198665889813790732) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195157) (lf 891800691847692320) (lf 3195157) (lf 3195157))) (node (node (lf 87971266216078) (lf 1035926877187244060) (lf 87971266216078) (lf 87971266216078)) (node (lf 14161600707) (lf 1135030259721961556) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 6124994650483552600078) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260743) (lf 127554489663526) (lf 3260743) (lf 3260743)))) (node (node (node (lf 598057) (lf 3539325) (lf 598057) (lf 598057)) (node (lf 3959808043) (lf 8265105209906579554348) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301381) (lf 1022424877485293588) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958119) (lf 127553281425428) (lf 1958119) (lf 1958119))) (node (node (lf 5435957263) (lf 1144009971790233646) (lf 5435957263) (lf 5435957263)) (node (lf 1466419) (lf 9371972905825460846638) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 1022421581366280248) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1711436586065756268) (lf 6494001596149522546714) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12416393367) (lf 1135024762902249558) (lf 12416393367) (lf 12416393367)) (node (lf 105015911276699) (lf 8265123232001670463546) (lf 105015911276699) (lf 105015911276699)) (node (lf 138553499295962) (lf 7674539165976971395084) (lf 138553499295962) (lf 138553499295962)) (node (lf 3277089) (lf 1044953871543894048) (lf 3277089) (lf 3277089))) (node (node (lf 1843361) (lf 1144026463994478620) (lf 1843361) (lf 1843361)) (node (lf 918844288368394372) (lf 9371954913417183887446) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407143297191) (lf 7305658328797149446158) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490133) (lf 127558114213936) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 155659) (lf 3490145) (lf 972881979022753852) (lf 155659)) (node (lf 99517413499043) (lf 1035951066443415580) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466154191170060422) (lf 9298194966416557129828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 990876590349172756) (lf 909355) (lf 909355))) (node (node (lf 1812062219) (lf 5637373959) (lf 1812062219) (lf 1812062219)) (node (lf 90673421238059478307651596) (lf 7527082325669036064814) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040648847) (lf 1022431474957811738) (lf 16040648847) (lf 16040648847)) (node (lf 2056439) (lf 7674539171474529533974) (lf 2056439) (lf 2056439))) (node (node (lf 1812127763) (lf 1008908580038639674) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337364) (lf 1026919677798547508) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108004270019068102) (lf 972885278296047684) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3162371) (lf 990906277566218266) (lf 3162371) (lf 3162371))) (node (node (lf 14698373275) (lf 1144040758250029158) (lf 14698373275) (lf 14698373275)) (node (lf 8523341883) (lf 8043744298613848326220) (lf 8523341883) (lf 8523341883)) (node (lf 15101305049) (lf 7969786150348663422988) (lf 15101305049) (lf 15101305049)) (node (lf 3375413) (lf 90166262202404) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597587) (lf 3285391) (lf 990910678028714046) (lf 1597587)) (node (lf 96218610196643) (lf 810742496564248620) (lf 96218610196643) (lf 96218610196643)) (node (lf 15638077641) (lf 124803965485068) (lf 15638077641) (lf 15638077641)) (node (lf 1663147) (lf 7010501419716539875348) (lf 1663147) (lf 1663147))) (node (node (lf 42334217805837) (lf 139647037456412) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637904994343) (lf 918829987132964910) (lf 34637904994343) (lf 34637904994343)) (node (lf 15101206729) (lf 138003474546720) (lf 15101206729) (lf 15101206729)) (node (lf 8389566565) (lf 792716001816215574) (lf 8389566565) (lf 8389566565))) (node (node (lf 83417800140907063963435012) (lf 1135019264605519879) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825623079) (lf 9298167918430513791028) (lf 3825623079) (lf 3825623079)) (node (lf 103971162662587912732344344) (lf 15235514462) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195149) (lf 7674638256163890004000) (lf 3195149) (lf 3195149))) (node (node (lf 10478020865789331144716) (lf 981880382318559260) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12416589985) (lf 1008923970718318676) (lf 12416589985) (lf 12416589985)) (node (lf 1892579) (lf 1044942875085275148) (lf 1892579) (lf 1892579)) (node (lf 3309885) (lf 936839987327369254) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1237127) (lf 3424633) (lf 1237127) (lf 1237127)) (node (lf 12416524455) (lf 7896125292435443646508) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 124809334865934) (lf 1679437) (lf 1679437)) (node (lf 16980484301) (lf 7010591491709087449108) (lf 16980484301) (lf 16980484301))) (node (node (lf 1215997189164187654) (lf 810743599364210734) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8781505959783715651726) (lf 9371909855430677545006) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 96763667513392) (lf 14430134419) (lf 14430134419)) (node (lf 206715971371064) (lf 120956346155030) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 1677910037) (lf 138546787287045) (lf 1677910037) (lf 1677910037)) (node (lf 3825639465) (lf 981886979388637242) (lf 3825639465) (lf 3825639465)) (node (lf 121510733439131) (lf 7010429357724455305228) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326229) (lf 87967238946848) (lf 3326229) (lf 3326229))) (node (node (lf 104463940632718) (lf 102260219002908) (lf 104463940632718) (lf 104463940632718)) (node (lf 46734412161093) (lf 1144039658134208596) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003056068993060733092) (lf 6493947546356924235790) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440973) (lf 855780690384879664) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1384583) (lf 3441023) (lf 1384583) (lf 1384583)) (node (lf 11611234467) (lf 9371909854331165917228) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323533) (lf 127558583746580) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958063) (lf 855765299369590804) (lf 1958063) (lf 1958063))) (node (node (lf 3288604689) (lf 98964972666932) (lf 3288604689) (lf 3288604689)) (node (lf 417827) (lf 7527109350565335220276) (lf 417827) (lf 417827)) (node (lf 48934106587207) (lf 127558584041528) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020088513050675347516) (lf 7010555466210603302938) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14563877013) (lf 1026940570868416602) (lf 14563877013) (lf 14563877013)) (node (lf 1126004372998013082) (lf 9371927876426256826426) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332690034775) (lf 720652910220017676) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227941) (lf 1044926384021225508) (lf 3227941) (lf 3227941))) (node (node (lf 3422855203) (lf 125351037141020) (lf 3422855203) (lf 3422855203)) (node (lf 1026932878649892996) (lf 9371981935014948159574) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076843046387410583718) (lf 990888684574605326) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227993) (lf 972878680487854136) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 548899) (lf 3424613) (lf 127556502716476) (lf 548899)) (node (lf 125905692598437) (lf 1135032458745249820) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973286983) (lf 138003205611608) (lf 5973286983) (lf 5973286983)) (node (lf 109412288176133264657432618) (lf 6493974571253223391252) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403029131) (lf 123151744991239) (lf 10403029131) (lf 10403029131)) (node (lf 95119232770189) (lf 8264952088618760306734) (lf 95119232770189) (lf 95119232770189)) (node (lf 130855844003982) (lf 792721501991600160) (lf 130855844003982) (lf 130855844003982)) (node (lf 2056419) (lf 6789122477532624715798) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 1035930177802911802) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 8043744285419708792884) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108004270018969750) (lf 124809335324742) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3326211) (lf 738678303845810208) (lf 3326211) (lf 3326211))) (node (node (lf 18143888236565) (lf 837764092583575580) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564859) (lf 9298122895628379537484) (lf 1564859) (lf 1564859)) (node (lf 15101304993) (lf 990893082486964236) (lf 15101304993) (lf 15101304993)) (node (lf 3424567) (lf 120957285679140) (lf 3424567) (lf 3424567)))) (node (node (node (lf 172037) (lf 3457393) (lf 7969885260326791331908) (lf 172037)) (node (lf 1035920284480454790) (lf 9297969755648862617644) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107537483) (lf 1022435872064864268) (lf 6107537483) (lf 6107537483)) (node (lf 1024109) (lf 7969732111551181389844) (lf 1024109) (lf 1024109))) (node (node (lf 81000834017453136398098436) (lf 918828890909671468) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 34637770711055) (lf 963865983540953134) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 1022418281489170468) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 990893083158052886) (lf 7852564533) (lf 7852564533))) (node (node (lf 83572884127876) (lf 117653516222471) (lf 83572884127876) (lf 83572884127876)) (node (lf 3825524759) (lf 9298194940028278063156) (lf 3825524759) (lf 3825524759)) (node (lf 1008925627905540248) (lf 5903597691702104670220) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3326221) (lf 828750296393383968) (lf 3326221) (lf 3326221))) (node (node (lf 10805764239) (lf 1144009971319816220) (lf 10805764239) (lf 10805764239)) (node (lf 104465954111648) (lf 1144031961552699476) (lf 104465954111648) (lf 104465954111648)) (node (lf 59930162274341) (lf 120955675066380) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195205) (lf 7674701309857208188966) (lf 3195205) (lf 3195205)))) (node (node (node (lf 139271) (lf 3187075) (lf 139271) (lf 139271)) (node (lf 15637749925) (lf 963864884029325356) (lf 15637749925) (lf 15637749925)) (node (lf 12249124497688531386436) (lf 1022405086275698708) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1957999) (lf 990893083023835156) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 963865983540641797) (lf 11745222795) (lf 11745222795)) (node (lf 3288719405) (lf 9298140893534214635566) (lf 3288719405) (lf 3288719405)) (node (lf 48933972369477) (lf 1022424879364341808) (lf 48933972369477) (lf 48933972369477)) (node (lf 1040507) (lf 7674566195271317061658) (lf 1040507) (lf 1040507))) (node (node (lf 2214797333) (lf 139646433132549) (lf 2214797333) (lf 2214797333)) (node (lf 1531963) (lf 1135009369000935482) (lf 1531963) (lf 1531963)) (node (lf 1126020867820175514) (lf 666609716973174796) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3277079) (lf 7674728328156437577760) (lf 3277079) (lf 3277079))) (node (node (lf 1297054836503805968) (lf 1026922976333217820) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 97926090784102505085681668) (lf 8265123247394833252438) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1612349146651181094) (lf 6493974567954688507918) (lf 1612349146651181094) (lf 1612349146651181094)) (node (lf 3244369) (lf 972874282441343024) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1384581) (lf 94566925828124) (lf 1384581) (lf 1384581)) (node (lf 12550791339) (lf 9371927868729675431980) (lf 12550791339) (lf 12550791339)) (node (lf 130306960629901) (lf 1022418280549646358) (lf 130306960629901) (lf 130306960629901)) (node (lf 202317387923504) (lf 7969876226739257507860) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 10805715087) (lf 1008905281637974068) (lf 10805715087) (lf 10805715087)) (node (lf 12550824099) (lf 8264979113515059462196) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470535) (lf 124809065988156) (lf 52232641470535) (lf 52232641470535)) (node (lf 2089087) (lf 990893083426488346) (lf 2089087) (lf 2089087))) (node (node (lf 7969822190145161576596) (lf 1144034161180262490) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33539064504349) (lf 9371954898024021098554) (lf 33539064504349) (lf 33539064504349)) (node (lf 1576312652513886294) (lf 990879888347234316) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3391789) (lf 792723700679311396) (lf 3391789) (lf 3391789))) (node (node (lf 11476983971) (lf 981902372551442460) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 9371954915616207143002) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541542600) (lf 990896381156114446) (lf 128108541542600) (lf 128108541542600)) (node (lf 3391835) (lf 7674701319752812838968) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 120960775290940) (lf 1335429)) (node (lf 8412490009117514285188) (lf 1144052852273938460) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512069) (lf 1022399588180606988) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 7231844334202947633172) (lf 1941675) (lf 1941675))) (node (node (lf 11476787339) (lf 126452897726492) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 837765193840148526) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223437) (lf 124805307662368) (lf 6510223437) (lf 6510223437)) (node (lf 1859763) (lf 7969714098252183502870) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 1144016568389681157) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 9298122882434240004148) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401685) (lf 1022435876628267088) (lf 5973401685) (lf 5973401685)) (node (lf 3547567) (lf 7674593220167616217120) (lf 3547567) (lf 3547567))) (node (node (lf 33537051025429) (lf 981879282806915100) (lf 33537051025429) (lf 33537051025429)) (node (lf 2089151) (lf 8412724216084984234060) (lf 2089151) (lf 2089151)) (node (lf 15101206689) (lf 972854491232043020) (lf 15101206689) (lf 15101206689)) (node (lf 3391803) (lf 7674638259462424887334) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1220741) (lf 3391859) (lf 120959433162820) (lf 1220741)) (node (lf 2751782949) (lf 7896044227642150830124) (lf 2751782949) (lf 2751782949)) (node (lf 13758980291) (lf 127558583681036) (lf 13758980291) (lf 13758980291)) (node (lf 7315693645) (lf 7010510426915794632724) (lf 7315693645) (lf 7315693645))) (node (node (lf 918813498284261508) (lf 1008900880973791237) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91277957943849737030778894) (lf 1035923578652622894) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5704933395) (lf 127558583877668) (lf 5704933395) (lf 5704933395)) (node (lf 16443547829) (lf 936831191234347030) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237015) (lf 119852807913479) (lf 1237015) (lf 1237015)) (node (lf 1396146674166186006) (lf 7896125300132025040954) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 123159866572952) (lf 7010402336126691033100) (lf 123159866572952) (lf 123159866572952)) (node (lf 3260687) (lf 828750298675085344) (lf 3260687) (lf 3260687))) (node (node (lf 12819062935) (lf 963869282075574300) (lf 12819062935) (lf 12819062935)) (node (lf 13356277955) (lf 1135026961187029076) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 6789068429939049660430) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342661) (lf 936839988267057190) (lf 3342661) (lf 3342661)))) (node (node (node (lf 335889) (lf 3416479) (lf 335889) (lf 335889)) (node (lf 8560118009301034123428) (lf 1035922479140995116) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082829) (lf 1022418280415428628) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 936830091722719252) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187857) (lf 1026916381478387758) (lf 1187857) (lf 1187857)) (node (lf 11879702673) (lf 9298167915131978907694) (lf 11879702673) (lf 11879702673)) (node (lf 12544308436063486623812) (lf 124809335144496) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2089211) (lf 1044923084815204378) (lf 2089211) (lf 2089211))) (node (node (lf 5972959257) (lf 1008923970718318597) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550665754) (lf 8412679170193105797178) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218715) (lf 7674521151578461880332) (lf 139103322218715) (lf 139103322218715)) (node (lf 3490077) (lf 990906277968871456) (lf 3490077) (lf 3490077))) (node (node (lf 1297089471455625232) (lf 112155823800348) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 112713432342723) (lf 9371927891819419615318) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777063) (lf 1044923084009897998) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375445) (lf 990896383437815856) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1646737) (lf 98964972404764) (lf 1646737) (lf 1646737)) (node (lf 6862972516324592599178) (lf 9371954890327439704108) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132620) (lf 1022431474689376278) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811059) (lf 990910675210141716) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 1135006071204577332) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286643) (lf 918833285667848244) (lf 33538930286643) (lf 33538930286643)) (node (lf 12617996333166656897046) (lf 15571116092) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1720444884831944766) (lf 972862187813437466) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 50031738707987) (lf 1035953267547095140) (lf 50031738707987) (lf 50031738707987)) (node (lf 68723570860061) (lf 9298194943326812946490) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690018337) (lf 7674584201973245181964) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522861) (lf 7674674287159932289060) (lf 3522861) (lf 3522861))) (node (node (lf 1351717) (lf 1135024762163740700) (lf 1351717) (lf 1351717)) (node (lf 127007083520195) (lf 9298194960918998990938) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108541313192) (lf 675621311992741908) (lf 128108541313192) (lf 128108541313192)) (node (lf 3539291) (lf 990899682509619256) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p36081 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10a41e446ef8daa1bba8c3d0511025436e2d38661045a175a3cec6d521b51c86390879ca30b1e0c15d51838d5e18f4374c6d50dd11dee41c877aa30300fc0208c6319720c2467246eb8daa1baa831c26720c545fe26085750a8d436e3748869a1b621a28bec5750df535be8bd8d6f033a3b528bdc19703463592377c6ef0f3945e628186a290331b6c133838d06b91e5640c88390f2945de40b88510ef142468488682a2eb08fc6665173825a228a39cc8391031032602288570e7203228b8c045019145be32f85d48e4f212439380688ed31f6c0ec87b10ed11fc603487f1040d45b640b885110c11fb63f6875190ae1d4241fc85f107e1a0a8b1d1630ea91d1e42c8746a2d728e41bc8a4aa2d31d940f047418f1a20243a050d182160502397d0d10e5d1e5e42887969083214442086828f23217c3c847ef90921fba8b3c76122cb215c39c516390921d928b0c8250f45457e42c872ea2bb040c043496f8ae22f624b6c96f12da021a8adc7df09c51fc63b687248e5301a439487f0a2b30134169476f90921dba8abc985130e021a8aac0fb010d1b9e82986b10c0e1b9a8a9c6e10cd6111c38186930aa5420617c82f722191fd684087f4a2a3099413482068fd721443f5514f8f661e9a8a6c2db0595452e3cc882590722092875c6db071e43aa434c86921f14526843885aa28f13042b78544a28b441431851438c521a742ac5141888e18c289fc66f0c6144f673681a51ea5413e21e8478a09b10ac04343718dc641341b8904f05ee0be4888475d90ae1d7289dc76722731ca4034504d8dc618bc13d827d209944de26084fe8eeb17942fe47218e421dd2887c65b0df520b6416861690bb1b8c35082f705f2443c2ad47198e32217289ac6e304ee0e541b7513381ba125a898c7f70df50e8e3718277074619b41b586950e0544be43587f4a25b183437d507d8dc6064c226907d20eb1b8c13e819306e1203e37190748fef1b54434886d0e421c6442d87f722591c7638e880ea25b15242a386070cf21b9a895c6f70e1944a61a1853985aa0eda29ac535010614e2881c6e32205449e37183990e054496371818f20b5145e11782d28a23145c34985108dfb198c36b83930df9448e1168fb8a24311242228032a23f1b5c3738787223b1b5c32f86fc8bb3169c2ec511b8b5e199c20686c70be1446621e90b8a22f094412585caa22b16bc2d982348ffb1c743fe511390be1fda888c44d221f112c019510d888610fc019510b8df641fe83f87f6a21319441515107904621ba882c5b10b6600ca881c39706e51f4641c87d0a20319cc87fc85d10be20ca876d05110611e0631d90ed0ce61e044358830a173194c85c50fd87560a8a87dc65b21f31b5c37e50f78b5a1aec32485caa1eb07e411d50f381ba09dc1d082cea1e309dc16750ef8b5a193485c4787a1b621a238fc71f0f0d1e0e3c1882390a2208a876c26305ae0aea311c6270c460daa414c8290c2d43ae176835ca1d3099c1768364a1cf18dc872c6d50dcd4386310861921c11bee36b86faa1c7127433850e18d76172a3e5c54508b21f2c3fa50df90d21f2e43587caa1bb1fd486dc86b10b51e1641c8784a1b308cc3348236a1af01441198669213d1ca641787288657010412581f104410c86190868d065543560ab810d025e076c869c74721a321643b14185899615520c1c185001e060a867c0e903ad433608d81190d45432e178836aa1931a54350850e9eb743247ad84151eb9432620b841d1eb1431e01f816d010d43162f284252155430e35f8324a18307c410f50bf864a0c8435f82570bf942f6126824b054542ee20f842108f142e637182710c6142de333843d0c613c6e793823f1e3542d601e829f08de0302855c051215542ce028824f010d04d608b8134a163045c0b68134a15f1b8405e80bf215b09b432984410c6142ae11b8031081d42a60298425010d429e08b83190269429605e80bf0ca60a8a851c42f0bfd02f601e80bc8edb21643b6509b80a2426a84fc24b213d42860088001040e1904104509f80a207c411b509d81fe0404797509b846e007c043509980a2093411c50978026001c000806907e61c8c3e0c8570f811bbe390885b0ddd16fe10283810b7d42562178086a127424c377885b0e421e7441e835d0c261a0a849c6050c121a0c1ae9091908221443d0508f831e42361cb907a8e37045409d45bf87aa1ad405785a50b7e205c38d87790f9e419430a845aa11719bc24d508983120634019508790d61e72842c6d705da0d9483486fca10741c42c2508190d6202a83fc71910d9155e3708556a0fb1a842ad45f98bf2156a806c4070065402e8058d9908aa403283dc6e304e20dba3cfc6d70f3e1e9438c871d10da1ff437d860d0a9141963239064a0f31944153507785e20ca22e4c5ad0b9141d61b6836f0d1a187c37a50738dba193c22086f50d161562838d051101541be1f18032a0db1b8426584470aa54176370905ca0d71acc32283830dd141a6436906790be1e7a832c0af0521418e175835ca0c310ac2ff505f8dae1fd43fb87210e32216c43686e70c061bea3eac73910ae1f5282ec44720b7132c2ad482990be20a282cc6a70c861ba282bc2ed06c5415617b8236a0a71b6425d8544a0a321ac434504f8ab21a841b8504d8ab217e626884d3006517de2fb80850bf1) (ReplayFast.packedGroup 6 0x1a8a91dc4ab247310f48efc66723bd48de32592358d7e1722919c6110a8948c63358702a45f025401951fb8cda47ea916c64521c948ae1ca9216a4531a9c87251c18d664702913c6c70be1489628f84dea447189c86552218436172a8a5c22d21b6452c19e521f8b4e210290ec2f106d9486e17b8232a43309f41b7521784ee432a90ac38524271acc37552118f561d24097520f8e56216a89dd13b03ad4836393873ca4170214040853ea4131a9c8b752078c5e0a9a902c2ed06bd4516127823886d3064c0c883692289480e2048032a40301ec25a51ff85e20c928fec3ab0e0547ee1ce8702a3f31d1c39151f7843619342e851f580f614fa8f9c60721c947c6138836aa3df0bc435151ed84ca0d8a8f5c7e31012210427183030d9d47a6353905ea3cf18f435790e4a3cb09c486551e3813202f28f0c20f05451b9e25d86e6a1ab110486a51df881a12428eec3c307cd44b61ca91a8a0bf417c2a286070c1a474a373c6b10dce417c2a2886d2259476e3d987d6a3b341448968544a3af00a417d51d58ffa151a8e9c6fb239321b438c90e48bdf17a42f786190cd2445c8e48232a3a3146c36551cf8f0e1ba28e6c6690bd1472e0fa821ca39307c42e551c78dd245241af40d184f2034416751c584a208ca8e1d1130a8947061c286e8a37f1ac48b751bd87ae1ec403451bb8d9646e63ec884aa36f09dc16951b586860c8a8d1c649234546ce38c884ca36309742ff51af859e0b4413a8236a35b1e3439251ab82da04e28d4c27706d5429631f90a4a34f086c19151a58c8a1ba2373d1130e321b9a8d1c6bb0b91468616f82dd010d465621b882ea2ff0bac1b247f58fea161a8bdc5bb09be1f9c40d516f8c8643928a3c267228d4546223855f0aa5451e1bf86e922920d82874c5250b0943562ae8552a1a30b8c1708086a15f1aac29286caa14f132c2a950a587aa16ea849c5210d9542161338364a0c7096c2ff44fd8fd613f2249c6250925415e1df840ea0a7147c365486b886e414a3e5c6d90f95217e36a90928dcf1b54373478185ae1e0242cc19721a917e637085f890af00f48574851807a4292427c38f210921262d39194908f06948bd48458db6418a421c04721a120f62d3916e90731b5c8bf483780724542417c6d9228d145e13a8516905b0e3487446ff8dae1bfa40fc16d214d0d8636d83608b7716942dd412f806e04ba2eac5a70ba9082601c8208840f00e410343d980760f621ebc03b07ad0f6e01d83da816b00d405a40b1806a02c2059c035016502de01a80b68283011c0a04133806e04ca065c0450195033e02280ce819b011406643dd80760f72098c0370261205636d905687eb012c1fa43f780960fda1f9c04b07e50fee02583fa87f3012c1fc477790be1dda3e6c85f0f991f8642f87e09023217c40a472b90d61caa3ecc86b103d1c5641787148f7720bc3dd4771905e1dc2399c82f0e651e2e417878a8e7f20bc39f47c7905e1f623e2c82f0f8d1c4e42487128f7321243dc475590921d523a4c8490e911ece42487c48f371ecc3cd477f8f661dfa3f3c8110fcd1f4e40887d28ebf20443af482b907220b240bc839106d2026428884e8f2721443c947e390a21f8a3dfc851102d1ec63d887be8fe71ec43f947db8f621f6a3e4c7b10f911ebe40487ae8f1b20243c6477390121dca388c8590e211ede42c87b68f5321643d4470f90ae1c3a400c85710011a0e42386828fbb2114341472d90861a0a395c83d0d05185e415861689931f7426440698e5a01a2392c72b00d11c8e39280688e2f1c8c03440198e2e006238ac71500311c4e38980188e231c4400c47a78f4e1ecc43a87008baf169c2eb435d8db60d721b2c6db06c90d7e36d835e86c71b6c1b146ed8daa1bb282cc6d520b11c0636b87008a931b642a4454d8db215322a2c6d90a89151e36c85468a971b642a545bd8b4a16f22dfc6470b7d46262d89188a1eb014487a50d78496435a86cc05121b1445e2d69116a21309c488450f38cde43ca82dc6e120b506163708184a1971b8c86550c184964302858c03f2161431612890c4826b00fc09a50b5820242d284ec0fd2139428e12e90a284670144119423580a208d211bc051046d08ee028823a881f014c20747038dbe1c0a11cc0510471087e020821ea0ab014482a45558dc215521b9c6e306e5156e370855a8aa71b842a945598dc21562839c56120e5030e01e80c2817f00f405f41fd8b6607f21e4c5b1079104ee01f813a826f00fc09b45f18b5e17c238dc03f0e35052e027814a818300f406040c5807a031209cc03f027104f601f813c8b9716b42e545cf8b5a173a2f7c5af0bdd17b62d785ec8bd716bc2f545e98b5e17a210ec0410439089602082248443010411042238082088a1f4c04307d10f9e02183e687db010c1f643eb80860faa1f7c04307dd0dae371836a86db1b8c1b6436f8dc60dba835c6d520d517362d685cc8ba316b42e846f58dba1bd28c9c6d52325464636a9190a2871b848a1511580a24452387c70f003102860508630a33f103c2d883c70d454676315827d04f61a8c8cdc4cd099e00ca8ccc62b0c52029c88251979f3a3f2419b8eaea32b197c2eb51938db21b6c5b6428d8c82081414651918db21b5c601518f80a614428c6c5a50b4e303a8c5c6630cbe2ba27a9cda91cda068c7a951898846)) (q (ReplayFast.packedGroup 6 0x4e76110832b04ae17aa9cdc2f704f60daa9ccc5f1238a17a29cbc5d104ae1722770cee11afa067471653958c960f8c2e853938ca60aa29c8c16f02694e3e35485baa71b368c7c782871fb54e2e2929071a0e2161a9c4c04f009a073a9c2c18f10ba4e129c3c4410aba155a9c2c18f27060dca42ec6a110b94e0e317827b04fa17e29c0c4410aa54dfe3639242a6fb212c3675375872e48728e7d1cf0df54d863359126a67f18dc9be49afa6c226d431b9375135a26bc4db933f26fa1c244d8537d8a424dee8729367a6ce21829bac9af136e1b1491889af073226da9b6d34f0ce14cde1f8849d0921474e3ec885aa33b218c83ac8170ce121762ad844d10b926be8ce89af088e41d435091d2a437132c2875075888e41d443d887d23a613442698033031e4c1a8e9c18f0ab546769b689b10e1626d431b933f21ca218c430885b104a414490d84b7233a4dd44d9519d8dc6196c9b689b10e1626d442d905122fa26b490d869310fa21ec8e986a1233a12dc431912f102e18dc338849d23be10d42a58179266e0dca90dc65b10b641448be89ad23a61b8c9bd89b30b5e103492b86670d8e17c4351825124354dee4d584bb10b64144431882510c24dd69ba911ca6f31034363850ea2d31c9c8b453778c9a0a9a8e9c9ab23a61a2c342936d13621c2c4da86370cb64cfc872886310c2216c412880920a243e49b289af0aea12ec4d69375136610348e8850ea6eb1b5c99f85a710920ce442053658d164d929b9d125031e18bc1b951d3a6da26c438589b50c6e196c99f91d2a6db196c9b686fb10da1c6499489b526c31c2c4d88707136e196c9b686fb10de202438589b1267e4d84365536d8ae64db44d65371812e0dba9b7c18f06d94db62b889af26d7132c9b250b78b5e42da9b4c86f26cf20243654875a29e21d487c5365831e4ab29b1d3270b794d8629289aaa6bf1cc4058535da64e1b2a9adc6cb26b346e42ea53578f2221329aad0f90c1e0d729a9c7931012210418784d90d9d4d46366934f901220d29a6c82b0e5947768ee83e7077e143a9a5c7390ff5206e3e9881a86070c0c395534985d21caa9a3c65b268b18e49a1c49f0ce14d06132835ca67f1aac4d5533d85aa19ca98cc65b263243e299dc2a305520b8c05f53398956413a99bc38b21f146d6438886f0e7220242de86cd03fe46d299ac69506454cce9918870a6630bc483b832302da04da997c21b0c9a0a8a996c81110654a86950886ea65716f499386cca65318dc91453279022213292cc73924b120ee3bf883aa64b0dfc3765323902e19ca990c6b306f21ba2838d0710df54c7e87686faa63b18dc35990e4a4431934910531b871e2a7a921c6e324854c668768670a62f1ac4872479ba1b608b4413879b06814c5625a80fb093505160168027028a4a2a989d0cd26094c4607181d6a61f052c986c121023e1a8a972c43d0cde4b92985c3f30e871f243a147b381ce02cc39887b307e5120e26e810b026511ee241861d08f54c2623b84650c611da60788769094d4c1e17b827b22054b8e20983b902624b8c1eb530582d604da981c7d7094d4c060b3824f06a9489e29a853f0102489c2ff52ff806a03b438b52fd8bc2141420752fb81d200d4023810b0e461d1c97b52f982e203dc82652f7834604c297ac10d032e04c2979c4310bfd080e10183daa5e31afc2e852ef8f921d6a24cc4dd07720f5a249c49309314bb63328702a5d7041425a52e988da12d2973c5250a42295a972c65324914b8e3d8874ea5c31d4442152a98c6e4aa296fc61d0c5e0a8a96ec351076d4b6e32892d98d7a1bd2237c45f08de18c296bc25d24a94b562cc84b4a5a7171c1f552d182461a8a967c4b10a794b360fa8220863f095c01690cd063e4b2e2e28220a593092c11952c78b8e18023a6c58d0a7d1cd6032806100ce081c3b9874d0e6a4986097800f0161005603280610022005493052c58b3214fa961c117026d4986058926102614b0604b80bea57f022c8b880b3257b457c39d52bb8116032a95cc5c307d54ade33f92b5a1f24ace834835ca5630264957c101017d4ab6223855aa01b466c945850f02924032955c25304414aa688090e4a4df448493752a784aa087a3aac1512526043c39e875502814136021904ca54b132c28952a38fc22132950c8090d9947a62ba91e8a53f408480c85811e954a762b9857517e54a6e30190f8a5331cac425529785da217a94ac0e501c63cba949c08f22e1375e07880e71bad371601b803b1b894a4626084b917814a3e35586ad16294a368d986eaa517466c2895289a23a441c41e52878d2a1a842895057883e415a942c26f0c614a0e404886ea50307ac103527f8532087a93ecc6f061632fa93dc6f10d760fac23c496f97d625bc5f0527982de04f293bc7870dd949d617c9102a4e7147409684b909c549c607e80c4a4df199c318526d879200ca935c0f5018949a6096830ea4cf1a9c3755265870e498e35891a4a4c31ccc3a5445b886e116a92fc1ff0796174292ec07b026d496e0948343064949660ff85bca4af199c363840d0bd149562188600a4a7081435b85bca4a30ba4420484586f22112927c60906c5493613682cea4971afc351524984da18c2923c4bb0a8d491610d8328a4870bc48ce90caa34f1afc8d35241855211cc2e8523f89c61f84436523d8d8e) (q (ReplayFast.packedGroup 6 0x2f2a2dc03d01fa021a96ac42d25a9516620983b907e60f5ca2bc7b70f855156246848f0c61514e208807f0f6a126422780bea8a313d40a0445f8202117c04d80c0a89f0434184812ea58f10ac963544d8b8a0caaa25c16f026d512611f81eb0411511e12e82550b9551163e29139000a0fca9d4c0ef2751434e0ec90d3026142560829094a88700ec20d9138a883109ca1fc46707cd50f604780ca9a870c749e64847908e350c0cd8d4ca8771af435d8220a87318ac2d685b3278202fc03e80ff04420a8aa1bc5bd1023204441054359a5a15fc69a5433813a44123aac0e30ea94f0631593c0a863316465b8ce50616317aa15c0e318994f061549429054d4c0e62b815b195545d615782d899cf0c1c0ac812e98d7344420c8d2298cf45d465f47af86164a023d5c15f02ae31aa3d4d1390e9604c2058c6510c560a0437287af19ce503c05887ab05465054677815d19fe3384077889d190e319c1c487a9217b1d8c0eb4c6785fa0c1c38d8c6e913b16bc19b909f19991eae058940f19ce50543d780b1281e33bc170889c816318ac32880b10f560aa412982a68f57194431580b1217a08f4040807d00de16c42d686890dea1eac1f5940f19ce4b049de844f0ac611b4633853f1a4633349fe93ff01e20124637815724231c9c98140b1a78219443d7941d281e339c3158d290dca02c49088cff034a50aa970d2e10e2d02c632887af0b5a1a24a078ce70c5634a434f85b305020aa411082fd064a045c8828089016250be67f942d834e30fa058c0b119fd34a6020803d05511eaea078ce70f5e1944344862b0d3e16b42d986e500e201e404180850f565074694921105520884961832481631b941c487ad0e6630fc07480b0a4230a0414c8097277a44140848cff285633bc0ab8c5924220e22694ccff034a50ac9618d28a8574ef4637541d8c561a7c2d685b30d120a9c15193bd28391eaea078ce70f56505667f819b19251eae042940f0f5e1eac677889da81e339c3d782810dca1a7c31591030b5a16cc67f8c93113a088465f830513720eac1ac8d0c913b33fc34f85ad0b661a2417e8323071249fc3d68c3f0e66221e074808d01611eae34f862b22061044042940f19ce1ebc32886890dea16b42d785b305021b94151941504420bf4677815d19fe34446708c930076092407783890f561eb4393878b008e221c44e82d905da0d643cd54298b5a16cc955542782de14faa12c1370649508e1da8cb2a84303cc0728c4ca83f10a41f5541d864a0882a0ac62b0b5a16c49e282a699cf50541da83ad0d3e18ac32882a30b5e16b42fb87af0d12339c192832b0b5e16b42fb941b99de16bc2d685f71a1a50661998ccc99cf194431582a30f5e16bc2d99413282e08dc643941919860cec6735419866e3332a0bc163022a04daa0ac5af0b5a318e2fb8cb298b35054631830518b1505618383091971504e0408215027950462c992e88f5f1ebca07c5af281b16b42fb540b8772476aa04c46d017d1fc60f587f098a750240d2819b18a55026631819719191ebe1d987aea80f03a40788c32a8031c9c391873124c31d1c93047af8ca218ac3d783b105454f1623983ec8f5f194434486f50d3a1ebc2c993c508da040496092ad0ac9319e01b803b18cd4f1631583b1054d1ebe1d887ae985f34a461781a318c534a60d294008f5f4fa418c82fd04aa4f142d785b3050208dc3728cb327f2348c6668c6f0092055c01b80f11a3634a420a87af0e494fde010806b017d4f1632886890dea18ac9e293f707620a8ca02c31927d14f860be8bf2a78b014c31585af0b62164c210840f25d20aa4153804104aa04149e293e1010d500e85e8236a7ef0ec49fb5401834e30729a7d34f0ce54fde32886890dea18ac15382a304aa4fda9ffcd230b0634b29fecd23083a34b29fccce104823332694cd2919fd4fde01e80530c4218a424b80f5012a441405f844f0ac64fd49fb841119624fe2694c1a5071132c66908cab196215f46534d219a52347c2bf8d209a53160c2c08d28a7f731ac2c18c68a7f331bc65981571a4633fc0d28768a7ef014c34885af0b62103c0a28086a7eb05d4211853ea7e71d5c0a053f190561e8c1b153198c6a4c629f7c16b02791fb60a087ed0a5d476e27891daa7db045c09d53eb8e5e07629f4c5ad0b6634629f3c027017d4f960a88140a7c7012c0238c7ca7c3059c9efc6910d3a144a9eec0d5092d4f6e30a854aa7b316b42d98257044145ee31f83d522f54f5e0be93d58ade13042a348838b5a16c41f5487f90fe220c043487b90f621f404353d388ce109c1f453d1866e31c29dec03f27794f3e65f8c6f061233ba9e6c16d02794f2e213810108d212d2974c10125d14ea639393a8a79346b416c53c582ea021c12c93c4a78f0cac16553c584aa0a929e1c18d031244129e0c621277f18a402680530935346612a8220990b346469484f519094ef608b80972209493e431885b102e421c9278670a7771aec37a52218d7e48829dcc5750ae22d729dbcb5b0ae62d9a3bac4250ee91ca6394852ea3b710742be83f323b6129a9dac6190c3e0b3a9d9c32b27464ec632685c8a75f05a428384230a751dd61288774a75b0efc1f553ab888e125a285c50b0a1a1a8a9d4c76503bd4e9e1278236a74b04540b1814aa74707c410e53a181fe02f29cfc2b71f39) (ReplayFast.packedGroup 6 0x3f546f5945f0502087410f82f521850c560138023003a00b46688cd5294e466c18a83548f63053c023803700b6007485492550eae1ec489c525582e63ca40ba90c5821204fc9f284eb218a465a3d8c1730bc517161ed8fd3068a3f447238fd709ba4fd42e292551f9252e42da84dd029e52ec1ee87b10e9e514aa5dc027089e02fc6c484551fb251947ea54b9829e011c01b805b01be44e43a594538692120a92ac5b5029e011c01b805b24aa01a43d883dd089e514ca42c07b06a951fe03d945b0206362422a8fd4a8a7053c02d8027003a42a405f81711b124bec79445c5a7ea17142da8e4707b63f4c1a28fd109ba053c023803700b6009c00e82fd05ea086c24183250e961eec89c83dd01be113c85480c102e236240748f28a7eb0f6c7e983451fa21094723814f008e04fc01b805b005a088417e82f509061d2c89c9255217e17948cb5255803a037c85481710bc73ca407880e329090f6e723802f0bbe178c7eb83db063d1ed60768fd487b713d40a7802d07721374930848305fa08842da83db24aa1ed2930c4f50e8a49563e083f28bc7177c7238431068a3f442f1875b827e008c00e802d01be021c0ba81731f92465c79483350466038ca3f45e3877210c40a78047006e016c01687170e4e1f043b285e328e214fc2bd81e903be3ca22f1c13f02ea465c11b85d307e9177e20983451fa10fde2368fd8869f1d5c3e283f2868b00bc969431fa5a63f42101c14f008e016c013842f08563f547e892ff28a6362202dd2551d5e080c7e48fdd00b61094218842b1fa63f5c7e8831f068a391a18fc2031f923f741238f7304863e7411e802d19a2335418f405b84063f247ee82471ee6090c7ce823d005a334466a805b063f52e418f405b84063f241218f9d047a00b411b802f04063f241238f731fba4b4c7e88e4704863e7492a8eaf0bca3f4c02d8fd7068b0d3c930405b805e080c7e482471ee63f749698fd104863e742f28fd3077200b411e85df0bc6174c9658e4700b6334466a83f70a7614d40b9857b1e521d6c351812506891d6e1018fc900b6048c1a2ceed068a21621fbd2551d5e019c031810909d60fdc3e4875b02814b5e0b9945a8bbf00bc1018fc9048e3dcc7ee92d31fa2391c1218f9d24aa3abc17e82f5064a42fc342868b0bca3f4c9308fd70a3214d42c78fd8863b0a5c98480be8633177c2ff4203a4aa3abc031805f047a042401793f51fa6080c17e82f51fba0c64723831d06524b4c7e892611fae05d4a53843109d614fca38857b03d252ea18ec3191c8e3f7410182fd27ea3f4c92a8eaf005e1afca588fd124c24b5c7eb43199fba080c17a823d005a334466a811b063a0c6435194bf9f3a52e62f18236a4c313d403184830e8a1f04a5c41e183c249843b154b388e63f62a2bc0270179080e7ee945727ea3f4c92a8eaf00ce08f4016802f297e3f5c27a82030b6a52cc11b8f9d047e3dcc9698fd10772530c72384dd07b61ed43e0822907ed530e0b68354a96749547578fd3047a52fc7eb84f500ce018c08485d307f21f243ad945084074954757823d005a00bc6688cd504423dcc11f8f9d046e174c2f190cd1c8e080ca5954bf82ea0d52101c3b900ce13d41fb87c30e8e1edc1015457a7ea3f4c92a8eaf00ce08f40168fdd06aa020c0ba816d1fae391c27a92cb1ee608fc7ce82370ba618042da85c31fa20ee426e83f728ae0f6aa50c5e5046d4fd6a5093f51fae018c02f94c103be1d843a894bea98315fc7ed54bfa4aa3abc0848fdb09e64f92a5ec2331f394fd692a8eaf00c6017c11e8109004600740ba842327ea021c29d857b03d213aca5dcf2927ca458e8b181dea973019ca5bc3b907e5080e03380630906137410154b5833a523aa59cfd1296310ac1f554af884a103aa56c21d27620882a55c19d1b1203f4a54c473017d529e0ba949d886214ea92ac23d24aa3f240b3949ca89b03f405f52559fba08f401682431f3a08dc2f28fd3005e091c7b98cd119aa178c986944d25a63f441dc82fd0ba60454723806700c6042492a8fd709ba04cc3a287c107ee52962788fdaa4ab091c7b98fdd19a2335411e802d04863e7411b85e3261a171492a549f832e3ca2a4ec35502ce3f7417e81151c8e0474776823d0212008c00e949d293e021c0f28f28a8ff51fc6f554a381fa02f2a50c3b31e51527e031805f032e42f609787472179527603380630212009c03f8425085e10c42158fd31faa3f5c7e884dd02661d2c3dd8499089e1154a4dc0bf1b115266090802d261a0c54965549789ba52561f38fd0a9270efc20f83e6a92310a429b548f811a02caa46c6c52461522e1d98fc8a91310541f9548784ba021aa42cfd5290712246f554818c3a126aa3fc2c51f9d51f608e814aa8f7042c02380371e5201f4a3d813305fa077c3b28727068a0d547e4547b8e8e1d8c0ef5479812a03d405f547789123f4c1dc84fb07e551d612b90a88633090c11f8fc906323dcaa39c09710a1512e08b944aa8e300740118086a8df07d417d401b80360084043431ba19a04da18ac31b062a1a8a930d15f24c151b603d807f0a7d51ae023913aa8d311cc1f3546780960ee48de5465885e164c25a5463862a088297ac15725e9026e04c809b0c614b4e21592d2a747092c9d147a9806e1ea2a30c03702b610743d4545f8116115405a545d81ea)))) (q (q (ReplayFast.packedGroup 6 0x10bc3da87a88b8b04240ad81310e960c7c02d80df0b87510c7e885c30c010fe618f805b0212008c00e802f08624ae47e883f91d5e053c09887450ea2177c043853b01be13ac3d484191faa17149f28f288bbf053c02d817324aa3ca47e9841325f50fe6218831f00b60424011801d02d2021c06f83f90f52104c9d78fd287f30474776808d003a10c40118169010e01940ab81591e523f242e2947f01ee529c7ea8deb09d6141c7e983b90f6500467238cd119aa00440a7815b02b23abc7eb8fc907f24c32008cd89025602ac723810900460074098801101be03a407680e11e523f546f5842f0b8a021c7eb83db82ca080c75787450ea20424a2840119b1204ac05581091c8e0c7c0a18f7300b600bc3d484110022113c1ed841b29290f6e72381431ee602ac6c4812b0022113c18f810900b61ea420881310e8a1d440178fd7292a1044084802f19a2335420984191fa63f5497e85c5261a3ca475790c527ca13aca5342ab889e10442da83d107d23f42008c31f0212016c3d4841102621d2c3b88733004600740178cd119aa02cc0088013011a022c7768deb023a04940918eaf0d460aac7eb92fd1fa610547ea80fb010e05d47e48309041216d430042ab8212016c098946105563f54101c4891fa504ae18f80ab02863dcc723803700b60424011802f02563f5c0ad84dd1fa23f6421583e7089e119c7ea80ed083a44e439187270e96457c3eb812f01660c240458fc91bd64be47948583094d04ae05581431ee6391c7ec8431005e334466a812b1d5e05a429d853f216a4ebc284857b0b1a3ca47e9930d1faa055c95c84151fa211543b4412b829e10c401b8109216a3ca40748203025e0c247e481750a7e04ac2bd91628407011c218805b021200bc3a2874b0ea244e409592551fa6104c20a8fd1287e3f52095d0b51e521ec429d40ab82863dcc72380ab025604b41ed85df1b1206747768fd9023a04940918eaf04061d347eb90b58b2205cc29f474d8406011c01b805b005a00bc6688cd509ba525c7e8846707d63f542da85c301da107435187230eda5124a5f45df804e008c07e80bf0b2a3f5c26e94b31fa1165621892d687b704ac01b805b0212009c0178f29032e068c7768d891fb204742ef8eaf008e080c18a8fd728d23f441ed8fd5083244e43b3875727ca13ac29a857b03bd0f6e080846d2562214218ac4dd292e11cc7e840ab82863dcc7238027062a0f6c75780ab1e52065c0d18eed1b123f642ca8fd70bbe1d3420e841b1faa3f4423392ae8e9b053c023803700b644e43b394c103bd177e06f80f1258211b47ea45959e52053c01b805b004e00bca348fd10bbe3f4c3a680bf00f616523d8c4eb27c91d36209844f08da519c0788fd48bbf053c084859524aa05d43a98fc90e8e0c240994595805e51a47e8814f28e214fc06f81010af63f5420c947a8157391c18a83db1d5e050c7b98fd9015651c42ca874d1fad16560818fd501be053c023803700b6042420e91390e9604cc184948a8157391c0a1831507b63abc2ef8d891fb2053c0238f73006e016c084802d02e605c47eb8fc906420c24099874b0ee202ac1039281002e3e7415594a11fa50aae20b92608157016c05580af2272510c20e8fd11faa119c2ca852b16090a86150861f0555177e0a78f7300b604240138023005a516c07e80bd02e221441408fc904da0c24099874b0ee24a04a5e43db804604747768197033a3ca46c4816528b50c5603f8411084a10bc218842b1fa63f547eb8fd102b6080c757811d062a527c776420388623f5c2158fd1084a3f4c1dc842f1faa104427a8203068b1f04a444315806e016c013811d1dda06746c481b7017e37ac22790b48287391c01b805b004e008c18a8eaf023a3bb41ed81431e5205942ef87b1068a06746c48fd928b603f40db80bf08da52ac2128deb089e3f547e88fd3216b039ca3347b182ca00bc9698fd109ba3f5c7ec84310e9b164429f43459c8e0c5475785df063e050c794816507b6016c0848027004600741a287a91fa2037c04390a9085e3f4c7ea92e301da113ca4d45df99a233540ad81591fae3f24a4c83f98a12529a18fc02d0e99050e017831f062a3abc011801d0bbe0fe47ea842f0286021a3a6c04b00923f4ca508f9c87f30c54757811d1dda391c078874d1fae05a421883f88e9b03c40cb815702121d322efce47062a3abc08e8eed032e055c1ed810900fe01ec06f85df1faa0fe47eb874d89ba160c86943f99c8e055c18a8eaf19a233541ed811f1c8e00dc02d802d275e14ec7e984eb0a12012c98694990e2e4b2c85f87c10ba60fe22efc0df00f601fc08e8eed032e055c02d810901f637ac02287a909ba3f5c3a68fd887b70c5475784110bbe3f4c1a28fd1083610647eb8fd502d2141c9679470862b391c1ed8fd3068a3f4418a84191faa520c0a7841b1fae0074084802f08323f5421285c51e521ec485492550eae1cfc3a992fd00c2009c0168cd119aa430c6c490b5090a121c94986311dda0a5c0928123043a492c10f50c381160f3a3d8c4191faa01840a780fb020237ac6c4808b079e1cec8b843cf834601848af874701660f3c97b45c582e6040ca38431587b63f4c1a28fd1084a391c0a78047006e016c011802d005e171497e87b100f6037c38b87270ea21cc418a90c51e52516c08180f71b12) (ReplayFast.packedGroup 6 0x204042805b029206dc7ed8f29032e3f6416291390ece07642bd857f0a6e3f5a162cf29002201f401380f101d20b147ea401781ee3abc08e8eed011e0c7c0718f2903723f3c15b83dd019e005c985431f81ee3abc08e8eed0096046408a8e47006e016c18f43dd8096046407b8eaf022a391c01b811d1dda004403e805b004e12341f983b91fba3f4412b825d1ee63f2418e91390e4a1d2c3b9944f07ba06746c4431d802201f401380e701c20c72246c0f71d5e0474776808f0096046408a8e47006e004403e805b0212009c3e187c10e221c5c1dc80e701c23f4418ecfd507f2362208cc0f71d5e04547238011010202140ad8fd7029214ea07bc0f7002202142758081023205c629d8fd6824b04949684143811605c208cc0f709e63f6a07bc143063a3f5c0aa810902820c747eb815502321234723811701ee3bb2246c7530e8e0044084859502660c243a640f781ee3ca409f848d1bd606ec3aa448d82f2031c2464755866a3f3a2cac011010a00bc26e94970b2a3f42246c3ad039d0c7607b8f290232166c9058010858b50246c4417181c202ca08ccfd50232054c0a1cfc90286004208dc64b0b950466162802f02e2391c08c811b0b22045c7768047002201f402d8109004e334466a831d1fa205043ab87510e7e44e4a2292ff252600e47e98d89017a02fc6f58f73091e123423a8737852e18c218ec2c5008e016c08480fb27e50b1600882c50407080c7ce42c5821233540738deb01da362466881711c8e05043ab87c50eb21dcc008807d004e02f4140808100b63f64a548fd104123f4c247831d1ee64a0417e813c84130ee4a444171808e004402d802f02e21dc416280fb1fa23f74128825704ba3e747b98fc903d60c2410485b529610b160768d8902e21dc439b82c51f391cde00887370e9b3dcc12b8fdc8e6f004403e805b004e0f740a18fc887bb0c24940828101790b16008820384a23f720a1c25d1fb903de023805b005e054407b8eed024a048c08b8e47006e050c7ea80f10b224b820b8c7571085050e07b8eed022e391c08493e502a2009c0a187570f8a00dc02380110102021402d802f040637ac071817122723f4420d82c51fad080e2448fd30ed23f4420983dc81ef04249f287570f8a1d546f580f71faa080c03083dd0ed23f421fbc46f017d0f76a3b8fda840703dc7ea804702a204249f287570eaa37ac02d87691fa200ec89c8413040503de023815102124f943ab80f70ea6457c008808500b600bc0788fd901f63f44a348d890e6e0f9a07dc03b083244e207bc01100fa016c013802f032e06647238d891fb2046408d83dd017e3f44236803b1faa03c42c89138802303dc7948011022e3bb43a68fd702de0fdc07d8deb022a3abc3aa84eb0a751d3607b8f2901f637ac071874d1faa004408a8eaf02a2045c776804700b600bc7ec94411fa200ec20d831e87ef03dc79480fb1bd6038c3a68fd5002204547578151008e016c0848421085a109c7e98fd71fa25144a21875681f71d347ea80fb0eea36241fb94788eeb00443a68fd50f623f5c08a8eaf01ee3ca40a881171dda03a40cc8775298207623d8c023003a05bc21680868eeb1dd47e8803b0022045475780f71e520544023805b0eca1d9c393944308223f5c0b794708eeb1d347ea8769805e51047ec475b8846021a3a6cfdd005e004408c811b0b2203dc79480f1022a3abc0a8804700b604243ad87170ea21d340a08fd309d651447eb816f29391d6e017803b00723f449698f728e9b109402d8011022e3bb408a8eaf01ee3ca40178119023616443a68d8901e2008c01691652942465c863929301ea37aa2c8c411082a3f742c88fd28e9b066401a80f102a251aa2c8ccd119aa106420e8fd10b223f5a07bc01102360464011802f19a233540b5874d1faa1d6ca38945b1b1203dc20c841d082a3f747e88fd71fa6164695c92fd0d4503de08b8eed022a3abc07b8deb011a00d406f804700b645c439e8fd90e4e05547eb8591284d1d6e3ad8fd708623f723adc75b1fa610947ee475b80221d347ea875b1fa210ac7ee475b8772045475784f502aa0424a2892ef29111d36008816b004600740818087085e3f72008c0111fb91cde227948e8bc7012c8b445df8e6e1f6c25345c59faa03c40738f29036e37aa2e1c4dd1fa23f6420f9493062a119c3da8d888b2b119c7ec44998f9201a21fcc469017d0f76a548fd887b737ac022831fa41a4a4a0b8c3e7089e11a495f8d888287068c6c48fd902630404a0440ab811645c2008ce4700460044055815702b63ca42ca8fd68157004418f80ab02863dcc723803700b6008c00e81311fae10c42ca8f2902e2021c29d80df01ea04042758deb1faa0b144218eaf023a141c7768fd3011e10549069170858b1d443b081d90af614fa0b8c431021200b40b481751d5e3f24184812f0e8a459419a8fcf232e1d6c11982ad058a03346f5413180220c7c0558e4700b6042400e802f025604c43a587bb07b60fe422794b31fa2106ca21849907ba3f4c2da90a90eea178c0b28171232d0fe672380ab063e0044017812b27ce0f6e02d810901be0404a308fd4825713747e88fd9085651a2008ce4701560c7c6c4812b00220fe47eb815b0bbe0424098874b00b617142e194711fae056c07480ed01c23ca47ea83db1bd5177e02d81090822)) (q (ReplayFast.packedGroup 6 0xa9a967d3510ce54b2e014826f26754b2632086b725024c9c92952c7815e0e046be4099818602649b852bf8c6a50dc86d52bb87264ae694092b7a50643ea957c28d0efe219a422d3212292211294ac2eb06ea4d02940c3490d99489e2189226a4df16bc93743698dc60da293fc63719a149ee31b879ca483192c92052618d1a47c292ac61b2839492e327927aa33f014c8cf47cb886e1f2a3f9c6bf0fe548d603d92c2a3ef4ee49db51ef8c3650e20a2c075028947060ae9310a32f097497951638c164ada3c0c65d0f01216601b885899ab0bb466a4cd38cca334a0b2c04f02c945760739292a1af039c8b8431984a20c623d7c23f0f5d434e0ab92f689070554241411f8886047a863c25528c5431612b92c6a1870944a5050c1888e154a85fc635271d425630d93c0910f06644434fdd81c24aea7edc25324fd3f5607392949baf03cc6eb4843829e210a416c6db1059207e01f881e935326bc4d44fd3812a51727cec16b25853af620f93ac9d7710a44414e998d864bb2746c6bf23ed37fe0f890d69abb01048604d438cde03741694875871e21d48754cd584ca0e3c1ae4cd38d864e62668d1c921f1165617a859498f7068c72647f3843647dc23993928fab05f42a446038c0618ec52d46038c0618dc5e347c586fe27b2301c635178618cc36e8707179218e45c3860316a209c485b843d178a43bc3378abb0f730e4c86d910721f5180e319863517861aec37a8639170e27b42b08bb90e0e180a3dac5490f6741fc38046039792180c304817d109d1ec641285d68f17180c30492b48eeb10c429f476984a608723acc25b0c011cee0b6873a82370f9c08d83ea8eab107407987168e9f0404062474d8c9e1bd239dcd4306351cd610e9235043d1cce00980ca858f09e416380a08bbf187424b45b782c21c9a284c137027a009ca38821501790f7601d87b90e4e00341eb40ab81fe05c204fc7d5094d0236313862f0935019604f8ebb08363b0420c8ebf0b3202346ae83dd013e3aec20d8ec100ca104429f81731d32433c3b09165013e3aec2098ebd08323afc03084890156372200ac0150e69023604f8ebb08323afc04685091d190f760468e8d013e3aec20d8ec108323afc2ef81731d320f746ae85099d860f3e080846d2581023604f8ebb079e02346ff841b1d821044a1343cf813e3aec20d8ec10832142475f408d813e3aec20d8ec108323afc284809f1d76106475f84111d8602349748d5c811b027c75d87331d32043403284131d7a106475f8061011a0f3c39d85b68e67027c75d841b1d8205cc2efc09f1d76106c76084110a7d14262c68ec2813f027c75e84151d7e105c76085990a11171630c86270545170e3c587668a13027c75e8ec7082a3afc20b8ec10822142476191f528c9142604f8ebd082a142475f45b7891245c46e4459184b64252281c0a5014618c2082c10504b60b92238c1030969027e2c8809e87f304041fc409fa9260efc208809f28d23b0a04fc44f077e104475f841d1d823b1c95c92fd00863574761846108e216dc04f858f0a69027e6ff841d1d82104476392fd00ca018463d8c790a061a8c76290b51d320f742c092bf1b92027c0928e8d27d652d204fc053091e18c40fd809f006516de20e8ec118f631e40b7831a8b2b0bcc0194591a92614262338ec2891b07c496443dd8332068c7468dff1d86512c760841b082e107475d8ebd1d7e0efca2043db8bf20644019416582ca45721e0c6e323dd0eee87f8674863f4704168c2e9241d0b26168862705910af632e82bc863b19249dd43158d1a1bd2162d0cb0d7a0ae630f86f4856b09b416d93b5054d033e067847885571a1434a8324840703f40b8c097017904ae35391ce823f02e408cc273014d03de133884e819f194c05e847a80b7124c82b9493087a199c24b401787ce524c1e08490802300440428081002e13ac0b8801701ee3abc08a8e47023a3bb40088085005e033c02d8595292e14747ea844f1fb20c546c480ed0bbe52d2067c417023e3f4a02dc01700b652947e9405b823203dc75781151c8e00dc08e8eed00b6033c1ed80cf0022046407b8eaf022a391c02d810902561ea40248202825703dc75781151c8e04747768197036e3ca2067c0f71d5e171400b8fdb09da12246f58fdd005e03dc757811d1dda023c02b8011010a005c275840f0232045472380370212334c6678cd119aa094412b825d0bc23e747b98fc9261a07ac18486a502660c743a2874b1fa245943878771019e0eeca2482b9056a0cbc2db934c802f046407b8eaf022a391c01b8011010a016c08480171fa6047c7ee825104ae09741628f9d1ee63f247eb8049061204ac099874b0e9e44e43f9852f1fb615f47ea8fd92822362424480e11bd504ae0088fdd04a23e7402480171fa60b147eb811f023203dc75781151c8e00dc08e8eed010a016c01785c30256525c3918d89089e457ca5a411f9fba00bc07b8eaf0242047c2c88fd500c2046408a8e47023a3bb4008807d00b60424013825104ae09747ce8f731f920c241628fd70b2a04cc3a587330ee24a04a248281055652d420d8d891fa211a406042c581ee4ebc757401781ee3abc0088081010a00bc6688cd5002e105c2098fd71fa23f7495c853b0a124c3200bc0110406012c00b8deb023203dc75781151c8e00dc08e8eed0022) (q (ReplayFast.packedGroup 6 0x189c153558990c2561e3f184e2a5374a6c872558587c60f2297cd2f725f2154aac1d0e50dd6191451a8385134156068e89378aaff495c50745d98cbe1762abec17d142547ce889871923e65022abdd57310c155e61338362aaef0bac35587dd8ffe1ff48a783630c261f72abac37f0dd555ce4049052aae31aac25c851f19ea2102ab7c6cd225219ca931c37d24c555b643091e6aad71aac36653bb843a4ebc9dd55698d1216b46ae8322aacf0b5496f5565817e0a8292dd25b2889558e317844b089a34a40195561808600fc7ff43e7a8a60f9aa3fc18f28fe4492a8bc4cb0dc2144c0df951720b5557e0cb8e60aabb132c28981bf20b9556667b9558aab7010401f8328aab354646cf55578cda55563628702aaa705e482e5551881a1b1c3339398aa9f10349cc554d8d2a1c0aaa5c17928ed442e885886aaa9303741645547831e4a9aaa2c49d2265550e2b086f4aa8321048899232aa7b1b5ca9e54e78aea1b9a8a1c66321f115668a194e70ab149ee32d927aaa7f03740e653558f424d52a9ed1630d0621048a7935590de4d52a9dd11d297a21b28b1c61322c554e606382be816b022c07080b4aa6f10a429f55358d161462856c6df0cda42b223ac3a5031e11d2893c6c5224d539e26884d329ce18c2a99c43d08f954c621383ee974312ec889871928ee152c8f98ba0aa5f491439d91a69ac706a46b1552da8824e623fac7f5248d54ae94c9052a49319440589248aa53127424955278d8a47eaa92c6490ba1548e29295218d564d74a6d5453808601042e843e7a8a60f9aa8fc6ab22f5547616a81ff221147d696a842d23e9546e20684928da71aac40486d2a96b12e4a5a55198136030aa8bd1112a2b18a4351485f85da1ac442f54a1a9420d8aa89c55d299d44461799110aa231654351550f805600c422585f8aa1b184c33f835c90bf12e442f550b893a1682a84c5932265541e0968900aa0b063c1b755038cde125aa80c4ab28bd53fe1d09340a9fb1b2c26b90bea9f7065c27154f9899641b42c79378a9ef014402985f0a9eb18bc15254f38cb219caa78c43708b153be1749352a9db1afc1e045d78cb2175aa75c4a101d219d48b3c60d08b107668b381d889cf00dc01d84e6a19b433409d54e9888e155aa73c27904ea00caa72c4472265538e09484e2a9c3034c08353518b4a4d42a6fc7e70fb9537601883e32669414e355905286c3152c30a8360a88b1aaca22522589724892a5ec6ab297945063379140a9b70f5485f54d98022065c0d18eed1b12535e04b819489cb4bc41e584e4a9ab05f4a3b54d39e8a068c72e44e58d560c9c09484e4907720ec33a54d1909a0f2c3f084dea547020c040860089cb4a8c27254cfa70e4bdc84454cd840a4caa996d32d0ce1532e2cc859f1ec91df60d6875f0ef95326897854aa98f52aca62c7a10a96184442054c39dee4fb472b54c184365294015933aa7eb09b4a0893f51bfe0a8a9a7c635269e4b4aa5fd493273152f62d3934ca977102c2f852f385e64bcaa5cc6650d8617aaa5ac51f09c552ce130882aa9571b6c3fc87ff1082453c3098364a6a71aac9a952f384de4bcaa45c43d2915172e020803d05410f9e97883e70b955296746922107cf10ac1f3447f887a11fa922c6bf2489519e1ea9466a94319fc415549f815e191c1474e4986420c9412986bf043d362e7248eef033a362aa4ece631b42068c7a6549b83523d32a4cc16d2585525e13882f12205525611693aca91712ac24b548384ee0dba9c1d38310ba440aa3fc62f220541be35f906e88eb0dcc313862f0e061a4c2ad446388c611d4318547b8b4e1caaa3bc4bb28ed4cae31a932a9ab306940d38d58a8ef10dc2a5546b813602faa34d33b012e0aa2a33c635217e518e9968672a8c31cac409545f887a44caa2ec0ff01894d2e30c862508f11ad635a863509760f5421b85bb2696152a15cc2b92205516e4268791061d41be32585c920de172aa29c2130065514699a93af07cd513e20e9210a88b147c367544180a6102c019543f8c4a156aa1cc10102e14d669ac86cca86f4cb492954258fb220c2a0ec66f0595401e052809708fd3ffe8038e5709ba3ffaa08c2a728f20b22a04c4bb0a954fd6153947924994fce027804d03994fc6a4985c927d710949db52a3a5461b2a9f3c5ad2281438635d8649275e418c3b490e0a783027416453bb8bfe172a9dbd3970bfe172218cd3a3063243829d7d335010a10ac10e85caa75b19642eb938fa3721b329b8c63b051d4d469a6884c823700bc08d534d8db212ec41f534181ba072a837c21320dd4cd62e89397043944ce3379132a54f09dc1d08372a38745f42608575238621b23a6c0970185158e2b1874ca4b31aa431a92d721f60b54438925905451e661788799022e41dc95383248f330bc4998821f01020954a1242bb84ce0bb4116833d05761e143cc53278d0a4cd28f0c26f23c14c8639c88170b7a0a14339531186861b32986c669267a0b2a985c0d509254bfe31e86af0b794bf62208556a2231a8417a91110ab54bee20484908aab15542ab84d325f3113401952f789a2112c2a94cd380620f1c66952f3841e07f2977c37f06fa266a976c27105454ba695090faa30b08b48c290daa5c71b6c9f852e184ba180296bc65b0c6a4ccc87d52d38d6e4a02968c4cb21a94aae32993932556) (ReplayFast.packedGroup 6 0x559224cc103071e43ec437880910e2205c41282ed0db61aacab18a7b118222fc2d3865f0d9a487cacc95af069a0d2c25e85d50ce61b2c338852701e61264a44557d82f61aecaa186492afa3a34a52821b27ea5304a49802f0062189cadfd3990d2a4c9c9228353026d55f60bd86bb0c92514c2d68103071e0bb436d86dd2ac643ec437886d20ce56fcabe85352b7a299aabec6c7099655f435155bf85da0d9441682612282288aabec8c302f24442ab1c103071e0bb436d82652ac614d432d90fb10ea21bc1bd95bd13f1558e132865b2aa6213aaaac74d20b92f8e081838f05da05ecaaa86bd17c6550c87d887110da2094833891119aa257caca8c0521b619449fa8ada99ab0dec66a5555921e2cb25f1c103071e0bb436d817b0dba1af4aa18be312be19449fa89790a6a43ecaca886f2b7a2f824bcc5af071e0bb436384cb0d460bcc17a90fb2b2a21b44bc8adb20ce558c13395d706c94fd616d93f497c7040c132838f05da24441bd8a438cb621d24afc90f14f12446506890fab2a43ea486c4bb09722f5a1a2c12d0e5656fa081c17b0e0e2ddc0818b730cbe0d141c98aa502f61aac2ac88350cde0374486862f087a0b3c5a182d50c7219ca486c66f0dba49248998a43093a18ec338455990465792081cb77068a0e4c552810323262d748fb890c82072ddc1a28393154a243c489817b088e539406e908b084210242ac84b525d6040c1649341046242222acc4470cd21b743278561216e257c2ac490d8972443c43787eb101255c21a2cb770dae2444486817b0d5643ec32d887110de21b4412881710122f8c275955516e6169c36685d7107a1b2c1a6834b065e56549a6884116e22d9c25e831d0ac22d0c31c86730ce20d143aa5555a1f621bc5f1817b0d561b1c333840d232617c45529399091a4aec97481f915ee0d0c35e8322a32703748c94be390121ec68298b5c83bb16bc36e84cb22ee1b1c5a194db16e21aec351840d0bde432428c81690ee9034e03e80d3235d05ee0bd87b103ba1b6c176838d17c62b7ca938be52bb63a640ee4be382f61ec40ee95551d3255f4a93853505da1b6c35595df10c22f8c25c851f1082159c692557d8d5657aa919c86110b621048979232aae3147c27fd445066a13faaabc43521c7438c89941ddaaaa1aac1c78c0d2aae2fda0edc1db00ba0772aabd55709760bb436d886110b6210489786112afa5022aaac70d2aaa1b6c176957117ca3a64aedcc090b4e56baab8ce990db60bb429a95df10c2576c1bf957117c721844048863104a2f8c2eb83332ad5577e36d86ab2aea576eaef85a7141d555eaba8a12aaab55541c7838d181a549c56f55558d56576caab95550cca57ae1c68add2bd318dc87295e790c6218441295e590122582af1c6712bc31274a7255db8d560e3c1c68ae10c6e43944318861104a2024aed89611815576e33495d1881a17a2ad1d1d321b54a5e19686cca32719bc92b840d21160234249843d059e341e21792ea92c31b3419985d692bf028c13a95a28bd31b1c26585190a1e17a425fc1470ee905ee3d88d070d56574438695db232605ea115d5750a3e4d9a0bdc6db05da577c0bd95af17c905ee17686ab06fe55d442f929710c6218442d896112be2f8c25f84bd104a205c40490870c6e19642eb86730ce255ac365835f045208ac1a6817b0e1e1d52aefd5af13f1576e26595572aaa18942ad81792bb6302456f95dd905a45868b090daabb70bb4873885b210e0d7c416837f136157660bc905b030a11042b655d782f2416a5bac7a110591ec63d88b5d16ea575635595d3aaf6439a3d8cb750d5657445b9870d2aae55548738aa50cae218c11687b0aba33a6438655cf859209448d755cda6924df2ae4c3830f39571e32d927eab7b1aacade55c382f20984427532f84da4cba8c9c5350b4e341428f8be29a0f464c35585671a0e570cae384bb10821e843fc88612b92572c8738b74ab9705f49ed55c9a1ce28429edd3db06c9571e2b38bf516ce280c1bf9010ab87570c38655c58c162102a7ec6ab29f9498e132837d24c645241ae535da6ba42faae1c6ab05da2dd431b90e510c22024ae19445291a2d72ae1c6ab05da18dc8728863104a0cbc2eb8e9916e557069f6813b05f20db2adfc78f061d56f625c851f1a0a21023c1c783057d4dce128823890bb063c42e9372a5371b5441f884110da218494d55bb907241fe83f917cab73196c8be55b78db2424459855b58a060652ad9c6d90df65506437954110d956c62068510a9430dec132863b294156be35595ad897254aa8bbc56120d941a683490fa851b18d416b925322ee0a32ad5c2d719c1513604b944c8f2b202435586ca862708149298795062556a60bc855aaa87193caa155a78446569610283811c594ad61c8866304ce4ad2ad1c1890065456e35584b90a3e1cac8ad43018c6a196c4388301102e28d454b95a185ae19ca180c6350d560c02acfc2d725ad0c06438886f2b2a1ce440485bd06021b32acec3010b79566e3e384a6a47f12ec355851f247e45f2accc63b0c722942acbc8410ff21512acac5a50dae1aac438886f0e722024ac9d4fd1081564606e866f226618bc167543785ae1974a1b8672ab1f421c409558d8ec2077aabbc3ad1951424625d86ab05d605f41bb95770a961854308909106c513f627e886eab17))))) (q (q (q (ReplayFast.packedGroup 6 0x21745f34a0d82f60064386939b0d561af491591e505e22b8453f836d0c760b5c32e87990602086440f91ff11bb0d0c967481f822e3e7440f8137076e1ad603d82e486030bc41948117266105ee0bd80190e1a4e6c37183010ca209c48f8907b24c20b9c35082f90dea1ad447b95d70ca21bd40bc82711a52550c92081ff141a1bf488788dd15a215d4886818b2afe2b1a506c6ab10de21b43c986071646280c1a4812d062123de32886f51a5202c45eb82db248241e410b80b9261211cc23294ad0cd24edc038842524d91ad6328801924c21bd48f886a105ce41ec9cd83192bae194437a817904e234a4aa192ab017211cc232832b0dfa443c47b8ad10aea0f242038ac686571aac43695950c0e2fca18cd1f120f64e6c16d91090656431c16481b3076d0c0600c870d02f64e6c18086bb0c920c7418c836f06da189c317827d0d2a1a8417c86b50ab6159235ad45329ba566218cc0190e1a05ec180831d2bae00640c583188c0f444c25d854b0c224d3218cc0192b820c0418c86490d76514c9cd94dd2a8623dc35a860714e11ad635584bb0d6923de37e88dd030e00ca35ac1790dae21bc43691130a961844928818711ee00ca303cb2314062b441c0812d0726396a18cc6bb273619249d7831d0dc609dc89a912d05f2181c2b293e70cd2438418c941c8c0f192435d9335275e16b423086310cd2438418c93c12ac50c0600c95c10d6a0c0454b8a2325922b6a180c3930dfa0c045068b2d0c0e29e235ac019226a44b40bc82e70d3e2b740c795ad160a29e435a8a50960b1aac58294770d6a1fe45068b2d0f2604b41a48381061d2c1658292c9173d2b7613b86e30c9e10f489f4607825a0e0472d417b80321c349cd86bd24560b148f282f12196556c1b6862f04fa05e43cc95db2b6e05ec1c988dd030e00cc837865b26620f8cadd8219158e466c92183c90d8e0ff42ff417b8e1a006491582c523ca0bc435e836d0c46432c13e939b2bb656dc25d81792ab61aac56e86630dfa56ec438886d104a444c2a58607030e4ccc680817b14cd55feabf803295bb0bc41b681792ab61b5c46e865b21f656ec438886f10da2b1c41288092226490c2a586c70c222b7442085d72bbf0cbc36655db80320bc41b695d7831e1592724c3b11c9156de2b08ad114e2198c37e863b26670b5c99955ad97e62c8c9648a7099f70e0c8358cfb05a156a62d2920f23cd49a61a482e9070a49a2accd56329ee00caabfc3e32afb101c1e4556585f206441b655638c96514c9dd94dd00de00caa5dc18f0031516e29f85149a03436c53d461785e24dba2fac6d506920e14a77417b8d8e54b200cc17b0e0e0062081c6ab2a55006600c85f502f6340408184bb05da1b6c3558a1302fa56dc30b86110c16152c3fd87ff2956453c1c694a115c229fc9edc2db265d185e25d82ed0db64f6a2fac17b0e0e00645fb80190bea2f9c29a817b1a021aec08182ed2a86185c5f3851f0a6a284c36d8a7f06f633d4ad746178a3e05ec680864902060bb400c86db27ea2b841c68d052b5d17d60bd8d010032192408186ab063a15842fa8c0b0c2e4fd41f08ae116624c461a494948c2f19642d38ba30c72132c50986db14fe09941bd80af262215643d08617102a10d4ad443e1a4425304a528e8d043609cc1f0906120c601f4ab245f582f6040c00c8d01063a158450986490d760bb436e86ab0bea2cc41a48377025a516c94045f58d8e17bc2fa85ad22c62e8c509897d28a60bcca5d8a7f04ca0dec0579311071a558c570531185da0d746cc87a128ba49c41db8809262152ee36393f5298252941198627297517be2e494930bdd4f6e42087f90f4255f2680c01902f64f6c68084bb02060bb400c86db02f61aac2d288410f421fe4383957d89761b74509817d105a152c5708615086a19bc40a924906f629faa30cbe7174612e428f951ea7b71c1c6034d019a02040c17680190db605ec3558707180e2f9c2d295ac9a0300640bd8d010e0e2fda680c10305da00640bd8707180e284c83685611746536c409908709322f5c53f826506f6554c1b14bd78ca24fd224cd08715c2554c4164341a8c2536a00cc17b2afa1aec324945302060e3c87d886d20ce444c43787970fc6196c17684990db60c7400c8535121a56f45eb95cb13f1006600c856520ce444c1c782ed0d5634049ed84bb2a76572c1a08a0f113255fc0f281e30bea17cc04353db871e0bb45388a0315a24ad44168377033606845918e8d043611cc15083b51ae134061c782ed1a0212eca9d95cb2326283a680c56514e2280c13687f3164623061bb88c08033419c1c782ed0d56099466a884f1406225c44a84bb2a764d34ad9817f0302283c2d485ab0aea006468089f88683419c889838f05da12ec9a693db02fe060427385a90b5632840bc81db03921d8409f870f00920d02680c7c90b52174c20683fb1a0155f608182ed071e43ecaca886d0cb612643558bf3269a184c427817d1221558e3349163291317a491ec2f32222102c8445163899648f25f1c4410ac2550c34585528933040c1c786ab25721262460c349071e0bb436d935522c653ba24cc103071e05ec5f186bb0c92126487d886f10da270c8338cd5146a550c9fa8a97105a05e4ab988bfa0ba2c6224cc17b0d76550cabe8499097b3a34a52922104364184015807d04b6) (ReplayFast.packedGroup 6 0x1664a658857203e069c6da49798a7225f45a483931556578431c865b12f220d433849798a721aac2ac89788a730e4c355863703ce43944318861102e20242ac8a970a72414c55045398cb60e2c223934101ba44cc0c481cd093a052c33a81670a712a5e54b94f915512a5e223950920d929ee36384cb25ee102c2c7850e92fb0e4c4be9501155525f64be92d107261aac31b90e510c21f8c3c98809112a435434586a12a022a84546925b02f525f61c995011351244626586e10d8e0cac91e850e90bf1aac488885f17062d2c4ee916f10c6218439c8825102e1e4c40494db112a2df457e897d141f414c5b2497d8d7e16b449289210dc2132c4be839b155a436c5c086c722c6545c17982f50b1e4be24bec63712fa165ca7c8b810cb255ba4bec9dd25ee4044a5283871495217e48886ab0cb643ec438886f104a205c40495c710be25f41cd8aab21b625e24bec1e7169218e4ab74979a9f22dfa488c6ab25a224444afcb832ba62d92488d2d10d5643ec437880910bf414cae38b6290bb0f8c23c43418d5616941a043e78d7e0f9a3d8c8090d561694ac9478f84ce0dec05782d706ba1c849b847818f161e7224cc4bb10b9077642d860f210e43aa081c22d0f01006600c83970d5600641c5810303ba0e7c5bb8a1317ee1b6c17684bb02fa0f86a5594c52b95040e00c839710be1c1c0ee801916ee284c36d82ed075a0f8429a8be70972147c081839b19ea32a4570819b2ae62dd21f0c1dd16ee0bb450987b110be192435d80190d56550c1cd8ae107c22cc41a4812d06ee0c3c24c878e87c3132c4be94530dc20e2c1f0832b0d8e230c88885ef037e177428c43e198160f84116878114fd230e37094890655217e00c885f07321c3242fc019073e217a44ac6ab24d1217e0ee801907161aac5bb8a13181a0dfc42f8be72bb248148a788672ae9204613386ee8f63077400c86ab0f6222541cc8c0710222cc41a4839907564cac0ff8205221229fa408c1dd00320e541cc8ae10dc21af4178954317462044a30832b181522563d881dd00320e2c44a839f07362ddc5708c070db6169456e8be722ee2e8c24c881329b522fe3379248912b1ec40ee870714251ec6355801903ba0e2c1cb839f07362ddc5098ae1180e3034176837f04ce18f437741dd80320e5c0ee43fb8512069c4d0432b8b5e458a0eed12b03ba22fc3d886d700320e2c35583ab075a0e6c87d886d20ce0fec4608cd5152e1af437a856506561f0c5118a7102fa20b23e1c21b1d1a11cc150432b80320e2c87d82ed2b2a4f8419543fb80320e2c87d886d20ce0bb43558a03112e22544d8953b269a196c4168a0f0c2216a42d5817f0302470c387871113f21d843e183fa917f0bb400c838b0ca219244af891120d233523d8c1dd05da00641c587b1073643ec5d0886f0cc6099c95a87e31012213c0bc88c306ee067c0bd88be91871aac94089c28f6300641d583a903ba44ac36e838b0d7a550c1cd90fb10de1ec4404882300321aac436906719aa414c365851b12f2230c533821b1d1a0f842e292cb264e52fa461d4531186086c9108e8d07c24c9c2f991dc9187230c511951721b61b1c53d497990da419c66a82ed00320e2c4af959515b62f8486d897918091ec6404882300321aac4d890db141e414c36589f90a361b1caae41dd80320e2c87d8871104a196c895873916e221bc0ee839b154a436c5b988090d560ea43d8866716ce12ec36e86ab0d7a1bd42b290b716ba0b9c17995b3158e4ee25aec66706460c940f98129158e48fc5ae4b718d5619243278b71214a2d0a3d8d28115ed077600c838b21f621bc4048871104a1ce4895839b154a436c5b981dd0f612a5e1768b23152e12ec0be94c7105930261bd949e97e7067c0bd4ba1954a26c44608a96973f21b4596c71923cd2c161a4812d06ee0c3a56ec26705da1aac25c88410f4220b41ae819f22b5204686d881129b52b4632590b6958f1b1caa746ef8dde0d721fdc40d07f6076c6524a0d8d9619c4339834d06961d5242ed29b0c0a182c668433d844e0cf230bc6370daa1aac87295a910c6218439c880929f913563c9830c82f71aaca5a401982f6006426a881f23e1135600c939b02f61c1c35584d52b8228342b38ac72b06218442d8617121a2b4456e8b0502f22172582c535225e202436a817b0d5650243088e9924a21cac11d956b16320cbc28f8fc095bb1b545918cfb14e12b460bd83a300312b1e53e8b2f1422294609683811cc5283600c817b297621761b6881f8d2a48c230bd48d02f5135600c939b02f61c1c355922b05e20db40bc84d50c2e217418087990432207c8ff83432ad621345d08a5117e9135600c82f106da05e4865827d0c5e18ac30f922b273605ec38386ab0c2e159c42e955b06021e6410c881f23fe0d0c50684d50d8655ac4268a511812525456f4a518e3247cc9168a7089ab1b8c1e0812509a9283631391268c2f185c00c48f78c2244bca0444d589aa00941f18cd320de11e421793b690bb0064865862702f61a14381431985ae4aa20bdc0190dc61aac386939b02f625ec4be8a0d16620d2442e865104e247c493082f906322b84a4a926f18150c668f882f90d4209c49cd86e311ee0c6242ec17b141a2cc4174834912fa25ec00c86ab14fe284cae0812d070231941878c610f1e4d2425d84b917ee)) (q (ReplayFast.packedGroup 6 0x98416d8651161a49649978bc289470e3c87d886d20ce44dc385892913d624f449d893f1772250466a8a590fe61af496d8565089e0d2c1988bba86970e3c87d88710e7221bc17686db0b4a1aa496b92e9263242fc42080f3069a0d2c25183bd23791fce5828b0a8f8705f42b8879f0f690cc63f9821b0f8609cc9ca83b106610f860be83e092532f8c1c790fb10e2205c32d91370e1624a44a48b0f268a277a587c649071e43ec4388817160a2c3c902838f21f621b48338cd510e2205c32d934514992c3e32d934515fd2526324838f21f621b4833865b13da33545828a5b161a5304a52826109a2464c4274929871e43ec436906710e2209489b870b05da1b6c8348cd5161e1af4870851b170e14847e0865119a2252435492d70c6a4c6492c82d5236a127c139826f0b961a54494900d170925264a4894717622af486d891117952e1e87d88710e72196c5e18b870c06296c2d29319217e194422894b324b1438687d88730e3a21b4833886f101221c43e88cfb17862e2452e8cd111fe48b267dc6a90d952c3e1c790fb10da419c8348cd510de202417690e119f6334458792d306ee48b695a8abc961f2bfc5998b0e960b0e3c17686ad06ee2c12902c4bd2982529410d8e8d19a2189c137802f077e56fa47fc639093e47742c5861511fd477624f858b034e11628c9c179255944de38580190a4a1aac894c38f21d74da487d48bf8dba22fa870cbc3161a1aa495c506993da27bc59989de9f8329345998a5c9a031aa49904cfb94ba4b4c51743e18db61aac25d83e08f6b0d9430786150f69334e354863f0b7933461cd8bd6995309b41514ca58d5a4a02632c0dd073630e616d866f24991616290858490af079c42b4c0b87e220f2602c60d0a992fce594817d13912f9e35381dc97c303741664b718736464a599c49f26312c169aa8a9790124a02543c67d0a9529ee206851894870994521497d815e30e23c5c6ab05da2c123c0c6c70996417420681bf0a310776176838f0f161ba40ee878092bf09b4166491f86ee2a62487c07d290923fe0cd83649183099432d82d710ea0dec4da429b8d8e1014287429385260a6c31845398ce619c43aa86ca82cf1bdc0b3853911820e3c35595c7071e43ec437880920a62f72460c8c1071e1aacae3838f21f621bc40486ab25022ca2460c38f05da1aac48790fb10de21b44049067123e2fec5048cd514ea086c97486cb0686146c8d3932706421a8454b45398dee059c1c782ed00321b5c355853911fe196c87d886f0fc6202448f88c109725114a9e88410692184c53d89c891832c7c46089fe91ff006437b81670a720e3c17686d70d56247c32d890f21f621bc43687e3101221ac83388ff12be25f425c953d1082184c53dcbf3109d25f64b1896717d229b4a52821b0c9a543cae1946892bf414c4ff48ff90121f8c66a826513fe228c4538a17109e511435f817906864444192812902f521ae17686d721aa4e1c25b81791082184c4274539871e0bb429c891f121e43ec438886f10da2094833886b11fe164c4be94f929ca2cdc86d8a9891ff4b440c290a725ee05e430e862f240a257c694946912fa23fc59982112111257e51b8377134914e61c782ed123e196c48790fb10e221b4412906712be164c29c8a8714f653e4a728c0f21b62b92543d4f929ca2a1c86d8a268a730e3c87d886d20ce0a0466a94e50a7129ee96884bd14f652924afd2d1030a429c97b81790c3a1134427882d04ca079c0c4895f07362b94a528a2692bf4fcc1f38ae527ea2a0a19ec2db27ea09b41db861905960d0c19e491f871e25e2435c38f19aa4a544e44539934a26d4a7c810314350cc62ca91a681ef198c07b41678a720064355886b12be1aac32d81670976247c5b1851f0aea45f443787eb101244dca2283312b65247e31b86e72b8e43942ba838b0726216c550912f03ce54049a0954b167d059e32d86ab16da2d6c31b84b90a3e25e41c583931546079ca8080dd26822d040e6916f027e04740a5886310c2059c40b87eb076e140416a83f12a5219d2435c53900321aac48f886b07161aac1c98b7116da2aac32d81e72a022d2431c80dd268205e4a3b87fb0ff2205c2ac867116fe1274a8d4ba1968e51dc5bac17926812dc6355838b0cb62d9e0f389238c6e439443088090d9a44a4954491f8a7200643558b6710d72dbc5c1863721ca218c430885b0fa2205c404912f12462d2c21b891f10d5248e00c81e700321aac31b90e510c620944918593087a54048ef8aad21b62e02491c0190d5618dc872886110122dc248fc923123e13ac355857910021b2c36685270a520d2c38b84a108b203ac33b42ef8b560bbc3954b71895647442d04b678d56196c87d887110de209440b88092b8e079c5b3856b169218e45ae4b67887a54042558aab23be436c5bf4b5d8d9619c428d950a90bb192c886885d0065215e1cd93408a7314e442b801895bb09c49bb4adb8b7a1b3436581ff0686146c9938ac786422a5ea0b8512941f436c50e4857a6d6215a4bec8090d564a024bcc6ab2b8d217e0c791250c5e0dba42bc397031e079c9f99565270a072403a814a8a730064355885f0a722e0c31b90e510c220242ac8b8129f2283a29cc38b072625f429c8b4913b62aac0f3897916c612e428f951f16f6111c9a091330cde16b40c685930962) (q (ReplayFast.packedGroup 6 0x1d347e9927103951e3e6ce91f51b3d1e062f4838d030222b40b3870b003214948bb8ab519a22954132837b100633ec42690672aa620522f4c181115a0bb40b3870b0032149438891770bd22c1c31c849f215e214c40488170682183c33845e9830222b417681670e1600648bb86bd12e617a431c849f0b522e14324945308161e022f7d4530996233454486c71222230c2f787750bba051c28c4781a0ba1d345ce837b0f1e02bc6cc878107362baa5cec8cd1512199c4614b8589961b844c38985182216bc8b189111186444417a82f30c4a0634844944123120fbc1e445e992e6200a205d4c1294a12f4313840b0bd1200e0b38181115a1c2c00c9177174a1924499844720ba06340c483e70062101c5c28a5510062ad45c3c0dd21152e166689551097925ce0c088ad05da059c38580190a4a45dca908cfb109a419c82e8179105a0d7c55a837b19a2295249fc6172a422eaa456c18102ce22b449f8019143e252631b8941961e4c5a49fc167030222b426586ab05da4b4445788ab13ce287c8b788610c2e202450c893f0ab2287445489cb1282146c9bc48a98d7e22a249fc16705da279c30b8a190d5645bc42d908710c2202436d9263134e23dc4e5834906f25434a7748f78c9a1aac10d48ada2ee1c2c00c89e70c72127c2d48a1d215e214c40b86710cae5742454d1d1122116a632c894888af452440c43418f4220341b2835d0336162a0c0ca6106821c340c0816714160d0460186ab2aea218443188170fa20bb431b86db03ce16a45ce856b10121aac3658b5d08ae57122d4c16703020d046018a0b06fe1aacaba885b210e2064a808ad88683059c0c0870b003214941a08565173a0c74a908bfc8683059c0c08a0b003214943888b2b12ee25cc32785a917fa1aec37a833114ee200c1a08ad890070dec40c8a7b0f410d061a08a7b10691c4635583490f164d5c3674341a7b629dc31d83408b53059c0c080190c6a149467d8853102e10f41a08ad90cba2a5c3388c01093a477a1a0c43d22662dc424e8c0105df1964338418189d60d040bfc2ed0d5623dc0b384bb115222b436d86e50c6e4394430885b2466210489782ef0c2216a4a04818102fe1c44401870d0af615e2452c38d15350d060b382ed0682006449f8565114a0c74386493f86821c3400c816705da2e1449f8a0d82fa283249fc64f0dba26dc54b8a1d0d8e24fa5c2c6ab170a05f430388c0941b12ec53d87f90a9618445064b85941a169c5b88a1c868312ec355816705da1b6c5c2838d17ce1c2c5768a1f175605f4848843729aa0d0459d87fb0ff21ffc6098841229e182ca508b8697cf2e141c681670e162f2ea808aec970f4f6c5454b8582ce0bb41f0870b143d23de0be84bb0db655d4430885b11ee21023c1c22d0f06436a587d1b3215d2c16ad191e695b70e7c74c4a97a1b646e48574a7b901242ba530c39f29192836355934d118125269b690ae92830d241bc928d0d9d115e355851b09ae168424e84570c1a2d7249fc40d0cce42dcaa881f70be1206617688189277181c42649298d56304c9a88cfa9183213485748a58d5642bc429884d102e4d342d286050c164d0c5d248a1950a0d0452a488f966a21ae2d2929919f5213e133835c8fdb1b1c53d421b84363a34a6084bd2596524c313826d0d9a4e641a193268f872ee42908bac8f5b14845da47158ada53a231fc65b0ce1182631c8a528b5715ec386434b8dc245020b3c1670af60d2c8954389871e571a0b3c34b0dee059c386433d82aa1fb20edc1a51c0d059e1c781db02ce13e41a5833d07121aa435587c313e64f6c0be80f715810e261a5833d05fa0a041c790fb10da419c437880910e2205c32d82ed0db60e244a9894f13e605f41b286090c2609ac1348841098e1314974870f14190e261c790fb10da196c1a582ed09760f849a6953d114a22841c486130b5216ac3d6884f030205fc38a433d871e0bb419e86ad05da0e3c87d833d152e21ba19ecb1307c227220b3c1db071e0d2c1ab8167067a13e635395c6867b0d2c4aa8951177e18fc589833d0d521f0c9ed8ac101ee05e410d864d270e5304965862f04e617e219ec34b071e43ec437865b067a0d2c31f8b130dc227cc4a88955071e43ec437880910e2209439c82ed0db6436c95a80f717a205e40d0819f033616bc0f3938722222e2c31c84f9176a132c3638adb2a5e1f0a27cc86b282e071ca3c8c231af2356c27c884090d7202462a8e27248a21042768cfb179918fe1a589f3071e43ec437865b05da1ab41bb92b5067b0cf456041db871e43ec436865b06960bb41ab863f0d56059c1f08499269a229445089a50c2616a42d581e7109e06040bf870f0ec2076c65083ab0736230464b463f871e43ec43690670c7e1a9c977927a8c7f298466a89f28a87169431f8542867b1e5c1c782ed03ce0e6c435833c9117511c1aa47c3979a27bc3dac37f17cd150e36d866304ce20aa251c20f25950d2e494838f05da1c2c89b865b21f621c443688172226419c25187c3111a22444f68571127626f435e834b063a15943da8331133618ec2a18545086a19c4339849d05ae44cc4d545438cfa150c36d82650c7620aa1a5c9ed111e222c1c789ef20d2113c1a5493b871e43ec43787f3901232923e1c38f21f621b483382ed02fa1f0c66a80f706be0d9455d8a5b06ee) (ReplayFast.packedGroup 6 0x549c5544be7805200b40ca4bcb81ba111c844840721151fc6829928322f908fe11f87f097571a8c092854f032904d60b58134975314142494b9d8ade147c426885522261f8438e924702f6065c2c34b858afa3fb226ad06b0706081426a886096eb09dc89f4b718cb21752587d1670ce12836197921e92fb4bfc4b9d16d23cd25260be843729e215242c081ac927f1a7cab449338d6255d2494c1a3293523fe32594dc828b01b40a248f783364702195c6e10655230e2d694ec9183190492948ad83ea431a454d0a9010e013424948a18d5246d2447c6ad23d50c7e359831e8e230d44388485d85b632a2417c07d0c01200e1bb837b14711fee8b088188e23095c190418186ea2a2a0bfc17f0e12060400c46078d7e0cc20c0c94903010d060fb823a83030d0425c8181097605fc3838bdd0ff612dc00c90c10ada11044ff86df05da156c0bc860717d216b43258adb17da2a5c56690af0cda42b4426863114da419c130837b06c5181e0bc8341097206043fd80190a4a14d40bf86ab0b6a18d467d935d109a136c833882d159a0e7474c8bed0bee16a4741904b0b023e747b343418d560bb430387fb00320d043028b0f21c90d0635586db10820d02303c17f1006169c30387fb00321494383839f1d322cdc3888a1a8c0f200c2d3817f03021aac3fd80190a6a149469287070ace15b422086070d7e192c69590af109a1f8426f83cb073e34141c68e99276e2ba42128b8690071aac17686db107e21343fd90af00311fee384817e8fd303bca75460782fe2b6c8c645f58ada430210dc56f02fa491a0bfc17f0e1a086c25c818102ce05fc00c852514021c44590878f0bea2e64a908beb096e1e5432485ad17321b843d0860710322b3c956914102f2098440a4607901a1f3c3d082ed06f623fc537838d27b62b3a2fac70d0aaf15841f0c64f25b1086e10d85f486832184873421b82fe006429281810a6a059c302860b1a4a1c343798cf507c20d0453d88352686279c1bd8a5504361c44583421b8d56086ca688e8c868305fc00c8525030214d469283e10aca1c3467a86f3182e168c2d386130b4a155c0b382ed0db62e9450c8c11093e0dec68e88a1088e199c45f863115ce4ac41c68c35068256f40d3957687c306040bf8535003214943868d2519ea1bc437986110aae059c2b083e114f6514c3fc882f12ee282c388837b16560cc453b43e182fe006429281810a6a1c3469285610c2216942ab816707c22ff4889882e8beb155c17686db2b5d0f8629286ab109a1b3c1a487e902ce0bb436d888f0d7a550c4358a1917fa15bcab883e08aaf05fc00c8525030214d40b382ed14021c44590870d0db61aac292886b17d6192453d92d90f9e20345068bdf0ac22e6431c84e50c22477467a44e58d5620fc460417f83021aac0b382ed02fe139425b867d097228043858bf121ce185c1bf886110b62fac40485f5210e2c8440c8acf03ce0e6c86a88f714de09945ba836289cb1aac27290e710c2202482986db05da1aac0b384e521ce2184420861310b6421c0c08a0106fe205440c817910ae2b3a272c4e502fe06040b386070a3e155c3fd85a70abe30545d585930b1e3474223866727561244a3c9493186a115468747fb8b4e16940bf816725ee34943858599143e2eac6098c150e222ceca52866727562a2c7e9897c8aaf1b6c1768167030256bc30344e582fe1aac220855d09ca574c0c086ab02ce0bb436d8a012aea0dfc430885b1082421c309881502f2155a272c17f0aba06040b387fb0a3e200c2d28d250e1616644c88993143e304c86a93870e22192c34586a109a62cec803885d20de084ca5384e490071fec35582ed0db654aa3fdc18102ce181e3858bf084571974491417f8c0e1aac0b3818102fe2f7c1158a0a82ff1aacae9817e8c0f059c0c0878f0d560bb436d88030e16300c5f88a1f1756147c0be909129aa10dc494860716761fec3fc87ff109a21048a788f70c165284545480382ce0bb43858c03143e0f841c68bca8f1f12ec25c8bde8f1705e442b4781961e479a0c0ca61030117be32494528bd31c2400c44d9842a0a8a205d1491029060620581810e1912f633395d083030604a7c84d90bde17a431c818125a2059c456840b0f161c440c086ab05da41740bc87810f1e2cec36584bd109a2a2c83391ec89b3146c2f785e90c720604968840b115a132c355816705da41749bc81790f021e2c3c784d91516319425e8aed16760e341a4914a89b30bb436d8265015e0d8c3d087a5243e1d7c26c81ae8f1f1aac17695752bce471a3c5c37b06ee0dfc54584bd16751e061768c1506fe55d48e3885b071a421c575881518ca099454445398e1e14e22f7c18125a2102c45686ab02ce0bb42f7851b127e304c9b395748bdf17a431c8181081622b435581670bde304c1bf957510c2132c0b382ed20ba4de40bc8c110ab2471a2f7c6390302132c0b382ed0c2e536c40987bf20ba4de4843883502f2305441686592bc62bb22f4c18125a2102c45686ab02ce0bb45d58933126255d430b8861174a1e4c404878b160e23dc4548a5517521564931440b830222b40b3870b0032149438891770bd20e342058b07153618e424f85a916e22ce2205c5e90716060445681670e16006429291770d7a1e0431c849f2a4216a45c28649081617bc1bd80af0f1e)))) (q (q (ReplayFast.packedGroup 6 0x218c40b95e28bb34a2488e83f110de143c40491d0835707540d544e7848e4bfa088d10f097a2e7c088443b965a2132088c4e70d7a1a3421d86bd09ce253c4a98111089e12f43528bbf221e18d432d8d05186a21c443681610e72205c88990bf0b7a19c4339841b048e03cc39187b707ae131421c854489cf12f449784e7022212f435f86bd0d161a1486a910f1a0a21c428d851f0e722f7485f923b0a2613742fb94171d11139e35286bd097a0444227892f0af612ec3aa88130fbe20c442584e720a61b2c2938529221e18d432d86710ce621c42de824501e6209425387d70e4e17644c5923b12c924be0f78d048eab44bc8ec454382ce2d5221dcd1d1ab50f363458d2482231bdc35e81110e1907be2928018822312f435e86a50af6150c88786350cb6341461a887110da058439c8817222642fc2de86710ce600ec123906917165654a6d83cd09ae07bc4978b9b0a8a151c3aa843b02221c3a5c5c65b0c6a205c338867301e61ce485f841b00762e2c4a98bbf0e5210dc8e14543a0d21a3468e84bd0d7a443c31a865b10e21ce440b90bf0ce212748528b8b16ae11442a194e51581429625e90690d1a34742a086bd0d4a059c8525069a0d212f2852cb6d221e3414438851f0e722d8c85292d11691426e566923b15d142462038490a0e31a2c342850ea0d32e7c88750078ca611e26adc16716ad343e91589ae9a0b443c9418cfa9847099440a4b6785aa0b3a5a2c2db05412b8e5cf90f8957b06f424942bd85ae0af24c1c10d02ae42f2470c409273112f64c184bd0d7e261c5e788e11a0a2af2569c6a52b8d261e3428c2291c312f435f868511c247ec5e748e182ce48ac5a944bd93061afc3468ae3130e238400c86e70c6e4c5c42d905115f22b4c5b39547097a343a569c6bf1306261c4708019200e1b9c56990070d7e1a340bf8d1d154d23866ad885b20a2261c87d8b450d7e401c46f88e11ab6216c897898715c61a34342838b02fe2a9c1b5939b06da189c13e8179270a061c569952d10722b22803cd5b10b6414437e89869d071a9434595809ab7260c35290e6968b48ac1cd8ae3130e260c35f868b0c6e196c6ad885b20a2079c7418b6722fa343c91d9341168a3f060bc8ba09d0753942c990c096cf05fc5b34d5b93061a948724d2b884a095c300498795c62b6c4c34d25a4ae4de425fc4bf0fd9343e0bf8b5e97f318dc98b49878d7e305c1cb8986974351dc86e91be930f1afc60b92230d7e305c57186bf130e261434686852456432c9cd836d04fa4e640c3920296f3198c1c8886912652b8e5d08ae313061afc5fc8d0f16f1176602580490bb1343e5fc8ba115c61afc1168c170bae441c37e4bf995c61afc6878d2526ca1ee45fc4d259a1e2e8435f868d17fa34761cb936e9a1f2e8435f8d0f1822260c57186a50d1a0e5c1b6817923e608b441085d69a1f260c5718d058d4a3356873885b19a3414437e4c138c6e2dfc88f82af2551303e203851896f330445bc8663072243e44368719126628525fdd1b3237d2b8e35f8bfb00322b8c607870915cd303e57186bf18262e865fd85e895c72b8c6078ba113052d9e9158b6895c7260c35f8ae319a20e2c5b34cd18d4a18dc88f4b678d7e260c5fd801915c6197c3528b66995346ec4244c13a456305a607c17f2456145a5fdc6a5130614945e6c63726f52dfe31b85d716f7474c87249838d7e1af45bd8c13179a260c00c868516fe3a643818c0f0cda2a5c5724b7f874a32a25bdc6bd0d7e2dec5728663179a260c00c8b7f0df62fa653d886e96ff15cc2b88be917f6111c8928ca896f71afc35e8bcd02fe48ac5bd49838d7e1af45e68ca90d7a1afc5bf8c13130626043468685072e44b486591e5270a0db49cd8ae50c4e09f45418bfb02f2061c33183930f662fa4a968103181d1ece2ba87b310712dfe35e86bf0dee2dfa654c17f16f52d160bf8b44986b4a848874c1782fe2df25d0c6370d4a43948e986590baa0fc42eb86bf0c6e169c36a86a50d1a1a2c34290e510c6218442d873910121b3482986cb0a3605fc116832f0f621cac25d850f17b22b24aa38b5e970305fc4e94b7f8e12304a5b9d10f16d7127c8414b618cd612425a3c42f290d181e2238b868a2f181c28b8ba08f97191c05787ca95f315cc88745178a2e2d845aa851d0c0e1c1c5c085730f2a21bc88746078c0e2dfa554c0dd2266422c257840e8c0f2d5428b95d516c1145e5308b81186a2dac223851722ee132c8a8860715522dcc5a38c170dfa246643888172689245e1e484272629181e337839b22662e1c21092eb01a612d228bc917123230d45b5905d2786111c8368b5516fe145c2b68a611702181c5549133148f2f2c23589d984ea0d2a303c9d9122e246437e886d0e32479c932921516f2291c3038af8986b2d5461a851716aa1c2c61acb7314c22e0461a86e78ae21b9a61acc3516fd20fe17486b9107d32862b8910a8a2f145c5bf4c978ae241c262ac173010e108c2168492986b30d48878571174130d643787950a4a2e863858b728a2f18dc28b838b14c22e045bf8c1724fe1a9c5bf451796fe30d455486a716aa079c872885b225e245c48c8ba116d6037482e8447179619bca72908b039a09d428b84210962051c84d8d42974354045d04c3596fe29845c086fd0d4e4722611c39f2461305e32d865d1702) (ReplayFast.packedGroup 6 0x4792264c0970065131e34083910f4e4212134c2690dd1130e0e4809d039912f60888041007e0c9a250c4ad27b9114608882f12ab64dfa1e8c11106461cec19443bd842609ae6ae85f11a5617aa134d14906c501663a4871300b204ba11fc567209108ae0bf8a3e841305fc5514207848a0b643c4876f0e4e002c10341ed809208fa099d43f0e05044e8a491828223261c115811113ea04cc5c686bd17aa12f4089837f070e2d64531865304e247940f688350f7e4bfc0ff90fc83db08ac08889f50d7a2f54089837f16b20e1c531922b158619741388133171a194c25e863d0ce60b5415181ff12f9044e115811102262f0425e86bd17aa460c431873925fe07fc31e86a50b76216c84388611012205c4fa8133171a1b544ad89570b4a1a2436684e704122d649158ac3035e19740f68a632ace19ca104c8090d9a0d340be82ed06c62104307826b04d2131c1de8538822712f408886bd04562f548c188630e724bfc0ff863d0d4a16ec42d908710c2202440b8133171a1b542d282fd0d161a242a084410d9a1b2c273841b03da2b0c9158b5905da21041de90d507ae2f243de87bb21261dcc2648837022620520f6c1af0cba2064531867316b242e416a85c4835f1974ad0413382221af41158bd5097a18f48f388630fa2205c09984a10cee03ac5874133897a044435e822b17aa479c431873910c22024352863d102e07b432c8bd31d062edc36684e70a4619742dd83d119a61f444ad89570e4a1e340998677161e0a1c16c4133897a044435e822b17aa18f435291e710c61ce42dd83d112b6218440481ed0cb22f4c7418bb70d9a139c4ab85230e461d1c32e8ac308aa12f408886bd04562f548f3886110121a9429188650ebe1b5417e868b24562d6417695a92522130c956813313ea05e41bf81ae83db044411584bd0d7a2f5431e88170d4a1ce42dd83d119a6209436a895b12ae169417e86730ce203cc1228451105607b43b5876d0f821c8c2918bb704123a0c2ea8bd28a47148c365494181e648420f6c245050607b4103443b8c7a25cc2dd422b92a612f421d84bd12a655b435284bd12a618f43df85bd03fe08ac34586850d961b3428d8343158d08ae25e89530c7a08ac3ecc941003108ae088896312a61f64352922b072e079c1158ace92a7044435e87d7097a1af4088863512c62fc44a9883512c9254e25e86350d4a1a343df88090b7a07fc67d86cd03de0d0c1cb895306424b0c1b64963822212f435e905310a6205c31a896302fe2e0c4b2c96524562bb24b2c65d0ce60e5c16b91e51515258e25e843b20a5254e34586850a66051c289492382fe145a3ecc17f16c91f5e0bf8b828cab0ec41904617a3661bb22ecc667081a1fb40de849a897f534c6cd43cd82ce145a088c1670caa12f4352811123ce216c82888611012185a088c3cd088e1a3468e8655022212f435e86a50d1618d432d87d716c612fc28b85d907261564555883521c51f5e28f85732a42006486a8b48897f495c9bc94f9097d1766352868b0d0a17623c0c8091d050f360b383cc8cbf4adc67d43cd8d7a0f343c0865f16da48ac56b465f8f020f3432a81110d7a15c42ba80190fb2197c3eb922b21362aca3ebc9230caa197c1e687810fb212ec25e86bd0fae48ac5744923879a1e043ec81110aea1af4491465f879a1e043ec81110aea1af432f8923a4562b3232fc65f097a19542d286a50d9632a4426884b269a414419c911c8cbf197c25e86550b4a1a9434586850a36143c1f885d51042208c412934d10de214c94b911c8fb319540888571003215d425d84bd0d7a1a94345868515562d8ca808b490fae145ca6d917b1026146c3ec8c0b0a1d1f5e352868b26f2146c8bd47818caa12f435287811012479c42d90510c2f43ec94b86168f0355b425e46bfa9b645b48df43cd8cc6044425e86bd079a1e041c586bf0aea2b8c5b1866321f221c443788251012436c74185168d7f1afc5b647818fae0f3432a8111097a1af400c85710f022db23ebc1e7097a1a943c182d5076e0d0c4a9478387264b5a1e6c655097a0f3428f892319f50f361cb868d27364794865836d030e062c31383cd02f2079c9f987830fae39241db83430d4a254e1c992e89247334442547d78d161a14a0b81370a66144a3c1c655097a1af435287830fae248c3dc8bec8faf0ab432a86bd0d4a1a149cc87d7124747cc43686fc8faf258c90147838cc62f744fb8a650c7a0e4c1c3879c879b195408884bd0d7a00640f785670ae21e0c1e68535072640ba3c1c2ad04761e045ff86878726448a32ac111097a1af434586550af615c42b98687177e2eb46928bbd02ce2d3c9158b0515711a1e08886550ae615ec34681670f06347435e868b0d12241c54f89050d0e2d323c1c68d0d7a059c3c18d1d16ad1a1e2fa92ad29ca291c86046558caa1e0c34346558d0e19543528abb02ce2a7c0f383970cb6248a3c1c4bd0d7f2e7c37e46878caa1af4346816716ae1a1c68e8bbe8d0f1af40b38b5715820e4c331895512a2044434686850aea2ed41cb836d21964e6c0c3818b04c2189ca96803317a2101c3c180c70119195635e86552456356a32ac6552456253a32ac7d715a60e2c35f86bd0d121a1c91595010cde079c42b8c6501ba073432a811d2b691f5e3eb8ad2929f059c5a847d782221be425e863d23ce)) (q (ReplayFast.packedGroup 6 0x75c54d4c458c4218ac2d7909f28520b2a5f0ccc1011e0e2c8c682b3188a06dc1db411383fe213c04785ad0b5e44fc089838d1706145c5be86af257d24fe2d7940d231a023c2d785b3127e08ec5f0493f811e0e2c8c686210c561a7c2d78689127e0b2c84f8322927f023c1c5918d05b624fa62cc67321fe1baa624ccef279e0cd48c440c9949616b45be918d0b66088c0648afc927f1884315869f0d1224fc191913f0595213e058808f231a16b42d7884f0bee24fc5f0d41919dd213e2d980b10b5a088c047918d0b5e17dc6778333199a44ac3b7c5af0b66093411b46ef8dde01443b746618cc232723b7c6210c560e848ac86ef8d3e45aa1a3c03f0b6616c404e811700650afe13286ee83af2b9c1028a2882c716bc2d98251046d023e047876f19e2463467282bf0c561a7c0b1910303ae46048b041d7a31a075c34f912d1535075e34f862b2206339415f84bd22c1058e8c68ce5057e1a44310869d0c561a7c2d78689068e31e40b184bd06460c9484f8115037e06e40e19105191a25cc64f8c49109e02240ae80e3059a032c5568ad922ca05f43b081d682c7058c1cd8a9a909f1a7c2d685b30d1212f419183251fb6438a1a3d18d19ca16bc2d98337198a08dc1288cfe82c716bc2d98163198a0e6c11d4163a31a33941a382fd0b5a16cc19b8c7917c2213c0408163044231625f0c2fd231a339408a8c5927b233fa427c1bf0372070c6468c9f1892038ca1e91650ec2075c09c8c52857f013c02882be8edf1dbc047869f109e2f848968cc716762bf41bf89ca998f331c1c283771705331e50f837913b92f865768a9b070a26da582c69f030244b451489af07022a6a0c0d1371706060459d484fa31a16b42d785b30162088c2fb8d0d075644aa3b7c08f231a1a7c34483230ede16bc344918d0d3e0c8c84f884f227e2c145f0837b11ee28a25f0d18d0d3e12f43158be1155a45848814be18d12463434f8323227e16bc84f88f6960b213c344918d0d3e0c8c89f85af213e26dc47bc6210c562f82427c5af0d12463434f8323213e07fc310862b01620854089925522062f845768aad06fe26da089c0b10b5a16bc16a82db15ce2bb431e8cd702251dbe2d7909f0c4218ac2d685b300de0134474821f05b60b32330d3d11929044ea3192fe8193081465b408f811e16bc2d982ad047616b40648113045a331c1cb8b7d160a2e0a089c08f0b5e145c1cb8112857f31e419b8cc4822716bc2d68c110c561a7c2d990cb23e22ce454482230edd03262d785b3055a08ec2d680b10bee3334686822d075656ac544408fa31a1a7c2d685af0d12023c08980b1151245042fb832305ae44fc670408f84ce0bb42d785b3055a08ec8c68661045a436c6618cc71042209c1d583ad20ce1c7c6608c95198a0d9415f80ef11ee023c064876082270bb42d785ad182230548da8113109d45062d685af18222a248a08b38a36b16bc1bf8a1ca3670e348c9c517045a2ab28c6c69f0c560ea41b58621076245b416583b3281e16bc6668cff19c232cc6869163055e2ab447383590676324c643811d220a025ca1689b6a297452c4d347d78fae2f528c4c71b190d45ee2d685b127a545b62d785b3274d45ae8b092a6a2cf51c409b5163931e08b44745161830e062c8824c5d98ba3372452c8a515f945565c6817f169545468a58a8b134e45361bf8a4aa297452c5c1838713b9452e1be837b143d4506460958f252917f612d85fca27f16b42d990e0a26f45ac1c1837d15f9185e30b86cca257186c31582a319c21a2434f832319de32fc67f8305050a28e2892c46907d1335e32e865915d5317662e84dd19ad448e03f807d0bf5442e24f8a7ea20f196435792a8a1fb15bc5fe50e3822a4662870c253043d437608e94329f1b0c1c1848f8ca18f541c455428d84c60a3285ec1112ab6490a856c0191791429621691548bbf18642ef509b8032250a842c383070e21fa00bc42b002d41a62b886ab03de1d549be505f83ca5382779c4c123d13b4e32186a7233a45ba741c61929011b0e361891300a601347414e8b8d4e2f32741c5990925392626593809ab719ac21e849a8d8715ec03680710a7d199633286c329ed3496211842d092132ee8998ac7170d155697b90890aa9302e0209474980b3a2c76981b91de52fc61788d1c977b193410892ca976b013c0298518973f505ca258510854b0b6c15244758ca64ce202dcfd300b504ce0c784750d2a1a84099475b80a61d6a5cdc90f076d2e2eaa1868d06d52d5632886f4965b40446d481a91cd9176626584470bb11cce174921e87eb01a439387c90e7a1ccc1fa43bd841e0ef24abc66312ad0d1636c84bb0d720d12571c1a31b31245e21e950289a313442048916907718e432e82d71076527a569c12d2b0d2b1e210840e948f0bac35986ee931704443708629089a54424b9c6e12a2a156a4b2c44901b2126a2fec5af0b5a17f24b1c7391181255e3ce90f90cf64aca4a9c38f21f5183e136860e906f04442468233049e0c8a3ded30706da0dbc346869505f2187c313827d266a4e641df80328f1b0bdc13d83728ee7087c191476f840a32ea3b5d051225e13042ba8c0522f91d2622583c88e7713042ba905e8e4b05e48464713872e0eda35ec13b27da49d2307c66d229914e6138839706d5148ea4b82f1248a52648d344e7872e) (q (ReplayFast.packedGroup 6 0x3c42d685af0b6600f47ed805f1a2232f40268095109e33cc6658d2300ba024c6478091022a070c6348d03061621641998ceb232e3482049c5b30b5a3f6c65e93bd18d21ebc14080aa812303c402f808b1a463444026803d012a441406f869d0d3e049c12d803d0d221a742d785b119e252bc854816f0a250176078805f0b66022c2d68fdb197a34444278ccb009a00f404a9105021201743b8874b012231fc19d83371a060e9c675409199e600f4264811518a631a4185812e80c30174030816280bf038c045805f069e314202fc05f079e0134264803d012a441408480c91905017e0f0804d007a025488281090116213c1a785b30b5a3f6c02b805d00c2017c007803b0d2218842d184891a6a346c6438ccd192632fc60c83b9022a070c0f58c6f0e0634340cb808f0df20fb409787450e961f043ae870f0ee20fcc04980912142512427b8575105616e40c1835b0e590fb663785b30b5a3f6c65f830b19fd0d3e21785fc83c30254026803d220a042409880c882c70d3c0a040c9827e0174030800f091230ec68b814107720d3a045c0ef01e203248718cdb012a04c466f4069882a44e2007c1631d76058c2d685b12962003a031c5ad0b664fe47ed8c66801f0fb4007806300be08f42f18163196e45ec04585ad0b664ffc637806927d2087c17e828119fe069439781e1187d1cbe2f1800f00d216b42d98fdb22da4fe21f6c00f0bc65014034d16d18cd003e6968163196e45ec0458c7901161f6c2f18163196e45ec9fe872f196a057c2d685b1110600dc391806922be1d1c3e483ed02c632dc8bd872f0116160c689844f08e630cc0d180b3001e004c869851d07e5220e04587db0b06178c0b18cb722f64ff43978cb502be0d0c2d685b127f64f140b683ed222a30b4619844f0e46457c69747db82c616b42d88ce5196e058c8bd93fd0bc61cbc65a808b02be0d0c0b1917b008616b42d8888307da01c40418473280e30b4391806922be1f6c2538d13186634bc88a8c8f034602cc0a19097189a13d486e8c7e9a5f0664a474c2d806e00e401a8c2d183932d68b68cc88f53065c3d44c7981be3444a0380952951178e0b18cb70b5a16c463c85e3278a30fa3d4c10d0f5131e611e85af0b6633bc12182371999178e65a808b1a5e058c65b917b27fa31e404580e9006a058c2d68ebd0bc6346a63cc08b02c6068c0cc8c6f18f2324a88acc692586323a65ac08b02c632dc8bd93fe8e5f32d40b140b78e5e02da87fc245049232fca028cee985b309ca028c2c822b013c08a4cb7996e34ca2e1c5c305b1438e07780e9185132060af8151190133260258049199134be0af8ced82ba33b2688c0f1285533c631086290921022e65b808b1a651dce0b389d0811733c40458cb702c60ecc1da8689008618ac34f85ad0c3616cc2d88d11278a220c9f782a7010a1dca688c69f0d120c9468a94311a2231ba68ac62b0b5a186c2d9822319860a9a688ccff19c218ac30d82a3197e3f4c1428c3f03522652045ccb70116314219ec10f067932de65b816299e3058c2d885ad296232ca672c44f07d9335e651884f192a0cec6384cc38b6616c4026809500661a7434f81b70366049a660c167137132160b388888b6f105c2db43f986fa1ba2045c08b02c60fe46424cb58b5a3af2642c0c70c5218846428495084e220a642c62b0c52029c02186910b5e16cc02990571d7640321fcc0c702c6188431484970b5a16c421391248117031c0b186210c5232d4660808b012e0fe424b4c6d875a1c0a61dcd2f1a2e13ec641408b818e058c31086290b5e32140d8849b20ae13ac6368c3b1906210c04580e10eae1cfc8b84c85818e058c310862922f6125a21dc6af087531f66428cc309e213cc63e4cc39a2a13ec6404cc1818e058c31086291982125a264c04f023a1322660d17b195932de2d685b1296132d60b18c79822e31e2646c621092d31e64418083026d31de026922e98d705bc62dc42d0a79045608a9104989311b43a74c4581fa02f4013930497c31a2437a4347809a0d1a563c5af0b622b1a582c46d0ac9263608a803f009e44143108629012a125a49fc6210c5616bc2d981b503660b3c11d44c98b6616c401e84c8909f0934160911483af1a7c34483252851060620885fd18d5058ea078d1082270b4c3b782ce8193038c0778c46811f16bc2d981d70302023c0648cc5046e058c03b86ef188903260eb82ad022624fc4278b04811f06040eb8113127e023c1c5918d0c4218ac34f822706760ccc16980c918ee06f41b94181822624fc427808f231a0d5c0c0898d066633924c6c93f109e044c1ab918d011e0604662876f0c42075c315838b059e0e2c1db8ce5036e0cd463c41d78b6624fc2d681130446023c2d7823b131a32d45f08357071a075c452498d8b6624fc2d681130446023c8c68333196e32342d79163011e0e2c315869f236608b41b9898d22c12f862d785b3047624fc2d681130446023c1c5918d0c561a7c6618cb5066a31cc0278be106e61c6c8b08c5b061224025f0c8a5189208145254113927e023c1c5918d0d3e16bc2d991f118ca08ec4528cc1155a464c661833518e62f840898cb5060a3312660c08f18ca0e3449f838b0d3e47c4452884f15da0de42d68c4923061fce3f9886098932df41c68ae6988b023c1c5893f188a46346248afc991b) (ReplayFast.packedGroup 6 0x1c2c25d85e3a0d2426a12dd22b07e507ae00e86f70bc6096c2f488ed17c61c2c0f545e98d5200743208057007e00f4020807700f20c8430083430cb64cac9678285050e369212dc01d0bc6096c385892f0039096e354803f0082249c47781110aae0c842b1825b068630d22f1c03f008217a4ad2812d0bc517a6446870b040a0bf403a807706aa01d401f804100f214fc0f78e371f160c1c7c045d982ce22121eac5d90bde01542f483d500ea00fc020804300ee185c0bf88b524560d5445983491ca23df41858fea8c2f17a41ea8057003a00f4021807700f2180432d94671b5e0a2480b45ef8bb217a402b807500ee0fcc915805506aa23e44628349113600fc01e80af025a352a2f4c01d02ce241491588ef0bc7015c4a38059259222e22ecc9510d56007422786d700ea00fc01e804300ee13d491588fd06aa0ee42f185d91b2a352c61584db09ba57322f1c07500f214fc2b695608bb3254427a922b077201dc03a835511fa00fc02185e30bb200fc0218fff08aa166480145e392a213d491583b900ee01d41aa88fd0bc6115401f91730b26394a2f1c03f008617668b98e508b7316e400e459b8b3639622e1c5d920b916e60b3922b1235168e00e911d107a21241c5859f87e2089c27d459d8ae2443a2cdc6a706160c2430b44d585d20d2426a43a3840a4b1a1adc2891eed00761d1801d06b514ee6a68e1b0332382a29bc15d1ca913ee06e808d1a8511e636292a4803b0e8c00e85e90746007423c886117f21c1c27ac17f123511e653d801c87e705fc1d3c91500ae246a00ec07500f2241438487070a7e250c4a883f310c2216c843890512a20bb423c86a700ea007402c88b904ca0d74a93814b126a14841d383351d8111e601e804106fa2d1445c43f38c6e4c9444643a790121b3c290952712690e8e1d183a687db18f432288c487730d2447e43a792b201d401f807700f248ac1aa890106920e9c4b4853b0a3e431c72a43a792b248ac480834900ee01d41aa839504ee0ee41d3803f007a22ac8638d4b06de39340d881a71c310ee69158959007e431c72b43a780ea01e489686950d42144c2c7853e86b725640bf8920857f191415f42d18d524d6a12dc93d0ae2250a0f5c90111ea15c447941e18082010c32585ff0b99060e5fd905282c707bc5e6405985b6172a02bc6bb0bdd015613686511a51002e2e181de80130154006800b0012001c02b830b035201649af412f830e0be4953411b85620b6208ad0d9249a08ca087c081010a04f409b81110235042e4378809215e273a048c98713ba04444dc86a5021e261c4ee865b0122275408589d10d4a15c44e9906d0de2276c31b8bcd21ca15f48ce410f869230d2085c09113aa14844c389dd01222754352936915f1024e1848e668123024438489dc8123273c36b86a50126274404889d70d76276c08589d3097618dc08790e50a2e1e04430410f8b4e04444dc86a50c6e0b44872410b8122275c35d89db0126274435292d129f2273428b864322de579c88f4093812602444eb4093822226e4352868b0d76276ca7389d321aa27348b7886110120d24a224091822216d438586c081171c2c4ed405f80ba022c638805f18fe03cc1da8c7480bf024402e808b18e2017c348869d0d3e1a2404983cf08da49c405889730ad1032630d8be08127022c641409180ba022c638805f001e0f2c314861b0b3e31fc0738c4128f2165c23c408b811602442cf805f0122042c3a7846d1fa6024c064410b821e0244085834f1a65042e045810f0216024402f80df0192186c31582a3007a1a7c3448115064a345208ad47902d612a4284410f8162024402f869d079e11b4956856882170ecc04540c999be039462740918122024e1da808a81230244045805f007a330c04940ada33e1242048c05f01160244056811701be009c05e80b10c3618a400783cb017e11e42cb86910d3a1a7c34489730acd02b60b5869f0b5a16cc34480610272024c7ed83228123022c02f809100c20ebc049d421188e039c66d4091a80a022c02f80df0c56009c1d78850811701740458091194e039c0798c431932070466b409180be022c02e83cf1959022e02f805d011602440308c4301ca024a048c08b00ba017c01381311959022e02e805f0d3a1a7c2d685b3194e039c0798c431932213c0308fdb024e022c02e884f192a1a7c344832306760e9c651408ba79a1982030c03d0b6616c463b405f80be03ac030809127be2b1c0648cd918ea03ac66e84f5001e0ee40708c47015a0d1c0458c8a815b03ac00783cb18ba27a40569458819302441a7805d28450246048805e80c3017c030809181da017465380eb076a336a030c0c900be03ac0708c47091202440b9842d00c21a4434e85190a6d03261da809180be03ac02e8c9900ba0242030c05f00ba0184064859b0b1a32b2064c0ed00ba167465340618d221a74289805f00c203ac02e859f01273264048c34f19650186678805f01da017456381e7194d017e02f8c3100ba30940308c1b01ca0242030c05d184a1224049405f983e017c60e810b187a13ec00783b900c1017e60f805f09f630f2049cc3301e602461da8c2880bf017c61980f3185201741da8c2480bf024460d80e500be30a2048c00f0772307c1a38c210117043c030405d81d2022c02e940700bf0d3c61f405d8116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c8440c459b86e6044402c83f289f7377c1588f2687e7015c00e88e307e60b5427d43f380ee01e43008057003a238c32e81e113220dcc00f807709aa246c1198267071a52e48c28988877300f402083b105410e26317847c86e70ee40f0801d11ce0dcc490826700ae26441c483790c6e0e34523437383c20ee402b89910c6e0e24359801d11ce19741f9837312f6166c46585d9126245bc24f83ba8b37015c0f089910c6e0074473865d220241aa1f9c1e1003a239c16a82d70b96232a1b9c05703c20ee44c8801d11ce0e2403a8073007a010c03b807906e624c4255843d0bb211f4465864b0706098c83592af22ad0dce0f083b9003a239c32e838900ea01cc03b807907e6078402b89910c6e1b5400e88e70cba0e24039803d008601dc17288cb0706098c8358ccf1fa236241b9886287e709c4694864d269e455a1dcc38900ea01dc03c83b9074a04cc1aa8e990bfe015c01f80410e12159c8048f9906123a1a1dcc38900ea00fc020804300ee01e41aa83b9073e48c474c86850bfe173c1f983490c6e1ab42cd932a8bc718dc1c688448773015c00e88e307120e7c74c83b913120e9e356949487130784480870911ea0074467839f1d3223ec54b88ee80af1c1c02b4303803a099c13288b0812704b42928e7e80af015c0f089850d5218d400e88e70cba01dc03c8601007e0c0c48083891196172c16a83b10ce620d43df85bd01263fd41858e5887130074039804100ee0a0416b820505ca3de2181c05703c226143548635003a239c32e803f00820e2419088cb06860b5c96741e18bde178c02b8303003a01d4039803d008201dc1aa81e105ca0e9c46288f905ae0d247e48f710516361a1d3c3030d520e9c16b92bb11650e9e3c1830283c3059c18183930bc6078432885cb1a520b5413892d7074d17be1c484d5060607841c98167116a567c1d345e383c20c0c01f80410bc60ec419088fd0bd31ab495d45e383c20c0c2f184fb85ae13ea2f1c3030bc6334441845e38bc60c0c33186728bc7078431d84fb8b96232227ac30b0612364a26dc2eb25690c662a8819486070c641814389807e010432a85ca8633044400e803f008241dc0b388d08607007446a801d119e00740f088e300ae237c31a865b0d6e00fc01e804100ee01e418c88b105420b543008303259e024e1828092863300740f088e300ae237c1028303803a0784471805711be18d435b85a50dae00fc020804300ee01e4300932b0b7a38ec7c9881309b60c0a12dc37909f5078612d81e1063200742e6838911a10c6635286b10d5e01644a3425b83c2176400e84d504b613d44678383063113d60f085d909aa096c31b865b0bc623bc1c984f48bc707842ec84d504b60b5c32d86b12551096e31b865b003a22c445c88b307261ac412d879c863300742f188d5117223bc35983188bc7007403a807300ee01e435886eb10c2216c3c990510bc60c64467889510f50c6632d83188bc7007437e88b08bb300f40208271272507860f085cd872613e20f0c1e109aa007446788d311aa168e3f991be83c300742d188d311aa23440f091be8b47168c48286b119a9168e31b839109f60dfc4bc888c89f70e44133895689eb1accae444d5807e010425ec11120ed114e88783d58f0e439a1b9c45310550a9640b863e80b30104021864b0ba1015632d8672803b007402a86a700b20a941b98167120a48ac26a88ee86e7016402a807500e601dc03c8373210a0dcc915805500b20e1c2ec801c86e7007436b8055054a460c43188610e720dcc3d88055003a1a9c196927a86e70a9402a918310c2202435386cc867f0444aad42a580b2007402a86a70dae01d4021807707aa218440484bd06aa0a944a388f906920e0c27d86ce854b00740b384bd07aa216c828886110121e5c152801d00aa1a9c020804309ea173c2e686850d161a3430c861f0c960cfc2d188eb11da0e541b981791742551c47945a387aa218440480550d4e168c2dcc3490d9d168e02a8059070601dc03a84bd06aa0f54430801d0d4e1b5c02184fb8f260d241749353061e1374674433f929623bc2f5834905d2443c11386cf067e146c09f84f30a2624d227ac4bd07aa218440480550d4e1b2c27a851f194a23ba27ac3d510c2202402a86a70d9a0d241ea886110120154353801d0d96146c25e8863102e0a9402c8645003e23ec47588f10cd209dc1ca865b0ce64c3416a90c3059e432428881bd254d12f61ea88611012015400e86a70082010c03b8079022248ac1f985cf0bfe1b3436583430a3612f43508167120a147c9bc890887e7251c0bf891487ab015402c864524510a9602a80590c8a1a9c8e4805500b2191435390e510c620942d141eb87e213ea02cc1eb00b222e20f5c05503d648ac02c88b310ee485443087931129096e1c2887683d7007402c82a483c3216c828895280ab07ac02b81e107aa007436b8055117222dc46286ab04b622f425d83f311660444aad856305ce07bc43543f380aa22e412d88bd0976007438583490bc50a960b388b483d707841ea803d008224b4464826d0ca60a920f0c1eb0b7223f41ea892d12a20fcc48d86e304ee01dc03c92c913022b440f043f386ae13d212dc64f007a010c2208561090107ae1ea81eb00ae24ac02b894704b623e400e807500e601dc03c83f3069209dc1ca8b8b12da) (ReplayFast.packedGroup 6 0x23343688277225a1af434686f50c3a18cc52886b8919b233447ec18f06e11b4618e82fd0da241cc9f68a51143226bc32094368da31b4447e9523143123f60968381015e398c4648da08da3279c5d28ab507020a3235cca19040a0d24368851f214e28022afc55f0e0e1ae42b089010de6423c5e48b8d093e27d40478a63070223f4484834b15852426131883a91fb098413b883b15851ae62b0855f12021c1c47e8909025a24445d286bb0c9207bc020c6b905d20d2402049159c7e0eb470a40418d9e21343f087910082497c18849118abe07bc3ca880d0032127c2c581d1072e4fcc40e4909831e1c1c457888491fb158438388fd13ce157ca918a1291fb16d42b0890105fa1c1c04786dd025a23f48478a551a3a1a3434a82f7219a569a47ed08f120216fc2da87070abe23f453f4905aa462cd2480c70717e2240c45a48fd94c6548c54248fb831e41ca47cc64f0ca223e43a786f3203523e63798da091eb020c90048f382f2308a177c639093e0bba1eac3d515f1221e1438886914b22941c78393151923c612c8255054123be19182f304650fde080829701360fda476c5710df516262c4819929e123ae306860b2b2d239e471857123a920fe0b794908e03238c3fe85710dae12ec2a2860d0c221c0441f886c91c715c443986fe86cb0bb40be836491bf36ac1458f9091ab1a041af48d382520d0c19248d1885e12d2368c6a926c61b42467c1e503c6021a465c43f0791232606180c5004e4972462c64b0dc618c485c827d11fe00ca45ec035007200ec01b8e391a8e11cc71848b789c21ae445b48b98c6e49dc57c48b78972537a2e3c039007600dc71985c71ce522d61cb881c908b1a041b144638ca61b84220855d250a21121f4c03103e6118c1f4401d803a4292459c01d21b91bbe00e86ee916300748b047bd803a1ef2455c01d13151d6e00e875a8aab00742aa48a9803a2f2a451c01d18a9228600e88a891370074a96488d803a2442442c01d27050cc600e833091070074844487b803a545a43bc01d2a25216600e9440909300748374845803a533a40ec01d27091fc600e911082cb00740b24595803a16521edc01d07b5164600e85908fd300749e147db803a40323e4c01d25151f0e00e919a8f8300748d04369803a0da23d9c01d23311e6600e90d08f2f00748404371803a0dc23c3c01d22411e0e00e910c8bf300742fc4781803a42ca3bfc01d215100ce00e8032810f0074043477b8cc61eca3b8c24104923e9a3aec289050a34e23a2c289050a35fa2ddcca50b76212a087c10f0102021409b813d005e08641f547318af641a2397c6411a011cb631c87e88e430694a6c4069809601a22dbc04b0b6d1c3e17890bc83db00e40f646f98032253a360c65b0fe11ade3718b7487f319141fc42df85be417a263c663098d1abe3559224894310f425043b98d4e2dfa086c10d0771112620994b680871124021400985160022099c3a502651a96266957c8c1f0e743074679822247fa1e0c11107810c8e088832286530444194432582220c92330c1110d81195608888a08c8709b4a08461782221e6218fc6d5063d126635884988bdf1ab4a6645d98c9a53022e5c1ef0f850c0608883008b771ab49a443dd8d5a49420ecc6a9265502ce0889330803f435c2c081d8802709249d4400788aa0f7439880b3000e004c00f406981e201a22cdc3870706272a274c96310e1138635c927289af1b1ca7b44d5a21e461c85f43f380da014c02780710d0a1a2ca2d411b848246b408d43ed97f21e1c57c43b9833e339a193c111064d0e8600e8b4686e700d4070871686bb01fc03e85fe867f037433783a1236d0c4e00e866f0d8e10342f88b8712ca08c4890919b02921462181d38728f10aee20c90388523148467d41e185660ac47dc40db9bde37a41578df680f3127c8ca856f225e202c2c24077979e081435b864105d609941ba88c10626204c40e90870efe0d8c148819d13e901d62cb856480e700ac017819480af007434a86a1176a55f4019404384f2036c053404189d219e4270403f875247c201ec0e70199007e01d8455083246f200ec373003a0b9c19f401d807e00f400f837d0039007e00e803f003e00f41bf83b910ed007600e803d23062184404801f06861abc366403f807e00f48f3801c807f015c00f8343007a0074357863d0b4a1b5443188610e72202442085bb0da2135c482401f86e600fc0208320803b015c00e801f11a2010c1b989151d1a22d416b865d007a016635392a8803f0dcc0f0801d00ea01cc01f801f0082010c03b80790606016474691570b9608cc19082d5071a0d0c97094b90cba0aec4bf4059860600f41b9811106ba231402c88b707da0dfc43b43ed9032452482c435d87da00f41be830306ba20cc0d7435da0ce2062181c37302220074020804311be01642e78e8d11a622c4181803d06fa007417681e111ce01dc03c83f310b6421c1ae838b1d3217fa1f9c03d06fa41621f6c03d06e60104021863325e20fb202bc4d506e500f61b984d507e6015c2cd892d003a238c48d8267007a20643d1877b0b9623242ec949f1145176602b83f30b96232402b801d05ae238a01ec05712360fcc01e8041054223241bd88a287e70dcc2ec80431d1a0fca2ecc2d500ae166c496801d11c60dcc46484d51236228c131837b293e)) (q (ReplayFast.packedGroup 6 0x2a161788a69150a1c2c4ea4a8585e229a4a9389dd05e61a845424a7985e229a4a9389dd05e61a8453c8a8313b61c2c4ea8a859502042c8874a838a363a2a540d52713ba22242b889d311524ab253cc2f114d222241c582f30d421a54289850f028e430c21287c12a9129ce0a3896c94d329a434a838b246129a61c7817f13e92976328870c94a3052c0e24749832a1d2401946ef91120df445346b78dde1ada523c63920e929163c190b8944b09b42d6864d0c6121d6132837d10e90076026801c93470a5c0f9821c867b10740f7833c9323056c0af81611c31028e04e80a3059d263e01b9400931711cc96046b581021ad24abc1fd0065147628e8af90ae6420a4a4c51d15f215cc5b5491b8cde2522422c02912ad08de422891a83f307e411b4989871e273a4c3cddd1e3e0ac479749859df238441848ee492871bdc4bd89429303021425a4943928629c24bfc9f90aea280a41dc263093e20ea4bdc97b0ae215cc532497b94ee15bc537491b9236292a4bbcb650ade2dba450d30b114125b60f1817692d303e40434965898606524b1cdb71e2a06747424959887a199c24a4957804e0bea4a8ca4314b1253e4058586929701441288086929303748d7401382ba004a2c4c7d122261c742c4492b824a1a8c8eb81948e8b1d1449549478352069c71348ab9cde404c6d581a91155250e2ba8a66927b12c42578086927724ec2b88573162d24ee5918575163124be5988b2b0ade2c8246fd38d06b70d6c142828b1b210d6e1ad8d82915739bc8098f9111be24ba187c30f1ae23d0c0d48e1c861f22ac0d2830e926b0e4c4d449319b4639940d18f4e925f0c2c4ca492d906a0152172c07f010a0b92495cf89050e3672493c2871b3d1d763ae8de1050e34f2490c0dd276901de58a8a6300ee2d6248dc393144121161c78844922324445bb838d15c124461c78393154924260be95ba920b1ff43af89048037006ca388194920b02bc3238948920708b45534845871a28a23fad067222605f43ea85470c2a211215cc11105e20ae22f9c5f3148a0e5c3fa45f38be6059c54248cd86ee136a463cf871fd20c2472d48ab95c6396a3fac9a311562a0c2f98a850cb61c2c53c87f514e615c4476886f10da1f8c8898a5d0a4a12ec9c592470d5653ea2c4c4370c72127c2c48548915717cc54288c702ce291445588b514e522ae35385f3150a231c77990e72b8e29a443083930ab228941898a8090ab0bcc10f47f58be62a140b38a45118e20723c8c1fb0c6117ce2f9870914f117ce1cf85f30e0e2a0c311c6a7267d17cea468a688abf112c45544ef87a20444040825506360c9226bc8231012487c2ea84ef0d9512b61c08a4a861b1c2c186855f0e0e135c22784ad1662159458a831d120913962b282c489af12b41cb830d0abe1c1c5958b31160e1b6458a928f097607bc26b8b3509ca44b42f98a9a89cb157c383830d16561b64173886a89af157c383830d16562c5425d83970da64e6c48187830db2023c35d84d7118a2ce431185a705ce1392369c2f9030e0db22f9ccfb0c6a21ac42982e7102e47c40d78a3889af240c3c1808f0d76199c46244ad872e4e6c2af870724560bc416290cb243a479431186f30c5e09f40c38565215a185c18082190da642b425688af12ee257426b86ab03de25ac5ce86ca895b00cc42483e30be61e4408284ad010e078c1a983b68f2311f47e9840909291b4e369803310920f8c2ff835d085e05c423e46d392ba23a454b898e8da3127c35c45c98d521efc40485bd0d9a07fc1a1832289c707bc3fa430d872e0c3226fce6506123e3a188d10b14a90c3e70e81a71a9d0c3617e870709c64a3c9cd86bb0e161924187830d097607bc18893350796137c3f388550b710c46186830f0e0e0bf4947907b23e205e4173893b19490c369cd830d09c60c74385855f0aca1aec3248707011e1b744ae89f5062209c48f890790d420be43cb80b9261211cc01985c907921af62ee93ea862325749cd831d0c921aec17e933511fe298c230838106220dac1b782f90c0b062c019431192ba023c3138277118a0c44561430f89c61c2c2af86bb0c921c1c187431185ae0042186c4e30e16157c32486bb0e0e0c34187cbc1141607bc0968040861b138c1da83b105aa0c74385855f0aca1c1c85682fd251e4e6c35d86490c0a27d417483490d7a1e44186933514c611cc1c08f37061e068c6c9430d84e249040ff829906220c340d281a91ad91af64268ca48c0b07bc25d86d905d20d2427286d30c0a18443058c9b0ff220d42a285810ce919de31c849f0ced138e38388cd179e1c2c466870709c6157c36883490ca209c417e8a190aca1af409686f51cae1a3401f44e38e0e233436882e90d5a157c5fe86d90ca209c436e870b179e07bc50c84bb025a138c85b87df28f63042480c65d0ce1233636888cd03fe442416a865104e20aa42af8707011e1b74480868d0dea1c2c9a785650cae4c22480d109075647c2368c55f0e0e1b4448092c917f9240636882e912020d243838a190702286417e8bcf025a0d1463093cd19c5240696486d0919b0d240ec481b90361162368c55f0e0e29dc36c8a850b4a16ec25d8a628d7318ec36c82630cba0b5c33a883322262a1c414455fa11e157c18e89010e0e1ae45e792c914c51ae63858707215a157c18e890105fa) (q (ReplayFast.packedGroup 6 0x345e83d91e306dd345608b81949a2710c49db85f69a2310c48314d0d84221742672c6370c72279264acce51929340e2ca83289a03003c8b48c430826344a679c18b05ee00ca678c1f7046533966728e45060a38aa66fc1a91acd30a60ce819f1b4130866148c2099b7066c0cb8e6683c31a5409340db83c2036c6788fde8887336c2218d49034e391a66dcf291ad606a470b4443834606946c443898c3e0e22053c443014d336666c8cdb1b4206647804cdb8336336a0a8ccdf02a1215642a8324950f4e6c3698a8690ab215419041138c56044a678c2b71f4133ae0cf8eda99d3165419241f9a13e07e41914ce7a5be125a577caef093e2bda672cc9506160c1c7b84c4da73600ca623c7090a6927566238c4d1f99211e71081a91ae514ee423853b13aa358c7044cdf9ab236940d18e6699bb06940d38d5299b7069c6b44cd99e9a35dc0d08eda99af35840d18e06816f02dc86741e183c2036a154c61b0c560aa266acd7303423b5a668c61b0c560a9a667cf6b1b72069c8134ccb819e02fa661ce5f032e3bf265ecf6b204e06947434cb78c3a481a65ac6192b1524a665a89291c4932d6a4e81a7034a3552494c9291aed05467a88e29035235ea0a7c151029d32b6a3e81cc994716942d38c1083e707cc1114c9b8c6a1aa49b18cfa992b3dcc7e483091c8d323e7598fe906763e9239bc29f0e6d322e30e94f49907322c6418e5f06123e22645cc83060e0c1471a46098c6e18ec3044c839efe394c1858fec98ff012c02480451bcd31d68d1843118b130b601b803b006a35420a9cc2d18e9053e0a78dfb02a6386263cc23d04722daa623cc4d188d318e2d78c6298ef01240238e94985b03bc6164c75985a03cc0758d72882b09541aa42bb882a0aea634cc691fee3b2419b8fb698d331a475a83331d5131a619a833b1f4d319e19a833b1f51318601b803b1ce9317612482411e3931060238c4098b317fc2fb82572a4931562498445081d310e01d80f1188530a60778c28989f3a6433691ae98433084614415182ae0542610c0f3184131361228249189a3e12623cc47189b08f49d98b6a988f091c7bc4c43883245a2620c049008a371a61ec39f076d30ee2c085831fc930ce10983288a6f264429b414f82b2055c0a78e9692d301344b44c31842a0d44190425984a609641904c2d985a03a40788d8c985b35ac0768f2e81c71e1c84540e181c6038407680e71a6d03866b980e11bb9038e07480f101c63502106c20d064d05460ae81511bf930ae02680f5010d30a67ea8dd71bd9239647280f71325308e31b86a718b1306e0ab8c1a814309e405082cc9277394c49d8e0283fb187c0fe4c2181ca377220fc053083e021a60fc1f9213e0ca260ec6c7213d221e6af8ea5110e3a3a60dc15b029e3a7a60cc15102be381249dc3351cd11eee15782b31b791ea608084b48e9715cc2b78a0a87af055c97a87a90e9600343dd83d6925f24ec497453d8846141c0b4853c97f710942484be1807646f25e6c57b0dbe1b743864bcb836e125a5d2c8df046d1d0e30d862908f911268ae874308912e866ba81a11db12dfe08883170d452dd602480451ba92dae5b58b7504823eaa5bacfcd16d7090c1248fa2968f3cfc1218f24968b0c1c1858f7a9647059c4ed4b198eb610c48e64ae385822b86126823295a303d47e9826f10a12a465798b2107222a4a543d21900652a1665290db1521118635d864927d6468a012c31d004a29e435d864908c201bc0268053150a4cd49dd846712b12a160388053009a1b8c13890b7276e119c2494461872e1b4c18e802514f21aec32485ad08c21e0c522907b23e2062c35080332b0a0f8c35e91a288c31b4c2d688ff266a118446280330c4e062c1b7473189761cc2012c31d0e1600948478564804b0e5c0124a818976239a423c53b034e211a012c6490d764e6c540870b28a2009418e88850ac92a0618e870b2bad1ef61b6836f0f7a1a5431394f68f7b44d483d87bc94f30e5c9cd49198cb6246447649f78e0e282c1ab8a0314f221c44378825101232944e0922b1352436c5038a8113ee414c4f54a8191260e5c2284a7991262be437e89f7135e29a6879912d06260cfc16e905493ab067c0d08d448a7735bc29d40078832001a37fc10b02ce1bfa43bc817268d207e2b889f68dff042c0bf870713e9126625d857111d656ca085c2f1103e275424c89db01460bcc350870713ba042c37f481f85e2022c24cc2f1103e2774051849910b6414487d449985e221dc4ea881f13ba028c35082e714d2273c24c90d513a529a61789209139921de35082f105e6028c40f89dd0dfe21b438c8bf9139d1bfe8a186ff135215cc54089d0903f0e7c40f40a385e20e2c53480a313520e4c40f89dc90b308b41dc40a385e229a405186ab139d028e53482f110b227544e78a6905e2028c4e8870913ba1c2c4ed888905e6539c4e988770306273242cca6905e2028c4e8885913b61c1c4ee810b15f1216653482f107161a5442c923113b9216653482f101460f544e840a385e229a417986a12a4e277454289db0d4e028c4ea8a8108a5028e53482f1150a276c353863714f222241c582f305ea1a540f38a870146035eaf48516814719a48e6885901ae028c0e54a8787160b545688517150e4732568c559106a53ca543c1e710b2101426181470f81) (ReplayFast.packedGroup 6 0x6418e82d9061a1b5c1b88bb901e22ebc3018bc30982351488785a50d5214e40bc840e86e30c3400c831d06e2064c0c892f70066180c5e182f7221e1aa461a865506922c32207c76b10de0d9c61a865510262104ace8b0c84d70304135840f00321dea207c8fd0aa509ae2a980c104d644d46a28a13135e0e4c1cb903084d7154c0608179204a103c9f688fd09ce09aa207d025081e23f430c49c38fe20c924d8c0971a291dee5d78bc90aea2ee2326c6b31a35154e06082d88a731aa432d910f186a21c41a18817267a0eda1e8d417064909ae1e8826b2456154c1c38a7114ce29fc29c8a2287a3284450989f914060f449158539136118665088a1313f23bcc501426b84d60e141c38a348aa72fd45f28c0d15be14e61c9877a88bf193468643f79686059c5d143ef876e23c41aa43d193860e0c4d0426b94fa28441c08b2e827308c46a140e98d660bac13440c184d61c3407480c119b21d2c09c40c19b2a36bc09c874b19d6505c0608d7b25b624bc1bb83d08273351482485251c1103064bd80c107c21c6c4978d7b06ea0f42060c45f020223d43d4926b0182108424d80270c324b6409c40e99b2a1c3413583f701d20fbc29c8e190e9514e66ca8daf207e3da482481a71c2214e21f7c0e91b2a36bc18e842707de0fac70883e10c9e00c403989290dea0e5c3a5868d209247c46db822305163e5a1fbcd951b5e1c3413581012796154c0b88b5525b61a341fb840f207e412429cce8509ba38221fbc74b125e0fdc1bb8dbd0a7247da70cce11125136060aa8d809c1314844f44db98e6e34f60808d3d0e9d36de290899c9b0b34142f94d8182c23a5a6bbcf3b1d3e0cdc79049279b023e2c4938fd69a7b478c2374caf9d42361479e49ab9a7a32ba2a9c117012e50e40ca839723ca4fb21fbc9ab1ec90f468fb897681d336dc6da857f1aed02de07480b686b7276c4e48375134909aea74835b04d60fdc6ca9439293224a2135c8fd1b2a0fdc386831d06b61b84223943917c636bc2a983b10d161a8434986f50c3226041e88d7304d6354c8518fe7051236e21fbc35b0e1a0ec43288b550d160fda207cf69034a3a121adcd950e1a111c1ad83b7081e382406e908b17c610849754e0997c637a2207c70d16aa1a2c860435b91fa111c386831d1c1250e45f1839b03824bdc6d785531bd23844345869312521bd46b986190936108420784b504d620bc1ad85730ee5384696193ed07c223d2704cb550ca21a2c1d583f69c0f0e3c4cb4e058c6e18ec4d24e03943e166c4d34df7998e2bf41bf8b3a9bdf0404960482f80fe20ba6c0cd811b1e0a2c7ba4d8185120a146c0435b86b64b9c825433b9d9e0cec7e24ded8a4a148455b498191ea243c4c083549bd30b9497549ab834a39fa26dc9ab137a273c1bc84da9bcf109c21083c8859b08c41664de1870e28aa6eac37d1aa5352e1be838313712b9e6a589da954f2b9c0b38aa69b9b1aa436643f78dc2154c6ca862507ee4b7a48fc9b5123e2aaa6e3d1ef012e4252486c4c1121a2eba2a6c65b20fe15326e1c65b2b7536f60f78521176d36be80f8f4d0afe40926cacdaf1b2a15fc2c090409b5f3d947b4857d1ebd36ae13780329b2b41142c1904887ef0fdc65b420f841e0f421b9d16506e508361a8820c916318ac34f88b1220536467868e6f033a36aa106c2f30419335e66b8ea09b0f40147df83371d99361619b8f229a97059c50f4d3b9b0a34ea69fc24504823dba69dcd3f055e0acc69d4d3f9a9634fa6c2c7bb033a35466a882af056637326a8cdd305623ba23ddc7bb1c7e0ac46e14ab5956a0e345a54a2d86120a1c5164ba9975235426b9cd7313e9360e32593349af70e5c0e44d7382fe277268dc26504d1104e00784131a352c4e35686ab162535c631487e920b535be02680530925050e0a192bd1fb935b6203803299e73d0479383331ea930662068958961f3f4c0b881ce8f3b0b5c525453d8d4e1e72078c01913d903b629e8492800f03b4003401f81e2007a454c8a920b90bee8a282fa8a6f061c679431982ae14da052c0a5063106be31d81ae86e701141b941138c42044a459c157183110fe21f95848d4b01344594445888a1a92103c65d2645046e024811a807300e4103486b8c722c3a3dfc6a910d51ec63df87b082c71aac0b14d6b8cb23b4a44dc6c711350cc6088833090f7044443d488d822222326b1c1cd27e604740194d5fa82e071a6acc6ed0d6256226a9c167132d1d0626685188df31a14a9a417382e614fc038808511450b6637c90ac819b0394066874105b135462499179191b18a4646473f80064f9205ac8430ea61d5c8af873f016a0b5c7ee4d4f866a0ccc7554d4b856236126a4c43d26961242067c43d019d321699685bc9287250c4bd8a7e980f3214457496f92de4a7487e8c069a8f43ec876805488eb51e423a8fd28597186430f82ca92ff25fc07880ef1fc525fe79980f31ec1207e7258e6922ea39023a5c81f14261d2c500481f92fe1d2c40f4d45a04a3c540cd8f689a83059c4e94ceb9a8233ac712819b1c1d33ae6a081a519d535067318f4d032e3c0237fc6ff064934f667e819b19210bee246823b05e60c8a0fdd46f05f607ec1514d39815624a269bce631cae0c1471c4d2fa63e19d2694c6350c7617ca690c6d3243a04e268ec855044907de01481f710a1)))) (q (q (ReplayFast.packedGroup 6 0xcfa1a2cb3b06921ab41cb8aed292a30541ff88f315160b5c33a8ce306920ba41a28bd48ceb0ec44878011165e46ac0b8844287bb0f7443740e7822619d419f80e70cb619f43928ef30d4e2a4c6098b1c8e4b1acc90a873b10c2216c828865b21f21bf4374c559159519f6089833f01ce0e5c40e867d152a1ee4593467d870a1ba433e8ac48dd31acc1c2839324f50cfe1cb90f3067e0b7437440e782260e5c40e897901ce2a6c42c8b3881cf4854431882501ce2b3c86d8bee81cf485443086b30daa1304073873315d5039e260863701ce1c943e849798daa2f7c6008b2b15b21a9c32c8385242a308c43082d709ae29dc17391f08dd341548d446758c6e235408981e7025e0ffc33a89330d4e1ba4430879312f22a4c44a8ab692f318dc49986a70dd2216c82888610f261bf45908895176d08c65ef86fd158904be1cb81e727e604bc06e833f29fe08c40c58d630812038a33ac8d503ce18dc08983ff0d4e19d439d90e510c220243e88857994a2a6a3e8c6a70c6e4394430880910c6205c39d86cd035e0d2451c46758d4e0e5c40e863710ae1ba443087930cea2a5444a8ab88ceb18dc35388570dd2216c82886fd0fa22caa1ffc39727e6199c2d79119211a47c433a869505ee0ffc29b4933870a0e1c51848f396760e045454857870e0e1451947d198062f049488b608257196c31b812a8f97030c0628fd3004e01ec52847b5963e0e0453647598cd20b3a396c2e3173517ae5ef8ac50bd22c5a1ffd39907fe0f14877939d05420b843ac82330bd519d6a3c92c100f62b7a2fcc17f17590a3e4668ab6827318ec16b8263051d044e46a870b11aa1c2408985f911aa2e0c33a950116922d8c0f38c650736215c524953f023a1cb4223813929c91cb648e8b6d17ce13042ba87872a8a1f2a33ac1130bf22e0c5558b5716c60e4c87d957310dd17e646a87090bf1184e56087fb17a104e609c8aa90b264bda166c275059904e6303840900a60e6c42b888304ea04e22fcc11302ce1f5a205c37706f628da0d6c8830bf1044e46a8709022623540d68b652baa2d620d6c37f035a2edc499885b210e20645678c6510ae23cc53741ad835a5404632885702f2102c176837f20b2216c84388150c2609945fb8a6288170dfc5c68a551266099420541ad86fe499c42d9087103205fc561411391aa1ed408981ad169a2d6c4bc83931542540442b8fc1167d06b6353873b21ce55ec5a7411391aa079c2a08113169a1ac44bc90e707160e4c431885b10ca2a843e8881720a21d7ca808c6510ae54fc8878b3f147e05e4a3e8577070e02bc0d6814d10021cb4ac6411383ce1a9c089838721ce218433a87eb07363194303953f147a0fc409f84b90a3e140233ac385070e1a9c431886110b620943f1880920a2443c87d838b046e4fcc60685170b5e199c2318393114a2a7c54e86af0d7e0f2c7468aa682271a9c0f3865b0c6e1bac93d88630716205c9f98d7b01ba5394089849d0cea0b5449085931a1935ee35386eb10c2202493d8393195b414c54f467f904a175e32c85d70b3e175233eccad15a9152e33e867f0fba152a486c2eb1219356616a94f29aaf206456c4d4d9652233456b4bb990da2ebe38c932896c304b428f8d58921b04b48ad41dd83ba206456148d5863e03c22a4d42529e50c7e2a48707063d0d860be88d506c1152600c831f121a04cc1d28baf178e2ee426086d50d4e439c43088091d322f142a483b8941b436ca1281ae865f1b3419784d6921b0c7c00c8b51178e0dfc35386eb10c6216c4128817225e421c5068bb902fa24342a586151029283600c860315b62f1432c85d50ce20fc424e844716c1152650686cc8a8f1ba442d912f02fa15242a386150d0209a26a2d4250ce12c36329873708f90c7e58690ac81cf1acc1c286e9063e216c30894c8813f039c04f9292961b0b645868bf10cb60e5c00c921d02f22ebcadd8bb8961b2c346a24bc3887a1ada586cd4d0e1a0b6436b802500322f0c5868bb90b4a13042dd4d4d85b21c34847802500322f0c58692c914b5351600c8bae9a370e2c40ec18f27122072686c9d90aa91f7636d87dc99b7089caa44cad8c6e1a9c32d86eb239e218c43088251012303641e84f10d952fde36a86b10972483c49945fba24617ec3bf842f09252fd633882d5093a5642597c1c903964e9459748eb91d656ea407c397101d2f965f2819b033e38a25f2ce13034a3b7a5d1cf0519b63d425bfc39b2a7d2d0e6298c9e928f1a5498744df89be3fca3f4c69d0d221fa2498c931128e35e40d28d56965f3f4c29d4adf995a072a3f4c69f0fd225ca53fcff31d8a0cdc7da446f9b7211bc1a0825e81a343640684a7d845e0b22538cefb1cb606746cc4a679ce206a46d64a2d9b2639340ce8ef0944b2fdc0be8b769447319433791e3059d1106370861d0c4a1104a3548b39166306c711410d806e47e40864743801e0f2c3a147ad8a4a1eb2508ca111f9d284e6688b7f054100d601b80351a9928466cc8fe92016396c5168f8694071a7c89f832893f3148451f44f59a9a13d46be477b8a422d323b8c5250a422c2230cca2504da4f1a2a9cedd0afa3b5a29cc24504921dc49d18f7e881f05540ad81611bf90dc61578241279109ae02580451bb5030606086890c361bd438640c181820064135877b11fa0b62135c0c104d6) (ReplayFast.packedGroup 6 0x8ae1158a5681270e9c2bd8a6f061a0a443568b6505d609940498bdf02fa151c1b1409394de0e9c2bd85351b7a2edc049828f1731024e839856127da024a10dc57b02ce47da0cbc04104361ccc0cb83a70b5615cc18a84c10eaa148426b431587aa0ddc1c083150ae613043aa884b10161b5c29086ad098d0c562b98a410a4200946c24197862a0e9c020821b0e6616ac2b9857b07aa13043aa880b0a42161c0cb865b0bd624243558af0832f0e5c29a95c11cc2065c6e143d595f20f54437431584360c541d345ed82ce2da22f5c5210ae613043aa884b0d9516ae2b985f10b562f8c447838106ee27e45b98a3a8b5715ec29a85730a42408226bc80b0b0e066c6e144c78b0e1b3c0cd82ff11d512b61bf8de0843701041d3857b04361ccc18684ad125e2cac51c8afd10061fd40be8265109a4f543ff914f06c619ec84944ad861a0a4410d83a70d5a12b418886ad09ad12b61d3821b061a0a44290857b16de1b6c29a8bc119ea2432188c4c105d605f42f6421b874e086c5f185aa843717c41d3857b0a6a148410d8afd14722c1c401828f815e0a3c6cf421b8be2086c148c8030959086e2908cf5051e367c10d8a5116950a3e938874f253d086e057857b14c60c4452584e10db624343f2860b148d04b61c0826505d605f43cf83628257059c55540418436010421e83a7025a04ac45f82910bd6131c32d828e898f15ec4978b1715e62a4c548817d098e239a147c6830ae21bec437886d0fc6444c3568687051e2d32343c5710a4a12ec92394fb27151a0e5ad88cd158917ae21e88bf01621b7432982712232423485b865702f217ac2b886fb10e221bc43688251012444c92385cb950a2eca148c2910ae6196c57c886f10e61f8c38e83150ee20f546e189090b0e2bc40cb817a87ab29ec58542918ae602c488c8025211a195c0bc86fb10de21b43f18809222620e42bd83d509c20a4459243d58b9633ec5dd412b825a086c1d383d518ca04ac39285710d062c7c35384528d071ab42298b63119a2b32095c5730cb60c540958ef312122bea095caf50fa20dfc09543d5825a086c02083a70d0e196c84681790e32370c59486a707a9086e020843d074e15ec09689330e6622fc10d8b2117be2d9456786ad02fa0ddc17595790a8f36f45db87a10f1e2b4a10dd28f0a8e2bf45958b15043629ec3fc4547a52215ec6de853509ae1b6c1bb82eb19ea1a0c45b914f17822b0c0be957889af2dbc5ac8b9d2125134635386370a8d04b60208be30e6501061d384d7008204b463284d10af616144b5892f162e152c580496b8cb623345588ac50ae2162447645858af647dc5ad8b3f0a97162488744d18ae615ec32d8af910e61c7418a85210b0a2dcc577890916050c5657c886f1012148435685b8825b15ec2d58651072e159418a91f08083135c1d3908f0e66152c020816715e501062bd8535088e22fc05886510dc201041bb88cd1562236c6f68ab7093e18e480c85a909a22b2a020c651211e2cfc5a68525025a548c0208b5e8a9715ec29a854b111f1dc42b98af916e621bc53d8afe8a9715cc2908d2720420ddc29085730dae2be45b9886f167a12e444744d7874e24cc26b8c6512d62c845ef8b9916ca2b3c356837705d605f421b863904ce19742a592e292d725ac5958079160d25ae4b583770af6148429a8565203d25ae5b780791695135e39986510dba24cc04783a70af614d46de897909ae25ac5cc8b65176e127c31c83770b5240642688bee92f32bf40bf8b1489af111c45f86510dba25e436d837705d633d452884d7121a2b0a528c6db121a2e3226bd28f011e15ec32e849f203223d409e8e61025a25742688bd309ae20d417744d1888e199c318827304de13440d6497996962d64a90812d16fa010635d804092670c34399c5ab074d1a1e1d3857b18ca194c3718271072e423485b836b02f243d439985670d0d1c9658b8bdd263a1c9442d47198ae61bec436871910de1f8c27092152b762efa479c2eb116d1f2e3a692710f951fde15880cc8f6b24cc3da440b8fba102c57d47dd87020ddc1c28a488c9b0bac326458990e221b42c488728fa335345b647338af61ccc4978b170fee443a343cbed0d0e2b32399c6b3242a114c42d85710e4b4144118467d81ba0e6c30394e5084219f22cdc8f30b360e1451c467d91ea11c456f45f1872e20722f6c7dd27a9153631a8c8489df355c5b744af837e0ea47618ff1066e3eca1eecad9045a30021e3c4c10a990f0e72b8f3d0346365a1d3c8d50e1604121a2cd9318f63cda174c1c90e3614ea097cca51529041646a870901cf235408980e7072e079c9f986d3219609f413d80330c5e18ac313861f05e247c49ba922b0dc620dc08286c9078213bc1e183c70602124439a84af0bfd04169f984090be217b424d84910d26035408283c925ba0edc1a9904c81cf044c46a80e7025e0d141cb881d23220e5c40e81e707ba0ba454c87b9166d0ba60f38397103a0f748c582e9211a05e41d38acd2b762b5a1d3c6752b760d241d38bec8ceb2ffc1ffc6ad26210f761ff82e9163e2a645948a372b72081e31d82d7040e21c2174c3dd159a2b5c26085752b720ba4356954087bb0e5c33e86750cc629b4260857522fa0e4c68583dc8cfb29d433ac34907260e0416b86751fd10d161cb881d1806079c1a2812f825e)) (q (ReplayFast.packedGroup 6 0xd8c11b84a9119e4e5c30981ff274607cc69d8631154e195c35486411909184e30988a4833b00742cb8565036e245c1d6801d0e3615bc2cb82d9033a20ec1da86e9083d20ee6c888470afa20ea374ccb5196e2f2a28ac19d122229c200ec3ad271215bc2cb870d03c601040e78565003a2a1c1b68515099a1a5410bc4890a3100762cb81e303ca0ecc1d693ef0aca073c2b7870d0de60ed410b920b003a54dca99421780820b640e785110912085c06e819d083e3644423857d0dd1211e735819f1e11107e4238236842f41e415083891d7a085c20f484787022292401c9111006196c64b838f093e2d0241dcf070342369a41cc1672512145a405c349191d200e55a849f122109fe13f94548fff0ddc1bd87528f5b1eb481447f59dbe38a40cf8f508fcb025c3cf41599e7605640ae8e228fa3106481e4417882e106c81a47cb891a37fc87847bb883640ea3dac037007639e23d6ce89034a3db22dfc5bf1e951e7e5f387c9029206523c9c57f1cf919ee33d8fe88e8f1d1c57e4791926219342c0857d1aea06a4711478f8b0606947404771808e01146e44753947228d42b88a328e8f15c457a464d86be160c94f4119839e052408c8032833b19341d1857d1dfe367c0ce8e60813f15ec6ec809f1da9056e3a38e1b02b63d2a3a3c15f02ae3982399ccc31e911c96aaf8efe8b970edc48785cb02e11c66598816715ed1ba6326893b033e337a367d2c10e5a1d322c2c58519ba211a2dccfed0b723afa2e5c5cb23e11ade710830b1e310a461c08377052228f43988a408d0f3fbc76083371f611a0e0cc8d9e8cfb19f42468d51033e1eea33ec67d056619fe5a28e2f060a393a33ec67d060e0c146dd467d9ba2067c6df467b9d720cdc7d64371a7920dc433ac2b31bc51456012836f06da0e2434a86a12a6e3af428a464d9dfa397c0ce8d9c8c2713d41438ee08b0b397c2c28f488907388474e8f5710863d7424187528c17067c70b44838e8e120a2fac5f519aa066c0d38d668beb367477e81991e91112676a8dd91e8a11247a345eb83e207da2f1c46b1fdd172e45692ec87ff02c41ff45bf9cc2068c6cf45b9866e3eba2d5c5ab0336069470645ab9dae067c7104585834636722b7ca61008115b65f28ba28437086c28b454b958205fc55545478bee0542274c0191575138637a89290d1a025c1b5819489af16bc28181251756226c0528790828b04f409d92790289131e57a8b270ff62a52235ce6106123e2a1ffc2710ca232d465b863087ab4e7c6f543a39e0639940ce8da2870b067473143639c8e36240ce8eec86bf3d247a7857d1e950c565c28fee8623108423842eb8c9e2f0a147c755129d0a363fa886c847f248c5884197961605fc57a412f82ce2cf2049c37f117101060208707008204bc0498b1f073e1a9c74c90e7163a218c1dc8825045a175c5494093825e0104049866b032e0e7c74c823f146e2cdc31d8521188e283454c80dd067e175c2058823204620d46ac95ce847f188c0494197873e319474c92310d2a1a4c8f8862315322cdc57d95dd02f24ab45f9412f808204bc1cf8e99032e08fc1a48bed0d5a52543668acd0cfe214a11fc39f1d32065c3da921510c62094146828f047e18dc2eb8bdb0a2e29ac0be864c851f3a6491886850d26485443187390f6a1a44049857b0cd61b7c22392ad218205e414794e5197615b447f846b0c6e18c413080e9147e23045af428d873e3a640cb833f047f485443088090f26218c41288950b95065e1cf8093047e1f740cb828d0af614d42b387ad203d0a360cb87dd24621a4c3428e99012615ec22390c1051a32ec29a856d0f5a23fc2fb9022851b1f74290857b0a6a0a343098cf919ea23ca11fc197073e3a6419f85f1012615ec29083150ade14d411f419781261acc90a8861101214842dc412f80820e7c6328e9924621a5434991f1025a04bc1758197051e05e40be92ad0bc62b12175cb63159a1fec5f6428f8d664854430885b210e065c17595790dd20d7a0cbc51710b22a82097cc65073e3a64918869523e204b40498197025a0a3c09786ad06220c5633a8ad6851f145c31183ff155504be35992150622218442d8809210e20640974197873e48c434a91f10d221a4c74c8c65012619ac36f8447255a05e40cb86530c62098414682eb06c61e848a787e310ce138490a8612851b145c2908e8b1556086e54b8b56832f0e7c9188693012615ec2fa412d870a0ddc48f83ff0a2d04162469099228a0a84a2683b6812723543828104808301040cb8733074e15ec0498b21146204b44978b17221e21b410d8af304570dec3fa421b804a2c6c3b88d04825b17c4584817f15e5024e1d3809304560a3c18a828d0d5a086c1d1812d0cb6443c437886d0fc6444c3438b4c851b0e04327843d004a1adc14685710d5a196c887887110de21b439c87e3222623043438bb0851b2f641468ac4862b25ec53286ad0cb6443c437886d0fc6444c3438a56851f08ac04983a7051e0c541d18571025a16121d1c16716b50c561478025072e1f2c53c8223062a0e8c2a58b9309d2443a1d1cb8f07462f6218ac57b0ae225bc1d18b8e851f25ec532854b149d08ae04983a70be208ac5f183810be215ec33e822b0af614d436e863b051e2adc5588ded015e127c2df85a915922b2c32486672ab10a3e466883b167d) (q (ReplayFast.packedGroup 6 0x15ec2758401091e46c439b800b1bee04b445288388017004480a8d3f001602e607980ef1e91002e0ad8f5103be002c3b082af0ea23a9c4218e3c813f00d404f83ab196a32dc05c81c1092d02e604f83a907560e6c1c58041003a15bc386858f0a220fc401a857b0a76051434786c7017203866fb80cb825a43ec4388825107a145c1bf8b36817314ec020813106c60a8465b8cb502a64254275856b282604ec586810920c23d440ef87610ea20504763409f808200742b7870d0b1e14440298035098607243cf81950d8e045c02b83b711e20d5404191b102a1015e0e6851107620b844b6840112d100d62b7870d0b1e15ec00e80410172052438d821d02b600d47e994d703961ccc1d58dd700ae10742b5844f013e02960ef959b0ecd015e3928f4a806b007405c871b0ade1c342c7821d02b601040a38149009e15ec29d81bf037a2f9c0ca80a501c202242df803506e20edc1a2876907020ab416f87c105ba10442b5844f00ae101406582471c5a3c5c0d18d7c819709ac0ef87610eca45942db80cb1be509ae7a4826b2421015e02b847d209a05421c0c01d01721c6c29d81bf0082051c0a48371076e02948ef812486e31c6c172c35504ba054210ec40b0fba12b2092c2e520c6054205cc56f0e1a163c2bd801d0082144402980b907360eac1d4821d1fa6071c610874d02e22f9c3f2844f08e611dc03e807b246a1a1434786c71b0606742fd8d1d029e049462086870b7231e445e944e843b02e41d483ab073615bc386858f008215ec00e856b089e48ec0a98125043a2f9c0e093ed04761dc4221814f0b7e00d41a285b90492513a10ec153008213ac29d8131027a04ec1b18083010200b408480110bfe08747a881df0ec21d8c3b3875122be1f1c0a0888700ca129a1b1c15f1b0104c67a586831dfd0496205812d095902e62b7870d0b1e01042888053003a073426181c91fa61e7c5f381950d1e1a4436381170ad6015ca80827e80af192c2a3401d8ade165c0f283b50e1a1bcc378801d00ae11b43d492b102621d3c9e588d1010a0a8c01494ac80af00742cb83ad03ca01042b2847308ca02e453c8d170da6025c101805723e102e600e8597008215bc38686f30de20ed405c8149036e049218acc8309be15f42358314824b1b7409280b1032f07ec03b4125a94621142498c8d0a1502e600e8597008215bc1d6870d0de2159423986dd03ca2c3c05880b906e2065409286c7071201042b785970e1a1b7400e83ad03ca2c3c05886f106e2159405c8195024a1b1c1d983b5099e06cc61c836302460b6423281d109262ea424b83f103e6195c2e281ff06ee08fc0cb85d510462094437885311da42bc58a437785b20ddc1c083de86e3165c020856f0e1a1bc400e856508e648e41b8838998ea11842884371875a15bc2cb801d03ca0b642b28b0f08ca0ed40e883710a3642d41d18d250cae17140ff83df0712065a1efc37707be325c64d8b6887bf326c5be43a38ade0eb42cb801d06e242d4905851b0aca0ecc1da81cf03ca0b64587846503a2037469282390cae17140ff880b098e0e2664b8c9b16690dc62fb83ad039e15bc02085970e1a1bcc00e81e303ca0ecc58780b10dba0ed4288825fa8aa037420082970682097c61540778a16124a00ec597008200740d8807714f2061c0c583710aca02d4233851100a60ad21b8c56f0b2e1c3403b8025003a06c437983ad03c601042b283092a6e3af42884309871211f41b587970d2a1a845da42b5888a00ca03bc01d036206cc09a856f0b2e1c3437886f30dba0eb41da83b303ca078c02083090aca113c2338c2d016a14449ef8077084210342438281056a0a8400d909f18b21184ada81ff047a0dc41d188a514cd0e8e1bb85170702326c4818fc2870307bc5ac85e9153d0dc662080110d0e103c33d82d90a560dc40758da4816b10b485a407797ce4cd411182d90dba13ac28893df084210342438c592b6a01dc08f828706f6249c2928af080ef004403b82870eba369476380b51ccd01de26f85e305b201dc2b881ef12a22d3a03bc1ef00ed0c2600e81b3076a0c2465a8cb7092d0c261d68309076a5642184c56f0b2e1c3437981e3061254dc1b9d5330ac90d8e5f3893f04761b1c4954309803a2f9c0d881790ade165c38686f10de61b741d980410a220b640ce81f3083e047c143837b05232bc457a8a8115f907ce2dc8a7f0afa1a1a0cec23b0d8e179c26b40e5922215f4401401d8ade165c38683ad076a0ecc0209389003a05242b280e5004a29e4846913506de2a1c1b6879703e6189c13e84cd113643d42fb825f119e0f7c6f3838881cb165c00e81b7075a4e240f280e50233482c45140e5808200742b7859705b215940db871b0e1a1bc437983ad076a0ecc0ce845d08ce04641c082ad05924e8c072811f050e0dec3a388de850f28ac0bf8a2e823f0d2414840e5985a28b41d183631dc2092408f87530eba249c143804501ca05846b28d9b287a106c906411f849211ac27a830902c203ac7058e5d1b8250f420d837282334e240a487b30dba41e408f826f03f604643e1850b11950e0600e81b70e360eb41da83b30b2e15bc309841f1b22362c3ff8641070219f451046418ea60b5c54646138b2e1594233845d093a010400e856f036e0eb49c481490f661c6c38686f10de61b741da83b314e2) (ReplayFast.packedGroup 6 0x52a47e982990ba20b6c36e9479052a42dc058945505c20a041d8870b17ce26c40de8235029e0b6407d8c69023707542fb82bb0b02046c26f81a51d11046e2fb8f9b03da3f1a07dc5f719e500f69f980ff14f21b4c68b809713160ad201ac0050e1600d401e80ed82ea482c1aa403d806a49e4020801d000a1bcc005870b0de215bc1db803d01da071c0d180d501b251e4a54923905b2344c3fa85810f5903b600e8005076e070402086f3001600d4a6b81230de21b745d44077812e51b405e403d800a1c2c0e180ec806b010400e80050de6002c38586f10dba15bc01a839b075200f414080b100ee1444ad880fb1362071c06a80d908025154a548c59052e0d04033825f05b2053408d81d5023e40740cd8ee31dd63bd418281ec823f19342c0858303363c4a08dcf6d1ec615f47b340fb8082007400286f300ee56c4288803d016200d41d486f10dba25b407d81c701aa0364200825f2952316207dc01d006a0ea404f804100ee144400286f3001656c401e828107360e2c054870b0de21b742b784eb17ce0704a6b819d1842042405283cb08e6262c1ae8b6b01f607cc0668069034a1e4c6c340cd9aee03842be909d1bba261c06640fb8ade0104275871907ee1eb431c80fb03be1d8440085770af2116c86f90fa81f73d447a083071c510296610809f08c217dc16c8b6b00ce02940348d770afa03867518f3f066e3c92052cc4118c244e43ab81411b963ac408d8ea880ef001401e80b1006a010400e86f300161bc436e81490386065a01ec03507520e6c1c58041003a0014379800b0e161bc436e856f1fa600f428895b1038e05e45f394d702e2067408b835d05b207cc08f87ad0ffe0a4201ec0350752010400e80050de6002c385856f02921c6c0df803d00ee11cc2b240778e161bc437985d10aca068c38582d900d21fd491c85f6807b1c6c7e986f10dba51bc01e85ad00ed00f668e822300fa00a405e40358082007400286f300161c2c2b784eb27e60edc0068fd301ea0254a3c8281295248e49e680350a2207242308be729ae17dc9d382d90212019c68c88bd014a038401e897f03aa0d7c07d86b7090503ee079857d1e6103860e98c1b116605546fd40a59a7e3c6c61d87211c9500f601e8069014a01240238ea8814b1c9c89c87890eae207c0a081a51d7d01a632685810f1d00f663b835f22721c8c3ab876d017205046fd87af1d2500d60a48147037a0382006c1cd03960524a6b400b804a0e5c2e583b7121e345a002c01d0ade0104386858f00160e5c9f98035001a05240a3800501fe29e468b8171012e47c43cc803307fa4322002c70d0b1e00342bd8005047900361cb93f3039a130c7e991f114f21a543e44005872e4fcc45886e3028e1c6c00291f1053e0edc346888b115900169d18fd3039605c43a6807d121e113c239846508ee268c112809f0c6216d4002800d006e00ec73d400d80ce2dac610800d03be2dd479a87270e7a3d8c27d803c80cf04c43dd9042801b1d8c3db87650e4e00340ac4005813e30841ae85d30bba001403480fb00ce077c62e8b47014a3caa07dc5391f3e090c7e540678ece1f1c03384a680d331fc04f8c2104163d6c0ef876700d2105c8158fbd06664002034c0fb00d2107481b4005806e00ec0028c610f6a171c8ed8e76841731fc61087270eca077c1058ddd1eb2261c1fa423d872e0edc0f0c90f1a2e05c413894728177077c3b287270092011c75640b99d2a210c70a40a59e62502c7964035801600d40c58187003a0e5c9f980410ade1c342c78a79006602942038510814b002c01a8397037a02941b586270c5e125a052c56f003a1c342c7800b006a01041cb818b27e629e434a87da80231fbc39380471d3e37ec0088e9a807b00f46ef4035803a002c1cb82e880231374297400b8ade1c342c7801d008200d4005804f0292051c00894d7014a0eac07f82db05320a543cc81cb012a51e491d840129524264864844512ad0296020800b02920044a6b871b028e013c01a856f0e1a163c00e80e101720edc1cd81c3091a15ac0d18c21013e15ec02084eb089e11cc05d856d1816095c0438411014a31fc0d18c21013e11240f08c5d0417484401b803b1c3d07863058ed0834716ac39940b9806a0074005804f008205240a3801129ae03841db81c30171056639383d9009201146f24131883a1f42070c3a9121e0d540e58255012a2b44a5482b4813f0c644c8815880cb082c04340118016013c01a8041028e007438d853b037e0fbc3cc8401003a002c38d8abd0a75002e01a856f0e1a163c00e80412b62002c1d58057098634540e4400b803a002c1db839b0716027c020856f0e1a163c28883f100222f9c0e094d70476042408b80e1029e308462085110af613ac34385b90802019411e85ff16d5019620e8065089e15aa032c0652422077c01b8e1a817317146734011803a002c1db838b013e01042b7870d0b1e144402983f1006a15ec27581c7080e1004a3c844f026204f409d8081029a17fc00888391bed00460848011017201940ef8f5080cb1d843b387510f8e050403284a71d7d04c606c80d512da021c077820b15a103be3e187db03c200ca005c01d075254fc020801d0ade1c342c783a903922f9c288805309861e7c36393a70d221a3c04f890f258211940ca93cd039a0ec41f880350502))))) (q (q (q (ReplayFast.packedGroup 6 0xa8465a8011213e37dc01b81c1061e186409688a4806f07344af838b0195004e02080050a22132c28986c70be213ac10e801107620eac53981cd024a03e416e877f02a1004625f85bf02b630b429d8153088600440e083b702a210948d84011883607343b883a9068a0924009872909ba386a005c54128f2071c0e693ed25820e6c1d583a900fa037c1ae809f047231e4033800b0176077c01b803b029a3802005cc41013e03846bb8577100a201c0089443006e387a000c0050082163c2c9870b03ce4b442bd86e1009e052438d8d710016416c0d1853b0c3a18bc312844b089a0c0c2209519267600cc03f80df05c6243c10881f103ea0fa404f882f0cc22dac3fa80670a16077c63f87610eca4594393800121ae3712005c0050082163c2c992d1037a002c05f9493092502fe0f3804f0082051c0df92d10d9e0fbc3cc818d029217c426580bf243641c43a484330d8e117c2fb40bf809e01040a381e7037e4b4436783ef08021e62005c1e70b26010400292d1037e1b3c38d8147001653942e1812480171c6c17283b6800b00149f7800a814f4e24543836f080e023201ec0330f86303a006cd6f1ada124a002c005001600342b7870d03ca00f405383ad076a078c0e880410a7e1dd49058071085a100421492571146246c37c8d49036651e45aa880f165a107c07f40a7809e06dc08c403d80820014006856f0e1a002c18e83ad076a00f402781b1036e02fc75e84931d060234a988469084e1bd405383eb0d0a00c43ed403d83ca0104288803d08021bd45aa864f124203142388b2d0bbe06cc407841f0a2902fe0208005001a15bc386800b075a0ed41d981b701ca032423884211d0602fa064c1b7063a032436e81e50c9e10f425486f509020594342868b1446143c9bc84870bee11ba072c00d0ade1c34002800b0362203c0db804f063a032436e83ad076a07940e880412b22124c2ef840d080217dc467904f01fe411c0e8811b165a03944b1411b85b20744938946b0b8a195c0ff824b06ee036c24f8a8e81ff406c81280e5202102fe83886f480ef11ec9a58475291500f6342868b0a2500d66d083851e0100360f3800b8082002c006811b000a33ac006d3ed001600144949439008215bc01a803d18ca37bc2348445001a0e5c5f39551047606fc1d48179095e32bc0d2811f1c860cdca61400da8724fcc03b94d7001a0524267821680ef14dc8f8403d8d0a2d543864035895637ba005c005001600d4675871b0756072201ac005007a4e44494800b01fe4b0469c829d052a025c1d580350ade1c3418e84e1005e507c067403d800a00f49f68928807b002c055829d01fe4b0404b8035000a15bc020870d063a1bd4342868b0a1e3af4067400b800a002c49493ed19b1002e01a80050ade002c675870d027604f4017802d004e020c040807b017e02f418e8b55044200f200ec56f0e19002e04b8035000a15bc386831d001600740398be700ee2d54a36920b283e332ca1d92de803b0e5c1db81750039002e00280350ade1c3402081590ca22d54005868507e61f920acc005006a15bc38680410e9a05c4327806b00161bd434287e4806b00d400285a124f224a20a7c50522f100d602080050b4249e401a8ceb0b4214c429980ab07564fcc3cc414d808e1d843b287510e7e1c9a01ed2df249500d600285a124f233ac02080050b4249e42bd84eb006a0e6c1cb83a9037e0704a6b814f1842042401e81df0ec21d449f2811f83b63b0a01ecbe71ed647146574035808200142d085330a6249e41db801d001a30ac12e8cbc803b10540f04005808200740028593160a047c01e803507562f9c9f6814d085a14fc0a381cd09122b8c245922702a10536002801d0b260104582811f007a0eac0a68117822e07320a6c041000a164c582801d023e00f41d593ed27e6051c098c59102a1047e020853b02371c6c93c81c7022f1224288403d808200142c9856f0e1a1bc4582801d27da1594233803517ce1bcc01e839b022e55446898150822f007402080050b2615bc38686f1160a1bcc9f6803d037e159423385110842103407dcc5902a100f69f6804127e60edc01e81cd091203b4288403d876e243c020814711160e8492b8546806b01040028593160a00741cb8a790da64fcc174818b006615942338444800b00d4002870b0aca00f4905801d24f21bcc0209533247210a40a0403d800a007401a80fb07560ba42b7803d02361c6c08b896482371c2c08d403d800a007401a80fb07560ba49f9870b0082009453c86d3031600cc3e195c1007903ee01a80050e1600742b780fb026214ec2fa927905b2193408f8ba10aa615f40d08d78826303ec01a80050e1600742b78131075242c42c280ed061e1e44ac88910826303ec5f38035003a001438586f300820edc1cd813124f2482c1b982330852446c0a0c5ff02a104c600e800501f600d4385856f27da046e2c2879105b103ee01a80050e1600740208025072e29e436993f3076e0ba48d5818b0f8600cc01e81752a6e111201ec6f3007a0efc28786c70a8d00f61848564806b001438586f10de61b7400e856f008200d41d883ab01fe00f40068fd3012a51e414080b105b60a6414a94a90ba2515485b813103921c6c16c9099034603ec0e9811a8263001437886f3006a03fc020801d075615bc01e800d012a) (ReplayFast.packedGroup 6 0x7c00480b10d2218848fe870c801318ac2d6861b281e02dc15380c901d6011c6598ce119fe04c42f98131001e32fc6378c3f24fa09140048157131e0f4c00a4107a4fa265205bd40f016e041c02380b1003e30f43864107a81e32cc315861b0546007c6248ce11a6a33fc6918cbf18de0a142c081a5134102dea07801f0d22188405b804701621c341d48702816f503c34f8cb30652017405b80fb19fe31bc649927d130502de04b8126815b33fc6598cef197e31bc649805d025a091c0864089876250c44ca8cff197e018e1458c3e80c30184a0a93bd285d01860078ce11a4634b49ff90ff02be225c621405f8b5e16cc11d941a808f1a7c2d685b3008e088a00fc593003d0126961855a803f163c00f4047824a0c9200fc70b0b2e0124a0b801e800f003c6918007187d007e02480470e8618a434e85b30b62032408c856b0ab61a9408e80330112503c6598d231a6a007c6284049808e01240aa87430d221a7434f868912e615aa024c0470e8618a434e80c90ad6156c083805f281e012489f83b102b501260648049001e33fc6598d23187e33841448455016d017e3a1869f19a2371c1d88324808f01844c680610236003c01d86910d3a18ac34f86970b5a186c2d785b30d12017c024851300c602b42fb8fdb07620c8ca01804702821c5c3a8813d0276020c084919f18fa32cc9f28c86815b0184031862b0c360a8ca02940f190e227467740639fa63232030c6910d3a1a7c2d685b30d12018426480fb12e615ac227806305aa3f6c19483b1286204d2031c4c90236003c1e5869f0d12047c0318325281e27540564063823e132408d800f22da503c03180ad9a5a32cc637812b1925018608c811b0c561a7c2d6861b0b5e16cc02f8061015a0b542fb8fdb01560ca414083b12862500c08a815d026902b634e869100c2144c04b81190af61884314869f0d2e16b42d785b30d12503c0b6832502e2088404280ac82e3003c1e5869f064a1a244ea805f00761a4431586970b5e214403f919f19fe32cc63793e3034a34020b6d40f00be046408d857b001e00ec2d685af0b664e9c02380630e4e1d940ef8c6282cb1a243f441278c564fa4093415d996606946374127921e2142030c69d0d3e049c0308c8c82b71a7c1949431137205660bf89bc82ab0d1c646415386fa0afa0a6c92f12860dd48fb414199de090c66641358b5a16bc4e289c7220e2722098c2850512309a096c15702ba317a022c045109e3322095c4dd07ad03ae02e8c9901d63092092c00f0796186c2d982550e69047e02e8ca701e6326208accb903da3312024cc810091012e08a8ced1955011602580451895046e00784190836347a08cc7ab260503fe07f8caa822b05840af8c9c820f18a42d985b103260f6a024ccab02aa31c2023c049008e31ca07fcc37034e33da07dcb4318a632240cf8c5681f301c403584b481db008c036813681cb07bc3bd40e182da0d448b340df8eba08da066c111128d032e34d81232b6903266178c25193e06a462b40bf810602141aa40bb8c0a2a1a008c01107a902e613891e2816b1e7455640a5945208b4544409f989a0652034d13d2021019e09e813b00f6515a032cc671a9e3ada02bc3b3125101061278114806f04ac576401d9fe23bdc0d08d96802735c44ec88a880230abc33a4005a38a12340fb4003800a01048368041000a417400983b5002606cc00081e303ca000c05a920b0eb6124a001c005002200040208013036245dc0d980030a220c4400e8cb5275500760008013000a010400891770362144418883b30de2524c26585130d8e1bcc9f885f70ade063c0da82d9026a1544001801d14ce44cc20f401d83e6427c18a8a1120520a1c00e89270afa1d1200eceaf066a3f22009c003000a4fb4020801d0026170c68881508027000c00293ed003a0eac02093f30762063c000856f14e60b640988012803b0074001800500224fb40209177000251b490592d501da0edc0e085c3092610040a0401d800a0104008800327da1bc48bb818f000215bc16c801313020edc2e181bf0a22524c21080fa80271e442c2401180020072001c0050082000c07e801120b618a4220401180060014000856f289a1584386400380020104002856f0e1a45dca3c93f71ae2004c001946d25820042009c71b27da071a001c0050082417400280010ade1c3402085f105b245dcaaa828128f21bc437984eb03120f3c96086cf00fa037c171890f037e0e6c0fd809f0a220caca49835d047231e403380a5188207cc00187170ea2004c6c380371d3a02e419b8f38806f06943c94013921e51e403480cc8023110482d4001808200140f38001030a4fb449481e70082001437092d10002429c30e86250c5206149f68013002200dc29893f70882155403e8bbd0c0232f201bc5a1090a1442008c0050dc2010496881e70002429c30e86250c5206149f68013009e051c0de81bf0aaa004429885990f3200dc645810700c900de02092d103ce1b3c0c24013aa3224a2008c005008200040c293ed03ce4b442d08def1251000600280410002002e9f6905c8003010427580050af64b440f3858f0b26000426585130d8e1444a49800b0e16004c00883ab00ad00462bd81e70e16163c2c98001008200149688511292613ac2b784cb0a261b1c00580130a7615441f885f10dc2)) (q (ReplayFast.packedGroup 6 0x18c205bc0070d45027e31b863e801f0d441a9893c800300042ae800f013e2824384855d14164ca442d905121f65404070409f8e12003c04f8ae7013e003c00080b10d6202dc6b940b1815a27d204fc00f0002027c50f89f30d8227fca809239135e1ee450d409f801e000404f86b1016202dea8080e12b8d02c604f86b121ce218c43088251012575450092392a02287406890db10ad027e4fa86a71de6439c4f4886110b6414491c90fb0ab227c2007c709001d02062fc8b5a801f003c04080bf000202dc91d9501006e02c40b3809e801f000405f8081016e2ee491d9329001e218205bc001014a02fa040c081000202fc3eb80a581a2000a040c0010d4e02fc2ae90e710c6205c0408bc10c6e25d44b8844f0af648ec60086591d160ee4a7986710a520292040c001017e020400140a58482149c4a04081a4761a9c873885b210e218c40b882510c215748c880d101aa12eca8080810662328c4048841014a436c4914081a47602dc04080e915d6206428b40e99012487c0d780a4810348eca80808081ab2d64a80837f03b903461788a7926ea0e5c0c391f10176185c1f18444814b2bacaef83b881032a2405283b880031c24000856b2926034400080d50ad603a46b9949307962c8c994886310c2216c41287e320a2111ca7284910cae199c37d90f901021abc4e88391135902064f4808113e103a645a856a81c30e3c49a40d58e1200042b5857b01ce524c068c4cb0a222af495640c99a96265c1bc899481774e6c05d40b7870e4532058c3cd1829027e3dc8b8281033a2c2788b70807f0e5c9ba818b013d00369c78b7080171a9c873886110121b5432c832f077100060058001001a505c09480810ad61c2450f89e713ea4ca435f80b110c6218450c8111104a1f8c2e7817b062e28041958511143a0fc45b8400b800200342b585f1016e002c446803f164502de2f8812916464ca443087e30ee605ec056c167139d000600694170ad615ec05688b50002044c23c8511111a1f5c1f8932910c620945b8851702fe2f4a056c56b0af61bdc45a800101ce223401f81670a2e1ee4a728036807f4ca4430885b20a2003e87d86a7011d0036007800d0e120204056803f1ae502b6006800f0ad6020401f8b230d4e4ca4430885b20a243ec05180ad088e199c24893ab0806102406c80d5035a0834043835302ee0c9c0de83bd0d264ab2007c00d0e12003c50f89cb00931fcc994400f8ad600346728049116a2c8c994886110b6414400784cb26f202b604790fa801f4ca442d905121f6218440487eb0ee61564007844729ca199c26d84910972147ca2283f1066a1402055c3071cd5003e4e3851704b653944d9400d810215ac2bd88b50002044c44680ab02a251e4aaa81cb001e04140c6818925e60032055c3a9055621ea007c2db1862307c007408f92a6156428b4089818a517403e80aa807f0bc425e832504aa0ea401f90cb2736187c39a40818ad6023c04080c90e1215ac044865b016202b405b4081a82e132c28985110d8e10942ff905d01024b0a064c709017f15ec07340ad800e0444370888505e20c04056854f2586154435192a30d9217042ed8368816304ec9f684d32559023e2b588b50192023c384856b1ae62c8c672865b2652218c42d881720a2015416a94e520ba11142e19373031a062444185f721f20e2c05883e70b2a084c0fe40b1816202fc1db408f916a000444685f709961c4404785ff031a062421290c918661d22064c56b116a15ec08987090112196c05bcb23016e21a499440b781122c8c994886110121dcc8298988811f001c08884cb0fe214ec2ad832b011d02c68d89063076d02b6442854f0aa2001c83e819107824e6c01986c90bc20f22055d47901860314164802901a1023e1ae84408113287c50089e7030627d203bc0e12799019e255807680c715d41e3406186f203a202fc57b1b7901762928b72803f0dec00f400981060022025c669059901263538b12808f1c2c4fb40459ac6072a01dc3971a41007e3e98904802b15ec271400f8596190a004c0851631001e2d785ad0bee34cc31093bf008e0ed4a078049008e0024348869f002a02c489f80070762312402583231a6a0514563876f008a104c0a08cb300ba003c01d87270eca44ec0ef857f01fd001e0238015016244fca0780490012007c34f8cb100be012c191806719661dbc0a0801919fe30fc0d3800680bf0ec4023c5ad002a02c4030940f07660eb40238d5d11ee017a023c01500c2007c0048707011e05ac45883b30162503c02386910d3e34d41918cff028a0532030c015016201846248049281e007c03194351965018e6708cb3187e0fec67f40618092503c004801f00c232ca024c009003e1a4434e8535284e108ca0b8518808f0024314869d0091005600f81650acd002600483b5001200540588063281e011c6708cff02621a7c05880470652000c083406381621a7c2d685b304060ecc1928223281e338467f8cbf18de324c142819f020d0056004801f0d221884636870c8013002400a80ab0192018c058913f14060222031c01501920024055869f0b5a02b40eb832528620aa44e28995139233fc031897c815b0ec400440ab8c4218a41a78bfb0bf9005600485ad0b663f6ca07869f0652003c1e580150156312407d8181076250c444080ac802b) (q (ReplayFast.packedGroup 6 0x57207bc58d20d9014602888af0cb606d40bc816d038e03dc444818f2262224a07bc16d036a05e402888af0cb6013443a80f710f230e443e41c7915e4fcc0f388990ae2224c2f88c0682db06d40bc805102da22ba0dac1b5072e4e220dac051180d05b61cb839b111203dc0ae40518cca227c32c86e500a201340b6887d073a183c33682c905a621e416a82770dde308a0b6c66510b2227a0a1c14302da1fb40b4877524ad05b692b8775099e1a2c92b911b0d8e199ca7b816d092248e400b861d0f0e07c42e892a282db1a6434592572236199c95188f5087a192c24d80bf0586061a0a1d2570862446c12886c70cce53dc299893d11410506383806082671b94030411b88ae1baa05cc1110b2a02da052c65304de02fa041c04d00a635bc6ad80f880c31c2453088d5073e48c43428e990cd62984384803f0dbe02941568c6501ba04cc0da816d038e018448d95cf01a65524042824f213e12d42279327023605040018da5028637d2030c39f14c23a640e380dd24621a5438483b1076a0b74a9f81cb15be4e940bc808311ea0c946ad90ab1a86098403080b9047d071e06e91332b2231541da808315bd05b6530839f0cd63a649188685014a319406e81b502661b6c0a9816c836b18cc3048d29122e12a46ad9057276d054e2eb8823106a03740a994f304c22d9a0a9c5a70cb2175c4108823105220d4aab4133814a31941cf8e99007e145c32c8133149218ec2eb8823106a2fd4a794133873e3a6428b80b98c6e1a9c5bd85d6814b0e7c74c803f017218ec09982d702a6029428b4153817204cc0a98133073e3a6403c816d82fe2f420a9c2d70cba0df46114133817229841cf92310d263a6401f854b0c761a9c099851715960bb4132837d04d246940bc885b255a44bc56a93d702b904ce3538e8b0a422a8417683f92bce054a05cca61188e0e7c91886951d3200fc05c81331556289c56686db05da14840b681a524423a348d3835120c105b657486590bee2b9482587bf09ee0b42099c39f1d3204cc28b817f157d04ce53086590c6e1a9c745852d0a4214ac46b88d907724aa4872822910c64f2440b80f30ce102e61cf8e99007e02e428b822d0772086a05cc39f00f205fc74c8bd105da0e340da815e80f30bb41c682670cba577486d822d02f21e6c413813f0e3e54e40e7403f8cd6449c0998079017212849b08695074a1c2446a91f11d320cfc349816d007e000a0b6c6370d4e26bc8738863104a071c86d89fc817319ac89393610d2a0e9438488d5026601e48f88e99067e18dc05c921d02f2071c0b681d517b62b2c53584370da1075624f8d6a838f14840a640b9800626bc99488611012218c41281c680f319ac89383a50e124d8434a88d523e23a6419f81d5000602e403c41d5935e286c50689a4817319ac2509127074a1c249b0869523e23a64349803fa196487430f827b01721b4c2b3843d0902415c24d804d007e10fc30b407980f22acc5298a0d174d01e6304921d02f2127c0ea843700f22b3435c8a6c83ab2ffc0c48ad683a7092433940438136010a0e3d0db194a271a0dfd11b24ae0bcc8e241b58c6e1a9c1bf8810834f10dc03141a5800605720cec4f30afa0cf20cbc42f1295064e01583c5199506466a989a6831319746a290da830f199c88d80bf222e33c20c0c8e30ffa1f5430a860d0f4e0d92064c21d0191056e126815a814b152486d4019803202920bbc42d258905d6027918e814b02945e4818102ee2d42052c18116a225144f688d500060bc40ba8bc728fe0e5c05284e482eb06045a889ed000605d42738a5a82eb05d455d839313da198c30183870a790616291802482eb05d40c0922b16a106061ab82d90e0e2f1c46a952715b62aec5e287c50ff505de46a801907322514362870f000603c20bac00313d905c6265855f20b505460a880e682d705b45cb870b02d505b6372816b0af61c2407389e0800300042d0416b82da05ac0b881790e2905c64f0816d172e000c0b58bf1167e0dfc0ba8a4f0c8a09940b882ed04d105d64f0800302da2e5c0b58bf1167e0dfc933885b210e31944168ab082d727840b68b97171e05ac59f837f09a227840b68b9702d62cfc1bf8b8f02ea2e442b88b99073e3a645ca92670cb23a2c176857d249d05ae0b68569171e27840018b91172e0e5c91591e51562293c1c390250ae22e6474c816a82eb2784001817902fa4dd459f417182da1a9c5cb416d93c2000c0b68b3f072e2fc4272416d8e0e059c5cc416b941a2e520b2c4bb0ae20a3a0afc17f13e1057600589b702ce26a2005ca610e0e0e7c74c800a82b712344774157a2fa15d426084fc82ab267c4e08a05040a326a0a8c0030572044a0a7c2731b550326064835a829b1a9c9bd414581c226dc1c689dc82831b9410e80c880671e1c8488032827b4e9419240cb8196439a09dc167169d04d60b389cc80031c2c0004131958605fc556400b936a26b400589b2825b205c04f40cb854a218a000c5930001001e00380ca819b001c066412b800e053a093c00704fd04960038b0c823f001c4ec411d800e083a08dc0071a7904660038736822b001c52240a1800e0282086c00708c5042600388c4820f001c1494105800e140a07fc00725c903ee003834a81d7001c163409b800e026a074c00706350356003931281a3001c98440bf800e) (ReplayFast.packedGroup 6 0x35840cc8ea0815335840d08ec2806b02a401a8c2903423552054ce0f1ad204a405481a90069074e6b08da9066a365a0c5c2f50645022e68d90f880c3022c3b980611401022e383808a81771b4c05d408b8ee6280202ac055011612ec2d286d90b7502ce00189dc8117000c4e54055800627d2023c70b016618d41868047011600642b8818b221e21c439c88170d5216f4a8e805483170c34023808b003202cc0c5864f089e15c431a85a50cb61b5c47686a91a0a1354438886d186a1484296852b07961ce441288172226074c2de867100aa1274252945916e207d421a843908fa2f847e98937183225320fac82b0a8a0a0c26288bb17c1062e00c8919025d02ce023808b0e1602cc101812e8167011c186808b0e1629e400c857103ea00940c2922b221e21c441288170166057486d8393041502ce04580190ae2443c436911314f202cc1c9820c816748ac1cb86d326ea05e40c593d501662ada106c08b0ae2443c4388817104a29e486d820b872e1b4c05d9375009a0f8c0bc818b11ce12dc0d788c30792178452f41f593de0e5c0fa4203861a246400c41558dae1ec44964047861a1c1c1cb86d3017600ac385801902aa0c74012922b0aca020c0b685710ae6011c857884b20a202cc11841558e1600640aa830d03ef15c40b641558e16055400c41f58006479430b937482ab14940fa839727360db48f88617000605520fac2f10006011a0c5c18b0106185a059c3970da602ec00180b3218a111200dc01b268d002e0fa80d71542002c556910f10de202465641f583ea2a9406b8aa10ae607da06bc0d703ef2ab4005c00b03ed035e0fa80d683fb06dc00041f580161c2c55540d7954a2a7c355852503ea43aa005ca9f02c62a7c06b86370d4e439442d9051001643ea06bc7091559032e0a1937880170e2c35580cb00162a8c06b81fd0a2e156441a886105de2fe454e8aab0ac2454a0fec0cb07163a620fbc7071555002e065838b0e12523455084e9215e2e7400540cb955a07f455280d7154607dc065851683fb07d42928aa1097215cc57c886f0fd6202427f40cb955a07ec55281e7155a1b0455081430d56000424e870b006e18dc06541f783ce2ab425d86d90d56156441a81f70a360004385849d013e00da0fbc5a719521b2c19c929881af1aac552838b03ee1c145558e9901ad07de5528aad03ee044c07041f78d564b4454e870b006e45bc43085590b86145a0faca9f03ea2aac0fd8aa301c2000c08881f683f71aac36b8499065a1cc20fbd5430b862a7428b8639093e16a20faca9f0d621b9c5fc8aa310c2216c82885c3011d07ce00c81ef1c1103ee13680fa83e3199c470413b82ce28f2097c12f02822e32097c1f1155e04ec915812e83e304bc0f882f10dfa21c44378817035e29342918b890c6a17220f8c5e915fd07b6001874a8277000c4ef413382762f040ef8133177d077e3838bc1027704ec045c08b03da2ae40a08bc10726077c87d41ed93d648ac00141df90e2205c0d78a588117139c00189ea80d71c24035870b0a363a2c50f406b80d6163c836406b80d61c2c0ef86ab0a361b2c5048baf109901ae38581df0d56146c0358143143643ac3658ca9109a0ce4a5e406b8116077c35585330a6201acae3408b9506022c0bf81de83c319bc01141df83be1c244fa41df8e1627cc0ef851b0d4e43aa0efc5330a6202b4035c0e100d643ca0a1c40d028507762c985970b1e000205cc853215d005600a80b883b700545344001802a00020b8c01502e100ce00a8032801f005400740bb802a02ea0ebc0151385004e00a801281df0054077403d802a00f20d6c0150359072e00a88ce832b005447e40c1802a03020bac01519d1053e00a8d0281c700540714115802a0452086c0151279042600a810c81f3005408440f7802a0c4a076c0150abd024e00a8450811b00544544087802a0cc2041c015109101c600a859480df00543ed406d802a1f0a035c0150f81014e00a8798809f00543c3404d802a1e0a01fc015010d008e32c8b71266e19c2010c015087a42dc05288e1029d006e2e48834802b0134029849300da01ac0378071010600fc00a804f01f245dc9c480930035005601f8083002a000c07680f9011a0f8401f80f90106008c0108561032a4e22046c01501060232076c0030af6044c2c982c480a34674376403f807e013e04181e727e500fe01f8061009e247407c843d0106014c026908b271205e4472404f807e018424e8053009e0144361892512261444485851d120d014600a837f002a020c24e926710ca1c749f981cb03a20c7c028858a807f00fc3864093802a0236029804d000602348654083893a01b4035806f00e203b407b80f903ae020c00a8003087a014c5c381790716063c0e58557002a0c7c0498993124a23a44ae86370d62451a049c01502ea24e44aa8093120d05d600a851d1216236c5bc896681ef15ec0768015004600841cb8195022603dc0ba40ed875a03b400a853b19d611b49fb41d7872e006a0eac3a50225072e0368053009e01c429f8510838f196c69741b5a1061bea0b6cbe9221d01460f785211271005602888a70e0e00541cb8c06802b014445380150e0e301a00ac051114e1c1c0e3816d02f2063c44993f303a2079c44c8015112105b602888a7061a01b4035806f00e24dd489a887f0bd2)))) (q (q (ReplayFast.packedGroup 6 0xe400281b9036e06c40f383b503c60794246803b049e4c0411980310052505c0a7403b891a505c190800301d6057464a82b3007608ecaa880a0807712342f5878d01bd00e60dc81b7076a078c0f28039007e1e04117824b0076012e0a4866f01c60b3c283850d04f201ba01dc1b9036e30e40d89483000a079c1da81e3029601dc013812129460504001804b11be4ab40f64039837206dc61c83b5276a06c4a41800503ce078c0f28085189e0ecc01d800301d61c6c0258053007202860f6814b02424ab201cc08512361d64316803880a74e8c4c284df11be0d6406485eb24e2478c04886dd0dea4364068404b9c0e269a01dc085189e01dc38686dd03f200e69da866900961b1c20280a1001201b428740058766001400181e300ee06dc0dc83b5007206c400281d100760504001817105924dd409f805301563ba46028eef1aa2374c124800b06f61fda055c00326ea05c402982c9033e02ac076911b0a2e08b4a0b891481db000c9ba82c9015605f40b3807922363002055c00b02fa059c56c405385923bec6f88fe91f9e3eb41588249001605f488d83dd14861fda01dc00500061a541e84039800a000c01c803b183a4c9a01dc039000a000ca0b832506421a84125848d213e072c004829a8073001400181e300ed00160dc81b703620ed41d980ab000a00e49d281d7007500e682d84cb007618bc31280ed059e12349934005800a00e201dc0eb0e36056c0298c39091900e61d981b903ce078c01c8ffd202600ec075807780ee04f201dc2fd060e1c6c737403982821d2a002c0ab037206dc0d881e7076a07940ac8039187212341508005206500e60f281e3076a06c40db81b9015600ec80983b302b6505c37f832506421a54085848d23f600e20adc0eb0e364e8c029403ba6ea423401d87cb1a2e22aa0acc141014e03c4077c1571ae502ae0f380f1037206dc0d8813f076a0b240ae80ef028202ac3a5911b014e055c4ee8a1d05da1e6a0abc5711a8102ae0d881b903ce0ecca0b81d701d641740f985351ff202ac807415593a601e4503408d811a248408f4143881a050c24981fd0a2105461a98351007d04ae127824b064503ae00180f8814309e405080eb059d036e7c68f8306163fc204ac2710256027c138944d03ce0e5ca8291f1012a159c06d412b875a0dba06dc2f105ee0be407e827106ce51340d99473022a30e46ff80db03490476188849a813f04ac08e809f029b079c386412b82561c4a096c1dd0e1904ae1388add054222b41d4836a823b32d41cc954d23e1046624f8113826a279a082c40d0286144207cc0f902b226e40828047139104163538159137203e44e0814113961cec87389bf10b6414487d81db01c103e607c80f1020a1a9c0a089cb08a6439c74588630afa04b207cc113137a04143538141139615744dd91bf10c6218442d88251012414487d80f9137e132c0658961138d044e4de906d137e147c08286a70282272c07c90ea820b272438581050ac226ec07889bd0282272ca9189c5004a3302082d06d137e05044e580f10ae605b44de40f9a9ce27041c5881d071e26e207ac70901e103ce1f8815681df3eec7f082b11bf1035631a8154819f166c70140cda43a1ef2021c105008502a62b88180814b00c40f8409f8dc60ffa04acb8b008d01de34d80cc801301fc00440718db21262026c04d01f1019603281a880a719fc463403995ce37548a5403590aa04dc01690e10315008632980208067196c31e91e7087625f402c814d10c6218442d841b050a205c4049051013e373487c80f302c20c141c98038803b00d400e8fd328f2025407a8003022201dc02981c903ce00cc78590111d9640c40cf8e6d00e2072c1a88215264e0352038c4a9019e40b4214819d205d00ce00e8fd3006a000c02981410392078c0f3907b00663a4478a80dd012a03d4a3c891102a230ac25480cf1e1e10a42be8f108067007401a800300a607240f38071012a03d4a3c80331d86409405281cb06a20cd47f840a58952033c80d8429033a407a038d2fd28f100ce1ac801d006a014c7e9907b006603741c9800a80a706dca0b8cea806700d40e48359033e01dc001801d1fa600d483d94790ca600cc0898071014a478402983af02b502967e9907b006601c408880a501aa30c4742823323f625da052c69501ba20da038c14112ee0cea019cfd325b641ec04a80330a22146c0388741023101c63628e8b170500ce2448111012a03d4054807102563f4ca3c843d091e029401980ee823301c400a811d00d902a61df819280ef000c00e8fd3006a41eca3c865301ea1b7c3708c911a1226ac67e8359036e079c0f18077179a289203bcd310dc21a64347862d23ee1464289875b076a1362029d1e105824bca01ac003003a3f4ca3c865301ea06ec0e1839b135633ac21e80350152401c91c82fb25e600cc288849102de10a4313850900a60a8a019d479087a3f4c329809501ea123c85d8119006601dc0c540a9a8f2122425584a9284e144201ad479037610f4675839f012a03d401a857b018220fc6358cca803b336400e81bb036e3c2c7488335015105461a883351ded02a61d98ef6803b007466c403583aa054200ec3ad006a0ecc01a81b7003a02a40e981a1066a40420d4cfb900ca3b2c19b8ffa806b00d40fa9417035107d609f81c88353) (ReplayFast.packedGroup 6 0x127c00980210012008c47a874f003e316c6da8521063a2faa00fc017000e02bc24f801300120c34383802120da0c7400f40239b663e5406280c300fa00a418e821e8013001c24f8017015e004c140857b0e0e113c186800911ea31242b281770046017c6cf837b16b22d94ab987cf106a21aa011c49f0c8e41742e1817900462d642d48516804702bc1bd82651b3e368c832857f0ef90026003857b089e159401186f10026001c24f8017015e191c140857b0e0e113c186802d1b3a35fc6c6837b016a2d6400181ef0b5236c428b853506561b1c18b8009216a1612011c007093e005c05782810af61c1c227830d076a51742c285f51b3a512c1bd8db103de2d62009c007093e005c05782810af61c1c227830d03fe004c01680231b3a36341bd83b516b216142fa81ef289636c2011c007015e0a04383844f061a23d40bb80231b1e36240f7837b16b1008e47a83b11bd2341c16e90f7006a000a009c02303fe001c24f801705ae0a14009402da4e21d343a788c90345004e0038017015e15ec383844f061a23e40988281073602243a2844711ea19bc00980dd023a2b7a011c0070af6113c01186490006159496c4023861a001c3838017005a127c057844f050a0a0401180c50e9e20bc80e402d893e02bc323867710661f343bb94f108b22dbc30a8c08804707fc14287451b4236944179464803f2ff45be801f06f609940be87a51029008631c86a90a9a334c306881a802f001c22780030042194425192db093e18e42bd8707061a159400b8023005a1aa4a91854d03fe217456181890b862f4a016c02d179e1764a5293db0c4e09cc0178ac3113606245e9402d8b52305c2ec94a527b6189c139802f1136248a011c65d01f604c200bc007089e15ec001802125b6159424f86390e0e0c34011801702fe2d945be957327b620d4480800a802f15ec5e785d91d1a4884313862f292610ac98a80168047127c31c86a92a462edc8498853102e111c45f86710cba2b0a010c707061a292c0bf8a62800f1c1c18691550e160084018803d004200c4003830d063a021c01d4007805a00f435d80190c9e1b740bf89f514c605f41bd82650c7620543d187a5104a205c3fe93d7176e10f40038bd32bba008c3378ac2807b05fc5e7402d861a35cc0bf802d03bd00c6010830d16fa2d2c4ee8031005a2dba018c30d0d761c2c5bb89dd0c921b7401883e1010e2d6452581ef087a29ec3bc87f9101a20d431d8541007a25dc00385170172283441281e101ad00f692390e90b0e12740cd8199226604e40054031861a02ca010c30d00421c1c5a5870b061a00c45b786d916ee02cc5ac81ef09760102018c30d0aae02ca010c70700420c348aa4027873600c2010c03d0042009c02a81110ac600641868d7302fe00fa020c6a9215e1efc64d884d05ce07fc3f094e3065100fe0be80550c6a1b6c35485a512b6298c132837b05da20543d187a10f4a1ce440488410ebe42fc2de86cd19f6131420d81ff04020d0c1a6832117c204a40d54021807a009c02a8635061a1b746b9817d02fe03fc561882d2bba1e845e985c905ea199c34a8020807b0c342ab803b800635ca016c5570005009e0bf8132802b21dc4384011887a03fc33780dd00860714a0b853b08da4e8405e84950ada55242f280d2800f03dc0c340058282079c0038003075a00141da81e5002203c408290f3011a246c632954904962c3c0c880ef11bd00460f38005075a001c00180eb028203c40ae8105002a1c34008803b02aa35cc38080ac802b00540a081e722ee1c3200ac005020a0504003800307660eb40f38015004e20749cd80110ad208ec032402782ba03c40a28113023218e448088351062208c82890fb141d00560028105075a079c1da891b2b220214238401190be011a003c141002207440f3814d007200f436e83b3075a00141da81e303ca01046b9800702620054191832503fe3e7409b81cf005a009c00e86f300ea10f4029851109121004605848f024e00fc087812480a7146c3ba853f0852326c91b8c1100f22df200ac00503ce079434a86a105e60bd4289801502e5001e48d9549124219bc06e812b000e073a020c019008215c409986ab03de44a428b8a971952336c00540418cb6443c9c588710266209464b851b0a220fc45b88542807b053436e81110766078c36380e9064a1a84065403997e2011a018c66f02a5005606c803c8023417400284cb031a1b840088519080e0052008c3b30d2a3e741924005807206dc0dc83b500620b2400281b100220504053814480771c1c0a285f1008d004601c81b703720ed401882c9000a06c40f3800326ea0104383891100a600ec00883590726446c28b8a9716b1014e005838f026101060a0814c8077354477382b71b9d00e60f1814b0072000c0db81b9076a00c416480050da605040a2403983c60ecc03b4031837206c41da81e500721234018803b1d32451411d82fb0bd61e34075871b0e0e0a8406484de807700c401c848d000a06e40d881e7076a078c0f2803b047608cc1278041028a000c09583210d361a84029807703164c9c50985c51136297404d4053891a0c8411b8c4511bd01061b786d30c4e09f444d814a807712342f5878d05422e92018c1410072123400281b9036e0ed40f28031012a0a842f58041282e0c8400181448063)) (q (ReplayFast.packedGroup 6 0xdc16b801f82ce007a011c15d05ae00d2010c02105ae008a00cc09900324fc45cf89288093050400ac3b1000e0eac02480170da6005402c801707564e6c0a58ae100c90056024801700aa19e407c83ab27360b6c3b4801480b3012400b83ab27360ed4570805900b6030202cc049002e0eac9cd8ae100aa02ec369805907560ed4000805b82d2019202cc3ab002e1ad48f886950cf203e49cd86e305aa127402780a5002a041c32b805b00b2009202dc0290c6e0eec994405587561b4cae08137242e139c35a404987560ed402480f100d6000402a9417022d015602480f100d60ed40008a73021a094c12c801501f101262bd8008808f001400b4041876a0252017c57b002600fa00bc061002e050402886a7002201040f3802f02ba0e4433190f910de2024438881703ba18dc5ae404181e2050402883ed016100be632802f0067059c008402f802205044d3826500aa009401786a700ea46940ae885b210e1e2c40a402f828200bc01980f1002201dc1be88b8806703c40a08035134e0fb44cd402f80ba03c2008c02f006601244ee8047093a196c0208010808f011c07881e700662734017800100d6273c0c180608067011c01980f513b900ce02380f1095600cc4eb864b00f2079c000806b03ba019c02d847e80f3020401d80f9021600cc4eb89cf008e03c401780791d1a48848d383e5236100ce0408033005d020601786a7008e03c4a80814113ba051493d404981ea011e2bd89cf02c600ba020c077008205040b38d728083010401d80f9021627344e791bf10c6218442d88170fc62024828804900c20504023404982f6234ca22404793ba196c87c88090d4e42bc31f80f1093a050c047403b80ee0de401d89cd0b46273a01dc2fd008e01dc1bc80490a2e050401d8637139e1f6403cc66724760184a73810913a501de0a0805080930d2417e85d3009200a401d80470d5a4eb4113860f045a0572014c02900f2059c017865b072e01dc3dc80f902ba0d249ac859f275901e601486ad01f201de37b80510f72343a03ac28100aa00944ee86a708ae4692038c1011bde12cc0a8406f83ba53a2036c0b72762472c2e7405f8af60e9a025ca7d009501763118024800f001c0964055800e452a029c00722a101460038ae6808f001c0644043800e033a020c00719c900de0038036807f001c073403d800e381201dc007198d00e60038a08806b001c4d24031800e27fa017c00713b500b600389f28053001c50d4027800e2792012c007143d008e0038aec8043001c545401f800e292200dc007142d0066003856a802f05046b9401581b634da003c70b000d004e0ee906c802318dc028400d886210bc000400b828200263868007800e000c00440078072001c00c80110aae004c0b68011002a001c2ab801303de1aac00c80170a2e2a5c8758ca900160e2c113833303d6003200bc007003215cc0088557002e170c0b54017800e00640088557002600542b981ef0d56548c00386dd0b862d7c324801700160e4c87540178cce111c08f8607008610240d6401582ce001a009c12f02ce006424f86390dae004c2b98b4d0b86145c0c480270015004e00c8015221d0046003801900121b74009801703be15c42ce858910da04bc32783e101fe04ec115801b01ca16742b88589025e10f433780bf04ea010c1cd80dd000a00440398044803716742b88589025e196c0da849d28bd005e00386ab03de43ac003801903de006c00986dd002e192418e8565087a19bc02180bf04ea05b42b9808122662e1c03680cb08ce118200dc6ab0ae201c425d873105ce1d541a183250fbe538a00bc38b0dae17b402084b70d0212e406a808101960b5400292dd1235004e00380190012004c00b81ef003607ec1c9820880371aac00d84bb02ca238c54087e729f5006e32f85ec802f001c00c81df002e1674054887100162d4c41290db0c6a197c32a8517037e0392009c0070032044400486dd0c920c742b280870026196c09d81df0ae2167431d88710f0a005c054800b04c60b5c08182bd038e145c063849d087a061c4ac8b4d01ca03ca00bc3932635004e00380190dee004c11b8393001608241bd8571051a1672009c0070026002c05482088027001c5f491428013001c00b815d0cc6004c00480f90aae1c2c02380e1015a43e400d886e8013004c00488fb008d002600f870b000e03c400481f71701007e009801702ba007c0489542803f001c331839104ce43e4436907320ce05e48bf4013800e004c00b815d0cc6007c4cc82d7035e18ec4188d4720a20e444e6808b008d007e32880170026001c37b811304e20614070925913c5005e0098007003e04d400f801701f2004c012839513c62f5c1a485ef1331007e1758007015a001c38580f1003e2e042b0816d0ae63924030401f83ee03c200bc0070e1603c491580170aae055c0b680ac802f001c09a80138026005c01c8024803707bc3ca40178e1603c400b80070c72127c00d857300c2170c05685a902be145a00dc00700ba02b200bc70b01e2001c0b380071232274a009c007002e1c2c00c8639002627bc59980a30035005e003870b003203e400989ef268e20d440492d28027127c32d863912923284a9185a913f628142e18a14801302b4003c0070e0e0c346b940078e1600640038017015e0a042bd8707089e) (q (ReplayFast.packedGroup 5 0x2a000c00b0e1215ec01f8007282e002c0f380072896000425580030016079c0ee80010a224a1c6f78489039a0ea400f91a7064634ac66740078016079c00581dd19d6001c00581dd00be00240de81c10006004c0068073001e335c7a98057066a0f0a007c09d02ea01c40a885310001002600580130006003c0038011012e0022008c00b03ba33aa006c00b03d20034007c00b03ba24a2006c00b03ba03f4675807f00fa01ec61580fd0016025c0018013000e00260398be7008a0ea40ba4007801607741cb806903ce001c009857b071605049cd80bb0da600ac0028003007e044490e90cb23ca187c30b8301003208640068082800f15ec1c58141000a000c049803e800b05040048005001e005c003922b02ba139c4d382d70cba0e5c02480110c6e079c1db86a711b9003e0028017000e48ac0ae85cd0021001600a80330012001c002806b00020e5c024800f076d005600480110c6e001c6b98015003e00140358001245612740ae809303122872008c07702820094008803b004600f40048029002600e400d849d038e15d401b8030803705040128a790052199c1cb86d30176013c97d401189ce001e0088015000e03e4010921310b6414400d815d0dfa006c0ae80f9000e00849098863102e05040d789a6804303e401a802f0282009401a802102ba1bf4103815c804305040048025004e00a200dc03b0021001e0a08021005a010c003801b001100ee02490f2805b00540084021801600440a080f900360054021931d10b6414487d81db00420572003c0f9070600440a08015000e26747798195133d006e0088141002a010c32d86d701f200a401a86ad006e00c4016801b0b4a1cbc10288c110e2076464d88130df60bfc276872a805f4b2400d402d802200540a0804300520e5c07c8011019a05e40168013007100b635686d709821dac03195b9109618444378841005a0bfca22402780220e5489691350cd24e6c34686a1024605e402680270026032c01c81a70061003600685fe802701bc0a0802f031e004a01bc143020a495c88d84b1028e065a010c393008500760ee801c802b0e5c9cd91f120f6050427382710006010400a80bb0e5a0edc04f947304aa4b0417c86a10d2a1a3427382710dc6194c08a82a3259a10fc1f186bd00d90046010800300920042010c003007603aa008c141000601440758003008e1acc00880170236057406e80f70736246c0258b7e8027004c00b401f872e0e6c1cf838b003e35cc0298009005e00dc05a80210d4e1bac42d912f210e0d8427740378756001c7ec401f872e0e6c1c5803700aa007c31d8d4680ab18dc6a3803789f2) (ReplayFast.packedGroup 0 0x1400581e70002001c6af8001003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36081 : (runProg 6 (evenMask 217) (s36081,get4 s36081 0) p36081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 29] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6551 := (m.poolC false [29, 43] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h27 h46 h52 h56 h60 h64 h78 h79 h91 h94 h96 h103 h106 h111 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have good : Claims4 f s36081 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3750,Z7718,(R u1 Z4 1)⟩,⟨Z877,(R Z4875 u78 78),Z877,Z877⟩,⟨(R u103 Z1796 103),Z5831,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2718 u120 120) u124 124),Z7045,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z171 68),(R Z3987 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1076,Z5178,Z1076,Z1076⟩,⟨Z1975,Z6214,Z1975,Z1975⟩,⟨(R u57 Z2928 57),(R Z7164 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4310,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1290,Z5354,Z1290,Z1290⟩,⟨(R Z2213 u59 59),Z6573,(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨(R Z3237 u59 59),(R (R Z7358 u46 46) u94 94),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z619,Z4686,Z619,Z619⟩,⟨Z1517,Z5580,Z1517,Z1517⟩,⟨Z2463,Z6801,Z2463,Z2463⟩,⟨Z3536,Z7517,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3786,(R (R Z7760 u94 94) u111 111),(R u65 Z24 65)⟩,⟨Z914,Z5059,Z914,Z914⟩,⟨(R u68 Z1851 68),Z5966,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2742 117),Z7076,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4041 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1123 u94 94),Z5226,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u56 Z2046 56),Z6313,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u121 Z2944 121),(R Z7198 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4418,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1335 u94 94),Z5389,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u60 Z2248 60),(R Z6662 u111 111),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3341,Z7418,Z3341,Z3341⟩⟩,⟨⟨Z660,(R Z4761 u78 78),Z660,Z660⟩,⟨(R u79 Z1593 79),Z5691,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R Z2502 u111 111),(R (R Z6844 u46 46) u94 94),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3593,(R Z7574 u46 46),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3837,(R Z7833 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),Z5107,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1905 117),Z6034,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2760 53),Z7101,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z277,Z4163,Z277,Z277⟩,⟨Z1161,(R Z5275 u106 106),Z1161,Z1161⟩,⟨(R u57 Z2095 57),Z6402,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7252 u94 94),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4560 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R u27 Z1367 27) u59 59),Z5524,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2295,Z6725,Z2295,Z2295⟩,⟨Z3388,(R Z7442 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u79 Z745 79),(R Z4791 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u65 Z1692 65),(R Z5767 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2599,(R Z6891 u94 94),Z2599,Z2599⟩,⟨Z3642,(R Z7623 u46 46),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3876,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1023,(R Z5155 u106 106),Z1023,Z1023⟩,⟨Z1955,(R Z6129 u94 94),Z1955,Z1955⟩,⟨(R u53 Z2819 53),(R Z7132 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4232,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1219 96),Z5297,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2158 u46 46),(R Z6486 u52 52),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7310 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4595,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1471,Z5554,Z1471,Z1471⟩,⟨Z2382,(R Z6760 u46 46),Z2382,Z2382⟩,⟨Z3469,(R Z7476 u111 111),Z3469,Z3469⟩⟩,⟨⟨(R Z784 u32 32),(R Z4840 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1741,Z5796,Z1741,Z1741⟩,⟨Z2647,(R Z6949 u94 94),Z2647,Z2647⟩,⟨Z3708,(R Z7657 u111 111),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R (R Z7728 u46 46) u52 52),(R u1 Z9 1)⟩,⟨Z888,(R Z4881 u78 78),Z888,Z888⟩,⟨(R u103 Z1803 103),Z5845,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2725 53),Z7053,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z175,(R Z3996 u78 78),Z175,Z175⟩,⟨Z1090,Z5186,Z1090,Z1090⟩,⟨(R u103 Z2010 103),Z6234,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u121 Z2932 121),(R (R Z7170 u52 52) u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z387,Z4386,Z387,Z387⟩,⟨Z1302,(R Z5373 u106 106),Z1302,Z1302⟩,⟨Z2225,(R Z6588 u46 46),Z2225,Z2225⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7365,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u79 Z638 79),Z4702,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1526 u32 32),(R Z5666 u106 106),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6819 u94 94),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3547,(R Z7525 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,(R (R (R Z7766 u52 52) u94 94) u111 111),(R u65 Z29 65)⟩,⟨(R u27 Z926 27),Z5072,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u68 Z1859 68),Z5982,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),(R Z7080 u52 52),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z228,(R Z4045 u78 78),Z228,Z228⟩,⟨(R Z1127 u94 94),Z5230,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2057 103),Z6329,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u60 (R u57 Z2948 57) 60),Z7221,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨Z440,(R Z4476 u106 106),Z440,Z440⟩,⟨(R Z1339 u94 94),Z5395,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u60 Z2258 60),(R Z6678 u111 111),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3355,(R Z7424 u94 94),Z3355,Z3355⟩⟩,⟨⟨Z669,(R Z4770 u78 78),Z669,Z669⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5701,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6852 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3599,(R Z7584 u46 46),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3854,(R (R Z7843 u46 46) u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z987 4),Z5113,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6062 u94 94),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2784 117),Z7109,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4182,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1176,Z5279,Z1176,Z1176⟩,⟨Z2105,Z6422,Z2105,Z2105⟩,⟨(R (R Z3050 u91 91) u124 124),Z7259,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4568 u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u60 (R u27 Z1398 27) 60),Z5530,(R u60 (R u27 Z1398 27) 60),(R u60 (R u27 Z1398 27) 60)⟩,⟨(R Z2319 u46 46),Z6736,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3415,(R Z7447 u94 94),Z3415,Z3415⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z4797 u78 78),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1706,(R Z5773 u106 106),Z1706,Z1706⟩,⟨Z2607,(R Z6907 u94 94),Z2607,Z2607⟩,⟨Z3651,(R Z7633 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3880,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1041 53),Z5159,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1963,Z6146,Z1963,Z1963⟩,⟨(R u117 Z2845 117),Z7139,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4252,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5305,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2162 u46 46),Z6501,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3180 u64 64),Z7323,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4618,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1487,Z5560,Z1487,Z1487⟩,⟨(R Z2398 u78 78),(R Z6775 u46 46),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3475,(R (R Z7483 u46 46) u111 111),Z3475,Z3475⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4859 u78 78) u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1761,Z5805,Z1761,Z1761⟩,⟨Z2660,(R Z6967 u46 46),Z2660,Z2660⟩,⟨Z3718,(R Z7688 u94 94),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3763,(R (R Z7737 u46 46) u94 94),(R u1 Z13 1)⟩,⟨Z897,(R Z4887 u78 78),Z897,Z897⟩,⟨Z1818,Z5856,Z1818,Z1818⟩,⟨(R u53 Z2731 53),(R Z7065 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4012 u78 78) u106 106),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1101,(R Z5198 u106 106),Z1101,Z1101⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z6280 u46 46),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u121 Z2936 121),(R Z7184 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4395,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1312,(R Z5377 u106 106),Z1312,Z1312⟩,⟨(R Z2237 u111 111),(R Z6622 u52 52),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3319,(R Z7388 u46 46),Z3319,Z3319⟩⟩,⟨⟨Z644,Z4730,Z644,Z644⟩,⟨Z1568,Z5673,Z1568,Z1568⟩,⟨Z2493,(R Z6826 u111 111),Z2493,Z2493⟩,⟨Z3564,(R Z7536 u111 111),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3826,(R (R Z7791 u46 46) u111 111),(R u65 Z33 65)⟩,⟨Z956,Z5079,Z956,Z956⟩,⟨(R u68 Z1864 68),Z6002,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2752 117),Z7087,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z249,Z4122,Z249,Z249⟩,⟨Z1135,Z5249,Z1135,Z1135⟩,⟨(R u103 Z2065 103),(R Z6338 u111 111),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u57 Z2952 57),Z7232,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z462,Z4510,Z462,Z462⟩,⟨(R u27 Z1344 27),Z5402,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2273,(R (R Z6692 u46 46) u111 111),Z2273,Z2273⟩,⟨Z3375,Z7429,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z732 79),(R Z4777 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5755 u106 106),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6869,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3613,(R Z7592 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3861,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1006 68),Z5131,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1925,(R Z6094 u52 52),Z1925,Z1925⟩,⟨(R u117 Z2788 117),Z7120,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z310,Z4198,Z310,Z310⟩,⟨Z1180,Z5285,Z1180,Z1180⟩,⟨(R u121 Z2126 121),(R Z6454 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u60 (R (R Z3076 u52 52) u59 59) 60),Z7295,(R u60 (R (R Z3076 u52 52) u59 59) 60),(R u60 (R (R Z3076 u52 52) u59 59) 60)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4582 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1431 96),(R Z5544 u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2330,Z6740,Z2330,Z2330⟩,⟨Z3422,(R (R Z7451 u52 52) u94 94),Z3422,Z3422⟩⟩,⟨⟨Z758,(R Z4817 u78 78),Z758,Z758⟩,⟨Z1724,(R Z5781 u106 106),Z1724,Z1724⟩,⟨Z2611,Z6921,Z2611,Z2611⟩,⟨Z3675,(R Z7644 u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3884,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1058 117),Z5165,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1967,Z6174,Z1967,Z1967⟩,⟨(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z7143 u52 52),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u4 Z352 4),Z4278,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1268 121),(R Z5330 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2194,(R Z6534 u94 94),Z2194,Z2194⟩,⟨(R u128 Z3196 128),(R Z7343 u94 94),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4645,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1498 u94 94),Z5566,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2404,Z6784,Z2404,Z2404⟩,⟨Z3493,Z7501,Z3493,Z3493⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4863 u78 78) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z5816,Z1765,Z1765⟩,⟨Z2665,(R Z6992 u94 94),Z2665,Z2665⟩,⟨Z3729,(R (R Z7693 u46 46) u94 94),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,(R Z7754 u94 94),(R u1 Z18 1)⟩,⟨Z905,(R Z4893 u78 78),Z905,Z905⟩,⟨(R u4 Z1831 4),(R Z5947 u52 52),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2737 117),Z7071,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4024 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1114,Z5206,Z1114,Z1114⟩,⟨(R (R u103 Z2028 103) u111 111),Z6302,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u121 Z2940 121),(R Z7192 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4404,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,Z5383,Z1328,Z1328⟩,⟨(R Z2241 u111 111),(R Z6642 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3331,Z7405,Z3331,Z3331⟩⟩,⟨⟨Z654,(R Z4756 u78 78),Z654,Z654⟩,⟨(R u96 Z1583 96),Z5679,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u128 Z2497 128),(R Z6839 u94 94),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3577,(R (R Z7562 u46 46) u52 52),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3830,(R Z7801 u52 52),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z968 u91 91),Z5087,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1888 53),(R Z6013 u46 46),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u56 (R u53 Z2756 53) 56),(R Z7091 u46 46),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨Z264,(R Z4150 u106 106),Z264,Z264⟩,⟨Z1148,(R Z5269 u106 106),Z1148,Z1148⟩,⟨(R u57 Z2086 57),(R Z6362 u94 94),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2956 57),(R Z7248 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4556 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u27 Z1352 27),Z5411,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6717,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3382,Z7438,Z3382,Z3382⟩⟩,⟨⟨(R u79 Z737 79),(R Z4785 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u1 Z1663 1),(R Z5761 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2580,(R (R Z6879 u46 46) u52 52),Z2580,Z2580⟩,⟨Z3635,(R Z7601 u46 46),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3868,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1013 68),(R Z5149 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1948 u46 46),Z6114,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 (R u53 Z2807 53) 56),(R Z7126 u52 52),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z4219,(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,⟨(R Z1203 u32 32),Z5291,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2140,Z6466,Z2140,Z2140⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7302,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4586 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1450,(R Z5550 u106 106),Z1450,Z1450⟩,⟨Z2346,(R Z6746 u52 52),Z2346,Z2346⟩,⟨Z3428,Z7468,Z3428,Z3428⟩⟩,⟨⟨(R Z780 u15 15),(R Z4821 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1735,Z5790,Z1735,Z1735⟩,⟨(R Z2639 u59 59),(R Z6936 u94 94),(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3692,(R (R Z7648 u46 46) u94 94),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3980 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1065 117),Z5172,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1971,(R Z6194 u94 94),Z1971,Z1971⟩,⟨(R u57 Z2917 57),(R Z7149 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4290,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),Z5335,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2202,(R Z6551 u94 94),Z2202,Z2202⟩,⟨Z3231,(R Z7350 u111 111),Z3231,Z3231⟩⟩,⟨⟨Z599,Z4652,Z599,Z599⟩,⟨Z1507,Z5572,Z1507,Z1507⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z6790 u111 111),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3530,(R Z7510 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z851 65),(R Z4869 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1790 u39 39),Z5823,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z7006 u111 111),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3737,Z7700,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,(R Z7719 u46 46),(R u1 Z5 1)⟩,⟨Z879,(R Z4876 u78 78),Z879,Z879⟩,⟨(R u103 Z1797 103),Z5837,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u53 Z2721 53),Z7047,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z3988 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1077,Z5181,Z1077,Z1077⟩,⟨Z1976,(R Z6218 u46 46),Z1976,Z1976⟩,⟨(R (R u57 Z2929 57) u59 59),(R Z7165 u52 52),(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨(R u68 Z378 68),Z4312,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1291,Z5355,Z1291,Z1291⟩,⟨Z2217,Z6578,Z2217,Z2217⟩,⟨(R Z3263 u111 111),(R (R Z7359 u94 94) u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z622 u15 15),Z4688,(R Z622 u15 15),(R Z622 u15 15)⟩,⟨Z1518,Z5586,Z1518,Z1518⟩,⟨Z2472,(R Z6803 u111 111),Z2472,Z2472⟩,⟨Z3539,(R Z7518 u46 46),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3787,(R (R Z7761 u52 52) u94 94),(R u65 Z25 65)⟩,⟨Z915,Z5066,Z915,Z915⟩,⟨(R u68 Z1853 68),Z5969,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2743 117),Z7077,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4042 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1124 u94 94),Z5227,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u56 Z2047 56),Z6314,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2945 121),(R Z7199 u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4419,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1336 u94 94),Z5390,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u60 Z2252 60),(R Z6666 u52 52),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3351,(R Z7419 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z663,(R Z4762 u78 78),Z663,Z663⟩,⟨Z1594,Z5692,Z1594,Z1594⟩,⟨Z2507,(R (R Z6845 u94 94) u111 111),Z2507,Z2507⟩,⟨Z3594,(R Z7576 u52 52),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3839,(R Z7835 u52 52),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),Z5108,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1907 117),Z6042,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2761 53),(R Z7103 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4164,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1167,(R Z5276 u106 106),Z1167,Z1167⟩,⟨(R u57 Z2099 57),Z6406,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3036 121),(R (R Z7253 u46 46) u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z520 79),(R Z4562 u106 106),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1394,Z5525,Z1394,Z1394⟩,⟨Z2313,Z6732,Z2313,Z2313⟩,⟨Z3390,(R Z7444 u94 94),Z3390,Z3390⟩⟩,⟨⟨(R u79 Z748 79),(R Z4792 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u65 Z1694 65),(R Z5768 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2600,Z6892,Z2600,Z2600⟩,⟨Z3644,(R Z7625 u52 52),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3877,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1027 53),(R Z5156 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1957,(R Z6130 u94 94),Z1957,Z1957⟩,⟨(R u53 Z2821 53),(R (R Z7133 u46 46) u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4246,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1222 96),Z5298,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2159 u46 46),(R Z6493 u94 94),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7314,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4614,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1472,Z5557,Z1472,Z1472⟩,⟨Z2388,Z6764,Z2388,Z2388⟩,⟨Z3470,(R Z7477 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4843 u78 78),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1744,Z5797,Z1744,Z1744⟩,⟨Z2648,(R Z6961 u94 94),Z2648,Z2648⟩,⟨Z3710,(R Z7675 u111 111),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3758,(R Z7733 u94 94),(R u1 Z10 1)⟩,⟨Z891,(R Z4882 u78 78),Z891,Z891⟩,⟨Z1805,Z5846,Z1805,Z1805⟩,⟨(R u53 Z2726 53),(R Z7058 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4009 u78 78) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1093,Z5192,Z1093,Z1093⟩,⟨(R u103 Z2013 103),Z6246,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u121 Z2933 121),Z7177,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4388,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1305,(R Z5374 u106 106),Z1305,Z1305⟩,⟨Z2230,(R Z6589 u111 111),Z2230,Z2230⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7366 u46 46),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u79 Z639 79),Z4703,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1553,(R Z5670 u106 106),Z1553,Z1553⟩,⟨(R (R Z2480 u46 46) u64 64),Z6820,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3548,(R Z7526 u94 94),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3805,Z7782,(R u65 Z30 65)⟩,⟨(R u27 Z932 27),Z5074,(R u27 Z932 27),(R u27 Z932 27)⟩,⟨(R u68 Z1860 68),Z5985,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),Z7083,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z242,(R Z4046 u78 78),Z242,Z242⟩,⟨(R Z1128 u94 94),Z5233,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2058 103),Z6330,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z7223 u46 46),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨Z453,Z4490,Z453,Z453⟩,⟨(R Z1340 u94 94),Z5396,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u60 Z2259 60),(R Z6681 u52 52),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3357,Z7426,Z3357,Z3357⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4774 u78 78) u106 106),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5707,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6853 u111 111),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3601,(R Z7586 u52 52),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3858,(R (R Z7846 u52 52) u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z999 68),Z5114,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1914 117),Z6074,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2785 117),Z7112,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z304 u39 39),Z4186,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1177,Z5280,Z1177,Z1177⟩,⟨(R u121 Z2121 121),Z6426,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u60 (R (R Z3073 u52 52) u59 59) 60) u64 64),(R Z7261 u46 46),(R (R u60 (R (R Z3073 u52 52) u59 59) 60) u64 64),(R (R u60 (R (R Z3073 u52 52) u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4570 u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u60 (R u27 Z1403 27) 60),Z5531,(R u60 (R u27 Z1403 27) 60),(R u60 (R u27 Z1403 27) 60)⟩,⟨(R Z2320 u46 46),Z6737,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3417,(R Z7448 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R Z4798 u78 78),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1712,(R Z5774 u106 106),Z1712,Z1712⟩,⟨Z2608,Z6911,Z2608,Z2608⟩,⟨Z3671,Z7637,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3881,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1043 53),Z5160,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1964,Z6150,Z1964,Z1964⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7140,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4258,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),Z5306,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z6510,Z2189,Z2189⟩,⟨(R (R Z3181 u46 46) u64 64),Z7326,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4620,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1495 u94 94),Z5561,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6781,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3488,(R (R Z7484 u46 46) u52 52),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4860 u78 78) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),Z5806,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2661,(R Z6972 u94 94),Z2661,Z2661⟩,⟨Z3719,(R Z7689 u94 94),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3775,(R (R Z7738 u94 94) u111 111),(R u1 Z14 1)⟩,⟨Z899,(R Z4888 u78 78),Z899,Z899⟩,⟨(R u4 Z1822 4),Z5862,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2732 53),(R Z7066 u52 52),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4020 u78 78),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1103,Z5199,Z1103,Z1103⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z6286 u52 52),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u121 Z2937 121),Z7188,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4396,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1313,(R Z5380 u106 106),Z1313,Z1313⟩,⟨(R Z2238 u111 111),Z6630,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3321,(R Z7389 u111 111),Z3321,Z3321⟩⟩,⟨⟨Z645,Z4732,Z645,Z645⟩,⟨(R u27 Z1571 27),Z5674,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u128 Z2494 128),(R Z6829 u94 94),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3566,(R Z7544 u52 52),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R (R Z7794 u52 52) u111 111),(R u65 Z34 65)⟩,⟨(R Z964 u91 91),Z5080,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1865,Z6006,Z1865,Z1865⟩,⟨Z2753,Z7088,Z2753,Z2753⟩⟩,⟨⟨Z250,Z4126,Z250,Z250⟩,⟨Z1137,Z5256,Z1137,Z1137⟩,⟨Z2067,(R Z6342 u52 52),Z2067,Z2067⟩,⟨(R u57 Z2953 57),(R Z7238 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z464,Z4512,Z464,Z464⟩,⟨(R u27 Z1346 27),Z5406,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2275,(R (R Z6694 u46 46) u52 52),Z2275,Z2275⟩,⟨Z3376,(R Z7431 u111 111),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z733 79),(R Z4779 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5756 u106 106),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6870 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3620,(R (R Z7593 u46 46) u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3862,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1008 68),Z5136,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1931,Z6106,Z1931,Z1931⟩,⟨(R u117 Z2789 117),Z7122,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u79 Z315 79),Z4206,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1181,Z5286,Z1181,Z1181⟩,⟨(R u121 Z2128 121),(R Z6455 u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),Z7296,(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4583 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1432 96),(R Z5545 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2342 u111 111),Z6742,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3424,(R Z7457 u46 46),Z3424,Z3424⟩⟩,⟨⟨Z771,(R Z4818 u78 78),Z771,Z771⟩,⟨Z1726,(R Z5782 u106 106),Z1726,Z1726⟩,⟨Z2613,Z6923,Z2613,Z2613⟩,⟨Z3677,(R Z7645 u94 94),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3885,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1059 117),Z5166,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1968,Z6182,Z1968,Z1968⟩,⟨(R (R u56 (R Z2881 u52 52) 56) u64 64),Z7145,(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u4 Z353 4),Z4282,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1270 121),Z5331,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,(R Z6546 u94 94),Z2196,Z2196⟩,⟨(R u128 Z3198 128),Z7344,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4646,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1499,Z5567,Z1499,Z1499⟩,⟨Z2407,Z6787,Z2407,Z2407⟩,⟨Z3495,(R Z7502 u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4866 u78 78) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1787 u39 39),Z5817,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2695,(R Z6994 u94 94),Z2695,Z2695⟩,⟨Z3732,(R (R Z7694 u94 94) u111 111),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3782,(R (R Z7755 u46 46) u94 94),(R u65 Z20 65)⟩,⟨Z908,(R Z4896 u78 78),Z908,Z908⟩,⟨(R u4 Z1833 4),Z5954,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2738 117),(R Z7072 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4026 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1115,Z5207,Z1115,Z1115⟩,⟨(R (R u103 Z2029 103) u111 111),Z6305,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u121 Z2941 121),Z7194,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4414,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1329,Z5384,Z1329,Z1329⟩,⟨Z2242,(R Z6646 u52 52),Z2242,Z2242⟩,⟨Z3333,(R Z7409 u52 52),Z3333,Z3333⟩⟩,⟨⟨Z655,(R (R Z4758 u78 78) u106 106),Z655,Z655⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5685,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2498,(R Z6840 u94 94),Z2498,Z2498⟩,⟨Z3579,(R (R Z7564 u52 52) u111 111),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3832,(R Z7806 u52 52),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z969 u91 91),Z5103,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1891 53),(R Z6014 u46 46),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z7093 u52 52),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨Z270,(R Z4151 u106 106),Z270,Z270⟩,⟨Z1151,(R Z5270 u106 106),Z1151,Z1151⟩,⟨(R u57 Z2089 57),Z6366,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2977 121),(R Z7249 u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4557 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u27 Z1358 27),Z5417,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6718,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3384,Z7439,Z3384,Z3384⟩⟩,⟨⟨(R u79 Z739 79),(R Z4787 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u1 Z1666 1),(R Z5762 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2581 u52 52),Z6887,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3637,(R Z7602 u111 111),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3873,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u68 Z1015 68),(R Z5150 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1949 u46 46),Z6118,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 (R u53 Z2808 53) 56),(R Z7128 u94 94),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u103 Z323 103),Z4220,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u96 Z1210 96),Z5292,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2145,Z6470,Z2145,Z2145⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7303 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4587 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1459,Z5551,Z1459,Z1459⟩,⟨(R Z2347 u111 111),Z6749,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3430,Z7469,Z3430,Z3430⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4824 u78 78),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1736,Z5791,Z1736,Z1736⟩,⟨Z2644,Z6939,Z2644,Z2644⟩,⟨Z3696,(R (R Z7649 u94 94) u111 111),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3982 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),Z5173,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1972,(R Z6196 u94 94),Z1972,Z1972⟩,⟨(R u57 Z2918 57),(R Z7150 u52 52),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4294,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1282 u91 91),Z5338,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2207,(R (R Z6553 u46 46) u94 94),Z2207,Z2207⟩,⟨(R (R Z3232 u59 59) u64 64),(R Z7353 u94 94),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨Z607,Z4670,Z607,Z607⟩,⟨Z1508,Z5575,Z1508,Z1508⟩,⟨Z2454,(R Z6791 u52 52),Z2454,Z2454⟩,⟨Z3531,Z7513,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z854 65),(R Z4870 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1791 u39 39),Z5826,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2715 u120 120),Z7038,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3738,(R Z7701 u46 46),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3753,(R Z7720 u111 111),(R u1 Z7 1)⟩,⟨Z882,(R Z4877 u78 78),Z882,Z882⟩,⟨Z1799,Z5838,Z1799,Z1799⟩,⟨(R u53 Z2722 53),Z7048,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z3994 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1087,Z5182,Z1087,Z1087⟩,⟨(R u103 Z2004 103),(R Z6222 u111 111),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u121 Z2930 121),(R (R Z7167 u46 46) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4382 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1299,Z5356,Z1299,Z1299⟩,⟨Z2223,Z6581,Z2223,Z2223⟩,⟨(R u128 Z3293 128),(R (R Z7360 u52 52) u94 94),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R Z623 u15 15),Z4690,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1519,(R Z5663 u106 106),Z1519,Z1519⟩,⟨(R (R Z2475 u46 46) u64 64),Z6809,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3540,(R Z7520 u52 52),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3789,(R (R (R Z7763 u46 46) u94 94) u111 111),(R u65 Z27 65)⟩,⟨Z916,Z5067,Z916,Z916⟩,⟨(R u68 Z1854 68),Z5970,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),(R Z7078 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4043 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1125,Z5228,Z1125,Z1125⟩,⟨(R u56 Z2050 56),Z6321,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2946,Z7209,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z431 65),Z4420,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1337 u94 94),Z5391,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u60 Z2254 60),(R Z6673 u46 46),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3352,(R Z7420 u111 111),Z3352,Z3352⟩⟩,⟨⟨Z664,(R Z4766 u78 78),Z664,Z664⟩,⟨(R u79 Z1595 79),Z5697,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6846 u52 52) u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3595,(R Z7578 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3840,(R (R Z7837 u46 46) u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z982 4),Z5109,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6050,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2762 53),Z7107,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4166,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1172,Z5277,Z1172,Z1172⟩,⟨(R u57 Z2100 57),(R Z6410 u94 94),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3037 121),(R (R Z7254 u94 94) u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z523,(R Z4564 u106 106),Z523,Z523⟩,⟨(R u27 Z1396 27),Z5526,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2316 u46 46),Z6733,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3412,(R Z7445 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z752 79),(R Z4793 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u65 Z1698 65),(R Z5769 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2601,Z6893,Z2601,Z2601⟩,⟨Z3645,(R (R Z7627 u46 46) u111 111),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3878,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1032 53),Z5157,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1959,(R Z6131 u94 94),Z1959,Z1959⟩,⟨(R u117 Z2843 117),(R (R Z7134 u94 94) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4248,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1231 u120 120),Z5301,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2160,(R Z6494 u94 94),Z2160,Z2160⟩,⟨Z3158,(R Z7317 u111 111),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z577 68),Z4615,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1473,Z5558,Z1473,Z1473⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6769 u94 94),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3471,(R Z7479 u46 46),Z3471,Z3471⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4847 u78 78),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1750,Z5800,Z1750,Z1750⟩,⟨Z2649,Z6963,Z2649,Z2649⟩,⟨Z3712,(R Z7679 u111 111),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3760,(R Z7735 u94 94),(R u1 Z11 1)⟩,⟨Z892,(R Z4883 u78 78),Z892,Z892⟩,⟨(R u103 Z1808 103),Z5852,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2728 53),Z7062,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4010 u78 78) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1098,Z5194,Z1098,Z1098⟩,⟨(R u103 Z2016 103),(R Z6254 u94 94),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u121 Z2934 121),(R Z7178 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4393,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1310,(R Z5375 u106 106),Z1310,Z1310⟩,⟨Z2235,(R Z6594 u52 52),Z2235,Z2235⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),(R Z7367 u111 111),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨(R u79 Z640 79),Z4706,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u27 Z1564 27),(R Z5671 u106 106),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2491,Z6823,Z2491,Z2491⟩,⟨Z3550,(R (R Z7527 u46 46) u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R Z7783 u46 46),(R u65 Z31 65)⟩,⟨(R u27 Z935 27),Z5076,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u68 Z1862 68),Z5986,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2750 117),(R Z7085 u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z243,(R Z4047 u78 78),Z243,Z243⟩,⟨Z1129,Z5234,Z1129,Z1129⟩,⟨(R u103 Z2060 103),(R Z6334 u46 46),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z7225 u52 52),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨Z459,Z4506,Z459,Z459⟩,⟨(R u27 Z1342 27),Z5397,(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨(R u60 Z2261 60),(R Z6682 u52 52),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3359,Z7427,Z3359,Z3359⟩⟩,⟨⟨(R Z676 u46 46),(R Z4775 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5753 u106 106),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6854 u52 52),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3602,(R Z7588 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3859,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5128 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1917 117),Z6078,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2786 117),(R Z7118 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z4188,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1178,Z5283,Z1178,Z1178⟩,⟨(R u121 Z2123 121),(R Z6442 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u60 (R (R Z3074 u52 52) u59 59) 60) u64 64),(R Z7280 u111 111),(R (R u60 (R (R Z3074 u52 52) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u52 52) u59 59) 60) u64 64)⟩⟩,⟨⟨Z546,(R Z4571 u106 106),Z546,Z546⟩,⟨(R u60 (R u27 Z1404 27) 60),(R Z5542 u106 106),(R u60 (R u27 Z1404 27) 60),(R u60 (R u27 Z1404 27) 60)⟩,⟨Z2321,(R Z6738 u94 94),Z2321,Z2321⟩,⟨Z3418,(R (R Z7449 u46 46) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z4814 u78 78),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1720,(R Z5777 u106 106),Z1720,Z1720⟩,⟨Z2609,Z6919,Z2609,Z2609⟩,⟨Z3672,(R Z7641 u52 52),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3882,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1053 117),Z5163,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1965,(R Z6154 u46 46),Z1965,Z1965⟩,⟨(R u117 Z2847 117),(R Z7141 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4266,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5312,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2190,Z6514,Z2190,Z2190⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7333 u94 94),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4626,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1496 u94 94),Z5564,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6782,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3489,(R (R Z7486 u52 52) u111 111),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4861 u78 78) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1763 u106 106),Z5809,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2662,Z6976,Z2662,Z2662⟩,⟨Z3725,(R Z7691 u94 94),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R (R Z7739 u52 52) u94 94),(R u1 Z15 1)⟩,⟨Z901,(R Z4889 u78 78),Z901,Z901⟩,⟨(R u4 Z1825 4),Z5868,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2735 53),Z7069,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4021 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1105,Z5200,Z1105,Z1105⟩,⟨(R u103 Z2026 103),Z6298,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u121 Z2938 121),Z7189,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4398,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1316,(R Z5381 u106 106),Z1316,Z1316⟩,⟨Z2239,Z6634,Z2239,Z2239⟩,⟨Z3323,(R (R Z7392 u46 46) u111 111),Z3323,Z3323⟩⟩,⟨⟨(R Z650 u78 78),(R Z4752 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1581 96),Z5675,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2495,Z6831,Z2495,Z2495⟩,⟨Z3568,(R Z7553 u46 46),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3828,Z7797,(R u4 (R u1 Z36 1) 4)⟩,⟨Z966,Z5081,Z966,Z966⟩,⟨Z1871,Z6009,Z1871,Z1871⟩,⟨(R u56 (R u53 Z2754 53) 56),Z7089,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨Z251,Z4134,Z251,Z251⟩,⟨Z1141,Z5257,Z1141,Z1141⟩,⟨(R Z2082 u120 120),Z6350,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2954 57),Z7242,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4554 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u27 Z1347 27),Z5407,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6702 u52 52) u111 111),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3378,(R Z7432 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z734 79),(R Z4782 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5759 u106 106),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2560,(R Z6874 u46 46),Z2560,Z2560⟩,⟨Z3632,(R (R Z7594 u94 94) u111 111),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3863,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u68 Z1010 68),Z5137,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,Z6109,Z1937,Z1937⟩,⟨(R Z2805 u120 120),Z7123,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),(R Z4214 u106 106),(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨Z1182,Z5287,Z1182,Z1182⟩,⟨(R Z2131 u106 106),(R Z6456 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7297 u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4584 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5546 u106 106),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2344 u111 111),(R Z6744 u46 46),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3425,(R Z7459 u52 52),Z3425,Z3425⟩⟩,⟨⟨Z773,(R Z4819 u78 78),Z773,Z773⟩,⟨Z1729,(R Z5788 u106 106),Z1729,Z1729⟩,⟨(R (R Z2634 u52 52) u59 59),Z6933,(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,⟨Z3689,(R Z7646 u94 94),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3886,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1062 117),Z5170,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1969,Z6186,Z1969,Z1969⟩,⟨(R (R u56 Z2883 56) u64 64),Z7146,(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),Z4286,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),Z5332,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,(R Z6549 u94 94),Z2198,Z2198⟩,⟨(R Z3209 u94 94),Z7347,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u68 Z592 68),Z4647,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1505,Z5570,Z1505,Z1505⟩,⟨Z2413,Z6788,Z2413,Z2413⟩,⟨Z3527,Z7507,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4867 u78 78) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1788 u39 39),Z5821,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2696,(R (R Z6999 u52 52) u94 94),Z2696,Z2696⟩,⟨Z3733,(R (R Z7695 u52 52) u94 94),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R (R Z7757 u52 52) u94 94),(R u65 Z21 65)⟩,⟨Z911,(R Z4897 u78 78),Z911,Z911⟩,⟨(R u4 Z1836 4),Z5958,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2740 117),Z7073,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4031 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1118,Z5223,Z1118,Z1118⟩,⟨Z2030,Z6306,Z2030,Z2030⟩,⟨(R u121 Z2942 121),Z7196,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4416,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1330,Z5385,Z1330,Z1330⟩,⟨Z2243,Z6653,Z2243,Z2243⟩,⟨Z3337,Z7412,Z3337,Z3337⟩⟩,⟨⟨Z657,(R Z4759 u78 78),Z657,Z657⟩,⟨(R u96 Z1588 96),Z5686,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u128 Z2499 128),(R Z6842 u94 94),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3589,(R Z7568 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3833,(R Z7810 u52 52),(R u68 (R u65 Z62 65) 68)⟩,⟨Z970,(R Z5105 u106 106),Z970,Z970⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6018 u111 111),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2758 53),(R Z7097 u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4158,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1153,(R Z5271 u106 106),Z1153,Z1153⟩,⟨(R u57 Z2091 57),Z6378,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2979 121),(R Z7250 u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4558 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R u27 Z1363 27) u59 59),(R Z5522 u106 106),(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩,⟨(R Z2293 u124 124),(R Z6721 u94 94),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3385,(R Z7440 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4789 u78 78) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u1 Z1668 1),(R Z5763 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2582 u52 52),Z6888,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3639,Z7618,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3874,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1016 68),(R Z5151 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1952,Z6122,Z1952,Z1952⟩,⟨(R u56 (R u53 Z2810 53) 56),(R Z7129 u94 94),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z4228,(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨(R u96 Z1213 96),Z5293,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2151,Z6474,Z2151,Z2151⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7304 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4588 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1469,Z5552,Z1469,Z1469⟩,⟨Z2376,(R Z6754 u94 94),Z2376,Z2376⟩,⟨Z3441,Z7474,Z3441,Z3441⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4825 u78 78),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1738,Z5794,Z1738,Z1738⟩,⟨Z2645,Z6940,Z2645,Z2645⟩,⟨Z3703,(R (R Z7650 u52 52) u94 94),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3984 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),Z5176,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1973,Z6206,Z1973,Z1973⟩,⟨(R u57 Z2926 57),Z7158,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4306,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1288,Z5339,Z1288,Z1288⟩,⟨(R Z2210 u59 59),(R (R Z6556 u46 46) u94 94),(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R (R Z3233 u59 59) u64 64),(R Z7356 u94 94),(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨Z609,Z4672,Z609,Z609⟩,⟨Z1509,Z5576,Z1509,Z1509⟩,⟨Z2459,(R Z6796 u94 94),Z2459,Z2459⟩,⟨Z3533,Z7514,Z3533,Z3533⟩⟩,⟨⟨Z859,(R Z4871 u78 78),Z859,Z859⟩,⟨Z1793,Z5827,Z1793,Z1793⟩,⟨(R Z2716 u124 124),Z7042,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3739,(R Z7702 u111 111),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3754,(R Z7723 u46 46),(R u1 Z8 1)⟩,⟨Z885,(R Z4878 u78 78),Z885,Z885⟩,⟨(R u103 Z1802 103),Z5842,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2724 53),(R Z7049 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z3995 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1088,Z5185,Z1088,Z1088⟩,⟨(R u103 Z2009 103),(R Z6226 u52 52),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u121 Z2931 121),(R (R Z7168 u46 46) u52 52),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z384,(R Z4384 u106 106),Z384,Z384⟩,⟨Z1300,Z5362,Z1300,Z1300⟩,⟨Z2224,(R Z6585 u46 46),Z2224,Z2224⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7364,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u79 Z637 79),Z4692,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1520,(R Z5665 u106 106),Z1520,Z1520⟩,⟨(R (R Z2477 u46 46) u64 64),Z6818,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3543,(R Z7522 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3792,(R (R (R Z7764 u46 46) u52 52) u94 94),(R u65 Z28 65)⟩,⟨Z917,Z5071,Z917,Z917⟩,⟨(R u68 Z1857 68),Z5974,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),(R Z7079 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z225,(R Z4044 u78 78),Z225,Z225⟩,⟨(R Z1126 u94 94),Z5229,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2052 u39 39),Z6326,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7217 u94 94),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨Z436,(R Z4474 u106 106),Z436,Z436⟩,⟨Z1338,Z5392,Z1338,Z1338⟩,⟨(R u60 Z2256 60),(R Z6677 u111 111),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3353,(R Z7421 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z666,(R Z4767 u78 78),Z666,Z666⟩,⟨(R u96 Z1637 96),Z5700,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6850,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3596,Z7582,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3841,(R (R Z7838 u46 46) u52 52),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z984 4),Z5110,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6054,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2763 53),(R Z7108 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z281,Z4168,Z281,Z281⟩,⟨Z1174,Z5278,Z1174,Z1174⟩,⟨(R u57 Z2102 57),Z6414,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3039 121),(R (R Z7255 u52 52) u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4566 u106 106),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u27 Z1397 27),Z5527,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2318 u46 46),Z6734,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3413,(R Z7446 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z4794 u78 78),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u65 Z1700 65),(R Z5772 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,Z6904,Z2602,Z2602⟩,⟨Z3647,(R (R Z7630 u52 52) u111 111),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3879,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1038 53),Z5158,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1961,Z6138,Z1961,Z1961⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7135 u52 52) u94 94),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4250,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1235,Z5302,Z1235,Z1235⟩,⟨(R Z2161 u46 46),Z6498,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7320,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4616,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1485,Z5559,Z1485,Z1485⟩,⟨(R (R Z2397 u78 78) u106 106),Z6773,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3472,(R Z7481 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4848 u78 78),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1760 u106 106),Z5801,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2658,Z6964,Z2658,Z2658⟩,⟨Z3713,(R (R Z7683 u46 46) u52 52),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3762,(R Z7736 u94 94),(R u1 Z12 1)⟩,⟨Z895,(R Z4884 u78 78),Z895,Z895⟩,⟨Z1815,Z5855,Z1815,Z1815⟩,⟨(R u53 Z2729 53),(R Z7064 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4011 u78 78) u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1100,Z5196,Z1100,Z1100⟩,⟨(R u103 Z2022 103),Z6270,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u121 Z2935 121),Z7182,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4394,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1311,(R Z5376 u106 106),Z1311,Z1311⟩,⟨(R Z2236 u111 111),Z6609,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3317,(R Z7384 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z641 79),Z4708,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u27 Z1566 27),Z5672,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u128 Z2492 128),Z6824,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3563,(R (R Z7528 u94 94) u111 111),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R Z7787 u46 46),(R u65 Z32 65)⟩,⟨Z944,(R Z5078 u106 106),Z944,Z944⟩,⟨(R u68 Z1863 68),(R Z5990 u94 94),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2751 117),Z7086,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z248,(R Z4048 u78 78),Z248,Z248⟩,⟨Z1134,(R Z5248 u106 106),Z1134,Z1134⟩,⟨(R u103 Z2061 103),(R Z6336 u46 46),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u57 Z2951 57),(R Z7228 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z461,Z4507,Z461,Z461⟩,⟨(R u27 Z1343 27),Z5401,(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2264,(R (R Z6690 u46 46) u111 111),Z2264,Z2264⟩,⟨Z3373,Z7428,Z3373,Z3373⟩⟩,⟨⟨(R Z677 u46 46),(R Z4776 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u96 Z1649 96),(R Z5754 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6861 u52 52),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3603,(R Z7591 u94 94),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3860,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1004 68),Z5129,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,(R Z6086 u46 46),Z1924,Z1924⟩,⟨(R u117 Z2787 117),Z7119,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z4190,(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨Z1179,Z5284,Z1179,Z1179⟩,⟨(R u121 Z2125 121),(R Z6453 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R Z7287 u46 46) u111 111),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4581 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u60 Z1409 60),(R Z5543 u106 106),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨Z2328,Z6739,Z2328,Z2328⟩,⟨Z3420,(R (R Z7450 u94 94) u111 111),Z3420,Z3420⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4816 u78 78) u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1723,(R Z5778 u106 106),Z1723,Z1723⟩,⟨Z2610,Z6920,Z2610,Z2610⟩,⟨Z3674,(R Z7643 u94 94),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3883,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1056 117),Z5164,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1966,(R Z6162 u52 52),Z1966,Z1966⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7142 u111 111),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4274 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5328,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2191,(R Z6526 u52 52),Z2191,Z2191⟩,⟨(R Z3183 u46 46),Z7334,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z587 68),Z4628,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1497 u94 94),Z5565,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2402,(R Z6783 u94 94),Z2402,Z2402⟩,⟨Z3491,(R Z7499 u52 52),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4862 u78 78) u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1764 u106 106),Z5810,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2663,(R Z6978 u46 46),Z2663,Z2663⟩,⟨Z3727,(R Z7692 u94 94),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,(R (R Z7746 u52 52) u94 94),(R u1 Z17 1)⟩,⟨Z903,(R Z4892 u78 78),Z903,Z903⟩,⟨(R u4 Z1827 4),Z5934,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2736 53),Z7070,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4023 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1108,Z5201,Z1108,Z1108⟩,⟨(R (R u103 Z2027 103) u111 111),Z6301,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u121 Z2939 121),Z7191,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4402,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1322,Z5382,Z1322,Z1322⟩,⟨(R Z2240 u111 111),(R Z6638 u46 46),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3327,(R Z7401 u94 94),Z3327,Z3327⟩⟩,⟨⟨Z653,(R Z4754 u78 78),Z653,Z653⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5678,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u128 Z2496 128),(R Z6835 u46 46),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3575,(R (R Z7561 u46 46) u111 111),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3829,Z7798,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z967 u91 91),Z5086,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1879 53),Z6010,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u56 (R u53 Z2755 53) 56),Z7090,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨Z254,Z4142,Z254,Z254⟩,⟨Z1146,(R Z5268 u106 106),Z1146,Z1146⟩,⟨Z2083,Z6358,Z2083,Z2083⟩,⟨(R u57 Z2955 57),(R Z7244 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4555 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u27 Z1349 27),Z5410,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R Z2290 u106 106),Z6716,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3380,(R Z7434 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z736 79),(R Z4783 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5760 u106 106),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2579,(R (R Z6878 u46 46) u111 111),Z2579,Z2579⟩,⟨Z3633,Z7599,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3866,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1012 68),(R Z5148 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1945 u46 46),Z6110,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2806,(R Z7124 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z321 79),Z4217,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u56 Z1186 56),Z5290,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2138,Z6462,Z2138,Z2138⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7301,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4585 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1447,(R Z5549 u106 106),Z1447,Z1447⟩,⟨(R Z2345 u111 111),(R Z6745 u111 111),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3427,Z7462,Z3427,Z3427⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4820 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1734,Z5789,Z1734,Z1734⟩,⟨(R (R Z2635 u52 52) u59 59),Z6934,(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,⟨Z3691,(R Z7647 u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3978 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1064 117),Z5171,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1970,Z6190,Z1970,Z1970⟩,⟨(R (R u56 (R Z2885 u52 52) 56) u64 64),Z7147,(R (R u56 (R Z2885 u52 52) 56) u64 64),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),Z4288,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),Z5333,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2200,(R Z6550 u94 94),Z2200,Z2200⟩,⟨Z3211,(R Z7349 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z595,Z4648,Z595,Z595⟩,⟨Z1506,Z5571,Z1506,Z1506⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z6789 u46 46),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3528,(R Z7509 u111 111),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z849 65),(R Z4868 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,Z5822,Z1789,Z1789⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7005 u46 46),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3735,Z7699,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R (R Z7759 u46 46) u94 94),(R u65 Z22 65)⟩,⟨Z913,(R Z4903 u78 78),Z913,Z913⟩,⟨(R u68 Z1848 68),Z5962,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),Z7074,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4032 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1121,(R Z5225 u106 106),Z1121,Z1121⟩,⟨(R u56 Z2044 56),(R Z6310 u94 94),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2943 121),Z7197,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4417,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1334,Z5388,Z1334,Z1334⟩,⟨(R u60 Z2245 60),Z6654,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3339,Z7417,Z3339,Z3339⟩⟩,⟨⟨Z658,(R Z4760 u78 78),Z658,Z658⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5687,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u128 Z2500 128),(R Z6843 u94 94),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3591,Z7572,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3835,(R (R Z7812 u46 46) u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z973 4),Z5106,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1903 117),(R Z6022 u52 52),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2759 53),Z7098,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z276 u78 78),Z4161,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1155,(R Z5272 u106 106),Z1155,Z1155⟩,⟨(R u57 Z2093 57),(R Z6394 u52 52),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2981 121),(R Z7251 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z493,(R Z4559 u106 106),Z493,Z493⟩,⟨(R (R u27 Z1365 27) u59 59),Z5523,(R (R u27 Z1365 27) u59 59),(R (R u27 Z1365 27) u59 59)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6722,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3386,(R Z7441 u111 111),Z3386,Z3386⟩⟩,⟨⟨(R u79 Z743 79),(R Z4790 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u65 Z1689 65),(R Z5766 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,Z6890,Z2585,Z2585⟩,⟨Z3641,(R Z7620 u111 111),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3875,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1018,(R Z5152 u106 106),Z1018,Z1018⟩,⟨Z1954,Z6126,Z1954,Z1954⟩,⟨(R u53 Z2817 53),(R Z7131 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z334,Z4230,Z334,Z334⟩,⟨(R u96 Z1216 96),Z5296,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2157 u46 46),(R Z6478 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7305 u52 52),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4593,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1470,Z5553,Z1470,Z1470⟩,⟨Z2377,Z6758,Z2377,Z2377⟩,⟨Z3456,(R Z7475 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4839 u78 78) u106 106),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1739,Z5795,Z1739,Z1739⟩,⟨Z2646,(R Z6944 u52 52),Z2646,Z2646⟩,⟨Z3707,(R Z7656 u46 46),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3986 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1070,Z5177,Z1070,Z1070⟩,⟨Z1974,Z6210,Z1974,Z1974⟩,⟨(R u57 Z2927 57),(R Z7163 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4308,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1289,(R Z5353 u106 106),Z1289,Z1289⟩,⟨(R Z2212 u59 59),(R (R Z6562 u52 52) u94 94),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R (R Z3234 u59 59) u64 64),(R Z7357 u94 94),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨Z618,Z4674,Z618,Z618⟩,⟨Z1510,Z5579,Z1510,Z1510⟩,⟨Z2461,Z6800,Z2461,Z2461⟩,⟨Z3534,Z7516,Z3534,Z3534⟩⟩,⟨⟨Z864,(R Z4874 u78 78),Z864,Z864⟩,⟨Z1794,Z5830,Z1794,Z1794⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7043 u94 94),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3741,(R Z7708 u46 46),Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36081 ok36081)
