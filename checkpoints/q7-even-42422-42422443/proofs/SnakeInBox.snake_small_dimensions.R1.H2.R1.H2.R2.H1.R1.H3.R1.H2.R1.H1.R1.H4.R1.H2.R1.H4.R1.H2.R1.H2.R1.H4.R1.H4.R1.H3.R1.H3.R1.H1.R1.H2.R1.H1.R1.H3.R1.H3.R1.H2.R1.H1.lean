import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s30484 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440941) (lf 155653) (lf 155653)) (node (lf 56628540153895) (lf 98959670804510) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436416071) (lf 124804099702798) (lf 5436416071) (lf 5436416071)) (node (lf 6510288929) (lf 7969714098252183502870) (lf 6510288929) (lf 6510288929))) (node (node (lf 11476770955) (lf 3539291) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 102266124582956) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 16845684774) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 893003) (lf 855771894291857440) (lf 893003) (lf 893003))) (node (node (lf 12013756563) (lf 94566926204972) (lf 12013756563) (lf 12013756563)) (node (lf 33538661720085) (lf 139650057355316) (lf 33538661720085) (lf 33538661720085)) (node (lf 117112149942421) (lf 87970325725196) (lf 117112149942421) (lf 117112149942421)) (node (lf 1657386792527724592) (lf 999903577189630012) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 221197) (lf 1008922873689800788) (lf 221197) (lf 221197)) (node (lf 1564735) (lf 126457662455886) (lf 1564735) (lf 1564735)) (node (lf 123709622493385) (lf 9529950222) (lf 123709622493385) (lf 123709622493385)) (lf 1693419988264583256))) (node (node (node (lf 1204363) (lf 3408183) (lf 1204363) (lf 1204363)) (node (lf 11342766245) (lf 1080966172666970142) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 16845537300) (lf 6107537483) (lf 6107537483)) (node (lf 1892579) (lf 999881586957058070) (lf 1892579) (lf 1892579))) (node (node (lf 918813498284261508) (lf 3506535) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131403519221903) (lf 9371981911925203976236) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192721) (lf 2056252) (lf 62128917192721) (lf 62128917192721)) (node (lf 1958091) (lf 96768029491236) (lf 1958091) (lf 1958091))) (node (node (lf 84022336846697872777953286) (lf 12080021509) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098979476296204436) (lf 1144039658134208566) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 103367511432038939215151174) (lf 107761535320076) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023669) (lf 122059079008326) (lf 2023669) (lf 2023669))) (node (node (lf 18144022421519) (lf 136347495645189) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819308721) (lf 1080981565830021206) (lf 12819308721) (lf 12819308721)) (node (lf 6510305357) (lf 82473304375316) (lf 6510305357) (lf 6510305357)) (lf 2089087))) (node (node (node (lf 188423) (lf 3195205) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 14362001438) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323589) (lf 1022408385213284378) (lf 130306155323589) (lf 130306155323589)) (node (lf 13208400242012121219142) (lf 7969714100451206758426) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1187857) (lf 3506547) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 11677679662) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132505178579089) (lf 14496325720) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175177933) (lf 114360350015526) (lf 16175177933) (lf 16175177933))) (node (node (lf 5972959257) (lf 1089590) (lf 5972959257) (lf 5972959257)) (node (lf 11511025036863824265240) (lf 125356808634426) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122609976533143) (lf 6493929531958414721038) (lf 122609976533143) (lf 122609976533143)) (lf 2007157)) (node (node (lf 86441664369572614550798358) (lf 15435874309) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 13624729795) (lf 15435874394) (lf 13624729795) (lf 13624729795)) (node (lf 53332690001951) (lf 7010510426915794632724) (lf 53332690001951) (lf 53332690001951)) (lf 3383707))) (node (node (node (lf 1646727) (lf 3342673) (lf 1646727) (lf 1646727)) (node (lf 90673421184014633310388236) (lf 1144050653250650142) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100949364644900102929465358) (lf 1022408385884373028) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16711999689) (lf 999883785980313626) (lf 16711999689) (lf 16711999689))) (node (node (lf 11879456909) (lf 3539327) (lf 11879456909) (lf 11879456909)) (node (lf 8855234388183685070992) (lf 9371783757939645825076) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6107586579) (lf 5682272791614206427148) (lf 6107586579) (lf 6107586579)) (node (lf 16175194343) (lf 936849882932019256) (lf 16175194343) (lf 16175194343))) (node (node (lf 6107389979) (lf 963882479503720524) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 7896161339924160348238) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526963769429) (lf 8191075022739054264334) (lf 66526963769429) (lf 66526963769429)) (lf 8121147447)) (node (node (lf 1351717) (lf 94561624227870) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 139653412798566) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025162959) (lf 108861583835156) (lf 123710025162959) (lf 123710025162959)) (lf 3162391)))) (node (node (node (node (lf 548875) (lf 3440943) (lf 548875) (lf 548875)) (node (lf 783718705347707014) (lf 12080021534) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973352521) (lf 15234875406) (lf 5973352521) (lf 5973352521)) (node (lf 123710025179345) (lf 747680005542428694) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13624270987) (lf 3342687) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 8486421102795223040044) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125265038) (lf 16845766704) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 909355) (lf 7969849211738563002400) (lf 909355) (lf 909355))) (node (node (lf 83418980840614172431630340) (lf 1144008872278605868) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025196665124454420) (lf 1144016568389681206) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098997070630109380) (lf 7010510422517748121612) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132507057660081) (lf 13288128572) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 270357) (lf 14227767303) (lf 270357) (lf 270357)) (node (lf 34638576082975) (lf 117661971955796) (lf 34638576082975) (lf 34638576082975)) (node (lf 136903762026649) (lf 8191246159524894654478) (lf 136903762026649) (lf 136903762026649)) (lf 16712130777))) (node (node (node (lf 1597587) (lf 3211577) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 113255738097694) (lf 11879653541) (lf 11879653541)) (node (lf 13758980235) (lf 124804636573718) (lf 13758980235) (lf 13758980235)) (node (lf 13134604257418382426180) (lf 8191210135125922136086) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 810743594062610478) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085573325) (lf 16845881406) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056395) (lf 999889283538452516) (lf 2056395) (lf 2056395))) (node (node (lf 83573018345606) (lf 102263507337270) (lf 83573018345606) (lf 83573018345606)) (node (lf 31339772698647) (lf 17046683702) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110882003) (lf 118756651761676) (lf 122610110882003) (lf 122610110882003)) (lf 2007219)) (node (node (lf 52229017165839) (lf 737287) (lf 52229017165839) (lf 52229017165839)) (node (lf 104465954111648) (lf 123159664394326) (lf 104465954111648) (lf 104465954111648)) (node (lf 745549) (lf 8191048004439824875540) (lf 745549) (lf 745549)) (lf 14093884496544365527102))) (node (node (node (lf 1237127) (lf 3162439) (lf 1237127) (lf 1237127)) (node (lf 11745452195) (lf 136347495645214) (lf 11745452195) (lf 11745452195)) (node (lf 1062963875027697860) (lf 1022425977399590938) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040911047) (lf 90170288537626) (lf 16040911047) (lf 16040911047))) (node (node (lf 5435957263) (lf 3424633) (lf 5435957263) (lf 5435957263)) (node (lf 11879702701) (lf 9371972905825460846638) (lf 11879702701) (lf 11879702701)) (node (lf 8265082710607389065360) (lf 5903597691702104670220) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 15906480301) (lf 855780690384879664) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416393367) (lf 139647037456438) (lf 12416393367) (lf 12416393367)) (node (lf 12416622761) (lf 139650460008506) (lf 12416622761) (lf 12416622761)) (node (lf 8191327264458147414166) (lf 8191029986742780477454) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 7852564565)) (node (node (lf 53328528793625) (lf 1144040758250029158) (lf 53328528793625) (lf 53328528793625)) (node (lf 55531042054213) (lf 125359358771296) (lf 55531042054213) (lf 55531042054213)) (node (lf 52232909938767) (lf 828743699323617300) (lf 52232909938767) (lf 52232909938767)) (lf 3260681))) (node (node (node (lf 1646725) (lf 3473751) (lf 1646725) (lf 1646725)) (node (lf 97318390292621) (lf 95669054717996) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858300559) (lf 1022424878559035428) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175112361) (lf 8191210137324945391642) (lf 16175112361) (lf 16175112361))) (node (node (lf 14027202705) (lf 102263507337246) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 116560312827956) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 7969669056758351577100) (lf 14430134467) (lf 14430134467)) (node (lf 17114718439) (lf 8191237175415384080440) (lf 17114718439) (lf 17114718439))) (node (node (lf 12483518610) (lf 1144026464464650316) (lf 12483518610) (lf 12483518610)) (node (lf 105015911276715) (lf 8855401038958056620110) (lf 105015911276715) (lf 105015911276715)) (node (lf 103972048106303450790821912) (lf 7010510423617259749390) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 7986798679)) (node (node (lf 99517413499043) (lf 1008900880973791262) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687948871) (lf 1022398488668962828) (lf 56630687948871) (lf 56630687948871)) (node (lf 1144037465621446862) (lf 122055723565076) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3293463)))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 6040240158) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646791) (lf 1022407285298987028) (lf 1646791) (lf 1646791)) (node (lf 123709958062288) (lf 91269531746326) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1155085) (lf 3391845) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 113261241024556) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843434573) (lf 12348842040) (lf 62127843434573) (lf 62127843434573)) (node (lf 109412288176133264657432618) (lf 8191291205416773091360) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 117110136316053) (lf 963865986829303854) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973625493) (lf 13825065014) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098995421161226388) (lf 8191183108030599725068) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 958547) (lf 14898937916) (lf 958547) (lf 958547))) (node (node (lf 4093812749) (lf 117656804606038) (lf 4093812749) (lf 4093812749)) (node (lf 69823216672815) (lf 123159530176596) (lf 69823216672815) (lf 69823216672815)) (node (lf 8265118743802991411352) (lf 118756785979406) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 16711884985))) (node (node (node (lf 172037) (lf 3359035) (lf 172037) (lf 172037)) (node (lf 1450153) (lf 1144027563506122782) (lf 1450153) (lf 1450153)) (node (lf 1679437) (lf 1022435872735952918) (lf 1679437) (lf 1679437)) (node (lf 107598678076771388835266596) (lf 114359276273686) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 81605370723245044590043142) (lf 3457393) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8781442908838841073806) (lf 11677384750) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178595529) (lf 1022439174492110918) (lf 132505178595529) (lf 132505178595529)) (node (lf 1941613) (lf 96768163708966) (lf 1941613) (lf 1941613))) (node (node (lf 117657878806662) (lf 113258757996598) (lf 117657878806662) (lf 117657878806662)) (node (lf 93696104730989123407855638) (lf 116560715481146) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653084887) (lf 5903624714399380570126) (lf 135804653084887) (lf 135804653084887)) (lf 2023603)) (node (node (lf 52228882915351) (lf 15033475168) (lf 52228882915351) (lf 52228882915351)) (node (lf 104465954111648) (lf 136353804124246) (lf 104465954111648) (lf 104465954111648)) (node (lf 696397) (lf 8191075026037589147668) (lf 696397) (lf 696397)) (lf 1148555360443678942))) (node (node (node (lf 335889) (lf 3342663) (lf 335889) (lf 335889)) (node (lf 12550758539) (lf 1035951066443415582) (lf 12550758539) (lf 12550758539)) (node (lf 1062962225558880396) (lf 1130525562596212762) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15503777959) (lf 91269800181786) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288604689) (lf 3219847) (lf 3288604689) (lf 3288604689)) (node (lf 11879702673) (lf 139649654702126) (lf 11879702673) (lf 11879702673)) (node (lf 8855446076609772716176) (lf 78074720927756) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584211023) (lf 104465416306736) (lf 7584211023) (lf 7584211023))) (node (node (lf 14563877013) (lf 963872583899070522) (lf 14563877013) (lf 14563877013)) (node (lf 136901614280857) (lf 8265105227498765598796) (lf 136901614280857) (lf 136901614280857)) (node (lf 9076798001593970114710) (lf 6493947546356924235790) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712114389)) (node (node (lf 123156108083344) (lf 16643981317) (lf 123156108083344) (lf 123156108083344)) (node (lf 117111747289283) (lf 131956428636256) (lf 117111747289283) (lf 117111747289283)) (node (lf 52232909873183) (lf 855765297222090772) (lf 52232909873183) (lf 52232909873183)) (lf 3162383))) (node (node (node (lf 1384601) (lf 3227993) (lf 1384601) (lf 1384601)) (node (lf 130304007577741) (lf 98967589650476) (lf 130304007577741) (lf 130304007577741)) (node (lf 131406606508239) (lf 124805710315558) (lf 131406606508239) (lf 131406606508239)) (node (lf 16712081577) (lf 108861986488346) (lf 16712081577) (lf 16712081577))) (node (node (lf 1812127763) (lf 9060433950) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 1080962874132348980) (lf 12550824099) (lf 12550824099)) (node (lf 48933972369477) (lf 6125012663782550487052) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114718383) (lf 114361557975096) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214813717) (lf 1035941173053407310) (lf 2214813717) (lf 2214813717)) (node (lf 1126004372998078618) (lf 1035941170838716494) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 119311441764553) (lf 96766553096206) (lf 119311441764553) (lf 119311441764553)) (lf 16712130791)) (node (node (lf 125906229469349) (lf 810743593928343582) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023109831) (lf 1022431474018287628) (lf 127008023109831) (lf 127008023109831)) (node (lf 1144037465621446862) (lf 7010456384819777716246) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3522847)))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 918836583665713182) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 1022431474555158548) (lf 14564335817) (lf 14564335817)) (node (lf 123709555343520) (lf 828744798835245078) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 112709673787531) (lf 3359079) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015240155303) (lf 123156845821996) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843434513) (lf 124807857881148) (lf 62127843434513) (lf 62127843434513)) (node (lf 1941707) (lf 122056528871456) (lf 1941707) (lf 1941707))) (node (node (lf 954862087049461892) (lf 11678031918) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098979476296319140) (lf 123151745499190) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 52232775720983) (lf 9395732492) (lf 52232775720983) (lf 52232775720983)) (node (lf 974899) (lf 8191291225207982391364) (lf 974899) (lf 974899))) (node (node (lf 18144022454295) (lf 14362386518) (lf 18144022454295) (lf 18144022454295)) (node (lf 17114325179) (lf 136353669906516) (lf 17114325179) (lf 17114325179)) (node (lf 9150593986187708924056) (lf 6789077440436839301140) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 1007707))) (node (node (node (lf 1220741) (lf 3506491) (lf 1220741) (lf 1220741)) (node (lf 3959791659) (lf 1144030862041055262) (lf 3959791659) (lf 3959791659)) (node (lf 5436448781) (lf 15234940950) (lf 5436448781) (lf 5436448781)) (node (lf 16443547813) (lf 6125039693076896153626) (lf 16443547813) (lf 16443547813))) (node (node (lf 927820697673220230) (lf 3359091) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1450033) (lf 112161863598126) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 1022439175163199568) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315693645) (lf 11140562982) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972893719) (lf 123154362794038) (lf 5972893719) (lf 5972893719)) (node (lf 31339772813337) (lf 1080966172667232314) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804250415255) (lf 81373390077966) (lf 135804250415255) (lf 135804250415255)) (lf 1859795)) (node (node (lf 34636696838159) (lf 15301910628) (lf 34636696838159) (lf 34636696838159)) (node (lf 5570601027) (lf 15033172058) (lf 5570601027) (lf 5570601027)) (node (lf 69825498701915) (lf 7674584206371291693076) (lf 69825498701915) (lf 69825498701915)) (lf 9408965512754617893054))) (node (node (node (lf 1106053) (lf 3178833) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 15301640222) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523106831) (lf 1022425977802244128) (lf 44535523106831) (lf 44535523106831)) (node (lf 15504023753) (lf 828746997858500634) (lf 15504023753) (lf 15504023753))) (node (node (lf 10805715087) (lf 3408255) (lf 10805715087) (lf 10805715087)) (node (lf 11879686289) (lf 12080037940) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 666609714691473420) (lf 6107619411) (lf 6107619411)) (node (lf 7449927727) (lf 8191327243009885143088) (lf 7449927727) (lf 7449927727))) (node (node (lf 7969822190145161576596) (lf 12483338298) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1531963) (lf 125358016593996) (lf 1531963) (lf 1531963)) (node (lf 53332287348809) (lf 84671925010446) (lf 53332287348809) (lf 53332287348809)) (lf 16443416757)) (node (node (lf 12013838499) (lf 17046683653) (lf 12013838499) (lf 12013838499)) (node (lf 125907840344261) (lf 131956697071716) (lf 125907840344261) (lf 125907840344261)) (node (lf 69825364418591) (lf 8191210134026410508308) (lf 69825364418591) (lf 69825364418591)) (lf 3326223))) (node (node (node (lf 1006739467) (lf 3391835) (lf 1006739467) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 11543167020) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609439694991) (lf 1022431475763118118) (lf 122609439694991) (lf 122609439694991)) (node (lf 1117019166727536808) (lf 122056126218266) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 14161191059) (lf 245767) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579237) (lf 125356405981236) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973385237) (lf 84671790792716) (lf 5973385237) (lf 5973385237)) (node (lf 1657386792662171696) (lf 882809985133166652) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1812111373) (lf 13825531982) (lf 1812111373) (lf 1812111373)) (node (lf 33539064504365) (lf 8486511193479468286030) (lf 33539064504365) (lf 33539064504365)) (node (lf 136904298930391) (lf 8191183109130111352846) (lf 136904298930391) (lf 136904298930391)) (lf 16577781975)) (node (node (lf 8412526037914533249156) (lf 1008901980485435422) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489772093574) (lf 1022399588314824718) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6510338129) (lf 84672461881366) (lf 6510338129) (lf 6510338129)) (lf 3162407))))) (node (node (node (node (node (lf 548871) (lf 3457325) (lf 548871) (lf 548871)) (node (lf 56628540203047) (lf 837768490630152222) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286983) (lf 1022431474152505358) (lf 5973286983) (lf 5973286983)) (node (lf 6510223393) (lf 8191075027137100775446) (lf 6510223393) (lf 6510223393))) (node (node (lf 13624254603) (lf 3244383) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994343) (lf 9371783753541599313964) (lf 34637904994343) (lf 34637904994343)) (node (lf 8191291231262545068174) (lf 1130525564072607792) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 892971) (lf 999887084515196960) (lf 892971) (lf 892971))) (node (node (lf 14161240211) (lf 11543085061) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 102260621656118) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307415701) (lf 6789140486433576091660) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194289) (lf 12751192124) (lf 16175194289) (lf 16175194289))) (node (node (lf 499739) (lf 1117009264746889300) (lf 499739) (lf 499739)) (node (lf 34638576148527) (lf 131955220676686) (lf 34638576148527) (lf 34638576148527)) (node (lf 136904298930389) (lf 8191210130727875624974) (lf 136904298930389) (lf 136904298930389)) (lf 1693419988264583224))) (node (node (node (lf 1335435) (lf 3424567) (lf 1335435) (lf 1335435)) (node (lf 11879653543) (lf 12482723870) (lf 11879653543) (lf 11879653543)) (node (lf 6107553867) (lf 1022401787874983958) (lf 6107553867) (lf 6107553867)) (node (lf 1859779) (lf 10066821142) (lf 1859779) (lf 1859779))) (node (node (lf 7527046280383705464964) (lf 3539303) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96218744414351) (lf 131952938975276) (lf 96218744414351) (lf 96218744414351)) (node (lf 101553310987325458780586000) (lf 1022431477373730878) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1958059) (lf 7674674287159932289060) (lf 1958059) (lf 1958059))) (node (node (lf 84023517438318590189256710) (lf 12080685108) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772796951) (lf 15435874358) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038939215151126) (lf 108861046964236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056437) (lf 118761215164496) (lf 2056437) (lf 2056437))) (node (node (lf 34636831121431) (lf 136348368306266) (lf 34636831121431) (lf 34636831121431)) (node (lf 12819308705) (lf 14362034262) (lf 12819308705) (lf 12819308705)) (node (lf 794715) (lf 5903651739295679725588) (lf 794715) (lf 794715)) (lf 14093884496544902529118))) (node (node (node (lf 319495) (lf 3227973) (lf 319495) (lf 319495)) (node (lf 11611234467) (lf 1144031961552699422) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 1022418280818081818) (lf 114912724033677) (lf 114912724033677)) (node (lf 13208400242012121219110) (lf 8191075029336124031002) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1140973581) (lf 3252619) (lf 1140973581) (lf 1140973581)) (node (lf 11216124826914795094032) (lf 123156980039726) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132506252353737) (lf 15235481688) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177901) (lf 8191327237512327004198) (lf 16175177901) (lf 16175177901))) (node (node (lf 5973155865) (lf 442375) (lf 5973155865) (lf 5973155865)) (node (lf 94300641405253634983526424) (lf 126456320278586) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135804653068439) (lf 675618013457858574) (lf 135804653068439) (lf 135804653068439)) (lf 8121131109)) (node (node (lf 86441664369572614550798350) (lf 15436128358) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14161600707) (lf 16107044954) (lf 14161600707) (lf 14161600707)) (node (lf 69825498701903) (lf 91269397528596) (lf 69825498701903) (lf 69825498701903)) (lf 3178761))) (node (node (node (lf 1187973) (lf 3359063) (lf 1187973) (lf 1187973)) (node (lf 90673421238059478307651596) (lf 17046683678) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644899552838074382) (lf 747687706351681572) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16711999657) (lf 10335256602) (lf 16711999657) (lf 16711999657))) (node (node (lf 14026940557) (lf 9060139013) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 112162266251316) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 5903633720499123699724) (lf 14430150867) (lf 14430150867)) (node (lf 17114734831) (lf 12348522552) (lf 17114734831) (lf 17114734831))) (node (node (lf 50031738740763) (lf 13690830853) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124558541550600218) (lf 116562057658446) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426865737) (lf 87970459942926) (lf 66526426865737) (lf 66526426865737)) (lf 8523800679)) (node (node (lf 55528357437477) (lf 837764092583575582) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172895966150788) (lf 136355548954736) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140202833862871) (lf 8191291198819703324692) (lf 140202833862871) (lf 140202833862871)) (lf 3211543)))) (node (node (node (node (lf 286739) (lf 3457327) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 1144013269854748702) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 16845488142) (lf 13490512069) (lf 13490512069)) (node (lf 123710025179297) (lf 7010510428015306260502) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 11476885643) (lf 3490145) (lf 11476885643) (lf 11476885643)) (node (lf 91276186993368266130636814) (lf 9150503889449974857772) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8781650092016033906830) (lf 124806918275128) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 811083) (lf 8191210140623480274976) (lf 811083) (lf 811083))) (node (node (lf 99516071190675) (lf 95666571755566) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740197) (lf 1008918473160097846) (lf 101716973740197) (lf 101716973740197)) (node (lf 972894631594852500) (lf 7010555458514021908492) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16174948529) (lf 13959299132) (lf 16174948529) (lf 16174948529))) (node (node (lf 4093911053) (lf 14228185172) (lf 4093911053) (lf 4093911053)) (node (lf 69823216705583) (lf 1008922871206723668) (lf 69823216705583) (lf 69823216705583)) (node (lf 136904298930377) (lf 108861181181966) (lf 136904298930377) (lf 136904298930377)) (lf 16712130745))) (node (node (node (lf 1597603) (lf 3227961) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 1008919572671741982) (lf 12416524453) (lf 12416524453)) (node (lf 13893198019) (lf 1130507970141470742) (lf 13893198019) (lf 13893198019)) (node (lf 13134604257418382426148) (lf 104463671476246) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 43433863667727) (lf 3375473) (lf 43433863667727) (lf 43433863667727)) (node (lf 131404458745999) (lf 98967723868206) (lf 131404458745999) (lf 131404458745999)) (node (lf 132505178595533) (lf 15235317828) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056363) (lf 11006345252) (lf 2056363) (lf 2056363))) (node (node (lf 963853893275631750) (lf 102263641554998) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638307680295) (lf 112162668904506) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441748167) (lf 122055186694156) (lf 119311441748167) (lf 119311441748167)) (lf 2056439)) (node (node (lf 52231030448159) (lf 1106010) (lf 52231030448159) (lf 52231030448159)) (node (lf 12752191664) (lf 9371954913417183887446) (lf 12752191664) (lf 12752191664)) (node (lf 6510256205) (lf 84672327663636) (lf 6510256205) (lf 6510256205)) (lf 115457101795695841518534718))) (node (node (node (lf 1368199) (lf 3211591) (lf 1368199) (lf 1368199)) (node (lf 12550791339) (lf 737310) (lf 12550791339) (lf 12550791339)) (node (lf 936861435992506508) (lf 1022431474957811738) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040911015) (lf 747682204565684250) (lf 16040911015) (lf 16040911015))) (node (node (lf 2214731789) (lf 3449251) (lf 2214731789) (lf 2214731789)) (node (lf 97318524526737) (lf 126455514972206) (lf 97318524526737) (lf 97318524526737)) (node (lf 8855378520966094717072) (lf 6124958620587021942796) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1957999) (lf 999895880608219184) (lf 1957999) (lf 1957999))) (node (node (lf 14563877015) (lf 927843786745823290) (lf 14563877015) (lf 14563877015)) (node (lf 12416622745) (lf 8265069198701746569292) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571222) (lf 82472901722126) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7852564533)) (node (node (lf 53328528793617) (lf 16107044869) (lf 53328528793617) (lf 53328528793617)) (node (lf 55531042086981) (lf 9371972933313251541088) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825364451415) (lf 7010591491709087449108) (lf 69825364451415) (lf 69825364451415)) (lf 3293449))) (node (node (node (lf 1253521) (lf 3490135) (lf 1253521) (lf 1253521)) (node (lf 95119232770189) (lf 9371729710346070769708) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609573945543) (lf 1022431475628900388) (lf 122609573945543) (lf 122609573945543)) (node (lf 16711983305) (lf 104463939911706) (lf 16711983305) (lf 16711983305))) (node (node (lf 7674638256168252850316) (lf 102263641554974) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550840499) (lf 8855401024664405458996) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 8191029985643268849676) (lf 14430134419) (lf 14430134419)) (node (lf 16040911055) (lf 7674737348549831868472) (lf 16040911055) (lf 16040911055))) (node (node (lf 12483518602) (lf 963883579015348302) (lf 12483518602) (lf 12483518602)) (node (lf 105015911276699) (lf 117661569302606) (lf 105015911276699) (lf 105015911276699)) (node (lf 103972048137830297584074776) (lf 91268994875406) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 7986798647)) (node (node (lf 125905692565667) (lf 1116987273641295902) (lf 125905692565667) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 1022401787203895308) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123160269340878) (lf 5903651740395191353366) (lf 123160269340878) (lf 123160269340878)) (lf 3326231)))) (node (node (node (node (lf 1204357) (lf 3260721) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 123151745204254) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 1022408384810631188) (lf 14027399365) (lf 14027399365)) (node (lf 123709958062240) (lf 7010555464011580047382) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 3020038157) (lf 3424613) (lf 3020038157) (lf 3020038157)) (node (lf 91277957943849737030778894) (lf 116559775957036) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750412361) (lf 15235219512) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958125) (lf 114359947362336) (lf 1958125) (lf 1958125))) (node (node (lf 810731505810817156) (lf 1035923580867362862) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025317) (lf 14227767350) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098997070629994644) (lf 101164465455116) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 958515) (lf 114361960628286) (lf 958515) (lf 958515))) (node (node (lf 172045) (lf 1008923973335646294) (lf 172045) (lf 172045)) (node (lf 69823216672799) (lf 125358553464916) (lf 69823216672799) (lf 69823216672799)) (node (lf 9150593986187843240088) (lf 122055320911886) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 1121531563521802424))) (node (node (node (lf 303109) (lf 3391803) (lf 303109) (lf 303109)) (node (lf 1515689) (lf 963886874261880862) (lf 1515689) (lf 1515689)) (node (lf 42336231399437) (lf 1022439171270885398) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676933) (lf 8191327228716233981974) (lf 15906676933) (lf 15906676933))) (node (node (lf 113811198713999) (lf 3482023) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781505959783715651726) (lf 1144009971319881774) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132506252353743) (lf 1130525565549002822) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584194661) (lf 828753594928267302) (lf 7584194661) (lf 7584194661))) (node (node (lf 1253401) (lf 116557158711350) (lf 1253401) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 8265105217603160948794) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110881943) (lf 6124985643284297842702) (lf 122610110881943) (lf 122610110881943)) (lf 2056419)) (node (node (lf 34636696870927) (lf 15033491552) (lf 34636696870927) (lf 34636696870927)) (node (lf 12349472928) (lf 139652339056726) (lf 12349472928) (lf 12349472928)) (node (lf 1826911) (lf 87970862596116) (lf 1826911) (lf 1826911)) (lf 1148555360443678910))) (node (node (node (lf 598033) (lf 3440975) (lf 598033) (lf 598033)) (node (lf 6862972516324592599178) (lf 1080987063388209182) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062963875027648652) (lf 15234973722) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9076870067985174806694) (lf 792718200839471130) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436088337) (lf 3416479) (lf 5436088337) (lf 5436088337)) (node (lf 16174686383) (lf 837768490630168628) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 5682263784414951669772) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 107763951239216) (lf 7584210991) (lf 7584210991))) (node (node (lf 12416458905) (lf 102263507599418) (lf 12416458905) (lf 12416458905)) (node (lf 16711622825) (lf 117661435084876) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 693632411967373326) (lf 1777753) (lf 1777753)) (lf 16712114357)) (node (node (lf 2617548835) (lf 16644087928) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 136354475212896) (lf 125907840311491) (lf 125907840311491)) (node (lf 69825364451359) (lf 936830091722719252) (lf 69825364451359) (lf 69825364451359)) (lf 3244303))) (node (node (node (lf 1646745) (lf 3277145) (lf 1646745) (lf 1646745)) (node (lf 130303739076749) (lf 9371756731943835041836) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609573945487) (lf 1022421580158320678) (lf 122609573945487) (lf 122609573945487)) (node (lf 1117024664420122824) (lf 8191291202118238208026) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 10134659219) (lf 126452897726494) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 12080332852) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369429) (lf 693631312455745548) (lf 48933972369429) (lf 48933972369429)) (node (lf 16040714415) (lf 8191327247407931654200) (lf 16040714415) (lf 16040714415))) (node (node (lf 2214813709) (lf 1080977169327194190) (lf 2214813709) (lf 2214813709)) (node (lf 1126004372998013082) (lf 1080977167783510094) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 136903762043093) (lf 7010591488410552565774) (lf 136903762043093) (lf 136903762043093)) (lf 16712130775)) (node (node (lf 125906229502117) (lf 95661135872030) (lf 125906229502117) (lf 125906229502117)) (node (lf 7896134315035445444742) (lf 1022439170599796748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139652943757518) (lf 7674539171474529533974) (lf 139652943757518) (lf 139652943757518)) (lf 3178789)))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 1204359) (lf 1204359)) (node (lf 3288670245) (lf 963872580610506782) (lf 3288670245) (lf 3288670245)) (node (lf 1712329) (lf 1022435872601735188) (lf 1712329) (lf 1712329)) (node (lf 827491) (lf 8191183113528157863958) (lf 827491) (lf 827491))) (node (node (lf 112711552835723) (lf 3408231) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524477583) (lf 9371954890327439704108) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192781) (lf 124808529051708) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941675) (lf 747687702123823140) (lf 1941675) (lf 1941675))) (node (node (lf 954862087250813060) (lf 11678048302) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1098979476296319124) (lf 737334) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 48934106488855) (lf 8191210129628363997196) (lf 48934106488855) (lf 48934106488855)) (node (lf 811059) (lf 114362363281476) (lf 811059) (lf 811059))) (node (node (lf 18144022454287) (lf 14362402902) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114325167) (lf 139652204838996) (lf 17114325167) (lf 17114325167)) (node (lf 6376087579) (lf 7010438369321756573716) (lf 6376087579) (lf 6376087579)) (lf 1007675))) (node (node (node (lf 1351813) (lf 3522875) (lf 1351813) (lf 1351813)) (node (lf 3959808043) (lf 117653784674334) (lf 3959808043) (lf 3959808043)) (node (lf 5167947789) (lf 1022405086678351898) (lf 5167947789) (lf 5167947789)) (node (lf 15369543845) (lf 720660606801412122) (lf 15369543845) (lf 15369543845))) (node (node (lf 7600842263877932630150) (lf 3391859) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695688749) (lf 113261375242286) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178579145) (lf 15235416144) (lf 132505178579145) (lf 132505178579145)) (node (lf 7315693613) (lf 8191210143922015158310) (lf 7315693613) (lf 7315693613))) (node (node (lf 3825410069) (lf 126452763508790) (lf 3825410069) (lf 3825410069)) (node (lf 66524279136309) (lf 12482986042) (lf 66524279136309) (lf 66524279136309)) (node (lf 122609976631495) (lf 5682272792713718054926) (lf 122609976631495) (lf 122609976631495)) (lf 1859763)) (node (node (lf 52228882882575) (lf 15301927012) (lf 52228882882575) (lf 52228882882575)) (node (lf 13356277955) (lf 1144037459110920282) (lf 13356277955) (lf 13356277955)) (node (lf 53332690034719) (lf 90169885884436) (lf 53332690034719) (lf 53332690034719)) (lf 3162371))) (node (node (node (lf 1187975) (lf 3211601) (lf 1187975) (lf 1187975)) (node (lf 33538393350157) (lf 15435874334) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232238784527) (lf 1130525562998865952) (lf 52232238784527) (lf 52232238784527)) (node (lf 16712081639) (lf 8191183115727181119514) (lf 16712081639) (lf 16712081639))) (node (node (lf 11879456911) (lf 3441023) (lf 11879456911) (lf 11879456911)) (node (lf 16174686381) (lf 1144013269854765108) (lf 16174686381) (lf 16174686381)) (node (lf 5839151171) (lf 7010429357724455305228) (lf 5839151171) (lf 5839151171)) (node (lf 8523735119) (lf 118759067680816) (lf 8523735119) (lf 8523735119))) (node (node (lf 1269787) (lf 12483354682) (lf 1269787) (lf 1269787)) (node (lf 34638710399003) (lf 126457528238156) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769431) (lf 6125039686479826386958) (lf 66526963769431) (lf 66526963769431)) (lf 8523817079)) (node (node (lf 11476983971) (lf 17046741118) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 139653278580836) (lf 125908377247941) (lf 125908377247941)) (node (lf 69825364353055) (lf 104463537258516) (lf 69825364353055) (lf 69825364353055)) (lf 3195157))) (node (node (node (lf 1812062219) (lf 3440987) (lf 1812062219) (lf 1812062219)) (node (lf 1062946280693907596) (lf 1144008871808253996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 131406606491847) (lf 1022435873809694758) (lf 131406606491847) (lf 131406606491847)) (node (lf 1117024664419893416) (lf 91270202834976) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 10403111059) (lf 1105950) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286629) (lf 126455917625396) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972254741) (lf 720652910220017676) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312605488510795824) (lf 891817184522125372) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 4093861909) (lf 1144027564110495822) (lf 4093861909) (lf 4093861909)) (node (lf 4094124085) (lf 8855446074954330406990) (lf 4094124085) (lf 4094124085)) (node (lf 123709622509721) (lf 101164599672846) (lf 123709622509721) (lf 123709622509721)) (lf 1144050661371723990)) (node (node (lf 8412526040113556504708) (lf 1116988373152940062) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466157489704943750) (lf 1022401787338113038) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6510338081) (lf 720658407778156566) (lf 6510338081) (lf 6510338081)) (lf 3227943))))) (node (node (node (node (node (lf 155659) (lf 3359023) (lf 155659) (lf 155659)) (node (lf 88858040197222780681601030) (lf 1008905279020367902) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416069) (lf 1022435872199081998) (lf 5436416069) (lf 5436416069)) (node (lf 53332287299617) (lf 87970996813846) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 10403045515) (lf 3277151) (lf 10403045515) (lf 10403045515)) (node (lf 26941189316623) (lf 7600977387255553949740) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781587041621250719886) (lf 11811971120) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 909411) (lf 10737909792) (lf 909411) (lf 909411))) (node (node (lf 7748434236364146507923) (lf 11543814188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 1008908577555300406) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771093) (lf 738667308729532428) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507191877809) (lf 999906875724562492) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214764557) (lf 14227767301) (lf 2214764557) (lf 2214764557)) (node (lf 34638576148511) (lf 136353267253326) (lf 34638576148511) (lf 34638576148511)) (node (lf 123709622493337) (lf 104463134605326) (lf 123709622493337) (lf 123709622493337)) (lf 13872496543863466033208))) (node (node (node (lf 1597579) (lf 3473719) (lf 1597579) (lf 1597579)) (node (lf 12416524455) (lf 1144016568389681182) (lf 12416524455) (lf 12416524455)) (node (lf 13893214411) (lf 1022405086409916438) (lf 13893214411) (lf 13893214411)) (node (lf 1859747) (lf 7674701301061115166742) (lf 1859747) (lf 1859747))) (node (node (lf 918828891447050372) (lf 3391851) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015105904783) (lf 136350985551916) (lf 105015105904783) (lf 105015105904783)) (node (lf 101553901350691461298454544) (lf 1130525565012131902) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859787) (lf 101166076067876) (lf 1859787) (lf 1859787))) (node (node (lf 84023517546404981246148614) (lf 12080701492) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 16107044918) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215052822) (lf 8191291194421656813580) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007267) (lf 122059750096976) (lf 2007267) (lf 2007267))) (node (node (lf 52229017165847) (lf 737285) (lf 52229017165847) (lf 52229017165847)) (node (lf 12819243169) (lf 1144031961552732246) (lf 12819243169) (lf 12819243169)) (node (lf 6107603021) (lf 693635710502256660) (lf 6107603021) (lf 6107603021)) (lf 14093884496544902529086))) (node (node (node (lf 581639) (lf 3260741) (lf 581639) (lf 581639)) (node (lf 12550774955) (lf 123151745499166) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323533) (lf 124804905009178) (lf 130306155323533) (lf 130306155323533)) (node (lf 108203214782563297027211302) (lf 87971265249306) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 2214731791) (lf 3375481) (lf 2214731791) (lf 2214731791)) (node (lf 11216124826914660876304) (lf 9371954891426951331886) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132506252353681) (lf 16846143582) (lf 132506252353681) (lf 132506252353681)) (node (lf 15906676941) (lf 122056931524646) (lf 15906676941) (lf 15906676941))) (node (node (lf 10268893333) (lf 1105974) (lf 10268893333) (lf 10268893333)) (node (lf 11511308765289750265880) (lf 131953878499386) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 135804116066455) (lf 7010438366023221690382) (lf 135804116066455) (lf 135804116066455)) (lf 8121131093)) (node (node (lf 1318945) (lf 15436144742) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 16643981402) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332689936415) (lf 7010555462912068419604) (lf 53332689936415) (lf 53332689936415)) (lf 3211529))) (node (node (node (lf 1253509) (lf 3408215) (lf 1253509) (lf 1253509)) (node (lf 90673421238057828838834188) (lf 7527055302971760164908) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858300615) (lf 124805576097828) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712081637) (lf 7674701303260138422298) (lf 16712081637) (lf 16712081637))) (node (node (lf 11879587985) (lf 1105925) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 8855364995867386429492) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 6124994649384040972300) (lf 14295916739) (lf 14295916739)) (node (lf 16175194319) (lf 8191210153817619808312) (lf 16175194319) (lf 16175194319))) (node (node (lf 102264984453258) (lf 13691297868) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178115550791936065562) (lf 963883575995449422) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426865689) (lf 7674584203072756809742) (lf 66526426865689) (lf 66526426865689)) (lf 8523800663)) (node (node (lf 55528894341157) (lf 918828887084204062) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 139654083887216) (lf 1630279) (lf 1630279)) (node (lf 140202833862863) (lf 114359142055956) (lf 140202833862863) (lf 140202833862863)) (lf 3227927)))) (node (node (node (node (lf 548883) (lf 3506479) (lf 548883) (lf 548883)) (node (lf 1035920284480454790) (lf 102258474139678) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399367) (lf 1022401787740766228) (lf 14027399367) (lf 14027399367)) (node (lf 123710025113761) (lf 7969741119849947774998) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 13624369291) (lf 3514795) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 112161729380396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 1022431476971077688) (lf 1712209) (lf 1712209)) (node (lf 811051) (lf 104464342564896) (lf 811051) (lf 811051))) (node (node (lf 117108257235091) (lf 837765197262700590) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973740181) (lf 13690830902) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098997070630109332) (lf 96766418878476) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1085498367919390896) (lf 999917870841004092) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 270349) (lf 1144030862511161428) (lf 270349) (lf 270349)) (node (lf 69823216705567) (lf 1035944469373599828) (lf 69823216705567) (lf 69823216705567)) (node (lf 136904298930329) (lf 114358739402766) (lf 136904298930329) (lf 136904298930329)) (lf 16712114393))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384613) (lf 1080977167783411742) (lf 1384613) (lf 1384613)) (node (lf 13893197963) (lf 1022425977131155478) (lf 13893197963) (lf 13893197963)) (node (lf 13134568224772871192612) (lf 8191246163922941165590) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 81604190059559036492267526) (lf 3408241) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7010555477762724118670) (lf 9371756733043346669614) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858316945) (lf 1022431477910601798) (lf 114912858316945) (lf 114912858316945)) (node (lf 1663147) (lf 104464611000356) (lf 1663147) (lf 1663147))) (node (node (lf 963853893275631750) (lf 112159246352438) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638307581975) (lf 8265069188806141919290) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748119) (lf 5534689832924518449166) (lf 119311441748119) (lf 119311441748119)) (lf 2023651)) (node (node (lf 17044242358287) (lf 139647037456474) (lf 17044242358287) (lf 17044242358287)) (node (lf 12752191648) (lf 126458199326806) (lf 12752191648) (lf 12752191648)) (node (lf 794709) (lf 720657308266528788) (lf 794709) (lf 794709)) (lf 140204310257855))) (node (node (node (lf 1630343) (lf 3227975) (lf 1630343) (lf 1630343)) (node (lf 11745452171) (lf 139646433181726) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 1022435873004388378) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577781959) (lf 7010510430214329516058) (lf 16577781959) (lf 16577781959))) (node (node (lf 3288473613) (lf 3473785) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849709) (lf 131953073193006) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609906966672) (lf 7010402336126691033100) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7584211047) (lf 11811651632) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805780629) (lf 954865384510095418) (lf 10805780629) (lf 10805780629)) (node (lf 16711622837) (lf 113263388508236) (lf 16711622837) (lf 16711622837)) (node (lf 9076770979996205891734) (lf 5903651735997144842254) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 7852433461)) (node (node (lf 15100813465) (lf 16107217008) (lf 15100813465) (lf 15100813465)) (node (lf 97926090784102505085681668) (lf 126458870415456) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 52232909938719) (lf 7674674278363839266836) (lf 52232909938719) (lf 52232909938719)) (lf 3326217))) (node (node (node (lf 1384593) (lf 3178841) (lf 1384593) (lf 1384593)) (node (lf 97318390243469) (lf 810742494550982700) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967751) (lf 15235055652) (lf 131405666967751) (lf 131405666967751)) (node (lf 16711983273) (lf 107762474844186) (lf 16711983273) (lf 16711983273))) (node (node (lf 1204243) (lf 113258757996574) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 117659824472116) (lf 12148170915) (lf 12148170915)) (node (lf 963886882651390098) (lf 82472767504396) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16040911023) (lf 8191246182614638837816) (lf 16040911023) (lf 16040911023))) (node (node (lf 102264984453258) (lf 113258758094926) (lf 102264984453258) (lf 102264984453258)) (node (lf 105015911211163) (lf 9371909873022863589454) (lf 105015911211163) (lf 105015911211163)) (node (lf 103972048137830297449857048) (lf 7010555459613533536270) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 7986667575)) (node (node (lf 125906229436579) (lf 11543085086) (lf 125906229436579) (lf 125906229436579)) (node (lf 127007486173379) (lf 1022405085738827788) (lf 127007486173379) (lf 127007486173379)) (node (lf 139653010940118) (lf 6493947550754970746902) (lf 139653010940118) (lf 139653010940118)) (lf 3408159)))) (node (node (node (node (lf 1335429) (lf 3309873) (lf 1335429) (lf 1335429)) (node (lf 2751782949) (lf 442398) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 124804502355988) (lf 14564270277) (lf 14564270277)) (node (lf 123709957996704) (lf 8191147084731138834454) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 5167751181) (lf 3457381) (lf 5167751181) (lf 5167751181)) (node (lf 97318524510375) (lf 117659287601196) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192783) (lf 16845832248) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941731) (lf 8191327234213792120864) (lf 1941731) (lf 1941731))) (node (node (lf 954846693886673028) (lf 1080959577141149742) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702322458773) (lf 1035945568885194806) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 855760899175579660) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 122058542137406) (lf 974947) (lf 974947))) (node (node (lf 499733) (lf 1080981567373705302) (lf 499733) (lf 499733)) (node (lf 69823216607263) (lf 126458065109076) (lf 69823216607263) (lf 69823216607263)) (node (lf 9150562459341049888920) (lf 5903633724897170210836) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 2056315))) (node (node (node (lf 565253) (lf 3440955) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 116554273030174) (lf 1400875) (lf 1400875)) (node (lf 5436448837) (lf 1130525562327777302) (lf 5436448837) (lf 5436448837)) (node (lf 15906676901) (lf 118757322850326) (lf 15906676901) (lf 15906676901))) (node (node (lf 113811198697611) (lf 3506545) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781505959783715618958) (lf 102266258800686) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123709085573265) (lf 15235334214) (lf 123709085573265) (lf 123709085573265)) (node (lf 7584194637) (lf 101166210285606) (lf 7584194637) (lf 7584194637))) (node (node (lf 1677910037) (lf 117656670355510) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 117660227125306) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 7010429358823966933006) (lf 135804250415303) (lf 135804250415303)) (lf 2056403)) (node (node (lf 52228882915343) (lf 1144037459715145824) (lf 52228882915343) (lf 52228882915343)) (node (lf 1597507) (lf 1035951066443415642) (lf 1597507) (lf 1597507)) (node (lf 53332690034775) (lf 6125057704176870785044) (lf 53332690034775) (lf 53332690034775)) (lf 1148555360443547838))) (node (node (node (lf 598057) (lf 3457359) (lf 598057) (lf 598057)) (node (lf 1417261) (lf 15033171998) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 16845586458) (lf 1695823) (lf 1695823)) (node (lf 16175128805) (lf 7010555466210603302938) (lf 16175128805) (lf 16175128805))) (node (node (lf 5436219409) (lf 3359103) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849681) (lf 918833285130797108) (lf 132503030849681) (lf 132503030849681)) (node (lf 5839167571) (lf 5903624713299868942348) (lf 5839167571) (lf 5839167571)) (node (lf 8523735143) (lf 108863462883376) (lf 8523735143) (lf 8523735143))) (node (node (lf 14563942553) (lf 1035930177802911802) (lf 14563942553) (lf 14563942553)) (node (lf 16711622809) (lf 13690945612) (lf 16711622809) (lf 16711622809)) (node (lf 53332287348821) (lf 7010456380421731205134) (lf 53332287348821) (lf 53332287348821)) (lf 16443547861)) (node (node (lf 11208532131) (lf 16644104312) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 139653010145376) (lf 125908377182403) (lf 125908377182403)) (node (lf 69825364418639) (lf 999880487445430292) (lf 69825364418639) (lf 69825364418639)) (lf 3260687))) (node (node (node (lf 1646761) (lf 3293529) (lf 1646761) (lf 1646761)) (node (lf 792728653582860428) (lf 837764092583657516) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131405666967695) (lf 1130507971215212582) (lf 131405666967695) (lf 131405666967695)) (node (lf 1117024664420122792) (lf 114359544709146) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 10403094675) (lf 245765) (lf 10403094675) (lf 10403094675)) (node (lf 837768498751226002) (lf 123157382692916) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 46734814781461) (lf 7010456379322219577356) (lf 46734814781461) (lf 46734814781461)) (node (lf 1974385) (lf 118759604551736) (lf 1974385) (lf 1974385))) (node (node (lf 4093911067) (lf 13825064965) (lf 4093911067) (lf 4093911067)) (node (lf 1126002723126591642) (lf 13825163342) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 119311441764505) (lf 7305739393590442262542) (lf 119311441764505) (lf 119311441764505)) (lf 17114783975)) (node (node (lf 6641602578041397330052) (lf 837765192095219742) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486430125394151096454) (lf 15234859020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1843297) (lf 7969687076654419230742) (lf 1843297) (lf 1843297)) (lf 3195173)))) (node (node (node (node (lf 1335431) (lf 3473717) (lf 1335431) (lf 1335431)) (node (lf 3825541157) (lf 102260621656094) (lf 3825541157) (lf 3825541157)) (node (lf 1777865) (lf 1022439171136667668) (lf 1777865) (lf 1777865)) (node (lf 843875) (lf 101165136543766) (lf 843875) (lf 843875))) (node (node (lf 112711552868493) (lf 3424615) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221927) (lf 125355869110316) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750395921) (lf 124809065988156) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958115) (lf 7231871364596804927524) (lf 1958115) (lf 1958115))) (node (node (lf 1237015) (lf 1144009971790233646) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 15033172022) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641470535) (lf 104463000387596) (lf 52232641470535) (lf 52232641470535)) (node (lf 679987) (lf 114362497499206) (lf 679987) (lf 679987))) (node (node (lf 34636831121435) (lf 1144031962157006934) (lf 34636831121435) (lf 34636831121435)) (node (lf 140200551866543) (lf 1008923970718351446) (lf 140200551866543) (lf 140200551866543)) (node (lf 104576584825607806998102042) (lf 7969669061156398088212) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2089211))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 3959775267) (lf 1008923970718318622) (lf 3959775267) (lf 3959775267)) (node (lf 114912724082829) (lf 1130491477735243802) (lf 114912724082829) (lf 114912724082829)) (node (lf 9003074083391570215076) (lf 7010483408616565243930) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 927837190414786694) (lf 3424627) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 62125695688745) (lf 116559910174766) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353741) (lf 16846028880) (lf 132506252353741) (lf 132506252353741)) (node (lf 7315497005) (lf 104464745218086) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972893717) (lf 131950455947318) (lf 5972893717) (lf 5972893717)) (node (lf 66524279136297) (lf 123157785346106) (lf 66524279136297) (lf 66524279136297)) (node (lf 118211661586583) (lf 5903633721598635327502) (lf 118211661586583) (lf 118211661586583)) (lf 1728691)) (node (node (lf 52231030431767) (lf 1144039658604183652) (lf 52231030431767) (lf 52231030431767)) (node (lf 13624713411) (lf 1035953265466703962) (lf 13624713411) (lf 13624713411)) (node (lf 53332690001999) (lf 6789149498030877360148) (lf 53332690001999) (lf 53332690001999)) (lf 3514795))) (node (node (node (lf 1253511) (lf 3244369) (lf 1253511) (lf 1253511)) (node (lf 33538124849165) (lf 16107044894) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232104501263) (lf 15235022880) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175128777) (lf 101165404979226) (lf 16175128777) (lf 16175128777))) (node (node (lf 14026940559) (lf 3473791) (lf 14026940559) (lf 14026940559)) (node (lf 16174686377) (lf 7527109350565335220276) (lf 16174686377) (lf 16174686377)) (node (lf 5839151123) (lf 8191020978444014092300) (lf 5839151123) (lf 5839151123)) (node (lf 8523735087) (lf 122057602613296) (lf 8523735087) (lf 8523735087))) (node (node (lf 3959676955) (lf 1144016568860000314) (lf 3959676955) (lf 3959676955)) (node (lf 33539064487979) (lf 131955086458956) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526426882121) (lf 720654009731645454) (lf 66526426882121) (lf 66526426882121)) (lf 8121147495)) (node (node (lf 12013854883) (lf 17046757502) (lf 12013854883) (lf 12013854883)) (node (lf 7822338331541218279556) (lf 131956831289446) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 105784551419033653416149022) (lf 107762072190996) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277077))) (node (node (node (lf 9597722763) (lf 3473755) (lf 9597722763) (lf 9597722763)) (node (lf 1062944631225090188) (lf 7527109346167288709164) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122609439662223) (lf 1130525563401519142) (lf 122609439662223) (lf 122609439662223)) (node (lf 1117024664285675688) (lf 96767761055776) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 12013723795) (lf 810742499852582956) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286613) (lf 9371981916323250487348) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311307530437) (lf 7010483400919983849484) (lf 119311307530437) (lf 119311307530437)) (node (lf 13577312605488510795824) (lf 936853181466918972) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 221205) (lf 963886877416013908) (lf 221205) (lf 221205)) (node (lf 4094124077) (lf 123159127523406) (lf 4094124077) (lf 4094124077)) (node (lf 136903762043081) (lf 855761998687207438) (lf 136903762043081) (lf 136903762043081)) (lf 2039929)) (node (node (lf 8412526040113757855876) (lf 11677319198) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1646665) (lf 1130488178395004942) (lf 1646665) (lf 1646665)) (node (lf 53332690018385) (lf 7010483406417541988374) (lf 53332690018385) (lf 53332690018385)) (lf 3260711))))) (node (node (node (node (node (lf 286731) (lf 3408175) (lf 286731) (lf 286731)) (node (lf 127005338427555) (lf 1080962874132037662) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286981) (lf 1130525561790906382) (lf 5973286981) (lf 5973286981)) (node (lf 12986944728738332016672) (lf 90170020102166) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 11476787339) (lf 3318163) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994319) (lf 7896125292435443646508) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092566125297806) (lf 15235153968) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 909387) (lf 7674701306558673305632) (lf 909387) (lf 909387))) (node (node (lf 5704687637) (lf 11543830572) (lf 5704687637) (lf 5704687637)) (node (lf 93091568007182266614972436) (lf 12482723894) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134704470204565) (lf 90169349013516) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175177905) (lf 13153894460) (lf 16175177905) (lf 16175177905))) (node (node (lf 4093911061) (lf 14228168788) (lf 4093911061) (lf 4093911061)) (node (lf 69823216705591) (lf 139651802185806) (lf 69823216705591) (lf 69823216705591)) (node (lf 136903762026697) (lf 107761669537806) (lf 136903762026697) (lf 136903762026697)) (lf 1693419988130136120))) (node (node (node (lf 1335443) (lf 3522871) (lf 1335443) (lf 1335443)) (node (lf 1384615) (lf 13690830878) (lf 1384615) (lf 1384615)) (node (lf 13758980291) (lf 1022408384944848918) (lf 13758980291) (lf 13758980291)) (node (lf 1876069) (lf 7969849206241004863510) (lf 1876069) (lf 1876069))) (node (node (lf 918828891648401540) (lf 3457387) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015105872015) (lf 139649520484396) (lf 105015105872015) (lf 105015105872015)) (node (lf 101553901350691461164236816) (lf 15235268670) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1859755) (lf 936838887815741476) (lf 1859755) (lf 1859755))) (node (node (lf 118207768879251) (lf 1144013270325116980) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638441930775) (lf 16643981366) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038389123694614) (lf 114358605185036) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007251) (lf 122060286967896) (lf 2007251) (lf 2007251))) (node (node (lf 34636831121423) (lf 1089626) (lf 34636831121423) (lf 34636831121423)) (node (lf 12416589985) (lf 8855446079352376918102) (lf 12416589985) (lf 12416589985)) (node (lf 745557) (lf 7010456383720266088468) (lf 745557) (lf 745557)) (lf 14093884496544902398014))) (node (node (node (lf 1171591) (lf 3342661) (lf 1171591) (lf 1171591)) (node (lf 11611234443) (lf 131948912263198) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 1130507970409906202) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577847527) (lf 8191093043734633545754) (lf 16577847527) (lf 16577847527))) (node (node (lf 3288473615) (lf 3408249) (lf 3288473615) (lf 3288473615)) (node (lf 97318524526761) (lf 125356003328046) (lf 97318524526761) (lf 97318524526761)) (node (lf 8855446076609906966728) (lf 5682236762817187397644) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 15906676909) (lf 101166881374256) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805780631) (lf 139646903238710) (lf 10805780631) (lf 10805780631)) (node (lf 11511308765289616048152) (lf 136351925076026) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002144061571270) (lf 7305586271203111387150) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8121131061)) (node (node (lf 6509830175) (lf 1144040758115811430) (lf 6509830175) (lf 6509830175)) (node (lf 1613893) (lf 17046683738) (lf 1613893) (lf 1613893)) (node (lf 69825498701855) (lf 96766955749396) (lf 69825498701855) (lf 69825498701855)) (lf 3227913))) (node (node (node (lf 1384581) (lf 3424599) (lf 1384581) (lf 1384581)) (node (lf 97318390292645) (lf 8855220876281263800364) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609573945547) (lf 137999715631140) (lf 122609573945547) (lf 122609573945547)) (node (lf 16175112393) (lf 7969849208440028119066) (lf 16175112393) (lf 16175112393))) (node (node (lf 14027071633) (lf 8925921310) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 113261777895476) (lf 3959857203) (lf 3959857203)) (node (lf 14295916691) (lf 7010438364923710062604) (lf 14295916691) (lf 14295916691)) (node (lf 16175194287) (lf 104465953177656) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403070090) (lf 13691314252) (lf 10403070090) (lf 10403070090)) (node (lf 94905178124557991190806554) (lf 8265105228598277226574) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103971162662587912732344344) (lf 90169483231246) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 8523800631)) (node (node (lf 88253503491431971867082756) (lf 94564040146974) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687899719) (lf 139654620758136) (lf 56630687899719) (lf 56630687899719)) (node (lf 140202699579599) (lf 118757188632596) (lf 140202699579599) (lf 140202699579599)) (lf 3277079)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522863) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583082487942) (lf 117653515976734) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270279) (lf 1022405086275698708) (lf 14564270279) (lf 14564270279)) (node (lf 123709622460577) (lf 8191102048734865047574) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7453250302387237781643) (lf 3375461) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 8855364991469339918380) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750412365) (lf 1130525564609478712) (lf 53331750412365) (lf 53331750412365)) (node (lf 614443) (lf 7969930276531855818784) (lf 614443) (lf 614443))) (node (node (lf 117110136283283) (lf 918829990421299246) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 1008919572671742006) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 828739301277106188) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974965) (lf 14496235580) (lf 974965) (lf 974965))) (node (node (lf 499745) (lf 1144030862645379156) (lf 499745) (lf 499745)) (node (lf 34638307647519) (lf 14227816532) (lf 34638307647519) (lf 34638307647519)) (node (lf 9150593986187843240136) (lf 8191327224318187470862) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 16712114361))) (node (node (node (lf 106501) (lf 3309881) (lf 106501) (lf 106501)) (node (lf 12416589993) (lf 13825064990) (lf 12416589993) (lf 12416589993)) (node (lf 927853687049044106) (lf 1022431474689376278) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13134604253569890156580) (lf 108861718052886) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 81605370651179753903570950) (lf 3441009) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8781505959783715651750) (lf 837765192095285294) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573321) (lf 1022435875957178438) (lf 123709085573321) (lf 123709085573321)) (node (lf 9224444023323630321834) (lf 8191147093527231856678) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 117657945956486) (lf 113258623778870) (lf 117657945956486) (lf 117657945956486)) (node (lf 93696104730989123407855654) (lf 113262180548666) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881991) (lf 5682263785514463297550) (lf 122610110881991) (lf 122610110881991)) (lf 2023635)) (node (node (lf 34636696870935) (lf 15033171973) (lf 34636696870935) (lf 34636696870935)) (node (lf 12752126112) (lf 131955757547606) (lf 12752126112) (lf 12752126112)) (node (lf 794701) (lf 7010483405318030360596) (lf 794701) (lf 794701)) (lf 140203773386943))) (node (node (node (lf 204817) (lf 3260743) (lf 204817) (lf 204817)) (node (lf 12550758563) (lf 1026943867054456862) (lf 12550758563) (lf 12550758563)) (node (lf 1062963875027697804) (lf 1022439171539320858) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16577781927) (lf 8191102050933888303130) (lf 16577781927) (lf 16577781927))) (node (node (lf 5435957261) (lf 3187075) (lf 5435957261) (lf 5435957261)) (node (lf 11879702697) (lf 136351119769646) (lf 11879702697) (lf 11879702697)) (node (lf 8855446076609906933904) (lf 8190993956846249820172) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8523751535) (lf 8191210149419573297200) (lf 8523751535) (lf 8523751535))) (node (node (lf 12416393365) (lf 963872583764852794) (lf 12416393365) (lf 12416393365)) (node (lf 136901614280873) (lf 116561923440716) (lf 136901614280873) (lf 136901614280873)) (node (lf 9076798002144061472918) (lf 6125012664882062114830) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16712114405)) (node (node (lf 15100813457) (lf 16107233392) (lf 15100813457) (lf 15100813457)) (node (lf 97926681115943860034904068) (lf 9371981940512506298464) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 69825364451407) (lf 101165002326036) (lf 69825364451407) (lf 69825364451407)) (lf 3195149))) (node (node (node (lf 1646737) (lf 3211609) (lf 1646737) (lf 1646737)) (node (lf 130304007577765) (lf 7896017206044386557996) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858267791) (lf 16845668388) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712081609) (lf 8191246166121964421146) (lf 16712081609) (lf 16712081609))) (node (node (lf 1543675923) (lf 116557158711326) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 1035926877187555380) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 5903651734897633214476) (lf 1744981) (lf 1744981)) (node (lf 17114718415) (lf 8191291218610912624696) (lf 17114718415) (lf 17114718415))) (node (node (lf 102264984453258) (lf 1008919575289135182) (lf 102264984453258) (lf 102264984453258)) (node (lf 1126004372998078634) (lf 1008919572671840334) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709622509781) (lf 8191147080333092323342) (lf 123709622509781) (lf 123709622509781)) (lf 17114800375)) (node (node (lf 99517413531813) (lf 1144008871808172062) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023044291) (lf 124803965485068) (lf 127008023044291) (lf 127008023044291)) (node (lf 139653010940110) (lf 693636810013884438) (lf 139653010940110) (lf 139653010940110)) (lf 3490079)))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 1597573) (lf 1597573)) (node (lf 3288670247) (lf 139646432886814) (lf 3288670247) (lf 3288670247)) (node (lf 1646789) (lf 1022425976996937748) (lf 1646789) (lf 1646789)) (node (lf 1013431976446263456) (lf 96767089967126) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 81000834017446539126980612) (lf 3539301) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524510351) (lf 11543461932) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750412305) (lf 124807723647036) (lf 53331750412305) (lf 53331750412305)) (node (lf 2056429) (lf 118757993938976) (lf 2056429) (lf 2056429))) (node (node (lf 7822230218758660702340) (lf 11677319173) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 828761849185206420) (lf 14362001462) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 52232775721031) (lf 999876089398919180) (lf 52232775721031) (lf 52232775721031)) (node (lf 974931) (lf 7674737355146901635140) (lf 974931) (lf 974931))) (node (node (lf 499725) (lf 14362001413) (lf 499725) (lf 499725)) (node (lf 12819325103) (lf 131955623329876) (lf 12819325103) (lf 12819325103)) (node (lf 9150593986187843141784) (lf 6124994653782087483412) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 1040507))) (node (node (node (lf 1155205) (lf 3473723) (lf 1155205) (lf 1155205)) (node (lf 3154485291) (lf 14227767326) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 10067140630) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443547845) (lf 122055857782806) (lf 16443547845) (lf 16443547845))) (node (node (lf 783705509597364358) (lf 3539313) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959233624260750) (lf 9371783754641110941742) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178595473) (lf 1022435876628267088) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584194605) (lf 855775192826740774) (lf 7584194605) (lf 7584194605))) (node (node (lf 3825410071) (lf 8926216246) (lf 3825410071) (lf 3825410071)) (node (lf 31339772813353) (lf 1008908577555562554) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441649815) (lf 8191020979543525720078) (lf 119311441649815) (lf 119311441649815)) (lf 2056371)) (node (node (lf 52231030431771) (lf 15301640197) (lf 52231030431771) (lf 52231030431771)) (node (lf 4765294659) (lf 1080987063388209242) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034767) (lf 738671706776043540) (lf 53332690034767) (lf 53332690034767)) (lf 1148555359906676926))) (node (node (node (lf 79791760605869320014184452) (lf 3490127) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538393350181) (lf 1144037459110920222) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232238784583) (lf 124805307662368) (lf 52232238784583) (lf 52232238784583)) (node (lf 16711999717) (lf 96767358402586) (lf 16711999717) (lf 16711999717))) (node (node (lf 9731956877) (lf 3383707) (lf 9731956877) (lf 9731956877)) (node (lf 11879686313) (lf 954862082686631988) (lf 11879686313) (lf 11879686313)) (node (lf 6107603027) (lf 6789068428839538032652) (lf 6107603027) (lf 6107603027)) (node (lf 7449927759) (lf 114361021104176) (lf 7449927759) (lf 7449927759))) (node (node (lf 14564139161) (lf 12482723845) (lf 14564139161) (lf 14564139161)) (node (lf 1116994424494424216) (lf 123158993305676) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 66526426882133) (lf 8191048001141289992206) (lf 66526426882133) (lf 66526426882133)) (lf 16443547829)) (node (node (lf 11476967587) (lf 1144050653720461432) (lf 11476967587) (lf 11476967587)) (node (lf 117111747322053) (lf 9371981942711529554020) (lf 117111747322053) (lf 117111747322053)) (node (lf 52232641437727) (lf 9932603412) (lf 52232641437727) (lf 52232641437727)) (lf 3293455))) (node (node (node (lf 7379454317793767374980) (lf 3342681) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1062946280693907620) (lf 918828887084285996) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122609439695047) (lf 1022425978204897318) (lf 122609439695047) (lf 122609439695047)) (node (lf 1080990369708572840) (lf 118757591285786) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 12013707411) (lf 1089566) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 9371954894725486215220) (lf 1482805) (lf 1482805)) (node (lf 5973385285) (lf 8191048000041778364428) (lf 5973385285) (lf 5973385285)) (node (lf 1657386792662171728) (lf 122058139484216) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 270363) (lf 13825515598) (lf 270363) (lf 270363)) (node (lf 9224227823600260169882) (lf 1144027563506221134) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709622509769) (lf 7674674275065304383502) (lf 123709622509769) (lf 123709622509769)) (lf 17114783959)) (node (node (lf 8412490009117514285188) (lf 954858784151683102) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 16845471756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510338137) (lf 8191048005539336503318) (lf 6510338137) (lf 6510338137)) (lf 3260709)))) (node (node (node (node (lf 1597575) (lf 3522869) (lf 1597575) (lf 1597575)) (node (lf 3825606697) (lf 1008908577555300382) (lf 3825606697) (lf 3825606697)) (node (lf 5302231115) (lf 15234924564) (lf 5302231115) (lf 5302231115)) (node (lf 1876195) (lf 855766396733718550) (lf 1876195) (lf 1876195))) (node (node (lf 774698310208405636) (lf 3457383) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015240155279) (lf 126455380754476) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192777) (lf 124809468690492) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056431) (lf 91270471270436) (lf 2056431) (lf 2056431))) (node (node (lf 47832447049751) (lf 1144009971924451374) (lf 47832447049751) (lf 47832447049751)) (node (lf 1098977826827436180) (lf 1144037459110920246) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232641372183) (lf 8191237151226128269324) (lf 52232641372183) (lf 52232641372183)) (node (lf 111830139851395718072385586) (lf 118760544075846) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52229017165851) (lf 126452897726554) (lf 52229017165851) (lf 52229017165851)) (node (lf 139650796044462) (lf 1035945568885227606) (lf 139650796044462) (lf 139650796044462)) (node (lf 6510305365) (lf 8191029990041315360788) (lf 6510305365) (lf 6510305365)) (lf 2056379))) (node (node (node (lf 122887) (lf 3547567) (lf 122887) (lf 122887)) (node (lf 3959775243) (lf 1117010363385823262) (lf 3959775243) (lf 3959775243)) (node (lf 112713566560397) (lf 1022407285701640218) (lf 112713566560397) (lf 112713566560397)) (node (lf 1892455) (lf 7674566195271317061658) (lf 1892455) (lf 1892455))) (node (node (lf 927837190347636870) (lf 3473779) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 62125695688721) (lf 117659421818926) (lf 62125695688721) (lf 62125695688721)) (node (lf 123709085556881) (lf 1022439175700070488) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175177957) (lf 108862791794726) (lf 16175177957) (lf 16175177957))) (node (node (lf 3825475609) (lf 442373) (lf 3825475609) (lf 3825475609)) (node (lf 66524279136281) (lf 9371954898024021098554) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804653068487) (lf 6124994650483552600078) (lf 135804653068487) (lf 135804653068487)) (lf 9224480056518695862450)) (node (node (lf 52231030431759) (lf 1144039658738401380) (lf 52231030431759) (lf 52231030431759)) (node (lf 14161584323) (lf 15301640282) (lf 14161584323) (lf 14161584323)) (node (lf 69825498701911) (lf 747678906030800916) (lf 69825498701911) (lf 69825498701911)) (lf 3547567))) (node (node (node (lf 1384583) (lf 3260753) (lf 1384583) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 16643981342) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100949364644900102929465414) (lf 16845635616) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175128745) (lf 855768595756974106) (lf 16175128745) (lf 16175128745))) (node (node (lf 10805715085) (lf 3506559) (lf 10805715085) (lf 10805715085)) (node (lf 16174686353) (lf 102266661453876) (lf 16174686353) (lf 16174686353)) (node (lf 6107586627) (lf 81373255860236) (lf 6107586627) (lf 6107586627)) (node (lf 7449731119) (lf 855785088431390776) (lf 7449731119) (lf 7449731119))) (node (node (lf 6107160603) (lf 927853682484691020) (lf 6107160603) (lf 6107160603)) (node (lf 94905178124558541550665770) (lf 139651667968076) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882073) (lf 7010483402019495477262) (lf 66526426882073) (lf 66526426882073)) (lf 8121147479)) (node (node (lf 8338730055520019054755) (lf 810742494416699422) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 136354877866086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 105785658228184424664121374) (lf 8191246162823429537812) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326229))) (node (node (node (lf 10403029131) (lf 3490139) (lf 10403029131) (lf 10403029131)) (node (lf 1062946280693858444) (lf 837764094731173932) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 131406606491791) (lf 15235072038) (lf 131406606491791) (lf 131406606491791)) (node (lf 909421) (lf 101165807632416) (lf 909421) (lf 909421))) (node (node (lf 14161207443) (lf 94567060127788) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 131953475846196) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530389) (lf 8191075021639542636556) (lf 119311307530389) (lf 119311307530389)) (node (lf 1657386792661942320) (lf 972881979022753852) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 4093861901) (lf 116557158760532) (lf 4093861901) (lf 4093861901)) (node (lf 4094074925) (lf 9371954909019137376334) (lf 4094074925) (lf 4094074925)) (node (lf 136903762043033) (lf 999877188910546958) (lf 136903762043033) (lf 136903762043033)) (lf 66528305946681)) (node (node (lf 1368103) (lf 1144009971319816222) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 1022405085873045518) (lf 4899528773) (lf 4899528773)) (node (lf 6510288977) (lf 7674566193072293806102) (lf 6510288977) (lf 6510288977)) (lf 3375405))))))
set_option maxRecDepth 524288 in
private def p30484 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d7c7da45218ed214847db86409f6b1e745e38b9b0b3e2f525fbc79d178e1aa434f8cc50b6e16d45c38bb30902121c2bf80db1ee52d7e33786710f3a262c4ee870b0b1a160c03b8b9b01c21e745e386a9089e16945af498b8e16196c3388c210c3619bc354869f131616342bc8bcd1f6a2fdc3b287950d521a7c3cf8047009a256c4e29045090a1b54819c7ab206625e25fbd04900ee038462f818d17ed1f3e46887ce9f6b266c8164bcd8b662f342e585cf13362dac03b80db090d2f362d989ab174601dc2ea80db090e2dd24c5c70b0ce219bc354869f13162ee44d5904b0b66170c2df8b751746121c2bf80db00ed262e32d866f13162f34828857f1752172c3b186d50f3e2cf415c879505b60b4c54c8ac304720e2c8278fb4a0a326cc816504f84062c724c5c65b0f3e16e434f86a90f2a308430d870b1316412a826c59f1661412e3378cc50f3a17b42bf902ca0930554823c0e500ed41161c3838b05a62ac2821c38720830e2c558498b8b72011c026895b138a121436a8763128a25e41c387ab11ba22cc44f9017133615cc2cf898a992b12f42c189670b4a262a63ac20318e93086332866f0ce2308464a8c210d3e1c345df89b9137601dc26284c1179216845ac503f81ce01da64ac9b9137640b2610c7370e561c8c3328ca106aa1e4c64a81510636308417e8af8a07b17a466247f58fea1f1281ccf3510411f2602b87c910e51f1e81c87c6a07710240a086050ada129c438c8712073230c42e4f818d561a7c7c08077008e0ada4dfc9bd137e01da81bc0dd00ed40d62d28b92a06723747d99016a063055c03b416b85a60ec20b4c16b004205a2817c5cf16d540b616f82dd00ed40ae37382b2a0530d8c41d859c8a27086c0f3450b8a161c9c289502787860eec2844fdd8f3a1bc47ee483b907620fc44050258f3a1dd437487b2a0471e6c1c3888aa0331db480c5003a0061eca433c8cb10cd215e4468856a04320fc41d501f85920aca80ec8251f6722cc44f46918d223ecc41b4fb18f360e1c7d8501b87d232d27dcc61d1f71406608f8332a02f0fa43205015810a059a809c1770312369a808c3db08a1403e2558484a01b1094224500b882e01da804c7c900ad20ae461882aa00f08b433d487590ea20be443882ea00b13642914ff18ade3fc23ffc6510cf11f063e087fea0071cc41b750018d9e1e8a7ffc6e70e19229e45386909ffb1b8c3d84ffb8dce0aba7fcc7770f613fde3cf824b072e0dca7fac24b0d5d3fce1ed84489fcb3f944334ff189c6152a7f7c7290e7a14323d4c7970f513fb6037807303a13fae37187b691171d9c3d347bd8f7a222a7f4c0fb0261164e2aa85228b1f163c03985929fcf1394273802c8a9f1e7c3bb83990f6915262a7872f0a911e9636e87970ece0e443d24fe59196236a7f1c42d085600b27f0c7970ec61b543d246458c3a19127efc6210dd60fc43bc86529fbb0e743d94fdb8c42189410548a58d220a3445288d3100d21fe3de887e9fb3161403b4fd791a621e27eac429084e00b27e9c02902cd3efe7df88da9fa3188c312802c9f9f1d942ea87a29f9b23544554fbb8d6e3eec37c8805900a235c4554fcb8d923e227e4c6cf1f8f1e5c3d24fc584960aca407c61f0d8e3e223dfc7bf101d3f0e3218fc190123efe465889c9f7b08ec1464fbb846e0aec1464f2d9e5a1a427dcc3e90c893ede44f88b310d13ed63d58fab05193ece45988a69f630ba41af4faf84760ba41b34fad89aa14823d1c7970f45202e459880a9f57202c45988dc825702fc05e802100d604aa7d4c2090dda08327d3c04b04121bb47b447c991521f22325c3bb07e90a76025864b053a082a190c03b044207540fc4317862e1ca419042998096088c14c82089f4b03e407b873e9f470bac1b7409f8dce029c04f86c1010609343574fa180721d443a9811a9f3f103423684ca9f3b1cc439e85469f37183438645298a5214c439f4f998072053c03b4f978ca210447bc4f9583aa07da7c9c04d078210941f94f918446088413b4f8f8d8a1b0433b447788ee0f041f94f8b9f163e341fc83f708d60eec2244f8d881610342244f8b88ee19d27c4c79f048a1aba7c3c6eb1f0b10943574f83806e09cc22280a29ef3012c7bc4f818096089403b4f7f81ea044a7bec21f06813dee07a814f02253de6106802b07ed3dde29f853b0e7d3dd6206846b099d3dce026841100ed3dc6310879d0eea1cfa7b7c0f50622044a7b6cf6b01421b2413b4f6b806e027a3fac8d10fe93d960258f649ed3088402581d504193d9e14c8f629ecb083400a80769ec7012c111820e9093233c4244f618f3a1dbc7ae4f5f897201da7aec6f107361eca7adc3890156070a7acc35306aa01da7abc7970ece0e4c3d54f55883601da7a9c8bd119620d27a8c0f302313d163cb838d1e8a3cdc3d54f4f80d616427a6c8d7106113363cb82e90ece0d9c79b87a4898f131c03784cc9e971e7c12283729e67186c3a586bb1e653d26175831e9e8f1f9446187d29e8b1e5c1c6815d06fa08e41b14f4386fe07940838db69e830d3418d4f3f82c60d9a79ec11f03813cee0f98f398c3e0f6c31e4f3791b23cd646988329e6707943184f31882e19ea797c7d1119e2162796c8d311493cae1dd840b0e9e1d441f04f298f32058c1b148d591ae235233ac3c107f519ce33980750ce9) (ReplayFast.packedGroup 6 0x1b6444f883698c7080c3214831807200f463147c18f8220c274dc7270a5a1e4a44fc8b3113e190a6dac1e504063a6a67dc76f113933ce2958da4900722cc4014c819d56375c17f8ee298c7160c28548bb806e00f425e8452912b1b94259848890ab0ae4146481d8dca12cc386480191662152295c30919f605e471d430982e2061467942658a561cfa02cc6651372186c32d89c300b21c9439d86a70d3a0994491874b1d3e41041698f61120a276c35d81e50ec61b54315888f11ae20c444c904f0c8607fc1574265807200ec64040598cb6270c33289b900ca018c01c803b20a201643739041120a0b4c7b0870d13b622ec18486d50ec61e5c35d861b0e9618ac4478893112a235c46588b310622264400881d209e190c0ff82af046a092c4ac82e706f2099245dc06500c600e401d81e50613248c3a9834d063a1cc43c9820b8c1e074202cc65b138600f433289b90c3600e402c80150076019c099891904161b647a989410ed6080c6318e9d1b6a190c44c889b11ae234c44788bb1f6a196c4e189410ed600f433289b90c3600e401b8013002a00ec491874b05ca18ac38f86bb09a613d4482898705b609e43a8850f048a1e2417ac2f50e7d09961b2826502f20c22829c79b04760e0c1af50518cca26e430d8e9f2082241435d82d31ec2276c82389230e960794315888f11ae20c41d7904f872e25044ac823906f23ec2823c03900763ed2822c303112a22cc40e5041806e00ec166824104f13a7e7a9806700b2196c00a820b1232270c01d894104063a7a12fc25f1126232c4004f53807200ec7a98fc392463ed61a683169ea719944dc8037007607944828cb385b609fa64ac6a30e19323e4058836917b232c26988bc99073d4c38f4c7d8db21dac1018fc30521227637187b290a722744658852826704cc01b803d0d52114463e4c81869a0c7263ec039007a1cd43918965134e30d45d585a5130d30d62d089b0984315cc2a34bf7916622525d5c5830a1d1f1e36a8640894b12943e380568feb015c3fa81e6973b052403b4a9fa0922a7c3c94b6d90da1f8646787e095b3163403b4a9f82a6411a419c8d311761c7a3edc8d10fb51f5e40a88870fad20ae0778122902320442da85b70b722db2408c81116fe17245d548118b96173c5b3479596de17545ce45218b7e170c5b241338cb619c4610866f0d3e1484386883302650d161a2879516ae16945c847958b3e16845a7434597722d542d58b8e82671cac39187930d3e1aac3ca879d153e2fdc64a8ad90e6a1aa43cf8c8102660ac4106802b0046009c82083f502de17bc65982a7829604a2099c2810e561c8c3c98c950f3a1bd43be80dd054e01dc099857f02aa052c2f6904f191e320c61a8c5b18fa087c068832905860d14415881099031cac39187930d3e1aac3ca879d153e2fdc64a8fb51902037403b857f02aa4114827d04f0bf6317a827c79d20972f545dc85cb1751411682284731989411606e80bc9f6b325430d8ad115822b0c56585b90daa1d8c3d588dd1166227c2cf8abd0ae6162455f8077202e12dc55d4c818e561c8c3c9869f0d561e543ce8a9f17ee083c6408c0b050a3222659ccb30aa23ed2820cc95096e01dc2bf85ed1f6f0fdc2454cb38f3a1cd439585ef07ea301c61a8c510aa232cc0d68a4114b60fa45174c958b1a31be262807697ef186c023804b135627744e282b1192a1b543b1891b128a26cc10185b917ee190a56cc72b0e461e4c6548a9f87022a7c56c807702aa0ec256cc38101ce0ec2419c69f0a421c343378833153e0e04355869f15b20acc06e8f5895b31e743cf8ad918cf2bec5a4839115692bee1c3838315a12b663ce879f160e41045944a9f8f3a1e7c4ee895b070e2512419c7910d3e1484386865b0ce23084313866f0d560d341aa8833153e3d6400e81f904ed2a7e34f870d0d56038c13d48338c4e07f4419879f12b6241c63389249067189c0fe861b0f3a1e5439a872b00ee131425b84c118de0fe47db8833023a2a7c56c8b0116be2bea54fca9f16be2a9a7dbc79d1f6e2b6454b8aa70b9e2a4256ccc6715b13ede3ce8b0115e6173c5734c6f8e6a1cac7db811d106616cc2a38fb490670cd43ce87950f3e411456c8c6716022bec3b1883298cf0de40f28c6695b31e7c56f81e518dd20ce56c82390f3a1e5482583311042209c469883f106623841af837916021b543d5504b96362c742d08b0c95b30b9c1748ad8a08b2a0454f8a79154e1d9c17486d50f5640f619888db1047232c4114fb78f3a1cd43958fb6a0671d2c817c8cb117b22f438f4fb78a9a3ed481e481991b20c0c46988188fa3233c3e84fb58f3a3e062f48c75978e2e1c2e48bb28bd317a48178ba28bd3172c2ea8b748a433084337872b0e4614843c983550bd12d7e3b186d50a9a2d7c2a54bf79f7e1eaa5e6c7630daa121c2428b5f8b660f943d58fbf0c8117a6338865b0e561c8c3c985e90e16186c3ca87350d521a7c5af82d51f0201dc7b98381053e01244e2854d090a1b543b18bcd2066266a5afc65b0e561c8c3c985e90f3e0e848168f6312b6271448d8945071631d24c5cfb3106d17a63ce89dd06aa40b2290c70b0cb619c4610861b0cde1e74354869f0aa6262c5e389dd17c22d7c5ea8bf70b663ed42b98589176617a403b84d901b60b542428ad107ca1b642904fb59316)) (q (ReplayFast.packedGroup 6 0x1202880c7750dd21ec2863c397218d43fe3a6902e9fcb3f9429150fd907e217287dc5530f0143e60ec81f4a1ef0eec1f950f58dd21dd432982270cf943ce2718508a1e3066471550ef87364092876c227041143ae7d2830d022543a61e6884700ad439e7b78484a1cb23443c090e390c6231286cc7730afa01d4039806f0ea2138c7b9841721b1438641988d8a1bf0cd418c50dd810a02da86dc7510b0e1e4a86cc50f0a9a03cc09450d781f643560a48128a1a712d430b50d1839e3d62867c2330ced43363a18782a19708cc33d48a18846136444d88a11fae215c435859d08c606b4293424985660ad4124820c902b20543e550c9829e044a863c24b06dd431604280bea1873e9408950598d724162860c1f3063142fe1ed8508a0bf1dcc038857f20be1e4a85ec3db09c615bc3aa8508a17712a485cc4251fe71b147f950b7810a02e285ac4a9084a1202859c6f121631dbc3d850af85a20b3c03b50ad8de23fe2855c39b21531bc43db50a782c639da852c7771eb9428e06e80bca1431bbc7fc509f81ce074284ec52f0b2d426e37785e50f6142666b181a31a95425e1188676a12b0b6416b8076a12700a4094508b81f604a2840c7450ac21e02837c7cb102a0b12836c5490a8e13ac094505f8e9e19da82cc3cb0c5140ee2ad8780a05308ec1b35017846219ea801c76f1f771bbc3d84fb781b602f27d7c237114d120e35084829f570eec1fb4b5f8f2e2d7a5e6c79717993e2e3cd90289edf011c8454f6d8c3e41b279fc0191f6d3a6e15d8fba813f00dc04f4cb3806e3db263ec38f1f55235e30e8c7c91a7034c81d48d18ed2405a467c79d2005232e0268f8a91931e6c79f44cd870e1332461c61d210123063cb906e917f049c82f48b38e5e3a6a184c187061120ae020882a8f8f18743e348b18d8632ca454c77320b1144e019851282570124095489987063eba445c797111522460a78f6e86c71e6c1b146298c3618a2320c61d0c81079e01981e6879b00d41e64097805e025a092c0410249048e020812282430104090410980620422056c03f015902be01f80ae816300fc0584205808608121e7c035079d0fae02283ea8f4f1e5c3d3488d91a622423e6c8d70f99218e46b889890bf235c4314845915221123fec8a90ff91fde45487f6902722a440947d591521f52427c8a910bd2136454884e9087230c42147fb91861fea3f2c8c30fc920fe461884c904f20fc413481f907e207a3f8c83f0fe121ae446886a8fdf22343f748a79166229a449c8b31161222646588c89037232c40d48879196224a41ec83d1111211e41e884690ef20f443b4861907a2182428c83d10a12056443881490832344420400f919e003a3fcc8cf0ff11c7e460871e917322fc38f47cd91721c7a02bc7cd00ad1f2e3e580568f8b1f1402b47c38f86015a848c6cd0c87187432147198ba60e340b183610e3a1e5c1b1868f0e321a243d5908f91b221e646988790b390d7e3cd835e86cf1e6c1b343618f360d821b2c79b06c91eae3cb87aa8b3b1e642ce462b8c3618aa317c61b0c5d18b630d862c8c63186c318507b809a41ea83ec04d20f941e60239078854f01241534cfb8f3a33ea44ec79d1139415e25590569ea71b047a948bb8d8222ea7f5c79d1fd53ff63ce8ffc9ff31e747fc429d84460a727d3c2211f4d3ea60258fa88c9701343254fe980923fa27e7c6db1f9d3e8e3cf8fa288ef013423b4f9584423e527bdc0391ef53e5e1138f969eff00e47bf4f8381c63e0a7aec79d1eb908260258208841b012c1064211809608421fbc04d07ed0fee02683fa87eb01341fa43f3809a0fca1fcc04d07f119d602686748f6b1e743da47b38f3a1eca3dbc79d0f6d1ec63ce87b08f731e743dc420f8096083a0fbc03b03ed0dde3cf8376814b00dc05240a1806e02820efc62503bd0f1631183c4823300e408c411580720452089c039022502ee02380ba817f011c05f46538c42194a7a8c0391ea104b6024812c82630124098412f809204ba05ec047017902de02380b68173011c05c40a3806e028a053c037014d045e01c811682530124094411b8072046a0fac03b03e907f601d81fc83f300ec0fc41fb807607ea1efc03d07bd0f7601e83dc87c700f41f143e1807a0f821b7c79f06dd0dc63cf837086e71e7c1b943758f3e0dd231ec61f0c7941fe023907e9bc700ec6f150418d8641027edc04b1fb53cae01e8f2a9a0f096c12b8d068f770e640b4400f8f76003a846c425089d422e05b8087211302243574e358ab638d2843c6a704a2093c39f908589d213ac01650839d0a3c2c3028f0ea1031b54321507f81ba11a483c507d88ca41ee1e083f4a0f3022405c5077808e012c1584fab8dba176c0558f571f560a4a83ad0730b8e16e452550739772174c52a5071809a1522837c6d90ec61eaa836c6250d4e07e413c506b8ea216243c950699b0a0a1475e50678ee6152c3938792a0cb1dcc3a885730f253ede012842d1f6d418e271850e97571d445d5506195b2186282fc4eb20b12b662c58ad8a0bb3ed45a785a716a9416e0a581490f2541662bf854ca0af1b9482ac425090d41462bf85489bc7017c00e81f89bbf378c69b84591bbd413e00c801b02cd3ed62d885a9171d3d4e37284ab0e193a7e37284b70e193a7646a888e98c7187436c876b18c5227e30e82030ed6) (ReplayFast.packedGroup 6 0x2114439454581fe04a229ec53d0a8a1cfa95ac0431ad601146c58c0b18124acc29e85450e7e03fc0ee92b5041a01c409452b5808a362c02186511ad54ace0218d6b008a3e5c6c54f7980e601c47bc52b1844a0832957c0f3028a04b2956c1d503e94aae0708f6aa5530bc4127836ea54f43b432952a5845a18f2951c6c904f94a860a88f7ea53f1d0c314529d8ede49ba765c0e701d20eba754cd171d520964765529b81c203a422652998d82130494bc0df089d4a5606c90dca52713642ce529187323faa947c617039a073c946c66f251719c403b528982521522943c7671f8d440e21284ab2205490692088c4a50b009c0fc52838eaa42fa940c6210ef2467293fc6e324dd4676271919c91a31874468527d8eee1ed293dc3f124e6154432982a7044e009c104527987324092872c6d10c3a439293bc149025d49d61cc9170a4e70fc43bc8546a4e31b1c13d4f878c423e1a937c3990f6549b60b18df8a4d740844708fc69e731d5479c47859f8e1a241af44f390362224817830509e61e12934c889115d499e3718ff8a4cb178c88052638bca4402930c5e52005497e11681fca4bb139492dc41707bd49660b1811f1bf11c3e389870f0e221d0441188670662148c19a85530f25495e36786b509361bda92ac23906bd3f36367875b1f9a3f1a929c27704fa0b64050510b8e7a48a48858374a4a312a48064f3b8d923cea79ec3931e79437e46e88db17ee2224315878303c2437a927c7310631490e92188dca49b0bac7a48319029e0452925c1f30d8e09da8e7d1cf11b5492644688c6a48f2fdc8cc524584fe09ec0f482470059490e44986f8a48323543d1523f87b614428c1c79f23053f367e686f6904f318c10188a3104e0cca91eca991526167c54b523b8ce2016403b420b81ce082a8e3c78d0f121cfa093c0270042049c8e352399f4a489a8d9c3f707e63e4c8d95237825a03fe07f80fd0e7d48d603e80d71ed6028438d80b724671094379918690a321443ec523182ca459c05b522f89f648b60778108a4571a4c350844ca2d719dc8b5867c88a7114c34c844aa4530bc41278374a44f053408a47f98ff2081414080b6888318cc22083dea44b193429a83f6a4471a6c356844ea443009c011816ca3e3105c36091f0a43f1afc33c4f8f8eae18f27c2c4110ca23e3c7c283f4891313ec1db83cc8907120c244521d8dd21ee290dc6051e4d486633d921780e2165a90ac0e909a1484e0358596a423038c267520fa3f21342005c12100160812906c41107f141563779054a4171c84397850ca4131a4c350844ea30f1b248c35207908e1f7a902c1550b2d480e3c8867aa40303ec15351ff81fa0dd28fec6990d5a09da8fdc349075147e621e84450d5d47de10e8033008204dc80451f588de02ea8f9cfb3117147c631983dea3df18ec1f051ed82021cfa8f5c1d903f147a61878112862b08b40138fa5062a18e631c81f8a3cf088410451e58c7619f28f1c5030229478607a8114a3bf1f5444251dd80fe02828edc08b02cd47661dd8fab0cae0f8238dc07d01ae02e238ac7150e36475e7e38f3706bd475604080e30141474e11481f8a3a33f8c8d9500b807a402a8e7c8890f05473626c84d5171d472e3ac8fe70a1d472603d80aea38f42142a551c58e621cf42a54fab88163eaa8e1c88911b5079e0e981e6a38309b40fb4c7d840631f28dfc151023546f60aa859100de07428ddc2f306e946e606f80a6a36f051c09751b581b202f28d9c6eb0d5d46c603f8166a35f06b46af4fdd873a092c7ee873106ed46b626a915ca3570dc41b987310d461eca8d4c24b06ed469680491a4a34f1d6c3d344ed820613b40128166a25f0e7489751a590e615a28d1c0fb025946861728330a33f1a8c1bb519d8eb21cfa8cdc06b022946660f0862aa32f107433e519583ca1d2c315488b8726222a8c9c68f06cd46461ca87a6a31f03940e8518d871208ec464518b848209ea8c4c2410565461e12086aea30b07cc18f518385d6421c7d1518188461b7c231515585d20e148aa517f840640628becfe30d5d43063ab90c0a2f70b241cf5179a10e0dd28bbc57922c544c63da87b70e6244c28bac42522071bac88151738406383a8b8c76f0f6945be0e38e42a23f1bc488f516d8c7619da8b5c7710ca545a63b8915aa2cf0e5c8a55165872e0b241d751638ee6456a8b0c6db1ead457e3b7915aa2bb047c2ab8522a2b71d4c1a68792a2b30514094515785d60dd28aac88110fe408446f88c90d123d5a80ec76b0406318c80e832ea2a718743b5902ea2a30bac1b850d980d243627d7c6df1f5d453e12883729e771d5479d514d85720a3a8a5c24b1f450a3e05586df051d45260cc819d1c4d451e1749018a28b0eec287514383fe194a2c9c11f0eda13542c95005823e40127a0c7531e814506356827aa27f047c3b69004a27b108c05586df08c144ee1748360a273052c097513795fe0dec5a2513580da01c40e851338e421ca43d991318d460dba897c6f10496233a896c153225707440368356a253138c286512787a21422892c06b09a1448e175831aa243051c094511f87361ee288ec1f322371b1c31e51198de61aba88bc24506dd44563418366a2270bac39f5111810e02fa887c2451f454436127910b84a23f9a884c0811ed5441e0f48276a20b054c03b510387e2))) (q (q (ReplayFast.packedGroup 6 0x1d8c3e348998f362262448c03911214f2606b93c8a61f01f498753dd829a478229bc03f0a6d4ae620592b8a5e3035c978521d8eea487288ec757223943de20590f6a0fb103483e41338d2e04ca7d3c1d51f4d192e205864a9f2b00ec7ca526b870e49ac7d8435f84720e1c1af53db8eea4a9a9d4c2ef27514f66166918aa27b174489e53d78ede3ff2467c399119d4f5620e8598a06308bc81853d3845207d23e1c40901aa1f0a9e8c0e3014d4f3e20c8594a79b103423583f8a79740b433d5353882e4d4a9e4c07d0e364f1e37980b6855309341549088a78b037423990b6a7871a6424353c18af215229dfc6f309094ef631d81f88bfb17f422d84a2a777045408d8021265607bc7b5400380060f329dcc0e126f14ede06d90dca76b3cbc25153b3a1ea19ca9d8c01f07c14ebe34986a304ed3d561188f548117023404586aea75b03a4118870b05c111b6324846d07e94d6e071935aa757089c10653a985da00b29d3c6c90d5d4e9601581f6a3cf07548f353a38dca10949d0c6c10d5d40fe0a3903ea0730ba4199903906bd211642283cca73f1ddc44e51138f3e444a9cec2ed05de3f8a9cdc6c1084a415c9ccc297272f036c7b753958e4e1cbc3c948b38a921dcc4598546a727188c31087390e5a151c9c8c40d07e9484e28585090eb23dfa7a3d31301e23d1a15ac06f24250ab615a86a305594e3e58885e516394dde9b69376a7173c440ca8de89e7b4e2c79e538d85d63d029c5c7f111c23d5a9b7d36f08914e261cc9132a70317649c0444b8896113c36292b8a70f4db45dc53858c46187c1f0537fa6fe070a9c1c0d9216d4e064458f3d26ff1fbc46f502b85a640aa9bed36d171d0d861bd8360a6f7037c9bcc07f1ed54db62d1936ca6ef4dc45dc50e58ed2155c87253758d8208c4385900b08914dce123808e899b08ec26653718b5a2e3a9b7c6c91ed6114a9b6c5a717214d0e20283b708ae4cca7c9c4831f564d0c7c986eb090d4dae1ee9343077a12028f6c10323d94da63398f398d8a3ce29b3c26b0d5d4d0622b9340a6cb17e42cd85dca6c747e40505361881e01da98bc07b262d4d7e06c932aa6bb11f438d535b888602829acc47301ba02e213fc41d26a909d613a869b04fd472e010801b0026009c8e5535785ee04227a3cf4702414d560aa930aa6a718ec33c535180423daa422c8450acd4d3e328820ca69b105c1f0534b88220fda9a4c1570f2210742ca534781be02829a2c0df1ed54d0e1dd840b07b9477e20a85908bbf032422d85f90b3602bc8ef85dea68310041f5533f846601da99ec82f0fd14cee03c80c3015d4ce620783f2a66f10d41e6533580fa035c05053338a3e0faa42cc22d1ee51f46251885d10b2210c3e883cd001202ba998c6ef0f6d4cbe20c860f0b2d4cb603f8cb2a657004c00d8076a653004400c8076a63f4c7c08a43139f4a0452185c31306161cfa993c40108ae128a992c3bd07bd226e419889b0c894c8e20c846b0a5e0fca990c113263f3e847d2531d808a0edc874531b861607e2988c2330cf121d604080830d5d14ce29993108adb15b443a8346a63318ec1ef51ef882e47ba956c22125594c5e22c80aea62b06b414280aca62706b48e451e381ea478a988c14b23454c3e06b8f6aa61b138c2a8530b806e037c03b446988d211d4357530987fe0edc1f583cd1082212a850c5e721414c1e1df83e2852f0a5c15086aea60b146c091530380e201cc328867aa3cb105c8f247cb8f9620bc1a04f4f80de3d3a980c47d216d3d560748f5499a700d4203900886130c24669817519b12236315888d11354ade97a92b6a5f71a9c97d4c03818a300a97dc27d25f609ea0f3c30103cd4bfe06b807d016d4bf601d803704f94be6353873b0c3e1894392827b04ee4aec97c52fb8c3e18948e952f9863607e260ac14501e60452608d2f9182a0bec60852f985fa0bfc6324c69806a00cc63447f583a61fd297bd2f7030e05d460652f7982a05c46224bf18196034c5f852f58032016c05052f3a5ba0452978c07d01754bbe93486f8a59f103c96752ed8fce048a975c70b219d4ba60bb8c4e9f9b1acc7e64b6188ae145c5b04c338d3a1a942468481186630b422b851716ca166c61152e7829a046a972c1390a324b8e0918b6d0acd4b8607a8118a5bf3dfc02e92ba8c6f051431b52dd80420282837c0d120dd4b6e0108112a5b31cb439c86210c4615342a5846b07e94b5e3018601196d4b5630f862525a708b40fc52d180c601b407180e91ed94b3e31086230a5e0fda966ccc31976181462e52cb88260f7a95dc03925754b2620980e308861342963c61f0c42018402f867697d306240c68be8a58b083415752c3902a0b02960c321055d4afe11581f88f2b1e844088794a57b32c465f851b18654aee07a92b780fe3f4295ac07300e219da959c41b0e1643f607484ce9ef31b3c3ad8fc68a6f010429b8d4a8f931f242b34c0ba1fa128a3ffc6930d360aca29bc0450086362c6b58651008635ac0228d8b181630243ff820d004e077429b853d1ef204b229bc0451b161ffc29b87510eaa104433c47ff8086089c6b5463781e6044a29bd2b5008a362c95b85371b0e18dc95c45378ffe34e40228d8b256614dc6c884fb13111ffe95b80451b164ad40218d6b1ea21d4c3ab82270ffd4ae61dd83e0a56f01142088d8a908b) (ReplayFast.packedGroup 6 0x1e161c894888d0b0b2440b44f386760e1c174875b0f361e1434284f2a9670df41af44f189e23de2a58c823065d1f3646d87aa860b041c3e683048e3f1b5c38f5411a82221a244fc89f113152be1568227049131f611b8c7ca8873da415748178482492a182c8170609107e20f94429f833f0414954ad844e083a366c2030d9952ae1c282e90f36135c0b194510b3a52a6347868b19062322a28c38505d2058ca2850018eb64002a53c2d31ea5529616d8f52a9470fc42a454a18c4219ca9a3c07f268d527e1698ffe9e8b1b547a251d787161b7411d91d6a93b022c0b242f98c560be43c144f18c361d6c3cb874511ba236c5fb888909e240ba7a6cf4d111d515e0b1879b231a514441a94570b3951ae211946aa9371ecc3da86ef0bd5526616982aca92f1a8c13d54958d8609eaa49c2c904f61c6c8c4549181b202e2a47c7770e7d523601d8039063d522e39887b8914b187436c82031149522636e8fc6a8e712aca39947e97774a7c27b87808f0b20d446d87848d0b1a343424b7fa9122dfc2ed85d316dd2dfe5dd85d116fd522652b8a450b9e28aa7fac6e71fe9025e7878f0709f6375a03cc0790186025a9f6c6e727d9521e2779386a90b10442a454838a96152427483f4a7374e6c7a954819e2236040dd8e22a8ff1b04255908ca8fb12ac212844c9b8b022c6e24cef832233baa11d423254d5136a268450a8f700f401d863ca8f31ddc2a3547781b23dbaa3ac78109ee18a2a39d30f090914f602690850a7a0412a25c44f28961142a2ac4d528a951c6362844ca8df1d3ca09546d820e249aa35c6df114d13c63c084f1253d1ff6025804d0ca51d763568278840b08143fe87e689e71d8417284f28d9b1b343ae8642a8d31d743c1546782c650f2a2ac61d28a90bd6014802b05e90f4e01583d3282550563a29414a8b71b44a2d546582e60c22a31c07f02d951861f08452a8bf008408a545d80e601c433e545b89221bdaa2cc2250559515e345902ea81b503432954558ed240ba977c6b325de4f9aa0ac61d0eba50529fcc2ed27f1514e647828ea8a31e6c43d8881205e4084346836689e71d14279544f882a0f727c5c1631f1522861f488a111a14fe612193f8a89b1a64356827ca8731094a1c5449807600dc13a4f8fa8923e3a8c2c0252309512e25c83e0a893105c1ee5447895242328c2c02902dd37168f6816e8d7b1d5c8c24263812a1af41314d0b9b8a39540bc8d0aa88b0a3ca1e8fd7100d510e35e88a69b2b3ecc6314d5d9aba37ec0dd8e82877b0ef42174d439b2a38840d48d429b2b06940d08d7e99c736546d881bb1a61332667f8cc90376338aa20c14f23c150fe1229156a87b135c2e8943b88461672a1cc4a9090d50de1258372a86b296c50a820313f950ce21f84470d5d50c643a80a0a4a7494c03f827ca85f0384053542d8d261a84224542b882a0f827e9c0251fa550a60148118a84f21d4955542580ae21842515423809a0fbc016542181c64de2a0fc2af055a1bcc85b50e78d461a9c35690e6a83b023403f844ea83747b40b354199f3a0a9c2a85417a54a19ea322c6d707d2228432254158f32135c41950e59e6218f2435c74521c91c7e3b6861d07d2226c38f832d10d6149aa09c63d254a07d2a08cfb30c89503e03f80a4a48f1d0c35992431ef20ae446e924704ed5036208867ca8170b6ca04c6c30e19501e11d82e9280b080c197828d2807202c412524f8e42493a883c243220d50065fb88930c56095c37c53ff810e0dd29fed277025e051418d53fb85d2058c26c8c83227542b62f190aca7b700b402693daa7f307a40ef53f7a3324fd27afc4c523b9334e25f8f5e857f1acc5fb8893253e10d437b42bda4863de415e82bf11ba334c4058043007e0a4a669cf7911ba2fdc94f88db1112490c3ad91cf0f02050c669882d1ef94fd636193f3848a09da9f8d3e52451473e8e78f78a4871b3c35992431ef14fbe3b787b2a7db090436186aea7d7174c0b187a90f4e1a2434387171f154fa620883f2a7cf1d2c98e537f8dba176c055937f0f55474e36492a323a609ea9f2c023004e059a924c6bb0e964c749249194911b1acc4468c62a7c70e449e5d31d23863de2637c4c318dd4956173837924a94c7619d87610f054c5611893ca9137187444d456d828615b2907c0e3241d48ee337923a9f0b089c7c251d18c4247428bcc79f22f12d7e30e8b5e979b18745e64845880e211297cc3ff263949ae34a92f891431744450515d8eda4572843c79f210d3d1e3b3926a8bfb10242fe45df835a3d1a03dc07b0bbd486603d93149e7b176479e412780ca049a8acc0f322b1209e20e92188e2b1dac41346858d0a1c528d6c76d2359417e039905e9edb1a547b64e9b8da63a6a1afc2e906bd4f6e37493daa50f1b3c943503f809240fa98bc0c9262d4c1609c930483cf08540f352b7806e4ada105c14d041512262018488a45f04e491752038466480a8ecc41723b145562e99154a7c31d748665353845a4d4a9efc47321454ef611693bc8883106c220446d882211b231cc22d0c714cbe0aa932ea397043c8e5531b84564c6a8f1c15123c5479611691e4a633105c98c534f844e4d3a968c69525a14a7e359929ea5f71a5497d48d18dae2342912c41d2449470611491c0a2c3176c8b048c38ec6230a45fc773117d20ae09a882a8f8f)) (q (ReplayFast.packedGroup 6 0x4b8a11fc04300820cca007c23f001e13841b0809e867b0e1c7bc88db111223745fb876105d21e6c30d87432486473c7e6929f2a1a40bc06a833f067a101c26c87c886c30e1c7bc88d91e6a23745fb88db0ec20ba43cd816106c213341b382350d1e0ee43ac88bd09ba1b2479d92fd158e26ec164827704f607bc0f4809b013a3f9c27985811fb113ce3ac85090a1a0f5ca8344dd82c23de446c8f3506c20d9c11a868f07721d6446e8bf711b61e6c45e85a916b21a1455c43b99ef223647eb83b90b3a16a426984d915c62bb4364856f248e4a0c57c43b98ba6282211fc00f09c2027c1c38f7911b23cd47eb88dd11262fdc46d876105d21e6c0b094b306c20d9c53886830d1e54043ac8907120a1b3c45e8a9d0d8a0f6c79c925103da2a4437b85cf091a167422484d31faa043c288400f9032138404f84f30eb20e1c7bc88db11ba2fdc3b082e90f36003c11e8ac10d0a22f45df423d8306475a007c819013e138427984ef070e3de446c8f3511b6222446e8bf70ec20ba43cd84cd06ce1a3411f823d135226945608685177e1d0c92191cf1f9a4a7ca86902f01aa0cfc19e83b9080e1f243e184dd001d206604f83871ef2236479a94ce89e72bcc3a383872795138604f84f32a2e206427087430e8a2e4c3428161099a2af2270c3871ef2236479a88db1112237444986cf0ec20ba43cd85a7131226140b083670d061a3411f823d205e138426f91cf001e530240cc2e9070e3de446c8f3510320d860b083609033169c57444f3813e0d6440c85a709e520661c38f7911b23cd4a598a92902f1434288858107bd1e168c9859c8e2307549de409f9f6a027c5e88bc3070e1d84174835902c213345668a5d1f223cdc2e9915511ba236489b837d17ee3cd43ac8aa306ce0b2412086830d1e16a40c788170b3a2d749c08bd909a61c443648baf04ee15bc0f08509078e18c204fc785013e0ba40b084cd15860b4c7f08bc90d7e2b2c54c8817048241cc57a827720460cec3a3837b10313f860b084cd15860b4c1c382e90e862b2c54c86c3048209dc0f090732046237446c8bf71e6a0d9c341862a95970e1c1be8f3714a9027e3c283870ec23f8404f82db0d8620749f094dd15963f1c46c8fd71e6a52c455d816122760dec2e7842315563ceca8153e18d860b6c1c387a105d20d64373824129b2527c7c8827b039a12f446d933529a6208ca5e82b095971b0c16d881d070e1e843b083592996537419a8fc711b623644448fd71e6a52c45638abb02c244ec1bd93e10b9e108ca818acb097a1b84a0554b182c213327f0cfe10f09027e1ac8161099a29a40b48e6318a631540cb818f19f239140e7809e9fc31d84a898f91870e408c7f094ed0b66172c2e98a41145e49cc52d478597720e1c3d083590f0a236479a8f9122760deca6d8af28f0b0e1c3b087851582292ca6b8af306761d1ca5854d78f420d647c894d6aa372e546318abcaa330b6c361881c9f6b3ed4a8b85a717222e5c5a78161097a1b04266949f1579545e1ac84f3171d22f644488bcaa2b1a8422848bd8c361d0c45e9510a63b1d1c98e449f870e3de446e8bf711b61d84174879b0c361d0c92191cf1f9a4a7c81780d5067e0cf424f83b921d1544e46c8f352965291e0ae8a46aa234a7ca8683c70aa61422a87c197031e33f2a86c7430f01542e20a8510aa13292c08f8ba2aa0f044403b5505878e14429a9d3530891540e16d859d09a613642d48ae316a62ae43ac856f29b204442865501952e16a4546513b870e44ea40cc1e1103153fe1208276a7d741d48114f378e323cdc9f5487f8bb22e8a343d02111c220e443f84d90b961eac343859ca9c312f4a7054fd8a961de432554fb8dce0ac2a7cc64b0a1d53de2b78612a9eb1ab4158527389c615bc939449b89363f32a79c3f10aa153c62d69486a9df12f482e513ba27605840ae8a4aa9db1b6c2e787aa93cf05840ae89e6a9d71b6c2ea87aaa9d3502c32f8c6ea9bb1b74a6e54e784820ac2a72c37b1555538e036806b06ad5386360949ea9bf099c13786aea9bb1b6c55d54d98482512436186e7293e09dc83b94d8a9970e7c1d544f389e6532aa6cc22d18dd45ee1d98299075913ce8bd84f2a9630e1c17486e705a6292ca6c8a970d86090440e827b16ea1c6c8b082b111b607fca5854d9870e0ba492a8379106a408440d88e1060645840f28b75177e1afc40e517ba90e45eca6c8bc2a3e718748f98c62a9b30e1c3d094d91f2326ac4d381cd039e292c0b4815d1cd6398c6298c55074a0e7c1be86e7152e502c36193ed048212cc63790791f220ac2a6dc3870f42536652594d79356269c0ae816929a639ac731834b06920e7c1be8c6f0dce502c54b54d5897a1852a69c3b3075a5346169839ea2f70e1c17484f10e8a13bc5df87570c3e0e1c7bc88d91e6a1e843b094b3152e07cc8e783352182493c18b873724720ecc8bd83aca99f52cc54b44f395e60dec27954bd866a52f2a66c6cf0db628b2266c6dd0999532e2d38b3aa9931aac1595271848a49c2a63c7790a95468619d91a09d37080c74d4a4582c22912a62c6e527352eee3a28bbaa98703f409854ab8b9a52aaa60c7810dee1be419f833d0f8552fe35082b0a97b07fc19754bb8d2652ea80fc6f1203d52ee90484510826133aa5cc06b05c152de175831f01ea4932a5ac15303a1) (q (ReplayFast.packedGroup 6 0x16b494186bb27d60afc3ad87411636292c44588dd11b62fdc44494748b5b0afc2d69487152e0914a1f87530d86504416d81cf27ea09ec03f80a1097a1a3435086e126a5070e9f5800f03862852278c553091a18620e1c38d0386469c9f541c38386236479a871927d60af60078b1a83870afc0e1837d0b4e2a5a0e1d3eb0b5a0afca43800f057a45340e293eb0b5a0afca4382bd114e1b0c40e874125063d7c3ad8f7d232223745fb905911be1fbc1408a9302ba169c9bf81c309e22d327bec8a727d60afc15e85ad290e003c8a681cd1efa2ac28a6d4110ac9229e1be82bd05b6229c9f54fcd8dc25124a744f7da9b215961be8a7889e3509c5ba80ab15810af694193eb057e0af42b291c306ba4faa15ed28327d62a4c00782bd24862c9215ed3eb057e1d0417b928315260af41aec00f16490af6007875b20021acc36784f1239e3f3446e835d043e3df406a9401057a20b440982c09ebf4fac5c8c00f14292a4e007838d1429229e0078a788f4f47f43648448857f1d649f582bf1662137e0078b12857f1d6494193eb114e09148878381057e2e5c2d6875b0f4e2a4c9f5875b221e0e043d388d91fae236c44488dd17ee50fc0ad875925061d0421882db27ea07849fb8681171e16743c087830c5e136426f814310892a4e46e8bf7114e1d6494193eb048a443c1c082bf172e50fc2d68b91169e1ae436192830e820b6c8cc8f5f04f50afe80086cf248e237436482bf169d229e9f592830eb22a4c35d88a7172e400436788dd11261be415d91671579229e941875915261aec51b85ad17224fac3ad87970c36459c55e86dd23220e5411b8b1311ba229c4058fb32a361b84a558759284e1a348a68b62a9572d3c2108b8e8b5b16b42fa937d8eb24df2292c55b0a49470e3ad900123865432a52ca2322ce27f2a50c5ad146d0d8e1c48362a84f5294a7084bd0d821d5c3ac87250e461b949d18f5305be439c95c94271fc150463ab87530e4e1c94391872105b651241d9830b06920d2ca0893af18de130c3fe8678a3330b6c8cc9410a8d708eca35547d8eda52aaa08c6c3275e1c32a06c4d511711fde3fb882c9f6350442934c838f2e0ba46418fb0a7d74fac3a98bc4a7d71d4c3ac85a717311ea636787a891431da445053e187da4a9a9e5c7211eb94dc6208822d0cf949ee375927aa67f479c0f7940ca6371c1c35747b987323e8c35187b8a5fb1bc43d952e3826e1f2a3d1c6db0b9e1e8a941c7570eb22e4c2d38bbe9777237446d8bf711122eea939c9fd057627b2934c58324cf1d443c94bbb8eb62eea90cc6ef0901480e24091f3881e0fda8d6c2db29294656042816ea327160c8af517d88364cfa8aacd93034238da89dc75b0f45447e20d90ce8ff7138c2b9854a852b088c0ed82950411118e40084628feb08543fa400b8fca1fec0055119825e04a43b980fea22b05347bf50fb85e60dda871c7dd0211437e010806b0225262e1bf898aa103092c88c468d8d821a32839c61f29413fd63cf8ff487a71b141e945fd819217f203dc1b500f5414e0639218824f017409350458bc249ca811c76529d53f86360947c9fb31aec8ca4fc1883a480a0ecc1d926353ed63a190de8f0b0d243c24f9d859253fa4ffc06d0cf9262e35d919503ca4112366c4cd13161b32348c23b0d22133243dc38513fd109e25e844f08a6109c9a6468d897a1c321b2c87b110240bc810868d06c930de20a8594935f08eca2984cc8f0b08b418b45458f0a3e442a285b3186e1d162d38a4a8a8b1e147c884d5135e1d1488090ab0b4e15127c8c5a7174530de2ab84d50f0a1d143b082e90f36047c61b4cc1823e38aa61bd1ad10ca20cc6609139186d2b2e0398aca9ef31b8ca054f3784520eca5ecc87505b64aaa5e4c2e9070a06641b34af985b644740f9924b275e22c4123935b28152b8ea86926913112b2e03584ca8f0b26bc3c28ac7893653c23c2d4f10b4e26bc3bb85e3223e1ed47fc910121420e043658784935f003c4d4c5a7178d262636884950ded22f61018fc118c5206642b880c8f871d8436690e321011e165e18a4b17822dd456080ab0d9a08ec1018fc08d0b1efc14945458ec20ba43cd8bc123e62b02270c79d0eee1cfc2a88f9d02961512266c2e920a5126e2f19266883f1de4a7943b987760f7a11ecf351fae1e12007c00f0bea4fac00788d9047a3cd42d194ce86c31b9424243038d9e1bda11fc6db083d08f61748761001e08f400785f527d60ba43b08387001e0c0c27087430c360b24120879b11b60ee44448361205e134c11f86c9248e137424d849f8b464dc224dc2410dce41dc364827703de09ec04e944921f613ca11fc2e90ec20e1c007830309c2236c411823f0936137436188d91e6a23745fb84cc8937003c1c382e9093613c44b1849e89c3168c5df44dd8b462f0a266c2c9048209dc0f085af16b2289c3a1862b02ba4452181c2e90ec2003c181823d89ba08f426644dd8b462b021dcc8db11124c72181c00f0d0a0c0c1b0c5a315e50c0e3638241059209dc0f0800f0bea0ba419d830311b64faa181c74710360dec181433d8eaa0f6c87d8508813f1b948be400f870e027c7bc88db11124c740078387013e3de446c8f35067a52cc54c433d801e2ee40078af5135e521c1748761070e027c7bc88db104608fc19e8bc90d0a52c4561433f8272) (ReplayFast.packedGroup 6 0x304a54dca6b0d3a1a5410a870d098a1a9c83b8355247529ae5358bd494f7187c3108a9a94d729ec5354a9b88364baa53dc2150f2218843128233041a1a74353861f0d2a0d5453d83a1074641dc15892cd01ba106c91d90ce94f718843128233041a1a74353861f055e3194169911e94d7085431086250466083430f8a7b069a0d5496a8a9b18ca106c8678aa114d62b146534a6b8c3e2b2448e8a6b18d92b1630f86210836433c3858283190d2a8631086250466083463f4a9b8e76187c3108bcf17962b1458f8af7040631cc630838303ca2cfc88b8a9a94f708543538695069a0e8496a827715422f5410a834d25aa0e8c1aa87910c421894119820d0c3e29ec9668c7f18da106c10190cf159224745354a7b8c3e2c8410a86a70d2a0d341d092d515b609dc63681e514f52a8630f862117ae2bf49f58aa098cb08541a692d50f221a9c30f8695259a0e9c13b8bdb97b631b2535caad123e079494592d114d50856310861f0ce608cc9c48679083a10441fe86f528d61894106869d0d4e1cec34a940b0e1a23141d383a1259a0dbc10a84a7954e12961be8b48842b31a462b8c9d193631946388c990282034c021821500ae12944308459094e30049878c96a9634ca47b554ab883a52361188a0e97b72f6c58054758d4e1a5416d8276a8d7187c310823328d5325e5f78c97086e326aa35c4170cf12fee6118bfb034230eaa33c06f00da283aa26c84907d550ee22183dea84f140ca004bdb97b6079455354198ed2190aa08c41d22d5500e037806d0ced181e31086230c0d500620a9384a7ef08a40fb53eb83ca31b29ecc6a50e72187c34a86230e4a104c20a844f0a1a0f8a9e5c41d0ced4f0e20c84cea713106c5075183838652348c1537f8bc61ed29bed37d1c8a0604680537d82ee063467c536da6da36cc0c68cdea6db06249b65037883240da9b6c1931a014d8634993c2a6a70dfc49152838c0618047915247882e4daa8e7c4a909053c766c6845d1e3946ee7928f2108b2364a8d3c6ef084a122a807c6e5009a011c212900ea2771b6c89d51998dd21dd43fe515d881e10642404859807621628a7c731283145363649250a28f0e549bf50ff8a2e146c71b4f9f8142029c361887488cb10347cf84cb08ca1aba837c30d2501416602693608527538c1d44291a032500c149428b85221a24145428d8db20a32182c79909ae1d341825039870a451a7dcc1851a293d6e05b90dd229d3ca60cd8d828d0f46dc1d843678b961364343823d06ce236434487aa991f1364a1d416b873605aa5c5c7650bb21eaa571c11f20712b1e3b187aa943b135c87f4a1b84760a3c6478f2886c708ec1b14a0f8c42187c33c4943870e4a1a467c65307824fa2146c383099a080c647828c919b08cc1ab48c5845a07da457c2f1049e0dda42fce23034236023e1c6d71f711ee608c92e123751d5e37188ce8d7b50fc17586bd21823ceca20475380fe00b22d6ca1b0a8a283a0e5cf9503934dc432941c3a7d616b40e4855703961d7c3a08781118a217c3a985cd200a231c7eb81c30e4222bc58394670b3e2c449c78fba8ea728549f585ad0a8a22bc51141cb839653c42d641cb8396070c390909b16e9072e94193eb0b5a07242ab84d50ebe5434462885f1496175c8ae8b1a83934fac2d68753290e3d6c94181cb0a8a1d5c5888545127e250c50a81c916351d5e50e90a10385072e9f585ad0ea6521c50e81c325060bdc3a087210eae2c1c4a1893f142a49fc3dc8b250bce072a3abd3eb0b5a28740e187570f862b1c81d47c38b5a1d4ca4381c30e4249fc2cf8bc28eaf4fac3b085ad0ea61c64a438a1d1eb6070c94187210d661b4c3e18ae32a1a233444986f905761d5c3dc83990bce443c5484757943a3d6c14081c3165e2e2c5a14753943a070c3ab87530936178c8808672943b4fac2d688af1351284650e8545142126a64d48b16a0772c942a28b448397072c5884f5b8b5a070c9f587211eba2ac42a29389156926a62a28b348feb010c3fa41cb8b8a15840e548bd8d92513245ac4d902c616723acc5d102c6108ca35883710fa124e249918c8b5b1d645898759115e2cc417489a9157a0e0c9f5876104764df40e187410e4228dc84d8b630dbe02ac45e8b95220216cc2f18b8f17124734a2b41c98b8a0e240b184231312072441b887d1169124e38e859c8393072405586df08460e2411d879b0c36202c400946b0b5a0a3c149913d0d66085c249906e93534f2c0e1498982c6108c7ad87ed1fae3cd445ac59d0e3a40a2457d38903871d640e189a917351ef63af903a8f0f1b84953460788220fd22d6c61b0b590f2636193d883971acc4c48495115e22d444388890f7a18a431587870c0e0f2410e81c903961f2a4d4c1c313513ebe13492aa9efb1ab42244f5f90163ef26cac209069245ea5ddcb490a8a2ca25bbc5c516ed2e2e39387210bce49ea0e1c1c31716173c2e985cb038616cc9f587270e4228bc50a8a41001e529414087a524f623746ca8a5a97172e2c0e185b30e4e1c845258b1b158217642ed87a517462dd446e927b1f66318c5e04b8ba7d6459c15e4a9391aa1e9246fc6e50901229e9b68b8a911712f430c42bd857a2cea38cc561290d0d761ae8b448b5b1aec7d742bf872a28520e1c2bf0b4e4a0c9f582bf0e32070c5e185ad16751c665dd90008b5b))))) (q (q (q (ReplayFast.packedGroup 6 0x146c3e445fd81a6300a2a8c0f1067d145e1be8ad287c7145c1f18c5c894b08cc7cc43e3995628ac30f862307c63fb42fe8beb07bd0f8e2a88c090c221f6434a87250d4a1ce430f8623089e0f8c2528816945732ac20993850e721544392850d0f2a3024252c4a514552fae352869501ce4a5a2a8c55116df183c5e54551a84e1544a00869d0d4a1a54310844f17c2182c2b78fab09022dba5f0c0df17752dbe38d8c0896cf11542e18b7e96cb183456245fd8bfa07425b0c72d0c3e188439284bd0c1e19cc867879296ab187c3108b5496af183c5dd4b558e16425a5a5c5e303a1154639c861f0c461c941f18b5507bd145e2a885171876060c62b45178aa2145c515ca2b030606045f74a2b97d6065c62245fd807a1ce430f862300e601c402e806b02aa4e142fe83de90c3183484f4517815232ac34e86a50c3e188431180df0f2a145c325840b1f56121c1ef85e1259e21840e845178aa2145c65586a50f2a1a74054848514561f643058b4996962df2430c03d0e7201cc038805d270a17f627985fc8fb3037c01e872d0d3a187c34a86210c46105c9a68b4d16de05340e88f9b219e49a433945fd8e721c941eb850d029a4cac08945178d4a32ac3ca869d015212145158b4916c2509c5b3851708622bf228bc7390e5a151c352869d0152121428b8cad195e2d5c79785fc8a2f1f6465b85170b362d923ecc1b501924c5c3ec88610bf24c9a5b3c7390e5a151c352869d015212146268c491896145c2fc861116cd2d866558b490f2a28ac30f862316c210541ef843117c230340ca8c4497c306d40be8c19182e03242fc8401276a4c5a5b0c7250e5a1ce42a3850d16c2306c0be8c4c96c31a9434e80a9090a2f846248c4b181a13e45b04be18d4a1a74054848502fa166c60b851716c92d266278b4902fa30725a4cc4f19621e5465c840101921cb439c86a50d3a02a42428a2b284e151c65f85ff16ae1f6443084a308622d225abc0c926264abc6194b49997232fc2ff8611169128ae3ca8cbb0c42115432584591969204634e861f0d2a1884339948d0e191e5630f8623082650ea2a8ca2b16ae1cb43ca875319561a7435280a900fe4d6c24388110aa21ec410a4811983a065464f45518c4232ac325872d0e7215442f44795983e064c5fa4521902214843ca4bdba57a2f6c28b851918592f6e657851f18612f3e0a391a28ea7012407d875296af28ac65587390c3e188c3928b5708264e141ef850d08862f3c5ebcc0f03262fb25e7c6091797039c5ddc15503a12d5e5158cab0e72187c3928c5d16ae4b3c28692b896af2eec5e58fed16ae4e125e5c7390e4a182c286938500c24f643a980fb18712eee352869d015212143968739023a2d5ca00854d196a32ec22c8cc30a362daa5abc7390c3e188c3928b5707be143435286950c1605542278b9b81be07425b7c0e50e5a1c94118948d153e01740e883a724d12d5e39c872516ab10542864b4d8e72187c31187250a1a4d32515ccab14562d345aa861f0c462dbc5ab83de96df509c054869d0d4a102c242872d0d3a1ce40b4926f0be645642a64b55969a03d45ab92b716a92d5e07a8695283a059a5a6c61f0c46104c1ef8443169a2d565f98197193d2d365a6860d18b92d365628b4c964305340e84a2b9456413c95d4a2b9956509c30f86950c462c8420983df1456511c2d993930e5a1a743d885e9042928aea13862116aa192c515845d158a31625aac4130c3e188c1ef85b3284e02a4396869d0d4a1ce4310848b095a3eac2a5814503a22d365f6819718ad28ae2d9939316962d9c5b785cd14552d2e2d18b74964316cc3528cab01521a7434a8621090e113c3258b2115f92d265a585a916dd2c8622d845d19592bf65ba85a916992bde2d28a4a92170cb44854adb82a22b2620c8596958b053484f40f381e63f42550d45f1ed52a6e2d185a916ad2a0e2d78b54894b011c25247198ace1c642b547538c4a188c01b875294f7088c14d8fda93930a7c86e49c784661e449c44949929206640cd8bf8842b08545944949984a06b45ff44a580721894311808501ea00b210ac4a5042a1cec39289c7185225248ac831a9293252458049c7842a322c31086250652271a4a4c6210c4a25244e3d3ab18e1252610a8c8b05ee187c3128329185225240948071028a07e4608494985ee085464580f325aa3042252c4a512921cec56890c7123f2c041bd8b48894b252410a873b0e4a0c6448f89c7094a0df455344a595a21cec86384a51505271e3108725042a1cec18c8f6906361a9c0f789c724d60dd48ac89c914d72d240ae8a629393310461183291885271e1648ad0923f18847b4869d0d4e187c312805f008e247c0fb82c905612526310894904062f824a4c6210c4a0a041088c7e923b2eec5cd46078c42189495842158c0e08541a692d50d4e1a5413b861f17b5181e30382150c3e1884867841b14d61e441d386188c0f08543c886950c0e29ec48e835505be48ea48ec72d0d3a1a9439c86210092011c02689c9090a15344bd901b1339181e10a866f14d61e4431086250466083434e86950e1a20743038a9b123a188402489491392247c96c8203133a31ec613851b18ed247610a834d1536187c311866f14d61a7434683df0d2a1c3426286210c4a08cc10687391f323d645d58947138e24744c6820328da) (ReplayFast.packedGroup 6 0x250c921496980c620c415b806705c2273449d803b007a1b1c88e863d12461d044aad3e31281253ea2489048d6351ec35886f8929724ec549894092870e444a048319062250c01b894f1296096468c494b928620c44a5894f806e00ec683494d807200ec75283011b9d20c601c803b1062248c4a3c1c3062e3d244a0834d12b2003c4e948319062250c17b9352906324ec4a182370dea251c4a68831137219544a789c292a70b9c8eb494f93a61d6c49186dd128225741c882e5280925364a38923128607944a5c03b1d55251e49d8943046e1b7447e89411e8e25624a1c037007622c4482493b856e2462480c0370076091495148fd807200ec3fcc1c31e911ef617289328b871d3c49b44f58c12114a15bc2b71fee004c0088166856f256415b894086bf23744498302856f1fe447e89050f7a170c3a4861b12760adc3b38039007608e4491837903ca320c1af84f51b6d170e41885c291fb1fe43de80390026004449d894311fa05b4480810706f605846d24943856e250ca8982b69277411c2e1435f920a248c1af8f4d1e6524de01d803d0d8a18f2497c6cf0df123a601d803d11d122ee01c8037125e14ac6d68039006e5192418c9b90cca27323dec7bd130e20c42e147bd9362168c4d345c38b86261c4e9839d22ce2574033806506ae248c01c81071b9d170e4a385c30f7a1d544dc81e5038622ec04a8065006e00ec033835712ba340a463c2b31f520ab22e1c93b126e248c3a3893b126e248c2e189a71296266426c82b70eb61e5c0328067128225741ab931d05ca231c6488832926f24dc15b494b807200f4271856f0a1d251e4a390411209251e01d803d128e1d5431e86c71209251e03380690cf924ee45d85a9134522ee2e189650076019c0348f39117619f22e1c5c312ca30d44d349379282003c8b389588f7b070c49145c3856e24dc82089d3006e00f47f0803b1e721d6c01c803d136226e448289770e86170c89d88dd11b62fdc4448fd90f021ef449185531332070c83149378076019c03489359e7219f2478c6bf0c7915862b08450856f0adc47889da9267186c819492f807200dc67948f191e23d72494c1b5035a380a493cd61036234f2484c73d0a2123c601c803d11df1c84397851091db1cf428743cb9c7a46bc6fe42b7856e3d841e548e98e9e446a13cc6c904f10f2e474898d11da24241208927020e00e401b803b007a0b246ee82790d8e1b241e589bc91db23a44c682b704aa249c083806500c600e401b8015007600f403380691e86337c4df809528de1b144b448e9a08e0ada2b0c425099d0f2e1e58968856f0adc2b088ec91cf33646d681731b49158615b8561002600440b24561856e15844a688ef11ce260403280690b3224cc1c288e9214a25f2474c065002604a449989830ab6047c1cd8e2691cf24cc0328013215a04b44be88ef023e49b44bf456193a615840328069290e42b42ca88e90a8a239a474c065002604b401c80371252253c4748557023e367467481791be9239e01c8037126a155c73b8de702f234a22b0c065002e01a42fa859911e224dc473851507e6252c2a2892f0ac243bc49d45618ac2251a4a5c069002e14541f9856112960e6c8128955128f0fa478f48e791ce42944a7493791e2428449b89350a8a253a49bc8f10ac2239c4a985b512521d7c0328013214204b4031806700d20e6c8128f6512aa23a4802811f10ca389c706832b2829239e2b08545126e429c47348f18b3e268a1cec9410a8a256215bc8f11fba019c378839d049600544a382b7204a08324aec94112460cec4e9494780264052478c94713ae26348b389270676019c0328357007200dca368cd7032e3722476c947131a275c2a2895c8ff30b24a2447f38fe6174c2ed896c8fe723b42e788f08773102c1dc4753850a0b02312c06d00e24b6c7b54313a37e070c18945fd89fe141439f43e382820f1c39c87250a124dda0f3c01b022503ce352869508a101461f1805116aa2fc2028c3e301a62fac2fe804714f6326c63c805101e6189430f91c118d64aec60c81e704aa4ee2079c0d317d628aa028c0d317d618941f1861f238231ac2fe8a7b18f2074c03e805101821fcc0798c2f0ff22fe41948ca307423232079c0370ea603cc97b4bf980a2030419687f897df1d9c174836697db1884311939097d70f8c5aac41b16a908161db83ea8243081409043e381a2321a0a0c3e3031232ac0a09427183d2d3620090089393036c4e44ad381b642da0a0c3e3031a05045fa47958466402a0a0c3e319561e540a080d3031e326a469c17711a525be03e930f059a02da079c04901e5234e0c78c448283187c3118cab082e0f7c218934d09de2d341f1879525ae18844b7814111a601343258fab2576115428a8871145705dc62548718812128c438856691a70f8c4b7861f0c4632ac20b83df08624d342778b4d0f2a28ac65688d300be4aec0bb8c48945725bc30f86231956105c1ef8431269a13bc5a683e30f2a4b5c0e2872d0e7228ac56988d318961d4c95d854d185e146c30c899295a7100c022814100be084c11692bb187e00cc3e485150a364abc6114a2b82ee0f8a469c61f0c42283c33b877d0dea234a4b7c61f0c4632ac20b83df169a0f8c3ca92d7038a25bc95d8177189925be65b8047009a4b1c8078c05195e116430c896e8fb3)) (q (ReplayFast.packedGroup 6 0x1e6450e4a93871e45fa1f5c15507d50c4e0a8831295070bac8c143678eca0d9a50dc389143529ee39e914e93130e244c447f580661fd24c5c74b13152606372898092ff1aac4bf42b78e6a0ada52bc79f210128ae2d18a8294271e845b349db88362d82467c14703a1228635088ce8daf1b5c45049d78b9a44fa4e9d25d260d08161ff8204939b0bac03449c38eee4dfa4aec39b12b926fe0e19122937b070c889431f83860c7a18dc1c3063524d627189348c73070c31c49b985b64fd24d8c79b27f5269e0e18fb493470e24a2b49998482524a4c6c08b02cd109e3608426930f1a84a5d4983859a53624c0c42528e525fe34d90e692fb070c9fe49778ef249ea11fc797047d25be0e194b692d300d497c4965838649324aec241203d2566008841d046241224aac0f52029254e0a68f7f22ce05924a7c26d277125360698b4c929706ec09a80ef0a3e00249764947928e3a3474c81bf1ac5251e4a38f15034e364a4a3c1ab03523612400c01107b6139c7f38fd501361142293c4d90a4e4604400886886c705741b14943a0023a7494f494189c615cc18c48158d261a642424753842e20543a949378e421c9c2a64935809a01242b987730a9924660d381a31a91243e2ff8e90920b12a485a84832792482247ecf5309561b0421286e50c4618840a0934b078e12147f0929b12dd23de0088f53046212ac372842520ae12049cd80db08223dcc39287390e5a283c2bf905b0a9511fe23f84790d5d0c760e1831c82930524094812f0a8603fa474cfb708fe4e5a45dc0111eb122b683f80bd0172133c26480870dce4e82426c45516ce2dfc2db8a4c8bfb00448be43eb9fda165a057c1510bfa0c4a004c7d5109a02bc00483ea90a70454014806d00ea07c49dd94608f834f44050827110e9175627187731841170e3cf82eb25011246037806d0cf5117e3af86d107d21904429845e886700449ca823322090e762ea85db14750c663a8850c856f054427f8312846f139c0b3412d859246241568fa7275d02ee6eb81851a3101a60e1831880cf03748fa406594ae284c1c38a1e80c7070c177831e80b304e4091403d84960aba01dc27504f6075c0fc4039802208c403b4037802201245ce4017806a10dc20290e8802b1b4c15d86f8802717941f9401180c623f400b801512ca0adc48c89590476250401b84cd106e200ca24890504c60adc48c8959128200dc26688371f6610cc4ed80110eea318c4e14011802e512448282b7123210cc4ed82bb139a227401b80630072004c008803b062e0e8c0b288ba806f256400b8037007609d41be8904802f018c00b803d223a019416d89cc802f0ae400a8965056e2464031890511fa25644a0823706fa098c3e084cc802b10cc4ed8063038624dc03289cd0d82016403480670cf240940318039007600541d08316802b00dc01e8063038624dc03289cd1fc21b0421989db0dc60adc01c8015002e019c03488fd12b20164386894113a619e42a287750f0e44044c383f30a764c8c28740658dea019c034867d208e018e4a18063204a251c00a803d00ce01a433b867b11d24fbc349946e80c712444a189470076019c034839900c625944e9839d126a261a031c49112ca018c034812d128e0194267894e80cb25044a18065002604a409688ad129602ec0348491128e0adc033890f0b8619da05dc12d00d2005c1fa89c30022018c15b812d017625dc47b899901560fa408f8d4692471a4ca8a48e980ce01a4474867a892304b44bb82b7123225340318069128e04b421884cb00220adc05d803b0922248c6b280ab11ed248e01c8de512460c04785494f806e00f422946b18d5a1132096c43313b62534358812c929b251c4e6412d8dde04b44a693ef12b9253647b82b71232248c1c08399128225744ac82e50ede400c11d90a10b66269c4cc84d911921db408f816fa8ae1c3c41a412d928e273447b82b712320194009894d0bce2664096816f12820e3c660416f934e23dc0098011073225044ac816f24b1253615b89190da61bbc3db8381073225044ac894d2202270a4a6c76b280d252e3b7909b00d2005c45683f500ca004c2f18579251122b615b8015002e01a44564947928e248c02c8693006e00ec45884331296276c482929d06f225624a5c94100ce0adc00a82090cb6199401b803b1162246448289b91b6a270a4a3c06700ca0d5c01b803b1162004c0088167128e257401c80371a1e37240bc8e58928f4d4c48249438866276a49dcecd1203343412e8ea0851b08ec14648ad8dd21dd488085e307e64a9a455c1931a1920c61bd8952886700e401d8947124610cc4e98747106227344aa893a886710cc01c803b1156250c6dd48ab80c620c415b8067115a0b8447489b90e96273435988ab086624ec36e8037007625043b387a512a623744ac8bf71126240431886fd1a0a10dc4b24943915a10cc49d803b05fa25341d0894107223ab2456c8ab086600ec75048ab90622734358c6b1127510ce41889cd127610cc358c2b90576253a219c943007200ec7e18831139a250c219890511d226e4359894b115624ba219c9431062273449d86dd0f2e0adc0318037007a019c12a82370d6e079417089b91da63434642874f0d6224dc456896508663cb24a1c03713a6250c6869449120a097476649439062273449d89691372) (ReplayFast.packedGroup 6 0x94015825293b3284c2dc85c7145114862908c7493a30b9453a48fd854a41fc35748f791ee23f4a6249cb9f7237424e0c2ed03ed26de0e781cd18812616174903902c626124d0c0ab1ab1261611e882092eb1cfc28483c70281258e0fb83491e6d255e6d7818b19b524fe0399124924308b4119831c85ab12dc16a80b3102b2054386491781660b2ca7343e1aa1614321dfc417077e0f82481c22f045609d23e9c06905da08221eec44307b915ae071826b024321d49b140ad81b24c02005c1390ad62db402c40078c3e1d3c39f4005842e002c3e980ad000a001c09048e5984e516246ac3ab118708a403448c18ece1dcc2b9906509c60cd4198811d16bd22e612583970565225e1cb8771218e1ca41d683ab0cc6198454f488f8daa2b1a327c64f1ed121a61ea810f0059218e089802703e9207e05280a70042466a40dc39919f51f1e3a885830f871dbc3c94645869e3e62317c0e309950cae6768d290a36348a183c8d11f7e3f3a130c9c1065627444db874f04c227649308f610ede25d448b88f5060e457c3c98921066a24fc1c7862e860f154c2c18579130a265c3b483e90bae3eb44348fb30c8909864e889c1065626dc3b186d5060e265c1308583130a13542a9893f11ea18b62ec811f1fca18b228ec0e105c109864e089d1065626dc18389970e9e19ac3368665139614743c98731127e23d436a88e5005e00cc1c9862d11ba200c7d988c311a2318c0ff8975122e1f0c0e683b305720b2448186b704c2431c11c89568f871bcc03b8c13096a02cc15886ad1799147636a8763066a0d34490893f05ca23d41c9811f207a18b2183c6d50e9e15e43b991770f26248419a893f11ea0e4c18388db22c23d5c4ba85b30a390c1e1728763006600c440d8823060e0cc43a6811d130a138c5af4759a9ea4efa318c3e90bae3622317c2e5203914763a785790ee61e4c335866d06aa18bc026851d102518be3b9857920d9147660890d2865714744d0851d06562702316c5d91ead0cae195876b127d0cae35c8033006a24fc317874b0e9224844c291772326265c4ec86d50c5a223c44b88d510c6207ca0c8c630656245a317c6b9006a00cc3188897103e18bc447886311aa318c48b87591ec226144ec90650daa230c4cb832b86561f0c3d547598b4a2692317c03300620cd41a68c4b124114764e089d112c61d6449f862f1ec22764a7089cb0d66310c44788630f8e1d8c8488897103e23545fb86d50f2e187419587ab0a3a24848bb89970f87172c4d2451d87ca00cc018874b05ca22e4183851d066a265c2bc88b2865700cc018832b070e0c944ab916712421d2c18347598c5e53844e58f6113b21d8c3598c43111e235436a85b30f5624fc1c988f48c5f245c31789cb0d66310c4478863189d18be31788f48c8b31343e1462f82661b0425e8917134a1d6432289d90ec616cc01a814123220e5446e862f12ea10947a986e5272e2f32317cbf7006600d422a85f322ee24843a5862e8c8b49842f18975132e23d43b48c4d0c891d6648b89a50f32187446089d924c245c49eb897511ea0e644e589570d661d62460c91711ca00cc46089970af245dc490874b127e22344e584bd1845230648b89a50b96230446e8fb3189f318c49f48c191820e4449f4c4d840624fa625c2e5060d31261aa8353182230e430c49a18b522682621c033006a18b235ec6c7048a50fc0f986bd24a52a6e07a816494572a6c5158bb88023004481b4c4180224a3261fc01120b113ce00884f2813f004404f4c3b8022508a29ec0110a7930e60088cd2986b00449ed4c33802231ba618c011207d30be008939c985b00449d44c27802240c2612c0112629308e008928e984300447aa4c1f8022443260ec0112215306e00891d0983300448bc4c1780224212609c011215d304600890d0981f00448434c0d80223db2604c01121293016008906095b3004456c4a9f80222a7a601c01120592ffe0088fe297f300447ea490180223f9a409c0111ee500b6008802c80ef004403b47f58f3e05a23ecc1390fb10b164d5899b12f21b5c4e24259874a0e8c12c8f41137e0c5c39882ed05de456c0aa822d0cde199446286c3058a4ca40b242c58022016c06f91852489096607a816707460e940088085004601fc16286bf0d862314927915b0416196c01293dd20ca4d2c40a814d00324a340608671041a478c5e784ef05ee09644098bf90fea2a44683890097f338c47788f1b1a4e3b5c09b821f087625a23fac40108b2352c6bd8d711ace33446b5813704b61fd2409c1971a450b1601180f505862ffc03482eb02d10b0e13d8247048a059212ccecd17f23b8c10f877d05ee1bd46019159268e388c68c8137019a0d1c416881305860b141408259252a3aac6c0828523ce3ae2601cee3043e1df417b86f51bae3d0418b813b05da0d1c416822d0cca204c0fb8255058a4d1c0668d1897f300447718ecd05ee1b047a993831b022fe47a089bf062e0bb41778165230a006403f924517ff19944624bf9818e087c3be86f522b219947118137068e20b440982c3058a0a1412a8eb926f63e545f8cd1904b23aaa5f5c7392a0a05025cec79d291d2d9e30d874b05ca20ca5b0d0990372069c70248718272146c22c8870969b116c2fc81bb09463cbc99d495385b63f324a6c0f512a50116022894c943b))) (q (q (ReplayFast.packedGroup 6 0x3e2e7c58e451c0a06bc7464f8b9f1639ac0d18df89f1706748784f7d80c201742cb4f738c1648127b2c19b1b092bde57b8a369a0b34147b28d59034237e257bcaf7144d3db637a86210c3e4f2a7b2c19b0332352a6dbca551b6e289a7afc6571ed13c6e33180769b4b06240c781771b493a1e63484851e3602ba71fc9bd1d39382e9f2904f02ce2ffc7054dff9d0e37fc0d78e3e9e8704dc7a140a380fe028a358c69b0d613d76a008f4c811f10a40474f59862e0c6c8f289089eaf05a41844087810e02e27aad0f707b643d27a6c6950d4a11224e0c9c10635321e5fc8c871b9927064e083169e931e74a0d4f47985a0c6a7a1c32900093cce0a891e09c1b1bbc8ae8e0c91cf01d44734f2f80c201742ca431d85da0c72796c06f00d61652677c41d0cf6239e03885948ac34f0c226452b8ac2114a184c3090a56239c6778da29e3f01d490b413f827e25a278dcc2f1d393c363639416984f08c46134c69a59e31a2782c09b013a4dba77ac07f046d3bae3aa861f0a063b1c31e4ee184d209c43574edf8d2a1a9c13d4ec782a23e948f480ae9d674dbc0504ead8d324502754c693292d3a9e20783f89d4710541ef4e9d82a2430a748d21d0de2510a733c6c9089d021e01180872589386658e84951621374e70c8edf065a3aca139c27326cd1d7634c875c9b9b00b448083c49b7336e46e68dd305fe3a9a6dccdcd05fa0bec6dc4dcd9d4637341808ee09cab10748034e47844a0772713c52f056a3dd2709c41d0cfa4ecc0388dec9c1b0fdc90c456188321582215c483081e10aa705c085090d37d60ab822b06ad37b6207909c9bab10942424dc98a5e194a5f5c72517d5293e9778a4e956715c460443cb95660f2a484c729121136de2d08a4a9b6b0bd41fa4dad8d363df217ac62305e900fe020803e88571bbc243848308560fda6cfc45d1dd5325e378824887970f2c64b8d4d037237aa6cec199034606947344d958462335a69fc3b9077646ca01fc043007e34fa6c4c6d31ebd334e6698e55037237b2669c1b3035a384a0f8ccd303e20ee2699d1e71a6636525b0cb611b0a3a340d08e2a9acf105c1dc916a9acb04ec09e8ef49a8f37d40d18e669a7b070c349869f061618f2699c2ed063d340e7ae87b50f661a4c4744c9981a6340a613c047184d2ace64b8c99034e068c69d487b90f62aca690c1ef06920c5a687c3290685341e114822f062d34167228d63035a3812681c0c51b190b1616288fa93631db44d84701883a165a37fc7010cfe1bfa56ecadd0f55340620b83bb0772195c1fa45618ac21342679c1371b4133a670e8e5d035a35ea66cc24d21120ac266bc67b233201da66ac4432631334e026840b00ed330e07881b125c93306077812487870f0c28847d980821f621a3c1a90342367a001c035068e20a441688410006402265fc283050e34ca65ec03521d132ee0aa91de996f32dc65e4cb9874e01a48e0826d00464d1246ac34911a932de2fc8cc496ef16ec5bb485188b24c5c42882049963070c187873e995f3ad410b8ec6995b50bc7b586c510e932ae1118208994f4cf41a0462d8eca18b2651c55b13ad0c26295818b0611327e3bc854c993710847c548e782f605fc66a452b8a56239a64ccdf11c7a06846aa4c97992e06cc0ce81af1a79325e1e5819b03323512002c285000924a649389290332067c6a4494b88ba252a493cc971252249a64bcd4d1bd606ec7214c918802115c4a54c8d991a10e421a8d20991b3c6c21d8d2697e346ec22d84571b1524ee49d8d0717e1177e6e78d391b5636846e181370bbd322e32d8b42990f0f4401642918406175c1f48290990b047c7054c83832e340263fc17d1b6531ee2f2933098f32fe47e54bef82c62fba63bc6130c2231d60a980e70bf9209612086df8c3e1b1c357468f89c615c4287446381ea46c2148c0ab0dbe406414888250d1e118a008c047002131ce200933298e309ac0ebc1d703e931be394873d0a1131b61db933698d71a7c354848498d31a9434e848498cb18ec9d2931898c303a4385841b09950a760ea829d0096105c31d8f9529be2fe49924c5982aa164262bcb2506762f8a494c19b1251313e03894b8989b1d34a3e436782c20d9a0c2cda71c7a061467a41dd83ba0832625d40f01d52ed65288b790ba22ed2510c16114412c5672d8da905fe391a56ec7670ec61d9458a46058c0a39d24e8c2e713a12b5656a82e915b9310e0bc81731b5d309e06d80768bbf0ca42ef4c238bda17ac37793ee982337a473c8bcd82e23a62522cba5148a287a5d2c15d02be2cda2dcc5b920952db65b68cdd02fa33da5b6c181032636a25afc6eb09092766025822700ed272e2fa89d8896b06440c58db0895f12d4257807692af255c67e8e81032236ba4abc9cb030e255a58fd21b1e492326174823911912c263a4862a956f0d3492783170626456a2dfcd171baa0614741406580ca0e342df4a739e0a375427d8f0c93bf29cc1c989de94ff01bc03a82e08ff71dcc3fd4a4d9d52341c76e4a4393c6057c53f45bf956e2c7a2dcc5b90b8e17042dd8ba48b7316e452685b5148516e62df85b914752b1e0de8df8956f0e1459f4aa9956e2aa41ca8a00956f0e441c989f0955f28a4584839514192a7e55b89f507262aba43dc38710f528a61c583830712285a387c70f1345284e3f98c7484a7) (ReplayFast.packedGroup 6 0x1e7400f876f0d3a028c532815117364c7c7d6926885330d341d940a3802642c400f869d0ede1e741898013216242cc35186930f3a007c3b7869d04f6440437a85030a0a13fc2c189230e7e131c171829901461eea00fd139003d36ce20e901698e706a40d28d4a93a348d4639401f8026274400f8c3498e73cfc05040999496169c51b401f803e004c1d2910122e2026437a83eb18fe05547e6858120b9007e009801f22021bd47e049d1888a05a200fc6f5003e004c8808c7f00264404855801f07c23a9c997809925fe037c0aa91dd083a27644e88db2803f36e400990b10d421a8c34986f50132400c639917107461dbc06f815503a249a42c58449003e4ebc65994b1004a19b4a15401fa3de08b400f827e9b730264009876f22e20e8c06f815503a249a482e4bf197e23c748dd4db39f9e00126d2cda51c5e36ca6d2c1891c4d36561158cb299df2cf41bd8af499772d8c2d38b7498e71064307921090bf032406a8d70800b217c0024c69856a038c30a4445873244c2216d10118fd02660099101088a42ac04c83e118d24cc21f0c6ef265e10ac06c80b7004a10b49014099a6da004c88086f5088a33bc0098099074a1ed439791010e42111437a83e1202d0266009844501321bd4569d10119dd132e2658614813302645698c69873229ba56ace051d3206ec6b14ad381320eba537c1691869026600991011d4e42ac22286f5265e46d472a8fc11eb2026413a893b152246ec5f885d71b7229ba04cc27501312a262d48b1a950f18cc3394a19819a033c76b4987930e1ed205dc0bb1d09279601483de93a32fc457e49878f6e1cc48cf494993ca0df450c456198d23afa27ac45718e51116009900322e20e6422286f5216213d47ab86a10d2625247a78cbb0ac125263079208924f249c49485339bf2069473c44f5a0ba111600985831f7242c437a900322021a8434984511292261a047c7bb127632344e88ad48027023c00980f5236214cc00981511b2a11142ca93cf1d0d111628184f508892a1620c845294cb05447d683b291cf26f40b4485f9c623b041948ef08f77323449d8a87150a279453b8a89052229922c7c85f1d090a66336863d061e43e2051c30f045a47aa009c6f5011e1eec56980131e5a028c9bc8cef0dd2239c20e8a0f0f3a36947aa816881471bd43dd801319de1dd4374902511ce465c2c785e51e5a023c569807f0f3a028c7a482690dbe10bc450802b05313d2600993490f7610747b983b280271bd404787bb15a62fac7a48c7f0eea004c8d84e1383ae1aba6d2c6c91319004e20e879d005247b43aa8e13002636927a4c7bb011e2b4c37a8beb00fe47740368491232e1dd43aa8f489edb059c7aac1011e3f0e6488b4e87882a114a569c7bb15a64db26d2c41d276514ce2998169011d2b4e30583ea8a6728ac30583990bca023c29993e515a62d847e14ad3a04a42dc56990c500da1bc412592c48f77023c3dd86091b2a369403f876f0b063d743ce878d283538be0c78dd69c4f06547424da59b4a1eea6cac7bb0c1236549048da58b0641726cac08f253a05a264bc0c501963342634c3291c5d25261ed940290230bc401647bb811e1dbc3dd949a85230e3c148408f8dea3f2c04785e50c1618244a4815118d21eb464b841d102231fc2ca8f5508a636543ce8151083a165428284ff0e7e3a7418683b2992f1e742c18f5d062531a604789491f9631a464b4c378a0630da64bc6f5204a31fe20e8cef0cf608b49b44c698f3a1dbc2c193ef0d3a0c4a5fdd025192d2526047860b1869177e0ed8208827704d409d8e1c811f023c9bb444595b6140c2294099927627b2047cfcb0bd61bbc3ce8fe50f5a023c7be809902a22b6c28185051bda3a1c7a6923508a502660478f7d056a3f2c2f584250dde1e7437a80990832389c2cb814b0bbe4b242228beb12122fec27381048bbf023c1f583088133023c78f80990bbe1e747b692348bbf026404783eb1fca3f2c2f584250dde1e7437a8c69090a37b40ab839b0766313c13493a68133023c7e585eb084a1bd470983db28e1023e7f287ad1f9617ac21286ef0f3a1bd42ef809908d611cc56284ad011e11144a4810f0a563bac281858717f6017c025941097f7483c43a9109048637324a4c79d0b1214ac990466392922fea295c8d318b9023e28185890b0e1d4429580f30d361b149908fa5015e023c1768dcd13b2017ca0840998a0616242c38751084a1bbc3ce84531e9a3c146d690b9261e4c847d280af090a0bb40268f970cc600e415880988bbf16247e585eb0bbe12b40e88c359b4a30d22efcfcb0bd6177c8034c3598fe3912331c06d0cc63e647b54099902619dc04c83ed1869401e7b085890b0e1094377830925fe121402680390f220eca2efc5891fca3f2c2f584250dde11540e883a32272030406f80d9090a3e5c2ef8fe7200b398c0cb8cf89fcf05e40bd8d189fcb1bd4812949b0ede209a7f1c6c904f5001676b8ec11de238c46c680c7026e00127f0c32d06523b9a7eece2b1c220c9470e4fdb869a01a26cac0e11b293f5697f8d049fa306b47314fcb9f9641727e7cd8d1cea06b47184fcb945616042c2860b1f964df47e6d2f5181250ba7e5c3b324ee4df499a8d051f87289c7dfc5a914953ee62c18a2a9f6b0a7c7db4fada6420c34057403981c200e27ccc02523e5)) (q (ReplayFast.packedGroup 6 0x399471e81bd1bd53a2610c821f1d61325e64b80c31ac53906208930313b132c676f8cb104e93806392873b0e7225d26ffc07300d6133a6f9cdf31bfd351ea1b8f5a93f7351c7208e89035e38024fac9f513f535267f28d83035e3522302c6051c8920964128241258119a6334866700ed0da6914836904a204140164e699cd239e2803d07f0e121c149cc4fe58366360a734cde902f63c4268bcd171411380e3c78e029b07360c73481ad1c512a7e3328a9e9f73105c4ec413d827204f40a18d98955f0e3c5574f299f7206747944fb99cd2069c6ab478f9f7236746fb81ab1be11e2e3c7878b0e7d39960d881b71bf938967228d6303663a326f9cdf3033a06647124df39cca068c6f94fb9833a06647144d47a292351a7cccf15034638da68bc9ed06f2288a1ebc3471a6d0f461f185b90bda18bc7dc85ed1f3228ac1e881c327e24ddc1eb80f5183e02147f48fe4983f2404893802c87af070c28589bf0ff214341eb83db06920d2c60f890103ee302403f8fe287a328ac7dc85ed1f324fc49bb83d126da03d45fc91db200e2bd468b50078d9240448e943d188c601fc7dc93f126ee28ac7cc85ed0a160f4401680fb0f3e48d47f2cad514a93f3612291ac9f97360c71481a11d153eee3cf83970592431c1d482751d5a3aa441281d89f7316e40b485ed0c5d345e741818d1a2d3eb6077833e95332a641be8b3c967f2b4c5e94a1f831a3a12032c065167e287c1c98b0495eb2a641bf8af49f3317b474741fd84da07f27bec0e91ef93dce0718f7327a13df63e08ee11ee744248fc4e039c8606bc7014c838e5e142254fc2db0d8622c413d8903048607e251fc18f19051ea61bd8b2e86bf0d7c3d44a3381c647724ffc06f13fd21ee43d8a9e8b5b28cc2d68a3e9eb3092c1cb902a97cf456c3988f40878b104c20683c496471514591491d923a2f9a7abd04314460e5455a4f558d360ac23c1c75b24821e0a79fd4e515692e465c88a5e9d030634740490f8b5e2d4a1a7c351069d191632290c88bf717ec4874f2d898212ec03b4e95848600b2749c4ab274651fc351826928112c7e9418e970bfe3a4a487cb1f121e3a52747cf2d1e7d17ee2fb85fb0bf23a3a7a4c423211e53b279fce990c023c9a73dc66f1cf53cb62fb85fb1d2d2b4e5698b3c947335840dc8e0293ef29845128a170a8a28e24fac9f713e615144fa4ec18d321a843864b919722288a15ec5a3057937667348dd902f2346a726d30f014a4f4404184869b8b11349158dc4997f026c6434bd5a3f21c32569cec117a90a1e3bc8786850732fc5698283050e332a569cad3199932fe65f81791a9f393414182871a9d39366aa82851c9932fe65f8dc1050a34d26e1cd39050a370a78ec6e1083a19e2456c0dd11593c6637194089e1b1b9ca574ef19a960a1470842bd978a0af45e34eeb82a210542818598950b10545424ec1801e2c7275fc047009a120a6eac6e51ba93a1e360870c869f0d3c03b4e7b8cca4ec462042a185423eda718c3271b9d180e3018e930bf63c92301c5f90c063a626afc1b51abd38be8348283050e35aa713c1bd037e352a6dccddb1a3a05e47354d259a4a36e40d781b31a9536e66ac81b91bf134966c28e2b035a39aa669ccd31a49113634b86a90899301e212907897fb2dfc62881a917f92dfe0cd819f180d002641580090fcd2b565bf8ad49abb31540db8ca898e733e467681af1a392dfe6399154946303ec8d849cb879611cc237930c909b21345bf89cb1461350e6a18d5c9253056c4944bef870e2fba464c38511910b5637382d4802b1adc00a439d8b9e0e724c4c5d1131135b609a922c885b037c2164cc1826a33026a8c14d173531961168c6487bb104c1ee42b78e5e0ada3a9c1f3267d14f6013853c8087010c3a94017819e005a61dc7791875350662f8c55033e3312692cd6d1a8206bc6a84d1f9cf638440d08d6a871b0e541c68a9e9a1315cc9bb4c7fa94229525bbcb7f13962dda56dcadb157931a634f86a909151f5e07384ce8583114c51540b1818e02c43eb82c08ebb1b243ae845095b72b0c2cf8ac095a70a146844a9b9bb605f47354a659bd2064c69549d1809a00b448083bb0a21248e3aa923e904f4cd48a6930e8f771eec68f84351a491eee21c843b1e310b2e349869b055d0b1e16582c700ed18be3178183031e390a317ce8302ee39820b6c0f525420bac0b641fd845207f2299d3b926d90f861be89ec83fb27040fe40a38046076c659408f9e9644241b9401f87c2391470281b11d31004e051801f0026023c85585331f761cb4377900322021e7497f8c690856106456d84a913a114ce047801326620e640b480a326f90f862998199033e38da051c08f0026400c88090ab07c1023e051808f0dea004c8808db2811f028c04786f500262b4a216d2dd244d023e04780a30dea004c216408f8026023c41386f50f7610643174827811e007c28285030146004c88081510dea2e6c2c08c7f23723c3433944cb80fe2a6a171c1831d99023e051801322021bd463f80130146440437a808f265e132a047c0132156007c28285030146440437a841d1caa19cc7e082e31e1a1a4c3d887b70732493c04744cb883a209c24884ca8f77185451542e3883a505c33940a38146004c858869d0d261dbc00f91010f3a0c4c37a85871dd6425a051c0132162) (q (ReplayFast.packedGroup 6 0x1c34a0486c1281d10fe3cf9421146609148fc42378076434c86f937b00fe3db401d879f21a6437c7f6934701be425487c9105246a434c9a3937b0d9243d421f803b01be42545cd8155028e44d47f6807f0f3e4ddc11b89eaa20b11c48fc50f98076434c86f80df212a4d1c3cf8757274617ba87ad00d0bdd437e8698c5388c636925facbf518ba05cc62950d39d6e434c01d90df029a427c0a6811305e60dd49118a2aa1e30394170480f9d52203a877cfdf0bd9203e13a8ead101e07e2874c3992355119e37286af08ce1c3286fd0d326f92fa6046816697af2fa45eb4f7581ce3dd2869d099143f28fc50f50d18a164dda302c6051ced3f8675e8fe11c5542fe78785ff1e15421e039807506ad30367ab891e96bf315c50349efa43e1c324f5c67b0cfa27ac32486de93d7327c5af85f088e311c43eb49e39afa387c0d68e5e93c31c34227c6e10cf100ee01d844f074e29bc11790be889f0a9401d844f10c70394590444f875a00ec0b483a5186a00ec1d2816926fa18dc01d83a502d2113c98790d2889f00ec1d282c925fe437a06bc3a5186900ee227803b01ae05a48968308889f00ec0a7912b01ae43a2035c6e30dca17ba01dc0d7007601ac0b4908680d7113c4f0803b145601ac08d806d10c63ce44ff444f81ae278451584c10d823b0422749e1a1de035c75b475d93c627bc4f0800f13d500ee51580d700761b241d98ead01ce113a01dc75d01ae00ea5ccc721173100ee36483b304f644d45dd81d1048e090c01d805d26ee2404287475da1a2035c877806d00d6303408d811321e2009c27380f70bd62e7428387550eb9434615285ed0bde035c86850f18d9212b484650ef81ae2c84874c16926f943461d98ea904ea3ab489a814d03a2427c08980d9090a009c29f81f921a21b1c355827a97d72fac9bb50e781be52d26cacd510c6e434a331c663216d035e0b480d71aa2374a152c1691ba5035e0b48c35075e0ecc864814f0042437c06b92ff054a36541ab50df8c6e05a4869cd05216d434697d831504e942fe0a78356a1733aa47568484871727d44fb8391071628323aec1f90eb942de52a90b38b46292a219c7730a92152c0269485086542be271930d215b30fc2a54d098af2342267fc50519fd429e4a0937699e704ec6794ddd806200d46ee509d865a3ad273fce7f031e3b8a84cd1151d6f3adc84bc197032a337a6e9cdd3030606546d55095848a442275bcd190326375a6e9ce6302fa375a6e5cdcb1ba6387c1948eb6a123204c459508f89c642048a28548a1133c2c693817f1ce9143e1ed87550a1d137626e8bd08313062473e4eb19c5e3b4475882891ae1421e538903e992b1a6c64a4e098ade41726dad06526ed14ee29f853b1b69372e6e98327064a382208cc11b023201ac9a843bd887e0ef26dec5311d392cfe840912895032a04568412181c6048215ec2bd167d36666cc8dbd065a372a842c79f210a4fca466c14f1199421696a82728f531ea457344eb89d60bcc082482788a650b44139438a1031c84393854a9e0b114c5fc8f04a0d3035482550619626169c58d4daf9c7a05f46d742658a6a099282dc459197511be06e846e9c8339043288490a0933fc4824446f88de133a78bc403080e3c5a2bec57f0afa01da78dc6611e3529d61bd837f14e9028e0ea80a2a0b32af45588545156940ee81d8b96a0af138ca7c9478a09710243e45049823604648df81269b6b10446da44cf881a133a021c0c70085411e6e78e5d02f2344a81fd03f1cc5410e0a690c280771b2401d4e13a4be08b43628e12a0830534990503f9fce375a70cce19164940b62d78b0c89bf137c5984c8b87d2322a540d02d156929c65408a7115bd2a061bf837b150133f671e818119f9029605290df014d3936965861091371b9498790571c991f3610183910daa187417287650f9a20cc44d88210a3e0cca81ec76d0f791f3636e839105ca454c3e65037830e37a2580d4e10b061d445808619097e12e445d83b1272a0b3c85f8676a06712f4360844e96031dc42c18661189249a2553cb0106fe2a9a576cae706fe2a4254acaed06fe2a525d8c6ed05650a4e16c829295174db4950937c94ef2a2c0078a7686cb0dec3af836493532ec44d48b88a06334740c98dda94e30dec1be8a7097331cbc287480198120a620f5cf39067a07ac40044df89be2e62816cab1001e2b3a815c65f00ed407e7c683f8a037004c309487d991e21f47d988d08e3f1354172874d0e3d081e37682070ca5323e2e48c8e86cb13640b085c906ca323a400c6c910010be644487470d660be44994fff8d8a3ffa80ccf7f12ad097e398879283cb1aec0f28f530572097c7ec501189ca449a7ffc3db0eaa504a7f2c0c9276a47227a1cf0f1c461464788436585ce1d1c3cd8364991f05846474e018e5a380278ed4030cee204c20d84829dcb029c7b58f7328661b0404184489dbf3c743864ded82a237b271fc76d05d240ba67fc79f1c7d337645d83b298871b9c1669408943f287c68c45bf8b922dea0c2d00f25e905c60c28c4319fa05c466d44b58b7e12d467f818719b93aee73181771d0938a60118eb29c073b947018e289c77147c7844e0386523aea6e8c0c71e85342e72f8dd102f234523ffc7ff1ffd0f0e8f98fab07850a0e1418d0a9bf738ec0d88dfa8f1f380c3c78e8a9bd7) (ReplayFast.packedGroup 6 0x522474c00b11d11f0600587c088ff002c23f4a578016295a5f9c00b29bd22b600588ac973b002c5ce42b780160ada057c00b015d0c4e005831297db002c7cf4465801611925f5c00b2231138600584e0813f002c04f4bdb80163fd229ec00b0a79022e005808a97b3002c9194bd780164fb2154c00b05512ece00593a2937b002c4de4875801621d2234c00b08d10a5e00582969757002c9904b95801647b2185c00b06152d56005919c81ff002c07f4b4d801648d2552c00b2471298600591b29493002c8c34a358016471a50bc00b1f090c5600583149423002c8fc4a0f80163dba4f5c00b1f49276e0058f768a53002c29449c780163e224c6c00b13191abe00586ae8e7f002c39f49b18ba639e24becbfd187925d6311873a92c70d241a58c3291cb29245088a3491a7080c68f487180161b9434d86ad10e1069e0d389ec87ab0f540fb487f86762852438d0df0909214e81d8be2903f1ccc40f4851801617843b99065029234042a6471d82be057459d452b8e3a14aa413cd731ad20ca46a2481f976617345e348179482172c5254801968e0df455247d99fd22d8239dc11102b11ce6005814f21d61e2a100c2010c850f5e1eb8ce28e67174c43f472d810a48c21c6c7a107191c966828fb51f151b5e6fd819f034a37ba30fc78f0c3e37ac6ce8df08d4f282c530833b142d1a765888ae706762e1234ac1ab1bd506ce34a81b3036e06ac0df8d4c83671a547948e430366358234ac6950d3a357c71e469d833e06a46aa46959e523a2a12fc72904bd06761c0819c8ceb12a441346638cea407a317c15b1a9114ce03a853287c710e41f14623a98625f2238c60d08e1188619a8cf28c3f067c73245c98122325a028c13700a1164e2e08592877b020c1de407180e2214a299c05f11c907ee4b181fa8a4f1724293452b8ed23ec21f1c0cf1699085606488708283100c3ec413f870a26c2079c5331869014610c8d0e8017002c07980510c5e2eea079c7331c024ddc005c00b02820f1c7a684bd0a55002e353800b00a2183c1f140518016283c62e8141078e04fc07980512576234a028c05117d504fe51580518016283c62e86d70016188430f86730d2a198ca55881d17da4e24109869d0d1a271c39686090f62085439c81410c461c9482e84ef0ade205c028843b0bd22fcc95d92e880a301440a08cb5027e324a36bc00b0cc60f8e34e861f0d2a1884a5583e28d4f1ccc700905c8d4b12cc2f946638c321ccc70094ef0a5518be00594668a57002c83943e38e1a19ca0f3c05d03cd0e765c78b63172a2e2436b8a368017002c1f1839d02aa427c352439d943e0e741f1852b257618bc49a8f328c5f14ac39d862f0532253c7ed462f873a002c34e92df0cc618bc85885b88cc70e74352800b0c6e17ac23986628d4b002c0a083c71e9a28aa303c22d00d1134628d885087c7002c1f1439d97d6002e0a083c70d4a1a54005839d0b06114482e439d873a134439687330e4a38046f68c770f250e760058141078e1a9434a84510e722eac82e400b82820f1c352800b0b0616341ce81150042181c06f860f1d65181e00585830b1a0e742688f331bda46fc2c586071eba038c4008aa08c0f305499a892701310e760058607073a13442c5858d0c2a28cc8278c39007205a4712869d0d4a1cec34a89212109181e005858302820f1c3078bd6873b134460884d10b0615e40a083c70d3a1a54858821520ba0e749288cba8017002c03f8141078e1a945aa80df268e276c759400b89a217d43be872d0d3a1ce435386950e4a1e4c1198b5501be054c4098547074e181c8ad83a3236e4b541578bdb04ee4bfc54a94b1193a31146148c0107fa03c40d6800a89a3134440f897517e9207e5ec8141078e30ec4f585830c1246fc7998f4d103d30ee0a083c70e722eac4f5860917af3d3482e49eb97ae13444f5481fa87e207a5ecc16917af13442954b558e5a1a74399861f0c421c9470086190f26106c5aa90cf0d1a41724f5c72d0d3a187c31087250c321e4c20d8b5514661a3486749758e662f5c4ba85831c0125d639687251e661d66a20879289a3182c392872d02820f1c3068f4d0e721cec399897520b912ee3798758887f018402d84d080c7287c89386e30f3a018c0708f9f0d822f62031c063224e1b8c7438a2a80c74ddc01d91270f3a1b8c50f8f7301c63e7c221911d23f2090425d84ab01361b0c8838063186a070c08785eb21e630ec6e6805f0cf1018e01d86e300c610fc371912313d5018e03f86e30f3a132ca318063129e27aca108f830ad537b600d805d0229373601d9107021e070c6f68eeb0a520c3c8fe827701023732893d125143e00ec62f82bd05d650fc1ba86a301023dcc9558c94a24b314c50f512385b64ee288fc16923b63e8a88dc37d1445444ea878e811a29283e030805f141d0c768f3831d0411443637189eea21719544f75105a696197c40950f9a45e481c24450f59d820d8286fc4790dca11cc9cc870ca1a71c0c98d4f6d9fba0c9c84e4389871e0e245824f1785be19a2744c4091e2d3656480850c98bf31540bb8c5e8077434c6ca873b0d4e00ec1ba8e890c42187c9bc806d00de19e2744cd9520e64b54a3a4e2582820f1ca0794211e9932be7448cae834f0dfc504419d9c4a069c0ce8d589b2b08dc869803b0f3e48d46ca8dd293d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20dc41a880b10460a3c5c2854516c6156c5be832f0342080c5c088bd11d5068617482b90a4a463441a8823047620dc405828f065e2e143b0816306660a2c0d081691c710cbe5c2876103fe035c34e832e8ab7178ca7b452585d22b045ba823b06cb0a3c3928806866302a421582e907360d94377833115822e8c5e29509100a1db40ae8899106a208c549855b17820f9488092630b6614945dc455b85d240e454981ff17821dd4329433186ca1bbc054842b05d20e6c1d2879d05720e040b1887906622afc5d4918d106e202c2d0890f0ab6004c15a8baf05b61b04a3f877f90ea3daa2adc6ef07023a3c58f87ad08d612ac5d786d3113e3ef48a18bac8663058c174876d023e173426c823d0fda208443281c10662275c2ad860117a5156e26c85cd0efe156c4d18ac290f310ac1cd83a50bca235c34192630c262b345d78bdd1ece44e408f85cd22e5215611e8864900b10ac05482e907022194392cf3502ba40a21b2c39902d20e941cd842b01520ae41c0815d10aa1c944028ac115762afc1b28aaa900b0ba411d880520511c96311872490ab2f145c28acf1312063c50d452386621dfc2914819a2b230d2402c837106a202c411828f16d62e14573811f1b791bf62c28581180519fe07f82a684fb1b24508827c892737fc6e2442b89260b7c054839b074a0ae41c0867f0bea126c5588a1516362c5c11d81630b9a136437e8b11271e12cc6b99263144a10aa37ec28f084621e4403467f874a02a41cc8a1516362c740b185bb0cfe1eb40b4916e8cff0e841cd83a51012124c48682dd05be0b6c3b788551d262c6c37e8b1c892702a41d0839b074a0ae41c08b2509261dbc5588a1504762c6c0b1867f0d0649a45889445162519fe11d876f163a19fc85080130f261d4437ec59f162519fe5888e19051e206489e4493964a02a41cd83a505720e0433f868315622854588823b051e201c7eb8f351636058c2e8842309251a0e85085e5203519fe58e80a907420e6c1d282b907021bf4341867f0d0220148508ab1142a2c4470c85c501560a3c40c8460900b2c9400983a5142a2c9c4028b168dfb2c9415c86fd2142004c50a8b27162e156c74b8b1b02c639dc5578fe91b22068471a48058ab6071c74b46fd964a2ac450a8b111c3208ec369828f100a1bf2054c39901522c1a486c0631ff9228633288a091d74acc58f48d78966179430a48d399c2186245ed1010dd23722450d15f13820544620485599c230123e9d1591a09094e3ba86e30f3a194c450865d07e6094c005447d88d64e42111ccad17e622f206bc2230fa502a61cc8a230732035c3ba8b431ece0e6c1d2838108fa0ae40548ab488fb035c3bb83a522b2215206bc47d22b20e640b480d690ab3fa461a463f8836485223ec3a507320e6c31f8b4322021ba423e8a2302d2341223ecfb701b602dc23e8023254d18fe1cd8399156a0e64511863f1ece0e9415c83810153234c05488d690130e6c1cc83a50092011c025919910122d0c48688eb11a624aa404c3a107360e941c0894505d246640258047138a23ec48d876b04061b6411d88551012201c4118f35066640a45e481ad1ab53a4e83590db18052a5e59d8a9706f22bca605c401086e302c1024855875a0ecc1c088549d1701248384e878ee617b2098c0ff026132161c78c849ccb004c8af46918f361a4235ac6b528b538968da861896a33d64a4f907f17b5243e4878b509c270e64611927494fb444453e80be9c1b1dcc3a884e30e7d2b8e6198c030e191da611d876904062b8a700c311022a00a47c74db19a2605fc72e47d3a3ce1f4a5bfc34d16fd368e7178ed09a6f0e9c5b04cc9832e063c6644b3f829a051c59f4d31873231ea62ed0bb09521094482848726c23e3434f86a318ba50b2697c46306e915fe2129033084a1b04807881d01c24dd42c281cd111506a63b9915b0afe31020cfc2471d29066e0cd8db11a6206d46d1419b833e34dc0cd8da8833f06a40cf8d2e9bf732541584deba39e4f1c85a4c5b844a507a557c3ad13920eca512c0bd016e00940448e0c90f7316c00f478f9e2a3a340d28e2a8d2b21ec5148aaf1449187e3c786950c3d373658d8bc50a8a2cea4e3c6c3138d35ce2598d72984b196c5e046678d7e195440e866718490e2e1c6838a99bb12cc26284c318c23372626cabf15622ad46268aaa9b8b41b420693912126520a6dec761234136763b98c17137933869d683b294fb02243574a7794ee29f20d1ccf5034633826b9c5e50c2d28860af8a209ad3135481e49878732261a6afca2314be28dc2a28a1490fb21f45204c5ba1ba2b525bfc2db076525f64be8b7f18b50aae85182ab11f935362e985cf8b9e28ba0b0c15f02c2288a005c00b21a508de00582368243002c0904d49801651da031c00b00c5119e00584669a7f002c70942658016099267fc00b19fd34f600590409a3f002c6de4d0f8016410a681c00b218534060058ee48f17002c3c54cf38016401a66cc00b1d2532d60058f7c995b002c7704c9d80163dca64bc00b1b89324e005949c97ab002c5ea4c79801650c2473c00b11cd31760058d3e988b002c91b4c3d8016340a139c00b04e530ee0058ec69853002c69e4c1180163a72600c00b18f12ff60058cac97eb002c66c48fd801623f214ec00b05392ade0058ab68ad7002c2b541498016) (ReplayFast.packedGroup 6 0x115c6bb442b88b6367a213cb7710990f863d88f80877f237446d889311121bdc278878087731bac7ef86af044e177a198c1cf039a01da197c70b0c310bd62e981c0851b0a3412942c5a8520fd2146c6650ee615e401c81330ea249a4271828d077221442ea428d89c61d443b985790e72418a129c03920b908e64c785a5135900e611c8253097a04cc01c87730f120a3c14685f30c2d0a3614689b6851f1b0421286e51ea621d465692aa851b08e401c87730f1212f480785f30c2100e61478039058a138c14642c5807212f430c828f04a612f432d813301be0b142f082f5285a36b434682db1a010bd6332864b1cf60efc0a388a8858b0a3c01c8e8b136d0a3e36084bd0cb600e430888cb02660a3c66c8980851f12f401c8611047217ca146c1330ea249a439c850c8073094c338866f0b1a15e411c828d26aa00e47a985f329a90a362bc865b201e0b12145c0491a09094e25e90331d82094c13ec76f02de2272129c4bd04a6160c30886c1211a09f449a85f284fb094c2c189b71115094e332842684731dbc371889d02de1a32111c99f12e223cc48989891685079627c856683431bcc376864a82df0e94404816f0342079416c82d704a6088c2be832f18fd088e0b781e505b629741d2839b074205bc0d081e504a609f43b782d705b61e7400987930e9e0a2c30987af0c32318411c841b22d611dc8ec82228517094c009816f034209f49598a37145e295452084950aaa3c8a13ed26118fd094e1cc816f0342357a11cc79d1ec6479c14a86e904fa18fc9318c6083cb0e640b781a11abe07940b7880907420e6c1d2828f11a61634009858b180629720f2c1a102de079424d8c7e83cb42840b7842b01520e6c15c8381051e178c880879b14ba27b44fe8a2f1496296c11c86b7084622920d0c16f085602a41cd83990572094c88081a103ca345c14641e584a60e6c0f28fb702de20241d282db05b20a2c17a842f2566118217ac6130b0a1604604428b85ae0b6416d81a104a644040f2816f085620241d08399074a0ae4832855b1ff21b2c17a875506620a2c2ba8ab28663294c5028a4f17a50bd627187770f3a0bd427083f50c9601cc3479159215d0686129910103ca05bc21580a907361e740d0877716aa0bbc19882d905ae0d941bcc129215d0d960e185750222415a198c2b9066106861b2825322023d9c0f2816f085620241d0839b07320e941c0862306f2068430943799f6e0de416c93f907c210bc23084c7099e104c8e58c87197e2fe40b4937288c317ec52a442fa202004c9e18ea717e228b21f0d101181243f41fc873b17e2004c5164379989e29fc87e83790342457a1bcd1010b2e17ec52989f913d23a6c528436584a644040b7842b01520e6c15c82db06630f84146425390120e841d287ad06623a4c12985e300c5094e1298331101207942f582dd07420e9437e897518661862129c3310f5a20241d082db0f5e07940b7842b01520e6c1cc83a50572345c1bc828d05b63a4c1b2879d04a645ec14a802b00461abc2f586fd111610ba1bcc707066307940b7880907360e94198837914ba118424985ea8a4b35ac1948d4a8927004c20d861888c3004c60485eb275a18621bcc16f0bc642da198c7ad074241ac19883650aea070c088912886cb178c01d433187361eb41d0906b0f5e07940b78399074a297400989750076004c627861915961b24537879d021a324c9be826902410a364fe828d14b5079640483a50662079437e8d7283cb0cc440483a102de07941d280630f3a23dc6db433182de29741d28683051f05bc85b41e5a1421dbc3a88e930f8606860098a5c82df10ac054880907420e6c1d2838103421dbc0f287c720ca1d4483590db1d2604bc3e18c271812004c14790030b660ba45518baf159a2f0c464876d023e13640b7428f857217ac4948d4306fa2a3c533823b28a622620f2c1a1015210ac17483a1074a0ae41c0833103ca08ec8c68837106a202c147886726ee49845b183650aa615e44eb8b6a86cb49843b787930e820ccca3e8b6a83cb02a4198816307020e941cc839b0742202421581a103ca2af45619261157650f44409021119229a416c82d715b2457c1998c4c86630e6c1988ac0866715e41974331815208ec1c0839907360e84404842b0342079417482b9177249841b28b74865f178c30941e583ca0cbc198876f0f362f0c5c783331746004c3b691cd0b26457c3c9886515e61d3c5b38bbe86671b4c11d82b921422dd4055828f0b8a125440687bf10ae22dc23086810df50cc62fa8ada865f17d415c8adb05d208ec8c6883710160a3c174918d106a16ec3b7859f16c642845c4876d023e473438741e58bea0ba415c82db05be0b7433288a1065e2b6c11d918d106e202c14783450b3e48f45b18b9315d20de40f2432f8bea2b6c16d82df05ba228454b86650f360ae414684cd135e20d419790a10cb62bbc5c68b9f1ad22ef2197c65b16e10a2e85087770f5e1ba437184930bf506861cd8331214210ac05483a107320e9415c83810a4a058c0d08acf051645ec06b922115560cec72e428b87360e041d2839907422024054842b0662068415c90a10a4a058c56790590ab60cbc56192b3051615d42b88c031b650a2e1d2828a865f2b0c8508777117a4acc145c1690c09068615c90a10a4a1ddc174823b231a)) (q (ReplayFast.packedGroup 6 0x90416686e720ed15ee48d89c5040625122b8c0ab009a011c3184555809a01242f193c08a8b466402f80610cf508fe32d89c50c3a00e41468967133608fc46e90228a5b1b9c6fd448b81560e3c41344818096011ca4c438b87161a5220fd0ef0bdd01160238049008a38dc0d68e78877315bc74542a3a09e0a2e023828a84931b8c8cc804700be0b4c1cd82488203040440881648297176c2e88bc681b749cc52e40118ef21bac7ef87fd044e1074008857b0a8a12bc03b88950902036c7604011883a3f7c11387790dd61ff4151841f029601dc0088483016625da008c2a3083e052c1dc93d50ef21bac3fe841d1fbe089c03b84b70022465c634875508950ee63758fdf044e0a8c20f814b0f1a0ee40088c6908950ee624086a917d50a8e27182a31a124f52151c52d09c60a8c8ba83448547414427182a322060d12151c7351fbe1baca2e893f084a1b1424586af05460ee22a2c41d1fbe089c3bc86eb0ffa15e482290b50af6465c25780770902120c9238699016625dc8f387270c7914fe212853e887f011c0268ebf234e10fa29fc6c90d5d14e60e18247033e27ac7a3451fa23a43041a48f308a331d34a2a424384860f24373871b0d860b34a7381d504ed140695c887088ff1e74378839b12ba0904164899908fe3a4413b44cf8a92420427194fd21e5128e06c80e5096e1b94036806f13de0fc440a43798de622e2039c06f00e601d41bc44a1843e1be21c6c38d0d2912767468f651cd5125e2ff8df28927036459040b994fa2fd405c447b9c420664741419b924e45640cd446f9c8639840c3818b1b5233dc8ac846e88e7353c669446f969a249a22ed121236e1ddc07f444b8cfe14e489c443b8ae6004a21bd2a91ffd041e0838dbe885f0bac7ed44018d164a4a0f3c14722b204a4177831a8127186430a8529269101463908c82808b3604022818f1ac501160228d7b009635ac0248d4b074e0e8c0068d85055a38bc485404580a2024c69c80491a9601140258525198204dc6b58219194d024e21b8051009601242928d6b0432352c0268d8b003214dc668802f1bda079c20092e3019a00341d28d8102fe024c6ac84c711fd10060178051009601242928d6b0432352c09b85370b921f2a0f3c3ff0806361c2818d9080a301442004045808a079c200cd3905fa36020f3c04500a30bdc0f340458092352c0268d8b0a3e364c28d8d910a2a012c2928d6b043204dc02e80610a6e238c21d8d8d0802011441687dd00a21df4797859709de182c6b68d631a72326428187c5108210ba022c04d1b163634200804b009214944718d4b0a3e364c28d8d911ad6086409b8537008a40246b1860b1272125c250849d126224f46ea892c8877012c02485251a9601346c5851f1b26146c6c885151ad6017403086090b222b2449c84ef0efa014441487db108235b469c85031b0e0ffc1db85af079910de2318d81030635621fdcb4d26f90f3e23993df073617ba006cecd0ae239f400684931b8e35440cb8d0c8783192423d920c80cf01f421e846f17ae019a171c4731159078e3b987931e5622ca07dc2751d523ab4412400d801a385c07d85548313106c4ec40fb82fa395c0c4800d1c2e02d607d9120801b00342c9408b804a0f04759407980ea084c1f983b51979003617180b50116078c6b883cf00f23b4c0068ed70bea4f748f185011db618442318d0d0872085476a90f70a7e167a045c00d1dae078c42f8d71079e01e476980410bea11540458dc723c63b6c231904f02721024686802f08720854a128ed50426102c19841e3a52a02144a68dc71912078a1e7c0791da6003464484ef27ba371c27c8edb0c1610541e78b4d252a4e0c379936b084a112c48243cf89de4f746e384f91db6182c76e800d1dae35c442f8c911daa01e476984ef27ba371c27c8edb082a182c00683bb079e14547c99338879f13bc9ee8dc709f23b6c3058edd1ae206ec0068ed708b617d441587eb107a169c2ee41e3969a22aa03cc079016b371c045c193099e343203cc00d1dae022c1e380410bea05349ee80f5222a13bc0e180b51dba182c9098edb21e6118c0b493e509ca04e480a8d0d1ae2217c10a8ed500f211541fd92790be501e620280350946509442e885b0426210c3e783cf00f2189c0f1825503ee3a8205ad3dd09de003476b808b080a17d44aa8d7110be06ec22d87d0811710c421b845c801b17d4306860f1dba3b6c09c851901163b4c27b84070a8a330c6e38e57016a0cfc0068845086210ec22ed3471a19022e0458dc702fa395c2dd88aa81170b8c22e80e7029a0eec026860f0c1a322488a8c7708822164236808b185a01a22ddc443268d11763068edd0c1e3b6c28c81390bea3b5420185451b8e02d42dd93dd12aa13bc6b8833f0ace1174006944d10d916ee3068edd0bea183c76d8ed5080615146e380b5023a152428c8e570b3628ea05ac1bb036235c472b9295270602d44a645458a3232242dd81bb032615122ead33514924c3a2ddc4f91f59167e47391148b2715c473e457588d643da2a2c5451a1915c60c78ecc8ab713e43e44555a2b2371a2a2cb4d1ae113c681a8bbe85ff03bc8fb82ff21c5133e23184931b8d0b8e1718e56898f059c0b48101222d124e0ca8ecc88c308cc409442f9b0e36342028c6c885710ac6bc8eef08b23bb2215c42b1aea) (ReplayFast.packedGroup 6 0x175c1f4852a8b1b1e4c116858d066201dc1d947878d66269a29cc6ab0a71113e01c844f0d191e068df92e70c311dee2e688b48e9b1d3409847758b6631747c0474da272456490545a189ce0bcc39f4573884a295a293cde9032234aa054c52724c202a2293cf61168a149c595803901532cf40548b3a8a4f2ad42b98527160d15ce5a293d70ede1e742f1853b0ae5149e5978a2301562d1459a876d023e2cec645852681532d149eb8b450ede22743ce80a90e9a2cbc7a985a116551d362fa84550a76413239cc50d13a6142a2d5c545096e02cc16a8f971bf515ce59e85ab166114ee3a885eb09c615cc832865b029215348ad853a8e4f46c44ab47258c6e4122387c3d70dfb06546a146fba02636ba37cc6f3122d0a1e37c819f050d1be637593e08def4204235893686c317b42f7854106c11ba620d940a822f27ac08b468b8cba1b8431f806d0d151b2e3408c948a9f178c2a7401187e2004206ec6a30d360374507412d872e459c164812d169a03ea35dc245287e1fe423192a28b27160c3b886610b2649a2358c773051d14060b7870c851f138c3a890650e722502080cbb309560a3c28086b0801f003c0804539801e14e20f5c00f03d50cc600783308d53003c541469d801e33720d4c00f0351067e007819e8d33003c6ce4667801e199a347c00f12c51a2e0078ae28d07003c78b4681801e31d233fc00f1b2919a60078f1a8afb003c2be4649801e3c12322c00f160118fe007902a86d3003c1b4463d801e19a2318c00f183d189e00786448c2f003c65f434f801e0d3a1e8c00f07a118160078f2c858f003c16345ff801e3d1a2fec00f180112be00784ae8bbf003c4db45dd801e21a22e4c00f112d16ee00787948b27003c624457b801e4d522b8c00f12b1155600785fc894b003c2524545801e3102279c00f12a5120600784f2813f003c04f4473801e30e221fc00f18650ee60078c2e86c7003c985427f801e09fa195c00f18410a8e0078c1c8517003c8054287801e306a131c00f183108e60078c168447003c6094185801e303a03bc00f181101860078ad880bf003c601405d801e2ffa02dc00f17f101360078900805b003c016404b801e01da024c00f1175011e5ca911e808b4254911401b8d5a121200cc5ef0a91003e47d904f00ba016c00781d10515003e151801b0032003c6f6804a801f011c022860b001e0134024805f00c206142f984e3126a327c33d41858032006c0b38185008e011402d805d169625ac4c890e900b6011402e8b4b038a003c4a8898912223d842a24185808e011402d805d001e006c02f80610a2a17cc0c281132326335a0c2c0190036012e0b38dd2808f26ac02285e10bca266c0e2800f02be273c4ee86cf0095011602d804d003201240c28549008a011c6f5822304c5011e02e805b008e01240e882868447088c022804d009206142a4805b003208e46f582630b9a26aa131c9610b52264211cc045009a01240c28549001e10fc11c85d90b8226d211cc9930b8e2672022c04d009206142a48045047217342eb896c847325ac2e88990808b006400d81670089088e2dd8185830a003c02e805b009a006c00c80470092017c0308167124e07140e88deb0472466485589870446098c2aa8cd68473013400c818500b6017402480470036059c49381d11bd6183c11c832b0fe625ec2e889ac865737b402380190036059c026832b1cde39cc82d8d568473013400c818500b6017402480470036059c49381d11bd6183c1dc8a13047239e4195c04d008e057c0be8ddf12d908e6030805d00b6017c0c28049008e249c0e8860f047252c42c1800f0036044c79d867c8473114c2818b6c830b017402d804d0036006402380a1065606140e8860f0906059c1b182390772284c5b685030f7508e600c801b02ce011c02684831bda2db43f9823886c7006400d8167008e01340c2805d00b607443078483038a4664855898704463824131c00f0026098a195c049008e2b5402e805b009a011c0e8860f09062fc44af4287a09e249a131c995122a15c44b94249837237da11fc197065508d6057831a830b011c0248ad482cb1dec4de40958ee634248ad404b9e7a251200ec6e30d5d003e007801d128a011c7ac891b048a1d5c4ee8fcd030a25e44dc88fb22c223747d9804b18c62712025c01b003219546f18167287d0076023800f1eb2246c0258049003a466493f83990af625143bb899b190a23ea00ec9dd008e003c7ac891b11f60e540b289d50eb61b74483804d003a025432a82870f0e26ec4cd87310d762e2c46e8bf71fb2269c4924095928a23ec483805b00323dac48d804b008e01244e2857b01290596483805b00323dac023800f1eb2246c02580490cb6206c4e289dd128a15ec47d809598fa25e48078967012a332c67281ad209e33c2007c00f003600644ad891b046a241c16d816511f6057411f839f2332271444f8944847f012c023804908e508d6007891b0032256c1be823b0036011c0b288fb02ba0d8c41b8803046a259c80789790156354a11ac05b003209547b5804b008e02541318cc7050a33c2007c593120e256c12489dd046a003c32d894511f626cc4e287670b8e3d1211ac00f05a6011c02586e705621a6c40e823509020e0411f8978801f25144ad800f13a916ee02680490b3f3c9c87f8f208b27))) (q (q (ReplayFast.packedGroup 6 0x3c4202bce63009e3c1c00b8f0f080e015c2fa84f701da194202bce6300ae12b471180f1009e3c1c00b8f0f080e14543c4814d031614ac19f4057802e3c3c02784f71e0d005e0278f07024614bc78483b700ae141465085290a6215bc27784ad1c46347c61d830d1d563b8c09b821d0f1212b4711804116ca354478580171a31048e02b856f0f12048c2a18d808247015c0278f070ade048c73187951e1610d42028f110a0a13bc28a84ad1c46328422d83e326123464784807f02d9048e02b8f11095a388c0d8856f0f120534091909f1e15048e2b785f914a9015e0278f070a2a1e242568e2327ba398c091840f08323c24785873f1e2206c402b934282473284189878927ba398c0278f070a2a05342568e230a6214d40b88f111e12183c0d883b71e1613d402bc457107e220c9b2404f8a2a1e242568e2300ae140c0b98e6301e207c42fa860f0c163c2c78881b107ba14d4784845726ca220c442883f0fca213c9a08123076a013ca278431264d0f7602b8ca10a060c4a0f8cca10f12015c2818415029a1c4202bc1f1095a015c2a487891aa234640c08e6327ba1fec26783f114560f6ca3f867283e312b402b854908160eec3c48ca103e2346406f861108860f749ad91b923aa0f7c267802300421b1c04f846483e307c40c08e6283e31e240a684ad00ae152430880e7222a4f742678ff1095207c4340924e80af12b47118f0f027214543c4804108fa3464017874500ae17d43068f0b019e412c14e83a7001a060410d8e6311223aaa02bc74508fa346428a878900ae1c6452a4795958a1e2202bcf0f095a388c3ca87bb1cc606b40d78d8100ae3c0a3ddc02f095a388c09c8789008244545b28f0b10c6033c825800d053a086c1888eaa8f2b1e2438ccb65217d062e3c484ad1c4606b459080d91b01015e3c4818b005e12b4711813900821c641d283a310ee0f3c50c829d00ad062e65083fd0812062c78547458f1213bc9ee8e6308fa19460c08d1888fb3c3c23e86510f2a1d14076c6510a2a12b47118551067e398c07691b08f2b1e240a685f50a5519462568e2319422d346c084631fa111f63c480df029a0ff4204840307aa012c7858f0908fa183432f92c8842f085c3288eb88f131e2450f45758aea3c1a3c4c4631d751cfe650853106251c460b8831282db05b413246cd8516012a0bac40f02ea47ca065c4f91bad031606580c51a3112b68ac84ad1b49188e7f38e62895b12b40ad84e08b23070c879454381b22eea14bc0b5052d14ae84f90be89c345646e944ad816a398a14ecee3043a0a747554297a2b230d4069ca3126d903463be82f70075031665080d301a203147858ecd1b024cd498786c9087a09a4234829725e10ffe02d9470853b3b8c6508219043e3ae4766829d00520ffa236c40f0c1614bc62c444185de01a21ffc71123de0a74177810f06350fd631a88c487ab100c2038f0907763c1a176d2c90a110a2e1a48f3700d1076e1db83ff079906ce20d84ad009500ae01583d48333110c99a418b8c1a0b8a0bac7710ef216520b9c50327b905c62c887730b3104a61dd846d08824d3c32881db20fa1aba05fc23105150246048950f1d01019605f817100ca354467a81971cbd01960b9817514aa04a40c58b4d07120194611418b817e369c0c98cf482e705d40b88a55025206ca0b8c0bf02e2456437d417194aa38f409483cb169a063467a40bf94aa02fc0c5817122b23a340cc817319cd02fe0c5817514aa04a405f81b3828e2fac3a89376817f02fc06c8b210366336c0bd8d0a836705fc685418b831629540948b4d226a3fb41b181471a49062e52a8129169a1bec8ac8d51079505d652a81b300760bb48a88623031605745998b05023e387c0bf817b02ea339c6cd8d511bf9062e52a81291cbe0fd45a68cf50316064471e84931b4d0fd60d9803b05da188c05f41b394aa0fd4270852b036644d47f6814706c6376473581b51a6a05e60bc8ccc82531e7c094452b94aa0fd42958171226a3fb40a3935f224114ae5a6879f148a311a270c3890a5613846528b4d1bb114ae6238b4d1b7113860d88d9b185605e45a68ce687eb456430f8b2101b20e266c1836586ca06d40d88d4486cb35540dd8df085db2f4c01d807322a22b4a032c065186905263a8814920c901969bb80651fda44d40398751017e15040a38c3117d631ac2f740bf9a4a2952032ca55270e00ec03285431a4901968a8807300ca070c2718a55017e1cfc094cba5188d02fe52a82ef22423492039c79d0eee295429582810f124e1c2718073017e04a401d89bd07122e9472f8a9905da06546d342ed9cbe45641768e3d0796062c97f8cf485db218c6a88cb0825301cc93e40bf8eee138c0b489bd007649f2039c39902d229545d28789270e138c29582810eee1e740b780730bce00ec5aa82ed017e44d48da82091ba635446588a991ca6392c1428d52817f00ec0e18a55076605241868fd5061101ce85087770a560a047fe816f02d21e249c384e317a629543ce86cd19de2a640e18b5509c20bbc039910106ca0fd40948025017e249c89a83631d523fe2366c16914aa2e94730910114aa1e545da85d1176e2c643668b368f2b2dec5bc8b0f0d9a2cb23c4c7770f3a0a3c9bb452ba14a2b0a1f4d16700750b1e16382410d923f8c13b809d03de012a148c291023e) (ReplayFast.packedGroup 6 0x3065a2837d154502ee1ed8ff30d8a4a9423940ad97ce1e14030409793d6185c55240558e3a0152045c47511fa0374234407b82a230da03cca21148e2ce2033c9e71485016620e89d880ab0584525405381b205348a8811300420bcc8d480b68063057c0ae83931605005e10c81d305f6144c3fb83408013002400180c51d09000e00480c11942048c6c080c90186031c7858d191d9a000c306801700623fb42384031993a1f041348a10802f1c145f6843d1969000e004812300a602ec78784ad1c46000c6eb80ef026a3c447a1948100b21fac43b85f703c9002605d807b217e01ec05d8f0f01da000c6d2807b0bea002406580171e12103405d8f0f095a388c0018dd701de04d40208ca101ce3dd426486c1086200c428a855921ee0fcc9e684771e0e0ed43708079197a0f34357804b108e054c3ef8ee30212087c17b8c811d9a099c69f403180f617d400b8f091eea039c06580bb1e1e12b471180031bae03bc09a804100aa00c4a5a8ee3043e1c2c76640178012022c6c0807b0bea02ec78784ad1c46000c6eb80ef026a0104201851b12963c440658031002e039c04b8f0700ce10c424490f910820bdc437803b0efa15a2033c0e71fda1322004c0bb1e1e000c6eb84f9011612b405d8f0f1c4603c4784851b08aa36040018dd7015a00242c780e7290201ec2fa80ef026a010401880971e0e081442588490fb621b408480d10ad100c601891a50efa019a078c07b01763c3c23580ec815b01ec05d8f0f0ab20152045c0bb1e1e01ec04580ec812f104c04b408b80f602ec045908302da021494a81691fa6003c863409784260a740a9804a811717d4650841b05c501ee05d8f0f000612b47118ca1012e3d0c28d8f0901e2022c03d80031bae4d74056862281e302ec78784ad1c46146c7848f430a2a102420380f08117025c28a80bb095a3d0c00b8d811e1e388c28d8f090196000c6eb8135008232840948ee305fe3aac04581ad1cc63adc9a3937b129e10c4364826b001a232c7c3821f21ee3c1c65e83b527d1022e0018dd7095a388c09a80970196360428a80bb1e86005c0948ee305fe3aac787851b1e12328452a860d1ba63adc06f934726f6253c364826b001a232c7c38dd121ee3ae4045942d142d04a605d8f0f095a388c04b851b1e12000c0a98eb701be118204bc0bb1e1e12b471180031bae03bc02a809701960cfc0918d810b1e06e40b8412380063284091409780aa02ec78784ad1c46000c6eb8135006201042ad8ee301763c3c2568e230006375c09a829d1e0e025c2b3886d10de1f843ed8cc1066e48ba02ac0bb1e1e12b471180031bae03bc09a80550812101c20183d51e163c1c7848da50d023b8c09481250fd21f8c41787db02e632046b68563068505ce66a8eb6825312b47118ca1065204a475c417187463c0a078c5751e15032e05d8f0f0006032a05dc017017612b40018ca10c1603c4a408123969a3ada078c0bb0c163c443078f0b02aa12b471180031bae32846e98eb701be2d349bd8d8104aa0324648845b1e12103c61f8077042600340588285044e3ae205dc01702aa000c5cd8eb680f72d3405d40678062402401d87dd26ad005e6d28003802e1e240018ac51e15005e033878900063c2c5b28017095a183c7a18a4080cf1e240018f0b009e398c5b284ad12aa5202027c78900063c2c2568e23009e06c40d681af1e223604781860d079d013e2568e2301e21e240018f0b01ce013c5ab878900063c2c0738017029a12b47118f0f00b24c147a18f090c1a10349e6863f1ee9013e0278f0f0f12000c5b78f0a809f1f8c0278d8100f63c1c20384f700ce000c7858789095a388c2fa860d19863c42033c84100063c2c65081811a324c3c99a80670862076c784407b80063c2c0cc8650809f1f9c3c480031e160534027832b1d99013e2568e230faa1e240018f0b01ce053482981891d71000e0018e630f12013c06f8650809f05c46c080031cc612b471181ad009e005c0b98f110b3617e403d87a114aa048c3ba8fc282e7013c3c4860b0006398c0c08d511a3105c6001816d9cc632840c08b4d1a31048e00b8789029a12b47118ca1244e0c4c5c7802902ea38ec7c84057835a1342027c0031cc619440018e63095a388c650804f169a36040d68098809f123485f87891e1e053402781c30a0e044c7838021086a3acc3c4814d022600840508425005213bc2568e23002e32845a68d81042a4fa4784404f802e000c277848d217e3c3c2048e63095a388c6508b4d1b0206b42a8851b1e123f0c81384311fca11549f440038f1244549ee80f50386013c0018b210c16015c68c807f268e4dec265863103d21aea02bc00301ea1e2402791150e5a36040648b210c163c3c20484ad1c4604e42fa93dd09de070c00b814d008200bc21c82151e12409c208804b07e6084c22a942480071e2402793dd09de44540e182f7002e12b4711806f0182039406c80df001a360468c802f0872015c281860b1e0e0fac202877d069a3b8c09b821f0005015e277848d095a388c0208f0f217e04e420482151e12409c1fb83f308aa085ca12404f8f12123400b814d095a3c442fc804f1e86184451e81d101b25202027c78908c6346478880f527ba44542568e230a063c1c20283e31b02036439640178f12013c00b8057222a16449ee40ed8bee)) (q (ReplayFast.packedGroup 6 0x5cc0a689be81a3000c02b804501ca0e9459080d102360b24091816902c103460728045164203440018057074e0e944df818b0592445c7a58f5b02ea08dc0d78199165106be7738e2b1e2a376c6c281bb05fa28020ccc2bf1561062e1d380e5008a2c844df800300ae0e940d38af503322a9c2e38135072a2ac48638ff702ea08dc293417b94ea145c5364173874e0e949549167221e0bac46a806921e21a0c9fb411b8aca2c1a06ecf5f1f29031633280c480af015c0a68045231d02267b68fe080af0e9c1d2808900ae4aa406b80031fc20a54655837305924dec09a40d7816a062a02bc05705920b4c044804501ca0e940e88fed01ae1df4a2e90170dda000c6548bfd0269035e02b82c901ae05cc0b640d780ae0b24400800880af02241d383a51dce00240448057074e0e9406e80d705fa2b7a06ec057023602241d282e9035e03740ff81e881bb037405a817b1cd507a617e82b902f640a4538883705b6362457f41af81120e9c1d280d6823702241d383a50236002479f80d781ae079c06e41738ae22f9a08dc089074e0e94773408981ca0e9c1d2811b011205cc00481af016a448401080fd016e0dc475a8e5d1af60d6c1448ab4835f0e941d3811b011205cc0d741e5a266076e2b887c2835f427470e417399563d8c954902518cd0226004828102360e9c1d2808903ce0c6c39892fd03b638741968eb5053635ec0dc94a481130b2408d8057074e05cc1808ea501124f4c75a8027065a448470e41758ae2097a0b9c2c9074e0e940ba87a102e6277c9548ff727a64dec752825d1a2505d61d38175008a38741968eb5053635ec0dc8a0b21563d8401d411b80ae0e9c1d2832702360b2400482fd02ea06bc4df92a91fee44bc9e9937b13be381c12e8cec835f046c164800900ae0bf41d38175064e06bc9bd819119d9076e1c2838714c506be1d3805700120bf408d8175064e06bc1ad8df8835f288c1d383a51fba0a6c6924175816a46dc0f38ff7214a05ce0b98393070a2b820b9ca03070e282a08dc05702360bf4004411b864a0c9c1d383a5023626fc9548aa9195605d41c78173141505d65568173a35602d4708411b874e0e940b9838315f60e1481289f11ec6046a0b9c3a7074a2ad41c78a0301ae046e0f38fdc80af015c068c04501ca233a044d1e705924ab202bc3a51bb636841d38e30808b03941d383a5039a03440448057023606bc3068173255232ac02280b5001206548308d9902ea37041948d9a82eb0c9c1928d96808b0dcc022905c82e7002402b808901a20e9c1d2817318f6270c8128fb7236e3d8c79f87a902ea288c52d887d149505ce004808900ae05a40e6811b01a20e940b941d3a21234020d7c1cd02e315c40b840f980fe131a06ec0dd1c55015e04481cd01ca0e9c1d281af066216040e9811301f202fc02b87c7204a14240288755113a19ca084cd2517e228ba02bc0e5035e0734409832b017e0e9404481d3222a044c07b837101a2008405b8027041218dc1988581074e015c692891f1e7e28545118a090ece20c202bcdcb021228344f98a291afa387c72f8eff1df23bf402b8efa83a706bc1988581039a039405f850a83971ca447641af811207341d282d7035e445408980f706e205b20d7c2d7011203941d2816d1d6e06669bd808e83170dc4179912082e730340b0416d94e200220b0ce6b02f6376a09acd1d0322376a077c1b51b09022607781cd074e04d404440ad9a3633340dd8ce6811303bc0e680e5074e022416d82dd0c7a0312044c161074a454404483a701de03440e680e502da02b408a8441045201840b8c32b0c2105b6072816d03ce0e2c6af8389016e008408a831b1a0e05c439e8731215a29ea0b8c38b03ce3c540b889f70b5a172c4724171871202dc01081151b7105b60b883171a0e07f40f982e082c30e9404483a701a203bc0e680e50f6a40948b88feb0f6e1cc492786930d420c6c46a811505c200a428f826d28964172044c3a703ce034406b80ef039a0e940b0915102da02240b98c7b013205d6830848b197505ce0f380e502e60262044c60d01ca4bfc05b80890042417408a90331cce341c1704173871a04240ca81970306369c67a8171822a2a84136844082db0e940b091510386183430583a703ce034407781cd01ca2ad40b681150042110417780b704520cc40b981710cd602fc65c845315ee05741c68109032e33d20b9c7c302e334944fa416d9ba605861d380ef039a478418b894f1d6d04d68f089bf02d104a661e8d2482473d5c34a4109871a278a077c3a50ae203bc63788d506620e9c0e18509272a0424087911f05461cd4034805121e6456406880d7039a0394001812309860b6c44e86110be6199c2bf93f71972008c64680b71a4a2522091ca7f27f209bc13681230c1a23a43248c8d1a4a289a091c41b0c210426484831a81e33fbc18d40ef81ca073405f40dd86523af2068c1cd044603bc1d280d105920b4c1d381090012065c2c0914b0386039405f80f121e6142c06e81691f864abc8dc8c728213073411180ef0b0203941d39269017e0142078c0bf0ce631bc02886ed039601a2077c2c9039a088c06882cf074e031406e905c81db446c4f640dd89721b141ec844908a6020c9a240d1859200245388ff701974dec84c40c59382045401393f70881030e54e837d1681) (q (ReplayFast.packedGroup 6 0x37c12281c904320e8c7a5910f1bea4cb210cc155019e037c122821927e62734659932d0d921b1c012802106ea3a8c089890920b9086606781d9845a09fa0e4c155019e037c12281c906ea4cb45cd822d00c107263c887310e5207242c1858b0b1a4fcc364905c83932f84067c275045a49c406793f103f10566036880e819f072414c81c9069a0bac0e1879f019e08d43c940cfa87e459c94a81c9271a4f740a6915904ea09741a681ef05ee08ec12294951fc63aa493882550ee2033c7f68676819f4194277877d0bea073c198858304c2359c42c815908360ff47c081d908563bb47778ee91c363444779851b019d07660ec856d1c663b0c6c78ed9026e010a0ecc21f04323aba0e4c1d904ce26fc13a81ef048a072439883751fc649c41d993dd1fa628ac19885811c9a0142137caf316360cec5e2426784ea08b49f8880e8393099c0e4426ba22a0eca133c245292a3aa4938827522ce1d4c339425da2ce479a0c8c0091a2606446e741c984ea49c47548245292a0c840e4867283b309d4938824503b20dbc1ba889107464db211dcea9073208ea129ccc91a85069667183471a5a06941eb423ba916445a086cf7b219203dc1b840f389be247200ec79d0039017e08582db000603cc0a8841d00bd042e16d82dd0016000c11d80630c321c2425e93d10e0a10fc129810d02160972129c00326d9043616e8003001608ec0318619087e1c1425e82db27a21c24129810d04bb4df43fa898c84a7000c005823b00c6186416d84bd27a24b849be423b8006184c747823b270e0b4c16d82df01e60f4427182530c6e2bd452a90810a92152c6a190f307761cac8f880bc84a7000c309823b1d1e4e1c1e884e305b60b7416f8481285e287a11dc16f1fd5066e4be846f179a066a11bc23716e616d45b442378b7a16dc5d0421d903e205c531421381ea132c161414f829e142c477856f1ba6182c307821d04264e2a10ed3471d6d084e33a942d07c1053e2858155226a3fb484f857b058103962ef8619098a130c02440398bbe03941298583026600e430c84c5098619941a787510e72053c5d5862713ca0142072c25324d2160c9058671042610fc0a680e50765084e12985df04250396129858324d2482c385821301ca05342a242178bbe0a341aa8353087e4d2430c42138b061862102c0a7088e1dfa0cfc3db0d8a3fcc228841b242102763bb927e8137070c80886c90386441c04d8247033e043c33f409b8d92441c13b827b03de026c04e804d0901080626c898483fb07340e7863c83d31b0c40e8f190be5079632783152191057658f861914a904fe306803a817b02f43728a0e820f002c14c40a99036196c7b08cfb070204fc2ef810703ca057437a80a882bb07a40ae85af163907a62d78ac282bb05742d48bc083cb04fc2ef8a550b5e041e40d86f5015204fc2ef8cfb07461dbc371800b03ca041a0aec2e904760802083c1fd020e07a432d815c84031b641018c63113e1c5445181ad0d0905760ae889f16b507f609f85df040240b45854107942a07a4513813f0bbe33ec1d1876f0dc63d8400586c10e1a196c33894ad01ce18145dd8b2120d6456c51b8a5b1412080c1bd810683d33d841008ab883cb1b0438686710c0a41ac9bb413f90361bd4054881b001604fc14c83b314e20d5400581e4827f0814100876f1ffa16cc67d83810cca3d840f481fd068a0ccc10991cd042e2d645868b4f0c361d2409f421789e216942108c9b0c361ae45898abd0d121a42109cb530b4a2e220fec201042628aa0f4c2050402206c3328f6115822efc58d84cd106a07f410b8ba303d230920fec61b068a2e3c1998749174647340fe42178ede3ff409985e70bc614ea102c205040236dc109c2010b061a7430c420584022bda0f2cf1903ca038c2aa420180161b8c360870d098219bc024876f0ce21814835803926ed002e13e800a83fb1e6c71f40cf819e302a0f8c3a11a6d07a61c7876883cb0d3454f412982de04a20f1c79d08b9077e0aa8b3e83b71dac10041af856e33fa0d4c06d0a6506663cf85a083170eac00183ac82f7221c17c41758cca442a0b9c57d212105863cb87cc82b34ad478e414786da0da2094c79d1879049e010853c821315ac64e410186523942062c5251af5015e3018a5480170b7c16e800b00ba015c16d810102a203148df410185b6000c07940d18cca270202ec5870b12012a005c00305be0b7402e800b07a10176030832e80af0b7c02b400b85be002c02bc66f0091002e00183ad05be0b742be85450cb60b4ca56866f0e0e1c2c381825f0ee6419433282db0352497c14681330006015c2fd90671166078c09388a71ea2283c00586ad090e109c57a8a728017002c0ef805d20f5015e16f87070a8a1c0c0998057117e263416f82dd0afa15149ca80571152534438381330e060b4c507870b04be0a341ba86ad06c1015e16e82df0afa04cc2a2865b0cde419433281a9051a000c2a08159058a04041a240458d821122001c0d1008a0e9c1d28003226207940b0803a800705a40688045074a03940e881470f3a015c001872102522852001c05700060e9406891ab008a0e9c07281d1028e2c840b9817b05b63fb481281db00761edc93e9331054237fc1fc810882e70e9406891ab204a000c02b83a7062e0c6c398811b113a07cc95a4161874e) (ReplayFast.packedGroup 6 0x13646de88211fae100441941fb84da14720dec35d17c906ae0d58f991d3106ae0de81ab1c09075605a92010c2506ce20d80e70095067e06f8eb682cb0ba41c284d929521dec26c9450828b18bc1c482491aad034e8ac80d28217055c3c88700820f1b9c0ea40938d3e5322036c19f03663fca015c019005601b402f8c95028a024c1a5873a812700ac00c809280db00ac00c806d0127186458f938680db0064015861900da0bac02b8093020e170c1e84107803200ac30c8107038619e420b810a812700ac175801900be32541ba8ec10d7e18f43868e9f17b64314075807f01260c6c18f81ed0c7601345cc8c2881270bac00c805f192a34ba036c01900be32541cc8fa280af01d40368175124100ae083801900be0bac0e1841d012600ac0a884ff02ea01b402b8f712219015e175801900be00ac64a837501ea4054175801900be00ac64a83752402015c1758019192a0dd43cf80af038614a40b241758096129430341658be63f4c91290f480af185402b846304a500ae049805f083a041c17580191d82070c3cf831b1242055c025802b056a14a4132821911be109c74c9037001100ae00c861505d6006402f89210056024c2b7841d063e0f04a05817527e207ea015d1671a66006402f8c950eae024c2b782eb1242107418d8157020e1854015872f0be61b9432989ee80570bac490831f03860594288868b09e600ac8f84093883a041c175801903861e7c105831b02ae024c9ea420b82a24f540a885950a5218520c2c2b70eb1042e58f83d121e64e1a04ec34b0692012a00cc01903163b2c1a585548033042c00c809d041606141d183d0830b042c00c809d041626fc56283d08217006404e80e904160bac261868f0c2601a4116833081d31a942f6409d80320bac1cc929103162354765834b0d1e012c25885ea8033027410580e905d60dd400c80e7098a12dc085908b030a17bc2674185a70e17bc747401982160bac07483752116082c00c8349051626fc5b293dd213e12cc267401982160bac07483752116082c21f804b081a12c400c40e982160bac3568251048a093c11c818501d208bc341804b03ee0f14034831f005a0e8407a9150830b0bac08582770836061407383a30c0e012a0c2c2eb02160614145843e830b0bac08581c3030a106c3bc822b00da09ea115c24505d61a6c127841b03860944115820b0c0a0ecc988827d063e23c42ee8e0084fb0c4463290d084f70bac08586cc84ef042c13b843f213e0eba13bc10b00da47ec0e8868f0315042e105834b137e053408583b2828b0bac1ba90d7028a26fa04fc79f013e099e128802c845708ac1a889bf029a041a115c54501ce041a105c41905d6082c18d8157063e08ac02580e71b49082e0a8820b0c0a10fc515420b85d6082c145422f845e230a130cb4d1a09097606f8c78847716ec88e423587f634120cec19d09390896301861514a908662718b9c811f054c04741e58466113a0eac24d17ea0aa4159417d830205f466f416d86ca06f40df81b71a7504ee20494250b62412a07ccaf1140e17342e88aeb21422b9206bceb1011227ca051c6931ea9023e1d1808f014602c607c937a81474264047c0b101be1a042dd808f00fa4cd46038eb2811f02c406f85bb02761a041b183a3000605b404780d7275e50b48dc408f80060e8c05182ad0162037c04782190011028e05880df02760d8c00180a306ae1984958416d816204ec1b183a3000631c40b6832103aa196410882b30d3e07946e9416d8162037c1d1808f000605b400482ad043330346d18f3e82db0e8c05880df0b761a0409d836302da4fbc33586a11c5207e20b6c13b06ad03ee15693c9055d035e9f79086816302c41d18003021a0024538827501f6479c79f816d01b23ac2058c16d01b204ec1ab80b10746000c00482191e96035c69281a6843329c479f82751d52479c9f78c0d050505b609d835701620e8c001804b04320894004816d1d523d2c9f78c0d1b710896864866b250908660018275001205b61d1816c827704ec0048225045601b41d190990fea000c9bd932d169a0914120823482770d4c112806d0746000c10c808f02764bfc00482359d623cfa10cc35729c60e8c481800902db29c40d380d71a8e349209dc3a3000608ac11282cb1f3a05b2058c13b0746000c0b4824b046a0d5c10c80b1055908d60368c5a8433000c1d180fb01b2086409d941f049605b209dc003074603ec09d421986ae000c1d180fb016205b207dc24104f61a5c07d413b9fee05b2081c2091f5222e2058c00307464aa4104820d04962ec406c86610095001606782450392001405880df265a040c954910f03164afc33580488207033c12281c9000a02c41d18463272a0c6406782450392001405880df265a08b41b584631e824fc40fc866b06624dda058c37306ea0e8c12f4005848a00141ba8731287e1e7c39480439a1e374a002c0cf01be0914996822d019e037c122932d04324d1c218879f169a02d40e4825503160e5c8f38463137e08d4013810303f2143c24f9387039a0cc423983fd07b200fc004800d195e377412e80c7008608ec002845b0162509409d8dc280873bdc7628621008509766c38d7b1b22031469c84fb05fa2b5a11dc03f018e06ec6d08ef11aca4b0a11ad1b1019d08660a983a30456443c1ab41c9819e))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc4d48075073a09940438b4710d62cba043c1631cd639dc1c28557164d01d66e68b8e80df02c4378902518f601bc03a808717f504f605886f127de4094386910d044e0b2a095c223076102c64e18c7b0162227409e8215025643148da8f8a827b02c406dc6e300be0762058c0b1204a270c63d80db159a2e0c5ee8baf027a2c9206dc0b114b9035e0b1822e8163270c00980d701b6184c058937c81b7270c009819d204a00248d580ed039e07340c5808f0476457c33940d7a24a31ec4e1801301920674001816901ae023c88780da81af000c4e18bcf204a4f9410880d68163270c00982210c3202c44e18013044218640ce800301b6374c012818b0132026c04742218c1a4494306818f8012060c0c78e44833b270c0098c7b019240940d6819d1fd208543d986a304424aa400182111d622ac40448fa3011d08864e1801318f603240b481ac842b270c0d681af02d1036e06d800c8427435c87d90d483bf077c5d7420580563dfa0f7c399035d077e5928a5d159a2e0c09e8bdc83b31a347e1419d8fb206720d7c1af0e623c7c1b791db01ea04ea0d7c73106e106b60ce91b71a4904ee004813b02cf4dec75b413d84061b6414840f9969a02149b6810f02cd028e6958f250872096c546407d8a42004c9eb807c80c30184037814d0146073c2cb40a380c2028c2c1850301ce037c16040a380c2073c7a740979cf238dc0d68d9280fb08dc5db85bf174d0186590814d0006077c30780610316023c188809d082a1e9c07c40618c1e000c0ef83a3012e01f4281807b00e2018204bc14d0746000c0ef860f012e03e402580710a06114c0ec814d0006077c30783a3012e03e402580710a06114c7b58429089250b4312860b249e06bc3d8839f027a028a038d22725ce01c422040f98b022a845424097829a025c20e804a812f053400181df0d92183c03a8097058e3e7497382210a0650b4a73409780061b2430581c904260e8c307839f0f3a004c880821520aa198c03c809725ce44dc2c18e6101f2396204bc6c90386441c0f78275249e025a0efc1df268e009451541df829a2eec82e85810096140c5b7822d04ea323449d8a8c8283023c1a4815681430d340c5407d980e114c03e936e806b02fc7dc82ac804b00940ef905c804b4cd49578025040a10b43098d05044a054407192f2804b17d495793350012063c0c18e451bf246e406f814d10c2182c21680a1000639d473b84ef004a0084123800d01aa044c7e1924b1a4a0e8c72e821f24b631bc7368069006a21640a08e70840b077c957933500123f0c0c18e791bf206ec6ac41df8ade0004102861301ce4f448ea81df014200940108113038643cc20992cb009608c4925427fa2b205f213ec057102509ee02789c281f3315c07c427798a211ba139c5831dea0c62133c19b04a6118c38740ada55208241338f011d9e380c056825b14f1099e13382731c4238547078e1b04b60c9453c4273837235bc6bc8d7f04b60c9c53c426799d606e4667425587de327a10ac6e30a01055e20e8157009508160008610832b2d141748b2483271b5c23d8e6082b705346a8918f2929013e2f190a12202013c3bb81cd1b8a1842027c56f0c1e1ddc3ce8399009e0a9209ec15500b1049664a80811f5d03268518e2480ff4f149c18618801f108c17a87ed0fe23f5c470859d0e2e53b2000c5e10bea000409291250c1a182c14b912500124e0c0b485a90b4e065c0ca800f212e33446768d271a524f7488a814d042a138c2e192130c96348a007cfd327ca05a43fa851500fe4dec231800f222e379c6f28da11a720e8c09e8409042a03246e785671bc221cc4ed91f70c7236ea092c001224a049400081690bc244549c1808f0006073c00680091d6e062c03f9095072e06546598ac123ce370a09dcc53147d049600081690bc22dd42f18bc7024a056c8bb9167178a0024560875b031e451a092ca4b0bc617842d98a63145e09dc52f913b11ba224c2d38a371f86099c2b790bd1116186452c8a5d091a1acc18140018bc600045318001013215bc7e190bd0bc216cc092937d11161864a66844321e61d043a88a5f145e296452e875b22761acc1df41258002099a027c781244e070c4f5400189c2178428a8001006740140be8183009d00062fa871b0a6e3494682860d0c16037c7e783a3032639dc62a8e5d1bf2356420481431ba60534001800d043e04ec01a8033000239b472483bd04aa159c43687e1024a0ca47288fa704e6081212ac5a7134904ee06484090276412c05584ef258609545504193830600220bec17d1b56064c67c4277813225043b9826722ee49a41478f7b18bd099e2f08a2f0bc6298c30585b30006099c52e827722ee1dcc0479267013109de5258a5f2002003446e88db112622242d38a370eb623e447a85150bea1ad451390bd14b21acca8690cd0606050c10f906884cf07340e780030bc6298c2f08a2f0c1616cc1468a5f0132099c50481c3225243cc7e18417001205d404d82eb01d9099e3a386db10fe1e0a11cc66b047109965ef8b231685022e04582aa849f22bc133837684930e7c0c541658f3205920b8c6150c223b040aa8170820f33cc851810726b1052e124814b16ea35345c342499496173c53142398cda0cc2117c89910764a4a115c6130433000c002420b85ca1d1c3cc8761023e) (ReplayFast.packedGroup 6 0x3f041ab85c3001240943bc84e301260c2c837893b04ea04d453c80b90eb9024e6548093024504f6119815702aa1e4420e810b0ae20e8c251939f1d824a641b186cb01b21ffc0068009292a0d5c7d184a71532046c6338f131a3a096c548848f14ed03ee0e6910481cb036c53140cd869a023a059c6ad297d01de1bd8a0880933b047f981e4807b062c04783ae8017002c85b40158c160722005c00b0b060262005c00b00920e040c5400b802a01241c0807701b6298c50a83870722288c4fe879f049600f45a8800b0d82391c7068af6807b012406d8a63142a0e1c51181a9072227f400a838100ee02cc863824b06aa0d4c8b187730e7a0bc42a684111026433c11188c7059603ec01e80d91f760684a37400b80163fea059d2a92561005685b80490702062c024807714b60d341a9835501ca282452e808f142a290406d8a630f2e186430984af0b6628bc00a871f146d012650a80490cde29743358a590d66036c531807714b61d8c30e8797019a078409e8a370e9202cc584888d14122fdca52916305d25034520413d819a078450a80490cde29743358a590d66036c531807714b61d8c3cb90d91482292c40b84d9111e237446d8bf71f661ef43158c6314121c4c1b394a4819b2854024866b14b2036c531807714b61d8c30e8797027a28dc86c8a41019a2824172874b1496205c26c90e1111d04f60598a09019b0d34927915a816701243358a590e92285406d8a6300ee296c0668a23027a097c0598a4109aa05840bd413d85ca0bdc19a808f131640744f6916513f9033650a82e501b6298c03b8a5b0ec618741bd80cd01660cd41828a4a819b0b9406d8a63027a2902024ca1501b6298c03b8a5b009202cc52081ab111e23747d98c63019a2824a5282e9027b0d9c52540cd80ee296c02480b31482036c53187630daa4e540d5888f11ba3ecc32083e707ca23445178c6303b6224c46d879711ea23e41728519146e1d4452584d912662964332866d14ba04f40b58a550b3e3bdc8db83390bf61234176835f0dfe34ac35b80cd258504f652580db0bda067409e41ab81b60872059c0db14c601dc52d86d50ec6458c8328a09146e0b947e380db14c61d8c30e81ab11b5012606d8a6300ee296c3b1861d066a0d341aa804914120b9480e89fd0166070446d8823118206ba0e0c0db14c601dc52d86d50ec63f243d58a5d01ca41d2059c22301b6298c03b8a5b0daa1d8c52080b315ba3f242f48a5d0dca16aa059c0db14c61b5446e88d91f663cd44689419145e07fc05986f906f227b492a8a228353285406d8a6307020e44109824b13f905ee86389fc80ef45a4504877101b6298c3cb865b0cc2195c52e8a590c361acc3a5817b142a1d9c17281a91f92237446d8bf7112624cc7ec862b09a627b40f0807724ce06be51b81ab943a292a03bc79f14ba036c531835500921e2c03b82f305e24ebc13a85fd01be038c513861924ae29520d4c17b142a198406d8a6307020e444fe86ed03520d5402482231f8a03641d741a982f6285406d8a63072217244fe419d8662066e254861882f745a45048a2305ce195c52c874b0cb6297435980db14c61e5c50a8767070e3f2446e88db17ee24cc31484d3078e05ec51b84d7149505ee3a8850882d70cc430940dba16e05ec7d9816b13fa041c5118a1501b6498c9329101145e29042d98a4b0846015411740db942a036c52e816b13fa1b4c52d94350ed6190a0bdc16b13fa20dc8598a55020e288c02a8899142905ae85b839b0045036e06d90b6827b16a451340159f861bd40b58a5f148228bc53185e92276237446c8fd711b622244498bf7027a070c17b84310eca1e5c47a88f90da213bc00a8a5928ba186c35987431286470ca8890cd0606157c2ae84d30e6a1cbc27284a1093225a43e5902f188a17cc9f483231c59005679d8a4b13da323c00a94a482d7298c52090b702d628ba09ed0b714c629042f48a2f027a05ae2c9830714b504f6504843114821d943cb88f909de297c3a3913b11ba236c5fb8fb3112622244688a5b025629643598943238605ec181892f0c56101c2af84db0932086c65e412b94121d1c3aa8f390d8a0f6c95281eb067a19640eb89ed28260f4c39a872f14c2005410389fc820f0e6401140f983561e3a027c0230bc615bc027861281a70fd438640bf80be0b8205cc393094d02c638d9335169a12ac65b409181ca160c10b408790721fbc41a886713ae180404340898336034c1334087823e17040e0407f9d9202449dc8d1480eb000401d406f8386112a01ac7470ec24f9c19e8a58804700d405890a9204a31ec3ce82d300de3c3409e860d020e4d640b582cb00464ac201ac075016242a401a860b0b021614095822300fe06a45fd407f816242a401a860b00ea31ec3ce871b151603e49be4035816200d459292fd0e421e744e180750e9a1cbc37893ef204a142479884172196089c044403581624bf439090a9138631ec81280750f3a1d3439786f127de004c2848035042a01fc7c580d9292241e41268a870d5d00d64e18a411496409452d8c7b145e02c437893ef00ea4bf485489c30026482c39787210a1231ec81285b30f3a108c043814d092219cc01a8fb9017e18cc05c407580ea0262043c01314be1864246845e80eb02c497e81af21521bc49f79025138631ec10a88530026)) (q (ReplayFast.packedGroup 6 0x1f5a107c89b001d074e0e9800e84171bd472042079d82003a101c6f513fd08067e6800e83ff46b400740b98172003a0fdd409001d07bea53800e83db1bd462741eb8dea500a0f2c5df001d078616a800e83bf1bd424841db84b2003a0eccf79001d075e5f6800e83931bd49b841c78792003a0e0c68d001d06fe57c800e837b126c00741b9a9c2003a0d7d49f001d06ae4c1800e8353195400741a7a8fe003a0d0cbd7001d0676a05800e83372ecc00741998dea47920cad299001d064e37a905e82f73a7c00741739162003a0b8cf53001d04ce099800e82df3ff4007416b9f36003a0b3c6f50cf5058632f800e82bf1974007415d8dce003a0abc6e5001d0526371800e82831b84007413d8d86003a096c6c1001d04a635f800e823b0b340074119897a003a087c4b7001d041e258800e820b1bd433e40ff8dea19ca07bc4c5001d03ce386800e81db03b456085d313f903b60368ad0808f1e7c01d81c3008d038624b89fa80db01b407681ef0732038408381ef07321ed42f580ed83de0e64354810700761ed2071c3a300261e4a00bc257002d038684d949a81af1e7c09640c39722039205fc4e904a902ee119815681731b045ea4057882e015c8b6409587da194a043c0c307650206395879280db0e6404a405d9e7207b41ed86c50eaa325c1ff844d05de139c07f8104809b3ce40f6822d07b61b1403689230a161cd4273804d083a016c7f9845101c6020402e804b1caa16147c38dfe80db3ce40f6822d0eaa043c088805b017601b2007c00f09b9013e02b81b2801f021c0008087001e15e48b18aff0ee602fc5e1861314ba073c0e68433011e1c940b9908b02be08b458a400f964a02fc5e1808717c6013c5f281bd001e178452e83930172184c1158003039e0734551815f01ae038473c8c57016a2bfc2a491c504f9038672d80b526f6152442c8a4c81af073c00183a3011e3b3c0a08f0104b6346a05cc0870ade02e2007c087170602e42b7804f17ca2c9452e8393017e2f0c0af80010c260714267811d001d013e043804f0a9e214a05fca5d1786021c2e885d317ca42845c14087964a297405f8be5010e07bc8978399204a1ecc37781de810f035c5e88b45010e03845f140bf978604f45e180bf159a0e4c5d785d902be2fbc5a29167072e2bfc1058be3270207140e38bd10c8a16a45ae40bf87262f0c5d784d90bb21db40af8f4917061e8436e80bf1e7a154c26e85a9038a066c5ae40e1964a0ba452e8baf17860e142e084d91946058c42a40d794ba2c945d780230702035c6989263168a2f745e185cd0402080c1cd8acc81af2e0c5d78b2514ba2f0c2eb802308460e6c1cc8acd01ae2d12043cbaf012a29745a28b25070a06545e88bc302c6021c1cd90291599030e03b818a818326fc1cf40bf97ca2ebc36e84d90c5901de004800302ce30d49be814901da02fc60a80f31a0a046413487b900ed02fe076800302ce4df461a800902de030c05f82c901820e7a03bc07714450306001816726fa002461a80ed018602fc134827105920b5c0a4805f02c205bc1c082b90f3e48a4a1f837522b21ca439880f71a0a304452f8b5f0d4e490c52c90e51e720a1c630815c817f038402f816f07020ae488480a71e7203041cb8375017e0bac31240ed8006059c9be8149186a017c004826d02523fdc3e980ec8187000c0b3937d029230d41d09065255e341400540c1894e03044009243018503ce1d080690e6e05bc55b80f282cf000c6d280090006118c51f41618742000c73f4149853e4bfa094c22903f503ce09480f30b4e3732094c96512de11041d09150812b02543b78023293502563d080e5012a05243b78161075e04a45b04161811e062a0a4d1710f3a05240119376829f49dc3434141a12a3e8a008c5b9084e0044a514103a96a062a056cb4d03260c245a6819712aa060c67c4093a7fe02da03ccaa70b8e069a038c0d92242008405b40618a0a347a009c01500e217ac056801507d646f43a88071227205540e880df01b244d484f80610006024c2f681690152004c7b0904700f22c94081831d226e40fa081c103226e03049fc831b07720bbc9b989d12171040e6f783291c9502b6038801507d6384c2f64071802a0fac8de875102aa074406f909f00c201c493a80ad0b72040c3b886eb0332382c5b6410382aa427c0e880d909060fac8de875100c20f0a056c0ad002a42da056c015237a018405684fd029d02b60308155002a427c0e880d901be0fac8de807124ea148489a800301262db4515879f22724f9408189bf2412248c91182b103f209e451a836b015901c60b4807080fb3c546c981b91c6d01c600a83eb02aa074406f913500c2024c0a08071220202a485590032272083c03c8b2500fa393c72d83291bed050600980718b722db200ac01500e215bc03082a480e3182c307800302aa01c42ef8171083a07f42ca8e0920663d4c022871b19764ae45f84071802a182c038806102d202e4009821d1cd101c600a860f0aee0cc40b4905d00e2374a09ac1bf1ab101c60498070817304f45e14015826a15dc198856f0c1e024c00a807120b900560018015017104f62d38b96826b000c00a80610171042e81f8b6d154e069c2ec8a948173059c6e940938126073c0a04093979608cc0ab80d9083a05541b187910b32042c2b883a3027a) (ReplayFast.packedGroup 6 0x21642a340318f3e1e7400580a9194a31440188a6a81533574005406f8016350400f8613001602a4493806f001e007c30a80ad22720a9c2bc80210086417425f8f6b151502b62b79138815302b48ac80a8815b2d349b6401f89c2007a02ec3a303cd007e054801f001e4ddc02e909f16de04440a980f080bb02a47f6913526ee002c05e805d092602fc3fd809f015902fe0058167012e440400840ad8b72025a02ed377003e003c05491351fda02b41d180cf06360c5c39880bf00262eec3fd820300ba28aa05fcbe7017d033e2bd8d5117ce0c6c18b80bf8332072a05ec0a9015a000c10a8207003e02f40968a2a817b06bc00e839e815b02a400580890316016e06c94b4803f002c00f80ad017a4ddc3fd8043226a3fb41d19229017e2dbc5dd857b019e13ac4df8a2b1ffe016c0828194819f3bac16040bf815a02f403b93770ff6138ca6391c506ea02fc0a68b21213e077c10a40bf89c6423c0a340bda6ee002c090808901b2124c5dd84eb211e471412740ad8f3e002c05e80ad124d02f603685b90016025c2498e688153007c005409f81523994036800e811305b40a24037801616e42f680371f9501567e993f1013e109a021c79f017a010c2d98077019e2d340058089048a021c02a810f124d015602a8089010e538c05e80430b66002c1cb90d710f502f604480430b6601547a5800b01ae0a4c86e89468113010c2d98218810b02d487d912080870154021824501ae01dc16c8f5b017d010e02a800b0f3e010c01d80848087002c3cf8043010b00140678b4d0111010e0368001008609342f94043808601b402a8245010a02de7bd826a810b00046d28eb7027e037c9a3932d0d92066480685f2808702140008055048a1e7c1ba87290e62530c00580431a09021602a82450f3e2d347568085245202f2042c0d7010a4fc402a879f169a056405b40bf807a062c001800b04262d8204ed36d0c6e094a02ad167287e09147d1807700da1af402a89bf139a021c08380f508c62d9494a8be904023aa407981c9090901561228fa307464494a1f4037923228e2014c00f00be04f47f69135025e00a48738037062e0c6c0f9873704b201540844029825e003c02f813d220e44d41048fed03fe05cc75486ab048e07cc6a4814101ce30c45b7809d006e17fc18d8029230a1cc40a5816f0cf20a1c05f85ea82970e7c09182831501050602f8ea903f504be02f814d02b6427c35181fa825704f402f81bf010e08cc11482170c31048630f800a821f47fc86a4107800a021a06dcaab06fe29a205ecea904ea1b7c969408b827a022c112819d02ae4312007c169001d02c60c68177034502063918080811f2d340be403781520922007c00914e2036c09e8037011e003c058803b0152062c099839f044a071c0ae8241024102c609e805f039a05ac0d5805582920922007c03701b629c400580bd0f52003c0e681ab1e7e46d4055800b00aa04ac2e88d56801f02f401b8a7101b604f402f8cef226a041c0e3824104763e74058800f03f206a49d54107801602f43d48cef0b8a00dc79f91b5015601546ab40bd94e2036c126812e806f29c406d813d00160504126814b0f3a0764054847f020e043c0318087046602f401b8926829729c406d8141049a33bc09e805f0016247c2e3814b0076021c0bd835504c9052e10d800a8283036c00587a90282247c2ed814b0437015413b414b81b603cc0a0c0a9010e233461a40f38bde00042f940db801603cc9be8c3518be036a07fc76f01fd03ce079812f99de168c09540ff8876499a079ca7100160734079879d04f6008c1cd812f00aa37e40a092610dde498c2f28e790376356407f86c71a91050679f800b0f5246d44d040f381e6247c0058055136204ae579837b1675044e9738fa10a1103ce047860d000207340e78015000600346e986370226009c0108183032e37e472e8e7719f204e401285f301e6109475940f39f724ef47288e490652005a072c18318a9036e5a686371a09030e15d837d156902661a6938d085e4fc404393dd287e231201ac21b0bdd002e01a800b018500d601a80db141200641ac94a5142a3efc513809911ba3ecc096805f18c6296c0a080f281b728547df8a27006a026446d888900164c7452f4099825a03943b387a513fa15cc51787a3149500d67df8a270f3e285406d80e50016297c04c8269141200d494387a520020e044fe814b17b210dc4f6924914b100d6504833b0e8e03943b388dd11b6224c444946927ce00d452d8a5909c604aa134cfbf144e02640058a5f06b2039450a876705d65294026839129121e1c52c426780be055c0e0400fa9f6003a02bc6f500ad013637a804c81f703ec00740498092003a058c0b1001d034e069800e808b01140074205840a003a0adc15b001d09962a2800e824b0494007425993c2003a12bc6cb001d00e601c800e8123024400740198032003a04fc09f001d007600e800e84ab18f4007402b8056003a074c0e9001d0936a8c800e817b02f400740a98152003a0f4c1e9001d07f60fe800e81a3034400742438dd2003a11dc243001d08de4e3800e846343d4007422f96fe003a115c52d001d08a6347800e80bf017c00742259886003a035c06b001d088ea68800e843b1bd4a2e406380c6003a10dc467001d085e76f800e842b325400742118dea))) (q (q (ReplayFast.packedGroup 6 0x1dc0368017226a3fb49f280b723c2427c07a81f7002e4f947e9802d011a3fcc021800d0012028c008812900a90046006804d014600440b3401380360e5c1d1806d0182001c0028043002e44d49f281f4800f0014021800726f602d400d83a3072e01b40098009019626fc4e68b65029a479c00c91351fda00da00cc015039e000442c819908a6323411f8b5280270014003801b0746004c4e6807d0075004e00d8007000a010c03b8013007600649f2806b01a5004e002804303fa4fc44624007800a010c00d807700da48a400380470c1a03cc009815701a5004e0238001039e001c00280430036071403b839700da00340048dd300260c3c0cb818306ea442467c404780360e5c00391e7000a0e8c03b806d007644d47f682eb137e0dd40a6909f042a00de20f8166800f006c00283a3139a01d400d83a3139a001402181c500ee0e5c0368007001a0024009caa7152a036c36781830576011a003c01300360e8c4e680770f3e001c10a83750e521cc439e80371a1e143201bc01b00ee01b4079817120b9001e00d83a3139a04fc002c005002e00dc03685ed015e006c1d1806d006e17b48328773000a1e7c00381550f1a045c6e9400780da00dc2f687730bde001400d83a300ee0e5c12f879306ea1a6c003821502f6233c37b40078f3e17b43b9825f272a001c91490ed083e064c0f581d0806f006c002922907460e5c03681cd002a073c11c939504be005c07983750cd21834000824512fe23147d5842f0226374a002c037000a073c0e6801b002a19a40f2823906d6014c217915b0132015c0284053a22a021409d4005806e006c11c8077000a4f94462842f0195011e79e8a78806f006c03b8047085e44541b68036808f3fb489a93f100360e8c03b839700da011c06081f903ea1d3c002880f0af63a1c3c9404780360dac1d1911527ba05340ed80af00264e548b48057242500de0cf932d1d6d006e00d80d7006e0eba01ed2ff26d900de00d803d00a601b402f92a9008e459c7d1910f276e09440778699006d011e02f805300de011c030911705e6062c7bd872680c307b49dc9018808f014c037916500fd006e01e80530036000c0c590d703e203e41f493b680370ebc00d803d017e062a00dc06100a600f41d780b500da039c06c807103be011c01d86470ef219347d1801b0be1018601e8103075d00f6032806100a6000401e8003276e02b203fd3b9222500f603f910f007901fe029806f00fe4de400481971a3901fe0e783ae80cb014c03780cf0572000c16482d126f2543c03f406180c20324029406180a601bc3cf8061169a255481840618176014e03780611a4a01943cf8b4d00a602c467e40658f3e023a030c06101d2456403791b70df501868a8806f00da1e7c00b8065007603cc2f6877301e21bec9bb915900c2272c07040f1802e00ec3b98d3d214d03be86b908b03da0ea206bc0cd031501be00580d700da01ba074c001002d035e06b82c90006459c1c0818b1fee0e049dc810d26d9035e1c080cfa2ce00f2064c1d501f101be0378ad1071e2ca2024c05f0092021a05fc05f04ae0e8ca5a8fa329c502f61a68086817702d403840af8f3e1dcc0e182eb137a2d5413181852719025e35893768093186420e93490176012462540938126183404b8da500ee0a6405b40938c1a36943068009147e024c51940978c1a369430693c5012d02b63ec800a81534db404bc00b22b22d82049c4bf143e132c044c04326f10216007836b27ca1e7c0218085011201dc0078275045a203a044c00114664d1c231827309da28d430c4085801e01b4079836d27ca1e7c29f914d00ee4ef49d7407d80ee0084079800f0f3e0db40cd800101d23f4c0f4940f072e02dc9b681cf252a03ec118407180fa389c6c281bb1c5501be1ca8393156101a640c8234809717340b184d90ebe0ba40b2811f070a08f441088650a4500c60b48016804301b4010402395122c32010c1bd004605243ce8169001e005c0e185e50f5a04c4018860b0c1a0e8c02f839b03b2073c0e681c10192074c01094ad241a002408d8db121121584292845915f900c600781690062021c61a830d015d00c630c80f70232075c9be402182c2057c025401f874e095a00bc06f003e003c010805d0016005c04981b1036a00c46a58009169a05fc6764021802e002c04981b7036200c40108b4d1c5645646dc4021802e002c04981b701dd007e037801f039e005c0058093036e06d40108f4b00d202248ac80851a6a44240bc4069804201bc00b800b012606dc0d880711c550086037801f039e07340058017012606c40da8031004245646a580690e521cc41758d02804301bc1d18003020e007c22281cf002a002c00b8093036206d401889bf0042352c5a68069238a042a010c06f0746000c083912100424d1413f40938126456473440938012002c04b801702fe00c45a68d2a802f39e4005801701262b1c73540938016005c0498e6b026a39e2049c01700de01c400781c300624564001801f039e00540a791212252008407e8127292237ac82e407180e2092c0424069872e024a00bc06f0746000c00f81cf039a00543088e771cba00340048143031206cc1168e511c92005c19484e11bf100c662a80310f3e003c3ce806f003e29ac39b87350e56002c00a81cd039e0e8c0348cc50e66) (ReplayFast.packedGroup 5 0x2c8484f82070329003600b85ef0f3a003200ac005004203ca006c017000a018c04b85ea800f28ac00b800122b2002c0038ced030237e2003c023023e2d4c2d48ba2800b00146d2800708c6287c002c007001600140b44007800e005400c800b005e182c0008dd3004e002c0178003001a001400791b70bea00240728183032e37e473a8e7719f2010409c80d5081200945a681ad0746397410f803f09de026c08d811f132e1f2201fd061023e26a2013c00b005e00140078003039e0734000860b013e0334079825f010202840048175007e0e7c0c1819708221bcc25d8cf908f2175200ac019000e185400a86108033001c00580190c1a001401840198016001c00c8613012600ba00cc0070c12449400b4007809a01b40238169000e427c0a68dd2800f0064026804b000e011c036800f009e1ebc1d1839b0f3a03642498d4903a20c5c31a821c8033011c026806d001e012c02e8007001600240b48a2b0032109402787ad0f5e0e6c001800d018644d47f683a30f3a33a4242810502ce082c36280951f0e14e408d8067020237e200cc047009a01b4007804b00ba001c005816907363fb400c91b50422009c7e7404f80da00c2025c04d00da003c0e18047009601b40b4404b83c6012a026c00b008e001400382bc8097002c0c5805b1a49011e892818e804f12545a44007804e001c05e800e807717b400b4007804e021c3cf802700760d3431b8f7b000d009e01d814d00063e8406680d7001644d46a88005001e012c1cf8047004e4194071864f249d009e08a80270882083406e91690ee2462c34b8312809705347d0879d0ede03fc552404780160014007803b029a427c24980d7019a000c1cf80b302d2005c2f680f322c6419423693be807f19a41138f6903ba3f6a01dc00b00760014066803f001e0c6c0e187311b6a038a01dd37714de01b461a800b00360dac9c6879f1c1a17b4007879f26da2d3401d403f801600140b48017214e308a01dc00b013a28c401bc6fd034900be62f8068805b00140054019857a01cc52a8bd3163a2cf45d4804b1771004e00d800a80230e5c00d4007846a002a002c01b07460014021800700222734009937b222a299400d83a3002227340099115000a010c9bd800900da2a9c0c885d304dd004e00380168023001c008801727ca073c0e680050086004c12a88c48027006c1d18077072e479c6578009001a001c0088017016a4a5401f800500864dec1b581cf002a07340098d931d8a3bdc6958e3714ca3c9c0638285026e00bc12d80b710b206640278e892585004e07682bb1de229e40dd80c48023004c0a68d5122b2006c00380050086)) (q (ReplayFast.packedGroup 4 0x24006943f000a001c01080030c1a08941cf812315350056002800703ca063a003c18f00320014004818f000e50fc0144007802a063c0028009027a001c0ae811d03fe02e412e4015803a0054515401d8f3e063c0048005005100563cf800f0e6e063c00480070006001408e8fe321ce0c6a004c033002e002c003800d22ae000c002818f23724d140968083003a002408d84a707262a6c002839f037207bc2f7400d8006003c0168c34800f001c35186ab000a003464e8124801b00349be4007801a001c35686a3000a08dc117800e801b001c00186ad0d46001400a82370019005600a8019805a003a00ac015000a079200ac005226a007c0684007831e00540038032802b000c0218c35001b003c69086a3000a00341218330801b1aac3568005034200a2003c0df2211000e003800d1aa20014010800d029a001c00b800310c2000400a82670be5005600280170002037c0f480a6801b001c002800d002e000401c80150032008c002805f040e1864015807b008a0292011d1590016001c0068019261e0f2c0028015002e0004010839f044606e411580a71f2e07840794019800a00e4021812b001d00561108016801b003401d8005002e018c9bb800502661ac2006c0070f3a002c8ac8260800f001400381a7002e0054006814d0006) (q (ReplayFast.packedGroup 3 0xda003c007000a000c009802b06da1fd40058001010e017c05b801121ae00249b6940f00d602e2004c001000a350c0d28af500f2036c0c384b51ac2083c0558aec800f001400180130056002c4e480b7002200f2000c003000203d400380090996465405440098016006c003c003000203d40048007232900260008003000a00242658031073e088c049822b01d618640a8805880130004003c003000a08140a8861301261862000c0010006001402f83b300564db404894e301110006002800f000e08bc0004007800a003c0958001800600c4049800126da0014001930f0091000e0028009000e003400a812b002e) (ReplayFast.packedGroup 1 0x3000a01b40004005805a000e0b480028003001c002813d0006004c015836d0fea002c000808700be02dc04590d7006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30484 : (runProg 6 (evenMask 217) (s30484,get4 s30484 0) p30484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h14 h46 h62 h64 h78 h79 h91 h94 h96 h109 h116 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30484 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3530,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,(R (R Z4937 u79 79) u91 91),Z926,Z926⟩,⟨(R u4 Z1825 4),(R Z6062 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u46 Z2467 46),Z7197,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u65 Z207 65),Z3741,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1129,(R (R Z5113 u62 62) u126 126),Z1129,Z1129⟩,⟨Z2024,(R (R Z6448 u64 64) u128 128),Z2024,Z2024⟩,⟨(R u53 Z2724 53),(R Z7444 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4158 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1305,(R (R Z5417 u62 62) u126 126),Z1305,Z1305⟩,⟨Z2171,(R (R Z6792 u64 64) u128 128),Z2171,Z2171⟩,⟨(R (R Z2885 u52 52) u64 64),(R Z7738 u94 94),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z4562,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1553,(R (R Z5745 u62 62) u126 126),Z1553,Z1553⟩,⟨Z2279,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2279,Z2279⟩,(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3574,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R Z4975 u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),(R (R Z6168 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7254 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z276 u78 78),Z3791,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1165,Z5186,Z1165,Z1165⟩,⟨Z2050,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2050,Z2050⟩,⟨(R u117 Z2744 117),(R (R Z7511 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z514,(R (R Z4305 u62 62) u126 126),Z514,Z514⟩,⟨(R Z1340 u94 94),(R Z5498 u91 91),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2210,(R (R Z6862 u64 64) u128 128),Z2210,Z2210⟩,⟨(R u121 Z2930 121),(R (R Z7831 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z710,(R Z4637 u109 109),Z710,Z710⟩,⟨(R u96 Z1637 96),(R Z5792 u109 109),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u46 Z2350 46),(R (R Z7052 u64 64) u128 128),(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3211⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3633,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),(R (R (R Z5027 u62 62) u79 79) u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1962,Z6242,Z1962,Z1962⟩,⟨(R Z2634 u52 52),Z7302,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z334,Z3840,Z334,Z334⟩,⟨(R Z1203 u32 32),(R (R (R Z5290 u62 62) u109 109) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2072,(R (R Z6685 u64 64) u128 128),Z2072,Z2072⟩,⟨(R u117 Z2782 117),(R (R Z7622 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4362 u62 62) u91 91) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1415 u32 32),(R (R Z5575 u62 62) u126 126),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2233,Z6905,Z2233,Z2233⟩,Z2946⟩,⟨⟨Z728,(R (R Z4701 u62 62) u126 126),Z728,Z728⟩,⟨(R u65 Z1698 65),(R (R (R Z5830 u62 62) u109 109) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2408,Z7098,Z2408,Z2408⟩,Z3341⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3696,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1099,(R Z5055 u79 79),Z1099,Z1099⟩,⟨Z2001,Z6350,Z2001,Z2001⟩,⟨(R u116 Z2700 116),(R Z7359 u94 94),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u68 Z372 68),Z3886,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1231,Z5339,Z1231,Z1231⟩,⟨(R u57 Z2102 57),Z6748,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2833 117),(R Z7691 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u14 Z609 14),Z4480,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1470,Z5708,Z1470,Z1470⟩,⟨Z2254,Z6943,Z2254,Z2254⟩,(R u57 Z3003 57)⟩,⟨⟨Z864,(R (R Z4906 u79 79) u91 91),Z864,Z864⟩,⟨Z1762,(R (R Z5868 u62 62) u126 126),Z1762,Z1762⟩,⟨Z2432,(R (R Z7157 u64 64) u128 128),Z2432,Z2432⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3539,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z964 u91 91),(R (R (R Z4950 u62 62) u79 79) u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1836 4),(R (R Z6098 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2485,(R Z7217 u94 94),Z2485,Z2485⟩⟩,⟨⟨(R u65 Z214 65),Z3757,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1146,Z5133,Z1146,Z1146⟩,⟨Z2028,(R (R Z6492 u64 64) u128 128),Z2028,Z2028⟩,⟨(R u53 Z2729 53),Z7456,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z464,Z4186,Z464,Z464⟩,⟨Z1313,(R Z5430 u91 91),Z1313,Z1313⟩,⟨(R Z2183 u110 110),Z6809,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2901,(R (R (R Z7753 u64 64) u94 94) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R (R Z4583 u62 62) u126 126),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1567,(R (R Z5759 u62 62) u126 126),Z1567,Z1567⟩,⟨Z2284,Z7019,Z2284,Z2284⟩,(R u116 Z3086 116)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3582,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R (R Z5004 u79 79) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1907 117),(R Z6194 u94 94),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2581 u52 52),Z7262,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z281,Z3823,Z281,Z281⟩,⟨Z1174,(R Z5193 u91 91),Z1174,Z1174⟩,⟨Z2058,(R (R Z6600 u64 64) u128 128),Z2058,Z2058⟩,⟨(R u117 Z2749 117),(R Z7528 u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4314 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1349,(R (R (R Z5508 u62 62) u91 91) u126 126),Z1349,Z1349⟩,⟨Z2216,(R (R Z6877 u64 64) u128 128),Z2216,Z2216⟩,(R u121 Z2934 121)⟩,⟨⟨Z714,(R (R (R Z4643 u62 62) u109 109) u126 126),Z714,Z714⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5800 u62 62) u126 126),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u46 (R u14 Z2357 14) 46),Z7065,(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3642,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5033 u79 79) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1971 u110 110),Z6266,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u116 Z2645 116),(R (R Z7319 u64 64) u128 128),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u4 Z341 4),Z3860,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1210 96),Z5302,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2078,Z6716,Z2078,Z2078⟩,⟨(R u117 Z2789 117),(R Z7643 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4368 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1431 96),(R (R Z5586 u62 62) u126 126),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2237,Z6914,Z2237,Z2237⟩,(R u57 Z2954 57)⟩,⟨⟨Z765,Z4708,Z765,Z765⟩,⟨Z1726,(R (R Z5841 u62 62) u126 126),Z1726,Z1726⟩,⟨Z2412,(R Z7118 u94 94),Z2412,Z2412⟩,Z3355⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3721,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1105,(R (R Z5071 u62 62) u126 126),Z1105,Z1105⟩,⟨Z2007,Z6370,Z2007,Z2007⟩,⟨(R u116 Z2705 116),Z7367,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4066 u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1248 57),(R (R Z5380 u62 62) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),Z6759,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2843 117),Z7709,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4510,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1484,Z5721,Z1484,Z1484⟩,⟨Z2266,Z6962,Z2266,Z2266⟩,(R u57 Z3013 57)⟩,⟨⟨Z895,(R Z4914 u79 79),Z895,Z895⟩,⟨Z1782,Z5958,Z1782,Z1782⟩,⟨(R Z2448 u109 109),(R (R Z7171 u64 64) u128 128),(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z969 u91 91),(R (R (R Z4958 u79 79) u91 91) u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z6114,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z7226 u64 64) u128 128),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨Z228,Z3776,Z228,Z228⟩,⟨Z1154,(R (R Z5146 u62 62) u126 126),Z1154,Z1154⟩,⟨Z2033,(R (R Z6529 u64 64) u128 128),Z2033,Z2033⟩,⟨(R u53 Z2736 53),Z7476,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z482,Z4220,Z482,Z482⟩,⟨Z1328,(R (R (R Z5462 u62 62) u91 91) u126 126),Z1328,Z1328⟩,⟨(R Z2187 u110 110),Z6836,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z2917 57),(R (R (R Z7767 u64 64) u94 94) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4592 u109 109),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1571,(R (R Z5772 u62 62) u126 126),Z1571,Z1571⟩,⟨Z2290,(R (R Z7030 u64 64) u128 128),Z2290,Z2290⟩,(R u116 Z3098 116)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3589,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R Z5011 u79 79),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1924,Z6214,Z1924,Z1924⟩,⟨Z2585,(R (R Z7282 u64 64) u128 128),Z2585,Z2585⟩⟩,⟨⟨Z306,Z3829,Z306,Z306⟩,⟨Z1178,(R (R (R Z5220 u62 62) u91 91) u126 126),Z1178,Z1178⟩,⟨Z2062,Z6642,Z2062,Z2062⟩,⟨Z2753,(R (R Z7577 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4328 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1364,(R (R Z5549 u62 62) u126 126),Z1364,Z1364⟩,⟨Z2221,Z6886,Z2221,Z2221⟩,(R u121 Z2938 121)⟩,⟨⟨Z718,(R (R Z4666 u62 62) u126 126),Z718,Z718⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5814 u62 62) u126 126),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u46 (R u14 Z2366 14) 46),Z7079,(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3651,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),(R Z5037 u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1975 u110 110),Z6284,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u116 Z2649 116),(R (R Z7331 u64 64) u128 128),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u4 Z351 4),Z3868,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1216 96),(R (R Z5312 u62 62) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2082,(R (R Z6730 u64 64) u128 128),Z2082,Z2082⟩,⟨(R u53 Z2809 53),(R (R Z7659 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4388,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1436,Z5673,Z1436,Z1436⟩,⟨Z2241,Z6920,Z2241,Z2241⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4721 u62 62) u126 126),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1743,(R (R Z5848 u62 62) u126 126),Z1743,Z1743⟩,⟨Z2416,(R Z7128 u94 94),Z2416,Z2416⟩,Z3382⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3727,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1118,(R (R Z5086 u62 62) u126 126),Z1118,Z1118⟩,⟨Z2011,(R Z6410 u94 94),Z2011,Z2011⟩,⟨(R u116 Z2710 116),(R (R Z7382 u64 64) u128 128),(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4092 u79 79) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R Z5393 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2138,Z6766,Z2138,Z2138⟩,⟨(R u117 Z2847 117),(R (R Z7722 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u14 Z653 14),Z4536,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R Z1496 u94 94),(R Z5727 u109 109),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2270,(R (R Z6981 u64 64) u128 128),Z2270,Z2270⟩,(R u121 Z3027 121)⟩,⟨⟨Z905,(R Z4921 u79 79),Z905,Z905⟩,⟨Z1808,Z6006,Z1808,Z1808⟩,⟨(R Z2452 u79 79),Z7179,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R Z4967 u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),Z6146,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7238 u94 94),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨Z258,Z3784,Z258,Z258⟩,⟨Z1160,(R (R Z5176 u62 62) u126 126),Z1160,Z1160⟩,⟨Z2040,(R Z6542 u94 94),Z2040,Z2040⟩,⟨(R u117 Z2740 117),(R (R Z7487 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4246 u62 62) u126 126),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1336 u94 94),(R (R Z5481 u91 91) u109 109),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2196,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2196,Z2196⟩,⟨(R u57 Z2922 57),Z7805,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z706,(R (R Z4614 u62 62) u126 126),Z706,Z706⟩,⟨(R u96 Z1583 96),(R (R Z5786 u62 62) u126 126),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2294,Z7042,Z2294,Z2294⟩,(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3595,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5020 u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u46 Z1939 46),(R (R Z6230 u64 64) u128 128),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u116 Z2601 116),Z7294,(R u116 Z2601 116),(R u116 Z2601 116)⟩⟩,⟨⟨(R Z329 u79 79),Z3833,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1182,(R (R Z5256 u62 62) u126 126),Z1182,Z1182⟩,⟨Z2067,Z6662,Z2067,Z2067⟩,⟨(R u53 Z2759 53),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4344 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1397,(R Z5562 u109 109),Z1397,Z1397⟩,⟨Z2225,(R (R Z6900 u64 64) u128 128),Z2225,Z2225⟩,(R u121 Z2942 121)⟩,⟨⟨Z722,(R (R Z4686 u62 62) u126 126),Z722,Z722⟩,⟨(R u1 Z1668 1),(R (R (R Z5821 u62 62) u109 109) u126 126),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2404,Z7089,Z2404,Z2404⟩,Z3263⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3689,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1088,(R (R (R Z5045 u62 62) u79 79) u126 126),Z1088,Z1088⟩,⟨Z1984,Z6322,Z1984,Z1984⟩,⟨(R u116 Z2695 116),(R Z7343 u94 94),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u68 Z365 68),Z3882,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1222 96),(R (R (R Z5325 u62 62) u91 91) u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2095 57),(R Z6738 u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2819 53),Z7679,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z595,(R (R Z4414 u62 62) u126 126),Z595,Z595⟩,⟨Z1447,(R (R Z5696 u62 62) u126 126),Z1447,Z1447⟩,⟨Z2247,(R (R Z6931 u64 64) u128 128),Z2247,Z2247⟩,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z845 65),(R (R Z4729 u62 62) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1750,(R (R Z5858 u62 62) u126 126),Z1750,Z1750⟩,⟨Z2420,Z7142,Z2420,Z2420⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3735,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1125,(R (R (R Z5100 u62 62) u91 91) u126 126),Z1125,Z1125⟩,⟨Z2018,Z6426,Z2018,Z2018⟩,⟨(R u116 Z2716 116),(R (R Z7396 u64 64) u128 128),(R u116 Z2716 116),(R u116 Z2716 116)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4115 u62 62) u79 79) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1290,(R (R Z5406 u62 62) u126 126),Z1290,Z1290⟩,⟨(R u46 Z2149 46),(R (R Z6778 u64 64) u128 128),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z7733 u94 94),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4548 u62 62) u126 126),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1505,Z5733,Z1505,Z1505⟩,⟨Z2274,Z6989,Z2274,Z2274⟩,(R u121 Z3039 121)⟩,⟨⟨Z914,(R Z4930 u79 79),Z914,Z914⟩,⟨Z1816,Z6034,Z1816,Z1816⟩,⟨(R u46 Z2456 46),(R (R Z7187 u64 64) u128 128),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3531,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z935,(R Z4938 u79 79),Z935,Z935⟩,⟨(R u4 Z1827 4),Z6078,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u46 Z2469 46),Z7199,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u65 Z208 65),Z3753,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1134,Z5114,Z1134,Z1134⟩,⟨Z2025,Z6484,Z2025,Z2025⟩,⟨(R u53 Z2725 53),(R Z7450 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4181 u62 62) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1310,(R (R Z5423 u91 91) u109 109),Z1310,Z1310⟩,⟨Z2177,Z6795,Z2177,Z2177⟩,⟨(R u116 Z2892 116),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z4578,(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨Z1564,(R (R Z5748 u62 62) u126 126),Z1564,Z1564⟩,⟨Z2280,Z7006,Z2280,Z2280⟩,(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z4977 u62 62) u79 79) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1885 53),Z6170,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z277,Z3792,Z277,Z277⟩,⟨Z1167,(R (R Z5188 u62 62) u126 126),Z1167,Z1167⟩,⟨Z2052,Z6578,Z2052,Z2052⟩,⟨(R u117 Z2745 117),Z7516,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z515,(R (R Z4306 u62 62) u126 126),Z515,Z515⟩,⟨Z1344,(R (R (R Z5501 u62 62) u91 91) u126 126),Z1344,Z1344⟩,⟨Z2212,(R (R Z6868 u64 64) u128 128),Z2212,Z2212⟩,⟨(R u121 Z2931 121),(R (R Z7836 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z711,(R Z4638 u109 109),Z711,Z711⟩,⟨(R u96 Z1638 96),(R (R (R Z5794 u62 62) u109 109) u126 126),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u46 (R u14 Z2352 14) 46),Z7053,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3635,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5028 u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,Z6250,Z1963,Z1963⟩,⟨(R Z2635 u52 52),Z7304,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u4 Z335 4),Z3854,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1207 u32 32),(R (R Z5296 u62 62) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2073,(R (R Z6686 u64 64) u128 128),Z2073,Z2073⟩,⟨(R u117 Z2783 117),Z7624,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4363 u62 62) u91 91) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1418,(R (R Z5579 u62 62) u126 126),Z1418,Z1418⟩,⟨Z2234,(R Z6907 u94 94),Z2234,Z2234⟩,(R u57 Z2948 57)⟩,⟨⟨Z729,(R (R Z4702 u62 62) u126 126),Z729,Z729⟩,⟨(R u65 Z1700 65),(R (R (R Z5833 u62 62) u109 109) u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2409,(R (R Z7106 u64 64) u128 128),Z2409,Z2409⟩,Z3351⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3716,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1100,(R (R (R Z5056 u62 62) u79 79) u126 126),Z1100,Z1100⟩,⟨Z2003,Z6351,Z2003,Z2003⟩,⟨(R u116 Z2701 116),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨(R u68 Z373 68),(R Z3914 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1235,(R (R Z5361 u62 62) u126 126),Z1235,Z1235⟩,⟨(R u121 Z2112 121),Z6749,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2834 117),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z615,(R (R Z4505 u62 62) u126 126),Z615,Z615⟩,⟨Z1471,(R (R Z5715 u62 62) u126 126),Z1471,Z1471⟩,⟨Z2256,(R (R Z6945 u64 64) u128 128),Z2256,Z2256⟩,(R u57 Z3010 57)⟩,⟨⟨Z877,(R Z4907 u79 79),Z877,Z877⟩,⟨Z1763,(R (R Z5869 u62 62) u126 126),Z1763,Z1763⟩,⟨Z2433,Z7160,Z2433,Z2433⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3540,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z966,(R Z4951 u79 79),Z966,Z966⟩,⟨(R u68 Z1848 68),(R (R Z6100 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2487,Z7218,Z2487,Z2487⟩⟩,⟨⟨(R u65 Z218 65),Z3762,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1150,Z5135,Z1150,Z1150⟩,⟨Z2029,(R Z6494 u94 94),Z2029,Z2029⟩,⟨(R u53 Z2731 53),Z7458,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z469,(R Z4196 u91 91),Z469,Z469⟩,⟨Z1316,(R Z5447 u91 91),Z1316,Z1316⟩,⟨(R Z2184 u110 110),Z6820,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u116 Z2904 116),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z4584 u62 62) u126 126),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1568,(R Z5761 u109 109),Z1568,Z1568⟩,⟨Z2285,(R (R Z7021 u64 64) u128 128),Z2285,Z2285⟩,(R u116 Z3087 116)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3583,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R Z5005 u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1909 117),Z6200,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2582 u52 52),(R (R Z7264 u64 64) u128 128),(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z301,Z3826,Z301,Z301⟩,⟨Z1175,(R (R Z5206 u62 62) u126 126),Z1175,Z1175⟩,⟨Z2059,(R (R Z6626 u64 64) u128 128),Z2059,Z2059⟩,⟨(R u117 Z2750 117),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4316 u91 91),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1352,(R (R Z5530 u62 62) u126 126),Z1352,Z1352⟩,⟨Z2217,(R (R Z6882 u64 64) u128 128),Z2217,Z2217⟩,(R u121 Z2935 121)⟩,⟨⟨Z715,(R (R (R Z4644 u62 62) u109 109) u126 126),Z715,Z715⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5801,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u46 Z2359 46),(R (R Z7067 u64 64) u128 128),(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3237⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3644,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),(R (R (R (R Z5034 u62 62) u79 79) u109 109) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1972 u110 110),Z6270,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u116 Z2646 116),(R Z7322 u94 94),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u4 Z345 4),Z3861,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1211,(R (R Z5305 u62 62) u126 126),Z1211,Z1211⟩,⟨Z2079,Z6718,Z2079,Z2079⟩,⟨Z2806,(R Z7649 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z581 68),Z4378,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1432 96),Z5656,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2238,(R (R Z6916 u64 64) u128 128),Z2238,Z2238⟩,(R u57 Z2955 57)⟩,⟨⟨Z767,(R (R Z4713 u62 62) u126 126),Z767,Z767⟩,⟨Z1729,Z5842,Z1729,Z1729⟩,⟨Z2413,Z7119,Z2413,Z2413⟩,Z3357⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3722,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1108,Z5072,Z1108,Z1108⟩,⟨Z2008,Z6378,Z2008,Z2008⟩,⟨(R u116 Z2706 116),(R (R Z7369 u64 64) u128 128),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z384,(R Z4068 u79 79),Z384,Z384⟩,⟨(R u121 Z1268 121),Z5386,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),Z6761,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2844 117),Z7712,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4520,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1485,(R (R Z5723 u62 62) u126 126),Z1485,Z1485⟩,⟨Z2267,(R (R Z6970 u64 64) u128 128),Z2267,Z2267⟩,(R u57 Z3014 57)⟩,⟨⟨Z897,(R Z4918 u79 79),Z897,Z897⟩,⟨Z1787,Z5966,Z1787,Z1787⟩,⟨(R (R Z2449 u79 79) u109 109),Z7173,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3548,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,(R (R Z4959 u79 79) u91 91),Z970,Z970⟩,⟨(R u68 Z1857 68),Z6118,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7229,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u14 Z242 14),Z3778,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1155,(R (R Z5155 u62 62) u126 126),Z1155,Z1155⟩,⟨Z2035,(R (R Z6530 u64 64) u128 128),Z2035,Z2035⟩,⟨(R u117 Z2737 117),(R (R Z7478 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4236,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1329,(R (R (R Z5471 u62 62) u91 91) u126 126),Z1329,Z1329⟩,⟨(R Z2188 u110 110),(R (R Z6838 u64 64) u128 128),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z2918 57),(R (R Z7786 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z4596,(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨Z1572,(R (R Z5777 u62 62) u126 126),Z1572,Z1572⟩,⟨Z2291,(R (R Z7035 u64 64) u128 128),Z2291,Z2291⟩,(R Z3101 u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3591,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R Z5012 u79 79),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1931,Z6222,Z1931,Z1931⟩,⟨(R u116 Z2598 116),Z7284,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z317,Z3830,Z317,Z317⟩,⟨Z1179,(R Z5221 u91 91),Z1179,Z1179⟩,⟨Z2064,Z6644,Z2064,Z2064⟩,⟨(R u53 Z2754 53),(R Z7578 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z546,(R Z4330 u91 91),Z546,Z546⟩,⟨Z1367,Z5552,Z1367,Z1367⟩,⟨Z2222,Z6888,Z2222,Z2222⟩,(R u121 Z2939 121)⟩,⟨⟨Z719,(R (R Z4668 u62 62) u126 126),Z719,Z719⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R Z5816 u62 62) u126 126),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2401,(R (R Z7081 u64 64) u128 128),Z2401,Z2401⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3683,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1070,(R Z5038 u79 79),Z1070,Z1070⟩,⟨(R Z1976 u110 110),(R (R Z6290 u64 64) u128 128),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2665,(R Z7333 u94 94),Z2665,Z2665⟩⟩,⟨⟨(R u4 Z352 4),Z3875,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1217 96),(R Z5313 u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2083,Z6732,Z2083,Z2083⟩,⟨(R u53 Z2810 53),(R (R Z7666 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4390 u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1438 96),(R (R Z5678 u62 62) u126 126),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2242,(R Z6922 u94 94),Z2242,Z2242⟩,(R u121 Z2976 121)⟩,⟨⟨(R u1 Z814 1),(R (R Z4722 u62 62) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,(R (R Z5850 u62 62) u126 126),Z1744,Z1744⟩,⟨Z2417,(R Z7131 u94 94),Z2417,Z2417⟩,Z3385⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3729,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1121,Z5087,Z1121,Z1121⟩,⟨Z2012,Z6414,Z2012,Z2012⟩,⟨(R u116 Z2713 116),Z7385,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4104 u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5395 u62 62) u109 109) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2140,(R Z6769 u94 94),Z2140,Z2140⟩,⟨(R u117 Z2848 117),Z7724,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u14 Z654 14),Z4540,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1497 u94 94),(R Z5728 u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2271,Z6983,Z2271,Z2271⟩,(R u121 Z3028 121)⟩,⟨⟨Z908,(R (R Z4922 u79 79) u91 91),Z908,Z908⟩,⟨Z1813,Z6018,Z1813,Z1813⟩,⟨(R (R Z2453 u79 79) u109 109),Z7182,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),(R Z4970 u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u116 (R u68 Z1863 68) 116),Z6150,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7245,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z264,Z3786,Z264,Z264⟩,⟨Z1161,Z5177,Z1161,Z1161⟩,⟨Z2044,(R Z6546 u94 94),Z2044,Z2044⟩,⟨(R u117 Z2741 117),(R Z7491 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4248 u62 62) u126 126),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1337 u94 94),(R (R (R (R Z5486 u62 62) u91 91) u109 109) u126 126),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2198,Z6853,Z2198,Z2198⟩,⟨(R u57 Z2927 57),(R (R Z7807 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z707,(R (R Z4616 u62 62) u126 126),Z707,Z707⟩,⟨(R u96 Z1588 96),(R (R Z5788 u62 62) u126 126),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u46 Z2299 46),Z7044,(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3596,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5021 u79 79) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u46 Z1942 46),Z6234,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u116 Z2602 116),(R Z7297 u94 94),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z330,Z3835,Z330,Z330⟩,⟨Z1186,(R (R Z5266 u62 62) u126 126),Z1186,Z1186⟩,⟨Z2068,(R (R Z6670 u64 64) u128 128),Z2068,Z2068⟩,⟨(R u53 Z2760 53),Z7602,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4350 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1398,(R (R (R Z5564 u62 62) u109 109) u126 126),Z1398,Z1398⟩,⟨Z2226,Z6901,Z2226,Z2226⟩,(R u121 Z2943 121)⟩,⟨⟨Z723,(R (R Z4688 u62 62) u126 126),Z723,Z723⟩,⟨(R u65 Z1689 65),(R Z5822 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2405,(R (R Z7094 u64 64) u128 128),Z2405,Z2405⟩,Z3317⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3690,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1090,(R (R (R Z5049 u62 62) u79 79) u126 126),Z1090,Z1090⟩,⟨Z1986,Z6340,Z1986,Z1986⟩,⟨(R u116 Z2697 116),Z7350,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u68 Z366 68),Z3883,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1223 96),(R Z5326 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2097 57),Z6739,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2820 53),(R (R Z7681 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z599,(R (R Z4416 u62 62) u126 126),Z599,Z599⟩,⟨Z1450,(R (R Z5700 u62 62) u126 126),Z1450,Z1450⟩,⟨Z2248,Z6933,Z2248,Z2248⟩,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z849 65),(R (R Z4730 u62 62) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,(R (R Z5862 u62 62) u126 126),Z1755,Z1755⟩,⟨Z2421,(R (R Z7144 u64 64) u128 128),Z2421,Z2421⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3737,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1126 u94 94),(R Z5101 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2020,Z6430,Z2020,Z2020⟩,⟨(R u116 Z2717 116),(R (R Z7422 u64 64) u128 128),(R u116 Z2717 116),(R u116 Z2717 116)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4116 u62 62) u79 79) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1299,(R (R Z5410 u62 62) u126 126),Z1299,Z1299⟩,⟨Z2151,(R Z6783 u94 94),Z2151,Z2151⟩,⟨(R Z2882 u52 52),(R Z7734 u94 94),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u14 Z658 14),Z4552,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u14 Z1506 14),Z5734,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2275,(R (R Z6991 u64 64) u128 128),Z2275,Z2275⟩,(R Z3050 u91 91)⟩,⟨⟨Z915,(R Z4934 u79 79),Z915,Z915⟩,⟨Z1817,Z6038,Z1817,Z1817⟩,⟨(R u46 Z2458 46),(R Z7192 u94 94),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3536,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z938,(R Z4945 u79 79),Z938,Z938⟩,⟨(R u4 Z1831 4),Z6082,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2472,(R (R Z7201 u64 64) u128 128),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z212 65),Z3754,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1135,Z5127,Z1135,Z1135⟩,⟨Z2026,(R (R Z6489 u64 64) u128 128),Z2026,Z2026⟩,⟨(R u53 Z2726 53),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z436,(R (R Z4182 u62 62) u126 126),Z436,Z436⟩,⟨Z1311,(R Z5424 u91 91),Z1311,Z1311⟩,⟨Z2178,(R Z6796 u94 94),Z2178,Z2178⟩,⟨Z2895,(R Z7745 u94 94),Z2895,Z2895⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4581 u62 62) u126 126),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1565,(R (R Z5750 u62 62) u126 126),Z1565,Z1565⟩,⟨Z2281,(R (R Z7008 u64 64) u128 128),Z2281,Z2281⟩,(R Z3075 u64 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3577,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R Z4978 u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1900 117),Z6174,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7259,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z279 u78 78),Z3803,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1169,(R (R Z5190 u62 62) u126 126),Z1169,Z1169⟩,⟨Z2055,Z6592,Z2055,Z2055⟩,⟨(R u117 Z2747 117),(R (R Z7521 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z517,(R (R Z4308 u62 62) u126 126),Z517,Z517⟩,⟨Z1346,(R (R (R Z5504 u62 62) u91 91) u126 126),Z1346,Z1346⟩,⟨Z2214,Z6871,Z2214,Z2214⟩,⟨(R u121 Z2932 121),(R (R Z7841 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z712,(R (R (R Z4641 u62 62) u109 109) u126 126),Z712,Z712⟩,⟨(R u96 Z1640 96),(R Z5795 u109 109),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u46 Z2353 46),(R Z7058 u94 94),(R u46 Z2353 46),(R u46 Z2353 46)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3637,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5029 u79 79) u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1966,(R Z6254 u94 94),Z1966,Z1966⟩,⟨Z2639,(R (R Z7306 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z339 4),Z3858,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1208 u32 32),Z5297,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2076,(R (R Z6708 u64 64) u128 128),Z2076,Z2076⟩,⟨(R u117 Z2785 117),(R (R Z7631 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4364 u62 62) u91 91) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1419 u32 32),(R (R Z5582 u62 62) u126 126),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2235,Z6908,Z2235,Z2235⟩,(R u57 Z2949 57)⟩,⟨⟨Z758,(R (R Z4704 u62 62) u126 126),Z758,Z758⟩,⟨Z1706,(R (R (R Z5835 u62 62) u109 109) u126 126),Z1706,Z1706⟩,⟨Z2410,Z7109,Z2410,Z2410⟩,Z3352⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3718,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1101,Z5061,Z1101,Z1101⟩,⟨Z2004,(R Z6362 u94 94),Z2004,Z2004⟩,⟨(R u116 Z2703 116),Z7364,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z3966 u62 62) u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1239 57),Z5369,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),Z6751,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2835 117),Z7702,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4506 u62 62) u126 126),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1472,(R Z5717 u109 109),Z1472,Z1472⟩,⟨Z2258,Z6953,Z2258,Z2258⟩,(R u57 Z3011 57)⟩,⟨⟨Z882,(R Z4909 u79 79),Z882,Z882⟩,⟨Z1765,(R (R Z5871 u62 62) u126 126),Z1765,Z1765⟩,⟨Z2435,(R (R Z7162 u64 64) u128 128),Z2435,Z2435⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3542,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u91 91),(R (R Z4952 u79 79) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1851 68),Z6106,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2489,Z7222,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z219 65),Z3763,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1151,(R (R Z5136 u62 62) u126 126),Z1151,Z1151⟩,⟨Z2030,Z6510,Z2030,Z2030⟩,⟨(R u53 Z2732 53),(R (R Z7460 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z470,Z4200,Z470,Z470⟩,⟨Z1317,(R (R (R Z5452 u62 62) u91 91) u126 126),Z1317,Z1317⟩,⟨(R Z2185 u110 110),(R (R Z6828 u64 64) u128 128),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z2909 u128 128),(R Z7760 u94 94),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z4586,(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨Z1569,(R Z5763 u109 109),Z1569,Z1569⟩,⟨Z2287,(R (R Z7026 u64 64) u128 128),Z2287,Z2287⟩,(R u116 Z3092 116)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R Z5008 u79 79),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u117 Z1913 117),Z6206,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2583 u52 52),Z7275,(R Z2583 u52 52),(R Z2583 u52 52)⟩⟩,⟨⟨Z302,Z3827,Z302,Z302⟩,⟨Z1176,Z5207,Z1176,Z1176⟩,⟨Z2060,Z6630,Z2060,Z2060⟩,⟨(R u117 Z2751 117),(R (R Z7538 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4324 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1358,Z5535,Z1358,Z1358⟩,⟨Z2219,Z6884,Z2219,Z2219⟩,(R u121 Z2936 121)⟩,⟨⟨Z716,(R Z4648 u109 109),Z716,Z716⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z5809 u62 62) u126 126),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u46 (R u14 Z2361 14) 46),(R Z7072 u94 94),(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,Z3256⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3645,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5035 u79 79) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1973,Z6274,Z1973,Z1973⟩,⟨(R u116 Z2647 116),Z7323,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u4 Z346 4),Z3862,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1212,(R (R Z5308 u62 62) u126 126),Z1212,Z1212⟩,⟨Z2080,Z6722,Z2080,Z2080⟩,⟨(R u53 Z2807 53),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4382,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1433 96),(R (R Z5661 u62 62) u126 126),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2239,Z6917,Z2239,Z2239⟩,(R u57 Z2956 57)⟩,⟨⟨(R u96 Z803 96),(R (R Z4714 u62 62) u126 126),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1734,(R (R Z5845 u62 62) u126 126),Z1734,Z1734⟩,⟨Z2414,Z7122,Z2414,Z2414⟩,Z3359⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3725,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1114,(R Z5073 u91 91),Z1114,Z1114⟩,⟨Z2009,(R (R Z6398 u64 64) u128 128),Z2009,Z2009⟩,⟨(R u116 Z2707 116),(R (R Z7376 u64 64) u128 128),(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨Z387,(R Z4080 u79 79),Z387,Z387⟩,⟨(R u121 Z1270 121),(R (R Z5388 u62 62) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2131 u109 109),(R (R Z6763 u64 64) u128 128),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u117 Z2845 117),Z7715,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4524 u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1487,Z5724,Z1487,Z1487⟩,⟨Z2268,Z6973,Z2268,Z2268⟩,(R u57 Z3015 57)⟩,⟨⟨Z899,(R (R (R Z4919 u62 62) u79 79) u126 126),Z899,Z899⟩,⟨Z1803,Z5970,Z1803,Z1803⟩,⟨(R (R Z2450 u79 79) u109 109),Z7176,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3550,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R (R (R (R Z4964 u62 62) u79 79) u91 91) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),(R Z6130 u94 94),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7235,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u14 Z248 14),Z3780,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1156,(R (R Z5163 u62 62) u126 126),Z1156,Z1156⟩,⟨Z2038,(R (R Z6532 u64 64) u128 128),Z2038,Z2038⟩,⟨(R u117 Z2738 117),Z7480,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z488 u78 78),Z4240,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1334,(R Z5476 u91 91),Z1334,Z1334⟩,⟨Z2189,(R Z6839 u94 94),Z2189,Z2189⟩,⟨(R u57 Z2920 57),(R (R Z7795 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),Z4608,(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨Z1573,(R (R Z5781 u62 62) u126 126),Z1573,Z1573⟩,⟨Z2292,Z7038,Z2292,Z2292⟩,Z3105⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3593,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R (R Z5013 u79 79) u109 109),Z1023,Z1023⟩,⟨(R u46 Z1935 46),Z6224,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u116 Z2599 116),(R (R Z7286 u64 64) u128 128),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z323,Z3831,Z323,Z323⟩,⟨Z1180,(R (R Z5233 u62 62) u126 126),Z1180,Z1180⟩,⟨Z2065,(R (R Z6650 u64 64) u128 128),Z2065,Z2065⟩,⟨(R u53 Z2756 53),(R (R Z7587 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4334 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1394,(R (R Z5557 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2223,Z6892,Z2223,Z2223⟩,(R u121 Z2940 121)⟩,⟨⟨Z720,Z4672,Z720,Z720⟩,⟨Z1659,(R Z5818 u109 109),Z1659,Z1659⟩,⟨Z2402,Z7082,Z2402,Z2402⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3684,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1076,(R (R (R Z5040 u62 62) u79 79) u126 126),Z1076,Z1076⟩,⟨Z1977,(R (R Z6292 u64 64) u128 128),Z1977,Z1977⟩,⟨(R u116 Z2693 116),Z7334,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u4 Z353 4),Z3880,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1218,(R Z5315 u91 91),Z1218,Z1218⟩,⟨(R u57 Z2086 57),Z6733,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2817 53),(R (R Z7672 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4402,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1439 96),(R (R (R Z5685 u62 62) u109 109) u126 126),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2243,Z6923,Z2243,Z2243⟩,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z840 65),(R (R Z4724 u62 62) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,(R (R Z5852 u62 62) u126 126),Z1746,Z1746⟩,⟨Z2418,(R Z7134 u94 94),Z2418,Z2418⟩,Z3386⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3730,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1123 u94 94),(R Z5088 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2013,Z6416,Z2013,Z2013⟩,⟨(R u116 Z2714 116),(R (R Z7387 u64 64) u128 128),(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4113 u62 62) u79 79) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1282 u91 91),(R (R Z5401 u62 62) u126 126),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2145,Z6770,Z2145,Z2145⟩,⟨Z2859,(R (R Z7726 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u14 Z655 14),(R (R Z4545 u62 62) u126 126),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R Z1498 u94 94),(R (R (R Z5730 u62 62) u109 109) u126 126),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2272,Z6985,Z2272,Z2272⟩,(R u121 Z3036 121)⟩,⟨⟨Z911,(R Z4923 u79 79),Z911,Z911⟩,⟨Z1814,(R (R Z6026 u64 64) u128 128),Z1814,Z1814⟩,⟨Z2454,Z7183,Z2454,Z2454⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3568,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),(R (R Z4971 u79 79) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z6158,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7247 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z270,Z3787,Z270,Z270⟩,⟨Z1162,(R (R Z5181 u62 62) u126 126),Z1162,Z1162⟩,⟨Z2045,(R Z6550 u94 94),Z2045,Z2045⟩,⟨(R u117 Z2742 117),Z7493,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z493,Z4250,Z493,Z493⟩,⟨Z1338,(R (R (R Z5492 u62 62) u91 91) u126 126),Z1338,Z1338⟩,⟨Z2200,(R (R Z6855 u64 64) u128 128),Z2200,Z2200⟩,⟨(R u57 Z2928 57),(R (R Z7822 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z708,Z4620,Z708,Z708⟩,⟨Z1594,(R Z5789 u109 109),Z1594,Z1594⟩,⟨Z2321,Z7048,Z2321,Z2321⟩,(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3613,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1041 53),(R Z5022 u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1954,Z6236,Z1954,Z1954⟩,⟨Z2611,Z7298,Z2611,Z2611⟩⟩,⟨⟨(R Z332 u79 79),Z3837,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1189,(R (R Z5275 u62 62) u126 126),Z1189,Z1189⟩,⟨Z2070,(R (R Z6672 u64 64) u128 128),Z2070,Z2070⟩,⟨(R u53 Z2763 53),(R (R Z7604 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4356 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1403,(R (R Z5570 u62 62) u126 126),Z1403,Z1403⟩,⟨Z2230,Z6902,Z2230,Z2230⟩,(R u121 Z2944 121)⟩,⟨⟨Z724,Z4690,Z724,Z724⟩,⟨(R u65 Z1692 65),(R Z5823 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2406,Z7096,Z2406,Z2406⟩,Z3337⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3691,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1093,(R (R (R Z5052 u62 62) u79 79) u126 126),Z1093,Z1093⟩,⟨Z1995,(R (R Z6346 u64 64) u128 128),Z1995,Z1995⟩,⟨(R u116 Z2698 116),(R (R Z7352 u64 64) u128 128),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u68 Z367 68),Z3884,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1226 96),Z5328,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2099 57),Z6745,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u53 Z2821 53),(R (R Z7686 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u14 Z602 14),Z4418,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1452,(R (R Z5703 u62 62) u126 126),Z1452,Z1452⟩,⟨Z2250,(R Z6936 u94 94),Z2250,Z2250⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z851 65),(R (R Z4732 u62 62) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1760,(R (R Z5864 u62 62) u126 126),Z1760,Z1760⟩,⟨Z2423,(R (R Z7151 u64 64) u128 128),Z2423,Z2423⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3738,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1127 u94 94),Z5103,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2021,Z6440,Z2021,Z2021⟩,⟨(R u116 Z2718 116),(R (R Z7433 u64 64) u128 128),(R u116 Z2718 116),(R u116 Z2718 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4126,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1300,Z5411,Z1300,Z1300⟩,⟨Z2164,Z6784,Z2164,Z2164⟩,⟨(R Z2883 u64 64),(R Z7735 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z4554,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R u14 Z1508 14),(R (R Z5736 u62 62) u126 126),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2276,(R Z6992 u94 94),Z2276,Z2276⟩,Z3052⟩,⟨⟨Z916,(R (R (R Z4935 u62 62) u79 79) u126 126),Z916,Z916⟩,⟨Z1818,Z6040,Z1818,Z1818⟩,⟨Z2459,Z7193,Z2459,Z2459⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3538,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z956,(R Z4948 u79 79),Z956,Z956⟩,⟨(R u4 Z1833 4),Z6092,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2479 u64 64),(R (R Z7214 u64 64) u128 128),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u65 Z213 65),Z3756,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1137,Z5129,Z1137,Z1137⟩,⟨Z2027,(R (R Z6490 u64 64) u128 128),Z2027,Z2027⟩,⟨(R u53 Z2728 53),Z7455,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4184 u62 62) u126 126),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1312,(R (R (R Z5429 u62 62) u91 91) u126 126),Z1312,Z1312⟩,⟨Z2182,(R (R Z6805 u64 64) u128 128),Z2182,Z2182⟩,⟨(R u116 Z2898 116),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z4582 u62 62) u126 126),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1566,(R (R Z5752 u62 62) u126 126),Z1566,Z1566⟩,⟨Z2282,(R (R Z7015 u64 64) u128 128),Z2282,Z2282⟩,(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R (R (R Z5000 u62 62) u79 79) u126 126),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u117 Z1903 117),Z6182,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2560,Z7260,Z2560,Z2560⟩⟩,⟨⟨(R Z280 u78 78),Z3806,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1172,(R (R Z5192 u62 62) u126 126),Z1172,Z1172⟩,⟨Z2056,(R (R Z6598 u64 64) u128 128),Z2056,Z2056⟩,⟨(R u117 Z2748 117),(R Z7525 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z523,Z4310,Z523,Z523⟩,⟨Z1347,(R (R (R Z5506 u62 62) u91 91) u126 126),Z1347,Z1347⟩,⟨Z2215,(R (R Z6873 u64 64) u128 128),Z2215,Z2215⟩,⟨(R u121 Z2933 121),(R (R Z7847 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z713,(R (R (R Z4642 u62 62) u109 109) u126 126),Z713,Z713⟩,⟨(R u96 Z1649 96),Z5798,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u46 (R u14 Z2355 14) 46),Z7059,(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3641,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5032 u79 79) u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1969,Z6260,Z1969,Z1969⟩,⟨(R u116 Z2644 116),Z7317,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u4 Z340 4),Z3859,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1209,(R (R Z5301 u62 62) u126 126),Z1209,Z1209⟩,⟨Z2077,Z6715,Z2077,Z2077⟩,⟨(R u117 Z2786 117),(R (R Z7642 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4366 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1420 u32 32),(R (R Z5584 u62 62) u126 126),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2236,Z6910,Z2236,Z2236⟩,(R u57 Z2950 57)⟩,⟨⟨(R u14 Z762 14),Z4706,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1712,(R (R (R Z5837 u62 62) u109 109) u126 126),Z1712,Z1712⟩,⟨Z2411,(R (R Z7117 u64 64) u128 128),Z2411,Z2411⟩,Z3353⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3719,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1103,Z5069,Z1103,Z1103⟩,⟨Z2005,(R Z6364 u94 94),Z2005,Z2005⟩,⟨(R u116 Z2704 116),Z7365,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4062 u79 79) u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1242 57),(R (R Z5371 u62 62) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2119 121),Z6755,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2836 117),(R (R Z7704 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4508 u62 62) u126 126),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1473,Z5718,Z1473,Z1473⟩,⟨Z2264,(R (R Z6958 u64 64) u128 128),Z2264,Z2264⟩,(R u57 Z3012 57)⟩,⟨⟨Z885,(R (R Z4913 u79 79) u109 109),Z885,Z885⟩,⟨Z1773,(R (R Z5872 u62 62) u126 126),Z1773,Z1773⟩,⟨Z2444,(R (R Z7166 u64 64) u128 128),Z2444,Z2444⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3543,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z968 u91 91),(R (R Z4957 u79 79) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1853 68),Z6110,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2498,Z7224,Z2498,Z2498⟩⟩,⟨⟨Z225,Z3775,Z225,Z225⟩,⟨Z1153,Z5144,Z1153,Z1153⟩,⟨Z2032,Z6524,Z2032,Z2032⟩,⟨(R u53 Z2735 53),Z7474,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z476,Z4206,Z476,Z476⟩,⟨Z1322,(R Z5457 u91 91),Z1322,Z1322⟩,⟨Z2186,(R Z6829 u94 94),Z2186,Z2186⟩,⟨(R u57 Z2914 57),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),Z4588,(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨Z1570,(R (R (R Z5766 u62 62) u109 109) u126 126),Z1570,Z1570⟩,⟨Z2289,Z7028,Z2289,Z2289⟩,(R u116 Z3093 116)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3586,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z5010 u62 62) u79 79) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1919 u109 109),Z6210,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2584 u52 52),(R (R Z7277 u64 64) u128 128),(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨Z303,Z3828,Z303,Z303⟩,⟨Z1177,(R Z5208 u91 91),Z1177,Z1177⟩,⟨Z2061,Z6634,Z2061,Z2061⟩,⟨(R u117 Z2752 117),Z7575,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4326 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1363,(R (R Z5540 u62 62) u126 126),Z1363,Z1363⟩,⟨Z2220,Z6885,Z2220,Z2220⟩,(R u121 Z2937 121)⟩,⟨⟨Z717,(R (R Z4665 u62 62) u126 126),Z717,Z717⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R Z5812 u62 62) u126 126),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u46 (R u14 Z2363 14) 46),Z7073,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,Z3257⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3647,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),(R Z5036 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1974 u110 110),Z6282,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u116 Z2648 116),Z7329,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u4 Z347 4),Z3866,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1213 96),(R (R Z5310 u62 62) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2081,Z6728,Z2081,Z2081⟩,⟨(R u53 Z2808 53),Z7657,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4386,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1435,(R (R Z5670 u62 62) u126 126),Z1435,Z1435⟩,⟨Z2240,Z6919,Z2240,Z2240⟩,(R u121 Z2974 121)⟩,⟨⟨(R u96 Z804 96),(R (R Z4716 u62 62) u126 126),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1738,Z5846,Z1738,Z1738⟩,⟨Z2415,(R (R Z7127 u64 64) u128 128),Z2415,Z2415⟩,Z3373⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3726,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1115,Z5079,Z1115,Z1115⟩,⟨Z2010,(R (R Z6400 u64 64) u128 128),Z2010,Z2010⟩,⟨(R u116 Z2709 116),Z7380,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4082 u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z5392 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2136,Z6764,Z2136,Z2136⟩,⟨(R u117 Z2846 117),Z7720,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4528,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R Z1495 u94 94),(R Z5725 u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2269,Z6979,Z2269,Z2269⟩,(R u121 Z3026 121)⟩,⟨⟨Z901,(R Z4920 u79 79),Z901,Z901⟩,⟨Z1805,(R Z5990 u94 94),Z1805,Z1805⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z7178 u94 94),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z976 4),(R (R Z4965 u79 79) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z6142,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R Z2505 u128 128),(R (R Z7237 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z251,Z3783,Z251,Z251⟩,⟨Z1158,(R (R (R Z5170 u62 62) u109 109) u126 126),Z1158,Z1158⟩,⟨Z2039,(R Z6538 u94 94),Z2039,Z2039⟩,⟨(R u117 Z2739 117),(R (R Z7482 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z490,(R (R Z4245 u62 62) u126 126),Z490,Z490⟩,⟨(R Z1335 u94 94),(R (R (R Z5479 u62 62) u91 91) u126 126),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2194,(R Z6845 u94 94),Z2194,Z2194⟩,⟨(R u57 Z2921 57),Z7797,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),(R (R Z4613 u62 62) u126 126),(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨(R u96 Z1581 96),(R (R Z5784 u62 62) u126 126),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2293,Z7040,Z2293,Z2293⟩,(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3594,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z5019 u62 62) u79 79) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1937,(R (R Z6229 u64 64) u128 128),Z1937,Z1937⟩,⟨(R u116 Z2600 116),(R (R Z7291 u64 64) u128 128),(R u116 Z2600 116),(R u116 Z2600 116)⟩⟩,⟨⟨(R Z328 u79 79),Z3832,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1181,Z5234,Z1181,Z1181⟩,⟨Z2066,Z6654,Z2066,Z2066⟩,⟨(R u53 Z2757 53),(R Z7588 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4338 u91 91) u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1396,(R Z5559 u109 109),Z1396,Z1396⟩,⟨Z2224,Z6898,Z2224,Z2224⟩,(R u121 Z2941 121)⟩,⟨⟨Z721,(R (R Z4685 u62 62) u126 126),Z721,Z721⟩,⟨(R u1 Z1663 1),(R Z5819 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2403,(R Z7085 u94 94),Z2403,Z2403⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3686,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1087,(R Z5041 u79 79),Z1087,Z1087⟩,⟨Z1982,(R Z6310 u94 94),Z1982,Z1982⟩,⟨(R u116 Z2694 116),(R (R Z7342 u64 64) u128 128),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u68 Z361 68),Z3881,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1219 96),(R Z5317 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 Z2089 57),Z6737,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2818 53),(R (R Z7677 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4413 u62 62) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1444 u91 91),(R (R Z5691 u62 62) u126 126),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2245,Z6929,Z2245,Z2245⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z843 65),Z4726,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1749,Z5856,Z1749,Z1749⟩,⟨Z2419,(R (R (R Z7136 u64 64) u94 94) u128 128),Z2419,Z2419⟩,Z3388⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3732,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1124 u94 94),(R Z5090 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2014,Z6422,Z2014,Z2014⟩,⟨(R u116 Z2715 116),(R (R Z7391 u64 64) u128 128),(R u116 Z2715 116),(R u116 Z2715 116)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4114 u62 62) u79 79) u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,Z5402,Z1288,Z1288⟩,⟨(R u46 Z2147 46),Z6776,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R (R Z2880 u52 52) u64 64),(R (R Z7731 u64 64) u128 128),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R (R Z4546 u62 62) u126 126),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1499,(R Z5731 u109 109),Z1499,Z1499⟩,⟨Z2273,Z6986,Z2273,Z2273⟩,(R u121 Z3037 121)⟩,⟨⟨Z913,(R Z4927 u79 79),Z913,Z913⟩,⟨Z1815,(R (R Z6028 u64 64) u128 128),Z1815,Z1815⟩,⟨(R u46 Z2455 46),Z7185,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3570,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R Z4972 u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1874 53),(R (R Z6166 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7248 u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z275 u78 78),Z3789,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1163,(R (R Z5185 u62 62) u126 126),Z1163,Z1163⟩,⟨Z2047,(R Z6558 u94 94),Z2047,Z2047⟩,⟨(R u117 Z2743 117),(R (R Z7500 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z512,Z4252,Z512,Z512⟩,⟨(R Z1339 u94 94),(R Z5493 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2207,Z6860,Z2207,Z2207⟩,⟨(R u57 Z2929 57),(R (R Z7826 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z709,(R Z4632 u109 109),Z709,Z709⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5791 u109 109),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u46 Z2349 46),Z7050,(R u46 Z2349 46),(R u46 Z2349 46)⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3620,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),(R Z5026 u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1957,Z6238,Z1957,Z1957⟩,⟨Z2613,Z7301,Z2613,Z2613⟩⟩,⟨⟨(R Z333 u79 79),Z3839,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1192,(R (R Z5283 u62 62) u126 126),Z1192,Z1192⟩,⟨Z2071,Z6678,Z2071,Z2071⟩,⟨(R u117 Z2780 117),(R (R Z7617 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4361 u62 62) u91 91) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1404,Z5571,Z1404,Z1404⟩,⟨Z2232,Z6904,Z2232,Z2232⟩,(R u121 Z2945 121)⟩,⟨⟨Z725,Z4692,Z725,Z725⟩,⟨(R u65 Z1694 65),(R (R (R Z5826 u62 62) u109 109) u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2407,(R Z7097 u94 94),Z2407,Z2407⟩,Z3339⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3692,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1098,(R (R (R Z5054 u62 62) u79 79) u126 126),Z1098,Z1098⟩,⟨Z1998,(R (R Z6348 u64 64) u128 128),Z1998,Z1998⟩,⟨(R u116 Z2699 116),(R Z7353 u94 94),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u68 Z371 68),Z3885,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1228 96),(R (R Z5338 u62 62) u126 126),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2100 57),(R (R Z6747 u64 64) u128 128),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2822 53),(R Z7688 u94 94),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u14 Z603 14),Z4472,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1469,(R (R Z5707 u62 62) u126 126),Z1469,Z1469⟩,⟨Z2252,Z6937,Z2252,Z2252⟩,(R u57 Z3002 57)⟩,⟨⟨Z859,(R Z4905 u79 79),Z859,Z859⟩,⟨Z1761,(R (R Z5866 u62 62) u126 126),Z1761,Z1761⟩,⟨Z2425,Z7155,Z2425,Z2425⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3739,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1128 u94 94),(R Z5107 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2023,(R (R Z6446 u64 64) u128 128),Z2023,Z2023⟩,⟨(R u53 Z2721 53),(R (R Z7443 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4132 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1302,(R (R Z5413 u62 62) u126 126),Z1302,Z1302⟩,⟨Z2166,Z6790,Z2166,Z2166⟩,⟨(R (R Z2884 u52 52) u64 64),(R Z7736 u94 94),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4558 u109 109),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u14 Z1517 14),Z5737,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2278,(R Z6998 u94 94),Z2278,Z2278⟩,Z3068⟩,⟨⟨Z917,(R Z4936 u79 79),Z917,Z917⟩,⟨(R u4 Z1822 4),Z6042,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u46 Z2465 46),Z7196,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3527⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30484 ok30484)
