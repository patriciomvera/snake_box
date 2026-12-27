import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s29500 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 86865042718727) (lf 855787294299766820) (lf 90117)) (node (lf 1351717) (lf 86868935213086) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 102262098362426) (lf 15638012101) (lf 15638012101)) (node (lf 16040911023) (lf 122059750137936) (lf 16040911023) (lf 16040911023))) (node (node (lf 1384593) (lf 8926511158) (lf 122059750867024) (lf 1384593)) (node (lf 12550758539) (lf 981879282806997036) (lf 12550758539) (lf 12550758539)) (node (lf 14027391120) (lf 119854284406874) (lf 14027391120) (lf 14027391120)) (node (lf 1711436586065756268) (lf 120958896668684) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 11879456909) (lf 1035953267681312868) (lf 11879456909) (lf 11879456909)) (node (lf 11879686313) (lf 963865984212058158) (lf 11879686313) (lf 11879686313)) (node (lf 1777817) (lf 1022401787740766228) (lf 1777817) (lf 1777817)) (node (lf 3309873) (lf 999907978457432078) (lf 3309873) (lf 3309873))) (node (node (lf 50031738707979) (lf 1026922976333217820) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015911243935) (lf 963872580610506806) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731273498697) (lf 1022435873809694758) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424613) (lf 846777895082197014) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597573) (lf 918828890909671468) (lf 7674674288259443916838) (lf 1597573)) (node (lf 56628540203047) (lf 8486340030305348829214) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679437) (lf 963882478765523020) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 7305550241306580729868) (lf 811059) (lf 811059))) (node (node (lf 11476787339) (lf 112158508154885) (lf 7969930296323065118788) (lf 11476787339)) (node (lf 103915460010125) (lf 918828890439909420) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564352149) (lf 126452293746784) (lf 14564352149) (lf 14564352149)) (node (lf 3293449) (lf 5682263785514463297550) (lf 3293449) (lf 3293449))) (node (node (lf 12013756563) (lf 9060728956) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930775) (lf 95665968349230) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224362949183415074970) (lf 1022407285433204758) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3506491) (lf 999883789603913748) (lf 3506491) (lf 3506491))) (node (node (lf 15944730714125) (lf 8456355868) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505150531) (lf 117654187327542) (lf 55530505150531) (lf 55530505150531)) (node (lf 892971) (lf 124807187726392) (lf 892971) (lf 892971)) (node (lf 3506545) (lf 990900779739562006) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1155205) (lf 95666571755566) (lf 855787295105073200) (lf 1155205)) (node (lf 7046766631) (lf 963857189998084126) (lf 7046766631) (lf 7046766631)) (node (lf 130306960662733) (lf 117655261069390) (lf 130306960662733) (lf 130306960662733)) (node (lf 7852564533) (lf 846759202713157644) (lf 7852564533) (lf 7852564533))) (node (node (lf 918813498284261508) (lf 8456355845) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91276186993368266130636814) (lf 94566322274348) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 47834326425623) (lf 1022401787203895308) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162391) (lf 6051225688587089690638) (lf 3162391) (lf 3162391))) (node (node (lf 84023517546408279848181766) (lf 94566456066076) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11585104751532957909034) (lf 102263037575220) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 811043) (lf 1022413882771505178) (lf 811043) (lf 811043)) (node (lf 3244363) (lf 1044938477575929876) (lf 3244363) (lf 3244363))) (node (node (lf 105014032031887) (lf 8322285596) (lf 105014032031887) (lf 105014032031887)) (node (lf 56630687899719) (lf 125352647884854) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859787) (lf 114361826566224) (lf 1859787) (lf 1859787)) (node (lf 3359103) (lf 7010555466210603302938) (lf 3359103) (lf 3359103)))) (node (node (node (lf 598023) (lf 8926511156) (lf 7674701319752812838968) (lf 598023)) (node (lf 15637881001) (lf 1035914784170360862) (lf 15637881001) (lf 15637881001)) (node (lf 12322920481182758518798) (lf 8456732750) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16577667257) (lf 846767998806310924) (lf 16577667257) (lf 16577667257))) (node (node (lf 783713206245908614) (lf 119855693922394) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8781442908838841073806) (lf 95663954509870) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798002144061571222) (lf 1022399588314824718) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227941) (lf 7010555459613533536270) (lf 3227941) (lf 3227941))) (node (node (lf 466969) (lf 102258474139676) (lf 466969) (lf 466969)) (node (lf 1564735) (lf 119854284357684) (lf 1564735) (lf 1564735)) (node (lf 1062975421309026468) (lf 1022413883442593828) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3293529) (lf 846761402407534614) (lf 3293529) (lf 3293529))) (node (node (lf 6509813785) (lf 774706005648179230) (lf 6509813785) (lf 6509813785)) (node (lf 4899528773) (lf 1026922976333381690) (lf 4899528773) (lf 4899528773)) (node (lf 7315497005) (lf 1044959920871243838) (lf 7315497005) (lf 7315497005)) (node (lf 117653515763719) (lf 7674701303260138422298) (lf 117653515763719) (lf 117653515763719))))) (node (node (node (node (lf 90119) (lf 963857187447488519) (lf 122058408493092) (lf 90119)) (node (lf 88253503491431971867082756) (lf 86866653528094) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 1026922977138868282) (lf 1663051) (lf 1663051)) (node (lf 13577312605488510992464) (lf 1044959922079203408) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1646761) (lf 102263507648570) (lf 127558114312296) (lf 1646761)) (node (lf 26941055082509) (lf 94566321930284) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151171) (lf 1026940569324912730) (lf 5839151171) (lf 5839151171)) (node (lf 1720444884832075838) (lf 990896381021896716) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1204243) (lf 125353252077668) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 8412697177994545545262) (lf 3691421747) (lf 3691421747)) (node (lf 1558312547386998810) (lf 1022418280415428628) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3408183) (lf 1044956069359321102) (lf 3408183) (lf 3408183))) (node (node (lf 102815008776331) (lf 102263037575196) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685090993) (lf 102263037575222) (lf 12685090993) (lf 12685090993)) (node (lf 62129454227529) (lf 1044959919260631078) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457383) (lf 855787293360242710) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597575) (lf 94566926254124) (lf 936852087726800934) (lf 1597575)) (node (lf 96218610196643) (lf 7896125284738862252062) (lf 96218610196643) (lf 96218610196643)) (node (lf 12248998395249496195084) (lf 981896877275037772) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023651) (lf 5682263784414951669772) (lf 2023651) (lf 2023651))) (node (node (lf 7453250302387237781643) (lf 112158642372615) (lf 8560226107782356140102) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 94566322126892) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564237461) (lf 1035953267077333092) (lf 14564237461) (lf 14564237461)) (node (lf 3244301) (lf 7010429358823966933006) (lf 3244301) (lf 3244301))) (node (node (lf 29139004465171) (lf 86868935032860) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 119852807667764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610245099679) (lf 1022421579084578838) (lf 122610245099679) (lf 122610245099679)) (node (lf 3350935) (lf 846773496901402644) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 117655261069340) (lf 2080595991) (lf 2080595991)) (node (lf 11953940561512800755716) (lf 117656200593462) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 811051) (lf 1022425979412856888) (lf 811051) (lf 811051)) (node (lf 3424627) (lf 8560226081394077073430) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1105927) (lf 95666438127662) (lf 122058408591408) (lf 1105927)) (node (lf 3825606697) (lf 981871587702292510) (lf 3825606697) (lf 3825606697)) (node (lf 130305886822541) (lf 119855089664078) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523800631) (lf 990874390789013516) (lf 8523800631) (lf 8523800631))) (node (node (lf 25840603766799) (lf 117654187327493) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957943849737030778894) (lf 1026915281496997932) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122610110881943) (lf 1022418279878557708) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293463) (lf 7010456380421731205134) (lf 3293463) (lf 3293463))) (node (node (lf 7895918115861830975622) (lf 95665967710236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124557991190806554) (lf 112158642372660) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859747) (lf 1022421579353014298) (lf 1859747) (lf 1859747)) (node (lf 3359055) (lf 8560145015501272629268) (lf 3359055) (lf 3359055))) (node (node (lf 122606218043535) (lf 125352647884828) (lf 122606218043535) (lf 122606218043535)) (node (lf 98531217821732469624815622) (lf 126452293746742) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1663147) (lf 138003206340696) (lf 1663147) (lf 1663147)) (node (lf 3473791) (lf 7010591495007622332442) (lf 3473791) (lf 3473791)))) (node (node (node (lf 598041) (lf 8926117942) (lf 999913478834225208) (lf 598041)) (node (lf 3959791659) (lf 783720896786710572) (lf 3959791659) (lf 3959791659)) (node (lf 62127843434573) (lf 1035945568885276758) (lf 62127843434573) (lf 62127843434573)) (node (lf 15638143161) (lf 7674638245168773726220) (lf 15638143161) (lf 15638143161))) (node (node (lf 139279) (lf 119855693938778) (lf 139279) (lf 139279)) (node (lf 1450033) (lf 837765194645454894) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 1022408384407977998) (lf 1777753) (lf 1777753)) (node (lf 3227943) (lf 990893082621181966) (lf 3227943) (lf 3227943))) (node (node (lf 12416393367) (lf 119852807667740) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705583) (lf 7516979252) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798886) (lf 1022424878559035428) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440987) (lf 990876590483390486) (lf 3440987) (lf 3440987))) (node (node (lf 1297053187236364304) (lf 6862972508620426952734) (lf 1297053187236364304) (lf 1297053187236364304)) (node (lf 5436416069) (lf 102263037739066) (lf 5436416069) (lf 5436416069)) (node (lf 130307430383788) (lf 124809335308356) (lf 130307430383788) (lf 130307430383788)) (node (lf 9060483100) (lf 8560145018799807512602) (lf 9060483100) (lf 9060483100))))) (node (node (node (node (lf 155659) (lf 86869740339205) (lf 999913477492047908) (lf 155659)) (node (lf 125905692598437) (lf 1026907583170396190) (lf 125905692598437) (lf 125905692598437)) (node (lf 5167996939) (lf 1035930177198932026) (lf 5167996939) (lf 5167996939)) (node (lf 1007733) (lf 1044959922616074328) (lf 1007733) (lf 1007733))) (node (node (lf 1812045835) (lf 102262098051079) (lf 990906279982137406) (lf 1812045835)) (node (lf 97318390292645) (lf 837764095133827116) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 1035947769519194202) (lf 1728707) (lf 1728707)) (node (lf 3227907) (lf 7969885229540465754124) (lf 3227907) (lf 3227907))) (node (node (lf 1812127763) (lf 126452897923174) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 1035923578652721198) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350171) (lf 1022425976996937748) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211577) (lf 990874391325884436) (lf 3211577) (lf 3211577))) (node (node (lf 120409073868939) (lf 112157702848540) (lf 120409073868939) (lf 120409073868939)) (node (lf 104466222612656) (lf 112158642372662) (lf 104466222612656) (lf 104466222612656)) (node (lf 13282160193960214593576) (lf 1022424879364341808) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3391851) (lf 120958896750614) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335443) (lf 1026915282100977708) (lf 7674701309857208188966) (lf 1335443)) (node (lf 8486285992611741450374) (lf 1026907583170592798) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510062301387) (lf 112158508318796) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056403) (lf 7010429357724455305228) (lf 2056403) (lf 2056403))) (node (node (lf 42334217805837) (lf 126452763508814) (lf 999917878491414608) (lf 42334217805837)) (node (lf 1433647) (lf 963864886579478572) (lf 1433647) (lf 1433647)) (node (lf 118761350267028) (lf 126452159610982) (lf 118761350267028) (lf 118761350267028)) (node (lf 3211535) (lf 5682272792713718054926) (lf 3211535) (lf 3211535))) (node (node (lf 10182836929063844724740) (lf 837764092583575580) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772813337) (lf 8321941556) (lf 31339772813337) (lf 31339772813337)) (node (lf 14967062686) (lf 1022435872735952918) (lf 14967062686) (lf 14967062686)) (node (lf 3227973) (lf 7969822183543728963604) (lf 3227973) (lf 3227973))) (node (node (lf 4228112407) (lf 1026940568519524380) (lf 4228112407) (lf 4228112407)) (node (lf 15369543875) (lf 119855223881782) (lf 15369543875) (lf 15369543875)) (node (lf 1941731) (lf 138003474743352) (lf 1941731) (lf 1941731)) (node (lf 3219847) (lf 1044956069896192022) (lf 3219847) (lf 3219847)))) (node (node (node (lf 581639) (lf 125353251864628) (lf 999903582692556848) (lf 581639)) (node (lf 11879653543) (lf 86869740879902) (lf 11879653543) (lf 11879653543)) (node (lf 8707800064226900869260) (lf 8456503374) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023655) (lf 7010456379322219577356) (lf 2023655) (lf 2023655))) (node (node (lf 81605370723245044590043142) (lf 117656066375685) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131403519221927) (lf 94566456623148) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609976631447) (lf 1022424876948422668) (lf 122609976631447) (lf 122609976631447)) (node (lf 3391773) (lf 999883789201260558) (lf 3391773) (lf 3391773))) (node (node (lf 1253401) (lf 117653515960348) (lf 1253401) (lf 1253401)) (node (lf 105015911276699) (lf 8322138164) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076773038304280612) (lf 936833391532834842) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490127) (lf 999913476418306068) (lf 3490127) (lf 3490127))) (node (node (lf 999886538786652302) (lf 126452293746716) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 127008023060679) (lf 918836583800078394) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389533805) (lf 127558584074344) (lf 8389533805) (lf 8389533805)) (node (lf 94560953008133) (lf 855787293628678170) (lf 94560953008133) (lf 94560953008133)))) (node (node (node (lf 1253511) (lf 8926265398) (lf 891817192441036862) (lf 1253511)) (node (lf 11745468587) (lf 963864884029063212) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192781) (lf 1026938371106963542) (lf 62128917192781) (lf 62128917192781)) (node (lf 1007707) (lf 7010591487311040937996) (lf 1007707) (lf 1007707))) (node (node (lf 3288473613) (lf 9060614240) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672337) (lf 837765196658720814) (lf 62125695672337) (lf 62125695672337)) (node (lf 1549287205854838808) (lf 1022424877082640398) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3457325) (lf 120958896685070) (lf 3457325) (lf 3457325))) (node (node (lf 14564139161) (lf 7516635164) (lf 14564139161) (lf 14564139161)) (node (lf 69823216672799) (lf 125352647884852) (lf 69823216672799) (lf 69823216672799)) (node (lf 128108608413863) (lf 1044959919126413348) (lf 128108608413863) (lf 128108608413863)) (node (lf 3318163) (lf 999889287296352278) (lf 3318163) (lf 3318163))) (node (node (lf 2617548835) (lf 783713205037154334) (lf 2617548835) (lf 2617548835)) (node (lf 7047094345) (lf 963872583295090746) (lf 7047094345) (lf 7047094345)) (node (lf 7584211023) (lf 1022431477910601798) (lf 7584211023) (lf 7584211023)) (node (lf 9060614172) (lf 122060555894810) (lf 9060614172) (lf 9060614172))))) (node (node (node (node (lf 548899) (lf 86870345105438) (lf 846773498109362214) (lf 548899)) (node (lf 1026915284114751620) (lf 86869874753566) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698520779) (lf 102263038115898) (lf 14698520779) (lf 14698520779)) (node (lf 974947) (lf 127558584352872) (lf 974947) (lf 974947))) (node (node (lf 10403029131) (lf 102263037575175) (lf 999917877283455038) (lf 10403029131)) (node (lf 97318390243469) (lf 918828887218683948) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 125351842578528) (lf 14430134419) (lf 14430134419)) (node (lf 3178761) (lf 999913475881435148) (lf 3178761) (lf 3178761))) (node (node (lf 14161191059) (lf 9060728944) (lf 14161191059) (lf 14161191059)) (node (lf 11363716797751741530132) (lf 1026916381008625710) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 122610245001371) (lf 124809469132820) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359035) (lf 7010456383720266088468) (lf 3359035) (lf 3359035))) (node (node (lf 981886983952621706) (lf 119852807864348) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 13624729795) (lf 7516831798) (lf 13624729795) (lf 13624729795)) (node (lf 15638241449) (lf 124809335144496) (lf 15638241449) (lf 15638241449)) (node (lf 3375473) (lf 7969849206241004863510) (lf 3375473) (lf 3375473)))) (node (node (node (lf 106501) (lf 94566926483500) (lf 999913477626265638) (lf 106501)) (node (lf 1384489) (lf 86869874950174) (lf 1384489) (lf 1384489)) (node (lf 121509793849485) (lf 112158508449868) (lf 121509793849485) (lf 121509793849485)) (node (lf 1728691) (lf 999880490532110348) (lf 1728691) (lf 1728691))) (node (node (lf 81000834017453136398098436) (lf 8322138117) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 26941189316623) (lf 981879284283686956) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106587207) (lf 124807724097604) (lf 48934106587207) (lf 48934106587207)) (node (lf 3195157) (lf 7674521152677973508110) (lf 3195157) (lf 3195157))) (node (node (lf 47832447049751) (lf 94564442800156) (lf 47832447049751) (lf 47832447049751)) (node (lf 1405154423310975000) (lf 102261024309300) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1859683) (lf 138003608682518) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 936852086518841364) (lf 3162439) (lf 3162439))) (node (node (lf 34636696838159) (lf 119855223881756) (lf 34636696838159) (lf 34636696838159)) (node (lf 15369609413) (lf 8322285622) (lf 15369609413) (lf 15369609413)) (node (lf 1958115) (lf 124807321976894) (lf 1958115) (lf 1958115)) (node (lf 3441021) (lf 7010510430214329516058) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1630343) (lf 8926494772) (lf 936852088934760504) (lf 1630343)) (node (lf 12416524453) (lf 1026907584781385758) (lf 12416524453) (lf 12416524453)) (node (lf 44535523139655) (lf 126452159529038) (lf 44535523139655) (lf 44535523139655)) (node (lf 2023641) (lf 999883789067042828) (lf 2023641) (lf 2023641))) (node (node (lf 96217938911371) (lf 117656200593413) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105872015) (lf 95665028235310) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804653068439) (lf 124809334849548) (lf 135804653068439) (lf 135804653068439)) (node (lf 3244321) (lf 846767998940528654) (lf 3244321) (lf 3244321))) (node (node (lf 5972893719) (lf 126450682724380) (lf 5972893719) (lf 5972893719)) (node (lf 9224218816401005428890) (lf 117655261069364) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 128108474179749) (lf 124809469181978) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473751) (lf 1044956069761974292) (lf 3473751) (lf 3473751))) (node (node (lf 8191210140077751713934) (lf 774706000816341022) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486466154191170060422) (lf 918836586887086138) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693645) (lf 1022435875420307518) (lf 7315693645) (lf 7315693645)) (node (lf 9060139036) (lf 122058408411162) (lf 9060139036) (lf 9060139036)))) (node (node (node (lf 1253509) (lf 8926396470) (lf 936857586761334854) (lf 1253509)) (node (lf 11745452195) (lf 94566321913900) (lf 11745452195) (lf 11745452195)) (node (lf 14027423944) (lf 117656066588758) (lf 14027423944) (lf 14027423944)) (node (lf 1711436586065756268) (lf 999900281741705228) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5436219409) (lf 8926511200) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914660876304) (lf 95663954706478) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1777879) (lf 124809334865934) (lf 1777879) (lf 1777879)) (node (lf 3178801) (lf 990896381156114446) (lf 3178801) (lf 3178801))) (node (node (lf 50029859676187) (lf 102259816349724) (lf 50029859676187) (lf 50029859676187)) (node (lf 11732696719070832476190) (lf 8322416692) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 9076843046387410583718) (lf 1022421580158320678) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490145) (lf 999890386807996438) (lf 3490145) (lf 3490145))) (node (node (lf 12013838499) (lf 86866653511710) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 981886981670387770) (lf 14564270279) (lf 14564270279)) (node (lf 7449927727) (lf 138003609075782) (lf 7449927727) (lf 7449927727)) (node (lf 8455946245) (lf 8560081973902582349860) (lf 8455946245) (lf 8455946245)))))) (node (node (node (node (node (lf 155653) (lf 918821194462494750) (lf 936852087592583204) (lf 155653)) (node (lf 29140078338083) (lf 86869740519454) (lf 29140078338083) (lf 29140078338083)) (node (lf 14564335817) (lf 102262903668794) (lf 14564335817) (lf 14564335817)) (node (lf 16040902830) (lf 124809469624400) (lf 16040902830) (lf 16040902830))) (node (node (lf 1646737) (lf 8456159239) (lf 120960776110168) (lf 1646737)) (node (lf 6862972516324592599178) (lf 94564442882092) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912656949392) (lf 119855089713242) (lf 114912656949392) (lf 114912656949392)) (node (lf 1720444884832141422) (lf 122058408296460) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14026940557) (lf 125353251962980) (lf 14026940557) (lf 14026940557)) (node (lf 11879686289) (lf 963865986091106350) (lf 11879686289) (lf 11879686289)) (node (lf 1794139) (lf 1022407285298987028) (lf 1794139) (lf 1794139)) (node (lf 3424565) (lf 990906276760911886) (lf 3424565) (lf 3424565))) (node (node (lf 85232590831888008332066826) (lf 1035930175722176540) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564861) (lf 102261024309302) (lf 1564861) (lf 1564861)) (node (lf 57731273498665) (lf 124809335062566) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457381) (lf 7674674279463350894614) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1138823) (lf 918828887084204039) (lf 8560118003799113007142) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 837756399626174494) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921869) (lf 963882478899740748) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 7674485122781442850828) (lf 679987) (lf 679987))) (node (node (lf 13624270987) (lf 112159112527948) (lf 8560226106682844512324) (lf 13624270987)) (node (lf 130304812884109) (lf 981879282807193644) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832787605) (lf 8322416736) (lf 14832787605) (lf 14832787605)) (node (lf 3326217) (lf 6124985643284297842702) (lf 3326217) (lf 3326217))) (node (node (lf 14161240211) (lf 86864908501020) (lf 14161240211) (lf 14161240211)) (node (lf 31339772698647) (lf 102258474139700) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956382669815962) (lf 1022408384944848918) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522875) (lf 7231862348601457147924) (lf 3522875) (lf 3522875))) (node (node (lf 1946329101) (lf 981902372551442460) (lf 1946329101) (lf 1946329101)) (node (lf 11953832472922519257092) (lf 1035945568885194806) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 909387) (lf 138001327259704) (lf 909387) (lf 909387)) (node (lf 3539313) (lf 999907978994302998) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1220741) (lf 963865986695086126) (lf 936852088397889584) (lf 1220741)) (node (lf 3288670245) (lf 963857190132301854) (lf 3288670245) (lf 3288670245)) (node (lf 121510062301325) (lf 117656066375758) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023543) (lf 7010438364923710062604) (lf 2023543) (lf 2023543))) (node (node (lf 918828891447050372) (lf 8926511182) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91277957943850287122169894) (lf 94566456492076) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12618104419557713788998) (lf 1022407284762116108) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3211543) (lf 6125012664882062114830) (lf 3211543) (lf 3211543))) (node (node (lf 118208171548823) (lf 95661135872028) (lf 118208171548823) (lf 118208171548823)) (node (lf 11585104751532957909018) (lf 963882476215304244) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876195) (lf 1022418280818081818) (lf 1876195) (lf 1876195)) (node (lf 3391821) (lf 7674701299961603538964) (lf 3391821) (lf 3391821))) (node (node (lf 122606218076303) (lf 8456503324) (lf 122606218076303) (lf 122606218076303)) (node (lf 56630151012419) (lf 125352782102582) (lf 56630151012419) (lf 56630151012419)) (node (lf 1859755) (lf 124808529936464) (lf 1859755) (lf 1859755)) (node (lf 3383707) (lf 7969786158045244817434) (lf 3383707) (lf 3383707)))) (node (node (node (lf 204817) (lf 8456142855) (lf 7969849224932702535736) (lf 204817)) (node (lf 8560118009301034123428) (lf 86869741010974) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12322920480632667160590) (lf 981902372954128470) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1908953) (lf 7969741114352389636108) (lf 1908953) (lf 1908953))) (node (node (lf 783713206178758790) (lf 119855089664007) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781505959783715651726) (lf 1026916379263418414) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076770979996205891734) (lf 1022401787338113038) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3309861) (lf 7305703364793423233038) (lf 3309861) (lf 3309861))) (node (node (lf 729113) (lf 112155286749212) (lf 729113) (lf 729113)) (node (lf 34638576148527) (lf 119855089664052) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 1022418281489170468) (lf 1892455) (lf 1892455)) (node (lf 3342681) (lf 7010456384819777716246) (lf 3342681) (lf 3342681))) (node (node (lf 6509813777) (lf 774706005782396958) (lf 6509813777) (lf 6509813777)) (node (lf 5436416071) (lf 1035930175722340410) (lf 5436416071) (lf 5436416071)) (node (lf 15906676941) (lf 1022425980218163268) (lf 15906676941) (lf 15906676941)) (node (lf 119852807454725) (lf 7969849208440028119066) (lf 119852807454725) (lf 119852807454725))))) (node (node (node (node (lf 155655) (lf 963857190736281630) (lf 7674701308757696561188) (lf 155655)) (node (lf 88255274378863047984037892) (lf 963857187447685150) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302231115) (lf 1026922977944174650) (lf 5302231115) (lf 5302231115)) (node (lf 13577312605488510992432) (lf 124809335472216) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7379454317793767374980) (lf 102263641866298) (lf 127558248530024) (lf 7379454317793767374980)) (node (lf 11068532859376786292772) (lf 94566456148012) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5839151123) (lf 1026940570130219098) (lf 5839151123) (lf 5839151123)) (node (lf 14093884496544902529086) (lf 999903580276637708) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1543675923) (lf 125353386295396) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 981880384600621102) (lf 3959857203) (lf 3959857203)) (node (lf 12765696388194831515674) (lf 124807187431444) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3424567) (lf 6789077440436839301140) (lf 3424567) (lf 3424567))) (node (node (lf 120407194820747) (lf 112155421147164) (lf 120407194820747) (lf 120407194820747)) (node (lf 1548473) (lf 963882476215304246) (lf 1548473) (lf 1548473)) (node (lf 62129454227497) (lf 1022418282294476848) (lf 62129454227497) (lf 62129454227497)) (node (lf 3228009) (lf 882808891124514838) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1204363) (lf 94567060471852) (lf 972880884745830438) (lf 1204363)) (node (lf 127005338443943) (lf 918821192918990878) (lf 127005338443943) (lf 127005338443943)) (node (lf 100344827885064449117683724) (lf 981896877409255500) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2023635) (lf 6051198665889813790732) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 6443089927) (lf 990910678565584966) (lf 1155085)) (node (lf 8707709976289488486540) (lf 94566456344620) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832672917) (lf 125352647983204) (lf 14832672917) (lf 14832672917)) (node (lf 3260685) (lf 7969660050658608447502) (lf 3260685) (lf 3260685))) (node (node (lf 29139004497941) (lf 86869740339228) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730988573316399126) (lf 6442893364) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14967062742) (lf 1022424877619511318) (lf 14967062742) (lf 14967062742)) (node (lf 3547567) (lf 7010555462912068419604) (lf 3547567) (lf 3547567))) (node (node (lf 2080595983) (lf 117656066375708) (lf 2080595983) (lf 2080595983)) (node (lf 13490495683) (lf 119853210615862) (lf 13490495683) (lf 13490495683)) (node (lf 614443) (lf 1022431476971077688) (lf 614443) (lf 614443)) (node (lf 3252619) (lf 990910675344359446) (lf 3252619) (lf 3252619)))) (node (node (node (lf 122887) (lf 95666572345390) (lf 7305766433879904206896) (lf 122887)) (node (lf 7046832169) (lf 981871588507598878) (lf 7046832169) (lf 7046832169)) (node (lf 130306960629901) (lf 119855223881806) (lf 130306960629901) (lf 130306960629901)) (node (lf 7986798679) (lf 999881590043754508) (lf 7986798679) (lf 7986798679))) (node (node (lf 43433863667727) (lf 117656804655190) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524510351) (lf 1035922480617537580) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311441649815) (lf 124807187365900) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326231) (lf 7305604285601620901902) (lf 3326231) (lf 3326231))) (node (node (lf 963853893275631750) (lf 3624304668) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105016045559963) (lf 117653516173364) (lf 105016045559963) (lf 105016045559963)) (node (lf 64328477483077) (lf 1130507970409906202) (lf 64328477483077) (lf 64328477483077)) (node (lf 3408207) (lf 7674737328758622568468) (lf 3408207) (lf 3408207))) (node (node (lf 122608365592727) (lf 125352782102556) (lf 122608365592727) (lf 122608365592727)) (node (lf 98531217821735768226848774) (lf 8322416694) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224444023323630321834) (lf 15235514556) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3506559) (lf 7674674281662374150170) (lf 3506559) (lf 3506559)))) (node (node (node (lf 598057) (lf 9060335670) (lf 8560226100085774745656) (lf 598057)) (node (lf 3959808043) (lf 6862972516317008347180) (lf 3959808043) (lf 3959808043)) (node (lf 62127843434569) (lf 117655261151318) (lf 62127843434569) (lf 62127843434569)) (node (lf 135255501242552) (lf 7969786150348663422988) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 3288473615) (lf 119855223881735) (lf 3288473615) (lf 3288473615)) (node (lf 62125695688749) (lf 8412553062806469427246) (lf 62125695688749) (lf 62125695688749)) (node (lf 53332287348809) (lf 1022413881966198798) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260711) (lf 855787292823371790) (lf 3260711) (lf 3260711))) (node (node (lf 14563877015) (lf 6442893340) (lf 14563877015) (lf 14563877015)) (node (lf 69823216705567) (lf 8322285620) (lf 69823216705567) (lf 69823216705567)) (node (lf 108203214782563297027211302) (lf 1022425978070679588) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473755) (lf 999883789738131478) (lf 3473755) (lf 3473755))) (node (node (lf 10625756948515482959888) (lf 7895990176750040891422) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 5973286981) (lf 963872581281824826) (lf 5973286981) (lf 5973286981)) (node (lf 1957999) (lf 124809469526084) (lf 1957999) (lf 1957999)) (node (lf 125351036682245) (lf 999907979262738458) (lf 125351036682245) (lf 125351036682245))))) (node (node (node (node (lf 286731) (lf 86869740339207) (lf 990910676283883556) (lf 286731)) (node (lf 774711505958748292) (lf 1035914782559354910) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 6107553867) (lf 1035930177333149754) (lf 6107553867) (lf 6107553867)) (node (lf 958563) (lf 15235530972) (lf 958563) (lf 958563))) (node (node (lf 5033271307) (lf 102263507877946) (lf 999913479236878398) (lf 5033271307)) (node (lf 97318390292621) (lf 8412553061706957799468) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728659) (lf 119855089844314) (lf 1728659) (lf 1728659)) (node (lf 3416479) (lf 990900779068473356) (lf 3416479) (lf 3416479))) (node (node (lf 10134659219) (lf 8926494832) (lf 10134659219) (lf 10134659219)) (node (lf 102266595197074) (lf 95665028595758) (lf 102266595197074) (lf 102266595197074)) (node (lf 121510733439131) (lf 1022431474555158548) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227961) (lf 999881590580625428) (lf 3227961) (lf 3227961))) (node (node (lf 837756402512576650) (lf 112158508154908) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4765294659) (lf 117653516173366) (lf 4765294659) (lf 4765294659)) (node (lf 15638257893) (lf 1022425978875985968) (lf 15638257893) (lf 15638257893)) (node (lf 3457387) (lf 122058408378390) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597587) (lf 1035922479140667399) (lf 7969849215037097885734) (lf 1597587)) (node (lf 1035920284480454790) (lf 1035914782559551518) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724082829) (lf 112158642536524) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056371) (lf 7674512144379207122956) (lf 2056371) (lf 2056371))) (node (node (lf 80999653353768227677749252) (lf 8926396494) (lf 8560262142076933308496) (lf 80999653353768227677749252)) (node (lf 26941189349415) (lf 963864886713696300) (lf 26941189349415) (lf 26941189349415)) (node (lf 120960373522580) (lf 126452293828710) (lf 120960373522580) (lf 120960373522580)) (node (lf 3244303) (lf 6124994650483552600078) (lf 3244303) (lf 3244303))) (node (node (lf 10182836931263069331460) (lf 94563234840604) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11511025036863824265240) (lf 8456159284) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14967029918) (lf 124809334931478) (lf 14967029918) (lf 14967029918)) (node (lf 3260741) (lf 990893083023835156) (lf 3260741) (lf 3260741))) (node (node (lf 4228112399) (lf 1035947767908483100) (lf 4228112399) (lf 4228112399)) (node (lf 13758963909) (lf 125351037239350) (lf 13758963909) (lf 13758963909)) (node (lf 2056429) (lf 124809469427768) (lf 2056429) (lf 2056429)) (node (lf 3375485) (lf 1044957169407819798) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1171591) (lf 125353386082356) (lf 999913478297354288) (lf 1171591)) (node (lf 12416524455) (lf 86869875097630) (lf 12416524455) (lf 12416524455)) (node (lf 8707854109071898132620) (lf 125352647884878) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023639) (lf 7674539165976971395084) (lf 2023639) (lf 2023639))) (node (node (lf 87420906365067) (lf 117656670666838) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015240155279) (lf 94566456721452) (lf 105015240155279) (lf 105015240155279)) (node (lf 118211661586583) (lf 1022425976460066828) (lf 118211661586583) (lf 118211661586583)) (node (lf 3490077) (lf 6493992582353198022670) (lf 3490077) (lf 3490077))) (node (node (lf 1677910037) (lf 119852807651356) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029098) (lf 8456355892) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076771388835266596) (lf 1022431474957811738) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244369) (lf 990910675210141716) (lf 3244369) (lf 3244369))) (node (node (lf 999903581552459926) (lf 8322416668) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 127008023044291) (lf 918836585008037946) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194637) (lf 1022424880303865918) (lf 7584194637) (lf 7584194637)) (node (lf 8925904924) (lf 936852086921494554) (lf 8925904924) (lf 8925904924)))) (node (node (node (lf 1384583) (lf 6442893319) (lf 120959031279678) (lf 1384583)) (node (lf 11611234467) (lf 94564442865708) (lf 11611234467) (lf 11611234467)) (node (lf 62128917192777) (lf 1026938371241181270) (lf 62128917192777) (lf 62128917192777)) (node (lf 1007675) (lf 7674674273965792755724) (lf 1007675) (lf 1007675))) (node (node (lf 5435957261) (lf 8926494816) (lf 5435957261) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 918829987938271278) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691792317210438467608) (lf 1022425976594284558) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3506477) (lf 122058408312846) (lf 3506477) (lf 3506477))) (node (node (lf 972878684850667668) (lf 8321941532) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 69823216607263) (lf 125352782102580) (lf 69823216607263) (lf 69823216607263)) (node (lf 131407143297191) (lf 1022413883576811558) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375457) (lf 846767999477399574) (lf 3375457) (lf 3375457))) (node (node (lf 87650737709102135901454371) (lf 86865042898974) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 7047159881) (lf 981886979791339578) (lf 7047159881) (lf 7047159881)) (node (lf 7584210991) (lf 1022435875957178438) (lf 7584210991) (lf 7584210991)) (node (lf 8321728517) (lf 1044956070164627482) (lf 8321728517) (lf 8321728517))))) (node (node (node (node (lf 77978150488493595035746308) (lf 86869874556935) (lf 990888686185218086) (lf 77978150488493595035746308)) (node (lf 1026915284316102788) (lf 7896044219945569435678) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 13758980235) (lf 112158508171340) (lf 13758980235) (lf 13758980235)) (node (lf 974931) (lf 138004280361064) (lf 974931) (lf 974931))) (node (node (lf 11476770955) (lf 112159246368844) (lf 122060556189758) (lf 11476770955)) (node (lf 130304007577765) (lf 918828888426643500) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569923) (lf 125352647884896) (lf 14698569923) (lf 14698569923)) (node (lf 3211529) (lf 990910674673270796) (lf 3211529) (lf 3211529))) (node (node (lf 10403111059) (lf 8456732677) (lf 10403111059) (lf 10403111059)) (node (lf 11363716796102272647188) (lf 1035923580263383086) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224371956933029675210) (lf 138003608666132) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391803) (lf 7674539170375017906196) (lf 3391803) (lf 3391803))) (node (node (lf 981886983751221386) (lf 6443089948) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161600707) (lf 8322138166) (lf 14161600707) (lf 14161600707)) (node (lf 1049465172316979368) (lf 138003474677808) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3408241) (lf 990896381692985366) (lf 3408241) (lf 3408241)))) (node (node (node (lf 172037) (lf 94566926499884) (lf 846777896827027504) (lf 172037)) (node (lf 2751782949) (lf 8043744273325080887326) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301381) (lf 112158642667596) (lf 121510062301381) (lf 121510062301381)) (node (lf 1126035161941164210) (lf 5682272791614206427148) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 112711552835723) (lf 8926494798) (lf 112711552835723) (lf 112711552835723)) (node (lf 61026184060967) (lf 981879285088993324) (lf 61026184060967) (lf 61026184060967)) (node (lf 48934106587159) (lf 1022395190134030348) (lf 48934106587159) (lf 48934106587159)) (node (lf 3277077) (lf 7969669057857863204878) (lf 3277077) (lf 3277077))) (node (node (lf 84022336846697872777953286) (lf 1035922479140667420) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1515689) (lf 1035930175722176564) (lf 1515689) (lf 1515689)) (node (lf 827491) (lf 1044959918186889238) (lf 827491) (lf 827491)) (node (lf 3211591) (lf 972880883537870868) (lf 3211591) (lf 3211591))) (node (node (lf 87421577519247) (lf 125351037239324) (lf 87421577519247) (lf 87421577519247)) (node (lf 8412634141899923931268) (lf 8456503350) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056431) (lf 138001461510206) (lf 2056431) (lf 2056431)) (node (lf 3473789) (lf 7969741122048971030554) (lf 3473789) (lf 3473789)))) (node (node (node (lf 139271) (lf 8321925127) (lf 972880885953790008) (lf 139271)) (node (lf 15637749925) (lf 1026907584915603486) (lf 15637749925) (lf 15637749925)) (node (lf 44535523106831) (lf 126452293746766) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023609) (lf 6789140486433576091660) (lf 2023609) (lf 2023609))) (node (node (lf 6420178585566483398790) (lf 117656670683222) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384938639) (lf 95665967759406) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116066455) (lf 124809469067276) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277089) (lf 990883187016384526) (lf 3277089) (lf 3277089))) (node (node (lf 204821) (lf 7516618780) (lf 204821) (lf 204821)) (node (lf 9224227823600260169882) (lf 117656066375732) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1062977070778040516) (lf 138003608715290) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3178841) (lf 6051225692985136201750) (lf 3178841) (lf 3178841))) (node (node (lf 2080612377) (lf 774706000950558750) (lf 2080612377) (lf 2080612377)) (node (lf 1035945575462789254) (lf 918836587021303866) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7315693613) (lf 124809335259198) (lf 7315693613) (lf 7315693613)) (node (lf 5234720773) (lf 1044938477978583066) (lf 5234720773) (lf 5234720773)))) (node (node (node (lf 1384581) (lf 7516635143) (lf 120959568150598) (lf 1384581)) (node (lf 12550791339) (lf 837764092583657516) (lf 12550791339) (lf 12550791339)) (node (lf 114912656949392) (lf 117656200806486) (lf 114912656949392) (lf 114912656949392)) (node (lf 1711436586065756268) (lf 855787292689154060) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 9731956877) (lf 8456503303) (lf 9731956877) (lf 9731956877)) (node (lf 11879702701) (lf 95665028448302) (lf 11879702701) (lf 11879702701)) (node (lf 14564384969) (lf 138003474399246) (lf 14564384969) (lf 14564384969)) (node (lf 3211569) (lf 999903580410855438) (lf 3211569) (lf 3211569))) (node (node (lf 32437539397651) (lf 963872580610506780) (lf 32437539397651) (lf 32437539397651)) (node (lf 12819325103) (lf 8456634420) (lf 12819325103) (lf 12819325103)) (node (lf 9076870067985174806694) (lf 1022424878693253158) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3514795) (lf 846773497035620374) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 86867861471262) (lf 11476983971) (lf 11476983971)) (node (lf 15638012103) (lf 981886981804605498) (lf 15638012103) (lf 15638012103)) (node (lf 8523735119) (lf 1044959921408114758) (lf 8523735119) (lf 8523735119)) (node (lf 8455946247) (lf 846777896021721124) (lf 8455946247) (lf 8455946247)))))) (node (node (node (node (node (lf 286725) (lf 86870478929950) (lf 972880884611612708) (lf 286725)) (node (lf 55528894275619) (lf 86869874737182) (lf 55528894275619) (lf 55528894275619)) (node (lf 15638077641) (lf 102263037886522) (lf 15638077641) (lf 15638077641)) (node (lf 62129722695761) (lf 122059750334544) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1384601) (lf 9060728886) (lf 122060287737944) (lf 1384601)) (node (lf 1417261) (lf 1026915279751790636) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 119855223930970) (lf 1728595) (lf 1728595)) (node (lf 14093884496544902529086) (lf 7674701295563557027852) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14027202705) (lf 125351842578439) (lf 14027202705) (lf 14027202705)) (node (lf 797232803100295312) (lf 963865986225324078) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1558312547387064394) (lf 1022408384810631188) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3473717) (lf 999917874062229518) (lf 3473717) (lf 3473717))) (node (node (lf 102815008776339) (lf 102262098051100) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564857) (lf 1026922976333217846) (lf 1564857) (lf 1564857)) (node (lf 62129454243913) (lf 138003474595878) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408231) (lf 7969822184643240591382) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1204359) (lf 963864887183458348) (lf 855787294433984550) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 837756400431480862) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 981896875395989580) (lf 44535388872717) (lf 44535388872717)) (node (lf 111830139851395718072385586) (lf 7969633027961332547596) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11476885643) (lf 112158508154887) (lf 8560262135479863541828) (lf 11476885643)) (node (lf 6936768500368374268044) (lf 94564443078700) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832836805) (lf 8456634464) (lf 14832836805) (lf 14832836805)) (node (lf 3178765) (lf 6493920524759159963662) (lf 3178765) (lf 3178765))) (node (node (lf 7748434236364146507923) (lf 86865042718748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 5234933812) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853197) (lf 1022418280549646358) (lf 14832853197) (lf 14832853197)) (node (lf 3162431) (lf 6789149498030877360148) (lf 3162431) (lf 3162431))) (node (node (lf 1279038238836817932) (lf 117654187327516) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681079912863791333380) (lf 117655261069366) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909355) (lf 1022421581366280248) (lf 909355) (lf 909355)) (node (lf 3359091) (lf 990906277297782806) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1351813) (lf 95666438012974) (lf 972880885416919088) (lf 1351813)) (node (lf 3825541157) (lf 981871586628550686) (lf 3825541157) (lf 3825541157)) (node (lf 130306960629957) (lf 117656200593486) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523800679) (lf 7674521151578461880332) (lf 8523800679) (lf 8523800679))) (node (node (lf 918828891648401540) (lf 8456355847) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91277957880799342247591950) (lf 1026915280557473836) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12618104419007622332438) (lf 1022408384273760268) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227927) (lf 6789095451536813932558) (lf 3227927) (lf 3227927))) (node (node (lf 118208171532435) (lf 95665028186140) (lf 118208171532435) (lf 118208171532435)) (node (lf 11585104751532957843482) (lf 112157702848564) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892579) (lf 124807187480602) (lf 1892579) (lf 1892579)) (node (lf 3457357) (lf 990896381558767636) (lf 3457357) (lf 3457357))) (node (node (lf 122608365592731) (lf 1035953265466703900) (lf 122608365592731) (lf 122608365592731)) (node (lf 56630687948871) (lf 126451354222646) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056395) (lf 138002669469776) (lf 2056395) (lf 2056395)) (node (lf 3408255) (lf 990888685379911706) (lf 3408255) (lf 3408255)))) (node (node (node (lf 335889) (lf 9060728884) (lf 990896383974686776) (lf 335889)) (node (lf 1400875) (lf 86869875228702) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 981902374833176662) (lf 1712209) (lf 1712209)) (node (lf 1908921) (lf 846773496364531724) (lf 1908921) (lf 1908921))) (node (node (lf 1187857) (lf 119855828140122) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715618958) (lf 95665833558062) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076798002144061472918) (lf 1130488178395004942) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162407) (lf 7674638246268285353998) (lf 3162407) (lf 3162407))) (node (node (lf 5973155865) (lf 5234933788) (lf 5973155865) (lf 5973155865)) (node (lf 34638576148511) (lf 119855223881780) (lf 34638576148511) (lf 34638576148511)) (node (lf 57731273252903) (lf 124807187562532) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359067) (lf 7674539171474529533974) (lf 3359067) (lf 3359067))) (node (node (lf 6509797401) (lf 783713200071098398) (lf 6509797401) (lf 6509797401)) (node (lf 5973286983) (lf 102262098214970) (lf 5973286983) (lf 5973286983)) (node (lf 15906676909) (lf 1022431477776384068) (lf 15906676909) (lf 15906676909)) (node (lf 119852807454727) (lf 990896381961420826) (lf 119852807454727) (lf 119852807454727))))) (node (node (node (node (lf 286727) (lf 86868935032839) (lf 7969849213937586257956) (lf 286727)) (node (lf 95119098552483) (lf 981871586225602590) (lf 95119098552483) (lf 95119098552483)) (node (lf 5167996995) (lf 1026922978078392378) (lf 5167996995) (lf 5167996995)) (node (lf 13577312605488510795824) (lf 124809469689944) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1138699) (lf 1026922978548154426) (lf 990900782423916606) (lf 1138699)) (node (lf 11068532859376786292748) (lf 837764093925867564) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1761491) (lf 1026940570264436826) (lf 1761491) (lf 1761491)) (node (lf 3162371) (lf 8560145011103226118156) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 126451354222599) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 981880384734838830) (lf 3959873587) (lf 3959873587)) (node (lf 122610379350227) (lf 1022421578950361108) (lf 122610379350227) (lf 122610379350227)) (node (lf 3473719) (lf 7674521155976508391444) (lf 3473719) (lf 3473719))) (node (node (lf 120409073901723) (lf 963882476215304220) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548465) (lf 112156629106742) (lf 1548465) (lf 1548465)) (node (lf 13282128667113555558440) (lf 124807187660848) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3309929) (lf 936852086653059094) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1335435) (lf 1026915281966759980) (lf 120958896881702) (lf 1335435)) (node (lf 127005338427555) (lf 918821193724297246) (lf 127005338427555) (lf 127005338427555)) (node (lf 12249124497688531386380) (lf 1035940071327137868) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2023603) (lf 6493920523659648335884) (lf 2023603) (lf 2023603))) (node (node (lf 42333143932939) (lf 9060483150) (lf 999917877820325958) (lf 42333143932939)) (node (lf 8707709974640019669132) (lf 963864884700430380) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 120960776290500) (lf 125352782200932) (lf 120960776290500) (lf 120960776290500)) (node (lf 3293453) (lf 990873291411587086) (lf 3293453) (lf 3293453))) (node (node (lf 83417800140907063963435012) (lf 86869874556956) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515577) (lf 125351036895284) (lf 1515577) (lf 1515577)) (node (lf 122610177982622) (lf 1022425977131155478) (lf 122610177982622) (lf 122610177982622)) (node (lf 3178821) (lf 990888684977258516) (lf 3178821) (lf 3178821))) (node (node (lf 4228112411) (lf 117656200593436) (lf 4228112411) (lf 4228112411)) (node (lf 13758931139) (lf 1026940568519524406) (lf 13758931139) (lf 13758931139)) (node (lf 109412288176133264657432618) (lf 1022435875017654328) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3449251) (lf 999917874599100438) (lf 3449251) (lf 3449251)))) (node (node (node (lf 188423) (lf 9060139060) (lf 7969849220534656024624) (lf 188423)) (node (lf 7046897705) (lf 981871588641816606) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898132676) (lf 7516979278) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986798647) (lf 6493947545257412608012) (lf 7986798647) (lf 7986798647))) (node (node (lf 81604190059559036492267526) (lf 117655261069317) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015240155303) (lf 1035922480751755308) (lf 105015240155303) (lf 105015240155303)) (node (lf 135804250415255) (lf 138001326899212) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162395) (lf 7969687072256372719630) (lf 3162395) (lf 3162395))) (node (node (lf 963857191877664902) (lf 112155286732828) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 103916399648923) (lf 6443089972) (lf 103916399648923) (lf 103916399648923)) (node (lf 57731139018789) (lf 1022424877887946778) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440975) (lf 990900779605344276) (lf 3440975) (lf 3440975))) (node (node (lf 122608365592719) (lf 126451354222620) (lf 122608365592719) (lf 122608365592719)) (node (lf 118210990497987) (lf 8456634422) (lf 118210990497987) (lf 118210990497987)) (node (lf 1941613) (lf 15235530940) (lf 1941613) (lf 1941613)) (node (lf 3539327) (lf 990893083426488346) (lf 3539327) (lf 3539327)))) (node (node (node (lf 79791760605869320014184452) (lf 117656670355510) (lf 990910677626060856) (lf 79791760605869320014184452)) (node (lf 3959775267) (lf 783720901484331052) (lf 3959775267) (lf 3959775267)) (node (lf 62128917192783) (lf 117656066457686) (lf 62128917192783) (lf 62128917192783)) (node (lf 1024123) (lf 990888684440387596) (lf 1024123) (lf 1024123))) (node (node (lf 5435957263) (lf 126450683084807) (lf 5435957263) (lf 5435957263)) (node (lf 62125695688745) (lf 837765195719196718) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332287348761) (lf 1022418280012775438) (lf 53332287348761) (lf 53332287348761)) (node (lf 3375405) (lf 936852086116188174) (lf 3375405) (lf 3375405))) (node (node (lf 12416393365) (lf 125351036895260) (lf 12416393365) (lf 12416393365)) (node (lf 34638307647519) (lf 8456503348) (lf 34638307647519) (lf 34638307647519)) (node (lf 131407277777095) (lf 124809335046180) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490139) (lf 846766899965755414) (lf 3490139) (lf 3490139))) (node (node (lf 1297089471254298640) (lf 783713203023888414) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 7047028805) (lf 8486466146488078221370) (lf 7047028805) (lf 7047028805)) (node (lf 7584211047) (lf 138003609059396) (lf 7584211047) (lf 7584211047)) (node (lf 125351036682247) (lf 990906277566218266) (lf 125351036682247) (lf 125351036682247))))) (node (node (node (node (lf 548875) (lf 86870479306782) (lf 122060555976740) (lf 548875)) (node (lf 8412490009117514285188) (lf 86868935229470) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99739700883462732043010058) (lf 102262903799866) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958547) (lf 16846143708) (lf 958547) (lf 958547))) (node (node (lf 1812062219) (lf 102263037575173) (lf 8560226103384309628990) (lf 1812062219)) (node (lf 103915460059277) (lf 837764097012875308) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698602707) (lf 119855224062042) (lf 14698602707) (lf 14698602707)) (node (lf 3514795) (lf 7969930265536739541004) (lf 3514795) (lf 3514795))) (node (node (lf 10403094675) (lf 8926511216) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 95665833902126) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733373595) (lf 1022435872601735188) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277113) (lf 6493947549655459119124) (lf 3277113) (lf 3277113))) (node (node (lf 981871590588432522) (lf 112158642372636) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13356277955) (lf 6443089974) (lf 13356277955) (lf 13356277955)) (node (lf 15638257833) (lf 1022431476434206768) (lf 15638257833) (lf 15638257833)) (node (lf 3506539) (lf 1044938477710147606) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1597603) (lf 94566926385196) (lf 990896382766727206) (lf 1597603)) (node (lf 1035923583082487942) (lf 86868935426078) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 121509793849541) (lf 1026932873548824652) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859795) (lf 7969660049559096819724) (lf 1859795) (lf 1859795))) (node (node (lf 81000833945388945089052676) (lf 7516831751) (lf 122060556337232) (lf 81000833945388945089052676)) (node (lf 26941189349391) (lf 981879283209945132) (lf 26941189349391) (lf 26941189349391)) (node (lf 120960776175764) (lf 126452293927014) (lf 120960776175764) (lf 120960776175764)) (node (lf 3260687) (lf 846759202847375374) (lf 3260687) (lf 3260687))) (node (node (lf 10268876947) (lf 963864884028997660) (lf 10268876947) (lf 10268876947)) (node (lf 11511025036863824265240) (lf 918836583665713204) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510288977) (lf 138003474464790) (lf 6510288977) (lf 6510288977)) (node (lf 3293509) (lf 999900282278576148) (lf 3293509) (lf 3293509))) (node (node (lf 17044242358287) (lf 119854284357660) (lf 17044242358287) (lf 17044242358287)) (node (lf 125907840344261) (lf 126450683084854) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941707) (lf 138003608961080) (lf 1941707) (lf 1941707)) (node (lf 3391869) (lf 7010501423015074758682) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1237127) (lf 8926396468) (lf 1044957171152650288) (lf 1237127)) (node (lf 15637749927) (lf 8486529181489698734110) (lf 15637749927) (lf 15637749927)) (node (lf 8707854107422429315212) (lf 125352782102606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577781975) (lf 7969687071156861091852) (lf 16577781975) (lf 16577781975))) (node (node (lf 96216999387275) (lf 117656066375687) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403519221903) (lf 95661135921198) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804653068487) (lf 1022431474018287628) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178785) (lf 7305649321597894688782) (lf 3178785) (lf 3178785))) (node (node (lf 204823) (lf 6442876956) (lf 204823) (lf 204823)) (node (lf 9224227824150620029082) (lf 981902372551442484) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 130307766132933) (lf 1022435873004388378) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342673) (lf 999917874464882708) (lf 3342673) (lf 3342673))) (node (node (lf 999903581552459918) (lf 8456634396) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 963880284776317062) (lf 8486421110491804434490) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584194605) (lf 1022425979815510078) (lf 7584194605) (lf 7584194605)) (node (lf 3489890311) (lf 972880883940524058) (lf 3489890311) (lf 3489890311)))) (node (node (node (lf 1646727) (lf 9060483126) (lf 122058542907454) (lf 1646727)) (node (lf 12550774955) (lf 1026915279751774252) (lf 12550774955) (lf 12550774955)) (node (lf 101553310987325458780586000) (lf 1035945570361720918) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056411) (lf 7969822179145682452492) (lf 2056411) (lf 2056411))) (node (node (lf 401425) (lf 8322285575) (lf 401425) (lf 401425)) (node (lf 91882494582086001678942224) (lf 918829989817319470) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1549291054346862616) (lf 1022431474152505358) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3522861) (lf 7674701296663068655630) (lf 3522861) (lf 3522861))) (node (node (lf 1269787) (lf 8456159260) (lf 1269787) (lf 1269787)) (node (lf 11732412989545260630046) (lf 126451354222644) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9076870068535266394310) (lf 1022418281623388198) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408225) (lf 7674593214670058078230) (lf 3408225) (lf 3408225))) (node (node (lf 11208532131) (lf 837756396002246686) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 8486484160886587736122) (lf 13490512069) (lf 13490512069)) (node (lf 8523735143) (lf 124809335324742) (lf 8523735143) (lf 8523735143)) (node (lf 8321728519) (lf 846768000416923684) (lf 8321728519) (lf 8321728519))))) (node (node (node (node (lf 1204357) (lf 86870479323166) (lf 8560081975002093977638) (lf 1204357)) (node (lf 1368103) (lf 8043618172535514284062) (lf 1368103) (lf 1368103)) (node (lf 14698504387) (lf 112158642389068) (lf 14698504387) (lf 14698504387)) (node (lf 974899) (lf 6493893502061884063756) (lf 974899) (lf 974899))) (node (node (lf 13624254603) (lf 112159112429644) (lf 1044956072580546622) (lf 13624254603)) (node (lf 103915728511117) (lf 918828889500385324) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569875) (lf 125352782102624) (lf 14698569875) (lf 14698569875)) (node (lf 3227913) (lf 999917873928011788) (lf 3227913) (lf 3227913))) (node (node (lf 12013723795) (lf 8926511228) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796951) (lf 95665834033198) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029675162) (lf 1044959918052671508) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440955) (lf 7969687075554907602964) (lf 3440955) (lf 3440955))) (node (node (lf 1946378261) (lf 7516831772) (lf 1946378261) (lf 1946378261)) (node (lf 8338874188302428700867) (lf 8456355894) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909421) (lf 124809469362224) (lf 909421) (lf 909421)) (node (lf 3457393) (lf 999903580947726358) (lf 3457393) (lf 3457393)))) (node (node (node (lf 303109) (lf 94566456066055) (lf 999900284157624368) (lf 303109)) (node (lf 3288670247) (lf 963857188119035934) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323589) (lf 112158642765900) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389566565) (lf 6051207673089068548108) (lf 8389566565) (lf 8389566565))) (node (node (lf 112711552868493) (lf 8322138119) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637904994319) (lf 1035922479141093420) (lf 34637904994319) (lf 34637904994319)) (node (lf 48934106488855) (lf 1022398488668962828) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293461) (lf 990874390923231246) (lf 3293461) (lf 3293461))) (node (node (lf 84023517438318590189256710) (lf 94565516541980) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515673) (lf 102262098051124) (lf 1515673) (lf 1515673)) (node (lf 843875) (lf 1022407285701640218) (lf 843875) (lf 843875)) (node (lf 3260743) (lf 120958896734228) (lf 3260743) (lf 3260743))) (node (node (lf 105014032031895) (lf 126450683084828) (lf 105014032031895) (lf 105014032031895)) (node (lf 1630279) (lf 1035953265466703926) (lf 1630279) (lf 1630279)) (node (lf 1958091) (lf 124807724630084) (lf 1958091) (lf 1958091)) (node (lf 3506557) (lf 999890387076431898) (lf 3506557) (lf 3506557)))) (node (node (node (lf 204807) (lf 9060712500) (lf 120958897029176) (lf 204807)) (node (lf 12416589993) (lf 1035914783230836766) (lf 12416589993) (lf 12416589993)) (node (lf 12322920481182758551622) (lf 8322416718) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16577798361) (lf 7231862344203410636812) (lf 16577798361) (lf 16577798361))) (node (node (lf 711647915559436422) (lf 117656200593415) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7010555477762724118670) (lf 837765192095285294) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076798002144061571270) (lf 1044959917515800588) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3522851) (lf 6789194530728616263694) (lf 3522851) (lf 3522851))) (node (node (lf 3825410069) (lf 8321925148) (lf 3825410069) (lf 3825410069)) (node (lf 12685107373) (lf 117656200593460) (lf 12685107373) (lf 12685107373)) (node (lf 1062977070778040484) (lf 1044959918455324698) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3227993) (lf 6493947550754970746902) (lf 3227993) (lf 3227993))) (node (node (lf 2080612369) (lf 774706003769131038) (lf 2080612369) (lf 2080612369)) (node (lf 1035945575395639430) (lf 963872580610670650) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389501005) (lf 124809469476926) (lf 8389501005) (lf 8389501005)) (node (lf 5234720775) (lf 7231979445490303877146) (lf 5234720775) (lf 5234720775)))) (node (node (node (lf 1646725) (lf 8926494774) (lf 122059079778374) (lf 1646725)) (node (lf 11745452171) (lf 94563234922540) (lf 11745452171) (lf 11745452171)) (node (lf 114912656949392) (lf 117656200904790) (lf 114912656949392) (lf 114912656949392)) (node (lf 208915598884980) (lf 936852085981970444) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 11879456911) (lf 9060728928) (lf 11879456911) (lf 11879456911)) (node (lf 11879702697) (lf 95665833754670) (lf 11879702697) (lf 11879702697)) (node (lf 14564384921) (lf 124809469083662) (lf 14564384921) (lf 14564384921)) (node (lf 3244337) (lf 990899679691046926) (lf 3244337) (lf 3244337))) (node (node (lf 50031738724379) (lf 981886979388424220) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325087) (lf 8456732724) (lf 12819325087) (lf 12819325087)) (node (lf 1908841) (lf 1022425978204897318) (lf 1908841) (lf 1908841)) (node (lf 3375461) (lf 7010555464011580047382) (lf 3375461) (lf 3375461))) (node (node (lf 12013854883) (lf 1026907583170379806) (lf 12013854883) (lf 12013854883)) (node (lf 14027399365) (lf 1026922976333529146) (lf 14027399365) (lf 14027399365)) (node (lf 8523735087) (lf 1022435876628267088) (lf 8523735087) (lf 8523735087)) (node (lf 9060728860) (lf 7010591500505180471332) (lf 9060728860) (lf 9060728860)))))) (node (node (node (node (node (lf 548869) (lf 963857187447488517) (lf 120958896865316) (lf 548869)) (node (lf 55528894341157) (lf 837756396002263070) (lf 55528894341157) (lf 55528894341157)) (node (lf 8560262142083443769540) (lf 8486529196882861523002) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454063665) (lf 138003609157712) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1646745) (lf 918836587491065914) (lf 14899970236) (lf 1646745)) (node (lf 26941055131661) (lf 94565516623916) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 8486529214475047567450) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884832141374) (lf 7969849200743446724620) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 936845489248256140) (lf 125353252061284) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1466419) (lf 981880382721572910) (lf 1466419) (lf 1466419)) (node (lf 1558312547387064346) (lf 1022413882368851988) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3522869) (lf 122060555796494) (lf 3522869) (lf 3522869))) (node (node (lf 120407194820755) (lf 102262903357468) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564849) (lf 1035930175722176566) (lf 1564849) (lf 1564849)) (node (lf 62129454243881) (lf 124809469280294) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424615) (lf 990893083158052886) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1335431) (lf 981879285692973100) (lf 882808892198256678) (lf 1335431)) (node (lf 88859811120685952419553286) (lf 837756400565698590) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12249124497688531386436) (lf 981896876469731404) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056439) (lf 999877191997177868) (lf 2056439) (lf 2056439))) (node (node (lf 13624369291) (lf 112159112544332) (lf 999913479773749318) (lf 13624369291)) (node (lf 8707709976289488486564) (lf 94565516820524) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14832836757) (lf 8456732768) (lf 14832836757) (lf 14832836757)) (node (lf 3195149) (lf 846758103335731214) (lf 3195149) (lf 3195149))) (node (node (lf 1220629) (lf 86867861291036) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 117653515976756) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832845004) (lf 124807187447830) (lf 14832845004) (lf 14832845004)) (node (lf 3244351) (lf 7010510426915794632724) (lf 3244351) (lf 3244351))) (node (node (lf 1302559) (lf 1035945568885194780) (lf 1302559) (lf 1302559)) (node (lf 11953940559313576148996) (lf 117656066375734) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 811083) (lf 1022424879901212728) (lf 811083) (lf 811083)) (node (lf 3391859) (lf 999913476552523798) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1613957) (lf 95666438111278) (lf 120958896963632) (lf 1613957)) (node (lf 7046766629) (lf 8412697169198452523038) (lf 7046766629) (lf 7046766629)) (node (lf 121509793800333) (lf 119854284357710) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800663) (lf 7969669056758351577100) (lf 8523800663) (lf 8523800663))) (node (node (lf 1171471) (lf 9060728910) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 1026915281362780204) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122610110881991) (lf 1022413881831981068) (lf 122610110881991) (lf 122610110881991)) (node (lf 3277079) (lf 846761401870663694) (lf 3277079) (lf 3277079))) (node (node (lf 711652314142883974) (lf 95665833492508) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11585104749883086422042) (lf 112158508154932) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859779) (lf 138001327013914) (lf 1859779) (lf 1859779)) (node (lf 3490125) (lf 999903580813508628) (lf 3490125) (lf 3490125))) (node (node (lf 105014031999119) (lf 125351842578460) (lf 105014031999119) (lf 105014031999119)) (node (lf 98530627489893313900199942) (lf 126452159529014) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056363) (lf 124809066807384) (lf 2056363) (lf 2056363)) (node (lf 3441023) (lf 846777895350632474) (lf 3441023) (lf 3441023)))) (node (node (node (lf 598033) (lf 112159112134710) (lf 999903583229427768) (lf 598033)) (node (lf 3154485291) (lf 86869875327006) (lf 3154485291) (lf 3154485291)) (node (lf 53331750412365) (lf 981902374967394390) (lf 53331750412365) (lf 53331750412365)) (node (lf 1777849) (lf 7010555458514021908492) (lf 1777849) (lf 1777849))) (node (node (lf 1140973581) (lf 119855223881733) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959233624260750) (lf 95665967775790) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 1022407284896333838) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211559) (lf 990888684574605326) (lf 3211559) (lf 3211559))) (node (node (lf 10268893333) (lf 117653515976732) (lf 10268893333) (lf 10268893333)) (node (lf 69823216705591) (lf 125351037239348) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798918) (lf 1022421580024102948) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391835) (lf 7969687076654419230742) (lf 3391835) (lf 3391835))) (node (node (lf 6509797393) (lf 783713200205316126) (lf 6509797393) (lf 6509797393)) (node (lf 7047028807) (lf 102262903521338) (lf 7047028807) (lf 7047028807)) (node (lf 15906480301) (lf 1022435875822960708) (lf 15906480301) (lf 15906480301)) (node (lf 6442680327) (lf 999903581216161818) (lf 6442680327) (lf 6442680327))))) (node (node (node (node (lf 548871) (lf 86870479208478) (lf 990896382632509476) (lf 548871)) (node (lf 125905692565667) (lf 86867861487646) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107537483) (lf 1035930176393625658) (lf 6107537483) (lf 6107537483)) (node (lf 974965) (lf 138003609223256) (lf 974965) (lf 974965))) (node (node (lf 1006739467) (lf 1026922976333217799) (lf 999907981678657598) (lf 1006739467)) (node (lf 11068532857727317475340) (lf 8043618180232095678508) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1794259) (lf 1035947769384976474) (lf 1794259) (lf 1794259)) (node (lf 3195139) (lf 7674737324360576057356) (lf 3195139) (lf 3195139))) (node (node (lf 5570207763) (lf 126452763705446) (lf 5570207763) (lf 5570207763)) (node (lf 12550824099) (lf 1026916379263762478) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350219) (lf 1022424877485293588) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178809) (lf 7969669061156398088212) (lf 3178809) (lf 3178809))) (node (node (lf 120409073868947) (lf 112156629106716) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515697) (lf 112158508154934) (lf 1515697) (lf 1515697)) (node (lf 13282160193960348811304) (lf 1022421580829409328) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3359083) (lf 972880883672088598) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597579) (lf 1026915279751708679) (lf 122058408509478) (lf 1597579)) (node (lf 783718705347707014) (lf 918821193858514974) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12249124497688531337228) (lf 112157703012428) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056419) (lf 846758103201513484) (lf 2056419) (lf 2056419))) (node (node (lf 42333143965709) (lf 125353386082382) (lf 122060556255302) (lf 42333143965709)) (node (lf 8707709976289488437388) (lf 8412679162496524402732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 120960776290452) (lf 125352782299236) (lf 120960776290452) (lf 120960776290452)) (node (lf 3162383) (lf 999880490666328078) (lf 3162383) (lf 3162383))) (node (node (lf 10182728842672787832836) (lf 94561624227868) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 31339772813353) (lf 7516635188) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610177982622) (lf 1022431474689376278) (lf 122610177982622) (lf 122610177982622)) (node (lf 3195205) (lf 846777894947979284) (lf 3195205) (lf 3195205))) (node (node (lf 2080563215) (lf 119853210615836) (lf 2080563215) (lf 2080563215)) (node (lf 125907840311491) (lf 119854284357686) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958125) (lf 124809335210040) (lf 1958125) (lf 1958125)) (node (lf 3187075) (lf 122060555862038) (lf 3187075) (lf 3187075)))) (node (node (node (lf 319495) (lf 9060335668) (lf 990896383437815856) (lf 319495)) (node (lf 11342766245) (lf 86868935573534) (lf 11342766245) (lf 11342766245)) (node (lf 8117504253868195217548) (lf 8322285646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986667575) (lf 846761401736445964) (lf 7986667575) (lf 7986667575))) (node (node (lf 81605370651179753903570950) (lf 117656670568534) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318524477583) (lf 94566322405420) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609976631495) (lf 1022421578413490188) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244315) (lf 990876589946519566) (lf 3244315) (lf 3244315))) (node (node (lf 963857191810515078) (lf 5234917404) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103916399583387) (lf 7516831796) (lf 103916399583387) (lf 103916399583387)) (node (lf 107598678076773038304280644) (lf 1022425977399590938) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457359) (lf 990906277163565076) (lf 3457359) (lf 3457359))) (node (node (lf 855771350710796430) (lf 126452159528988) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127007083520195) (lf 8456732726) (lf 127007083520195) (lf 127007083520195)) (node (lf 7584194661) (lf 16846143676) (lf 7584194661) (lf 7584194661)) (node (lf 8926396423) (lf 999900282681229338) (lf 8926396423) (lf 8926396423)))) (node (node (node (lf 1187975) (lf 6442893317) (lf 1044957171689521208) (lf 1187975)) (node (lf 3959775243) (lf 783720901618548780) (lf 3959775243) (lf 3959775243)) (node (lf 62127843434513) (lf 117656200675414) (lf 62127843434513) (lf 62127843434513)) (node (lf 1040507) (lf 846777894411108364) (lf 1040507) (lf 1040507))) (node (node (lf 139277) (lf 7516979205) (lf 139277) (lf 139277)) (node (lf 62125695672361) (lf 837765196524503086) (lf 62125695672361) (lf 62125695672361)) (node (lf 12691792317210438467608) (lf 124807187382286) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3440941) (lf 972880883135217678) (lf 3440941) (lf 3440941))) (node (node (lf 14563877013) (lf 126450682740764) (lf 14563877013) (lf 14563877013)) (node (lf 69823216672815) (lf 125351842578484) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407277777063) (lf 124809469263908) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539291) (lf 7674584207470803320854) (lf 3539291) (lf 3539291))) (node (node (lf 1297089471120080912) (lf 783713204902936606) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 5973352521) (lf 963872583160873018) (lf 5973352521) (lf 5973352521)) (node (lf 8523751535) (lf 1044959921273897028) (lf 8523751535) (lf 8523751535)) (node (lf 7516422151) (lf 990910675612794906) (lf 7516422151) (lf 7516422151))))) (node (node (node (node (lf 286739) (lf 86869874556933) (lf 6789194543922755797030) (lf 286739)) (node (lf 1026913085091496068) (lf 86869740535838) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13758980291) (lf 102263038017594) (lf 13758980291) (lf 13758980291)) (node (lf 958515) (lf 127558584336488) (lf 958515) (lf 958515))) (node (node (lf 9597722763) (lf 102263507894330) (lf 990910678028714046) (lf 9597722763)) (node (lf 103915728511141) (lf 837764097147093036) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430134467) (lf 119855224160346) (lf 14430134467) (lf 14430134467)) (node (lf 3383707) (lf 990906276626694156) (lf 3383707) (lf 3383707))) (node (node (lf 12013707411) (lf 8456634375) (lf 12013707411) (lf 12013707411)) (node (lf 11363716797751741530148) (lf 95665968119854) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122610245066907) (lf 124809334915092) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309881) (lf 846761402273316884) (lf 3309881) (lf 3309881))) (node (node (lf 981886983952621714) (lf 117653516173340) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 13624713411) (lf 125351037091894) (lf 13624713411) (lf 13624713411)) (node (lf 15638241481) (lf 1022435874480783408) (lf 15638241481) (lf 15638241481)) (node (lf 3285391) (lf 7674701301061115166742) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 94565516541959) (lf 999903582021468198) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 86869740732446) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 1035940072803582028) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 990873291277369356) (lf 1859763) (lf 1859763))) (node (node (lf 81000834017446539126980612) (lf 9060614222) (lf 122060556402776) (lf 81000834017446539126980612)) (node (lf 34637904994343) (lf 8412697176895033917484) (lf 34637904994343) (lf 34637904994343)) (node (lf 1761367) (lf 8456732784) (lf 1761367) (lf 1761367)) (node (lf 3178773) (lf 7010438366023221690382) (lf 3178773) (lf 3178773))) (node (node (lf 83572884127876) (lf 981879282806915100) (lf 83572884127876) (lf 83572884127876)) (node (lf 1405154423445192728) (lf 963872580610506804) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 193520556769360) (lf 124809469149206) (lf 193520556769360) (lf 193520556769360)) (node (lf 3342661) (lf 855787293226024980) (lf 3342661) (lf 3342661))) (node (node (lf 34636696870935) (lf 119855089664028) (lf 34636696870935) (lf 34636696870935)) (node (lf 15369576645) (lf 7516979254) (lf 15369576645) (lf 15369576645)) (node (lf 1941675) (lf 1044959920468590648) (lf 1941675) (lf 1941675)) (node (lf 3416479) (lf 6789149501329412243482) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1368199) (lf 8321925125) (lf 855787295641944120) (lf 1368199)) (node (lf 11879653541) (lf 1026907583976079390) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898083468) (lf 126451354222670) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023657) (lf 990876589812301836) (lf 2023657) (lf 2023657))) (node (node (lf 96217938927759) (lf 117656804884566) (lf 96217938927759) (lf 96217938927759)) (node (lf 96218744414351) (lf 837765192095268910) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609976533143) (lf 1022435872064864268) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211553) (lf 990882087504740366) (lf 3211553) (lf 3211553))) (node (node (lf 3825410071) (lf 125351036878876) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150619963546) (lf 117654187327540) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 130307766132901) (lf 124809334964250) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424599) (lf 122060555845652) (lf 3424599) (lf 3424599))) (node (node (lf 999903581552427150) (lf 8456732700) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1035937878814244998) (lf 918836586081779770) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389501029) (lf 1022431477373730878) (lf 8389501029) (lf 8389501029)) (node (lf 9060122652) (lf 120958896783386) (lf 9060122652) (lf 9060122652)))) (node (node (node (lf 1187973) (lf 125353251864630) (lf 120959433932868) (lf 1187973)) (node (lf 11611234443) (lf 94565516607532) (lf 11611234443) (lf 11611234443)) (node (lf 101553901350691461164236816) (lf 1035945570495938646) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056379) (lf 990893082486964236) (lf 2056379) (lf 2056379))) (node (node (lf 663569) (lf 9060712544) (lf 663569) (lf 663569)) (node (lf 11216124826914795094032) (lf 918829989951537198) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564384969) (lf 1022435872199081998) (lf 14564384969) (lf 14564384969)) (node (lf 3457327) (lf 7969849201842958352398) (lf 3457327) (lf 3457327))) (node (node (lf 32437673631771) (lf 918836583665713180) (lf 32437673631771) (lf 32437673631771)) (node (lf 11732696719070832541726) (lf 126452293746740) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 9076870068535266394278) (lf 124807187578918) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473761) (lf 990883187553255446) (lf 3473761) (lf 3473761))) (node (node (lf 11476967587) (lf 918821190502875166) (lf 11476967587) (lf 11476967587)) (node (lf 14027399367) (lf 981886980865081402) (lf 14027399367) (lf 14027399367)) (node (lf 7449927759) (lf 124809469542470) (lf 7449927759) (lf 7449927759)) (node (lf 9060712476) (lf 6789194542823244169252) (lf 9060712476) (lf 9060712476))))) (node (node (node (node (lf 1335429) (lf 94561490010119) (lf 846777896155938854) (lf 1335429)) (node (lf 30239724199971) (lf 837756398552432670) (lf 30239724199971) (lf 30239724199971)) (node (lf 14698504331) (lf 963882476886474828) (lf 14698504331) (lf 14698504331)) (node (lf 811091) (lf 7010402336126691033100) (lf 811091) (lf 811091))) (node (node (lf 10403045515) (lf 112157702848519) (lf 1044957172092174398) (lf 10403045515)) (node (lf 130304812916909) (lf 918828890305691692) (lf 130304812916909) (lf 130304812916909)) (node (lf 14832836819) (lf 126452159529056) (lf 14832836819) (lf 14832836819)) (node (lf 3260681) (lf 122060555780108) (lf 3260681) (lf 3260681))) (node (node (lf 14161207443) (lf 8456732679) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930791) (lf 95665968250926) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956933029609626) (lf 1022401787874983958) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3473723) (lf 990876590349172756) (lf 3473723) (lf 3473723))) (node (node (lf 1946378253) (lf 8322138140) (lf 1946378253) (lf 1946378253)) (node (lf 1613893) (lf 981902372551442486) (lf 1613893) (lf 1613893)) (node (lf 893003) (lf 1044959919931719728) (lf 893003) (lf 893003)) (node (lf 3482023) (lf 999906879482658838) (lf 3482023) (lf 3482023)))) (node (node (node (lf 565253) (lf 95661135872005) (lf 8560118009296671146032) (lf 565253)) (node (lf 3825541159) (lf 963857189192777758) (lf 3825541159) (lf 3825541159)) (node (lf 114912724033677) (lf 117654187327566) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389566517) (lf 6789077436038792790028) (lf 8389566517) (lf 8389566517))) (node (node (lf 774698310208405636) (lf 9060712526) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637770711055) (lf 94565516967980) (lf 34637770711055) (lf 34637770711055)) (node (lf 65426915254295) (lf 1022399588180606988) (lf 65426915254295) (lf 65426915254295)) (node (lf 3326229) (lf 999881590177972238) (lf 3326229) (lf 3326229))) (node (node (lf 84023517546404981246148614) (lf 94566321848348) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 102262903357492) (lf 1531963) (lf 1531963)) (node (lf 811075) (lf 1022408385213284378) (lf 811075) (lf 811075)) (node (lf 3342663) (lf 122058408362004) (lf 3342663) (lf 3342663))) (node (node (lf 122606218076311) (lf 7516979228) (lf 122606218076311) (lf 122606218076311)) (node (lf 47834058006599) (lf 125351842578486) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958059) (lf 124807858847814) (lf 1958059) (lf 1958059)) (node (lf 3539325) (lf 846773497304055834) (lf 3539325) (lf 3539325)))) (node (node (node (lf 335879) (lf 8456142853) (lf 122058408656952) (lf 335879)) (node (lf 15637815465) (lf 1035914784036143134) (lf 15637815465) (lf 15637815465)) (node (lf 12322920481182758551566) (lf 8456634446) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16577798329) (lf 999889286625263628) (lf 16577798329) (lf 16577798329))) (node (node (lf 783705509597364358) (lf 119855089664005) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959783715651750) (lf 963865983540707374) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8191327264458147414166) (lf 1022398488803180558) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195173) (lf 846773496498749454) (lf 3195173) (lf 3195173))) (node (node (lf 5972893717) (lf 8456142876) (lf 5972893717) (lf 5972893717)) (node (lf 12685099180) (lf 119853210615860) (lf 12685099180) (lf 12685099180)) (node (lf 1044961022799544484) (lf 1022408385884373028) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3277145) (lf 6789095455934860443670) (lf 3277145) (lf 3277145))) (node (node (lf 6509813789) (lf 8412490003615593103390) (lf 6509813789) (lf 6509813789)) (node (lf 1646665) (lf 102261024473146) (lf 1646665) (lf 1646665)) (node (lf 8389500973) (lf 138003609010238) (lf 8389500973) (lf 8389500973)) (node (lf 117653515763717) (lf 7305766421785276301338) (lf 117653515763717) (lf 117653515763717)))) (node (node (node (lf 1253521) (lf 8456159237) (lf 120960239239248) (lf 1253521)) (node (lf 12550758563) (lf 963864884029079596) (lf 12550758563) (lf 12550758563)) (node (lf 14027423888) (lf 1026940568519573594) (lf 14027423888) (lf 14027423888)) (node (lf 208915598884972) (lf 972880883000999948) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 14026940559) (lf 1035953267547095140) (lf 14026940559) (lf 14026940559)) (node (lf 11879702673) (lf 95665967972398) (lf 11879702673) (lf 11879702673)) (node (lf 1777865) (lf 1044959917650018318) (lf 1777865) (lf 1777865)) (node (lf 3260721) (lf 990900779202691086) (lf 3260721) (lf 3260721))) (node (node (lf 50031738740763) (lf 102261024309276) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819226783) (lf 918836583665713206) (lf 12819226783) (lf 12819226783)) (node (lf 62129454243941) (lf 1022431475763118118) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391845) (lf 999895884366217238) (lf 3391845) (lf 3391845))) (node (node (lf 12013887651) (lf 1035914782559338526) (lf 12013887651) (lf 12013887651)) (node (lf 14564270277) (lf 1035930175722487866) (lf 14564270277) (lf 14564270277)) (node (lf 7449731119) (lf 124809335406672) (lf 7449731119) (lf 7449731119)) (node (lf 86870478716958) (lf 8560118002699601379364) (lf 86870478716958) (lf 86870478716958)))))))
set_option maxRecDepth 524288 in
private def p29500 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bba900c2071ac947fe11d8d88a3db47b403651fd85960b4c1ad51fb80da47b405c51f98086011c25884e90a6d1e1e3c387ad0e9947de27c84dca3eb1e7c3c1469d8f561a7403651d3a3a601b28f9c7810f5a1ee28f0c1ed23c213ca8f8c75b0d831ebc36047a78f6e1e9c31246b98f621ae28f7c3eb09e947b68ee869aa3d71b640f751e9821604f289cc16b028d1a9e89c86a6a3cf0c2c1868b308e171eb438551e58c821ea63d687a90c491d763d5875ca3c71b54357c7af0d5d47863ae87ab0db1477e1b18bcea3bb1ec435351db861a2ee28ecc32322812b961b3836915c9475e27a869f80da1a7c3af51d3a3a61a728eac75d23a71eac3a9490b80a60b9a370c7ab0dc10666484890b011505c60b8808a832f06640158196a1bf17f432390dea3a30e6c1ca84aca39f0c44187917ea39b1c8c395876e8657193c19551cb84d209b410447578f5a1d5a3c8c5f108d216b43c8845ca3931dec3a851c7820a022a8e2c72b0e451e263cf8788a2ab19cc1b39154a38719cc186836506811f063e087190d0b19bc342861d0681470687a87b2a37f121c28251bd8ce605fc28451bb8f6e1dd28dcc7b30e931f0c3a451598a7a45628dbc6450bea1a0a8dac0fd01b946ce2e086350a410cae09c832aa3630f142b351af861e12b41d68036a35b178405890eea357100404551858832123c2928520a18319dc85f835921820c3c18891848d9b1ebc36651a98db6469e34f806ca17f19dc2e4827f050242fa8d2c6d90e271eac38947918f221edc3a547178ee21c5a8d1c5ef0ec91a5e34b8682a30317bc34147938f2616b28abc6770c720c3c18891810a451a4e34987b48ecf11a430646978ce21f043e286970d261ecc3b391570b3e19fa8b4c671081e17748b451a18cee09ec1bd8356a2f309ec2e5510d877211323b2c6710ef245e43b286830d2e183c886519f8f861d928bcc6710a12141c2d191788d1319bc344519d8bf61a22878d0f10e91442632486868ef319b43e087c50d2e1a4c3d9876722111a5634a8778a27f01b489f8338a337046c0a751998bde192434151938bbe464c34151978922124c01b44e58cee06348ba44df89ca18ac26f51958bfa19bc324836f0d0915ae29e856aa327457433f519184aa093c2ae518f8a8a1524118478f8d2e1e3c2d646818d0246362d687b30f861e3a379c7470ef61bca3b6c6950ed9462e2ee86798cde462433c90e58f661a5c3b287c121c9462620985fb0cde183c30a868308fe14128c3c7b70ecd461620f9180a307029c0c79181883a00da8bfc41b082e00da23fc47f0ecd45f60198194a2f715fc2b4515ba2b61f1a8bcc61b0d0545de2a38549006d45d624a85290a4545ce32386828e8b1e7c3a251718baa11a420580b1085945be305916d8f6a1edc3cd4ffd849a091c7fe516b98ae1e62894c5e7225145a63e286930ece1f0434b87b30cf2185428251678bde45963378684a2c709ec17151618a861794894515f85d618328aed1490f81456e3d687868587099c17582c2a19343242d65159878a15aa86fc67104d60da40be90df0d15455e33885050c2a19f28aac30d0681454e2d085ab0c1a0ad422f51518ba2453e33686788d0719bc341514d88ca18228a5c76522931f0c3d946f78f3e1bda8a3c0e301c200ac03f8148a28b08bc3008232a287015c11786012221450619b806d227f1c5434fc7970d3d15be1ca83d685a3015c2b782d1046144f6022824f03ea085a05fc041053a02fa89dc6b922731ec436b513781de07a208cc119022e18ea89ac3f708f944ce316863909b944c62a285730b9544be0fa8214a25b178c2cd512ba1760f6c1fa83f7089944a633b82750b95449e28c85caa24b04540b68136a24719d488980c1224309c42f384190b95135626a84cf0c75447e1fb8480a23b01641fd808aa237010488b51198542444a88bc115026d445688980c10bce0a9a889c041017d1b7e3d886de803f015c00f5111849e015c0fa8232859b0b34888401f8466007c045511180ae094411a47398f5e1ce2887c697221b1ecc340510b8cda1c6439086970d2a1ecc3b691098a0e142430a859f0d01441e19d833d01154416337864906e21a2a881c405011544060c690ff86fa43aa87ec7470b5a1a543ca50fb8ca613ec26e50f9830e062c01b50f7892a19d4291841d07ad43d63e18718a1e719bc18686490692435c34250e3a1c614da878c7c30ee511fe34987c488f311e4041847ea1df119c876c40b085942f685e8522a1d719dc13a835d06ad434e2f090d2a1bf435c1a24bc599662f1434b87b321be32c2867c53b0c82176c8674bc58f822f12874c0c7039d156e2a1855aa1cf19d420c8520a1cb19bc2fd84130d06186c28250e398ae1dca86fc66f21bd43862a183b90ac1437e5ba863f0cf9437631f85df0cf5436e33790daa1ab19bc86a50db8d0e1a24307859d0cf54366337817721ab435434b87b30cfa183c30b86870686435e3e2871b8f6e1c6a86ac66f0e321f041a1861d0d0d434e058828ea1a30c2c1a050cf840e154a866c4670a6d432e33787650ece1a5c34987b30f8a19e42ce8682978b19bc5e250c98f6e1e42863c30d068d4316187823298af1f0c3e04bc5978a192434185fb18ad430e34a87caa183148431c8358a17f148485ec49b093a00da85dc39907b942e620583c508b9) (q (ReplayFast.packedGroup 6 0x488c5db527d84d20d1a93dc281232d49e604d9112a32319448c852778b2648a293ac37b2489432e86585050b3e168c93147758eea1dcc3498c57229e1674341527398ae14142d18682a4e300b4189526f8afa0ef42ba51918b264642936c76d0a0d498e9348682a32315d42bc85af0c024644931822ea4d7123c2565269a2ba453a933c6010ae949960fc8212a4c707d42ae5261872a0f528fed22b08ce47f43de525fa29e47041a1525d891a12b206ac27d01aa0b8a92dc1fd045d49668c38504a4af0e8c394806c876b178c1da855aa4ab1e9c3e25253813e036a340c40b0d01494608d924f82d2051a926c2610b35492e13a8358a4931b9434d524782da04da922c27b06a5490e1858342a483027c071523f823204da91ec69b0dca0bda91dc5df229d48e62478525077212b291bc68f0d6144362f1910ca46b027c8da5233813e0372918c2ff05fa022a917c525245b123c28d522b8bba453a914c5e30772156a3d2c4670f4948461359210a44f452c8a75211a29e481e8e08344a40b03fc07051fd8d2a14da8fdc48723d3103c28246818cda09ac34051cb849245028dfc25f0b3546c62098504a35f0c0c180808aa327046c0a342f98d361b9417c5153892a146a8a3c26b06911d363a68757098544ae07e80e0a247099c3a05115872a0f62884c161228143de3468690a1e70c448d750c7807247ea3c8c40b0f2142f62ff9152a173150c9084f498cda464a3e1c67521791f0602091228f6f010488a47b18c9646c23d7c05922551eb602c90f68f570d9c87947a58bee42e23cfc67524091e7633b91fc8f2f19cc7a44795809a47a23c9c66f0f811e3632992068f1700f48e5477f8ce246fa161c5f305851dee02a91468ee319bc88443458ce60d122a7c53b0a9d04b601d812c8acf14f42b3420b807a082a104c03d04110e9601f83a4874700fc1d143a7807e0e9a05bc039016d02ce01c80b2816b00e405a40b9807202e209fc04d027d04f6026813c828301340a0413b809a04ea098c03b0261033602580cc819f012c06740d180960342112c04f0449088e0278222826700ec09943a9807e0ea2113c04f044d04be01d812e8ec719cc86343c980a20f221e3c051078d0f2e02883ca8d0f19bc34345698a7a15a2368c7b70da11d0e3db87428eab1edc3bf46258f861892399c7970e651bae3cb86ea8d571e5c35546ff8f2e1bfa35ac7970d691cf63cb873c80371eac00d47318f561e2a395c7ab0e611ba63d586e88d8b1eac36241f38e5607ca383c72b0e0d1bd639586f48e8f1dec3a346d38ef61b4a3a0c79f0f251cde3cf879c8e071eb438147298e521cda39fc7290ec51cbe39487548e4b1ca439f47018ee21e32372c7710e011b8e3b886e28d1f1ec434746dd8f621cba346c7af0d191a8e3d787248d431ebc37246258f4a18922d6c7950b5910563a0841483e71b740f9406d8d4601b234dc6a100d91a6634d806c8d231a64036401b8d22006a347c68f00351c8e391872b0f9a45928bdc5ed0a7a45ea8cec66f23390d063398340869319cc1a443438ce60d0a1a3c673068d19fe336867e8a1319c428445058ce21412283c6710a0d142e338850a8aa314ec2a845538a76154a90dc059243548660299218a273015489c51b580a646d2168c25105a1450e1279142a28b015c8a240bf820202fa8c8c543232115be02c856ea33701548cd52258bf645ca8bac67522e944be127912ea24b010c89251178086445a88dc16d2235446604c9118845f015c117423180ae08c2119c057046508de02b823687b301641ec43dd80b20f721ebc05907ad0f5602c83d487b701641ed50bb80b242ea11ac057046908560228214a18b015c862451f8cea147a28ec6750a390d6e33b835a8a4719d4291451b8cea146a290c6750a41030e02080c281830104060439d8a8e0e7209bc043026d037e02980de81c7014c071457b8a8a15ea0a4c0550291052e02a814a829f01540a7414d80aa0532070c05301c1036e02980da81bb014c06e40c5808203120a3c055028d15762a1855c8abf150c2af45798a8a15e22bbc5450aed15d62a2857484270114109421b808a086a10bc045042d086602282188777011c1dd43538cee0d4a1aac67706a90d5e33b835686b319dc1ac50dd8cda43722b0c5430ac1484e3369212a30b19d48c24027808a009a8d9c6752365463e02b918e8d1b1a3400d522383be25c2910c0a30b95487e2888196a43b0f642a3839b0c75430e2e1828104fe18ec81dc497093200da7bdc5c30b8202a48bb4751a03240ec1918f7a8d1719bc2fd845f0d16430c3a8521b87320f5a90cc0a301b9485e029805705c148562ed82070515484e338866f192d48462a485c3042e0aa2907c40b08ce117a906c6450c8e31d2905c48d0961482674481a31e89395e0ce81a31cad481e27e84e2a40b123c31d4e9f9eae068c74f402780e6009c10b47198cda1c628ddc53d0bf2193490247b5a3761ed2902c2210ad119ee336867aa40705748a051498c7a175c8a74ffb9ff63db41918ff48de31e7c37850d1808601147dbcd0b1aca0c546d0467d8cda19f27a4c26b21a13c967db819d1e491f0624385068cf719ec8a487c08e9f1e7c3a74e8d9e92068c746510f833a068c7274719a21e1c623c1c3130c751e06339826b06c60d02382c7830f3e1c12377c7810f5a) (ReplayFast.packedGroup 6 0x55409e540180a2013469642f981ea0be29ffc6290c6a15142a383d709c54ff66ff85351c154fee2a1854904b6085a9fcc25b05514fde0be93f5890e141a9f9c0770102040c08290b8898f15142a384c707b11f5e15c82f48fa71f4c3eb808aa7e310ec1fe83baa7ab010c9ea53ef9ae2347418a8db6875301b439483a8a7db150c2a2895b12b215fc4ab532d87fa4cb29f5c7c50e360d0a9f4c3151a2d4f9e0389116a7cb33640d18d16a7c7358c2a68da6a677040c99d53bf8d3a4efa924d24905e54f8689e82de88f7040c23d53df8316061c8bb53dd84b2085a9edc15b04824d0a9ecc6410a9a0c5a9ebcdf71c1a12f469b53d5822a02648bb53d38a8615149e8c087010a166a9e7c76f238a0d0a9e6c4130a114f2e20293c9820a120234fc69f09dd4f1e2d785b705c54f160fe8312a78744f49dc93c18bca156a991c16b2645136e089813689a7134c26d863aa77f1b640f653bd84a608ca9ddc11302ce052a9dcc1f504254ede0809112a0330afc80c4e619cc20c9472053b5842e44f412d8576a7670c3c13f8352a763158412d855a804346142928020a003178c1d785609feb179c1564f6da0023fd41928f6ca1e706449554021804218e487983ad09664ebe0b79116a75b194431d53ab9d0640241449048a75304040828450928f196c31d41d980aa014c0ec4945928e25129d3c18d22ae4e829d2d2250f8a1a4c91553a3a73e0d629d0c18d273e0d6a8abc63922ad4e7e2e4827f05021f0a9cec64922c94e6e2588447095d432e323848721954ade95b91faa733121c8a547b18a7a1ec285fc6390a1a145c85f835aa297453c8a591b0a72f0c243278624928f251c4a4539582d205329c9c7bb0e6e18228abc523083e455a9c8c49509b947ae34e91eaa71f1794155538d881611729c5c57d0c114da6272818d0b920d6a4a3d3690bde1a0c3e2869326ca251a9c4c46d082611729c3c41922e94e1607882f301661bee8ee86faa70745942d28340a703164c335537f878a48943e4937d8e9e11729bdc39f084d4de68d8876d0f7a19fa9bbc5ef0ba611c4304537584d20d029b9c57d05d2182a9b8c57d24514dbe15382ad0606030293dc639269649ec1ac536d875a0e723aac7550f351e8e37a87a2a6d7178c22684550ab6040c2cc859701154da63248942a6cf18ac33553658ba219fa9b1c18d23094d868b58682a6bf174495d535d877212ca9add16b0c11496e2ca925b0af5047e08e811f26b3197431d535782964d5608f811d0c754d4e13c9351845a4d3e30082de88af16bc2de8450889f115c2da844ea69b112c21c85caa6970c3c13f8358a6931c5c35e52cf85b64b3a112c56504494d1e2f2855ca68b15b41eb534381de00e4026810b0d321ae499f53418b6e1724229533f834604ba392c10d033a04ba035c3fb00d51b2e39286ca8dcb01440268fa285eb1a6c37282f4a67b0414241533b8886120a99cc10309014cde09d801704454cd61fd83daa45f106491752cf8bce4b3a999c08901021202998c11b227145be2e8916ea65f0f9c34e532d820610fc23d532b824218ea994c10b025d4c9e0fc82168d5b093c117406b8ae20f5a034c06900ce01ac10486e30d7a1ab4992c12d002202ca991c4cb02954c862f1855ca63f15c42cd531d81fe11f298dc09901814c668ee86b0a62f01fc24046cf8222060c09e86c50d9d1a1604b80fb01b9186633986190e821c7c3e486848c3318643109315a2ca4c4e86b8340a623095c10b516fa2de453a987c259042946ae02391aaa61b1254270530b8c3a0d02984c6c502753c8e01d803f007a3c8a983c3ef1c11164634d87010b214c1681d84e0a22b0fd488a52f385320852970c5df0cfd44168828ca3034e28545b492f3253f45749535105a20a0d7498181df034e4a7a882d2e10a22069c8d08a15220a4c0e0ef89d4a60309d41ab52e3a2ba19fa94fc9d3133a24f42fd92e31e91441688287c90e9e077c4ce8945253e14944c852ff8132065297ec09f03294bee2fe9164a5f31c0c18c52f786b60c440a752f5848e469a979cca525723132978c6ab0d754bbe8d3875f09e1430e8618352a5db177433f52eb82360522974c61b0b461412973cbe508ce2f5a972c201073e1582971c64914294b663b7876d238a1f2c96c52e1834e14c296fc2070c82154296ec3710ee14b6e2d58348a5b30dac34486870b4a18741a452d786e617f434452d586ba488a969c5a1229d4b4613882e2a59f09c42e552cd82fe0d1a965c207062d4ace2ee92b2a593175c2ef8ac4a58f0d3431d52c584420caa961c71306714b062fd8a34a57f169c28252bd8bba30ba95dc63f229d441688292b90bfa2bea95cc5fb22094a76186929ca56f177491352b582ce051a959c5df15394ac68ad91baa55f14f432687a8a55b0d9460b477982f21de434351238bfe448a955c28106ad4aa60bf83490b5646f2953c63f0cf94a960d481ad1f314a8e31287b2a35346a40f452a18d3a1aca94fc0cb0bfe483a94ec30916794a6e2e482aaa533104c06585ff08bd4a5e1868342a52b05ac0a6529381060eea948c48d095d4a3e1d684aca51b01fc241528b82ee0d0a944c34b032d4a1e1c682dea50b3eb40d78f04a50717ec8ce81b3241d4a062f28560a1b30dac86c527f871619aa879c48f230a14940c890f2a44709d41a94a15942a))) (q (q (ReplayFast.packedGroup 6 0x6747e2552d80b20f4c01b552b82065322a94c57f1969541ea83851aaa4f015402981d6aa4b0b7c8da82e6aa4744cc89c84e6aa430c3ca7e835aaa3f4e7c8ab835aaa3b15849d88212aa371e242b5551984f60e041ad5259a2e6121c92c87c4aa2f026406155158dee1c329b9c60105be4dcc2bb55138afa182a9d1c18d274554460508358aa1f044c0a4550d8bae18f42a8451f8a3a147c24e841f006d542e24d841d0a35542620c9128aa0f18d42e551c3a29e47048e1550584ea0a9aa81d4fd26955076339941caa03099c90a54ff87f60f52988c5e71fea4c4415554fd805a00c40ca54fb84ce0bac86e92150deb1bd43df5269a4d24592a7cd2bb23821e5a8ddc57f23754a2e185928aa6eb0c2c9ba54878a7a521aa40c15b290151662749458a18719dc86154e78ba253e2a57c15f295d495e1f09256a75b15149d6400780a2001a92dc62d24b5487602c921c8f23174c3c854c78c9253f2a5ec165066d52c61f994e6a8cf0554a33544b8b62512a9a1c15526854ad608992b4a6ff17ec9bf50b98b6242e2a3ec30d29f54e762f7939ca8df0574a3740ed81da52f2a36c0f128d951c6076947ca8c70564a38541582c65052353c1550d4d4cfe07e94628a83056c99f4225848208920f9c54103e552a612d94b08837106ca63545b84aa52a29f9c5b127e551262d8945aa81f067ca24534587f64d123d8c5f70f614bce12b92f2a567174495952c98ba24b223cac1530f291be607582f7281e1be2a3cc09728f10b2e07e82caa85303eca14514383ea450a2b7c3f50add44be022912ea9fb0d9c3919154a9f709a41b38340a9f349a49ce4f2f83463cbaa7bd1c50f7e19f2a7ac17d0a1153ce13882dea9e316742d0931484bb2f2c60a8363163905c612e8170a9df06ec919520583924812a76c04d02b21a72910c0fd01be0b2c910427d84fa0b6c91054eb81fe53a60e19232a9cf09340b2869c8e5700fc395869d001e0e8aa72c1012991536e07e92529f2b040c221931a9f17536c7c583eb1f1e0fb47ca54e383565182a70c5af0b7e0a9a37fc6ff0db5537632984e6a9b75374a6d94e0a207097c88154e188f25372a6fc0a7014a172aa6ecf8d07de3e3c1f88f958cc63e52a6dc43b1f211ab60fa86aca9b31f0c0c78036a9af102c213516da2da1832a6ad2bb06124a8aa69c3f707ad534688b84b485cb1abc36080cf002204ea16ec2e50b7e0b72a67c7cd0d114a5e3e2871b252d530ea61844ca99b45dc1ca863b061e00daa65c7bb23ea154aa64c09922254e8631c90bf2741531e05d94c584ee02a2856c26b0f553c1678290b108b642b2a61c5e72226113a8a9c52922a54ca60a99328a96700cca59532b82464caaa60c08f298143862f190e0a983039c05a420b8032082aa5fc1f1044552f604a947ca9130554a4454bb83921a12a57d4af025d52e607f8480a87b040ca1e54b781fe0372157c31506710a9615285b7055d52d60ce8fbea967132c1ea465f8cbe18eaa58c559042d52be35f873f09e152b634292d0a95700ac88954a98ae208caa53c3fb07b1529610993c1042d528e22380c0a81b50340f454a1a27607a2a4fc0f3084a02d2a4ec0910169526e24785208d931c5c364549983d2469419b54978dae07baa4ac1c30d09524e08d814aa923025c07d80c0a91f044c0a5548d891e147240cc81d1032022a997c051265d522e0fc8312a90706fca415325a3ba4c929a4d3490265522602681a923510e5e1cb83baa90f1e9c3c2856aa4af01441c99256a90b1014241472582b61c9204dc09b013a172aa41c4c925d5520601d81ef0dae1b6435c869d001604baa3fc2bf01994ee612793b8a8fb116c067545180765142a3dc1c124a54bae0b592eaa8f303ec88954778806120aa3ac3a30dba1ceaa39c1bf25d551c625e813ca8df043418a812ca8db0a2405b546b87f615c490d5469807a056402683f325e9519e12283210665519624684f90961001e39e91a7000e0f1a9dfc0f5277d0b2e05082cb01bd49861fa9260a20704148815463859e08c401680dea8c30254066544b8b86150c2a4945b01820204080944a9bb312f469d4dd79bb214d46eb545f813e45daa2ecd550a6a354aa2dc5c328b547666f08ccf1b4a35e4694824d007203bc0b091d899eb03a467a545b855a511415554598c6a515e1cf84b0a8ab054c085813aa8771cdc3b55437a86e37bc1f48e08a3ff50ec8ff8d70a8a7058c0ad8d14a8a3469c35d812ea89f03ec04b80daa89b35140cf8ccaa897085c153544981de511e04880b2a88b150c2a49310a8870c8c69554419a160c546b2543f9b8614d46e3543d88860302a1dc2470482357aa1cc03f007a35a2a1bc3f107da3792a1acd0b033a3512a18d4310d3150ce07780f719a94c9635c9324a8631ae4099542f888611e2a16ce090a6a3842a15c04f009633a2a14c09701bd1f5e30387d6a84f509c6cf823d1b11509e12582411ae5131e1fc84c6a84b380c29a8e0ca847345429a8d12a84306746ac541f833a3532a0ec7410e3e0d1aa0dc2b919fd50666ff94178c0e3662a0ac15502b634c426d8d14a8271d7c27a5411a22e01c49ea46a7833e1a9a26dc16709b5503e35780cc8d4f03bc04881a901661a9c0f5540d8daa1b0409d540b8a8615249ee54099b56369c2128cc8a80f00ac06054059a8634f418a8d00a807) (ReplayFast.packedGroup 6 0x59b6ae3879aacd747048a45669840258d2b33c3fb07ad58ce2eb96330a9d59962e4844cacc7315c8ca5661851e03c4145565f883243e48ba5273a33e49cab2ec40f24b1596e1b9836f124959662e7960eac9f4574344564786d21a22985c6890d0e1694985562784d655a2aaec7c925ad1d663ac84c4a6b705dc934861d24bd489e2f78688a3d315fc3d84c138afe5832608d55d0ed52ffe32495ce967727bc17589e0944317c42f98afe93072ffc59d8a2103be260a607c3f907b1301e04f819297eb194c3354bed8bde4d6c8c04be3873e12b25c3c5dd0c36183c91391e8967730446098b8717da191c60785d123021f14349914f0c7e2cea3dac46d0ba214dc3da914e97ab104c2fd9258970f2ffc6088be32c8e589c5ea8c1317ea1ecc62b86830c922e1a5fac4f92292593c603918924722fd2b27d14f0ba2303ab13cc130ca62f8c8c58bf50a521254233840b2c8e13e426e964f077a589ab2bc527216959561f6965381e259460b1824b2351593e34992a716755936246964b89f21382b24c615229d591e60785ef18255916016803103354cde3a784628dd31b143749336ac87023c066429d853a5392b20c297277158fe0a681470ca64d52b1ec3ff008e014c07e8170ac770c441ad558d84f65632b1cc02b00fe04dab1bc487236158d6a869633a3e64522b18c17d279958be1cf962d824e12cab15d1ed281d555e0859450874b0fb41d255218bc6555aa5ec27f2a4100a612694bc804300a401055db8c8e576a2b5c6450ad555262e89548a5bf176c96f562983f24f72a6ac63f29a9533602c94ccac4f1d2c22e562585f65792b11c15b28a15886ac580fd03ad587e1b289f0ac3b0d941b189f08b531da43b787a9238a16a41a3561b8bbe470ab0cc57d2c1d585ea8b80c3083e45d2b0ac46729ad584e39b960eac2347043c0560f8be211b4304560d8bda1822b05c36315b51e061868780ac1343d41a3560784d60d023b3c5d30ecd58161ca83baa5b71c6c8c392daa2bf11b48af560388da1832b00c4710ba61832affc5ef0c1157f62e98a9e8df71bec17951218cea15143009120abf711b461c538d88ce4e32afcc68505c157de2fd8998abeb1bfc0f4446f88de1172af9c17d06854b6e96d850aaad71774ab555f1843a0b72972c1752309434e97290d2abdf19cc13485d50e8157b60bb8a48954f119c55355eb81ea46a2af4c3ff0965579e1cf84b2abcb09c415355e3833e43ba876d1c50f9a1c843b6848722ca168c28545e18162178487655e186fe0b7a55ccab902fa24f2aeec5ef2bb9577e2368536abbb17ec5a7429b84d20a6aaedc5fb22c957462fe95daab9f0c341b394f1229e573cae8429b8bde531a148c2910536172aaedc5fb15f957660e881d306fe50a2960c5ef2581575e37e82f2a15b17f485655a1a07645fcad08036abab171c171538f84ea4e3aae9c26705d6551aae8d4f124d1573e3d985a521ea4552ae6c17724bd572e234899a948b05f452255c98f8a571e3499148ab8b04740a747198e320d02ae1cb1729f22db2ae0ca9121ba2ce297ec1c325f956fe03f8304ab7b0c440c78354ab7717bc2fd8c4cab73015402981cea5f34be43dc55b7ab121a0aadac269298d56ce2348bdea4df102c304926f08b956c695c8bdea57f1ee43d987a9233e4afaa8dd355029d1d66a8d8758a6e74574912427984f24dca969c71b0d264b4c1a055af8bde539aaa1c67304d2102caa15369831a14a48ab9368ab5b1e4c23fc47f22e548562f791728ddf173c17592df0dde4852ad5c30b06351c1610392df0e0a0c6aad4d0f52aa94c561b485fd04d64c52ad3d4df032556960bb836b27d645923c7c5ff08161e3aab4c4132ad1568e2df82aaab4354b4acfc3af073915ae2fa856aa40f481c33e559d8616566e1358346a5470c2c95192baab33173c3a0533f84a24cfaacbc251060956566188c4f08d2328a8e1c2692385543e0b3950eab2717f493452d982fe4b642835591831a5462ac4c5fd2b11563e4e0914913751c7638e87c72705563606c80a8ab17075c0e9809f01bd56262fd8af8a9ef53dc3cb55878f2e2c521a7c34f0b95561639b8776ab07011c0228560ab0301bc01b557f8e8a109aabec53d0bee104c3a0557b8e0e1efaabcc5c10c7555de1f9869ea13f181c84f5373845a4dca1d2c54d074955d60c68356aae709ec1c08356aae32b242bf8acc8aeb19442ba556f8c5a19aaab6c57d264155ae20587408d0317742ff8680aad317fc3a0445988b21d02ab3c05700b215eaab2c5c905511bae11186eb0d8d08c60448230aac7103c21642c384420b0a8f1d1e303d5156e2f1855aaa9f14f4aa7540780fe501aab0c033006a1e0aaafc46929ad55763c487b0aab7035c0835559892a18eaaabc035075e5472aaac175068d55462f89550aaa702640cd47a38f461832aa8c4690c111d563aa86089f9b06747e6554f8c961ea2aa6c5b50b920ab2aa5c04500820a92aa4c5d30b9e30d2aa3c0b10bc20a32aa2cf3d03463a02aa1c5e10e8155067c981af1de554fe209850a8ecf17c43b3539f84f60d5a7e5d39f22ae0d6221bc4370892172a739cfcb033e39caa9ecfcd033e39daa9dc09b018154e608080c4aa6f16bc2de844caa6b17cc30555338b2654c63288576a2fb3bc40d78f909f7f00bc8be4e659cca067c7df552f9e5a)) (q (ReplayFast.packedGroup 6 0x151c38c914f25a616942d5826f0f661d2c3c290f5251657cc1a189f1161a05d48ba8aff07ba2c141e291590f6236a46c98463047e15fc37c50d1a1a20b34488854315b6349c1c18d66a1a3150c2a482189b7f067497c4db9838e0492693cb19040e29ba677c5450a922b3612a8232859b24445668db92dc236849ec85c30c6e0b341ac8cef21a25b1c93a894913e2077c58b4cef8c6e49d456d42cd9b7e2b6c1bf83871b1a0b3407580f119de1a1466542cdadc236846df8adb059a349c1c38d8d04920dfc5028b7d0a862dcc2eb863d1682506c37e91c305e5506eb708da115b60e1c6c6824906fe4ad468592c382ba4b0a166cdbf2dc236842a185450a92013419181571aee08cc11b82d9059a08e412a8cef1b1a3744075885f16e61606b5b8581247936feb708da10a8a152419783311b7e35dc119823705b20b34888808504aa33bc6c68fb71ba2506c6939435222e3512a1ac543012a06d437c857f06fe296aa0dc113283536feb708da10662150c2a483231a4e36fca0d808502ce085ca204dbfadc236842a185450a92151c089944127f6085c6e880890aca0f5c6df541b828e069c0de81c71a8a33bc07494610d5e1b540f4813728694f6602a80572dbd35e66918d3b0aca34b26a1c5b90b86578269fcd3f1a3e0c8c6a14acd8a8a244458d8db906fe35e42a28acd0a8632a42a4821924022dda6bcc5450b72170c2d882fb054e0aac88895f89967081c6b149118a8a152415882371af259ac2a28549056208dc2e186370a8616c42a389111952243c4c18cb52dca506cb41838306b245243dc870319660a9c15582010132532c01b8b7702360c249ec96df9a4e0c8c6bb4cb38a8a3634b6f8cb2ad0715142a18ca90c6e152496a8b77159a0864b4156e58b8618dc1c3838d06a5506e2a28cb52cd6260c2a18ca90a920ac411b96e10c6e506cb7292d527f62ddcb418accadcb15142a18ca90b8616c41c19635229208043dd82a723ea2b3496f8b76a8370ac42e186371b6e36246f08d9f06460e0c1be941b1a760d64929811b013e5602b35d66b0a8a152415882371af308846bc566b861a15142a18ca9196a59acb034d799af20e0c6bb56e1ada20e14b7496e12dca0d8cb758d78adc35b8431b838b0b860e141a985430a8a5bbe60689832ddb15fc60b56ebadd218dc1c585c3070a0d4c2dc838f2da20b7c2a296e52dce36e2b74d6e10a8615145e18bc90afe2f32b73c3632dc55b96b7085b9071e170cb68838505be5b72b71c98304422bc2b70c38b0cca3742b64d6c9196d5b7e1759570adbb150c2a28b1b163e15fc58c56db89b634eab6ccc9d2daf15fc6525307a60e0fcc1f88dfca60f4c1c70856d587ce0f9470853f18a86151c9f84d7f9c1215946bf54cb8bae18f4a659148ada70fb41f98de6ada315142a493bcad9f15142a383d6ad9b378c2a68d6aad975b1ca8c484b910a2444110884aad6b5ad44ea56c98a861514a9456c7830a06248bb560bac162d02b62c5430a8a101492656c38346067c68042158a86152410a56c1a7360eeaac0c5490a8e01dcac056bf9a3e06bc6714d419a7a35041448cc0ad7b09141248d609a1b359c6d283151a195aee6b0854d1b2110fe21f83ba899715142a384cb07b15ae66af854d1af554a6a948caead6f150c2a296b6a29b1cdc8a656b796e615fc5bb56b58a8615144e8857f13955ace2f685f118b55ac607d808a862f0c2c18b5417a82e385ab57c5430a8a020c040859aaccf15142a39666a2df18f48b755718a861514ab842978a86152414b821584ae0852a0cd4191c2d58ae9cd9490a8bf33446a680ef02b658aa1bbc0110a810b1608d945e858305848a0833703c603a407a870f05820b14351826b06ed5ab667f8de1057a367aa0dd41b1b11401e18a9006ad57100c24046ef84ce1bbab4ed69d0f895aa62e886788ad746dc8ad856aad4f17942c9855cad4b0a0406f81cea5f34be48a7557b8f4a1e1c3d850afa16a3c1c22d90aea9bb1254a6e552388164dfaa85c41324b1147ea8590f90a3d52ce953957b06354c8e1fc94b32645139e02a805909cd22de45b88b3006d54563169522a4070bec15442c98656545416442c78f8a1c6c3e387030f921bc48fa85db04d20c2c320820725be455414583172cc20c6c2a983ed0496480a160c2c70b4a0b02b51c26906d25a862fe867aad3f467c30f91b0ad3b461c9e64f6d840e3db2b4dc1a31cf55a6606d925325554b6e0d58efaa1db121c87692db06921f142d29164ad2f121ca9f47a38ba617cc17587a32a8d5a5617482dcad03192cb4055798cea55e42915693a6ea435caed55998a7656628c6c53b0bae46348a456918f6619fa217c103290910a6217859f08515a3eb3187b2a62747143df867e8cf719ecb47861726255a3e8b2860f0cf55a361b3939c8e431f2c390968b861a4e0e3249382ad13177c13487210f7a05f48a78617068d176630b914e8b5b14ec2ec840b0b5953fe2bd8577073253fa13fc30f04fe0d6a738c19f1ce15a1e77581af1f115a161d884b2ad07081c6b356818bee4562b3fc64524c559f620e839cacf7191c931567987625472b3bc5a1257559d62ee92baace7026401b55598cea5562b38c56b0f0e118a8e0d1c1229d59be0e9809f03ad47068e083468dc3090c17986fd0dc21a740068208a59b05fc96686230a0d) (ReplayFast.packedGroup 6 0x1be690e8de28dc308fc19182228c9b0e2c6de45818a8a1524066947f056208dc6bd45698c8218fc563454f81ea57d417942c181d203d46754215835206ac670401d8a8a1524160864d0e320074370823319de01ec2c086f8803b1c6432685690582085400e83612dc216e42e18637043a0c9418f82e70a9e34940dd835a8e33193410a801d06c25b842dc85c30e32087418f82df071a368238cc569067e5b8400e86e10d8a0d7c1b083908dc3193400e83610b72170c3c282de8c9b15242a185690432085400e8545046e1b846af864d067e0d8c693960a8dc315242a185690432085400e96e1063e358c442854510960b0410a801d06c2170c31b96e704420d6c48796c68c9b15142a482370a8615a410c82c1042a00741b096e10b8618dc6ba8d5f0642348c02a864d06b6136cb638d05062a2182326d60b0c9a081c54b4569842a00741b096e10c6e15142a492d50ad208dc3708af12dc635d41908d230e321e161c68d768dc3007410a856906c61b841b0863725aa2c842a1864d0bae452458b87bb0e6e2c7cb078afe8dc315a4b6e464d981a0d8c58c4569803a0d8431b92d5050a0b0410a85b90b86150c2d885450a92151c3c2887f05f64b4416f82a901b208741198cef0082524401b808907ae1be43708569195232bc62a89cb0c9a17dc95387bb0f661e248cf91592c6231ccb2f8c8c8dc30b0410a801d2dc215145bb8b53122236dc6fd8321078a34ec0a28b5c8ad315142a485b9003a0d842e182df046608e4677878505620854b7086290ad25ad4b64866b11061b849f184a51b5d1b8619886e091075b5c65046e18dc250e4b5d96cd03ce4cbcaeb46f9803a0d843c282152dc2150c2a28b4113063034b7685688583150c00e82150df2220c1b096e10a8a2b9c5028a61144e58743c28ba913c6081c160857f14c92ea600e8361042a1be45738a272c3a1e142dc85c30b622ea2573c01d042a1be41b085b90b8616c41b2836d15e21e145738ba985f652b41544ae7803a0d8437c821506da0d9457887850a8a260c5a0854311065b8454b82072dda0b02441cc0d06ca296a37cc54311061be44e581df193922166938ada8df3220c00e81b1003a0854441836d0b8618dc1b0835b06a65b8437c8adb12162214488d6b716f5242e2dc85c312151be600e821511060db42a485430c6e0d842e1835306ba08641ad96e10b721be41608d27110a242e6779286910b18a433593311a751be62a485430c6e00741b085c306a60d7410c835b2dc218a42be866b26621be41038d20910715242a18637003a0d842e1835306ba08641ad82152dc218a45028a5b13c6081c6b182c1064215f469093310cd521fe2dc85c300a6015c17347858b72170c2a29111288a0b7a38ccd73042a00741b1836d057a289c67481c91b0d1be6ab88ad08ad336dc9f783212db5153e54b8543181a5b842a4821919662d02166cdb7063e3622160cd631ae20c7c6778d5e842b2f3416085451792085457385f90a862f0c5e785d705d215fcb36860a842b0b0417d8a8b042a0e342a182cd17850b065e68bcf058215145e4854317865b84314857f0ad2153c3258ba909f219aa2b4c2c11b3e00741b085b90b860b7c6c482b715cd153e2a28bc90bda150c5e1857f043a15a4ae3878485832f3c2a18bc30c7a175c2dc801d06c2170c67782df15ce15f48a487bb23ea1bdc39b950d0a9e15145e485f919de15f443f8883003a5b845e6860b0c12090c15b83e917760b046ba46e1873e12a425293e9299500762a2801d1792150c5e18bcd0afe1b846f083831ba11b862a2801d17922f342f68543178615fc5dd8bcf1102221433193d30e321b841c391031bad1b8637c86e08e33175c1c191491bae45343dd46e18a862f0c2e185b10dc11be62a1966917851b861538a8b059b4804599401d859a0e3400e46c58a8a152412882328b03160402b85b90b860e0448585818c6e5b2a00ec01d0df22444b7085b90b8615142a485470b020dfc6a18da505c6363c38c8233222202246b383d7007a37541f3816101ea1b8414294790d89160600e86f9059a2444b708d49180e36946c787191ace3ff401e816101ea150c2a28b7716e6218c2c04c078df20dec00e8c070a862d045b98a0512be0c342eb863d2b9935262dc85c30a8a44441c182de980f00745be46c58a8a0dfc6a18d8f199e44441448d66803b0b341c1801d02ea1b1437c85c30c6e150c2a2871906b65bba00ec5c30b721be490b96e10a8a00741bf82df05c635248888d291a1900762e185b90df2485c16696e1003a136c6038d291a920b6469f4d29808615242a3809f022a00da00ec6f9059a5b842a185491a520074042807f042e48cca024d298b72170c603c38305c500762e185b90df2485c16696e1003a15140a38c07008a44448bb809f1a7d301e68694050696301a00ec6850b72170c2a185450a92007401580dd010208cc10b90b905be50141a5835e8d8b1be416686c507061c624f8c5d10bae32b238cc5b90b860b7c6778de08d8b0cfc166835f050a1be448896e10b72170c2a285490a8e0e0c6d282df1b1e0cbc1988233222203d404480851a1a359c179911709b604dc01e86fd1a9234a408486c5265e06a409e8dd5096e0f6237cc911059a434456d830912920d745788b210a862c642eb863d0a8a2c6c32696e10b82)))) (q (q (q (ReplayFast.packedGroup 6 0x4fec10c8d911af637bca1b82850646181c8638bbf05ea2f2c21182bb0566463200bc10b009a37940648da702ba00ec2a285470d6e1aec36091a707be50dc1f18de307b212dc09f832319de35ea005c0051bca03246d3815d024e00ec02a80690d7a1c5435d80f7001633c402586990dbe0f046b4831528de04b46a68109002e082439d8cd10512364411183348e7715242a380412ce50f060028de501ee01a40058cf1019251146c8804b1b4e057401d85430a9244f49fd82191af637bc14287d6801700146f280f70d7a1aec03480550192369c0ae803b0a8615241e08d91001635a402282c51a9a44f49fd82191b7a35ec6f782850542160466891dd0df1002e35e86bb078236440028de501ee01a402a80c91b4e057401d831528de04b46a6800b002e0b1434c80410dbe33441448208878301540648da702ba51146b4831528de04b46a6810907820b1235ec005027a1af238cc251059e463a35ec03b000a379403480c91b4e05748d3804f1af603246d38543227a35a418a87d480d30f7c1f783e30e32379a002c0051a9a04340648da702ba01a409686bd0e2e207c064873b1b4d1be604880f1016501a60028d4d0192369c40f815d0076150c2a285490a8e0c546b48dbd288a085c9fd8219054236440448def050a334407894470df21aa2002c00501d2243a002c0c91b4e207c0ae85430a9221fc0f489e31ba601a418a8d691b7a011410b8027043244f41508081050a35ec668878501660234047917719e2046ca3d8d2b056200123c2c7850d51207e2a18545047209346f784050b3501a60648da702ba21fc0f489e31ba6069c44186a90dfa289c1c380c91ad2369c0ae8d91109601a4a958cd080d300ec14480b3264a207c00980690d31212e2e185b110960aa2513c5430a9251146c88219227a0a149f98d7b05e60ac415c925319e1220e06492c31b4d21fe0648da70db20abc6b487858192369ca228d910492057401d85430a8a15242a393fb042e37bc04486f9a65e1be239dc15d06710abe36c8713036f057412282ae819306dc064873b1b22056c4418a270db21e1443f4a2781ea07a41c28dd313c706cc487cdeb29d633c23c2c73b1b22092c07a815b121e00ec3c2869c9223092c9974883819206dc0d18cd110973e546f4483f853a36f21e0c0790376051a064cd4d0782334406491dd281e20fc4888dbc8783243c0db940b1ad20f0444182472d8a37ba1e0c1b7078219a46f787858f0a212a1e0c1030082379cb6983c107ca37bc0b48de304c24472487c04f121d220e6de888312230e246c8488382b6353401d80f50d3a1acc4418cf129c60ae4487d6d11af5220e02081270c6a18dc2a4854700a6025c01b8125297637aa0dbc127007618d431b85490a8e37940db96d11af6013c09e873b1b2208f40ad88831ba6243c15882b919e2014c48889e3008203ec04b80371b72036a4f1c9112da235ec39d8d91047a013c0db803b19a220fca2f49118e763644b688d7b0076013c09e823d02b637940db88831ba6243c15c8cf105620704920490f9bca24440db923c910708f402782b7122248f241fc5430a920a14144930f1ad11cee1c48dbc81935b4401d8d7b009e243c69581531106212c34c80c9027b03dc6f240c9827a35ec4878d2b02a6220c01d804f10961a6408580c913c620fa064c2b101ca1b0c20183f71bce378ca3181a701920384678413d9af6243c6958153110600ec027884b0d3203dc6f2813d19a2243c4258d2b1af61b9c39d89e308060fdc2028de71bc637bc25e82250aca00641e449e3824e18d499d84b2909715142a383df078219a46f783e70df30f5c6f143c187be18a431b862f0a8a1be46f3413d9af6243c69581531106013c01d83c102791be61f293ff0df10f0635880e50d3206dc07f8cf1035e590a0dbc9e31bc904f66bd890f1a56054c441810b009e1b0c01d85b90b860e3c6c88a2719e204f46e982df064a51540d381b724a6353209eca2719e203c434c83df0d8618a431b862f0a8a212c09e84b7243a37ac6f181cd07820efc5194a2781e21ac4b21884b909637aa4f1c3ef286e19a46f349118c0e21fa487cd7b071e364411e804f007619946f7878502b603d434c488589ae0f72441c24110ff19946f7484b909606bc678484b835253a46a64581809e090434c42239a1e1b146bd8545044651141108d69062a2562111c16104460014695422380aa088c021811322ee212c43f823f009e4ad44418581110a03a46784885812e20fe0778cd08b034ad40d380550086044c8bb808d047e013c2c08d29012e03646a68cd1107e067c8d445819ba6087402785b90b8633c41738581107e4a82441c1a700aa150c2a481c7037a33c47bd8d4d01d24bcc441484b90fe088c021823f009e17042e185430a920c8c18f8d2b1ba6015408992b522ee069c0e381bd015233c46a692f302c2212c441d46128724a8243fc5430a8a0f7c8df83df279250da425c0e901de33c466881c705a6025c07280da84475114111831f070e374a3c2c3df2da60f9c38cc4cb1bc5088e687815d047e35a40f8831504461a8438783328dc30a84a3c4005800a0c8c11f8336844f025c05f4005864608fc02786290c6e18bc2a2870f0e2a1b0435086e1044e001400b813f027612dc0d781a91bd633c46a694eb1bca03dc8d383df0782) (ReplayFast.packedGroup 6 0x94c01c80ef033e382c6ab81630016449467c8daf0096098470b83f3049a475a130c1130c6a001457383fd095e067c6ab800b19f2023c8928daf01de150c2a383bb0842059c67793fb1b32360cb5e8d6d05720a2437d946c84a704f466c411395ce00141fe81130a861514999859a8227094c0b185430a8e001457383fd0776108431a84af027a15142a48bbf144e2f24119823919b2366408993ff222a278ca008ba900161a92089c13d15ce150c2a3800507fa0eec1298bc919b21514888884b0a9208cc11c8085046e2efc5138163084218d4257804702260aec0a3808d01b202d4487826097932efc09e8cd9284e04f4513825302c6150c2a3800515ce0ff41dd84210c6a12bc02385450a9200e45e493ff222a278c4428699218e477414280b5298202340488c0722ee045410c8d40980f014c67c4bbf8d8a04f45df8cd90d8a094c0b185430a8e001457383fd0776108431a84af0a8a00e40778bc927fe44544f188850d32477405a94c1012233e40058d56979303bc01c8163000a011c15d808d016a477470b8d8307e61602130c26123d92efe2a185490472085c8ff4ba98072150c863869d050a0a24354912f293a34f2487c54500a2012c2b78cf28d4b00e42a1869d218e1aa41428289298244bc6734261800a15142b789e284a7150c2a3800515ce0ff41dd84210c6a12bc09e8cd701de243c35286af04a6059c6cb826119ee03bc6778d810572590c0d381af17510986573800507fa094c31a84af0a86151c1dd8421027a335c077890f23ba1b5c02980ff001635545df913702a221fc13091aa977f069c0d48ba9a56a34c2129c635000a2b9c1fe84af0a86151c1dd8421027a335c077890f23ba088c01c8e1104a6278c6c094150b01243e05a94c1012233dc0058d5484a72b9c09e8cd70446278c7088df300a203bc01c85430a8e00141fe83bb084218d4257825319ee002c38c8d551b2e024412584db121d094e07780390a8a1524a6086a9046608e4129887f265d088e111800495cf382c6ff80f7000a150c2a385b1027a170422983bb07ea0f7c21193fd02c62b9c277875f0eba1b645d48bbf19b237d401c819f00a2355c8d39125049a36ba5dfc0f703dd2ea600285430a8e16c42e084530776100470b4ae79bfe00142a185470b6204f42e0845307760fd420083df0112021c2118e1715ce09346d785450a92502c11991fe9633330ca058cc895cf12dc58c85430a922b9c10b884a9633523ca004ae782c603dc9fe91d6827b00141ec813d14c303dc6ff47059aae067468b413d827a0e2c6e542bb80aa0aea09ec13d0e751b6e3208704827b00142a2856f027910fe1f7847523aa13ba09ecdf51c160f940288163000a100409e83d927fa4fec6b6803d0d9e08e48d3869f0db612dc21f81ed034e543a367c5430d9d03b60d580ec8dff1bfc1794a2781ea03bc663490f921e1a648ee80b519b1278eb6a8df307e637ea487c16302aa34c2442c051009e35f2441c43f1be921fe0b181611b59212e01e8039198520fe0d591e329c5207e07b8cf48faf00ec01e8d028f0b38446ec8dfa8e7718a433546df82fa34fa367c5450b351af62b78df08c9b054caab443f9c1612f469944238c6a150c2a383bb07fe12ba1eec4470a4d0f662a1854707fa10fa1e0ce0308b637da19ac63d2c650bd62a185470132111c94994a28567015408d873a84470fd4b6742098a2214b20b3c5430a8a46fa09ec6350a86151c20096c081674ad42714095a63202ca002cdeb027a001468780951a56059c0898209000a343c04a93bb1a5508262948146812b088c6f381631bd604f46f485111a9a082428182f5012a0accb678de3097a26943678535011a02446f2943d19a1025628184b7066a1b3c04a8cf08567088c1e0840505650f061ef82231bce37ac09e8de90a2235342a285471bca14d41ec83dd080d0cd628184b70a521b3c342809119a108266f48209027a37ac0028d0f0c5214446a68335094e067c66884430206491ca42866a866b37ac09e85111a9a0824015943d033e3342104cde91bd604f42888d4d066a379407b80051a1e0f046f3816307de08241ec84db1a550f660b182f502220f6427991f128050f662a28547096e12f4a538de28413379c3148def0cd60824a058d2b1ad251a4a0943c1800a129c68743359bca00146878535094e379a17ac0051a1e06a40d78d4d001633c215dc11322ed0ace314864d0cd504f609e864d0c5219ac111c0051a1e129c6f44209800a136c687413f8392138a09ecdeb000a343c31486350a86151433186651bce369c0b280c91bca0fbc09e8d91237e0fec29584db09c504f66f28deb0a8a151c12480f9027e04f4028804d1bc62214695413fa7f650e209ec0051a1e45046778d7b09b6510a064d6af00d3101424040178886149a005c0531a5100166f5800b000a507c09e8cd11bd23e540348d9101ea03246d3813f02ba08246f394831a56042c00b81308413049c31a84e9096104f600581a3000901a6005800500d2068c66840698016001441f941e801703246d38249048a3644a228d68800b00140648da702ba002c695810b00d2334409f812d027a005a09fc0c91b4e150c2a483151ad236f4150821880d3002c695810b009a00146f280c91b4e057401d8cb90a8615240798017025a0c546b49445227a)) (q (ReplayFast.packedGroup 6 0x1ae439284a50952108c21080b52652088c14e82b31a650a760028007094a355a111c005000e129466c413385ea056c01d823b000a001c25284a90846108414e83d9144e4f94099822306ee1b5c36c80b5198e24446694377800a001c25484a5053a0f649f2823b144e0bd40ad81ee8267001400384a9094a0a741ec93e50476289c17a815b06ee11dca4b8005000e12a425293e50476289c17a815b0846108435c80b50266332418a93fb198511de00280070952129414e83d927ca08ec51382f502b6108c2108cdd016a525a1bbc0070cd2150205ad1dd0d720ddc05a4475847200140038249047a36dc6ba96af00ae14048d5429d89de1504278823b08ea0a74126824b1b1511d61f88474853b11dc14e948105e911de277829d0b62001400384a50952108c2e0845305ea056c01d823b0842044c6ff82b307e23664a0b8d33049611dc02691d28a83001400384a51c2d13c6333800689df198c003429d847603dc07a8d9484c3001c0028545053a15bc1308d4e853b33cc2638cfc84c315142b794eb1bed08ee11d8005000e1294254842308420bd466c80ef044637d4130829d1aad09860028007094a08ec66c80ef07fe12a421181671c2e0bd40ad803b04c210841f384ef19f2530435491dd265e16041268d832da236ba277c005000e12941ff823b02ce385c66c82f5008e014c38c82c51b064f6c699443f81de0a7639292f10d4908ee0028007094a12a468b823b053a001400384a5087e13bc67c8d571c261c9426386b71bea1abc076443f82b608ec14e8101000a0f641308007094a0ffc25480470c6a18dc02980970e3245dc084812502d6132c04588851bea08e412f843f28a20f8c1f38e08847704042a4854325e600141ec8261000e0ffc02382f509e258f411d817088eb001423a80068477016402b804900aa207c0028007094a37d46e18005000e12941f18d6d1a66360c11d864c89e30bd40ad8005000e12a42a4854325e61f5c13084a51f6e04cc35d843f09de35b46d78e13048a131c6fa805107c6469a277c005000e0f6423ac4a51bfd10fe00283bb87b2001c2528a6085eb001400384a9094a345a130c005000e129425493e502260a74129c005000e12946e54113800a001c25284a90e09001e0028007080215142a191bf000a001c20085430a8a4934130800502264fc42a18547000e10041dd844728661084255857d0a8a0bd46fe8d1519ae36b46c08d970076068c124804f087e094c1f1856f1be510fe4dd833513810bd6002811327e2001c20082610a86151c1dd8447286612aca2982f5087e11d41f786cf0472096c11187d7110a475a23accd50346344a21fc5352846068c66a42f5800a044c9f880070afa150c21f833513760bd423a443f800a044c9f889c1087e11d629a8d9485eb001408993f10a86151c00384010776111ca1984210a8a1fb44dd87eb05e910fe002811327e2150c2a3800708020eec2239433084215143fa87f313820bd629a8dab19aa092412983e50d790986677800683d7150c2a4942725e647fa09ed40b1ac1001e003873b28165b448ff4007800a044c25580071a2a514c39d822304c2001408993f11bfa03dc98383cb1aaa04f417a8cd6827b001c002811327e24c1ca298d151bfa03dc39d822304c200ec34c86b91c2237cc99786d9027a068c9a1854103d634c408481a7249d094e002811327e212aca2994230d32068c8ee80b50022514209ec00502264fc439d838b287d001e002811327e2094c00385350e76001408993f1260e088c1308163027a00ec036873f087e13c209ec007000a044c9f884ab2845001e39d800502264fc49838223000e108409e84ef04c2058c196847523ad13be089800527e24c1c39d82230a8e150c0038421095604f437d83bb010e020c130816305ea5244060802b011a13bc01d83cb0d3a1a7c6a78ce30d6612dc25e94711a3e069c0a444ef82c634446808cdf01da13bc35946fb84c2058c00293f1087e344c01d869e827b00149f8881f292250ca003c00502264fc41298113000a4fc4983873b027a088c003826102c60cb43a9875b08ea1bec34c806d23ba1cbc3528785095634423c2d3f10956344c680847708b6181c66f8d191a0e03f4a7446fb84c2058c196847500da1cbc37d475b800a4fc425584471a26344422d949119bd1d4e089800527e24c1c39d822304c2058c39cc03b23ad1bee00293f119aa11dc303838f198d1a960cf949c88eb00f401c8b1884c35b44442400782c600149f8800704c210fc23a875309df1d7427a443f896e058c00293f11be2014425e8e031a5e05a4a398d53079612ac68943cb833a0432130c00527e2094e072881f2866025ca51400782c613bc3ad8739000e03dc07a881f1be236541e587191afd001e277875f087e001c6f8413d800a15142b78163000a044c9f8942d04a6337409e8e0901ee4c1c6fd805100721a7436c81eb034e1a6435c873b09561a7c68e84b70f0a15040b481090291094e6fd8051000a044c9f88e0901ee50b40b193070956347401d869f0d321e1435c82b30e4a3572086c10d28a104f600281a309563472089c635027a12bc0898cd9033e355c89282610226094c0f281e70c6a001425785450072067c7058e171b5e355c1f9824d001633e4025806d0e7e13c42b784db1105094e0898635095e) (ReplayFast.packedGroup 6 0x590a02fc2fb2a95016e02b80530b9216f417340498a9a082c1d24009809e012c3728f791d7e0124004805f1c96018402d85e3225e01747b88fb301ba3dfc1448837105e028c2a68fa7087a3e7a06ec0fd2b2d016e0258ebf0dca016c7d380ff2269016e02d8fb30146037202dc05b00c2017c72580090092012c75f804f1ef209542aa85571f3e3dc4212882305123dfc07e830481bb018402f8e4b106e227c05887ee80b7018402f8e4b009e3de4372912f00ba3dc47d980a3120a227c2a6805b2c0a3e7a030c05f1c9601240278f790dca179c2f2805d1f6601841fb805b1f4e028c44f4061809217942f3804b1d7e1b94b028f9f00c24c747d340618dca013c7bc80490bca01747d985e700be392c0518425113d017e004804b28523afa02ec25507f64c7a02dc3f707ea3e9c2128f9e8013012c75f804f1ef20b3c02485b700c2444406e8009054a03ec04b87b680130374142804f1ef2012c75f82d91f3a0b3c7bf82b10092002402f82a31c96017402d81a7035a3dac9c2809f02e20d740c9405d81ba01241518e4b0bce0a140278f7900963afc1678f7f0562002402f9385033e068c7b58f131f5e445c253808700fe3eb424185351f4d016e06e828500963afc0278f79059e3dfc158805b00ba017c0c0c6ff03d903760278f7900c244447b8804b1d7e0b3c7bf80dd051251e472540dd80c220cc41e804f00a215aa050c3f52c090186372804f1ef215c47d9804b1d7e158c1678f7f009201843038fa701fe0fdc23e84411f5d0186158805b00c2017c17b86fd0e62163a024c04b1d7e013c7bc86e51a7234dc02480ff1f4e028416b82d905b6035c7ce85cb28d63ecc0518a15122e0dc440640a180963afc02480ff1f4e03ec72580fd1efe02040278f790dca08bc11a86ad03f615c47b882a91f660a2405188368093012c75f804f1ef21b9469c80490141028e0c086071efd028606f802f005a0284051913104620f5a024c04b1d7e013c7bc86e51a7234dc16b82cf05b20b6c13e8f7f1f3a172c06e946b1f66088c3728399081201243e788b5044a089c85d822d10f600dc48b8367112208ee0c283112a31089e025804f00a20f4448689170bee59c2112c7cf0732486c1ea822d2a5a21ec48b836703a6061444842238dca181c88f8fa683e302842e54181809e3de40258ebf1a6e34e43728181009e3de40258ebf059e094407e8305053e3e4a0c0c2cf267e15cc91041718346067c78981151ed504ee0d48155281904b6250863a80cf0a4c93c4065804a04da031c005073e1534b5c93e306463482003c06701ca001407780e9000e018ca198cbb02661c6466e8cc5027a334c1c9856500ca32fc0968cc1022206a409d83c90d96500a09dc13d19a612f4b558cd6825b53ac66d406581de018c0039433026633740748cbb0e32331409e8cd30aca04b402982c500c904b600285430a8a011447f854d1985019607780631982001c665829700c603bc00380e919761c646628cc3000a50cc0998cdd0a9a04f466985650a8615140328ccf035a29540e48cda80cb0b4c9028cda80c7001c07b8063103e089c6e1406380c6001c099838f0e75018e0748063027a33cc0028007026633fc2a4854325e6339c2a6804101ca1514201806519c21b146748565120205c4676832317790196201800501d2018c09e8cf30726001c0998cff0a92150c9798ce70a9a0104072805502d6022c1288ce90aca019439a83a5084211ea032c06700ca1c042c6406380c6001c04b80e501be0beca7241138c920c34876406380a6010404b9177000e1c6409985490a864bcc02d80e50c6e044c06f82b10f3a018c09e812d021200142e086350a8a347c6908d231a5a35e4a1e81f1072608944c1852102761b9a09ec5450a8e534a096c0072976089c6e64063800e025c07280df05a60ac40898053008245dc0848719026615242a192f300c6019469d8d891aba35c46f082bb1a3a067409e812d0d6e1a84a5f838f059904f62a4854325e64fbc1c48dd08277001401f85430a8a07c42a6868f0302321a099c40502cd044e003809700a601048bb85490a864bcc084943d000e1c64031806501ca35b46c18d5703e206a406f82b105a6376c19280ed8dd604ea003c0f501ee0b045138d95012e50f46cc4005800a08ec00383bb144d001e0028007094a12a4211842105ea03b466c843f1aae044c69994831c25044e0028007094a13bc70b813301da336417a934307ce044a099c005000e129411d8d99026611d43348e168267092c1268247027a362a089c0ed05ea001400384a50952108c2108113087e336c2638cd28227001400384a9094a03b49f282230d8616c421185c108a60bd4210854504c2044c0859329035e1aeca0186ab096e530488a8cd28227001400383ff022637dc2658d368227131c69694831a9d03b6002800705ea0f6409982b3053a1c9435d811304461ac425283ff099637d4028816b00aa056c01d80471bfe0f8c07691a719f208e4b584133800a0f6417a815b007608ec00384a502661aec6ff8d991a66013470984c71bea0f8c1bb91a6826704cc17a815b007608ec0028007094a150c6ff8d991a66013408593291c2604c412981df098e37d41f18377234e1b1ca2a838b1b5e0c541918d6d227a360a1bbc5430a9208e412182171ad9088e002800705ea))) (q (q (ReplayFast.packedGroup 6 0x3a4a7147858bde2882073c0e72c851b2e24686ca80130134004475b8cda53523a9c671257d1cfe093945888df17c4237473d8cda55aa39ac63f29ed1cc633895688e5f19d4a834719807e495a382c5d32abd1c0612493be8dff1a4c38d830b257616841a046fbad1e48aa37ac5e507724384100820f063658b4373c01f0772124c8cb917f01761152372c1ab1d791ac624684f9095d1a96352881d0dce1a9447e88c708da2462352c6b10dca1a92375c533245d1b9e02980550dfd1a963528805115e22fcae486e68d4b1ac437a86a5100a213c31f86e70f8a1a4c91586eb11351b9e96e886a8d4b1a94373805300aa1bec37fcfa5035e3c0a37dc1df08da1fc2352c6a50d62200c375c41922191a9637386f50d62014c02a84670d4a3e947818533035e1ffc31f91fd09d21baa37ac8150dce077c3fb46eb80b2015424a86c28dcf1ac445686e58d4a14cc24a86cb80b2015427c86c38ca6138a35ec05900aa5372358c5310d611ade7d1845b1f4d1ad60d981b11d7d1ac6352805300aa2014355cf07035e3eba352c05900a642ba350c4c925291a3e32d935489b305a40a3814d09b24d52326c64d1d2a0f94747464d87c60fbc748458f8a5614cc0e191848b1b007c88343c781d220fa157c15d03460abc89b40158d6a1cf40678015078d16061c983e1074d1096212946c8ad7026428881948acf123432991f68acb159c3c3845c8ac7196c995455788064cf22a0c5f10e6e1d3c234926e8a43102c2f8845c89e308fc191847b866e1b240a043ff857a0ae481a43899dce3b6c15b8ef885170bec96882dd22865382111c5d504ce0bac145410d84d20c2c10386410bb61eec3dc87b323ea1bc438190f5219e0a2cb30828f062e0c6c1a383ed049206840ae810c8333007c31991cf22f101f60178033033501ee2f3827701760aa203cca53141e0d9c50f4077807a4bd2023c4712b65011615282ab03ee085a021c38525a901061909454803f11ec021801f00f201dc03d807d1092247448a88c30be619b431f85d111f212042368041114e102c91587bb0e6e183417583891076225c111826b2b320662020c043123a174400f88490be60104022804722a21eec39b860d05d20bac41d85e707fd13be2e4845089970baca8043898086007c42482e905d620ec02080450711131e1b194f888f7010c430447583460674726443f8c824b2a211c2212d010c1679581a31ccd010e00f80770082011403d847505d20c141c6954d0086244c21185fd0082011c11188f3120e10fc2e787990c1a119423888a30bce114223ac0431226108c23a82eb1072552c1ae885911260da43cb8477a38a1f3491344758086244c21185fd087e1e6423a8907008a011cac1855f0b9a544a21fc043087e108a23ac5cf11e6183423688ba887f598c43e443d86164c52211c043003e211a1ffd56508a10bd61b782f487b31bd4ae943bb8ba20bde1b482f687130d741524377a2a2183c8c0404386ee0e9490a801f0086011ca328388874b1744971438990864654436437790aa18fc1bb922b0f66315c00f8845232a21e21bbc043008a011c44e885521c2240c2eb838906ee191ca3288ce8713007c422836f10f10dde31f801f2b26211217bc26b2d410bd631f926885b70da43cb42d98612082a169d15d22a10b362f7837129cd0b063d98c5723310a7687a8c5706d64c2a13ec7c90e6e57fa130c5ef0c15088e0228047250107ee86e91f3219d017e1908e3c803f098400f804700865194111804510ee21f4436855f21c215f4433887903f617bc90a87c90e6e18242388870803f01e40238261044601dc022807b00fa017c483855f0ac215f42c989130b5e16dc2e685e5003e17bc41c829b11260dec16f82e905a5017e111864904c20a74160827d105a017c44688510c7e573a13ec2230bde011c0219465008a157c87085610b26179441288212cba209c247827d10521f2c238869523f10b060228047120615842f28834853b0984160829d0f8a011c022827d1206164c2af429d8d260a72160c26105820b32169c60b0f32315c13e42cd844617bc2ef807900ee0114023807b00fa56d4428855f21c2164c2b0857d003e16bc2db82cd0c12182c17482df06f6221c2388888859b1e6c162c6930cfd0b0611185ef0bbe192414fc63f24c50986130829f229221f214fc29f229223ca14fc29f0f8a1f2c34a91490086011c16088e1091e12cc258852509d2228c86688ba8583011c021946511a6461cb1b88ba853f088c3248683230217ec459429d9226437442a42978c7a48aa130c22304c21924023804328ca1ecc62b918104461ecc62b88cf244a22ca13ec2230c921a0c8db85fb11610986023804328ca1ecc62b822310da489443442538bde09462e8926284630b8c8a282dc845b17bcb2e42278962123c29342258c364602111c223008e010c24784b30a4a229c48e85dd096213a447c807900ee011403d807d122a11c446187b50be247e431e877703321cdc9c5855e844723a44408223114e011487089090a76011c021946511b6193c2438671123a175ca6a8860844723a4023804328ca236c8fd876d0f7a2184b3a891c841714ec8f241fb8b9a175c2e89583120505c6243937880bf0d7402f40dda37a16ac96640a3a79e141a04ace2f033e3c5a047c1611e61018604780e7012a) (ReplayFast.packedGroup 6 0x54e268862a8083054c19080410d920cca67ad2ab006d33c681e90690c0e41ba3f6c3110fd933ae5db836f162533a69d9837d2a050256887809499cf3d8c0d78ec899c706b40d581a91d6d004615c801099c306ac0d48ebe89e3055c2784cdf9daa3b8c1448e2099bb0eb401b42c984420f1416445ff8bbe099c33684130bfe335666a87410ed61eec8d886152475335630f86132295334e0a1817299a311b42f8841308ba46e48a842bb92ca25ac4b8896712d225bc23682ba999f0ec42af4cc98296073a663c67912c90d961b289748bb3066cb3e8036868309a42ef85d9068133164129128998709c465fc5430bca172a0ccc637033119ee134867a997743d462b830d06ce4e0a3f7d0dd0c7e043447d8bff10e504363dd91f5021a4b7a386c4130be21fba2acc5df2d4513de95891948657123427b84b08593032c2ff832b05921c342d5933683ef07dc10943978c7212b2067c24d007605749974001809a0b9406780010d210b460829484852307d41688057080215648978291104a0e5a085c4bd021652ba65cc66d254532ce9bf860710ed32a63009532990f0214adf4c078506172a5f9c511039d2f464618c72979305f41a391cd0f252efe78c81a31ca10b0e1b782c295933d140ce8fe4920300b456448ff91fe2402119c1fd04652ef64b1899506ce25da5d4c36312e919868928661095d2e8e0d481af1d9d2e460be8a2297130c2c1868b3280bf017c72d48a7810e04dc4534b198c9219143238ba294ab11c452a4ae986c60da45c8490192022a5a27ac3ef09e92b9eb37819a948b05fc4938a45143d05fe0bf897f02f22fca0bfc17702fe26ba56bce391cf20c5472f44cf89f21234329964d099e138a56ac4f9091a194c26d923f2cce138a141c1ff05062b260158312958f1d148b84ac580ae09540454ab78df21f148db470182c21c021d3c745230e0e9a557c1f904312a4e995863b24e2066a542d4650142159a53ac47108ce2672535c9bf2b96263a534cbb306de2c3a530c36f128929562348aa4923b3a0c0d18f3e80f301e41b5891c944f26e44be836712d128862a682cc93d3194cb2649e3808e4b9c6004047808e2f4c2368bd093bf0a2473f491d97760d946024915922a2b541b989f2922b0dbc1b889e4920329ac1b78a7a91ff23fc4804913807e00f401c8e5c922324446028bbb06c62c5a488c91115d20dbc5c1491186d20d9c570490f95e227a41b88adc921b0d9cb0f4909a772086c17e82de864f1924193490787ca1a7a267c4cf07ae599cab04035806600d418949059ed606bc76845918a9a0fb42c8490397120c245a0490195160d8c53748ff86d20d9c53446f98e36461c0be94f50a0e16ac37c48f98b3e185428242cd958e0b343e28693254e29d2166c2cd06c22b243b88a8491e718fc5ff48e98a2a0652470d69b1e6d20c620e841f006d0b361668ac6874f103c2e98471074e1422166cac9150a19241668ab7158a15a62f78696859b2b1453a8a85159220c42b482d3059a2ffc55789df10aa2a4a1a2c26b06d20d1246dc63b095a0e7c00248d3a6fa1daa467d2972d19230e2bf92de917f0c440c283549177119c62f48b5916a30cc2368c1c916b11c42348c5087570eac27f84b08f47099c3d148b3810e4a32458c5d308e25832169c2d3242922be185820a914f57a425748a38512503a449d60b06ce0dbc56b413b81de067c09d4791807203c48d3415982b20f9425e84f2874f067cab1406d8a7a0f143c840198be211b4449400d801a00640368729074d1ba62a1863a81db15dc34386890eda4ba2009c03b02b603d43484011847a1ba435980cd0022004c076414183620c840a0489f86d24bea2bdc27b06f60b8a2bbc7cb113e1a1a173c651065a0cf419d8327043a15ec2bb82e705be03f440f489f8f961a242fd86490f96489c5cc4349861a05f41a4489d8ca213e41e9889b89c606fc2b3489781621d1437890d30851224e29b95850c1122461759534876b04149e583b50901223620b839c9113178c33b85cb22520a04a908036910f0ee4a8e4883861252ca440c37b06b521f631f94b290f71744971921490e318fc438474d807200fc3a648798132064a23ec3fd08f910ae01c803f0816174c234842a90ef1ec48ad922490e300f401d95aa8e9b11c421446f98c460d1a11bc0f1047a47b437c4089846a08dc044803507ad0aee32583c50bee104c243874d08b9007e00f82ba90db007cb63486b803e547a28fc01f0a3d21a600f95a090cf007c9d34861803e3f2a42cc01f21f1215600f936890a3007ca96484f803e4e8a425c01f29b1212600f94cc908f007c9d04845803e4f7a421c01f217d20fe00f927a907b007c9b5483b803e455a41cc01f260920de00f90c2906b007c81d4833803e48c2417c01f235d20b600f91ce9053007c8604827803e460a412c01f22fd208e00f91969043007c8bb47c3803e1f0a40fc01f223900de00f80368117007c045481d8cee19d40cb47a78c6a579c00246318a76190418487a68c5718d431586312a352036b279150900b007c20191c690070db496240b581de02d209dc1110275012612380488fdf19b48c647ed8c7254523f5c6712c4d1b6e2ed86da8e7f1cfc002452188d21482367c4050d9d0c5e31f83168e430d9c39047d78b7a53fa3e7c2ff2ab51e760c4958c8f0f)) (q (ReplayFast.packedGroup 6 0x1e5612d82a124c91b1e6708904802b1e5400a86c6980f091c1268241227a3fda319c633180d37e6ad88b82814b02946ff411b82364bfa406c5ef10192e260c28df8811f056c047490d8ce255f227ac16309e9240e5c4890286c70d8c48643ab89220eaa0a0c155028122462ea88909d2b1744b0740b5834602d2749c4912d09347e1248d1e88fb056c23e4599882e567a108c599042136fe31f8dbe9d2309c49014e8f86d64d6a2b2c5f70ac939fe31f92f8909319dc4244ddf9bbe06b46ad4e69930615fc605447786d611da66cc19f19b137b643681968137026c6f6447788ee0d0a4a5c05100963bfa2b8c649129502262b880889a5303fcb5542af9e863a1483082af201534866908d2890db19dc96340d18cee21b2067c6d50db21abc0688ee91d5a3c240678efe90db0d34436863a9ccf0c8418f8f769ac309246b04e5f9d4a3b7418a8ed29bdb37b4889475595860bac58b45518eaa15426d6cdad1e9939767018d9d0c0e3862130d16722d6098272dd093213e414272bc5af0b6e0b7a729c0f701ea414a097c15b025d07469dd81d09bff041c6ff4e4f9efe3e9c726c6071f65390679e819d1fad38f6824908b0c0e420271bc16102aa3e1a719cff1033a3d5a153d0eb24f20d6a12bd48b062607fc153421b84ae086a717d4e52a8938b679e900720b920c6418949a9c5714ac8c284789c47191c21e4e2180ae07f466e4d7b86be09fc6bd421184224d1a70ed3610c19386e2e785d505992c4645f8136957b2c441758abc9c2b04540cd4e11891e148a106ccdd041a379a707ce4f03523902705cc590826323a67fc0f519fd381e7038dd31e35381e6e9819f1c6537fe9fc808a957b0b342bf8abc96232c442bf8b0e9bf306246f9c30f006d0b261b682c89a8702ec6a18dec9bdf10642964ded8bce0a542e54215842a5afa6f5c1070b19114e2f38453094a11426f4c5e70555379e2f38d2b84e60aa2226c44d02061152020c31500812e8e12c92648dcb06747a042a381820a8c04d43ff84b649921c4cd2b17461b9215fc3ff07120afc8274de5836206cc75a4de3835e3baa6f0cf4f03463a5a6edce8503463d0a0abc157002137660de92ea89df16dc2774d119d02067c7eb44759a2211d40cf8e2c9bab276c17589e69ba706740d18e529b9f39b40d18f2c9b9b16c42e0844c99bb209466e828699eb4ecc45f8cf49b870a0401b42bf857e406a6dec5110a4d350e31b86351a85004619180109a572e8c7b44d299a5234ac7fb8247207d36e672b8f1f033e38da6d4c5d102e134b60039401000a469c38c8cc10e2a37546b58da91a5a0c54a334d1188ea3c52660c0051a2234240b08718997b5b0c65e819d198136d672481a31e210ffe1ff83889b5b068c7494dab817602f4a614da7864245026d2c161227d0ab62d885c3055936862e182a69b3f16c42e182aa9b2f3ce40ce8fd29b2b16d494d4d938b5e568a6c0c8231b01363e6c78fec94d73fcc0ce8f58931729ac53a846d13150fe61fc83da83d306740f44d9182de48fa6c7c19d1e9d114e2f384529b13524c0eb4d838bde5aca386c2690e193606b4280369aff425483583211f5135f62368b2a9af70c4401b4d79977211b45cd4d759f02415c192901e8fdf2ecc5c18a830fde2ee215ac5b52ac90a1e01b88230739018614382b500c107a60f4913b0e4935ce82c8f39062a400a6b8c16b292535a62e885d52bf9359e2e8939326bd35860b094989a4f52949938d269abf06c40d78ef49abb4f146a64d559aaa06b40d48f7c9aab3f040d88f5c846b08e411a82409a5334ac6944d0f81ea343a6a9c03b007a00e47154d4f83623d1a6a6cd4d20c23e5c19190309a9b35347c1831f1ee935361908325204135262db96649a8704944104d418a8e558269fd3b9278244f268ec04d1a3934f675c81b31f2d340607a8d009a7706a40d88fe69a0b056c6824d39813e52da695c24b048609246908ffe9a53348468f4d278a9218ea690c2392786090268fc245049a3fe20aec245062a05721d4c03d0a9a0fb41d44d1d809e012c7594d17807650c2047c163011d34567b381b11fc5344e7a181b11e19339e399883299c7338c67381b303623ac2687c0ef01ee39a2683c0ef01ee03a47114d0582c205547854d0380a603ec0454d0181d203dc7724cff81de03a470e439588020e54050859307ad33de428839c944316cc2e284528e671804ab343398aaa17a20aec15d26920ce2396c05907ea022a394cfb103624272364ce451ede228c7b244f58a6a13d20f4c15b03d112ce1448a20873749841ea839b09651afe121869e8d7705a4a49462b835e3c4a268c1af1c9511f60aa81631e1d0f2e07f847c87470adc15e8ea2865f19ac28084f9029504c61ca8036801f13440ad86750b8a16cc33b8e0701ee14d47078e150a4e12942108ded08a20fa40078df90e320e4c1d1872d0e521b0435f87251ab6065c04c81a70336042408d81311a7251546e7832f071636d2007ce0707d2108407b86750cee18ac33186671c3636d4126800f1ab6046caa9400f82b61c941e586bb001e1ccc1d1462b9c0e03dc33a86770c56356c03e83f90c4e59341ea462b9a72056c0ce872503525282268ce071a3614d470784a71c290cce2d885c108a109061998241049608f481142418666405c120903e866708fc12682492039) (ReplayFast.packedGroup 6 0x98e77d8e5b19e2098c1908d711c9d3bee6358ca50a3f328c64095bb0c8e1a5a131ce5319e2058419b91a503d908a632c85011dfe061c33a9527091e3bec31d886709fe022c197948b2b16098c115822907f2147a77fd527091e3bec33a935703a52c3e58793650f6643d41a1834704d23dd204ed22f2636030404e8e109df718dc4229578989b420471e907d189a3bca77bcef320be3e4c8248157205d3bc66518c0116262da496494f882af03ac0ab4ed1a28a0352766cc011902437c5894eb584520b7228fc18b030e147c25285d89d0319d491f4e27adb23282626c45b1899347e31e8c7e980f347c6038fff048640fa6d8d2131dfe270a6b9cc8502fa3012151cd73054603126b9c44b013535268d9852a9a770d6c1af4d158cea16d42de84192a75330e31a94570009301e1258c06866700141cf833281530a0405448db8c6e18d446d4ac584b2084a4bfc5351ae51e1e9cf96988e5f330c13893e085c34ee4170440188022b12366c6cd035a4b6a366cfe703663b42315c62b1a763daa357c5d125791a9e35381ad03523e5a353cfe103623d92315c1ad03523e72268c1ab03523ad21e3d2a51a2907be0f78fe303563bda0f7c1ad03663b320c1c62b1d5d057e048815f0a56384a0afc0910b8617042d885b90e5e151c2a491b310b214ca0acc823251e00da088c4d11c4d041677d81af1f3903be33b837b05f649d41c882a51b2a364c661962881d3026470a40918122421a073d5bb0d05024608280e702be0244414852a81233f5c841816301d251e46888e8101de02440f786d50d9a14ac7eb85031b62069c0e4818302223e42074d08302c63f5c77881ab01d207b436a86af0f0e0ac4299815903963dda0accfd71de206ac074816303da1b643ae8f9102b241ec93091ef20ed057e29580e7078e057c29981c9020a039c1e3815f0a6607340d38675050a3f5c8418f9120e6058c35389111d020ac417d9491208e106496780f5030208f481643c7905243fc297415f820a039c6a485330396136c7208f3d1fae420c7789073138625fc0af8369078d35266a4852a9e23044c6534d498a66039c0d381051fae420c7c88ef102c603a40f681110daa1b04a31907b24c249aa073cf7b1ef204142998f11038a06fc0d390831f223bc4839816301d207b436a86d90d5e1d740ac907b12220ac4073951729ca54ac9308d492a6e0b8a7bccf791ef7070c2994f798a663de4788cf110a553de60828533038a0a2c7bbc91120e53dd65618a8306ce2a4254dd65d1861295654d8a55157d044e6418c6d18062ee40be81129dff27044d2897f12d626fc4d789bb090e191c18692150a7618f492a4939938624e44bf89bf053625aa03cc079180a3bfc50f4b0f961e2b0277fc37117052c3e1348c03194e328c5dc85ef0f5527b65fe8b0f215a2eca4eecca71946327c77f857f19351566949931a85cb287c5298a5113ba15644f640038c7e0c2c8e0400185ca000434886b300064c227b8c16102aa3e124efd00513be41127b7c1690cb64d5a082d087020a14aa7b4c369228d04162c881051e82526a7acc36b04f93d5e04393169e9f0bec3014a75931629d27a6c63f05a53d0e1b8836b12c1041608291251e59095e12b863a9e2b2514b2d8f14820b04142c84f1f8c8e19244b341059e860e440828481010e0ff4a684f1b9e363c7a7a1cf43038a421a7a2c5d10baa24fa7a1c533210d3d0620c8478876b0ed423c4f3fa42a259a79cc6570c753cc620293389e5b123c257427d84fa489a795c10326352c6658c86829e4f22d445d47d78ca21f5a78fca15255a299278dca1506ce3c6a170c1f705c13c6e1b88a229ceb39d472383231cc53c5e82d902b06463e3a75dc1b103663aea78ac92d06da25d2073ce8101ce3bc2789d0970a6a4242556d44b01325122285c6470c922e82116cabf156a2ab41168a9a88ff17bc23f850a9e23063441448af8ce622ba787c5ef2b593c368c281c5245d3c2e45a8ca48b23420c29a907e848f091c2c84f0984e600da783d0b50a6a42da6d8c48f0a3b14cc28e4d9ba312432a6c2c63d24c535ae1c08854875300141d487191ad51b7e5258a250dbe285a69acb2123be306267dc0bb19b900466d88d9b1b0a33ec0088d3494eb29d44c84f03986602c45614ec3a0a640e415b9092917722ec61d4e599cb20adc15e8ec29cb33b2415c8fb887470e8c79382b91d512ba657b8ae917b538e672c8f21033e38e272cc1a3033a396277fcbb9193e13dc58a4dc38bc65472092c12504fe370c1ad4d2b8f8e1c0c3e491f5040e433cb17831a94e7561c5b546878626522c695420d883608321a0c6870f8a1c6c3498eff1e061bfc1a08a729e072dac9ba8ac09dff57046014ef9994e0cd464e4ef59582329cae88c032b6a2ee2774c26923813af675e81b1035e3be275ecf9b03663af2773cee7036206a47f24ee79ed206b47cd4ee59f4e06c48494d4f9a9e3c4a771c24b049241ba76ec00507da0f846fd4edb8b8221148ba4ed5861a2eda769d1c5299d23e633f88f90cf93b3e337864524aa46da75cc0d725a13ade6018b15215a2ee2759d1490bae1fac3dd4eb1a312439433e4ead8bea59fa752cc1506ce2f2a56bc1a315ad3a8e0688a9285ab0b548954dff8ba2468a487c5d122da4d921b1c36306de243a670c5b30b8a1142482c0ff28ed))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15140e8838b0452074a0e8c91102ea074435d4287819e129414381751222194433586e51e220bdc6b946e58ca21514708879f0b7a1f5ca35925a850f244435d8287180a329464e8bbb0ba218f418691c104d62c5a143c50b2b1227b42eb8286877731ac6368c6f17d60eec58044a9994a30045898e2316d112963289380893f329c6d48c50850f18f493442118a5624720b5c6e51fb5033e06789a5095226fa067c287003a033c0b58211105636e429585010cb23a02108c0cf094e20ac14382111586129424f8ca7003a31bc0b58875230a3214243889f0cee222c91490e10bc64ec49329358911731bc5dd864f090e2b0c2ef8c9d0a761d6c5b6482b8156033c0b5888b1055227e6428c051ae649b4b444211819e43fc2538287019e05ac108888b10eb21d4652488ba30a14aa43ace2b116a381a108c287194e13fc2808c6f019e02ac41588fd230a02f46b98c850116121c1088507193a20f63b687bd229120ae1438ca7194a17446198c51116a102c21687450f761aba3d5c6771b211e4e66c8d568e4b191c3228c688df70a6422846899daa4c5217bc72505ee183c323880d17d60da458042f78e4a56242e886971a3e498a143c0cf02d60bdc143852a88b3191c22c87c50d261a045b490dd157d1a069af869716bd116690a8ceb0d110fe635787b3233e315c90a8c8123f630ba143c37d2b7209fc87f84ff0a02461422c827b055e1e4c11d81cf1062035c06c850f094a022c14383f90c4308ac9a74459ab76116431086892b6e0dbc49c46218f921f1437886930d5e328c61895d315810bde0b5852b0cde033c8c295bb05ee0d841bf84590d121f243e2874f0e6e18846008c0317be011c5e98b830ba2102c37d90bd0c26432217bc0cf230a0bdc6008beb180620ac90a42f7819e56e40b595bb230a1a046358c6d187e307c2e886af08d2102c17b87bb08b21d3c3c990e908bd1a0606795b902d638acadd91850c8e1a0422c86590f26073ca4887ab1c0e1a0caca882b8f8a1a4c35747ab8a02129c8d98e808f2707243c946818c8e0da444f86218f8a1c6cb0386170c420c345ca8b8d0d022ee2357c6af0cfd1e4e28082af0cb21e4c2e185b905c51e4e33a935688b3116458940cf819e26fc06789a50953270c4e092150ba21f1434992bb12a9116658a8d5b1601033e067817508b231ac6528c810f261db43e587bd1946329463586470d06167433f4459819e05d422c8c6f194e32142e884870a0e1db43de92bb16d911660678175095205d422c4765877220f2254c5ef18c631b42e8876488b3191c2f795ad0d060e9464140cf831a05d40678beb18da31bc86a83671741033e0c58187031a05ac28884ff0a02070c0e28175019e23c46528c0119462114323845910662c4c1a2c345113d116660088f10cea19643cf8307161e2c4c16e81fd006e196407387c51b221a4c74991491931033e0c684ff0a0213a406782e90952222c6028c0317be20cc417866f2b76191c90a85d11ab62a443e487c724c6099c39b87570c2a184c3068459098512a606781750f5612a46538b150c8e476c58747ab85f60abc41588fd04d256ec3d58874895305ac27f80cf279214442808d5b0ba20e3417b88fd105e5394717907f0952113c45a40cf831a033c60288f7980648541cdc7c50d264d7c59c40cf82d6071432c85110cea070c0ba80cf194e23dc32388450f3e0c1c5878b1505ba0874627865909fe198c91287c91b221e241cd968124ce327a587c89f0bb3435c7b440cf82d6071428881c31a3605ac0e281c305ba196402b88450f3e0c1c158818d02ea033c30092d1161d033e0b5865900ae21143cf81fd043a123c0c58187031a1444a4181c3034e0fe42ec8cdd073e12a423c8d010cce198c9b28d050f7607b43a28789019e1c14b408c2c9a37196468d8d5b962e2be49b993649a3705d415f826b00ae21143cf8307068e47143df936499b734640d18cda977f2efc0cf819d1c61313674c81a31ea10d1686b8344838f071c7194aad894e110c71c41c79c2636420b5c16b070e071a4f1c1010139071e33181c69273191c5d041d18ba2074433f86170c3a1ecc62b9167162e484460246bb9d6e329a0e8c67f0f66315c87a8343180a30049ce8b82838f071c0b5837d06fe069c2018479267234a499992291e1a36c435d81d11c711aee6ec9645045e199c1c18ef6838f199c0b5837d06fe071c35d95d907062ab449c89e3012a129ca464aad9b2a38444f146bb82d60df41bf83830d7624e44f18aad1e1a545a556c91d094e421a35dc16b070619640e3837d06fe278c7868aad0d75278e71e87248d7707040d381870f3e4f1477b41c782d6071c991838318991ae66c481d4845336ec9ab416b8452549c35c81d303aa05ac0a580fd00560abc06f46b9845235c4b109527055f140427f88328453198c333822884c7075435d81d6845308a403f8659034e098c0e981d51dfe34a435c4263845201fc13180ff1b11098e0ba822900fe1964a9381a704c619d4433922f091e061c4228d910c764d5c183948b03ae03ec06b8911055e278caca83430d5e4c4a131cefb04c633c41268ee320a908a6b558659034e14041148f3d0d72074a392c9bf18d63b3465246b99df6394c6788e5d02c207b436b935727761ae46ad87251a353cf611485012a4e13fc0458239034e) (ReplayFast.packedGroup 6 0x10567e2819f1cd90a367e68f3284cf3ccc0d18e7684073cbc73740939b720d2c904401b84ce17b429e87bb0f721bc43a081132a9e088c14695d301261054245820300351aee32782d88d67597460d46af95fa574c11184cb183608048708c528d2f1d2c34996748d13177c891454d840255b2234c649173d0666300819888c708042e885f108d2118c3828d6718ee1534b538c728d03063441d884e8c6315f42bac6010ae909e6328860104f2331230cd2a726ca2d82302c0c3018a51e4015807f19910b8e30082e28b534e6c9f38158851b17541758267051915a69f595da819b48dc06644c5aba61bcc8b844c384d60da430c446f9cf623840cf8e151fa111ae5728d34845708ac2ca953082d305a49ab446388d21c14304839f0afa15fc9e08c7284530f142fb864b0a7a121c20982290ed61da43a787890eae118c22e846f0f62130c262860508d6161ca7687eb121a1acc13780cc8acb0f14b1b876b0e9e1e2429091e90f622f6c9b88c0c850f164c143919089530d9c32484a88a832ffc5c9453f8ba6173c6149277191512a618684a88a3f1e04586450ba4523232254ccbb0951141e2e8840b08d21d9c8b8842d015e4922254d4f12d21127e2f386e689132d4cace8afe890b14ec75944598c023ae21fccbb1173a2f0c41e963687b332045838b5f156a1bbc63f42f58bc6221a116d14f0f66467c0be85090a0e16ac31191c0822714fc24487a8819f033c4e089bf0ba2033c4e189a51382255431f8647137e17bc93140cf819e329c17a8ac30bbe08b4637811316da4d8c64292bb0f66467cb1b8c508777193c3ad42f5819e2db408980cf194e31bc31f9101190a121c5dd864f06121d4c953422d819e044c637822d190a127c652422d994a30cc653822d18a109868b887450f764d92116d2ed22021eec5638ac281cf1244947405b883e107402d8036819f142c07380cf18d631b42b48c62819f039c28f80cf01ce08b428581130bde09842f783810a1619bc17a8bb916d6320c34184870f8a18c48c38c9b0772370c13f81752a7e313a17ac5ef0d064574340426185ea0fe4641422d8a1619bcac4822d07760f645dc8b6b162a320c560919506de0bac24385d50f8a0984318857d2452326a1ecd58908b10eee6518697190108b6ac48647045a0bd46418c81160e30941ec86ae81cf142c08980cf031a461407387c90f8a1d1434986af19462b046189171189d07660c681d910cd0bd634b8a9a819f044c33b80cf06fa0d7496a862d0c6e18e4200811306fa4b5431c90ff02ea0d741dd8275019e149c25495890a1612146358c6d17422d5c17a8b008953179c17d82ab2736446c1c84485ab1256b46418c8116be2eac58382f58ba20bd2200c4af247e01c404843bba202044a1d2c6510c020e6e2e9854086830f142b242f782fa2f242d295ac84a319cc2d4422982fa5a5a0e8c62911b5044e08981d106fe329c65285d1180a0d84ae141d182260d840e88c0117d6300c2f78647073645920e8c11306c207446518c6d0c8e459c3e2871b06fe2c543c08bb883a3044c1bf825082270744067811318de329c652822919420bdc2958ca72472314461983c526ca46e429042f7994231bc7138c9d22921eec3c487b118a108a63288113180a329c65285d118de033c5b6935f0f761ee439b870304522eec2638b1704f20bdc64e859323221294196831704020eea17bcb6d194e17446028bbb098e2c5c300864f26be1ee43dd830b0ca219cc47e820b090a121c64286751a82314442c8541230a30ca114c5f118a1044e17b81130e4a033c1148ca3178a17d48db86970f8a32043499149193248e43574229822608a464f8c6d0e4a17bc34187c90f120e9464d84010afa2ee41b394c7068216ac9e08c4f24c20f146599071071a412a200c877189d0e968f48c4e84531c94114411382260bde60088f717d5044e0898401194508a62f783a50d05044e28585ef0d061f14349871b0f9219441148bb923ce0d9c089834129e229cc8908601189e15046184229a6be4524357927716cd07460e8822918da329c6518c031772327c32785ef06ce0c34a6395b5262a16ac5608b1505f6313c6599050845307441148c0516da329465085ed0a7a17445dd8c6f0c9e18fc9af8cb90f76121c3a28c85245e30cc7858c512a86535c6b38ac3073e15f49e08e26845308a425442518a160944600868916250946ac4850b12220e948b241d183a2094417b8ca5194612a66008401976e23cc5b442f78c020bdc6538c031772142c2f791e706ce531c38e82650e160b9a17bc33d065a033c1148c6f180a2eec4818b6d0c9e18fc9af87b90e060c5c18c8201024e0bdc64e859323220eee930855e85ef1c0c300843f115e2b0c24282fb04e24b4425882df01ae49842008574850f49849e04229845218fc59c8b2b19761ecc9b24251819e12941288ca5194630045db8c990c7a2ffa128c0cf094a0744328866b0afa0bdc128828718dd0bde6538c031772326c2f78367197656d42e781130f322b0489095952bfd0a1e06786510cd615f425285450cda09446028ef917763274186839f0c9e14ec31e91490f721ea42428487096212b464293bb0a4a19d43cf81190ca2151491f88b3116a3572128c5d1045218f45fe8bb319765a42114c5ef0a1609420e8c3bb050e12a419e89110ca2)) (q (ReplayFast.packedGroup 6 0x3402d8113041614ac6328c4318f209e411d8ab10baa08449068c7523021f248fa87371186583c9b88c708423319411d8ab10baa11b48c485fb0ca249dc63882070aa215f4108827f0432402480a901107162ab4335423b86ba4c04108cba702ea5a748cc420b86fa063413f91011562235c4238c430bf6033c63c846d0baa082c9068c750d061f248fa87450e6e230c8d6960f0c1a31c4610857d05d6156ca90841921ce2c0c223823b0f3a00da105d10106fa063432891851886033c63c846d156230843028479235a1e8c3a2874716061ddc3d0823b06f1044e006805b254e1ecc62b820b022617ec75884690d05082e95387b318ae044c2fd8b19022644041be8545031a461406792a70f66315c2fd86830c92190c0c687bd0d2a1eec39b860508f21e7c5d2831106f1044e95387b318ae31048cc8b9280b7033c02d820b022614ac10882c3077717ec1dd83cf2a16324a1e7c46d10ee4dfc2be857f08261d5a1ddcc8f1c164962161c0cf04f30fe423395fa8423044c105805b189231642fa821118ba121c323837d1e1e49cc0ba877d21fe09fc55488c305ea314a108c6b31891044e105805b019e0df48808113031a46142fd92250f921d143a787890e6e0eec2368d690c1a0ba410883c50f4a5a042308b8f043a088406382dd15e9084656591ad186d044e105805b18b244045548c5d242a044c3e4862d0dee56445cd82c315f9082e02d82110a56082c06792250f921f143a2918704f20f3c24596371925122e1be85fb244a1f2439b87c5230e49dc70d846d0c1215f43e586950de21944b1b95df1576322c3ad84e9040e09ec30089090cd60e2c80443cf877611b41fc4279a44a1f148c387c90e6e17ec2a2837d06ba4c049118ce9117e05d40c493cd11ca324c5c4846d0a7e183417483f9198a09e466e8d930ae62c2c1e793391d850fe623c96568417084402d8c4918ba121c323866f0bde485478792732cba1f1c0ba86ed183643fc55486af2a3249dc183820b18a5084610887252202016c1be92250f921f2c3a287370d2a06343288545019e46143cf8e2b0c0a0c441bc83bb959e46b461c43798bf611b46b495df0c1213a42be866b248e381a108c05b0ca2044e8808aa9031a1c94067837d18ba48543e487cb0e6e1a548c28e2b1836181423880b126ee14dc73e857d09d249fa02dc6470c7e0b4c86592a70f66315c8db92250d0617ac2fe8bc5188e0df4880818d04fe19442a2867715f646143cf827b047608ac02d86050b9649943ce85e90f5222da006c0cf0422003463e8c77188a044c633841306fa4a9c3dd87b323ea1d148cf850902ea43fc13f8ab3235a308c17a8bd118f5044e0c69101156618fc91d87bb0e8a46b461187370de247d41be827f18ee31ec559863f0f6a230c74a854d09d231cc2be8b050bc61574ac88ac52add0036108800d196a31841e285f718c2033c65b846d06f2325c20988d32c6d003606792a70f66467c3dd87370f120034b1b8113192a324474a869723d215f42858c2a82270df400692a70f761cdc3a787450f6618fc8808725031a4614715860525660b9c287846d0f6a3a54ac884e90afa0c1cab78dd3065a39fa006cc5b18be14f46c185d1001a312c24383bb173900362e8864b254e1ee446088c50f7a1a543dd87370e8a47d431f866d2202063455591851186307445a8b9d116202c4b00853706124abc2c28587085210b417884ed0226122c2088691001a1a32108c0cf042231f46228c7b254e1eec39b863f11b223742f885d108da359c3da860d04c70fcc12581e703ca4bba108c21118c2033c1be83f90a56325c20996370ed6467c3a787370ee632dc32885f108da117c29b80c709d2098c33584a50afa596465743f984220de68808ad3031a1c94630891f1236033c1be833f034e32dc2f8846d0baa46147158605187a46b405884c50e8a1d1c73e8e8506f21ddc3d0838d07161c9c29b86091a1e52c473942e795a246b461d42118c7e033c1be833f034e4a9c3dd87b30e8a1d3c39b919f07f258dc399821104f6325430082b1254e1ecc8cf96370f7223ac473870b0f761cdc31f86510be21744236960f0f6a18342be84e909d613b41258bb103ce19ac34e864f06120b9c39383788423194464a852b06fa007433b85d12c1e1ed42be84e90cd60cf4131838b247e50a410847338ca2033c1be801d0cee4404392818d04fe1e7c8c283110c0a143c13d860104561ccc02d879d0b9649943d880368a1f19b471592b30a1e2a8461d8af70be2457a287c467235a578c5688a6f1aa242f43c743f9a54e1ecc8cf863f0a1e312c24392b70efe30742cf85a724ee0eec1fc450f918e4a9c3dd86f10ca200741be867722021c940c6879f1556461413f8311183a1814418850f0ed22bfc13d8601045646843ce85cb24ca35ec3d8c5e90f53164c6674769aba6317a34bc6970f490946243830b02fa09423adcabb16162244265857d0eaf48a46454605aa2e181217bc30b05ed0e9e3e483a70f891d4e60c8ad3061609a40be8347239a4fd22a6d4fb044622442a68c728e4b0df40ec425184a24fd22cbcd471b92067c29a8ccd0886371228fcbfb0a3e2ec21dbc597076e4f0238ec9832b362c6a379cc17196e2dec58f84c717991bbe885876d068e1ef4b3b447f890e11fa373c5fb16311b9606196390189) (ReplayFast.packedGroup 6 0xe6c3b390ef235a15f427485af0b7e0ba40558a950cd60e2c155406d819e003400d805b17ce3174323843d061648543e487c50e6e1c6c0518c59015a01b460d40ada30a05d41a18367173501b62f788b9117a4ddcb0085850b0e079c0f2806c814748543e2871b15fa02b40518c1a815b4614890817524fa2aa2051d2150f961a543e2871b0f921cdc2f788b9117a11c49bb96010a6e092c0f381e509d601b6924947d1735016e31f82d3254e1ecc62b92250c7e2f945ff8b988037003400d8c7d17e23114185805b18ce05f4377963080b7033c00d8c7d188a00345f8806d18ee31ec2fb846d1ace15f42bf8c7300b648a4611406d98f6194433a863f188a00742e8935f0f761cdc247879f00b6308c292821080b717c42368d670afa4d7c3dd87370e8a243c12585d1061619b446c88dd0816585487791ad073e0fb405780ad15664f042318c7310fa56641d08129025609b487b401b801a033c0d3801b00b6306448d8c61192e0c2c243875302fa104cb1886f901461dbc3a58361238a566c1a38b2104ca169417d806d196a08a465b406d98c20b8c65b80c708da117a02dc0cf003614ac006806d0c7e082c02d823b04e632540868bc484e717c42e8846d1ace05c42be8c91245215fc646423b982e260c2b28bfa84172fa46258c5b021b192c128406d8a5618fc02d927713e2453c3dd87b30e6e467c87a806d2c6e2fec64a88e711d6323408685f108da1ed474a890f09d613b42c581e724920ac428f406d97d24fdc625405b9e4e0fe200dc01b18c224840068c19003a033c65b846d091e016c65a83c500da30f4786922f230a14942c78187031606fc45383db04160d7c0489079275e54ac6d6420b924233742478525114e461420c8cb70cea00742f382730b96180c17d82dd1d6a44447108bcf21c23a443cf95290b364ce43308d7e80db32d433987a52af6174c036874b0afa54a4134874315a658541cf93c080b7033c006801b091e19d400e86510f3e016c786922f230a149493b8187037e229c6578bcf29160c4c08981fd0afa082c1af8f6d15a5082e8c28cb724ee32bc2e7817518c2306418591211642566cb09871e8227350418983d503fa15e202dcc61019e32dc23685f1183219cc61e84790816174c02d835f15a6370413490fd22e1016e00e86510f3e123c63080cf08da248460c867500b62c841bf860105f611641388d4112021f049a88859041600da02dcc61061609ac1438caf0ba6102c2f886730a7616b4a0e87472bc5006e00d863f019e0034089823b06160b9c1af805b178a2b4434b923b04d230ec3d995a92309016e11d848f003a17c42e8935f08da016c48787bb0f660ba43a2874f21ea0b0c78691850a4a19841c842c385860dfc32d839085cf08ec185848f0c7e19b433a801d05ce24645e2864b078a17dc34b8c3b08323c3491791850a4a179c2c787af030e062c0df8cdd1f42423413985cb0c060bec16e821d1c422f34a43879f064212ec32c866120d90b9e142830b0c7e17c49af846d0f6a243c6b387b90f6613ac276824b03ce1c0c87a887105ce48bc8c285250bce163c3d781751296566c92442e7a6be1ee438188710f6643d43dd874f0e8a11b42e881e70be2359c487824b0c7e1ed427684eb05860ac492480510a4222a2161c30b05861e94af1871c85872ba439a8af6847718fc60b89830be211b43da86971ace13a45ed857f24723032089c01b0c7e033c006801d0ca2044c1af823b00b6245c568923b021a1eec656874524ee0b9a02dc79f060e123c31f86750f6a016c27484790a4a100211dc48f0c7e19d400e8c17112a226454b85f126be11b43da890f0f7613a427584ed05de0bac3a287370802141c2928bda82271944067801b0c7e19d4006801d091e1e7c183811322424614292927702ea27c48a787bb0f661cdc87a8211182e566c58f42118f6a583c274857d08020e2cab741138ca200743cf8307091e033c33a847900b6246445d8c3b0bba59d43dd874521de02ac089837f05f609c49a88d4106262164105c1191c0d044e2ee86f280b718fc33685f126be11b43da87b31ace13a42be866b1ede0e2c7c68dc1097612fc312401b801a2fa418588c1118a18fc067866d0a06317c2e8935f00b61eec3d9873721ea044c62d8d830a7a192c105835f155609a4086801b2bde0d1c62a8aff081205d470891851c56307445a80b12c02225c1088e7c84174d7c3d990f50f721c0c3dd87890616231c31f8285041648bc8c285250dea163c0ba8c55091245ec17d95f084174d7c3dd87371182231460e88b5116258042c2858703ce079410582b12491044e62f800d17d24d7c3dd86f100b62314089835f155609a40868c5524ee307445a84790162574caa388971cfa2bfc108c2e928f24f1a089cc5f001a2fa49af87b321ea044c890918502ea1222089c0cf18be00345f4935f003a19443cf87bd0d2a1ecc87a87bb0e8a016c2e88675116a11e429b811303ce0794275820b0c020bec22c827125a24d4448087c1062604640e18e0684174d7c3d990f50f761cdc2e8830b1182231457f87850912131c30691cb1b7d044e00e86510f3e2fa40898175030e122417d827126a20c4a089d22f183a2fa470885b508121f5c5ce8427085a1e041cf80ab15fe3a4489e85931a7d016e1b0837f0e6a2bfa006c0cf06fa))) (q (q (ReplayFast.packedGroup 6 0x5194095939b073e0eb421d83b9177e381c05481c902e60d143e780d3020e43ac4888125061611ac066863f066a1684135822d1611049609292a7066a1ecc5758b852cc63032092cbe708da0972066c46b254e0cd43d980cd2c11041e1af8d7b024902a61d695b9039e041c0a2814309ae46ac106835f04fe02a401b401b801a0de426d84a700363d5c09b84990ca6138c88f80ff039d006e1bc84db001a073c253865309560eec1c8801b01e751e417d94288037136c0e7839101fa0034329848d09c619ac12f881f026a054413996670596049c6708f3929160034329866b091a138cb338ce11e720c1c2be84b7034e43844898ff500ba2404237813b04f20bdc00d87ef1cc23c5c07991e080370f3c1e186db019a3024605888f00362f82066c17d019a0d9c5d643c387862a5c5468a8f1d622a521e7c5351fa90f0e0be8ab908da2a8a09dcfc71cde3e046ba813a877712ac19d838f0cca491c9148031042e0e8422594792bca50a21d0c33319c204621bcc00d012a111ca324353857a3b620fccaaf03f2370a1a2c653091a13e4a3284e30cd61cb42ca856e86872c946be8b2e85ef3e2c1f484f1204d0b9e329866327a2207c27142dbac525412105c97f041504f609e8332858f055c81442c38ada180a13ccf8d09e240a2139d5732d4a0d5a137c4f9091a194c44d826d83122122132c57f1acd098e0d18e7884c302641a9819a84a3136c25384e084773a9c0ce8ec68453066c6e5932a843b2d3c9b28b50842351942b7856684173cec18a900483cb421425e8f9282f7406476f40678202019c9a6412b895e10d425840458bce0112066cc4b08da3252056cd79179502463208d2a80db3d4c0d18e9a80b714d4840401b8c7e17c423687b5121e098c6b3400d801a006c02d8b5916b62cdc5ae806d26c9016e006801b16b2016c006801b16962d745ad85d10cf24d8c5aa405b801a006c5a18b59003600345ad8b5d1696462c5aa85dd00b6440459b867f00db1ecc65d8b2680b72d6c1308a708037003400d8b79001a006c5a880cf08da016c0368b3f16fa48943e291872c622d8c3e586950f921cdc2fd864710ba216c42b95df09d213ac27681e7247246142928b7102ea211404885cf06be583c3068345050a162c924406d96fa48943e291872c6e4d8c5b1405b801a006c5a88b7d019e016c59f8b51168e102c2fd8b790ba6130c056405b968e2df42fd92252cba1f245b18745220246b453c401b801a016c00d806d244a1f143498d9b019a186491287c50d261c6c43d8b3d0cfe19f42d086172aaa4612066cd9b0bf6191c43d8b6122023d2453b406d801a016c067801b16f6217c43185f10ba211b40368b4126ca05c448787bb0f661ef45b281e703ca47d439b90f50d2a4614292848f1d2a14dc0ba857d049613a427592290d3612b45b986e316660e7c31e85530f161d8a036d36302e22d9202dc00d0036016c91287c50d264bb443d8b4480b72d242ee801b0816033c233886516f611e42f8867f121e1eec3de82e90e8a1d3c39b869521de58543d2938d08be3a5429b80ab073e2ddc1de80c70afa13a40838651080e1634335401b96a621ec5a7400d801a006c02d806d17de0c2c62188d111aa033c0d38c7908da04ac9068c7523021f243e2874f0e6e1c6c5d385fb01460d9ca6394f1068616ac137826d0c1a05ec22e845f078603ac066412b8bf60c2c0518b0318f219445d3968d02561f1437c8c648257180414d968d15621f24890839b1841028e1b48ed32c0d01b600d92a7001a016c3d98c5700da17ec34186491d621b9c0518b9e821b15f474a40a3819e006c953800d00b6028c3d990f505b6315c03685fb0d06192432187bb0c7e04345d285450f3e123c30086750e6e17441cd82110a4a2e2a086d2a70f66315c2fd86830c922b7a051d2a70f66315c03685fb0d0619245c0406d8c7e15045ee405b80360034067805b00da14ac051864704f20eec086927704160dfc0958c9319561904128412b8c0219442fd921508da1f243e2874f0e6e461cb1b88df11c614fc645960f0c1a0b1c2be82e902562aea105c647087a0bdc585410d8bf6542c5fc40a397ce0bdc624406d801a006c02d806d01460c2c067820b021a32c410e8c39230a05d47528568843b119ca91410d8c8e028c21e8b1d021a44845678ea52d2504360678647014610f458e8c39021a32ac23385fb0c8e1a0c3e487c70f961d3c4578695271a12e429b420b819e191c051843d0616485423687c90f8a1d3c3c487370e3602b4105821d230a05d42b4834706ce16ac9bf8bc6843b17ec61b8af5078a4dfcb40837f08c2167c10e80c72d2a1832105c0cf242a1f1438d87c90e6e1d3c2368647014610f418585fb0a8a19443cf820b230a05d40c3818b068e16842d5960f08ba15f41de8e210af1082e32887c90e6e1d3c23685fb1142229457a837f0c02043461a9549058e583c3068a9f0afa0ba4095d26725a2044e1de80c708c104362c991911952498469f855e815b48543e586950f921cdc3a787450bf61d349bb87050a42483c3b390cd235a0fb4028824b01d613b492440a3982a033c90a846d0f921f2c34a80a3130621dca91857d1cd248a45ec40a3891e1cdc06786750a8a194431d80a317b246142929277030e229c60581130b9e5862051c6510e6e1d142e99377219a) (ReplayFast.packedGroup 6 0x4ef42c881728397006c00681cb01d21ac20e5c00d0ca6026433b818506ba532403f9581247e1ac2020cf5320da404c0208faa83370fbc1f190aa82e70b7415f8b1515f22c1c7588b1682cf4494074837d072104f60eb81d5028a554a095c37d2a4e075cb37947906ba4b54674862d1071041e095810721660fb4850413b827638d40cf8f1c8277068c0ce8e54826308f4792412b87de04ea068d2d122860b7203dc2b50bce01ec6f3813108a1029632a83d680bb447c26f401b803600343298527091a13e436589e90ace09440a2814302564e6ca328cc307660eb421d83b9088a04f41c5838d07060cbc02e8167037603441af80a50335059e006865303aa2efc9a2817306be53cc0b341738cee07c4424416786be244400786870c7504f600684f9198627a40a181450d9612343298095037a06ec13788e1015a2a4c419800f1221034e04c80d280cf019c712413b87d20fc485241358d5a450c8b1410787d60fcc8514045808a411207bc09903360094069d645107205140cd40a99fa2067479b406783463aaa00dc52701520034329848d09f21b2c44d801b07160e340b3401b801a13e424680a90ca6226c0e2801b01324e6c8928115282204ec1c8867719d2539403388511e9d006e00684f9091a02a4329889b0d96071409e801b224a445c08a84ab027619ac7ab845719d2062441b882d111221449e8401b801a13e424680a90ca6226c36581bf0386071400d946511c20ecc21d83b90ade02b41c7817319ce20bc066889311fe2c945948b2f16462cc43868b2c819b061413640a98a4e02a40068447088603341b0837f06fa0e0c1c381cd03960e14a3284a7003600340d38653091a138c335808901ee04d4069834281ef2db45a68b6b1d622d7a069c0d32bba19248b287c50d2608742368b3d253a028c56c40d396a611b45bd40cd8152003406684db094e56e40e7947901f6025ca1482fb04e2034c1c5812481a70e443db924702da0964018808b076e085a066c0a9088e519400640a98a4e0034054838d012a136c1c381cf01fa09cc25395b9071e006c329848d095619ac271825f27960ef409e83fb011633841d081511e72522c870805d019a35345998b2516522cbc598820b1655033607b81068153006c00680cd07160e0c32984f9091a19ac05484db0956073c271813d03f2343c6708ad502a2034c13f945b020e35345998b2516523ac45984107801a12dc0d38343020e14d41f791e0820f39d40cf8fe31f760c947b340d386be179c67083a10d0e3ce2054c00d019a13e41c586530cd612341c195b9003651945df812b075a10ec0548e07039205cc1a283430f9e034c44990ff020d033600d800d0ca6123427c820306fe0df40e681cb070a0254271866b095602240668d47033e3332066c00d027a0254329923f023213540a88f570626522c6f389130199082e8c48cd0819b347467f800d096e069c09a8343019a3c5c3a88ffb07de1afa101c00d09f2194c1c8800d091a025426d84ab248e073c27183a103f303fc88f401b8036149a09ad0591f1a410c1638eec8037003400d813507160e3432984f9091a1b2c44d816781a219ac03e964506be599c1fd85e707ae49dc2ca8a93042e171c03d82a9033604549cd415785b64b5209ac01b038a0034329848d09f21b2c44d813519d222fc0c48837171220b41378851079a51948929117072219ac0428f57237e44b487086fb05e904d600684f90ca6006c24681bf03860714b2281350277449488b811509560e4433580871eae066c0b3809919c22a4a09ac6cb09f21234329946527360ecc21d88e1015a0e3c3358173040652a4419820b122102b66f58390808b416c7c78eef02ae40aa00dc0ad094e006c1c281cb039a0e1c1c1837d06fe003425b81a70ca6123425584e30cd6599c04482c3008a110c21c844b1a0204ec09a817d8232095a09dc00d096e069c3198f39026b37146d185971b920bdc0b191e0808b003400d8385015a129c329866b06fe072c24684e301120fec255838707060df41b080451eae110409b8ad50066171c1eb82ab24ee165c09a4045801a194c335848d09c602241fd966719c20e8456a84cf0c76021493b948b008a04d40668e7d033e3f4a09ac7ef1dea3bc43a8863f101a1d52066c3cf078614d44ef40ad80360e0c1bc401b801a006c1c5838d0ca613e433580cd09b612ac0e78125015a03fc03441258ca619ac24684e307f651e4a14829521d60a84870805d269e0b7c2dd84ce815b0e2c00684f90ca619ac24684db09c6599c093838d19c20e8456a8f39015a43ac2f38686815b003427c86530cd61234271966719c23ce4183815109de15f4adc842106be07e413f882d21c2516c22893d1269e1734428808d015a353405b86db15c62f045d685ff172d02de5448a7d15163ac454040ad9a1e003425b81a7016e0f6405681ed0dae1b648ee875d09ea41348068e8711463f8a056c0ad0db629a464e40ad815a2a947588ac2816f343c05b85351f32418c2789032816f02dc16681251cfe21f409a82890a6a067c7e141358a6a391c2788e62824b314c2368caa816f1b6c0568e7f066a58d41f48125048a1cac35480b70a6a39aa092c3e904921cac35486fd084a0bcc15b85351cc502b60568a6d06de2b4a066c01b0716003427c86530cd615f424695b9071a)) (q (ReplayFast.packedGroup 6 0x4f41c5944c827f18bc0e8413d998600141cf86290b7218d42e186370c5e150c2d896d1071e0e2c1c2800d09b604fc09e835905be50f4a3c8215287e0b920facc3f078233f20f8c00d0a6507b6b5e8d8a83cf17042a485470322212a0e6c1631b8d072e002839f286e50ac002803f000e1a7c70641c5809e013469141c182aa058469241bf8cea449a0dec5110a6106866c982a51b2a458410b419b888a0ce20c4c1b1035a3d7a0c2ce711f91029e0538519032905ce18286071d19012622084310091059e0b9816683030254288954482fb39640ce83a282f73d840d78ec682e706c40d68f6082cf3e240d48fd081c3038cb1c80e082af52d4794415182c63dc20a0d1850dc904fe0159247096104f69238031022e18ec9ee8da0826300746eb83631426281c55b8a0c825733d40c48036811f023c0bd4125a8ca0e542b3411983463d1a081c3dd28c904060c2826f28c903e673c8fcf03423cd200dd3c7003503de0d18e9c813b01fc04e40f3891a0942074c4e3014212b206fc07f2955034e1c5954481a30e4c1f09475079103361318f34816f123427140a588a2149a047c2b706a5020e812904105723baa02dc05b210901ee124813080d70e0c69d405d89be029427040498cee0d3a008c4db13d10036008800d009213e43298529092a138426d8f2c809300340088529009201740358387071a074c26d809480d7003400885290e4a0044006805d22ea17042da80490a521254329879f13d209440a280950d0e0d7a02ec05d002201240068529092a194c128800d002214a448e405d802206340c38049001a14a424a838306be0e34a93838b0ca613e476d825109c2137402e879f28ca0cbc3438555014101760068011092a194c29484f909c213741c195271db606341af838d030e012433a85e70d0e134a024c00d002214a424a8653009252449c381bb2c95012600684f90022003429486bd1db6194c24a867509c213740a2804922ea4e1c0ea85b50b9216f420e841f1a2a585c1c1936f006e020c340948b03ea1eb479c95308093003400884950ca614a4270814509ba1af476d82510cea14540c681bd245e1e7ca3289e32c2e00d49e28313291607fc2ac82dd0bca32fc161855c8083137c02c8838803709c406882a88023006c00680110082012402e8d1109f2040c26d911f1eae04dc24c86c280bb136c02e83831a52073a02ec05d01fe3d5c240813707fa1264256405d89b60e0c0e740498082004400d8db902065aac008801b008200340248db91c82040c88f838b0ca60174034936680bb04fc26e40498022006c0208db9265a040c0d3911f08f24ce4034842107be39041c6952f07160a34124808f070636e4ab78ac914d6252c153835f050a0a84791804903ce1c02024d2490d361a6415e86e30dba3b5c0248efc8083004403580410022006c00695452a56040c329805d038a447c99c96ab113601d424b849900f6554a02ec00d0036010400895450ca6040cb55805c80f72e2496a405d9e5610cca95805d00f60df407b407b83ae04f41599527013233a445f812b25aa44a401b81bb22660f4c145860280830044035800d09f20044020838307160e3400d84b7034e373c1339209011e092403d8db5037e3a7a03dc32108f501ae7ab911680bb03fc0dd805c808354ac081835d2aa6051424c865309f2447c271401180360044020806b1a22390426d838701e6073a035c00d09f200441c7804100360034035954509b6445c08a848d0ca61e3433584ad019a0e549e9964514421e0a035c011070e0e3c020801b001a0404a72809926360a4c180806b00f604540748ce90b5101ee329806b1136334c40f866a80d718e424c826080830e34008c01b001a0044020954509b6344489289e9038a0e42020c00d09f20e2c00d800d091a12b41cf80050082136c32984e323a215bc3658011096e19ac252857d00d615b41ca85952682288408c863b247e4c9c0a8807b1d4654f41c182df082a092406f8e67066e02dc07c870f0e22034c36091dd0a6a050436440f987b22ee45ca85ff15c1037e7f2819f1d11034e7f7819f1d35010600684f90022006c00684b71bc20e2c03685351bc201b41f7808f1a1e069c8f04011801a13e4006801b0082034c72084db091a194c4f484e3095a47441fa8011070a0cec19e8d03039d00461cf80050ade069c1c88e370cd60dfc1be81cd072a01ac2b68d010022112421b863b02fa0a0a020c00d09f20e0c1c580d30036003402084db039e0494a484041834e363ca97808f051a03e41248ac902ae51e407d8097050a0a8487581670392037c02082b10a6a06020b3c249011e069c7838911056206020abd52f051a363c07c84b7034e07540e784d71296066c0ab85351ea606747f74157811e1c048f0803b1ea5034e00d800d096e069c04c86530396059c069866707220df40e281bd0382554c6828d0102123e44a0186c10daa07b4007822881a7072c0068653003612dc0d3816702ae554c0128109028a034c0e18d0108fa3e44a0186c10daa16440f64157803600340e5865301320df467488bf07220cec19e8665211205cc96a8639113601644248851006e4f049de8399079a055c72b8dab1a060afc2c88e2713ba2be4583918b15e505ce0e5801b06fa0e4445f8ce9001a194c04c9479299201bc41a889b10a2) (ReplayFast.packedGroup 6 0x142a2854709f21c646078dfb28020ea2013c0a50016129c04b8027088600042e185b10556002c33185490a860864002839f003e34840038421002a15142a38fb7011a519438c8c0f27da37ea013c097084200040058015000a0e7c2a185450a92151c0038333094e5194607804f003e198c69081311f6e08640138d3f19f622140849623198104c600a8005007e4fb43ea8da51b6d032637287a6812f025c052c0011b95025e0058001014a100c2a18549012e086499d8d9e812f00141cf800b0cc6199c2538d210a8a151ca328c0f014a002c33380011f6e198c76e8015000a00fca3b890501ca025c6d2808d1a2e3422052c00b094e002c3318005073e001c0008667002a150c2a285490a8e3484a328501181e032410c8217049e367c0408885263600141cf9437289652440158131000a00fc0524131834e052410a40c98016198c3338001002a3edc4a6895b12aa4fb42388e08809f00141f083e91be100061c6804f000215142a3800b09f2303c00a8005007e37d4003805107c2199c3318daf1c2e09340b091a9034e4a5469981a9035e355c70994eb19f1013e0278005073e50dc00380010a8a151c00584f9181e00fc2a185491bea3664a0c8e1700a2092c3338daf02c2091c17c8d6d050a0862000c001094e002a052c08d23510006005800109f211942748015003a150c0528545236e27144de89a7139e14dc323863d0ee902963e287cb0d261a5429b958e80030e34000408d82b60232000c0c9000216e4027800b003e13e4002839f286e170c1c180a50102093c099911905be35c4ac581308193000400385b9009e002c00f84f909d200542e086350b8615141c180a50472093c16f80c90a460aec6ee8db3063e361a064c5450a8e002c27c8c0f110a00141cf9437002a00fc06486e10262069c0e48d05235104c62a285470016303c4428015252a3c548ec40c9800a0e7ca1b80150c5214cc0d381cf0192042419740a5800a0e7c31486350c5e150c69340018262007c2a1804f180e16c42a28547001613e46078005073e50dc01f85c3003a0e0c09980a506be0aa41598d05000252442108d2c8003075c00040a5800a0e7c2e086370b624b5409e805328f2079c052413d800e16e400a9163128a5ab49f68d0d1b3a0dcc1b782bd1ac233b2099c5110a5504c631b801f009e170c0358015070604c46d98d6f02ba3462098c00b0a02170c2d882a909f216e42e0862f0262014ca488d43230a072429741318a86301c00385450a8e002c6078005073e50dc00a80970a66069c0e780c90212052a064c005007e46a4b11808d82c23422027c6630015007e333800b8c5e074409e873b019204f4661801f0016045439d857d10fe0054002839f0b82150c2d8941108a2341c6de9425039a263c098808c803f04fc09e873b002a071c00f86cf026607fc12a825b009d007e0e3943f027a072c00f41cd937658d44e041cb8e760ba42be80150a8615144dd89bd137e173c2f6860b2cda27020e3c13d0e7603241c6801e82630914a04408d802a1f9c3f481c7011a208200fc01f000e330c09e873b27f604c40e584db003e0054002803f28ba522469785351a61072e09e887f002a001401f87e723d504f609f81eb027a502c0f6838b0395013e002803f1b8e35140e68ccb1aca36346bb83eb0512013c11b41eda87a00ac92341eb8cca0e2c003801f287e00542a1854513761f9c4de8005007e371c0e68dd10b06475a0e5c1cb071e36320e5c2ad0cca00142a18ccb1aca12cc6e8413d871604f20e3c01f002a001401f869923ae47746fe949f19ad04f66e3873f1a1504c60f696bd0486358a04bc051009633ca00fc00507d20fac6fe40178d321b742c04015802e00549d78015002e129c314862f038e005c00a84f9094e352200ac0151c26005c27c81f0802b005466d8015197a005c27c800d0411005600b801508064cea00ac01709f2005c00a81f1003d0056006801709f204c466d8017026215142a38c0f012e1a14333813d05660074000d4010382001c002839f286e14e42a185451a32380c6d98df71c3233f469b845b049a06bc0008015098228c4519831d0a963b3a09ec13128423462098c01709f214ca04bc663002d007e2538e12802f330c09880170016007c39d80c90c5218d4a12966709ba033ca8793d703e9007e6619125002f005c09886290c6a18dcabc8793289a149c199838b0279005e0988cc30c5218d4317801727aa0acc03a805909ce4f5c0e888cb2676509200bc131198618bc00b873b003e07fc0e8401f8c5218d4a12801f012e033a00fc6290c6a007ca878097acce137200fd4250c5218d42a2854709c2529c9eb86850d8e28f200bc6370c6a04c43149579027e005c332838b198604c431486350a8a1524a128203019e12dc27093bd003e07ac04b81cd0395080e2e1863706b218d43149579148a3562098c2030e76330c09893d3222d080e6619125026104f6064873a826304f439d8131289a4fec2e186370b620e34154806a826318bc0e8800d026204f439d8cc327a65abc31a85c30a8616c42a293fb09b604dc01591130f6e4dbc12f918505ce14ba098c00d027a1cec0ff85c30c6e0e0c1ad873b27a65abc00e8cc30a8a136c09b802b19de242c060944f230a085409886df148a01e486a8a1e83ff110c217413d827e)))) (q (q (q (ReplayFast.packedGroup 6 0x266c00784f904ee27a408e81c712ca2684392897911e6253a1f0c027084211e41ed90b487bb23cc4b24027804e0f742e989a107b6191c1a092150f921cdc0e5824b0f961a5425b87dd0fb6266c2998537034e03d40b184eb23510f763ee87db132e14a44cd89a106d20f4c62b92dd12c9009e4cc802713410f6e210898a87b326b44a8897b135623cc4b3412b917e04aa064c951135603241ebd19912cd002e1b5800a84bb26ac12e828d0ba2265c2998679245e268a12ec3690fbe1f8412e83d388e2174c2f787730f3214dc306860907e6058c07a824b25dd0f3e3cc8c570e924a0a1e4c493062207321e1c47106810f0600689b4877711b43228bec876f119c3d290f10a6d0b065768af115de4d941608adc8577064415d42df86160b7a1bcc5d906f10ea60f888788747186c28243a186d6489a1ccd2d90c460dac954439387de0fcc8544369925224ac1b487b318ae24b48cc892487130dec17d828b0d0a0ae21bcc5fd2c8d0da6494935f12450d9631e9150804346140c8802100450d8e2108471084e149c5f1430582c64bba011c02306090666011819884df008c137412b804604aa061c023018502b601180ac855f008c157435380461d921a7c0231ad50566011815882bf008c0af434980463602116c023045908a60118228868b008c24f4343804621aa199c02310d10cbe0118860864b008c42a42bb8046212a15bc023108506e6011883e836b008c41d4193804646aa0c1c0231069044601188328197008c41740c1804620a2045c023104d01d6011882480e7008c411407180461f0a01bc023006d01be011808a80b3008c2c64055a13214d4849405383ce149a011c0530d96008c192807100de01cc03a800d0ffe202c40a8f4d1031014e0118325001a203a012c46d1a99008e0d3832f00de01d4240832500b2015406084df03be232c45680c1034e0164012802300a6015478282b7097a04e478080cb036a06e47f5833303260dec42040c1818248bc0d380250046014c02a81950d8d030603780230182069c15d84a7064a014c02a81110346060a07bc0f71ea90d062f78e1c8673173c6094337a1c61a0a199c05900aa423c7ce84bd21310c9619287f6865f1b2c29943258ffa1fc42f785d100e201bc03980750fb2192414f87d2863f17c4b01431d892a19d432986e8860b04846f9819285f32b9c0e942f7801a25c2179d6110cf90a4e2fd80cb052506661bd8199248908963b587c9044a1412173cd5f1a790b96124824d0c150b7e0bb847685b73b840d58fc081d3123407440b384aa02ca163c1a91f2509b636392b504d907b60f684cd25290afe5288a0f149e294c2f786490d061f14349935f13f50af62be84e917e9033e067892684b3491c12c803129490aee037807509061a9215cc2a51b26365439741198a22046215bc6b71d7d0ad61b386490aee1db4a7a85ab0b461c8c1a442b387120d2c8be42ad9c724a2448e42a989f22fd2153cacd277a19aa0f6c1ed22710a8e3368688838f071c14ed24f2add08e628882390ca614ba14ac6e90abe4f045d1956e8527117c3a7955c8417194c10542918ba65542146c98d001a28a45a18c2318424a9c3d98c5725ba2e2a141c36f0c92564a13cc36b053a1bfc3d987c521b509de329848d039909ce2e8939884df09dc784426d9d5e06ac790426b84d625245d4898884d729844b08369128505e60bc8b9083cb079483e42678c960d02131c9ad12ea268421189d084c3102c3a2937a84bb315c09f8f3e837f42f40854001800206fa024c001009105a6000816884af0004151425580021eaa128c0010cbd093e0008f38848f00044a342438002569a04dc001013508e60008dec846f0004436422d80023312115c001052108a60008888843b000426c42178002158a10ac0010d1d08360008436825b0004096420b80025562104c0012c7d080e00094de83ff0004a8441f5800248fa0f8c001265507b60009354823f000408f41eb80024d320f3c0010f3d074600085ca839b000431d41cb8ba257fa0e4c1792799071e95a8124838b0d9c4b941c194c256ba0c4c94121ba257a0b9d14b12c905862be8bf482bb17442ee899080c75244031415b9d1e183c30b95a4827f0dc49ce401d8c46007209ecc112c6d04ae9d9812a80c7018c67141338bde593c9b241318c5a03cc9054119822a4bf2062c00102da48fa052c0c52a720204052410b84964922077c8e11bb60e340b940c9a2ba4d7a061c861070621aa052d4910186031416e802d1da1028e08c8e8a812f0d944c4408d8bde17ec4ce4065a9221b1c031c14d280e053a02bc5fd0145013e1ae80ee807f18041154027a2d22e1c8c0401f86fa2c4200ec64b0eb100567178e408017177c33d400787ca042a002c48d113900060008027003e002c3318005000e01c4032400780ae01542a194451f6e213442980631ba10016005808d02de009c0028557100a108411c8027288a002c331801f09b607040274005811a002c0b79117000a023426d8006800b009c00a8005073e3734046800b02de13fc41780c8802b002c253808c800f009c00f86c5038a5114005866323fe07040038015000a00fc1cf9437234e1c541c391a923b200740c48371066d023600f8027288a00047db82e9002a00742a1854512ae25644ae93ed12b617d48b7404f800e) (ReplayFast.packedGroup 6 0x190c32892150f921f148fa8693038a2724b3d90dd036d07162f780ed139e023646181c6801703444ea84190cea01ec04681c522a60da44e9800b130a07ee0108276838b46149178533031a26144ea808d2b6a25c2076c5db1b09034649b89b50baa26644dc805101a226c44db863d0be2498c324896881a349dc91489b30afa0eea03dc52501a226e40e281c70c7e19c4068807b0f66467c07689ad090e1dfc2d3939712e903b606880ed038a071c4a0807b0f721c0c31f867704ee0c1c18782f5139607ec103839f0636049ca3241c581a2275a076c0d113ae03b433880d1128226842ef8269082627542f88cd481db2624068c1c501a203b449996a9127903b6076864901a202347a441c581da19240688525126e1494afb8f4881db14944b480d1125e177c66340d181da261c49f80510a4a26dc33b842113a617bc4b991990f92071c8fa874f038a032413b830f05ea272446190cf133e03449c441c597aa267a076c525045226dc49f81c501da1f1438d947d12e5071611481c4847703b43e2871b0aee1db41cc4229895208a44b2422ba36e25ba114c52504523ac44b442298bf61494ada8eb1126d071e0e38953129e257c4ae96a912b5089e06789e8838f25744ad800f129a257c0f789570c7a071a10ed3630042079a0f7c48f0a4a461491c93af26b9071e2b88252835f10640d741b7883218f44ab81af86a6140491c41ab9326003c4e941a980f2006a0c9c675038d06261b388ce8127024caa24185903a090a045c08b057505f620b936c82f30f941c9416d8cee0f2205fc075045101be27f850100dd026e0bc95ed17ed01ee0c489d680d7097c0c94063903a194c9d78277016e4744011404b80364ad402582bf00f606bc0318115026e01fca74806b1c3d01ee15f8063022a390ca4a806b8ad63af2031c1050d0a3a2a025d2b500360afc028804b00c601ac253803903ba076c0829099224a419c03d8077049208fc8289037059e536a03dc3ef1a72424a03bc04d02fa4422035d09b00c7006c95a804b009a207415f805100c600e408a8ebd29d64bf484893af224a419408a909707de425c0ed81dd24d6475c124823f049a091482790350e5208ac807406380960afc08c84a30472378a025cf891f363e7425182388037026c15f806b00a207740ed8077256a3c645df8ac900761a140548ec90d9a012c00d86a100c64e540a6814f03de37bc223808500fe00c40158fdd04ae02fc1f591451f8201ec8eb407780a20afc0ed81dd00d6338c7b186851ca22efc01c8fd11fca01dc0c281a902da0f7ca5c84a70d4e0fbc1e341a98492091411f8d551f6a59047dc416d809a450409c869f094e0f1a03bcf63009a05b425384a3095606ac1e382511fba09647f483eb23de3ed403b875e81370afc028809b177e4ad40d4819f1c8506ae31681f482ff194c0fa417d82721a7a04dc2bf00a205dc15f806b0d0a05fc02886cd19c62b2400d95c5029a053c0548063010a01fc018802b017e37bc225809b05b616fc8a2835b05ba05f4160417fa56a338a035c6770cea05fa00dc2bf096e014467184c909ae07bc00d81ab035a076c0d98ce51d423b2c1f2823b09e61d8438b8277043a55bc3ca806b036e3b020d5c2bf00a2089c0ce81ab1d51089e02882bf03b60774054801b19c613240f784d7096e3c647648fdf0076012c1f2869f1a96132413b821d17ea1e547e482451f6907860e582be80d706b40d98ec480370afc67184c900a202545df81cb071a0e2c16e8079003609fc13d806b05c62b34ab741cb83960dc41b68b1683972b841b98bba82ff05fc6a540cf89b61ac2028c9c1137e270c4aa896b0c9217bc9af87b318ae1a0a00cc5fb08bd003e007840b0be20f6c0f0805109d213e400c8027134a033c912952305261f244de83a51289009e19b860f23f90066336840b0be2174c4e189ad076e0a5c8fe8537003227441de86130eee15f432892670e821d3c39b802680a3078400783db00a20a5c1de81cb135a194c05b85d30842257c26d935f044e09843dd4297881617c42e9845d058a1d2a0e5c3bd078a27440e587bb052e46444e541cb8ca217c42e984210e8a1cdc1cd87050c1216ec1cf857d044e0314335405183c2003c20585f107b60b2425b92252a461f243a7873708ba072c1de857d002e033c4de82930ca2499c4a240178ba6191c1a092250f921cdc0e5824b081617c43a7845f01d611741df80510e8a10ac3e28693066e0a5c38284ed002d0b2616487e10fbe26941eb8c5707a50b260f0800f08160f6c24682c90cea194c2f883630e9e1cdc22e81cb077a15f41f043638f761f241bb42c9801e462c20585d30fca1f8c4d7836307a61d1462b87bb06ed078600783db13ae27043f987f5081617c42e981e105921d2c3a787490e861ddc3cc8705085a577c9bb96550c190b263f987f5081617c422e845f12e6174c324919906820cdc3e480eb07ca1cdcb28937683c31fcc3fa840b0be2174c1e7829326ee18344a2857d049625cc3249199066e1f241f9874f03c6078422e92ef077a548c2ba89ce844f089c25a401d859204e41e2801c87c749742b780b687c32fd40e3c4952722138c294821c80c3102c2f885d30e8a1d3c39b8741085a483c030831e804f42f44a2400f933e2684007899705a618fc4a7400f88420f84293802708f2)) (q (ReplayFast.packedGroup 6 0x13c2998193041619d419e820906764eccade90f30182214401b8063218a03f402c80d320e64ce4083859103c101661b4805929d63af202cc05101723c4a027c53303260cf42888533041619d4104817f009e240402c816706d10166288818102d602a40ab943d1e36181c6cb404f892a56f48798849096100d6003833d071e0e1433a865b0cce14a40af850d048e0c1c33a852902d2057c2868511065a057c08c800d034e19d40fa81870a4a58ac0d5824508f2343c0ae8e7f03d23f4a003c33d070a19d432d8667000e00340ec8051000605a435c83d900b607e40f24007891e199c32d8675067a0e14123800703ea06a406193b30756022a003c675048e199c32d833d04124c3419d838f070a199402c808300ee4994077804f01fe00d472b855d03ea01c425880a1275624741248006806b016419d807724ca19d411982d70aea49841ea855f006a107408b91310bd201c69d5891d007d013e33a82dd015a07f40278f4100e20c4a077cd0305ba08cc0fe804f0aea04841ea4077851603ec03b40838cea091c333865b067a0e140fa81a906760e149d9822f21e656f4333865b0cea0cf4104930d071e199491784b110920794041944f0796016c02882bf039603bc6354083aa82020c4f541a98242240401181a91c223d0402d412f9c820ea4aa241218cea126c6a0411997e6075a07ec3cd032500ae36681a70d0a18ac95a8095023203f48da87870056025c0a39139010e06a49e480548233069c3158ddf0722085492741098d0a0b546c940b980a204841b481b103c60b9c77286851c8a3e9408c8dbd0a22344c210807b25fa0a1408480b925e204ba090c369036214d47d68ebb1f56487c6de851100f64bf409092d485470acc75e4297882643743dd87b32d3e0a8a149ca8315122a2c1498a7b052e276c86c892e85270aac53f82bb15022a2c544829313b60c9453e8361233a457415c42bb950e2a2c54496a914f90aae25b8a8b151229fc53e92250f8a1a4c15542b9a5c20aae9b28a86852f0034497429383be24ba147d1510f761cdc3a785d108da452c85e861f0e610a065258a4d143a12a4506425d88e61624304403d8afa164c12e860a807300f401c828f0fa109b64d680c9135109861d391988083199c020424994aa092454c846d1539097e2d7952484bb17b4650423f84fe08fc1ad402788ce17ec013416386ce51f486b87708217058c1f2810a8313174c0c4410f821e514212cc2770a5d01c6018802b03e201c212bc20f268d09462e8914f0f761cdc18f960f0f6a092c1f984ed2bd5060e1bd835d0515023e01b818319ed020e0478082849b0bdc50a420380f6149a0e8c20311d20742124c471154d091653a8050848716ecaea424192da2ecc00681df142108fe1408036845305bc0af41d5801e265204bcf43012d071631381b784ee057a0cec4f90ca61ac495a80b681d7174420985f11d2a11b418f963708be117429b824b01d60f9c182418ba56a4a420c4c40f08e255fc1124187801a071a083c68505b901de13882ab0b660ae2027c22f228a15ea022c9ff13ca281427b89f28087010c84382751bd2149a021cd95245a0cbc9c782a500860d44b1483908087010c13a8de90cb2014a021d38f054a010c0278677020e01dc1a8837d008a056613b919a80ef0a949d980772445041e152827526960d6403bc1a104b655ba021d6290085013e13a8de908f101161c8835106fa013c13a8de9008a195c0298f07057e4904355404587220df402782a5271e44f403b9241250a011203bc275054a4e3c89e8d931bd2013ca98839106fa041c0048d0f02a2016c12082bf030e06240ac8cf1027221bc03b4189857e28545898bc511de329409c957709ed061e7b98e4f142a2c4c1108bc482f339347bf4107820e02840bc41598d3e2fd446440079ea23e9c8588007214d04760e684a10cd5045e8929247022e0d52076c1a71fb2067413640038a521c9433a8011000645d49c385b5024a09dc4f48a850aba0474a45400382ea14a4392800313a6275c4c3818912e5000e028818702ea14a40e387250c7e03b44c4890312ea2754179867d0ba225143dd800324be1cdc13489411342003cb078bbd0afa44844e8857f13960c74a45934681db071c2948725245e03b44798963001e25c2076c977001e2612068c6cd03aa0da201fc03f1281023691483b90bc644347988454807f24f4005893f1e8a19e4499400b80f603440d7800b059a4614028803f06d224f42e78941011a24cc23686b109f2194c892866b043a15f47ac8930811b00fc37580d0807f002c49e800b01a2250403d89330832454c49a92250f921cdc3c49185031a24c491781c3030e062c7868051035e0b340ba85cf23d2583c18f893b0afa0ba432881e7060e0de44a293530aea00fc9e3815924c21134037400b81a201ec0d7918502ea1064005808d036e03b44e58981031225b20dbc67526c6008410e82770cb2057a076c5d50cea08a413b81b71e3e17bc0e280ed12e508a62ea83070452275c4c4863d1dd108a618381c512c209a423b834706d247148a987cd242a0f620e2c5ef0c920a6c0768986811b002c068807b011a0d7a0dbc9d7139625d44c4863d061a3ba2046c1af036e272c4eb91490f7647d410e8651011a27420dbd363004206bc2ea80510cea17bc13b821d04ba) (ReplayFast.packedGroup 6 0x232030c0b7018a00b4018852521c2083c914825b0772178c258927700de197499a80bd02fa018422993a901fe02340b681a1006e08dca62408d8072032c00680ce80c300b4870922904b60ee406284b100de02f432e9277006202dc3348525041e171403a811f03e205b401c9111001a14b404d8a1501f201847de4031a1c2083c1a2935c805b48a42be80b724ee023420c80bf0b7a1714870825b042600b40fb80c50772178c01884b500de03cca3c93b705c2040400694fd0a5a38ca080c10100d503ce109806b089e0ed407f82e101e6040601f899d136a0a5c4a240f3801a53f46dc40318062080c0f5800d03a2033e2968e38811b49dc870922904b6084c018802d018a02dc2be808d0a4a080c00694fd0a5a38e4a3c911300fe05243638a3f146a292409e8a5c819700e40068196818b02dc914927703de049c870857d040201ac05f80c5179a2e647588bae818b01ac31f8882817f2d645b08b75027a2d3a05bc0b70cee1234870922904b60ee4329946524ee07bc13b81f5002205b426d80c5061e499403f878d017e447c22b86030a620a8414c8381072102de1dc865309f251940f7925d01e614c4044c06b001a061c038897111e62752035c06b14c600344e9406b93a6077c65140259de606cc83a4005800a009401c848d00d601ec02884f9095a0ecc9e4859080d7009401c838f00a213e40018bf50a4e0b442c84025800a0e1c095814b004a01ac293805b09f2033c8e880b680d700bc9db807b075a06049e4844e804b009403582af128901ae0028387276604ac45f814b004a00bc1c782b1190e080c32c82550692086c035402582960014012406b838e04dc71640258406057a002c38f070e0c0417d830300de00949d9812b117e052c96a9301092218b4ab7800502be149c11682c302f900160378101000a136c1f18603045a149a012c301060601bc1c7803917ea194c17d838704d601c402893cb00aa009405b8143019601ac26d832a804b251426b8089038e1cd44e9899f004a25ca0c0c48d079a05f20a5c387064a0e1c45f91012aea0634165827b039e321c0a5417f857e072c082417b801a26a20b5c63f051d05a61378de882cf3d6c71d82891eb9036ea8880da82cb3e4c0d8907482bb23b447d8ead11e90436238846d183503c62e8800d13ad034e5e28a65236e1f1434980a92292292452b81ef25da28aa057ca17143221ec505408b861e022a030c3231ed5009e328821c802f055c2f882bf0a6611b400b88091482201c521866d0ba219e451d922f051a11e40138e0106c6001c3a2874f0e6e1cf4030906921de535c2f08e950ece0b9485e816501e20fb4924401782ae0afc05786110c26034c917810d0c7e2814236801713ed043615f846d0be20572069c15702ce02bc15f815708da18f41fc85d102d248945268a5b01a648a43cd810c82d317443e487c50e6e034c74a9371148d02be0ab80af02ce09cc1698a4c82cf299c5ea8a4a815f0afc0ab846d0be248bc23c8e051c0202bc0aeca67145a48542e9840b2a461f243a08a5f0e9e1cdc85e845d0c1227bc1de8630815f0afc2368e01245e17c42e8915105a61ed43dd881b102e28bc27684eb0e8a1d3c39b8251235a43bc39e8767052202bc0df4157946a055c51b91510f66315c51c91991411055e51b863f13f10486268817a82330a946c9938f2769041e3b787bf11f103f694f91b681df003401c40d3a30e1a4cb2491b0807300e41ec40778ba2173c4e4403981a6275402889d70072268400785f108da26540779229139601dc4e88265038d03be4ea89a113ae15f474a879b0d264d7c0e340d381a625cc03889d32d1a1f148c380390356267c0779637136d03be4cf89732d1a1f243c480ef128a44844e791e903de2722077c97325ca42b2069c64701a6071c31f89650bf6498c2e8897081a701c447981c6807301c4077803913ae03f44e9408385d60c7c4cf403980e203bc04180d313aa1fec2ef826924761eec378803900a225d4b0d82511341034e91d87b318ae2ffc90a8970810703bc0388083020e18f406940838106041e4eb89d300e203bc07ec29b12e5020e03880ef0106058c43d89708107275404181d481df24fc49e887b1281034e4e58163048102e691485930afa099c4e740719312261c4c285d112f2003c33c807112fa002c2929185083202e433a85e70c86191c32281f107b2260c8a984f9224206740c282c300c502e64c389790bf61a0c3e28693017225f4b5489848173261c29281af22922602056d5df057a583a054d1870d2623e200ec369133a27344d4801d12890286928963b249d022e31c8311111a00da041c05113ae27542e88083229e1eec39b89d5245215f44eb80511d2a2682041d2290afa275c30a81ef137226848d8943b1d2901de04187bd0d2a1ecc8cf87bb0e6e1d3c4ea89d70ff61fe404580771371022e3289121128a08740e390f513120c2c972959a810727541b289d680ef03ac4d0407196fe2f6c5eb919917b21f14349935f1669007611085f90039018e003866a80b718b432c81c480b34e6c293404f858e3f62003c38b000d00d62418f0680470c4401b40078cea0cf401a8007071e0e1432d86670cca14cc105804f00b20484480805b041619d410480231dce0da202dc17f025d016633286670cb60e141c78007006a))) (q (q (ReplayFast.packedGroup 6 0x72022c0210bae177452d81ef145d005e15f802102ae005c74a84f902c100a600e82bf0042004c5268817103628149af87bb0f661ef43a78737233e1a5407581568027004c0148281057e0114009805b003a008443d806f143623cc057406f804218fc33e87bd0d2a1eec39b865502ae577c74a84e90afa018a02dc05b004203f4022405b80260084022898311e6284a009c01300b62834014c1571d620082009c021008a0afc95387bb0f661ef439b8c570d2a004c03780310042279c2fe91731416055c00e80070ba202b2009c05b0042011415f92a70f7a1a543dd873701220074158833f004218fc2e88253101a18741ba87270d461c4c40081572bbe3a5418f83f30052092c0098e7e8123011415f805b003a055c01085d1254e1eec39b8dd5063d016e0108045254e1ecc62b806e808b00844f98045095227d2022c9f30c92011400e85ef004200c47a489d8808b00844f2801d00b627f402289f725da1ecc62b919513e5016e01085d10c7a0a0c4f94045a4ee48a42be804480430da45338a170c92008400e8a2506ce459c3e482bf00b628b42f784710ba61f1438d8a030e8a490ca6385ab033e10b202dc3691406299c50b864900420074512836722ce1f1438d82b524864b945254021803a285c010801714ce0afc8cc87c90e9e292c2f781570a62104c236845d077a159a010c05b145a299c2f78a170c921a0c0108a1714060c241ae89e1091e14940f7809114b1023611c8dce8043299c2f78a170c921a0c3e4805b145a026c046802124e9026e02d8a2d14ce17bc50b86490d061f243c4809b031e0644018802713de285c5338a5f237613dc52c857d0ab6095c1d780368137016c8c28a2c811b0afc39b89e11676175418f815680b70da400e82bf08e2299c50b91990f921d1402d835d13c217840ab405b857e299c00e8a1723321f2439b93770afa11c42f78649066e13a42e9834100b602348d08b3b04ea0d64003956e80b700742e98a670bde285c32488131022292c20782bf08e208940c4805b23320cdc1d387450e6e0facab1965326ed02361b4801d14ce02345258a1704c20afa046c17506d2023404d80311406299c50b89ef06de192497d87c50da21f2439b87450f9a00742e985ef057e11c49bb96010afa0ba417680b101564e3c1528d9314b21ab419c953114bd02c62be8309102620442168429034a16ac208840d073e0fb4094801327821a3452c821f040a07ca04dc36913c202c42109517011a007415f8471013636f4741409b88f23a5a046c369031e00742108a1706ba0d341a589e12a2e02c400382bf08e2023404d8e891d2e0c8445981471c91026e0298653002d023673b8dbd1cf10226188830f10a21fb2011c30f004501d60a792b5042101ae1b5823a80b7174c1e1403586ce0222018c677006100869b18020805b04c41cb401d805a00d43d9919f00b600744ea81c918bd00b603a805b034e285400e806b25ba1f148b486931322452401689c680eb016c0d38a150c920dc400e877900d500d6035914925da00d202dc05b001a2754046800d00e9023600e806b0b3a167c2ee85d7011a00d495380a90f661f148cf83a30d0501d600e806b0cf22672039c2dd048608cc13b40658c020dfc1e8872d0222035c06a9353048621440f88145039d016e035801d14ca3ac40ab4035987600b4656401d8136123c03a81a7016e01cc1268035230a147488281b50686384403281e706f6107c07186510d8e00749dd8e38806b02ec05b809b00ea02fc247818f114e016c1a5838d00e6069c8cd86591e5a445c03f8533245e48b401a85bd2432458c0bf40bf816e016c1ae809b049a01d40358525256619fc3d98c5725ba031202dc0bf070e02dc05d809b00ea016c8828007049a01cc03a81a72336026c05b80090c5a49d4328848f0cea093c32c823502a241247c99085211603d409c83f3119a4bba05fc0b7017601cc03a81a723360594882805a817702dc04d81e706a2123c11b807300ea069c8cd80bb220a059205dc0b70136079c1a8848f046e09340398075034e466c0af8255017626a409c8f908177069caa286851d7901d604d80b700e601d451f8a0100d618fc53280d3004e28ac9d2815680eb02dc04d8073049a05ec327800d00d644044ea893d00ea267205bc0b7049a01ac05d8c1714464b743e28693254e2cf205dc0b700e602ec6528a6503be00e205dc24d095201aa05bc07301dd026e04d80b681131c24385871b0f8e5a2a039c0730112292404dc24d192a4b748ae809a81130f04039c073049a19d404481fb017601ac06580bf0d61032e329849509f2018c05d806b01660e5493580bfa20a29945158a01258219242ee829e81130934044806b1e36032c3b887c50e3602fc2d085dd22aa2f5a065ca65018b4c0c65240bf9e3601ac9718770811313e432980630afa125433a806b230a149401681f1095e49ac95a839f07c6138c2b681850bce002c19a8089195902ee27c89e9256a48bc329812500c502de1e08a48813701ac8a492ed191200b4613408d968a00b45b7408980d6302486c8a5680eb17ec7a440738a521c94044406f8c924b04341406183fe0c74188830f0c0604241998191083500c61ae8388805b178c87083b9016e0314016820f006214940308493092201cc03a826f017611441da8de906ba) (ReplayFast.packedGroup 6 0x3e0e3935f0f66315c2e8826d001e013c0b889a0801f002c4a28003000a09b490a8031220226e2005c0050006071c1ae800b26be18fc3dd8789001e009c027826d1342265413182730ca208744dc400b838e0014001805112e60d744eb91950f8e002c4db866f004e06ac4cf89ab08da104c24380b90d762722005c00513ae000c4b991950f8e1c2c1ae82752202010c1ab8387004e001413a8359062218b49a58013038e25cc18489ab029e200c09089cf0d0a0462001c019128a071c00b935f0f66315c00591951e8a485496b80c90026000c663896880330064005c0510ff61fe40e3801726be1ef434a87b3233e1eec39b874f001e26844ca80eb00150066002837b0bde09ec0e3801726be1ecc62b87bb0e6e1d3c7a2801900b2004c09f805112ca11b474a831f0afa0ba42ba811305c5016600b85ef038e4d7c3d98c57233e18fc7a28005242a03241a792632332186c4b491b112c900660e3935f0f66315c8db919912dd005e4eb8017233225ca00bc9d700a217bc337893f0fea3d140e387c90f8e47d439b8703002e2724320820725be09742c58973133e0c2432482d9063e10fc18d82f10662043a00bc7c90e6e01447a280170afa583c4cf4017800a00641bd827b002e194c028867700b249d49d9863900c20e3c333800706762b1414a820304624c841e5859080c30dec5fa84fd09f604441c8405987160aa200cc9d7128a00643e4873700b100668ca8972802f275c02885ef127e071c4d592150f921bc439b8019128a005c2658223112258044e482010afa4c844c94019800a0dec00c8503001606aa00cc051133e11b44eb89ab242a1f243a789b70a56104c23f801902ea031c068405980a224fc7a280831289015e299802a804f17cc1588051000a009c4eb89730356267c337919508da1f243e5874f0e6e1a5485e8057136e4a6420980132b3211741be812b13920ef4246859880af0144880800700c201dc0564027800a09d4158800f00a2071c31f8059004e01cc4d0899500ae0a3c2de89b909ca0184038804302124d2c1ac841b26220c4404780bd294501ce0e3863f038101c688080430181009e2e8800f12ea25944b18679004e25a202cc1c70c7e001415880510c064d7c3d98c5700ae46541154057801e26844ca828f03fe26e2027c1c70c7e0b4c064403f86a204ba01cc015222e344201ac1a30c9900b61bd80da80570014009802b006a00b401f877b2b8a09ec440402d8056013401f92b500ae004c1138203007238e2015d1a1005600fc02b80132b8a4a543bd835902be03b413a82028057004c0158387009e09dc0dc803f009e4ad402b831103da062c016852700b20eb40b4809500f5013e33b8004807f004c0278383007d015e06180048087010c02b837b2481015e0218057013e013496a83910046001c7df405785f6536a021c07100ae0d4402686770086145c28881b700bb19640e6404380ae0e1c026801300860174aa0407180ae0e1c02680130a62010c08d954080af015c009806500ae004c037c1bd1d7901ae009852f00c9015e96a83110c7201340c18677256a466c0f69251053a01ac26b93b30026029c0378195006e14441ce94a920e638b402b406f832214c2035c0250025019635a810480bb464c04e811a80af069c48a8b3306da2b6a02ac663034e015c27c853325d601546948e5b00b73b940d8817880ab069c29986b500a9015e0d384f90a6600fc6ef81ec80ab069c2998104809b0d74002403f8c56074c00940299bca5a1a010c007072100160028013004200740ef8021000a004c01f802916d60b7c6534045809a369a01fc029180500e6342803587061b32014c005004200a431f8013006a0c2c03c81772b9a168490340358026301494f8df88053004c59c90d916d9008600e80210052275c0e38005002601c41d087c50e360dac01a8175248500d68c281aa8053008403881c706160014009863f04f2003c4ca91850ba201c40ba809724bd00860e38071000a004c010827926be1ecc8cf90f501ba26e2010c005002601c44db806b13ad00160068187007201c4185800506be0a14010852900a20e3400e84f9005225141bf80350bde00fc4b9899f136e194c1b386490e4211b420994f104fa1a2c8e4845d0afa031c1de857505ba01cc75a82a6807f01c431f85d104a62034479861b02e6289a01ac7f90ff6275c07889a1137218fc05485f108da33443da879b0c12183407a810a80530c2c02b89d7134205ac4dc4021801a061c01c800506be00a44a2837f003a003c00884f90006008401a83f7080a43ec1c59366806b014401c8055177a0ecca3240218ca609c417d837f0042050c2b3821128ca1884032402980e20ac41358797238a1efc3e6801d26be275c9ce89728043074c17c807d02460172002c00d000a00340108003007100860068071030e00844d083dd133d0086038830b034e00844eb802907220cb402b897306ce192401a8329064e058c8208155047a153a014c37f12e62514324843c8043069c31f802100520dfc4ba82f3128900a601089b9082618fc1858391065a041c95387070f660c648cf85090052149c82380f503d100a618b8201061643844e58485087e251401f85e72c49008675888f312d1005e4a282eb127d004e0098029140a008431f8045229e1eec39b8007002e)) (q (ReplayFast.packedGroup 6 0x1e329862d24ea0034009801700fe19640af8001277619dc00392532a81005e00091170ca619640af8001277618b493a86570ca2007c1aa934b06b2004c01583870b6e09d4297800109560504a8e8e65002e3f6c0cf8e0e802f077c55e401580020e1408b400f80120012000c001001a004c00a8009032e003a00ac013000a19dc0078351002a09dc8cd82ad0d0a550200ac00f0026001caa28685023645f2007c02b1c820254081852e800300340098001002a025434281212b8a003c9258004802b005400080130a22466caa086851239005600080130cea3904aa2815f23361a14aa080290a2e390402e8659007d000600080172a8a001400a95450d0a45f400940178002194c002801300120d442928052802b464c03f8043299100060098e41012a50bc6cb8525002a22d42e885ef02b604cc0008046802b0434aca401181c20482007c0032a1e053c0a680df0129002e1bd8009801600240d3800f0006000433b83910042085c892819501322382007c009034e19dc1a6815900120d340d38677001e019400382a2801f000c0d38001001e077c025400f834e19dc3428009069a000c0008093000e028a005c00b071a00240008025034e000ca7288e1001e4ad4037400b8012069c91a4009834e000400181df0035000600080410006004c0ef81e0800f144412c400186c2001c17d838d24ea4684316863900020024005800321e61444a728039004600540b784ad01ce0ec4074815e80170024020853080130004003838d23420d840208013246a0192000c00705fa0bec1c6927524ca0c4431c862d06c24ecc8d0838f0082004c13d8677006a07b48c980870cd600043f6945b00620224424859b04be1582000c04104f600d49d9927509ae000401190f30a6100068d080412326021c93a86390012000400585b50aaa0e72005c2fb2cf100068d082fb008209ec8df85e90c0200042984009805e46840209193010e4ad417e82fb24ea499413d86772002022c8df8601033208340cd95450005001e008800300120134003804100260d840ef81ad0366002c31f801700324ad40a9801d24761ecc62b802728f200dc1778032806b466c97b4033a56a054c35080330026077c0ed81dd0a6612dc32984d7007600f41ef83ef07ca52e401a8f4a807b13cc3af87910e7208dc714403b915623ec95c8872806f023423a4033827608e403640278c7e000c13d80410142007435092b50bbe004c0ef81db03ba0b7417181351cbe14c4299815d05de12dc32984d7004e337c0338d53120d009e10e80a480330104009800300120d84013801919c6144475e40278022013402080130006077c0058009000e0d8433b838b003a009c298853300aa194c13b83ff00c5009ea3c80130006077c00b81b1035a059c1a681ad03be005c9af87b318ae0d8433b8027177637fc8db8bab176a0adc9d64027a6be1ef436987bb0e6e17440d881ad03be0dc4184802710fa068c02f4027840e32740138e3f062a0692013c2891e0600f4990401785260dc45614009809e00441c580410056004c1b08065246601fc88b8d0501ca020469c804d28f2027c0038027069a000c13d8677003a01542e8936513d21eec3d9873718ae353c06680f7189a0fbc00493530c021944109803700a600cc7df841703a2005c02440378ca207c401b4009807600246c18b1905ca22d40228699084202d4725404f80220104015834d04f60d848cd9193010a013c118820b2979013e020802b232601fca7740278056000c0268027256a464c03f94c91d3d009e001801306c20194a3c8e9f00b2445a008c01106c246840208027002600c604c809f001d009e020927506224684010819480230d8402080210a61002e5b683711655001e003804106c2002c0138011233601aa013c0270082001c00580110a5e00c4001912507162472018c361000e002c04f8027004a0104009804f233614bc00194bd032a04546a78e9f0a4e0bd410c8ad6804f0d84003800b004a5324020827b01020bfc07d94bd0461009602080428023000c003800b008200c401380070016009433b8011123a0d3413b40258082001c298400b8082002a003c04104f60d840188025003a014413f91a106b60e341888533000e000c00983610552016c03086a7256a051c703808528f208c2030c069266603fc118405b9af20dc4653846d18c10146020800706c2009415b80310006064428880510c5a0d34011839129ca00e400a85010452474405940518cee09dc01280410a650096020802b031e004c13d8361000e00941c6805105c601d4032405980fe48ca028c0410d0a0d840098003000e00941c6802b003a34e4919805500fe445c07b8c4d1af20dc429a8ca680930d341b08677049e146c02d80490796157c2f44025808200ac0098391246a0092027cb7d06e22cc2020c00d0005009e001800d28f2046c00cc00d002614c435a40178c72127424d8513047d003e0d3800300ca4ad448e400b8a6200aa001c01d001e005c4d58003139e275c0d5899f10ee15f42bf92291391000e00789d7002e26ac3378003038e002c4db9215090e1f1c00c89728017003c0058945000644840d540198d760a1c4e44017800a002c4a280170005003e0058945000a000c00780178ca60dec1ae818300620bec87593b301b2070c0dd80410721) (ReplayFast.packedGroup 2 0x600740008383001a003c0094001800a003433b800704ee004c004800b00024ad41a88010800f004c004800706a2015a003c007002a19dc000812d02be128c127811c800f000431686532776005c03f800d00260024003802d0241))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29500 : (runProg 6 (evenMask 217) (s29500,get4 s29500 0) p29500).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6663 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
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
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h16 h30 h46 h47 h64 h78 h90 h91 h96 h103 h106 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s29500 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4063 u91 91),(R Z7522 u30 30),(R u1 Z4 1)⟩,⟨Z864,(R (R Z4948 u90 90) u120 120),Z864,Z864⟩,⟨(R u68 Z1860 68),(R (R Z5568 u112 112) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2845 117),(R Z6661 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z4366 u91 91) u127 127),(R (R Z7756 u30 30) u47 47),(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),(R Z5094 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R Z5819 u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z6844 u30 30) u46 46),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u68 Z372 68),Z4676,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1219 96),(R Z5278 u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6106,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3550,(R Z7019 u47 47),Z3550,Z3550⟩⟩,⟨⟨Z619,(R Z4820 u78 78),Z619,Z619⟩,⟨Z1593,(R Z5422 u91 91),Z1593,Z1593⟩,⟨Z2669,Z6430,Z2669,Z2669⟩,⟨Z3778,(R Z7238 u30 30),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4142,Z7582,(R u65 Z23 65)⟩,⟨Z935,Z4974,Z935,Z935⟩,⟨Z1924,(R Z5678 u126 126),Z1924,Z1924⟩,⟨(R u57 Z2927 57),Z6724,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4505 u126 126),Z7803,(R u65 Z213 65)⟩,⟨Z1119,(R Z5137 u127 127),Z1119,Z1119⟩,⟨(R u106 Z2166 106),(R (R Z5846 u112 112) u127 127),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3357,Z6885,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4732 u126 126) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1347,(R (R Z5312 u126 126) u127 127),Z1347,Z1347⟩,⟨Z2346,Z6178,Z2346,Z2346⟩,⟨Z3595,(R Z7065 u47 47),Z3595,Z3595⟩⟩,⟨⟨Z657,(R (R (R Z4858 u78 78) u103 103) u127 127),Z657,Z657⟩,⟨Z1718,(R (R Z5474 u91 91) u112 112),Z1718,Z1718⟩,⟨(R u53 Z2725 53),(R Z6494 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3831,(R Z7274 u46 46),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4196 u91 91),(R Z7643 u30 30),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),(R Z5027 u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1964,(R (R Z5721 u103 103) u120 120),Z1964,Z1964⟩,⟨(R u57 Z2955 57),(R Z6754 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4549 u103 103) u127 127),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1150,(R (R Z5176 u112 112) u126 126),Z1150,Z1150⟩,⟨Z2204,Z5966,Z2204,Z2204⟩,⟨Z3422,Z6918,Z3422,Z3422⟩⟩,⟨⟨Z518,(R (R Z4767 u78 78) u127 127),Z518,Z518⟩,⟨(R Z1469 u30 30),(R (R Z5339 u90 90) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6246,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3665,(R Z7135 u30 30),Z3665,Z3665⟩⟩,⟨⟨Z745,(R (R (R Z4887 u78 78) u112 112) u126 126),Z745,Z745⟩,⟨Z1773,(R (R Z5497 u91 91) u126 126),Z1773,Z1773⟩,⟨(R u117 Z2747 117),(R Z6545 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3880,Z7334,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4310 u90 90) u127 127),Z7699,(R u4 Z147 4)⟩,⟨(R u68 Z1016 68),(R Z5050 u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2002 u47 47),(R (R (R Z5752 u103 103) u126 126) u127 127),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u124 Z3088 124),(R Z6808 u30 30),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4642 u126 126),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1178,(R (R Z5215 u91 91) u112 112),Z1178,Z1178⟩,⟨Z2238,Z6034,Z2238,Z2238⟩,⟨Z3491,Z6973,Z3491,Z3491⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z4799 u78 78) u91 91),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1553,(R (R Z5393 u90 90) u120 120),Z1553,Z1553⟩,⟨(R Z2611 u122 122),Z6354,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3730,(R Z7178 u30 30),Z3730,Z3730⟩⟩,⟨⟨(R u16 Z765 16),(R Z4919 u126 126),(R u16 Z765 16),(R u16 Z765 16)⟩,⟨(R u4 Z1822 4),(R Z5536 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2763 53),Z6594,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨(R Z4015 u78 78),Z7364,(R Z4015 u78 78),(R Z4015 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4087,(R (R Z7528 u30 30) u47 47),(R u1 Z8 1)⟩,⟨Z885,(R (R Z4955 u91 91) u103 103),Z885,Z885⟩,⟨Z1871,(R Z5573 u120 120),Z1871,Z1871⟩,⟨(R Z2880 u64 64),Z6666,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4394 u112 112),(R (R Z7764 u30 30) u46 46),(R u68 Z173 68)⟩,⟨Z1088,(R (R Z5100 u91 91) u126 126),Z1088,Z1088⟩,⟨(R u57 Z2097 57),(R Z5824 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6852 u46 46),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z387,(R Z4690 u127 127),Z387,Z387⟩,⟨(R u57 Z1239 57),Z5286,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6126,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3574,(R Z7032 u46 46),Z3574,Z3574⟩⟩,⟨⟨Z639,(R (R Z4825 u78 78) u127 127),Z639,Z639⟩,⟨(R u96 Z1643 96),(R (R Z5430 u91 91) u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2678,Z6442,Z2678,Z2678⟩,⟨Z3789,(R Z7248 u30 30),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4162 u112 112),(R Z7591 u30 30),(R u65 Z27 65)⟩,⟨Z944,Z4993,Z944,Z944⟩,⟨(R Z1946 u46 46),(R Z5685 u126 126),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2936 121),Z6732,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z225,(R Z4511 u127 127),Z7821,Z225⟩,⟨Z1125,(R (R Z5146 u103 103) u126 126),Z1125,Z1125⟩,⟨(R u106 Z2177 106),(R Z5856 u127 127),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3375,Z6892,Z3375,Z3375⟩⟩,⟨⟨Z446,(R (R Z4747 u78 78) u120 120),Z446,Z446⟩,⟨Z1364,(R (R Z5319 u90 90) u91 91),Z1364,Z1364⟩,⟨Z2440,Z6198,Z2440,Z2440⟩,⟨Z3613,(R Z7108 u30 30),Z3613,Z3613⟩⟩,⟨⟨(R u16 Z706 16),(R (R Z4872 u78 78) u120 120),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R Z1738 u42 42),(R (R Z5480 u91 91) u127 127),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2732 53),Z6506,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3837,Z7281,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z88,(R Z4250 u127 127),(R (R Z7649 u30 30) u47 47),Z88⟩,⟨(R u4 Z987 4),(R Z5032 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1969,(R (R Z5730 u103 103) u126 126),Z1969,Z1969⟩,⟨(R u57 Z3012 57),(R Z6760 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z289,(R Z4593 u112 112),Z289,Z289⟩,⟨Z1155,(R Z5182 u127 127),Z1155,Z1155⟩,⟨Z2222,Z5986,Z2222,Z2222⟩,⟨Z3428,Z6923,Z3428,Z3428⟩⟩,⟨⟨Z541,(R (R Z4783 u78 78) u127 127),Z541,Z541⟩,⟨Z1473,(R (R Z5362 u90 90) u127 127),Z1473,Z1473⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6258,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3680,Z7143,Z3680,Z3680⟩⟩,⟨⟨Z749,(R (R Z4892 u78 78) u126 126),Z749,Z749⟩,⟨Z1789,(R (R Z5502 u91 91) u127 127),Z1789,Z1789⟩,⟨(R u117 Z2751 117),(R Z6552 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3884,Z7344,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4326 u91 91) u103 103),(R Z7720 u47 47),(R u4 Z156 4)⟩,⟨(R u53 Z1032 53),(R Z5058 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2033,(R Z5797 u112 112),Z2033,Z2033⟩,⟨(R u124 Z3098 124),Z6823,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z4646 u127 127),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1182,(R Z5228 u112 112),Z1182,Z1182⟩,⟨Z2242,Z6050,Z2242,Z2242⟩,⟨Z3501,(R Z6988 u46 46),Z3501,Z3501⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4805 u78 78) u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1568,(R (R (R Z5399 u90 90) u112 112) u120 120),Z1568,Z1568⟩,⟨Z2635,Z6370,Z2635,Z2635⟩,⟨Z3737,(R Z7184 u46 46),Z3737,Z3737⟩⟩,⟨⟨(R (R u16 Z779 16) u32 32),Z4923,(R (R u16 Z779 16) u32 32),(R (R u16 Z779 16) u32 32)⟩,⟨(R u4 Z1831 4),(R (R Z5541 u103 103) u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2805 u120 120) u126 126),(R Z6614 u46 46),(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩,⟨(R (R Z4024 u78 78) u112 112),Z7368,(R (R Z4024 u78 78) u112 112),(R (R Z4024 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4113 u126 126),(R Z7554 u47 47),(R u1 Z12 1)⟩,⟨Z903,(R Z4960 u91 91),Z903,Z903⟩,⟨(R u53 Z1881 53),(R Z5579 u126 126),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u57 Z2915 57),Z6682,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4407 u120 120),(R Z7783 u46 46),(R u1 Z180 1)⟩,⟨Z1103,(R Z5108 u112 112),Z1103,Z1103⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5831 u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3321,Z6864,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z398 1),(R Z4708 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5293 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2325,Z6142,Z2325,Z2325⟩,⟨Z3582,(R Z7049 u46 46),Z3582,Z3582⟩⟩,⟨⟨Z645,(R (R Z4845 u78 78) u120 120),Z645,Z645⟩,⟨(R u96 (R Z1653 u80 80) 96),(R (R Z5453 u91 91) u127 127),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R Z2692 u60 60),Z6462,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3803,(R (R Z7253 u30 30) u46 46),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4168,Z7599,(R u65 Z31 65)⟩,⟨Z966,(R Z5006 u103 103),Z966,Z966⟩,⟨Z1952,(R (R Z5691 u112 112) u126 126),Z1952,Z1952⟩,⟨(R u121 Z2940 121),Z6739,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z248,(R Z4534 u103 103),(R Z7834 u47 47),Z248⟩,⟨Z1129,(R Z5163 u126 126),Z1129,Z1129⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R Z5864 u120 120) u126 126),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3384,Z6901,Z3384,Z3384⟩⟩,⟨⟨(R Z464 u42 42),(R Z4754 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1397,(R (R (R Z5325 u90 90) u91 91) u126 126),Z1397,Z1397⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z6214,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3635,Z7123,Z3635,Z3635⟩⟩,⟨⟨(R u16 Z711 16),(R Z4877 u78 78),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u106 Z1746 106),(R (R Z5487 u91 91) u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2738 117),(R Z6520 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3868,(R Z7288 u46 46),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4290 u90 90),(R Z7657 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5040 u112 112) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1973,(R (R (R Z5737 u103 103) u112 112) u127 127),Z1973,Z1973⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6770,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z306,(R Z4613 u126 126),Z306,Z306⟩,⟨Z1162,(R (R Z5189 u120 120) u127 127),Z1162,Z1162⟩,⟨Z2228,Z5998,Z2228,Z2228⟩,⟨Z3452,(R Z6929 u47 47),Z3452,Z3452⟩⟩,⟨⟨Z546,(R (R Z4790 u78 78) u90 90),Z546,Z546⟩,⟨Z1485,(R (R (R Z5371 u90 90) u103 103) u126 126),Z1485,Z1485⟩,⟨Z2582,Z6269,Z2582,Z2582⟩,⟨Z3686,(R Z7160 u47 47),Z3686,Z3686⟩⟩,⟨⟨(R Z753 u80 80),(R (R Z4897 u78 78) u127 127),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1799,(R Z5521 u103 103),Z1799,Z1799⟩,⟨(R u53 Z2755 53),(R Z6562 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨(R Z3977 u78 78),(R Z7353 u30 30),(R Z3977 u78 78),(R Z3977 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4342 u91 91) u112 112),(R Z7734 u30 30),(R u68 Z161 68)⟩,⟨(R u117 Z1053 117),(R Z5079 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2044,(R Z5805 u126 126),Z2044,Z2044⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6830,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4660 u112 112) u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1198,(R Z5234 u127 127),Z1198,Z1198⟩,⟨(R (R Z2266 u42 42) u60 60),Z6070,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3531,(R (R Z6997 u30 30) u46 46),Z3531,Z3531⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1572,(R (R Z5406 u90 90) u126 126),Z1572,Z1572⟩,⟨Z2649,Z6394,Z2649,Z2649⟩,⟨Z3756,(R Z7212 u47 47),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z814 1),(R Z4936 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),(R Z5558 u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2809 53),Z6630,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨(R (R Z4036 u78 78) u120 120),(R (R Z7392 u46 46) u47 47),(R (R Z4036 u78 78) u120 120),(R (R Z4036 u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4118 u127 127),(R Z7568 u30 30),(R u1 Z17 1)⟩,⟨(R Z915 u90 90),(R (R Z4965 u91 91) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u117 Z1905 117),(R (R Z5586 u126 126) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2920 57),(R Z6702 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4419 u127 127),(R Z7788 u47 47),(R u65 Z206 65)⟩,⟨Z1114,(R Z5127 u103 103),Z1114,Z1114⟩,⟨(R u121 Z2125 121),(R (R Z5839 u112 112) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3351,(R Z6871 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4720 u120 120) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1311 u30 30),(R Z5302 u127 127),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2336,(R Z6158 u47 47),Z2336,Z2336⟩,⟨Z3589,Z7059,Z3589,Z3589⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4851 u78 78) u103 103),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u65 Z1698 65),(R (R (R Z5460 u91 91) u103 103) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2707 124),(R Z6478 u46 46),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3826,Z7260,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4182 u126 126),(R Z7620 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,(R (R Z5011 u103 103) u127 127),Z970,Z970⟩,⟨Z1959,(R (R Z5703 u120 120) u126 126),Z1959,Z1959⟩,⟨(R u121 Z2944 121),(R Z6745 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z254,(R (R Z4545 u103 103) u126 126),Z254,Z254⟩,⟨Z1135,(R Z5168 u120 120),Z1135,Z1135⟩,⟨Z2191,Z5923,Z2191,Z2191⟩,⟨Z3413,Z6911,Z3413,Z3413⟩⟩,⟨⟨Z512,(R (R Z4761 u78 78) u112 112),Z512,Z512⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z5333 u90 90) u112 112),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2507,(R Z6224 u47 47),Z2507,Z2507⟩,⟨Z3642,(R Z7131 u30 30),Z3642,Z3642⟩⟩,⟨⟨Z722,(R (R Z4882 u78 78) u127 127),Z722,Z722⟩,⟨(R u106 Z1755 106),(R (R (R Z5492 u91 91) u112 112) u126 126),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2742 117),(R Z6534 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3876,Z7323,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4306 u90 90) u126 126),(R Z7691 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5045 u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1978,(R (R Z5745 u103 103) u126 126),Z1978,Z1978⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z6776 u47 47),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨Z321,(R Z4617 u127 127),Z321,Z321⟩,⟨Z1172,(R (R Z5204 u90 90) u120 120),Z1172,Z1172⟩,⟨Z2234,(R Z6014 u46 46),Z2234,Z2234⟩,⟨Z3471,(R Z6961 u30 30),Z3471,Z3471⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4794 u78 78) u90 90),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1498,(R (R Z5386 u90 90) u120 120),Z1498,Z1498⟩,⟨Z2602,(R Z6282 u47 47),Z2602,Z2602⟩,⟨Z3721,(R Z7168 u46 46),Z3721,Z3721⟩⟩,⟨⟨Z757,(R Z4905 u90 90),Z757,Z757⟩,⟨Z1815,(R Z5530 u126 126),Z1815,Z1815⟩,⟨(R u53 Z2759 53),Z6582,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨(R (R Z3992 u78 78) u91 91),(R (R Z7359 u30 30) u47 47),(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4354 u91 91) u120 120),(R Z7748 u30 30),(R u68 Z165 68)⟩,⟨(R u117 Z1062 117),(R (R Z5086 u90 90) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R Z5812 u120 120) u126 126),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6836 u47 47),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4670 u112 112) u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1208 u32 32),(R (R Z5261 u103 103) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u124 (R u106 Z2271 106) 124),(R Z6086 u46 46),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3545,(R Z7005 u46 46),Z3545,Z3545⟩⟩,⟨⟨Z603,(R (R Z4815 u78 78) u103 103),Z603,Z603⟩,⟨(R Z1577 u32 32),(R (R (R Z5413 u90 90) u120 120) u126 126),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2663,Z6414,Z2663,Z2663⟩,⟨Z3762,(R Z7224 u47 47),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4941 u90 90) u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1853 68),(R Z5564 u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2819 53),(R Z6644 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨(R (R Z4045 u78 78) u127 127),Z7510,(R (R Z4045 u78 78) u127 127),(R (R Z4045 u78 78) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4076,(R Z7525 u30 30),(R u1 Z5 1)⟩,⟨Z869,(R (R Z4950 u90 90) u126 126),Z869,Z869⟩,⟨(R u68 Z1862 68),(R (R Z5570 u112 112) u126 126),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),(R Z6662 u47 47),(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4367 u91 91) u127 127),(R (R Z7759 u30 30) u46 46),(R u68 Z170 68)⟩,⟨Z1070,(R (R Z5095 u91 91) u112 112),Z1070,Z1070⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5821 u112 112) u126 126),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z6845 u30 30) u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4678 u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1222 96),(R Z5283 u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2295,Z6114,Z2295,Z2295⟩,⟨Z3566,(R Z7023 u46 46),Z3566,Z3566⟩⟩,⟨⟨Z621,(R Z4821 u78 78),Z621,Z621⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5424 u91 91) u112 112),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2670,(R Z6434 u46 46),Z2670,Z2670⟩,⟨Z3780,Z7242,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4143,Z7586,(R u65 Z24 65)⟩,⟨Z938,(R Z4975 u120 120),Z938,Z938⟩,⟨Z1928,(R Z5679 u127 127),Z1928,Z1928⟩,⟨(R u57 Z2928 57),Z6725,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4506 u126 126),Z7806,(R u65 Z214 65)⟩,⟨Z1122,(R Z5140 u103 103),Z1122,Z1122⟩,⟨(R u106 Z2169 106),(R (R (R Z5848 u112 112) u120 120) u126 126),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3359,Z6888,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4735 u78 78) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1349,(R (R Z5313 u90 90) u91 91),Z1349,Z1349⟩,⟨Z2347,Z6182,Z2347,Z2347⟩,⟨Z3596,Z7087,Z3596,Z3596⟩⟩,⟨⟨(R u16 Z663 16),(R Z4868 u78 78),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R Z1734 u42 42),(R Z5476 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2728 53),(R Z6496 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3832,(R Z7275 u47 47),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4218,(R Z7646 u30 30),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),(R Z5028 u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1965,(R (R Z5723 u103 103) u126 126),Z1965,Z1965⟩,⟨Z2999,Z6755,Z2999,Z2999⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4550 u103 103) u127 127),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1151,(R (R Z5177 u112 112) u127 127),Z1151,Z1151⟩,⟨(R Z2210 u47 47),Z5974,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3424,Z6919,Z3424,Z3424⟩⟩,⟨⟨Z526,(R (R Z4769 u78 78) u91 91),Z526,Z526⟩,⟨(R Z1470 u30 30),(R Z5354 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6250,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3672,Z7139,Z3672,Z3672⟩⟩,⟨⟨Z746,(R (R (R Z4888 u78 78) u112 112) u127 127),Z746,Z746⟩,⟨Z1777,(R (R Z5498 u91 91) u127 127),Z1777,Z1777⟩,⟨(R u117 Z2748 117),(R Z6546 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3881,Z7338,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4311 u90 90) u127 127),Z7700,(R u4 Z152 4)⟩,⟨Z1018,(R (R Z5052 u120 120) u126 126),Z1018,Z1018⟩,⟨(R Z2003 u47 47),(R Z5789 u112 112),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z6813,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R Z333 u103 103),(R Z4643 u126 126),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1179,(R Z5216 u91 91),Z1179,Z1179⟩,⟨Z2239,Z6038,Z2239,Z2239⟩,⟨Z3495,Z6975,Z3495,Z3495⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z4801 u78 78) u91 91),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1564,(R (R Z5395 u90 90) u126 126),Z1564,Z1564⟩,⟨Z2613,Z6358,Z2613,Z2613⟩,⟨Z3732,Z7179,Z3732,Z3732⟩⟩,⟨⟨(R u16 Z767 16),(R Z4920 u127 127),(R u16 Z767 16),(R u16 Z767 16)⟩,⟨(R u4 Z1825 4),(R Z5537 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2785 117),Z6602,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨(R Z4017 u78 78),Z7365,(R Z4017 u78 78),(R Z4017 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4088,Z7533,(R u1 Z9 1)⟩,⟨Z887,(R Z4957 u91 91),Z887,Z887⟩,⟨(R u53 Z1874 53),(R Z5575 u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2881 u64 64),(R Z6674 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4396 u112 112),(R (R Z7766 u30 30) u47 47),(R u68 Z174 68)⟩,⟨(R Z1098 u30 30),(R (R Z5101 u91 91) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2099 57),(R Z5826 u126 126),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3237 u47 47),(R Z6853 u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4692 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R Z5290 u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2320 u46 46),(R Z6130 u30 30),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3575,Z7042,Z3575,Z3575⟩⟩,⟨⟨Z640,(R (R Z4838 u78 78) u103 103),Z640,Z640⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5445 u91 91),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2679,Z6450,Z2679,Z2679⟩,⟨Z3795,(R Z7249 u30 30),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4164 u112 112),(R Z7592 u30 30),(R u65 Z28 65)⟩,⟨Z950,(R Z4998 u120 120),Z950,Z950⟩,⟨Z1947,(R Z5686 u127 127),Z1947,Z1947⟩,⟨(R u121 Z2937 121),Z6734,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z228,(R (R Z4527 u103 103) u112 112),(R Z7823 u46 46),Z228⟩,⟨Z1126,(R (R Z5147 u103 103) u127 127),Z1126,Z1126⟩,⟨(R u106 Z2180 106),(R (R Z5858 u120 120) u126 126),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3376,Z6896,Z3376,Z3376⟩⟩,⟨⟨Z452,(R (R Z4749 u78 78) u126 126),Z452,Z452⟩,⟨Z1367,(R (R (R Z5320 u90 90) u91 91) u112 112),Z1367,Z1367⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),Z6202,(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3620,Z7109,Z3620,Z3620⟩⟩,⟨⟨(R u16 Z707 16),(R (R Z4874 u78 78) u126 126),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R u106 Z1740 106),(R (R Z5481 u91 91) u112 112),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2735 53),Z6510,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3854,(R Z7283 u46 46),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4252 u127 127),Z7653,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),(R Z5034 u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1970,(R (R Z5731 u103 103) u127 127),Z1970,Z1970⟩,⟨(R u57 Z3013 57),(R Z6761 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z301,(R Z4596 u112 112),Z301,Z301⟩,⟨Z1158,(R Z5185 u126 126),Z1158,Z1158⟩,⟨Z2224,(R Z5990 u30 30),Z2224,Z2224⟩,⟨Z3430,Z6925,Z3430,Z3430⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4784 u78 78) u90 90) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1476,(R (R Z5364 u90 90) u103 103),Z1476,Z1476⟩,⟨Z2574,Z6260,Z2574,Z2574⟩,⟨Z3682,Z7152,Z3682,Z3682⟩⟩,⟨⟨Z750,(R (R Z4893 u78 78) u127 127),Z750,Z750⟩,⟨Z1790,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1790,Z1790⟩,⟨(R u117 Z2752 117),(R (R Z6554 u30 30) u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3885,Z7347,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4328 u91 91) u103 103),Z7721,(R u4 Z157 4)⟩,⟨(R u53 Z1038 53),Z5059,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2036,(R (R Z5798 u112 112) u120 120),Z2036,Z2036⟩,⟨(R u124 (R Z3102 u122 122) 124),Z6824,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4647 u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1186,Z5229,Z1186,Z1186⟩,⟨Z2247,Z6054,Z2247,Z2247⟩,⟨Z3503,(R Z6992 u30 30),Z3503,Z3503⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1569,(R (R (R Z5401 u90 90) u112 112) u126 126),Z1569,Z1569⟩,⟨Z2639,Z6374,Z2639,Z2639⟩,⟨Z3738,(R Z7185 u47 47),Z3738,Z3738⟩⟩,⟨⟨(R u16 Z780 16),Z4928,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u4 Z1833 4),(R Z5552 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2806,(R Z6618 u47 47),Z2806,Z2806⟩,⟨(R Z4025 u78 78),(R Z7380 u47 47),(R Z4025 u78 78),(R Z4025 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4115 u126 126),(R Z7557 u46 46),(R u1 Z13 1)⟩,⟨(R Z911 u90 90),(R Z4961 u91 91),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u53 Z1885 53),(R Z5580 u127 127),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2916 57),(R (R Z6690 u46 46) u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4414 u126 126),(R Z7784 u47 47),(R u1 Z182 1)⟩,⟨Z1105,Z5109,Z1105,Z1105⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5833 u120 120) u126 126),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3331,(R Z6865 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4714 u120 120) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5294 u112 112) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2328,Z6146,Z2328,Z2328⟩,⟨Z3583,(R Z7050 u47 47),Z3583,Z3583⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4847 u78 78) u126 126),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u1 Z1663 1),(R (R Z5455 u91 91) u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 Z2694 124),Z6466,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3806,(R (R Z7254 u30 30) u47 47),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4171,Z7600,(R u65 Z32 65)⟩,⟨(R Z967 u91 91),(R Z5007 u103 103),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1954,(R (R Z5692 u112 112) u127 127),Z1954,Z1954⟩,⟨(R u121 Z2941 121),Z6742,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z249,(R (R Z4538 u103 103) u120 120),Z7835,Z249⟩,⟨Z1130,(R Z5164 u127 127),Z1130,Z1130⟩,⟨(R (R u106 Z2187 106) u122 122),(R (R Z5865 u120 120) u127 127),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3385,Z6904,Z3385,Z3385⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4757 u78 78) u103 103),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1415 u32 32),(R (R (R Z5326 u90 90) u91 91) u127 127),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),(R Z6218 u46 46),(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,⟨Z3637,(R Z7124 u46 46),Z3637,Z3637⟩⟩,⟨⟨(R u16 Z713 16),(R Z4878 u78 78),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R u106 Z1749 106),(R (R Z5488 u91 91) u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2739 117),(R Z6522 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3873,(R Z7290 u47 47),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4292 u90 90),(R Z7675 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5041 u112 112) u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1974,(R (R Z5741 u103 103) u126 126),Z1974,Z1974⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6773,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z309,(R Z4614 u126 126),Z309,Z309⟩,⟨Z1163,(R (R Z5192 u126 126) u127 127),Z1163,Z1163⟩,⟨Z2230,Z6002,Z2230,Z2230⟩,⟨Z3456,Z6947,Z3456,Z3456⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4791 u78 78) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1495,(R (R (R Z5372 u90 90) u103 103) u127 127),Z1495,Z1495⟩,⟨Z2585,Z6270,Z2585,Z2585⟩,⟨Z3691,(R Z7163 u46 46),Z3691,Z3691⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4899 u78 78) u120 120) u126 126),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1805,(R Z5525 u112 112),Z1805,Z1805⟩,⟨(R u53 Z2756 53),Z6570,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨(R (R Z3986 u78 78) u90 90),(R Z7356 u30 30),(R (R Z3986 u78 78) u90 90),(R (R Z3986 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4343 u91 91) u112 112),(R (R Z7737 u30 30) u46 46),(R u68 Z162 68)⟩,⟨(R u117 Z1056 117),(R (R Z5081 u90 90) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2047,(R Z5806 u127 127),Z2047,Z2047⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6833,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4666 u112 112) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1203 u32 32),(R Z5251 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2267 u60 60),Z6074,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3533,(R (R Z6998 u30 30) u47 47),Z3533,Z3533⟩⟩,⟨⟨(R Z595 u80 80),(R (R (R Z4811 u78 78) u91 91) u126 126),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1573,(R (R Z5407 u90 90) u127 127),Z1573,Z1573⟩,⟨Z2658,Z6402,Z2658,Z2658⟩,⟨Z3758,(R Z7217 u30 30),Z3758,Z3758⟩⟩,⟨⟨Z833,(R (R Z4937 u90 90) u91 91),Z833,Z833⟩,⟨(R u4 Z1838 4),(R Z5559 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2810 53),Z6634,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨(R (R Z4041 u78 78) u126 126),(R Z7393 u46 46),(R (R Z4041 u78 78) u126 126),(R (R Z4041 u78 78) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4119 u127 127),(R Z7574 u46 46),(R u1 Z18 1)⟩,⟨(R Z916 u90 90),Z4970,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u117 Z1907 117),(R (R Z5661 u103 103) u126 126),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2921 57),(R Z6704 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4472 u103 103),(R (R Z7791 u46 46) u47 47),(R u65 Z207 65)⟩,⟨Z1115,(R Z5131 u112 112),Z1115,Z1115⟩,⟨(R u121 Z2126 121),(R (R Z5841 u112 112) u126 126),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3352,(R Z6874 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4729 u126 126) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1313 u30 30),(R Z5306 u127 127),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2342,(R Z6160 u47 47),Z2342,Z2342⟩,⟨Z3591,Z7062,Z3591,Z3591⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4852 u78 78) u103 103) u112 112),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1700 65),(R (R (R Z5462 u91 91) u103 103) u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2715 u120 120),(R Z6480 u46 46),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3827,(R Z7261 u46 46),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4186 u127 127),(R Z7633 u30 30),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),Z5021,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1961,(R (R Z5704 u120 120) u127 127),Z1961,Z1961⟩,⟨(R (R u121 Z2945 121) u122 122),Z6748,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z264,(R (R Z4546 u103 103) u126 126),Z264,Z264⟩,⟨Z1136,(R Z5170 u126 126),Z1136,Z1136⟩,⟨Z2193,Z5954,Z2193,Z2193⟩,⟨Z3417,Z6912,Z3417,Z3417⟩⟩,⟨⟨Z514,(R Z4763 u78 78),Z514,Z514⟩,⟨(R u124 (R u96 Z1438 96) 124),(R Z5335 u90 90),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6226,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3644,(R Z7132 u30 30),Z3644,Z3644⟩⟩,⟨⟨Z742,(R (R Z4883 u78 78) u112 112),Z742,Z742⟩,⟨Z1761,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1761,Z1761⟩,⟨(R u117 Z2743 117),(R Z6536 u30 30),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3877,Z7327,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4307 u90 90) u126 126),(R Z7692 u30 30),(R u4 Z144 4)⟩,⟨(R u68 Z1012 68),(R Z5046 u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1984,(R (R Z5746 u103 103) u127 127),Z1984,Z1984⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6795,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z328,(R Z4618 u127 127),Z328,Z328⟩,⟨Z1174,(R (R Z5207 u90 90) u127 127),Z1174,Z1174⟩,⟨Z2235,(R Z6018 u47 47),Z2235,Z2235⟩,⟨Z3472,(R Z6967 u46 46),Z3472,Z3472⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R (R Z4795 u78 78) u90 90) u120 120),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1499,(R (R Z5388 u90 90) u126 126),Z1499,Z1499⟩,⟨(R Z2607 u122 122),(R Z6284 u47 47),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3725,Z7174,Z3725,Z3725⟩⟩,⟨⟨(R u16 Z759 16),(R Z4906 u91 91),(R u16 Z759 16),(R u16 Z759 16)⟩,⟨(R Z1816 u103 103),(R Z5531 u127 127),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2760 53),(R Z6586 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨(R (R Z4005 u78 78) u103 103),(R Z7360 u30 30),(R (R Z4005 u78 78) u103 103),(R (R Z4005 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4355 u91 91) u120 120),(R (R Z7750 u30 30) u46 46),(R u68 Z166 68)⟩,⟨(R u117 Z1064 117),(R Z5088 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R Z5813 u120 120) u127 127),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6839 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4671 u112 112) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1210 96),(R (R Z5264 u103 103) u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u124 Z2276 124),(R Z6088 u46 46),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3546,(R Z7006 u47 47),Z3546,Z3546⟩⟩,⟨⟨Z605,(R Z4817 u78 78),Z605,Z605⟩,⟨(R u96 Z1581 96),(R (R (R Z5414 u90 90) u120 120) u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2665,Z6418,Z2665,Z2665⟩,⟨Z3763,(R Z7228 u30 30),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4945 u90 90) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1854 68),(R Z5565 u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2820 53),Z6646,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨(R (R Z4047 u78 78) u127 127),(R Z7512 u30 30),(R (R Z4047 u78 78) u127 127),(R (R Z4047 u78 78) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4080 u103 103),(R Z7526 u30 30),(R u1 Z6 1)⟩,⟨Z873,(R (R Z4951 u90 90) u127 127),Z873,Z873⟩,⟨(R u68 Z1863 68),(R (R Z5571 u112 112) u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2871,(R Z6663 u47 47),Z2871,Z2871⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4368 u91 91) u127 127),(R (R Z7760 u30 30) u47 47),(R u68 Z171 68)⟩,⟨Z1076,(R Z5096 u91 91),Z1076,Z1076⟩,⟨Z2083,(R (R Z5822 u112 112) u127 127),Z2083,Z2083⟩,⟨(R Z3233 u64 64),Z6850,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4679 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1231 u120 120),(R Z5284 u127 127),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6118,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3568,(R Z7028 u47 47),Z3568,Z3568⟩⟩,⟨⟨Z637,(R (R Z4822 u78 78) u120 120),Z637,Z637⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5425 u91 91),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2672,(R Z6436 u46 46),Z2672,Z2672⟩,⟨Z3786,Z7243,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4154,(R Z7588 u30 30),(R u65 Z25 65)⟩,⟨Z940,(R Z4977 u126 126),Z940,Z940⟩,⟨Z1937,(R Z5680 u112 112),Z1937,Z1937⟩,⟨(R u57 Z2929 57),Z6726,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4507 u126 126),Z7810,(R u65 Z218 65)⟩,⟨Z1123,(R (R Z5141 u103 103) u112 112),Z1123,Z1123⟩,⟨(R u106 Z2173 106),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3372,Z6889,Z3372,Z3372⟩⟩,⟨⟨Z436,(R (R Z4736 u78 78) u91 91),Z436,Z436⟩,⟨Z1358,(R (R (R Z5316 u90 90) u91 91) u103 103),Z1358,Z1358⟩,⟨(R u106 Z2379 106),Z6190,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3606,Z7096,Z3606,Z3606⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4869 u78 78) u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1735,(R (R Z5477 u91 91) u120 120),Z1735,Z1735⟩,⟨(R u53 Z2729 53),Z6498,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3833,(R Z7279 u46 46),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4238 u120 120),(R Z7647 u30 30),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),(R Z5029 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1967,(R (R Z5724 u103 103) u127 127),Z1967,Z1967⟩,⟨(R u57 Z3010 57),Z6758,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4551 u103 103) u127 127),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1152,(R Z5179 u120 120),Z1152,Z1152⟩,⟨(R Z2215 u47 47),Z5978,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3425,Z6921,Z3425,Z3425⟩⟩,⟨⟨Z532,(R (R Z4780 u78 78) u120 120),Z532,Z532⟩,⟨(R Z1471 u30 30),(R (R Z5359 u90 90) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6254 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3675,(R Z7141 u46 46),Z3675,Z3675⟩⟩,⟨⟨Z747,(R Z4889 u78 78),Z747,Z747⟩,⟨Z1782,(R (R Z5499 u91 91) u120 120),Z1782,Z1782⟩,⟨(R u117 Z2749 117),(R Z6548 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3882,(R Z7339 u46 46),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4312 u90 90) u127 127),(R Z7701 u46 46),(R u4 Z153 4)⟩,⟨Z1023,(R (R Z5053 u120 120) u127 127),Z1023,Z1023⟩,⟨Z2030,(R Z5794 u126 126),Z2030,Z2030⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z6819 u30 30),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z334,(R Z4644 u126 126),Z334,Z334⟩,⟨Z1180,(R (R Z5220 u91 91) u126 126),Z1180,Z1180⟩,⟨Z2240,Z6040,Z2240,Z2240⟩,⟨Z3498,Z6976,Z3498,Z3498⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1565,(R (R Z5396 u90 90) u127 127),Z1565,Z1565⟩,⟨Z2623,(R Z6362 u30 30),Z2623,Z2623⟩,⟨Z3733,Z7182,Z3733,Z3733⟩⟩,⟨⟨(R u16 Z771 16),(R Z4921 u90 90),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R u4 Z1827 4),(R (R Z5538 u103 103) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2786 117),Z6606,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨(R Z4019 u78 78),(R Z7366 u46 46),(R Z4019 u78 78),(R Z4019 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4107 u120 120),Z7534,(R u1 Z10 1)⟩,⟨Z891,(R Z4958 u91 91),Z891,Z891⟩,⟨(R u53 Z1877 53),(R Z5576 u127 127),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R Z2883 u64 64),(R Z6678 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z175,Z4398,(R Z7778 u46 46),Z175⟩,⟨(R Z1100 u30 30),(R Z5104 u103 103),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5827 u127 127),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3317,Z6854,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z392 1),(R Z4695 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z5291 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2322,Z6134,Z2322,Z2322⟩,⟨Z3577,Z7047,Z3577,Z3577⟩⟩,⟨⟨Z641,(R Z4840 u78 78),Z641,Z641⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5447 u91 91) u112 112),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R Z2690 u60 60),(R Z6454 u30 30),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3799,(R Z7251 u30 30),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4166,(R (R Z7593 u30 30) u46 46),(R u65 Z29 65)⟩,⟨Z956,(R Z5000 u126 126),Z956,Z956⟩,⟨(R Z1948 u46 46),(R Z5688 u112 112),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2938 121),Z6736,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z237,(R (R Z4528 u103 103) u112 112),(R Z7824 u47 47),Z237⟩,⟨Z1127,(R Z5158 u112 112),Z1127,Z1127⟩,⟨(R (R u106 Z2183 106) u122 122),(R (R Z5859 u120 120) u127 127),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z3378,(R Z6897 u46 46),Z3378,Z3378⟩⟩,⟨⟨Z461,(R (R Z4750 u78 78) u127 127),Z461,Z461⟩,⟨Z1394,(R (R Z5321 u90 90) u91 91),Z1394,Z1394⟩,⟨(R (R Z2449 u103 103) u112 112),Z6206,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3632,(R Z7114 u46 46),Z3632,Z3632⟩⟩,⟨⟨(R u16 Z708 16),(R (R Z4875 u78 78) u127 127),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R u106 Z1743 106),(R Z5482 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2736 53),Z6514,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3861,(R Z7284 u47 47),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4256 u90 90) u91 91),Z7655,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),(R Z5035 u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1971,(R (R (R Z5734 u103 103) u112 112) u120 120),Z1971,Z1971⟩,⟨(R u57 Z3014 57),Z6767,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z302,(R Z4605 u120 120),Z302,Z302⟩,⟨Z1160,(R Z5186 u127 127),Z1160,Z1160⟩,⟨Z2225,(R Z5992 u30 30),Z2225,Z2225⟩,⟨Z3441,Z6927,Z3441,Z3441⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4787 u78 78) u90 90),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1479,(R (R (R Z5366 u90 90) u103 103) u112 112),Z1479,Z1479⟩,⟨Z2576,Z6262,Z2576,Z2576⟩,⟨Z3683,(R Z7154 u46 46),Z3683,Z3683⟩⟩,⟨⟨Z751,(R (R Z4894 u78 78) u120 120),Z751,Z751⟩,⟨Z1793,(R (R (R Z5505 u91 91) u120 120) u127 127),Z1793,Z1793⟩,⟨Z2753,(R (R Z6558 u30 30) u47 47),Z2753,Z2753⟩,⟨Z3886,(R Z7349 u46 46),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4334 u91 91),(R Z7723 u46 46),(R u4 Z158 4)⟩,⟨(R u53 Z1041 53),(R Z5071 u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2038,(R (R Z5800 u112 112) u126 126),Z2038,Z2038⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6825 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4655 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1189,(R Z5231 u120 120),Z1189,Z1189⟩,⟨Z2249,Z6058,Z2249,Z2249⟩,⟨Z3527,(R Z6995 u30 30),Z3527,Z3527⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4807 u78 78) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1570,(R (R (R Z5402 u90 90) u112 112) u127 127),Z1570,Z1570⟩,⟨Z2645,(R Z6386 u46 46),Z2645,Z2645⟩,⟨Z3739,(R Z7205 u30 30),Z3739,Z3739⟩⟩,⟨⟨(R (R u16 Z783 16) u32 32),(R Z4930 u112 112),(R (R u16 Z783 16) u32 32),(R (R u16 Z783 16) u32 32)⟩,⟨(R u4 Z1834 4),Z5554,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2807 53),(R Z6620 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨(R Z4027 u78 78),(R Z7384 u46 46),(R Z4027 u78 78),(R Z4027 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4116 u126 126),(R (R Z7561 u46 46) u47 47),(R u1 Z14 1)⟩,⟨Z913,(R (R Z4962 u91 91) u120 120),Z913,Z913⟩,⟨Z1893,(R (R Z5582 u120 120) u126 126),Z1893,Z1893⟩,⟨(R u57 Z2917 57),(R (R Z6692 u46 46) u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4417 u127 127),Z7785,(R u1 Z186 1)⟩,⟨Z1110,(R Z5113 u126 126),Z1110,Z1110⟩,⟨(R u121 Z2121 121),(R (R Z5834 u120 120) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3337,Z6869,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4718 u120 120) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1302,(R (R Z5296 u112 112) u126 126),Z1302,Z1302⟩,⟨Z2330,Z6150,Z2330,Z2330⟩,⟨Z3585,Z7056,Z3585,Z3585⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4848 u78 78) u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1689 65),(R (R (R Z5457 u91 91) u103 103) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 Z2701 124),Z6470,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3808,(R Z7255 u30 30),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4174 u120 120),(R Z7601 u46 46),(R u65 Z33 65)⟩,⟨(R Z968 u91 91),(R (R Z5008 u103 103) u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1955,(R Z5696 u126 126),Z1955,Z1955⟩,⟨(R u121 Z2942 121),Z6743,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z250,(R (R Z4539 u103 103) u120 120),(R (R Z7837 u46 46) u47 47),Z250⟩,⟨Z1132,(R Z5165 u112 112),Z1132,Z1132⟩,⟨(R (R u106 Z2188 106) u122 122),(R (R Z5868 u126 126) u127 127),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨Z3386,(R Z6907 u30 30),Z3386,Z3386⟩⟩,⟨⟨(R u106 Z470 106),(R Z4759 u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1418 u60 60),(R Z5328 u90 90),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u16 Z2472 16),(R Z6220 u46 46),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3639,(R Z7125 u47 47),Z3639,Z3639⟩⟩,⟨⟨Z716,(R (R Z4879 u78 78) u120 120),Z716,Z716⟩,⟨Z1750,(R (R Z5489 u91 91) u112 112),Z1750,Z1750⟩,⟨(R u117 Z2740 117),(R Z6524 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3874,Z7311,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4298 u90 90) u120 120),(R Z7685 u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),Z5042,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1975,(R (R Z5742 u103 103) u127 127),Z1975,Z1975⟩,⟨(R u121 Z3039 121),Z6774,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z310,(R Z4615 u126 126),Z310,Z310⟩,⟨Z1165,(R (R Z5193 u90 90) u91 91),Z1165,Z1165⟩,⟨Z2232,Z6006,Z2232,Z2232⟩,⟨Z3469,Z6952,Z3469,Z3469⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R (R Z4792 u78 78) u90 90) u112 112),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1496,(R Z5382 u90 90),Z1496,Z1496⟩,⟨Z2598,Z6274,Z2598,Z2598⟩,⟨Z3696,(R Z7164 u47 47),Z3696,Z3696⟩⟩,⟨⟨(R Z755 u80 80),(R (R (R Z4900 u78 78) u120 120) u127 127),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R Z1813 u103 103),Z5527,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2757 53),Z6574,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨(R (R Z3987 u78 78) u90 90),(R Z7357 u30 30),(R (R Z3987 u78 78) u90 90),(R (R Z3987 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4344 u91 91) u112 112),(R (R Z7738 u30 30) u47 47),(R u68 Z163 68)⟩,⟨(R u117 Z1058 117),(R Z5082 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2052,(R Z5809 u126 126),Z2052,Z2052⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6834,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R Z4667 u112 112) u126 126),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1205,(R Z5256 u126 126),Z1205,Z1205⟩,⟨(R (R Z2268 u42 42) u60 60),Z6078,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3534,Z7003,Z3534,Z3534⟩⟩,⟨⟨Z599,(R (R (R Z4812 u78 78) u91 91) u127 127),Z599,Z599⟩,⟨(R Z1574 u32 32),(R (R Z5408 u90 90) u120 120),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2660,Z6406,Z2660,Z2660⟩,⟨Z3759,Z7221,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z840 65),(R Z4938 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),Z5561,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2817 53),(R Z6638 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨(R (R Z4043 u78 78) u126 126),(R Z7491 u30 30),(R (R Z4043 u78 78) u126 126),(R (R Z4043 u78 78) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4120 u127 127),Z7576,(R u65 Z21 65)⟩,⟨Z917,Z4971,Z917,Z917⟩,⟨(R u117 Z1914 117),(R (R Z5662 u103 103) u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2922 57),Z6719,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4498 u120 120),(R Z7792 u46 46),(R u65 Z208 65)⟩,⟨Z1116,(R Z5134 u120 120),Z1116,Z1116⟩,⟨(R u121 Z2128 121),(R (R Z5842 u112 112) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3353,(R Z6875 u47 47),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4730 u126 126) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1344,(R (R Z5308 u120 120) u126 126),Z1344,Z1344⟩,⟨Z2344,Z6162,Z2344,Z2344⟩,⟨Z3593,Z7063,Z3593,Z3593⟩⟩,⟨⟨(R u16 Z653 16),(R (R (R Z4855 u78 78) u103 103) u120 120),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1706,(R (R (R Z5463 u91 91) u103 103) u127 127),Z1706,Z1706⟩,⟨(R u53 Z2721 53),(R Z6482 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3829,(R Z7262 u47 47),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4187 u127 127),(R Z7640 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),(R Z5022 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1962,(R (R Z5707 u126 126) u127 127),Z1962,Z1962⟩,⟨(R u57 Z2951 57),Z6750,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z270,(R (R Z4547 u103 103) u126 126),Z270,Z270⟩,⟨Z1137,(R Z5173 u112 112),Z1137,Z1137⟩,⟨Z2198,Z5958,Z2198,Z2198⟩,⟨Z3418,(R Z6913 u46 46),Z3418,Z3418⟩⟩,⟨⟨Z515,(R (R Z4764 u78 78) u120 120),Z515,Z515⟩,⟨(R u124 (R u96 Z1439 96) 124),(R (R Z5336 u90 90) u120 120),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6238,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3647,(R (R Z7133 u30 30) u46 46),Z3647,Z3647⟩⟩,⟨⟨Z743,(R (R Z4884 u78 78) u112 112),Z743,Z743⟩,⟨Z1765,(R Z5494 u91 91),Z1765,Z1765⟩,⟨(R u117 Z2744 117),(R Z6538 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3878,(R Z7329 u47 47),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4308 u90 90) u126 126),(R (R Z7693 u30 30) u46 46),(R u4 Z145 4)⟩,⟨(R u68 Z1013 68),(R Z5047 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1998 u47 47),(R (R (R Z5748 u103 103) u120 120) u126 126),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u124 Z3086 124),Z6798,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4619 u127 127),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1176,(R Z5208 u91 91),Z1176,Z1176⟩,⟨Z2236,Z6022,Z2236,Z2236⟩,⟨Z3486,Z6971,Z3486,Z3486⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4797 u78 78) u90 90) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1528 96),(R (R Z5389 u90 90) u127 127),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2608 u122 122),Z6286,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3727,Z7176,Z3727,Z3727⟩⟩,⟨⟨(R u16 Z760 16),(R Z4914 u112 112),(R u16 Z760 16),(R u16 Z760 16)⟩,⟨(R Z1817 u103 103),(R Z5533 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2761 53),(R Z6590 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨(R (R Z4007 u78 78) u103 103),Z7362,(R (R Z4007 u78 78) u103 103),(R (R Z4007 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4362 u91 91) u126 126),(R (R Z7751 u30 30) u47 47),(R u68 Z167 68)⟩,⟨(R u117 Z1065 117),(R (R Z5091 u91 91) u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z5816 u126 126) u127 127),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z6842 u30 30),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4672 u112 112) u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1213 96),(R (R Z5266 u103 103) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u124 Z2278 124),(R Z6090 u47 47),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3547,(R Z7012 u46 46),Z3547,Z3547⟩⟩,⟨⟨Z609,(R Z4818 u78 78),Z609,Z609⟩,⟨(R u96 Z1582 96),(R (R (R Z5417 u90 90) u126 126) u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2666,Z6422,Z2666,Z2666⟩,⟨Z3775,Z7229,Z3775,Z3775⟩⟩,⟨⟨(R u65 Z851 65),(R Z4946 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1857 68),(R Z5566 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2821 53),Z6654,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨(R (R Z4048 u78 78) u127 127),Z7513,(R (R Z4048 u78 78) u127 127),(R (R Z4048 u78 78) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4085,(R (R Z7527 u30 30) u46 46),(R u1 Z7 1)⟩,⟨Z882,(R Z4952 u91 91),Z882,Z882⟩,⟨Z1865,Z5572,Z1865,Z1865⟩,⟨Z2878,(R Z6664 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z172 68),Z4374,(R (R (R Z7763 u30 30) u46 46) u47 47),(R u68 Z172 68)⟩,⟨Z1079,(R (R Z5098 u91 91) u120 120),Z1079,Z1079⟩,⟨(R u57 Z2095 57),Z5823,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6851,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4686 u126 126),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1235,(R Z5285 u112 112),Z1235,Z1235⟩,⟨(R (R Z2318 u46 46) u47 47),Z6122,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3570,(R (R Z7031 u46 46) u47 47),Z3570,Z3570⟩⟩,⟨⟨Z638,(R (R Z4824 u78 78) u126 126),Z638,Z638⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5426 u91 91),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2673,(R Z6438 u47 47),Z2673,Z2673⟩,⟨Z3787,(R Z7244 u46 46),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4158,(R Z7589 u30 30),(R u65 Z26 65)⟩,⟨Z942,(R Z4978 u127 127),Z942,Z942⟩,⟨(R Z1945 u46 46),(R Z5683 u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2935 121),(R Z6728 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4510 u127 127),(R Z7820 u47 47),(R u65 Z219 65)⟩,⟨Z1124,(R (R Z5144 u103 103) u120 120),Z1124,Z1124⟩,⟨(R u106 Z2175 106),(R (R (R Z5852 u112 112) u126 126) u127 127),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3373,(R Z6891 u30 30),Z3373,Z3373⟩⟩,⟨⟨Z440,(R (R Z4744 u78 78) u112 112),Z440,Z440⟩,⟨Z1363,(R (R Z5318 u90 90) u91 91),Z1363,Z1363⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),(R Z6194 u30 30),(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3609,Z7098,Z3609,Z3609⟩⟩,⟨⟨Z705,(R Z4871 u78 78),Z705,Z705⟩,⟨(R Z1736 u42 42),(R (R Z5479 u91 91) u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2731 53),Z6502,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3835,(R Z7280 u47 47),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4246 u126 126),(R (R Z7648 u30 30) u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),Z5030,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1968,(R (R Z5728 u103 103) u120 120),Z1968,Z1968⟩,⟨(R u57 Z3011 57),Z6759,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z281,(R (R Z4552 u103 103) u127 127),Z281,Z281⟩,⟨Z1154,(R Z5181 u126 126),Z1154,Z1154⟩,⟨Z2220,Z5982,Z2220,Z2220⟩,⟨Z3427,(R Z6922 u30 30),Z3427,Z3427⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4782 u78 78) u126 126),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1472 u30 30),(R (R Z5361 u90 90) u126 126),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6256 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3677,(R Z7142 u47 47),Z3677,Z3677⟩⟩,⟨⟨Z748,(R (R Z4890 u78 78) u120 120),Z748,Z748⟩,⟨Z1787,(R (R Z5501 u91 91) u126 126),Z1787,Z1787⟩,⟨(R u117 Z2750 117),(R Z6550 u30 30),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3883,(R Z7343 u30 30),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4322 u91 91),(R Z7702 u47 47),(R u4 Z154 4)⟩,⟨(R u53 Z1027 53),(R (R Z5056 u126 126) u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2032,(R Z5795 u127 127),Z2032,Z2032⟩,⟨(R u128 (R u124 Z3097 124) 128),Z6820,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4645 u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1181,(R (R Z5221 u91 91) u127 127),Z1181,Z1181⟩,⟨Z2241,Z6046,Z2241,Z2241⟩,⟨Z3500,(R Z6978 u46 46),Z3500,Z3500⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4804 u78 78) u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1566,(R (R Z5397 u90 90) u112 112),Z1566,Z1566⟩,⟨Z2634,Z6366,Z2634,Z2634⟩,⟨Z3735,Z7183,Z3735,Z3735⟩⟩,⟨⟨(R u16 Z773 16),(R Z4922 u91 91),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R u4 Z1828 4),(R (R Z5540 u103 103) u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2789 117),Z6610,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨(R (R Z4023 u78 78) u112 112),(R Z7367 u47 47),(R (R Z4023 u78 78) u112 112),(R (R Z4023 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4108 u120 120),(R Z7535 u46 46),(R u1 Z11 1)⟩,⟨Z897,(R (R Z4959 u91 91) u112 112),Z897,Z897⟩,⟨(R u53 Z1879 53),(R Z5577 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2914 57),(R Z6680 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z176 1),Z4399,(R Z7779 u47 47),(R u1 Z176 1)⟩,⟨(R Z1101 u30 30),Z5107,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5830 u126 126),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3319,Z6863,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z396 1),(R Z4706 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1279 121),(R Z5292 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2323,Z6138,Z2323,Z2323⟩,⟨Z3581,Z7048,Z3581,Z3581⟩⟩,⟨⟨Z644,(R (R Z4842 u78 78) u112 112),Z644,Z644⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5452 u91 91) u126 126),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R Z2691 u60 60),Z6458,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3801,(R Z7252 u30 30),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4167,(R (R Z7594 u30 30) u47 47),(R u65 Z30 65)⟩,⟨(R Z964 u91 91),(R Z5001 u127 127),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1950 u46 46),(R (R Z5689 u112 112) u120 120),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2939 121),(R Z6738 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z243,(R Z4532 u103 103),(R (R Z7827 u46 46) u47 47),Z243⟩,⟨Z1128,Z5159,Z1128,Z1128⟩,⟨(R (R u106 Z2185 106) u122 122),(R (R Z5862 u126 126) u127 127),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3382,(R Z6898 u47 47),Z3382,Z3382⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4753 u78 78) u91 91),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1396,(R (R (R Z5323 u90 90) u91 91) u120 120),Z1396,Z1396⟩,⟨(R (R Z2450 u112 112) u127 127),Z6210,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3633,(R Z7118 u30 30),Z3633,Z3633⟩⟩,⟨⟨(R u16 Z710 16),(R (R Z4876 u78 78) u112 112),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1744,(R (R Z5484 u91 91) u120 120),Z1744,Z1744⟩,⟨(R u117 Z2737 117),(R Z6518 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3866,(R (R Z7287 u46 46) u47 47),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4272 u90 90) u103 103),(R Z7656 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z5038 u112 112) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1972,(R (R (R Z5736 u103 103) u112 112) u126 126),Z1972,Z1972⟩,⟨(R u57 Z3015 57),(R Z6769 u30 30),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z303,(R Z4606 u120 120),Z303,Z303⟩,⟨Z1161,(R (R Z5188 u120 120) u126 126),Z1161,Z1161⟩,⟨Z2226,Z5994,Z2226,Z2226⟩,⟨Z3445,(R Z6928 u46 46),Z3445,Z3445⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4788 u78 78) u90 90) u103 103),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1481,(R (R (R Z5369 u90 90) u103 103) u120 120),Z1481,Z1481⟩,⟨Z2581,Z6266,Z2581,Z2581⟩,⟨Z3684,(R Z7159 u46 46),Z3684,Z3684⟩⟩,⟨⟨(R Z752 u80 80),(R (R Z4896 u78 78) u126 126),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1794,(R (R (R Z5508 u91 91) u126 126) u127 127),Z1794,Z1794⟩,⟨(R u53 Z2754 53),(R (R Z6560 u30 30) u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨(R Z3959 u120 120),(R Z7350 u47 47),(R Z3959 u120 120),(R Z3959 u120 120)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4341 u91 91) u112 112),(R Z7730 u47 47),(R u68 Z160 68)⟩,⟨(R u53 Z1043 53),(R Z5072 u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2040,(R (R Z5801 u112 112) u127 127),Z2040,Z2040⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6829 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R Z4657 u112 112) u120 120),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1195,(R Z5233 u126 126),Z1195,Z1195⟩,⟨(R Z2264 u42 42),(R Z6062 u30 30),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3530,(R Z6996 u30 30),Z3530,Z3530⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4808 u78 78) u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1571,(R (R Z5404 u90 90) u120 120),Z1571,Z1571⟩,⟨Z2646,(R Z6390 u47 47),Z2646,Z2646⟩,⟨Z3741,Z7209,Z3741,Z3741⟩⟩,⟨⟨(R (R u16 Z784 16) u32 32),(R Z4935 u126 126),(R (R u16 Z784 16) u32 32),(R (R u16 Z784 16) u32 32)⟩,⟨(R u4 Z1836 4),(R Z5557 u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2808 53),Z6622,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨(R (R Z4035 u78 78) u120 120),(R Z7388 u46 46),(R (R Z4035 u78 78) u120 120),(R (R Z4035 u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4117 u127 127),Z7567,(R u1 Z15 1)⟩,⟨(R Z914 u90 90),(R (R Z4964 u91 91) u126 126),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u117 Z1903 117),(R (R Z5583 u120 120) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2918 57),(R Z6694 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4418 u127 127),(R Z7787 u46 46),(R u65 Z202 65)⟩,⟨Z1113,(R Z5114 u127 127),Z1113,Z1113⟩,⟨(R u121 Z2123 121),(R (R Z5837 u126 126) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3341,(R Z6870 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4719 u120 120) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1310 u30 30),(R (R Z5297 u112 112) u127 127),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2334,(R Z6154 u46 46),Z2334,Z2334⟩,⟨Z3586,(R Z7058 u30 30),Z3586,Z3586⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4850 u78 78) u103 103),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R u65 Z1692 65),(R (R Z5458 u91 91) u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2706 124),Z6474,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3823,Z7259,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4175 u120 120),(R Z7602 u47 47),(R u65 Z34 65)⟩,⟨(R Z969 u91 91),(R (R Z5010 u103 103) u126 126),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1957,(R Z5700 u126 126),Z1957,Z1957⟩,⟨(R u121 Z2943 121),(R Z6744 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z251,(R (R Z4540 u103 103) u120 120),(R (R Z7843 u46 46) u47 47),Z251⟩,⟨Z1134,Z5166,Z1134,Z1134⟩,⟨Z2189,(R (R (R Z5871 u120 120) u126 126) u127 127),Z2189,Z2189⟩,⟨Z3412,Z6908,Z3412,Z3412⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4760 u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5331 u90 90),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6222 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3641,(R Z7128 u30 30),Z3641,Z3641⟩⟩,⟨⟨Z717,(R (R Z4881 u78 78) u126 126),Z717,Z717⟩,⟨(R u106 Z1752 106),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2741 117),Z6526,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3875,Z7321,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4305 u90 90) u126 126),(R Z7688 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5043 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1976,(R (R Z5743 u103 103) u120 120),Z1976,Z1976⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z6775 u46 46),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z315,(R Z4616 u126 126),Z315,Z315⟩,⟨Z1167,(R Z5194 u90 90),Z1167,Z1167⟩,⟨Z2233,Z6010,Z2233,Z2233⟩,⟨Z3470,(R Z6955 u46 46),Z3470,Z3470⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4793 u78 78) u90 90),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1497,(R (R Z5383 u90 90) u112 112),Z1497,Z1497⟩,⟨Z2599,(R Z6278 u46 46),Z2599,Z2599⟩,⟨Z3719,(R (R Z7167 u46 46) u47 47),Z3719,Z3719⟩⟩,⟨⟨(R Z756 u80 80),(R (R (R Z4903 u78 78) u126 126) u127 127),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R Z1814 u103 103),(R Z5528 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2758 53),Z6578,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨(R (R Z3988 u78 78) u90 90),(R (R Z7358 u30 30) u46 46),(R (R Z3988 u78 78) u90 90),(R (R Z3988 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4346 u91 91),(R (R Z7744 u30 30) u46 46),(R u68 Z164 68)⟩,⟨(R u117 Z1059 117),(R (R Z5084 u90 90) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2056,(R Z5810 u127 127),Z2056,Z2056⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6835 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R Z4668 u112 112) u126 126),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R Z1207 u32 32),(R Z5257 u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2270 106),Z6082,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3540,Z7004,Z3540,Z3540⟩⟩,⟨⟨Z602,(R Z4814 u78 78),Z602,Z602⟩,⟨(R Z1576 u32 32),(R (R Z5411 u90 90) u127 127),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2661,(R Z6410 u30 30),Z2661,Z2661⟩,⟨Z3761,(R Z7223 u46 46),Z3761,Z3761⟩⟩,⟨⟨(R u65 Z843 65),(R Z4940 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1851 68),(R Z5562 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2818 53),(R Z6642 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨(R (R Z4044 u78 78) u126 126),Z7501,(R (R Z4044 u78 78) u126 126),(R (R Z4044 u78 78) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4127 u90 90),(R Z7578 u30 30),(R u65 Z22 65)⟩,⟨Z928,(R Z4972 u112 112),Z928,Z928⟩,⟨(R u117 Z1917 117),(R Z5673 u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2926 57),Z6722,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4499 u120 120),(R Z7794 u47 47),(R u65 Z212 65)⟩,⟨Z1117,(R Z5136 u126 126),Z1117,Z1117⟩,⟨(R u106 Z2163 106),(R (R Z5845 u112 112) u126 126),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3355,(R (R Z6878 u46 46) u47 47),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4731 u126 126) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1346,(R (R Z5309 u120 120) u127 127),Z1346,Z1346⟩,⟨Z2345,Z6170,Z2345,Z2345⟩,⟨Z3594,(R Z7064 u46 46),Z3594,Z3594⟩⟩,⟨⟨(R u16 Z654 16),(R (R (R Z4857 u78 78) u103 103) u126 126),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1712,(R Z5473 u91 91),Z1712,Z1712⟩,⟨(R u53 Z2724 53),Z6486,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3830,(R Z7269 u47 47),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4193 u91 91),Z7641,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),(R Z5025 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1963,(R (R Z5718 u103 103) u112 112),Z1963,Z1963⟩,⟨(R u57 Z2953 57),Z6753,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4548 u103 103) u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1146,(R (R Z5174 u112 112) u120 120),Z1146,Z1146⟩,⟨Z2199,Z5962,Z2199,Z2199⟩,⟨Z3420,(R Z6914 u47 47),Z3420,Z3420⟩⟩,⟨⟨Z517,(R (R Z4766 u78 78) u126 126),Z517,Z517⟩,⟨Z1447,(R (R Z5338 u90 90) u126 126),Z1447,Z1447⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6242,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3651,(R (R Z7134 u30 30) u47 47),Z3651,Z3651⟩⟩,⟨⟨Z744,(R (R (R Z4885 u78 78) u112 112) u120 120),Z744,Z744⟩,⟨Z1770,(R (R Z5495 u91 91) u120 120),Z1770,Z1770⟩,⟨(R u117 Z2745 117),(R Z6542 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3879,(R Z7333 u30 30),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4309 u90 90) u127 127),(R (R Z7694 u30 30) u47 47),(R u4 Z146 4)⟩,⟨(R u68 Z1015 68),(R Z5049 u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2001 u47 47),(R (R (R Z5749 u103 103) u120 120) u127 127),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u124 Z3087 124),(R Z6803 u47 47),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4641 u126 126),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1177,(R Z5213 u91 91),Z1177,Z1177⟩,⟨Z2237,Z6030,Z2237,Z2237⟩,⟨Z3489,(R Z6972 u30 30),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4798 u78 78) u90 90) u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R Z5390 u90 90) u112 112),(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,⟨(R Z2610 u122 122),Z6350,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3729,Z7177,Z3729,Z3729⟩⟩,⟨⟨(R u16 Z762 16),Z4915,(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1818,(R (R Z5535 u103 103) u112 112),Z1818,Z1818⟩,⟨(R u53 Z2762 53),(R Z6592 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨(R Z4013 u78 78),Z7363,(R Z4013 u78 78),(R Z4013 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4365 u91 91) u127 127),(R (R Z7755 u30 30) u46 46),(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),(R Z5093 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R Z5817 u112 112),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6843 u30 30),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z4674,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1216 96),(R (R Z5267 u103 103) u127 127),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6094,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3548,(R Z7018 u46 46),Z3548,Z3548⟩⟩,⟨⟨Z615,(R (R Z4819 u78 78) u112 112),Z615,Z615⟩,⟨(R u96 Z1587 96),(R Z5419 u91 91),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2667,Z6426,Z2667,Z2667⟩,⟨Z3776,(R Z7235 u47 47),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z854 65),(R Z4947 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1859 68),(R Z5567 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2822 53),(R Z6658 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨(R Z4060 u90 90),Z7520,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29500 ok29500)
