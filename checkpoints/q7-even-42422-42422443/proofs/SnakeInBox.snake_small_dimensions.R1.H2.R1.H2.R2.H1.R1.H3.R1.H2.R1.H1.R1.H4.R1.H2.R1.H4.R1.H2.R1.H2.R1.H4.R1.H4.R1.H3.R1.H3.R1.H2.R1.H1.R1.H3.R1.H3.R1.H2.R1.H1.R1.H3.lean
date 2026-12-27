import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s31486 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1035923580867362862) (lf 1153035865627951152) (lf 90119)) (node (lf 91277957943850287122137102) (lf 981902372551442486) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430134467) (lf 124806381404208) (lf 14430134467) (lf 14430134467)) (node (lf 16980549813) (lf 118753161642004) (lf 16980549813) (lf 16980549813))) (node (node (lf 1646745) (lf 15435874309) (lf 999917877686108228) (lf 1646745)) (node (lf 101167217918116) (lf 131955220676686) (lf 101167217918116) (lf 101167217918116)) (node (lf 190223699632202) (lf 78067473170444) (lf 190223699632202) (lf 190223699632202)) (node (lf 17249067261) (lf 7674584207470803320854) (lf 17249067261) (lf 17249067261))) (node (node (lf 2214797335) (lf 1080990363466727526) (lf 2214797335) (lf 2214797335)) (node (lf 14161600707) (lf 1144027563506270286) (lf 14161600707) (lf 14161600707)) (node (lf 13282160193960348811304) (lf 140750642249740) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3309881) (lf 855775192826560544) (lf 3309881) (lf 3309881))) (node (node (lf 1035923583015338118) (lf 8855274923874838855732) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124497688531386436) (lf 124808529051668) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718415) (lf 792711603769704462) (lf 17114718415) (lf 17114718415)) (node (lf 3539303) (lf 828752498369429540) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1335431) (lf 1080962874132037639) (lf 999907981276004408) (lf 1335431)) (node (lf 8781505959783715651750) (lf 116560715481146) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530437) (lf 108858295500860) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781975) (lf 936845484885409812) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301739535) (lf 119855827861580) (lf 1153040265822011472) (lf 5301739535)) (node (lf 11511025036863824265240) (lf 138552827412566) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 140202699612367) (lf 108856348934156) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195149) (lf 792716004769005590) (lf 3195149) (lf 3195149))) (node (node (lf 1794235) (lf 119858310889516) (lf 1794235) (lf 1794235)) (node (lf 1630279) (lf 1026940568519573594) (lf 1630279) (lf 1630279)) (node (lf 1941707) (lf 792711602964168718) (lf 1941707) (lf 1941707)) (node (lf 3162439) (lf 882806686598234144) (lf 3162439) (lf 3162439))) (node (node (lf 12416524453) (lf 1026919677798481972) (lf 12416524453) (lf 12416524453)) (node (lf 114912858267791) (lf 972859989528608790) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419347121) (lf 122055320633358) (lf 141303419347121) (lf 141303419347121)) (node (lf 3539313) (lf 7674638259462424887334) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1105927) (lf 12483338298) (lf 122058944577596) (lf 1105927)) (node (lf 132503030849681) (lf 8855364999165921312826) (lf 132503030849681) (lf 132503030849681)) (node (lf 119311441649815) (lf 1130522266477199422) (lf 119311441649815) (lf 119311441649815)) (node (lf 1040507) (lf 122058541875220) (lf 1040507) (lf 1040507))) (node (node (lf 5435957261) (lf 981901276059746388) (lf 5435957261) (lf 5435957261)) (node (lf 1126004372998078634) (lf 139653278580836) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892579) (lf 101158828113932) (lf 1892579) (lf 1892579)) (node (lf 3326231) (lf 1153025968278323222) (lf 3326231) (lf 3326231))) (node (node (lf 11476983971) (lf 98967723868206) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 124805710135308) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194605) (lf 7010438366023221690382) (lf 7584194605) (lf 7584194605)) (node (lf 3424597) (lf 140750239547424) (lf 3424597) (lf 3424597))) (node (node (lf 11745452171) (lf 1144013269855109172) (lf 11745452171) (lf 11745452171)) (node (lf 1712209) (lf 124808529051680) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 7969885230639977381902) (lf 811091) (lf 811091)) (node (lf 3506557) (lf 855775195645329446) (lf 3506557) (lf 3506557)))) (node (node (node (lf 598041) (lf 14228185172) (lf 7969885257028256448574) (lf 598041)) (node (lf 12550824099) (lf 13825065036) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348809) (lf 140754334302278) (lf 53332287348809) (lf 53332287348809)) (node (lf 1720444884832141422) (lf 17181687828) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1466515) (lf 1026940570734198874) (lf 1466515) (lf 1466515)) (node (lf 8523341879) (lf 1144031961552699468) (lf 8523341879) (lf 8523341879)) (node (lf 57731273252903) (lf 891809487940616204) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457327) (lf 972859989864153110) (lf 3457327) (lf 3457327))) (node (node (lf 8412490009117514285188) (lf 138550143057966) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399365) (lf 1022424877082640398) (lf 14027399365) (lf 14027399365)) (node (lf 8523751535) (lf 122055320403982) (lf 8523751535) (lf 8523751535)) (node (lf 3490139) (lf 14899019808) (lf 3490139) (lf 3490139))) (node (node (lf 1062946280693907620) (lf 14227767350) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912791167120) (lf 140754334023716) (lf 114912791167120) (lf 114912791167120)) (node (lf 1859795) (lf 828744798566531092) (lf 1859795) (lf 1859795)) (node (lf 954857687928700972) (lf 122057602334768) (lf 954857687928700972) (lf 954857687928700972))))) (node (node (node (node (lf 155659) (lf 12080685108) (lf 122057602695216) (lf 155659)) (node (lf 97318524510351) (lf 119853210615862) (lf 97318524510351) (lf 97318524510351)) (node (lf 8043744303020015894674) (lf 124806381764656) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023543) (lf 792723697592205332) (lf 2023543) (lf 2023543))) (node (node (lf 1006739467) (lf 16107217008) (lf 140750642544708) (lf 1006739467)) (node (lf 134152566751396) (lf 119860995244116) (lf 134152566751396) (lf 134152566751396)) (node (lf 1827035) (lf 882783596853706764) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 7010510428015306260502) (lf 3162371) (lf 3162371))) (node (node (lf 3825410069) (lf 1144046255204073479) (lf 3825410069) (lf 3825410069)) (node (lf 46734412161093) (lf 8412679184486756958292) (lf 46734412161093) (lf 46734412161093)) (node (lf 892971) (lf 972891874627551244) (lf 892971) (lf 892971)) (node (lf 3473723) (lf 91266444738592) (lf 3473723) (lf 3473723))) (node (node (lf 3825541159) (lf 116560312827956) (lf 3825541159) (lf 3825541159)) (node (lf 12249124497688531337228) (lf 17181925396) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129856913489) (lf 7969786151448175050766) (lf 62129856913489) (lf 62129856913489)) (node (lf 3359083) (lf 140748494700580) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597579) (lf 1089590) (lf 999917876880801848) (lf 1597579)) (node (lf 8781505959233624260750) (lf 125356808634426) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771141) (lf 124808529051708) (lf 134704738771141) (lf 134704738771141)) (node (lf 17248985305) (lf 140749299908628) (lf 17248985305) (lf 17248985305))) (node (node (lf 783705509597364358) (lf 125353386082380) (lf 122060287049816) (lf 783705509597364358)) (node (lf 12416622761) (lf 126458467762266) (lf 12416622761) (lf 12416622761)) (node (lf 139652943790294) (lf 82465519747084) (lf 139652943790294) (lf 139652943790294)) (node (lf 3326221) (lf 7674674279463350894614) (lf 3326221) (lf 3326221))) (node (node (lf 2214780943) (lf 131952938975276) (lf 2214780943) (lf 2214780943)) (node (lf 98531217821732469624815622) (lf 1144039658134208608) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958091) (lf 882783596853755918) (lf 1958091) (lf 1958091)) (node (lf 3375437) (lf 101162049536032) (lf 3375437) (lf 3375437))) (node (node (lf 3959791659) (lf 8855364995867386429492) (lf 3959791659) (lf 3959791659)) (node (lf 122609439695047) (lf 124804636934166) (lf 122609439695047) (lf 122609439695047)) (node (lf 1153054011731837104) (lf 7674701296663068655630) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 3473779) (lf 1153018272770555942) (lf 3473779) (lf 3473779)))) (node (node (node (lf 581639) (lf 981886982274367546) (lf 972891874627551292) (lf 581639)) (node (lf 1080961229026328744) (lf 9298113878533520130106) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 135804653068487) (lf 1022425980218163268) (lf 135804653068487) (lf 135804653068487)) (node (lf 2089211) (lf 107759119400980) (lf 2089211) (lf 2089211))) (node (node (lf 11879456911) (lf 1080980467727859796) (lf 11879456911) (lf 11879456911)) (node (lf 68723570810925) (lf 138554572243056) (lf 68723570810925) (lf 68723570810925)) (node (lf 57731139018789) (lf 14898429964) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244321) (lf 999906879482658838) (lf 3244321) (lf 3244321))) (node (node (lf 1351717) (lf 981880382318624814) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 15234203660) (lf 5436416071) (lf 5436416071)) (node (lf 8389501005) (lf 7969669057857863204878) (lf 8389501005) (lf 8389501005)) (node (lf 3424599) (lf 107759119400992) (lf 3424599) (lf 3424599))) (node (node (lf 33538393350187) (lf 9298239976024551850036) (lf 33538393350187) (lf 33538393350187)) (node (lf 62127843434569) (lf 17181728800) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023669) (lf 7969930266636251168782) (lf 2023669) (lf 2023669)) (node (lf 3408255) (lf 999907980068044838) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1187975) (lf 14362402902) (lf 936853183077679166) (lf 1187975)) (node (lf 33538661834789) (lf 786508) (lf 33538661834789) (lf 33538661834789)) (node (lf 12691760790363645214744) (lf 124808529248336) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14093884496544902529086) (lf 828744798566613014) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10182981044251920580612) (lf 1135026961791287386) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 139650796044462) (lf 1144034160575987788) (lf 139650796044462) (lf 139650796044462)) (node (lf 135805189808295) (lf 140749299908620) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244337) (lf 140747555536918) (lf 3244337) (lf 3244337))) (node (node (lf 1368103) (lf 927837187193028654) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 1022435872199081998) (lf 5302231115) (lf 5302231115)) (node (lf 7449927759) (lf 6789140487533087719438) (lf 7449927759) (lf 7449927759)) (node (lf 3408225) (lf 7674593222366639472676) (lf 3408225) (lf 3408225))) (node (node (lf 129754184655012) (lf 15301640246) (lf 129754184655012) (lf 129754184655012)) (node (lf 131955422724240) (lf 1022421580158320678) (lf 131955422724240) (lf 131955422724240)) (node (lf 2007157) (lf 936831191234035732) (lf 2007157) (lf 2007157)) (node (lf 1026915281966759980) (lf 7305793455477668479024) (lf 1026915281966759980) (lf 1026915281966759980))))) (node (node (node (node (lf 548883) (lf 954862085975212084) (lf 936849882932019256) (lf 548883)) (node (lf 131404458762415) (lf 125351037239350) (lf 131404458762415) (lf 131404458762415)) (node (lf 46734814781461) (lf 140754334122032) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798679) (lf 140748494503956) (lf 7986798679) (lf 7986798679))) (node (node (lf 11476787339) (lf 16912523388) (lf 1153035867104346182) (lf 11476787339)) (node (lf 34638441930775) (lf 131955623329876) (lf 34638441930775) (lf 34638441930775)) (node (lf 14967070931) (lf 122055320256524) (lf 14967070931) (lf 14967070931)) (node (lf 3547567) (lf 1153012774138593302) (lf 3547567) (lf 3547567))) (node (node (lf 5973155865) (lf 810742496027377708) (lf 5973155865) (lf 5973155865)) (node (lf 97926681115943860034904068) (lf 8412697199984778100822) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 909355) (lf 118754235842572) (lf 909355) (lf 909355)) (node (lf 3309885) (lf 855780690384781344) (lf 3309885) (lf 3309885))) (node (node (lf 7046766629) (lf 125356405981236) (lf 7046766629) (lf 7046766629)) (node (lf 100949364581849158054887438) (lf 1022418280549646358) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13577312605488510992464) (lf 7010591488410552565774) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3506539) (lf 1153029267752779812) (lf 3506539) (lf 3506539)))) (node (node (node (lf 7158066364012550996100) (lf 117656670355510) (lf 882809985133166652) (lf 7158066364012550996100)) (node (lf 11215841098488869093392) (lf 139650460008506) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 6980132924) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753999134936) (lf 140749836845076) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 927837190347636870) (lf 138547525812300) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 94905178124558541550665770) (lf 15301640288) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 193520556769360) (lf 828744798566531084) (lf 193520556769360) (lf 193520556769360)) (node (lf 3522835) (lf 855766396733718550) (lf 3522835) (lf 3522835))) (node (node (lf 157234323701774) (lf 1080958476085723180) (lf 157234323701774) (lf 157234323701774)) (node (lf 127007486189767) (lf 9372026978707803340900) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056395) (lf 122055320305678) (lf 2056395) (lf 2056395)) (node (lf 3408207) (lf 118753161871392) (lf 3408207) (lf 3408207))) (node (node (lf 3959775267) (lf 8043744285419708792884) (lf 3959775267) (lf 3959775267)) (node (lf 131405532684431) (lf 124806381305888) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011597390000) (lf 1153025967741452302) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3449251) (lf 828753597881057318) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1630343) (lf 622599) (lf 122060286918716) (lf 1630343)) (node (lf 1080961228892078224) (lf 9298140900131284402234) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9076798002144061571270) (lf 124807723941956) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436586065756268) (lf 108858631045140) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1204243) (lf 981902375571374166) (lf 1204243) (lf 1204243)) (node (lf 34638576148527) (lf 981897974504865868) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076771388835266596) (lf 936838887815544844) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309861) (lf 999907978994302998) (lf 3309861) (lf 3309861))) (node (node (lf 95119098552483) (lf 113261375242286) (lf 95119098552483) (lf 95119098552483)) (node (lf 5973286981) (lf 124809065988108) (lf 5973286981) (lf 5973286981)) (node (lf 16980517101) (lf 738668406630514702) (lf 16980517101) (lf 16980517101)) (node (lf 3227993) (lf 140750776483872) (lf 3227993) (lf 3227993))) (node (node (lf 26941055082509) (lf 927843783054671926) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418129) (lf 1022418281489170468) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007219) (lf 999917874062229518) (lf 2007219) (lf 2007219)) (node (lf 3539327) (lf 972868785957175334) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1187973) (lf 14630838362) (lf 1153040264614051902) (lf 1187973)) (node (lf 33538930286613) (lf 16912449612) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564384969) (lf 124809469689944) (lf 14564384969) (lf 14564384969)) (node (lf 141304358887615) (lf 972859988789952534) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 5838921751) (lf 126452897726560) (lf 5838921751) (lf 5838921751)) (node (lf 139650796044462) (lf 1135032458745249868) (lf 139650796044462) (lf 139650796044462)) (node (lf 9076870067985174806694) (lf 104457765879820) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424565) (lf 855774093314916384) (lf 3424565) (lf 3424565))) (node (node (lf 88859811120682653817520134) (lf 1080959575597514798) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698537163) (lf 16844587028) (lf 14698537163) (lf 14698537163)) (node (lf 7449731119) (lf 999889286759481358) (lf 7449731119) (lf 7449731119)) (node (lf 3391845) (lf 6789194542823244169252) (lf 3391845) (lf 3391845))) (node (node (lf 34637904994343) (lf 17046683702) (lf 34637904994343) (lf 34637904994343)) (node (lf 5704933395) (lf 936839988602601510) (lf 5704933395) (lf 5704933395)) (node (lf 7852564565) (lf 140747554865172) (lf 7852564565) (lf 7852564565)) (node (lf 11678031918) (lf 1153029268558086192) (lf 11678031918) (lf 11678031918))))) (node (node (node (node (lf 1335429) (lf 1026919677798285319) (lf 999903583229427768) (lf 1335429)) (node (lf 105015105872015) (lf 1135039055815114806) (lf 105015105872015) (lf 105015105872015)) (node (lf 12544182333624451366932) (lf 124806918635576) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023655) (lf 91266444738580) (lf 2023655) (lf 2023655))) (node (node (lf 9887652990688889487364) (lf 17046741118) (lf 122059079090246) (lf 9887652990688889487364)) (node (lf 93696104730989123407855638) (lf 14362083414) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2072789) (lf 2147647500) (lf 2072789) (lf 2072789)) (node (lf 3227913) (lf 7231916392896497319958) (lf 3227913) (lf 3227913))) (node (node (lf 1532051) (lf 11543347244) (lf 1532051) (lf 1532051)) (node (lf 1026930679425286276) (lf 1135024762163822678) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 109412288176133264657432618) (lf 675618010907705358) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3227973) (lf 96764002959392) (lf 3227973) (lf 3227973))) (node (node (lf 11342766245) (lf 139650057355316) (lf 11342766245) (lf 11342766245)) (node (lf 122609573945547) (lf 1022421579084578838) (lf 122609573945547) (lf 122609573945547)) (node (lf 141303419363537) (lf 828740403741523982) (lf 141303419363537) (lf 141303419363537)) (node (lf 3408241) (lf 936838889426518052) (lf 3408241) (lf 3408241)))) (node (node (node (lf 303109) (lf 125353251864630) (lf 122058541875260) (lf 303109)) (node (lf 97318524526761) (lf 1026922976333365306) (lf 97318524526761) (lf 97318524526761)) (node (lf 122610110882003) (lf 17181925436) (lf 122610110882003) (lf 122610110882003)) (node (lf 140753998905528) (lf 14898659348) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 3288473615) (lf 113258758144078) (lf 3288473615) (lf 3288473615)) (node (lf 11585104751532957909034) (lf 17046683744) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 843875) (lf 122055857192972) (lf 843875) (lf 843875)) (node (lf 3277077) (lf 7231979443291280621590) (lf 3277077) (lf 3277077))) (node (node (lf 2617548835) (lf 9298122878036193493036) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 124804099325964) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941613) (lf 6124994650483552600078) (lf 1941613) (lf 1941613)) (node (lf 3539279) (lf 882809985133166624) (lf 3539279) (lf 3539279))) (node (node (lf 12550774955) (lf 8412697181293080428596) (lf 12550774955) (lf 12550774955)) (node (lf 8781587041621250719886) (lf 124807320944672) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958515) (lf 999906878945787918) (lf 958515) (lf 958515)) (node (lf 3391869) (lf 140748628918310) (lf 3391869) (lf 3391869)))) (node (node (node (lf 204817) (lf 13825531982) (lf 17181687868) (lf 204817)) (node (lf 3959873587) (lf 1144016568389992506) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061472918) (lf 1022435875957178438) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020088513050675347516) (lf 122060286918676) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10109185075051545919507) (lf 1135024762768031830) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 69823216705583) (lf 1144027563506122828) (lf 69823216705583) (lf 69823216705583)) (node (lf 1062975421309026468) (lf 91266444738572) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3309863) (lf 999913476552523798) (lf 3309863) (lf 3309863))) (node (node (lf 99517413531813) (lf 11677728814) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047159881) (lf 17181925388) (lf 7047159881) (lf 7047159881)) (node (lf 16980484269) (lf 882783596853854222) (lf 16980484269) (lf 16980484269)) (node (lf 3359067) (lf 140751447654432) (lf 3359067) (lf 3359067))) (node (node (lf 90673421238057828838834188) (lf 1026922976333217846) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 101553901350691461298454544) (lf 1022431475628900388) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023603) (lf 140752387686414) (lf 2023603) (lf 2023603)) (node (lf 11543814188) (lf 999900284157624368) (lf 11543814188) (lf 11543814188)))) (node (node (node (lf 1253521) (lf 1106016) (lf 1153030369411907652) (lf 1253521)) (node (lf 93091568025198314593337380) (lf 119860592590926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 977398781112287384) (lf 17181728872) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 9445881521099734106334) (lf 6789140491931134230550) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 117657945956486) (lf 1080989262411497479) (lf 117657945956486) (lf 117657945956486)) (node (lf 13356277955) (lf 1144046255204073548) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227529) (lf 122058541875212) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178809) (lf 90166933094432) (lf 3178809) (lf 3178809))) (node (node (lf 783718705347707014) (lf 1080962874132054068) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 981897982089117834) (lf 6644269076) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194287) (lf 7674593210272011567118) (lf 16175194287) (lf 16175194287)) (node (lf 3408231) (lf 792723701350400036) (lf 3408231) (lf 3408231))) (node (node (lf 34637770711055) (lf 125351037075510) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698586323) (lf 140752723427366) (lf 14698586323) (lf 14698586323)) (node (lf 2007269) (lf 4026794004) (lf 2007269) (lf 2007269)) (node (lf 954858787440328750) (lf 1153030368069730352) (lf 954858787440328750) (lf 954858787440328750)))))) (node (node (node (node (node (lf 155655) (lf 1080959577006932014) (lf 999917876343930928) (lf 155655)) (node (lf 91277957943849737030778894) (lf 1026938369496236086) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134419) (lf 1022424879364341808) (lf 14430134419) (lf 14430134419)) (node (lf 16443547861) (lf 14898429972) (lf 16443547861) (lf 16443547861))) (node (node (lf 1646761) (lf 15436128358) (lf 1153040265016705092) (lf 1646761)) (node (lf 1098979476296319140) (lf 138552290541646) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1558312547387064394) (lf 792711602964119564) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 17249067249) (lf 999889287296352278) (lf 17249067249) (lf 17249067249))) (node (node (lf 3825410071) (lf 1135033558995271782) (lf 3825410071) (lf 3825410071)) (node (lf 14161633475) (lf 8486529207877977800782) (lf 14161633475) (lf 14161633475)) (node (lf 13282160193960214593576) (lf 936857579513495564) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3359035) (lf 891803990382395424) (lf 3359035) (lf 3359035))) (node (node (lf 1384489) (lf 9297996781644673400884) (lf 1384489) (lf 1384489)) (node (lf 12248998395249496195084) (lf 124809065988116) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17114718383) (lf 7010555459613533536270) (lf 17114718383) (lf 17114718383)) (node (lf 3178857) (lf 855774093315112996) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1597575) (lf 1144013269854748679) (lf 999913478834225208) (lf 1597575)) (node (lf 8781442908838841073806) (lf 117660227125306) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14295916741) (lf 124807857881148) (lf 14295916741) (lf 14295916741)) (node (lf 17249001689) (lf 972874282441244692) (lf 17249001689) (lf 17249001689))) (node (node (lf 5301985295) (lf 9060483148) (lf 122059750178896) (lf 5301985295)) (node (lf 11511025036863824265240) (lf 139652339056726) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 140202699579599) (lf 114354578161676) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244301) (lf 1153018271696814102) (lf 3244301) (lf 3244301))) (node (node (lf 14698373267) (lf 11543511084) (lf 14698373267) (lf 14698373267)) (node (lf 56630687948871) (lf 8486529214475047567450) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941675) (lf 828740400520003598) (lf 1941675) (lf 1941675)) (node (lf 3260743) (lf 936849882931986464) (lf 3260743) (lf 3260743))) (node (node (lf 12416589993) (lf 1080962874132234292) (lf 12416589993) (lf 12416589993)) (node (lf 131406606508239) (lf 1022435872735952918) (lf 131406606508239) (lf 131406606508239)) (node (lf 132507057660081) (lf 140747018305550) (lf 132507057660081) (lf 132507057660081)) (node (lf 3359091) (lf 7969786164642314584102) (lf 3359091) (lf 3359091)))) (node (node (node (lf 122887) (lf 12482723847) (lf 140750642249788) (lf 122887)) (node (lf 132503030833321) (lf 9298086856935755857978) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804250415255) (lf 138003609010238) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007707) (lf 104460584468500) (lf 1007707) (lf 1007707))) (node (node (lf 3288604689) (lf 1026937272199315540) (lf 3288604689) (lf 3288604689)) (node (lf 33539064504365) (lf 131956831289446) (lf 33539064504365) (lf 33539064504365)) (node (lf 1859779) (lf 107756703186956) (lf 1859779) (lf 1859779)) (node (lf 3408159) (lf 7305793441184017317910) (lf 3408159) (lf 3408159))) (node (node (lf 12013854883) (lf 8412526041208705155118) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489772093574) (lf 124806381305868) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389501029) (lf 7231799294908138962958) (lf 8389501029) (lf 8389501029)) (node (lf 3473749) (lf 891820483057057824) (lf 3473749) (lf 3473749))) (node (node (lf 12550758563) (lf 8855464075059188760628) (lf 12550758563) (lf 12550758563)) (node (lf 53331750412365) (lf 124809065988128) (lf 53331750412365) (lf 53331750412365)) (node (lf 811059) (lf 999907978457432078) (lf 811059) (lf 811059)) (node (lf 3539325) (lf 1153025969352065062) (lf 3539325) (lf 3539325)))) (node (node (node (lf 598057) (lf 14362001413) (lf 999907981678657598) (lf 598057)) (node (lf 12550824083) (lf 14227767372) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348761) (lf 1022435876628267088) (lf 53332287348761) (lf 53332287348761)) (node (lf 14093884496544902529086) (lf 17180721172) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1728659) (lf 1026940570868416602) (lf 1728659) (lf 1728659)) (node (lf 8523341871) (lf 1026940568519524428) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563847118798886) (lf 936845484885409804) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506479) (lf 1153040261929697302) (lf 3506479) (lf 3506479))) (node (node (lf 8412526037914533249156) (lf 139649654702126) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270277) (lf 1022425976594284558) (lf 14564270277) (lf 14564270277)) (node (lf 7584211023) (lf 78072305156110) (lf 7584211023) (lf 7584211023)) (node (lf 3539291) (lf 17181687840) (lf 3539291) (lf 3539291))) (node (node (lf 1062946280693907620) (lf 14362001462) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1080978823360086160) (lf 1022418281623388198) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1859763) (lf 82467398795284) (lf 1859763) (lf 1859763)) (node (lf 963864887183458348) (lf 140749300006960) (lf 963864887183458348) (lf 963864887183458348))))) (node (node (node (node (lf 286731) (lf 12080021511) (lf 140752387964976) (lf 286731)) (node (lf 105015240155303) (lf 1026940568519524406) (lf 105015240155303) (lf 105015240155303)) (node (lf 1744981) (lf 140749300326448) (lf 1744981) (lf 1744981)) (node (lf 8523800679) (lf 882795691481792532) (lf 8523800679) (lf 8523800679))) (node (node (lf 2885787659) (lf 16107044871) (lf 7969930297422576746566) (lf 2885787659)) (node (lf 134152768102564) (lf 14227865684) (lf 134152768102564) (lf 134152768102564)) (node (lf 14698569931) (lf 891790796242665484) (lf 14698569931) (lf 14698569931)) (node (lf 3227907) (lf 7305658333195195957270) (lf 3227907) (lf 3227907))) (node (node (lf 5972893717) (lf 1144052852877934716) (lf 5972893717) (lf 5972893717)) (node (lf 55531042086981) (lf 9371972926716181774420) (lf 55531042086981) (lf 55531042086981)) (node (lf 909411) (lf 122059749982220) (lf 909411) (lf 909411)) (node (lf 3506491) (lf 140748628738080) (lf 3506491) (lf 3506491))) (node (node (lf 7046766631) (lf 117659824472116) (lf 7046766631) (lf 7046766631)) (node (lf 1695823) (lf 124804636344342) (lf 1695823) (lf 1695823)) (node (lf 62129722695761) (lf 999895883829346318) (lf 62129722695761) (lf 62129722695761)) (node (lf 3391851) (lf 7674701308757696561188) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335443) (lf 1105974) (lf 972878681561825336) (lf 1335443)) (node (lf 1450033) (lf 126456320278586) (lf 1450033) (lf 1450033)) (node (lf 16443416773) (lf 118753900298300) (lf 16443416773) (lf 16443416773)) (node (lf 17248985273) (lf 882806686598234132) (lf 17248985273) (lf 17248985273))) (node (node (lf 927820697673220230) (lf 131948912148487) (lf 140752388292696) (lf 927820697673220230)) (node (lf 12416622745) (lf 131956025983066) (lf 12416622745) (lf 12416622745)) (node (lf 139652943790286) (lf 738672804676943884) (lf 139652943790286) (lf 139652943790286)) (node (lf 3162383) (lf 7969822184643240591382) (lf 3162383) (lf 3162383))) (node (node (lf 4228128791) (lf 138550008840236) (lf 4228128791) (lf 4228128791)) (node (lf 98531217821735768159698950) (lf 1144046255204073568) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958059) (lf 891790796242714638) (lf 1958059) (lf 1958059)) (node (lf 3457357) (lf 140749836845088) (lf 3457357) (lf 3457357))) (node (node (lf 3154468899) (lf 9371873829932193398836) (lf 3154468899) (lf 3154468899)) (node (lf 113813078204559) (lf 140747555495958) (lf 113813078204559) (lf 113813078204559)) (node (lf 1085498367919390896) (lf 7969849201842958352398) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 3506547) (lf 7010591501604692099110) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1171591) (lf 1026922978548154426) (lf 122059749982268) (lf 1171591)) (node (lf 8855234388183685070992) (lf 8043744288718243676218) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122609976533143) (lf 1022431477776384068) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056411) (lf 140750642249748) (lf 2056411) (lf 2056411))) (node (node (lf 14026940559) (lf 1080980467862077524) (lf 14026940559) (lf 14026940559)) (node (lf 1423171021246464044) (lf 139654083887216) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 107598678076773038304280644) (lf 6979584012) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195173) (lf 882787997316579350) (lf 3195173) (lf 3195173))) (node (node (lf 55528894341157) (lf 102266258800686) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 124807320944652) (lf 5973286983) (lf 5973286983)) (node (lf 8389500973) (lf 999881590177972238) (lf 8389500973) (lf 8389500973)) (node (lf 3473751) (lf 140750642249760) (lf 3473751) (lf 3473751))) (node (node (lf 26941055131661) (lf 9372026952319524274228) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192783) (lf 17181925408) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056437) (lf 999913476015652878) (lf 2056437) (lf 2056437)) (node (lf 3441023) (lf 999913477626265638) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1253511) (lf 14630469637) (lf 1153035866567475262) (lf 1253511)) (node (lf 33538661834773) (lf 15301640268) (lf 33538661834773) (lf 33538661834773)) (node (lf 12691792317210438467608) (lf 140751447810128) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141304358953183) (lf 855766396733489174) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 83418980840614172431630340) (lf 1135026961925505114) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 17047216314) (lf 125351037239372) (lf 17047216314) (lf 17047216314)) (node (lf 1108016365720846534) (lf 936849882931986444) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3260721) (lf 747687700647411744) (lf 3260721) (lf 3260721))) (node (node (lf 56628540153895) (lf 8486430111093989425198) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107537483) (lf 140752723230734) (lf 6107537483) (lf 6107537483)) (node (lf 7449927727) (lf 7010501416418004992014) (lf 7449927727) (lf 7449927727)) (node (lf 3490145) (lf 7969741127546529169444) (lf 3490145) (lf 3490145))) (node (node (lf 1433647) (lf 15435874358) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1130507971215212582) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 972859988789870612) (lf 8389566565) (lf 8389566565)) (node (lf 1026915279751708679) (lf 7674728336952530599984) (lf 1026915279751708679) (lf 1026915279751708679))))) (node (node (node (node (lf 77978150488493595035746308) (lf 981883683739484212) (lf 122058139205688) (lf 77978150488493595035746308)) (node (lf 131403519221903) (lf 139646433230902) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933972254741) (lf 101161714024504) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 792724797103849492) (lf 7986798647) (lf 7986798647))) (node (node (lf 13624270987) (lf 16912449543) (lf 999917877820325958) (lf 13624270987)) (node (lf 31339772698647) (lf 138552693194836) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980336853) (lf 78072305008652) (lf 16980336853) (lf 16980336853)) (node (lf 3383707) (lf 6789194535126662774806) (lf 3383707) (lf 3383707))) (node (node (lf 12416393367) (lf 837764092583657516) (lf 12416393367) (lf 12416393367)) (node (lf 125908377182403) (lf 9371927891819419615318) (lf 125908377182403) (lf 125908377182403)) (node (lf 811083) (lf 140751984590860) (lf 811083) (lf 811083)) (node (lf 3350935) (lf 882802288551657504) (lf 3350935) (lf 3350935))) (node (node (lf 3825606697) (lf 126455917625396) (lf 3825606697) (lf 3825606697)) (node (lf 12322920481182758551566) (lf 82470016352278) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13577312605488510992432) (lf 7231952417295469838350) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3539307) (lf 7969885242734605287460) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1089541) (lf 119855693643830) (lf 891817184522125372) (lf 1089541)) (node (lf 91882494582086001678942224) (lf 927843783054819386) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12618104419557713788998) (lf 15234564156) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 140753999134904) (lf 104457765879828) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1187857) (lf 139646433067013) (lf 1187857) (lf 1187857)) (node (lf 11585104751533025091634) (lf 15435874400) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 193520556769312) (lf 855766396733407244) (lf 193520556769312) (lf 193520556769312)) (node (lf 3178773) (lf 936831191234347030) (lf 3178773) (lf 3178773))) (node (node (lf 6509830169) (lf 1135001672419475500) (lf 6509830169) (lf 6509830169)) (node (lf 127008023060679) (lf 15234719776) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056363) (lf 78072305057806) (lf 2056363) (lf 2056363)) (node (lf 3440975) (lf 14898659360) (lf 3440975) (lf 3440975))) (node (node (lf 3959775243) (lf 8412679166894570913844) (lf 3959775243) (lf 3959775243)) (node (lf 131406606491791) (lf 124806918242336) (lf 131406606491791) (lf 131406606491791)) (node (lf 974965) (lf 7305793436785970806798) (lf 974965) (lf 974965)) (node (lf 3187075) (lf 855775192826740774) (lf 3187075) (lf 3187075)))) (node (node (node (lf 139271) (lf 1105996) (lf 118754235842620) (lf 139271)) (node (lf 1466419) (lf 1026922976333529146) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 140752723673156) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020088513050675347516) (lf 122059749982228) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1543675923) (lf 117656804655190) (lf 1543675923) (lf 1543675923)) (node (lf 4228341815) (lf 1026933971449659468) (lf 4228341815) (lf 4228341815)) (node (lf 130307497435301) (lf 972867685371379724) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162407) (lf 891795196571336726) (lf 3162407) (lf 3162407))) (node (node (lf 99517413499043) (lf 116559910174766) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047028805) (lf 15235530764) (lf 7047028805) (lf 7047028805)) (node (lf 16175177901) (lf 747675606019473422) (lf 16175177901) (lf 16175177901)) (node (lf 3277145) (lf 972891874627551264) (lf 3277145) (lf 3277145))) (node (node (lf 33538393350157) (lf 954865381221548086) (lf 33538393350157) (lf 33538393350157)) (node (lf 62128917192777) (lf 90166597746724) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056439) (lf 972855591817641998) (lf 2056439) (lf 2056439)) (node (lf 1105925) (lf 140752387883046) (lf 1105925) (lf 1105925)))) (node (node (node (lf 1253509) (lf 786437) (lf 122058542219326) (lf 1253509)) (node (lf 64325524332597) (lf 17046683724) (lf 64325524332597) (lf 64325524332597)) (node (lf 14564384921) (lf 124809066119256) (lf 14564384921) (lf 14564384921)) (node (lf 141304358756543) (lf 122055857274902) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 84023517546404981246148614) (lf 131950321729632) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1597507) (lf 1144039658134208588) (lf 1597507) (lf 1597507)) (node (lf 62129454243941) (lf 114354578489356) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408183) (lf 882795691481792544) (lf 3408183) (lf 3408183))) (node (node (lf 88859811120685952419553286) (lf 9298194936729743179822) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13893197963) (lf 124805575901204) (lf 13893197963) (lf 13893197963)) (node (lf 16175194343) (lf 738668411193950222) (lf 16175194343) (lf 16175194343)) (node (lf 3424613) (lf 7010555471708161441828) (lf 3424613) (lf 3424613))) (node (node (lf 26941189316623) (lf 113254932774966) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107619411) (lf 1022431475763118118) (lf 6107619411) (lf 6107619411)) (node (lf 7852564533) (lf 90162369658900) (lf 7852564533) (lf 7852564533)) (node (lf 11678048302) (lf 7674737344151785357360) (lf 11678048302) (lf 11678048302))))) (node (node (node (node (lf 1597573) (lf 1026919680147488820) (lf 7674728341350577111096) (lf 1597573)) (node (lf 131403384938639) (lf 1144046255204073526) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308434414017740820) (lf 104460248924220) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023639) (lf 828759092217905172) (lf 2023639) (lf 2023639))) (node (node (lf 9887797105876965343236) (lf 17046683655) (lf 140752388145222) (lf 9887797105876965343236)) (node (lf 93696104730989123407757334) (lf 125358687682646) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16913219796) (lf 90162369560588) (lf 16913219796) (lf 16913219796)) (node (lf 3260681) (lf 7674638250666331865110) (lf 3260681) (lf 3260681))) (node (node (lf 1794195) (lf 113261241024556) (lf 1794195) (lf 1794195)) (node (lf 8412670170696942895236) (lf 1144031961552781398) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1958125) (lf 78067473219598) (lf 1958125) (lf 1958125)) (node (lf 3260741) (lf 140749299908640) (lf 3260741) (lf 3260741))) (node (node (lf 11879653543) (lf 927840484519936052) (lf 11879653543) (lf 11879653543)) (node (lf 114912858300559) (lf 1022424877619511318) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419363505) (lf 1153022669206519822) (lf 141303419363505) (lf 141303419363505)) (node (lf 3441009) (lf 6789194543922755797030) (lf 3441009) (lf 3441009)))) (node (node (node (lf 565253) (lf 126452897726518) (lf 104460584468540) (lf 565253)) (node (lf 97318524526737) (lf 1080966172667117626) (lf 97318524526737) (lf 97318524526737)) (node (lf 122610110881991) (lf 1022424880303865918) (lf 122610110881991) (lf 122610110881991)) (node (lf 140753864687800) (lf 6979813396) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 5435957263) (lf 1035941173053407310) (lf 5435957263) (lf 5435957263)) (node (lf 12819325107) (lf 126459138850916) (lf 12819325107) (lf 12819325107)) (node (lf 811075) (lf 82470351585292) (lf 811075) (lf 811075)) (node (lf 3293461) (lf 7674701301061115166742) (lf 3293461) (lf 3293461))) (node (node (lf 11208532131) (lf 981879283209945132) (lf 11208532131) (lf 11208532131)) (node (lf 127008023109831) (lf 15233875980) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194661) (lf 6493929531958414721038) (lf 7584194661) (lf 7584194661)) (node (lf 3244369) (lf 936853181466918944) (lf 3244369) (lf 3244369))) (node (node (lf 11611234443) (lf 8855419039062914973748) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125297806) (lf 138001460477984) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974947) (lf 882783599270068238) (lf 974947) (lf 974947)) (node (lf 3416479) (lf 7231979452087373643814) (lf 3416479) (lf 3416479)))) (node (node (node (lf 335889) (lf 14227767301) (lf 17180721212) (lf 335889)) (node (lf 12550840499) (lf 9298185936127558189114) (lf 12550840499) (lf 12550840499)) (node (lf 9076798001593970114710) (lf 124809469542470) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436585663037500) (lf 118754235842580) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1237139) (lf 1135024762902249558) (lf 1237139) (lf 1237139)) (node (lf 8523341883) (lf 1144030862041055308) (lf 8523341883) (lf 8523341883)) (node (lf 1099004218327990436) (lf 828759092217905164) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457325) (lf 936831192845123606) (lf 3457325) (lf 3457325))) (node (node (lf 125905692598437) (lf 125356003328046) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512069) (lf 124804099473422) (lf 13490512069) (lf 13490512069)) (node (lf 1135039063399366828) (lf 891790796242812942) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3391835) (lf 122060286918688) (lf 3391835) (lf 3391835))) (node (node (lf 97318390292645) (lf 1135009369000722486) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178595529) (lf 1022435873675477028) (lf 132505178595529) (lf 132505178595529)) (node (lf 2056419) (lf 140747018665998) (lf 2056419) (lf 2056419)) (node (lf 11543085063) (lf 828759095439196208) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 1384593) (lf 15301640197) (lf 7969930296323065118788) (lf 1384593)) (node (lf 93091568025196665124454420) (lf 13825212494) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1794139) (lf 17181925480) (lf 1794139) (lf 1794139)) (node (lf 9445881521099734106302) (lf 738672806287671318) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 117657878806662) (lf 1080989263955099748) (lf 117657878806662) (lf 117657878806662)) (node (lf 13624713411) (lf 8412679181188222074958) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227497) (lf 936856480001851404) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211577) (lf 140748494503968) (lf 3211577) (lf 3211577))) (node (node (lf 8486285992611741450374) (lf 1135006070465806388) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388921869) (lf 15234203668) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718439) (lf 999890386271125518) (lf 17114718439) (lf 17114718439)) (node (lf 3424615) (lf 1153018272636338212) (lf 3424615) (lf 3424615))) (node (node (lf 91276186993368266130636814) (lf 139646433067062) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14295916739) (lf 140754334040102) (lf 14295916739) (lf 14295916739)) (node (lf 2007253) (lf 104457765650452) (lf 2007253) (lf 2007253)) (node (lf 963865986829303854) (lf 7969930285327948841008) (lf 963865986829303854) (lf 963865986829303854)))))) (node (node (node (node (node (lf 286727) (lf 1080959577141149742) (lf 972874283515314224) (lf 286727)) (node (lf 97318524510375) (lf 1035945568885194806) (lf 97318524510375) (lf 97318524510375)) (node (lf 14698569923) (lf 1022431476434206768) (lf 14698569923) (lf 14698569923)) (node (lf 16443547829) (lf 6979584020) (lf 16443547829) (lf 16443547829))) (node (node (lf 7379454317793767374980) (lf 15436144742) (lf 122058944872516) (lf 7379454317793767374980)) (node (lf 134152768102578) (lf 139651802185806) (lf 134152768102578) (lf 134152768102578)) (node (lf 14967070931) (lf 828740400519954444) (lf 14967070931) (lf 14967070931)) (node (lf 17249050865) (lf 738672809240461334) (lf 17249050865) (lf 17249050865))) (node (node (lf 5972893719) (lf 1144040758250029158) (lf 5972893719) (lf 5972893719)) (node (lf 8338874188302428700867) (lf 9298194954321929224270) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909421) (lf 972886377069330444) (lf 909421) (lf 909421)) (node (lf 3391803) (lf 936839987327189024) (lf 3391803) (lf 3391803))) (node (node (lf 2751782949) (lf 12080218164) (lf 2751782949) (lf 2751782949)) (node (lf 12249124497688531386380) (lf 15234564116) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040714415) (lf 7231916388498450808846) (lf 16040714415) (lf 16040714415)) (node (lf 3260777) (lf 936838887815741476) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1204363) (lf 1144013270459334708) (lf 936849884542795832) (lf 1204363)) (node (lf 8781505959783715651726) (lf 119859250413626) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564368581) (lf 138001997414460) (lf 14564368581) (lf 14564368581)) (node (lf 17249001657) (lf 122057602236436) (lf 17249001657) (lf 17249001657))) (node (node (lf 81605370723237347941498886) (lf 125353251864652) (lf 140752388227152) (lf 81605370723237347941498886)) (node (lf 1405154423445192728) (lf 14630518874) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1144036915530088654) (lf 6979485708) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3260685) (lf 7010591492808599076886) (lf 3260685) (lf 3260685))) (node (node (lf 14698373259) (lf 125355869110316) (lf 14698373259) (lf 14698373259)) (node (lf 98530627489893313900199942) (lf 9371972930014716657754) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958115) (lf 78069352267790) (lf 1958115) (lf 1958115)) (node (lf 3293511) (lf 972878680487821344) (lf 3293511) (lf 3293511))) (node (node (lf 1400875) (lf 1144013269854945332) (lf 1400875) (lf 1400875)) (node (lf 122609573945487) (lf 124809469149206) (lf 122609573945487) (lf 122609573945487)) (node (lf 141303419117745) (lf 7231979438893234110478) (lf 141303419117745) (lf 141303419117745)) (node (lf 3391859) (lf 999895885439959078) (lf 3391859) (lf 3391859)))) (node (node (node (lf 188423) (lf 12483354682) (lf 122059078811708) (lf 188423)) (node (lf 132503030833297) (lf 7896161328929044070458) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976631495) (lf 124807321288766) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007675) (lf 936856480001851412) (lf 1007675) (lf 1007675))) (node (node (lf 5436088337) (lf 1026937269984591879) (lf 5436088337) (lf 5436088337)) (node (lf 68723570860085) (lf 138553901154406) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859747) (lf 114354578259980) (lf 1859747) (lf 1859747)) (node (lf 3522847) (lf 7674728322658879438870) (lf 3522847) (lf 3522847))) (node (node (lf 12013887651) (lf 8855247898978539700270) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 124806918242316) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 7305586271203111387150) (lf 7315693645) (lf 7315693645)) (node (lf 3490133) (lf 936856480001851424) (lf 3490133) (lf 3490133))) (node (node (lf 12550758539) (lf 9298185932829023305780) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434573) (lf 15235530784) (lf 62127843434573) (lf 62127843434573)) (node (lf 679987) (lf 891790798524825614) (lf 679987) (lf 679987)) (node (lf 3359103) (lf 999906880556400678) (lf 3359103) (lf 3359103)))) (node (node (node (lf 79791760605869320014184452) (lf 14362386518) (lf 7969930293024530235454) (lf 79791760605869320014184452)) (node (lf 837768498751226002) (lf 14362001484) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332287332425) (lf 122059750137936) (lf 53332287332425) (lf 53332287332425)) (node (lf 1720444884832141374) (lf 747680004065984534) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 46732801122323) (lf 1035947770123173978) (lf 46732801122323) (lf 46732801122323)) (node (lf 140200551866543) (lf 1035947767908483148) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563297027211302) (lf 972874282441244684) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522863) (lf 122055857864726) (lf 3522863) (lf 3522863))) (node (node (lf 8412526040113556504708) (lf 927837185985052718) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564335817) (lf 936826794463068174) (lf 14564335817) (lf 14564335817)) (node (lf 7584210991) (lf 140747018076174) (lf 7584210991) (lf 7584210991)) (node (lf 3318163) (lf 17180721184) (lf 3318163) (lf 3318163))) (node (node (lf 129754184655018) (lf 14630469686) (lf 129754184655018) (lf 129754184655018)) (node (lf 131955422773392) (lf 124805710315558) (lf 131955422773392) (lf 131955422773392)) (node (lf 1728691) (lf 855766396733407252) (lf 1728691) (lf 1728691)) (node (lf 981879285692973100) (lf 999903582692556848) (lf 981879285692973100) (lf 981879285692973100))))) (node (node (node (node (lf 548875) (lf 12080701492) (lf 140749300367408) (lf 548875)) (node (lf 97318524477583) (lf 1035947767908483126) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933972369477) (lf 140752723509296) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523800663) (lf 936838887815544852) (lf 8523800663) (lf 8523800663))) (node (node (lf 5033271307) (lf 16107233392) (lf 999913479773749318) (lf 5033271307)) (node (lf 31339772796967) (lf 125358553464916) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794259) (lf 936826793187459084) (lf 1794259) (lf 1794259)) (node (lf 3416479) (lf 7674593214670058078230) (lf 3416479) (lf 3416479))) (node (node (lf 3825475609) (lf 95669054717996) (lf 3825475609) (lf 3825475609)) (node (lf 97926090784102505085681668) (lf 9371981933915436531796) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1007727) (lf 114356189265932) (lf 1007727) (lf 1007727)) (node (lf 3522875) (lf 828759092217905184) (lf 3522875) (lf 3522875))) (node (node (lf 3288670245) (lf 119858847760436) (lf 3288670245) (lf 3288670245)) (node (lf 44535523106831) (lf 1022407285433204758) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722499121) (lf 792711606722494478) (lf 62129722499121) (lf 62129722499121)) (node (lf 3441003) (lf 999903581887250468) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597587) (lf 8926101558) (lf 122058139566136) (lf 1597587)) (node (lf 62125695688749) (lf 131953878499386) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098997070630109380) (lf 124809065988156) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16443449529) (lf 936849882931986452) (lf 16443449529) (lf 16443449529))) (node (node (lf 7600842263877932630150) (lf 131950455947340) (lf 17181687912) (lf 7600842263877932630150)) (node (lf 101716906541208) (lf 138553095848026) (lf 101716906541208) (lf 101716906541208)) (node (lf 139652943757518) (lf 747680004065902604) (lf 139652943757518) (lf 139652943757518)) (node (lf 3211535) (lf 999900282412793878) (lf 3211535) (lf 3211535))) (node (node (lf 4228128783) (lf 139649520484396) (lf 4228128783) (lf 4228128783)) (node (lf 113812943986883) (lf 1144052852273938528) (lf 113812943986883) (lf 113812943986883)) (node (lf 1859787) (lf 936826793187508238) (lf 1859787) (lf 1859787)) (node (lf 3490125) (lf 104457765879840) (lf 3490125) (lf 3490125))) (node (node (lf 3959808043) (lf 8412670159695316156468) (lf 3959808043) (lf 3959808043)) (node (lf 122609439694991) (lf 124805575901216) (lf 122609439694991) (lf 122609439694991)) (node (lf 9445818464107209818288) (lf 999903580410855438) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3539315) (lf 7674674288259443916838) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1237127) (lf 622597) (lf 114356189265980) (lf 1237127)) (node (lf 1080961229026328720) (lf 963872581281824826) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804653068439) (lf 1022435875822960708) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056379) (lf 972886377069330452) (lf 2056379) (lf 2056379))) (node (node (lf 14027202705) (lf 1135023663390621780) (lf 14027202705) (lf 14027202705)) (node (lf 1423205656064065580) (lf 139654889193596) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 107598678076773038304280612) (lf 17180131340) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227941) (lf 1153029266813255702) (lf 3227941) (lf 3227941))) (node (node (lf 88253503491431971867082756) (lf 8043618181331607306286) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 124807723646988) (lf 7047028807) (lf 7047028807)) (node (lf 7315497005) (lf 675618016410648590) (lf 7315497005) (lf 7315497005)) (node (lf 3490135) (lf 122059078811680) (lf 3490135) (lf 3490135))) (node (node (lf 24741897609229) (lf 9372080995515052818484) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418185) (lf 1022408385884373028) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007267) (lf 936826794798612494) (lf 2007267) (lf 2007267)) (node (lf 3473791) (lf 936839988938145830) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1384583) (lf 14630821978) (lf 999917877283455038) (lf 1384583)) (node (lf 29140480991253) (lf 15435874380) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691792317210304249880) (lf 140752723771472) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 141304358953151) (lf 882787994900365334) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10182981059645284720644) (lf 1144034161180262490) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 139650796044462) (lf 138546787385420) (lf 139650796044462) (lf 139650796044462)) (node (lf 1108016365720846502) (lf 101162049536012) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3309873) (lf 792723697592205344) (lf 3309873) (lf 3309873))) (node (node (lf 56628540203047) (lf 7896161322331974303790) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107553867) (lf 140754333843470) (lf 6107553867) (lf 6107553867)) (node (lf 8523735119) (lf 7674584203072756809742) (lf 8523735119) (lf 8523735119)) (node (lf 3514795) (lf 747687705076613156) (lf 3514795) (lf 3514795))) (node (node (lf 26941189349415) (lf 16107044918) (lf 26941189349415) (lf 26941189349415)) (node (lf 5839167571) (lf 1022424878693253158) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 122055857192980) (lf 8389566549) (lf 8389566549)) (node (lf 1080958476085460999) (lf 7969876242132420296752) (lf 1080958476085460999) (lf 1080958476085460999))))) (node (node (node (node (lf 1138821) (lf 98962489376775) (lf 140749836877880) (lf 1138821)) (node (lf 96218744414351) (lf 1080989262411497526) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 124806918275128) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 855775192826560532) (lf 7986667575) (lf 7986667575))) (node (node (lf 1400971) (lf 16912539772) (lf 972886378143219782) (lf 1400971)) (node (lf 34638307581975) (lf 139652204838996) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794261) (lf 140747017928716) (lf 1794261) (lf 1794261)) (node (lf 3178761) (lf 792716001816215574) (lf 3178761) (lf 3178761))) (node (node (lf 14563877015) (lf 11543167020) (lf 14563877015) (lf 14563877015)) (node (lf 125908377215173) (lf 1026938369496318038) (lf 125908377215173) (lf 125908377215173)) (node (lf 811051) (lf 17181687820) (lf 811051) (lf 811051)) (node (lf 3547567) (lf 936845484885409824) (lf 3547567) (lf 3547567))) (node (node (lf 7046832169) (lf 131953475846196) (lf 7046832169) (lf 7046832169)) (node (lf 12322920480632667160590) (lf 124804636573718) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 111225344864161882050265136) (lf 7674674275065304383502) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3285391) (lf 999907979933827108) (lf 3285391) (lf 3285391)))) (node (node (node (lf 106501) (lf 119855827861558) (lf 936853181466918972) (lf 106501)) (node (lf 11216124826914795094032) (lf 981886979388571706) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12618104419557713788950) (lf 16845176892) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1153056760913395896) (lf 107756703416340) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1140973581) (lf 139646433067015) (lf 1140973581) (lf 1140973581)) (node (lf 11585104751533025091626) (lf 16107044960) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 193520556703776) (lf 882787994900283404) (lf 193520556703776) (lf 193520556703776)) (node (lf 3195157) (lf 122055857504278) (lf 3195157) (lf 3195157))) (node (node (lf 6509830161) (lf 927836087681400876) (lf 6509830161) (lf 6509830161)) (node (lf 118211393151171) (lf 16845135932) (lf 118211393151171) (lf 118211393151171)) (node (lf 1663147) (lf 140747017977870) (lf 1663147) (lf 1663147)) (node (lf 3457359) (lf 6979813408) (lf 3457359) (lf 3457359))) (node (node (lf 11745468587) (lf 8855401024664405458996) (lf 11745468587) (lf 11745468587)) (node (lf 8781650092566125297862) (lf 6644269088) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958563) (lf 7674728318260832927758) (lf 958563) (lf 958563)) (node (lf 3219847) (lf 122056931246118) (lf 3219847) (lf 3219847)))) (node (node (node (lf 204807) (lf 13825064965) (lf 140751984590908) (lf 204807)) (node (lf 3691421747) (lf 1080966172667281466) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571222) (lf 140754334285892) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436586065756220) (lf 114356189265940) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 3422724115) (lf 1080981567239487574) (lf 3422724115) (lf 3422724115)) (node (lf 69823216705591) (lf 1035941170838618188) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099008066820260036) (lf 122056796831756) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211559) (lf 1153030366324899862) (lf 3211559) (lf 3211559))) (node (node (lf 125905692565667) (lf 117659421818926) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973352521) (lf 15234564108) (lf 5973352521) (lf 5973352521)) (node (lf 16980484325) (lf 792711602964267022) (lf 16980484325) (lf 16980484325)) (node (lf 3293529) (lf 122059749982240) (lf 3293529) (lf 3293529))) (node (node (lf 33538124849165) (lf 981886979388424246) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192721) (lf 124805576097828) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023651) (lf 1153040261392826382) (lf 2023651) (lf 2023651)) (node (lf 1089543) (lf 7231952435987167510576) (lf 1089543) (lf 1089543)))) (node (node (node (lf 1384581) (lf 1089632) (lf 140752388079678) (lf 1384581)) (node (lf 31339638464533) (lf 116562057658446) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564368585) (lf 140752723837016) (lf 14564368585) (lf 14564368585)) (node (lf 140204310257855) (lf 82470351667222) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 83573018345606) (lf 138547525812320) (lf 83573018345606) (lf 83573018345606)) (node (lf 4765294659) (lf 1144040757645852748) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 14898659340) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424567) (lf 936838887815544864) (lf 3424567) (lf 3424567))) (node (node (lf 96218610196643) (lf 12080037940) (lf 96218610196643) (lf 96218610196643)) (node (lf 14698504387) (lf 124805710135316) (lf 14698504387) (lf 14698504387)) (node (lf 17114734831) (lf 1153011674090078222) (lf 17114734831) (lf 17114734831)) (node (lf 3457381) (lf 7674638258362913259556) (lf 3457381) (lf 3457381))) (node (node (lf 61026184060967) (lf 117653516156982) (lf 61026184060967) (lf 61026184060967)) (node (lf 6107586579) (lf 1022435873809694758) (lf 6107586579) (lf 6107586579)) (node (lf 7852433461) (lf 96760244731924) (lf 7852433461) (lf 7852433461)) (node (lf 95666437718062) (lf 999907980739133488) (lf 95666437718062) (lf 95666437718062))))) (node (node (node (node (lf 1138823) (lf 1035926877187244039) (lf 999906881764360248) (lf 1138823)) (node (lf 131404458745999) (lf 12482871354) (lf 131404458745999) (lf 131404458745999)) (node (lf 12544308436063486509076) (lf 107758783856700) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17114783975) (lf 882802288551657492) (lf 17114783975) (lf 17114783975))) (node (node (lf 9887797121270329483268) (lf 17046757502) (lf 999917878491414608) (lf 9887797121270329483268)) (node (lf 93696104730988573316399126) (lf 126458199326806) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610245099727) (lf 96760244633612) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293449) (lf 7969786155846221561878) (lf 3293449) (lf 3293449))) (node (node (lf 1532043) (lf 116559775957036) (lf 1532043) (lf 1532043)) (node (lf 1026937276495052932) (lf 9298185951520720978006) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941731) (lf 738668406630416398) (lf 1941731) (lf 1941731)) (node (lf 3293509) (lf 101159096746016) (lf 3293509) (lf 3293509))) (node (node (lf 12416524455) (lf 963869282075770932) (lf 12416524455) (lf 12416524455)) (node (lf 122609573945543) (lf 1022425977131155478) (lf 122609573945543) (lf 122609573945543)) (node (lf 132507191877809) (lf 855761998687207438) (lf 132507191877809) (lf 132507191877809)) (node (lf 3457393) (lf 792724797909237798) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1351813) (lf 138547391594550) (lf 140750239547452) (lf 1351813)) (node (lf 132503030849709) (lf 927843784262795322) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804653084887) (lf 936853182742134846) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056315) (lf 17180360724) (lf 2056315) (lf 2056315))) (node (node (lf 2214731789) (lf 1135020364855738446) (lf 2214731789) (lf 2214731789)) (node (lf 12819325099) (lf 131956697071716) (lf 12819325099) (lf 12819325099)) (node (lf 811043) (lf 90162369658892) (lf 811043) (lf 811043)) (node (lf 3326229) (lf 999903580947726358) (lf 3326229) (lf 3326229))) (node (node (lf 11476967587) (lf 8855419034664868462636) (lf 11476967587) (lf 11476967587)) (node (lf 7896134315035445444742) (lf 15233974284) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389533805) (lf 6789077437138304417806) (lf 8389533805) (lf 8389533805)) (node (lf 3260753) (lf 122058541875232) (lf 3260753) (lf 3260753))) (node (node (lf 11745452195) (lf 1026919677798645812) (lf 11745452195) (lf 11745452195)) (node (lf 8781650092566125265038) (lf 124807723647008) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974931) (lf 1153029266276384782) (lf 974931) (lf 974931)) (node (lf 3441021) (lf 7674701309857208188966) (lf 3441021) (lf 3441021)))) (node (node (node (lf 598033) (lf 14228168788) (lf 7674728344649111994430) (lf 598033)) (node (lf 12148170915) (lf 9372026955618059157562) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 124807858159686) (lf 1777753) (lf 1777753)) (node (lf 1153060609606975724) (lf 140751984590868) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12013723795) (lf 1144031962157006934) (lf 12013723795) (lf 12013723795)) (node (lf 4228309039) (lf 1026938369496236108) (lf 4228309039) (lf 4228309039)) (node (lf 9003074083391570215076) (lf 855780690384781324) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408175) (lf 1153035863883120662) (lf 3408175) (lf 3408175))) (node (node (lf 125906229502117) (lf 126455514972206) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399367) (lf 1022413881966198798) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 936826793187606542) (lf 1957999) (lf 1957999)) (node (lf 3440987) (lf 118754235842592) (lf 3440987) (lf 3440987))) (node (node (lf 130304007577765) (lf 622646) (lf 130304007577765) (lf 130304007577765)) (node (lf 132505178595473) (lf 124805576458276) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056403) (lf 82465519747092) (lf 2056403) (lf 2056403)) (node (lf 11543830572) (lf 1153022671488221232) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 1646737) (lf 15301910628) (lf 999913479639531588) (lf 1646737)) (node (lf 101716973740197) (lf 125358150811726) (lf 101716973740197) (lf 101716973740197)) (node (lf 1558312547387064394) (lf 78066667864076) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 9445881521099733975230) (lf 7010501420816051503126) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1253401) (lf 1135032459483644004) (lf 1253401) (lf 1253401)) (node (lf 14161584323) (lf 981897974907617358) (lf 14161584323) (lf 14161584323)) (node (lf 13282160193960349040712) (lf 122058944577548) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3227961) (lf 792724797103849504) (lf 3227961) (lf 3227961))) (node (node (lf 1035920284480454790) (lf 102266661453876) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 42336231399437) (lf 124807320944660) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 1153012773601722382) (lf 16040911055) (lf 16040911055)) (node (lf 3457383) (lf 7674674287159932289060) (lf 3457383) (lf 3457383))) (node (node (lf 91277957943850287122169894) (lf 1135020364117164086) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14295916691) (lf 1022418282294476848) (lf 14295916691) (lf 14295916691)) (node (lf 2007221) (lf 107756703186964) (lf 2007221) (lf 2007221)) (node (lf 95666572099630) (lf 999913478297354288) (lf 95666572099630) (lf 95666572099630)))))) (node (node (node (node (node (lf 548871) (lf 98965106638900) (lf 1153040263674527792) (lf 548871)) (node (lf 105015240155307) (lf 1135024762163740726) (lf 105015240155307) (lf 105015240155307)) (node (lf 14698569875) (lf 936845487771353136) (lf 14698569875) (lf 14698569875)) (node (lf 16443416757) (lf 17180131348) (lf 16443416757) (lf 16443416757))) (node (node (lf 1138699) (lf 16107044869) (lf 140752388128836) (lf 1138699)) (node (lf 1098979476296319140) (lf 117661971955796) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967070923) (lf 855761998686830604) (lf 14967070923) (lf 14967070923)) (node (lf 141304291885296) (lf 6494001593950499291158) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 2214797333) (lf 1135039056553410672) (lf 2214797333) (lf 2214797333)) (node (lf 1613893) (lf 9372026966613175435342) (lf 1613893) (lf 1613893)) (node (lf 893003) (lf 122059078811660) (lf 893003) (lf 893003)) (node (lf 3440955) (lf 122056931065888) (lf 3440955) (lf 3440955))) (node (node (lf 3288670247) (lf 113261777895476) (lf 3288670247) (lf 3288670247)) (node (lf 12249124496039062568972) (lf 17181728788) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1974385) (lf 7674638246268285353998) (lf 1974385) (lf 1974385)) (node (lf 3309929) (lf 122056797028388) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1335435) (lf 102263507337270) (lf 1153035866164822072) (lf 1335435)) (node (lf 8781505959783715618958) (lf 12483035194) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443449557) (lf 114355853721660) (lf 16443449557) (lf 16443449557)) (node (lf 16577667257) (lf 96764002959380) (lf 16577667257) (lf 16577667257))) (node (node (lf 113811198713999) (lf 125351037075463) (lf 140751447851088) (lf 113811198713999)) (node (lf 1405154423310975000) (lf 125358956118106) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122610177982670) (lf 17180033036) (lf 122610177982670) (lf 122610177982670)) (node (lf 3293453) (lf 7231952421693516349462) (lf 3293453) (lf 3293453))) (node (node (lf 119859250872458) (lf 126455380754476) (lf 119859250872458) (lf 119859250872458)) (node (lf 98531217785703672605851654) (lf 9372081016405773746266) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056431) (lf 855761998686879758) (lf 2056431) (lf 2056431)) (node (lf 3342663) (lf 122058139172896) (lf 3342663) (lf 3342663))) (node (node (lf 3154485291) (lf 927840485727911988) (lf 3154485291) (lf 3154485291)) (node (lf 131405666967695) (lf 138003608682518) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153054011731837136) (lf 7305766415188206534670) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3424627) (lf 792724800862027814) (lf 3424627) (lf 3424627)))) (node (node (node (lf 319495) (lf 954865384510095418) (lf 140750776483900) (lf 319495)) (node (lf 797232803100295312) (lf 8412670162993851039802) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118211661586583) (lf 140752723623998) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072827) (lf 122058944577556) (lf 2072827) (lf 2072827))) (node (node (lf 5436219409) (lf 1035944471588290644) (lf 5436219409) (lf 5436219409)) (node (lf 68723570860077) (lf 139653412798566) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 118753161641996) (lf 1876069) (lf 1876069)) (node (lf 3211553) (lf 7969876227838769135638) (lf 3211553) (lf 3211553))) (node (node (lf 8338730055520019054755) (lf 11677384750) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 6644269068) (lf 4899528773) (lf 4899528773)) (node (lf 7315693613) (lf 7674521152677973508110) (lf 7315693613) (lf 7315693613)) (node (lf 3408215) (lf 122058944577568) (lf 3408215) (lf 3408215))) (node (node (lf 1417261) (lf 9371972909123995729972) (lf 1417261) (lf 1417261)) (node (lf 44535523155985) (lf 15234564128) (lf 44535523155985) (lf 44535523155985)) (node (lf 111830139851395718072385586) (lf 1153030365788028942) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3383707) (lf 7969885243834116915238) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1106053) (lf 14362001415) (lf 999913479236878398) (lf 1106053)) (node (lf 1482805) (lf 14630469708) (lf 1482805) (lf 1482805)) (node (lf 103971162662587912732344344) (lf 124809469624400) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1720444884832075838) (lf 792716001010778134) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10182836929063844724740) (lf 1080983766262743130) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819316910) (lf 1080983764853276748) (lf 12819316910) (lf 12819316910)) (node (lf 131407143297191) (lf 122057602236428) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211569) (lf 140752387751958) (lf 3211569) (lf 3211569))) (node (node (lf 8412526040113757855876) (lf 95663954690094) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1663051) (lf 1022431474152505358) (lf 1663051) (lf 1663051)) (node (lf 8523735143) (lf 6493992582353198022670) (lf 8523735143) (lf 8523735143)) (node (lf 3375457) (lf 7010510435711887654948) (lf 3375457) (lf 3375457))) (node (node (lf 129753983303844) (lf 786486) (lf 129753983303844) (lf 129753983303844)) (node (lf 1080978823360086160) (lf 137999849848870) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 9224480056518695862450) (lf 882787994900283412) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 94566926254124) (lf 1153025970023153712) (lf 94566926254124) (lf 94566926254124))))) (node (node (node (node (lf 286739) (lf 98965106819124) (lf 855785088431390776) (lf 286739)) (node (lf 105015240155279) (lf 1080983764853276726) (lf 105015240155279) (lf 105015240155279)) (node (lf 48933972369429) (lf 140749300523056) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800631) (lf 122056796831764) (lf 8523800631) (lf 8523800631))) (node (node (lf 1171595) (lf 16912449541) (lf 936857581124190278) (lf 1171595)) (node (lf 34638441930791) (lf 126458065109076) (lf 34638441930791) (lf 34638441930791)) (node (lf 1794251) (lf 972855590743293964) (lf 1794251) (lf 1794251)) (node (lf 3514795) (lf 999890386807996438) (lf 3514795) (lf 3514795))) (node (node (lf 5972959257) (lf 98967589650476) (lf 5972959257) (lf 5972959257)) (node (lf 97926681115941660810297348) (lf 981902372954128470) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909387) (lf 140751447654412) (lf 909387) (lf 909387)) (node (lf 3244349) (lf 96761050169376) (lf 3244349) (lf 3244349))) (node (node (lf 3825541157) (lf 12080382004) (lf 3825541157) (lf 3825541157)) (node (lf 12322920481182758551622) (lf 1022408384944848918) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 62129454063665) (lf 1153018271159943182) (lf 62129454063665) (lf 62129454063665)) (node (lf 3457387) (lf 7674728330355460833316) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597603) (lf 113258757996598) (lf 140752388030520) (lf 1597603)) (node (lf 62125695688745) (lf 138550948364346) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 14898978876) (lf 1761367) (lf 1761367)) (node (lf 17248755897) (lf 101162049536020) (lf 17248755897) (lf 17248755897))) (node (node (lf 927837190414786694) (lf 138547391594572) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1531963) (lf 139652607492186) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 792716001010696204) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424531) (lf 828744801788035094) (lf 3424531) (lf 3424531))) (node (node (lf 4228046863) (lf 94564443062316) (lf 4228046863) (lf 4228046863)) (node (lf 118211393167559) (lf 9298194966416557129828) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859755) (lf 972855590743343118) (lf 1859755) (lf 1859755)) (node (lf 3359055) (lf 114354578489376) (lf 3359055) (lf 3359055))) (node (node (lf 3154468875) (lf 9371900851529957670964) (lf 3154468875) (lf 3154468875)) (node (lf 122609439662223) (lf 124805710135328) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153054011731607728) (lf 855762001505796110) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3252619) (lf 999900283486535718) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1368199) (lf 1089612) (lf 140751447654460) (lf 1368199)) (node (lf 1080961229026295952) (lf 8412679170193105797178) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804116066455) (lf 124809469526084) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 122059078811668) (lf 2072701) (lf 2072701))) (node (node (lf 114361021636750) (lf 1144030862645379156) (lf 114361021636750) (lf 114361021636750)) (node (lf 1564735) (lf 954876376337989708) (lf 1564735) (lf 1564735)) (node (lf 107598382910851810972958756) (lf 855774093314916364) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260709) (lf 7969885235038023893014) (lf 3260709) (lf 3260709))) (node (node (lf 88255274414891845003001860) (lf 11677564974) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416069) (lf 124808529051660) (lf 5436416069) (lf 5436416069)) (node (lf 16175177957) (lf 1153003977508569102) (lf 16175177957) (lf 16175177957)) (node (lf 3211609) (lf 108858631045152) (lf 3211609) (lf 3211609))) (node (node (lf 33538393350181) (lf 12482723894) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192781) (lf 1022413883442593828) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007251) (lf 1153035863346249742) (lf 2007251) (lf 2007251)) (node (lf 3506559) (lf 999917875672842278) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1646727) (lf 14630469639) (lf 972881980096708670) (lf 1646727)) (node (lf 33538930286629) (lf 16107044940) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564384981) (lf 140754334384208) (lf 14564384981) (lf 14564384981)) (node (lf 141304358887647) (lf 936831191234117654) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3691175955) (lf 125353386082400) (lf 3691175955) (lf 3691175955)) (node (lf 17047216302) (lf 139646433230924) (lf 17047216302) (lf 17047216302)) (node (lf 1108012517094375590) (lf 140749836845068) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3375413) (lf 828752495148040224) (lf 3375413) (lf 3375413))) (node (node (lf 88858040197222780681601030) (lf 9371900848231422787630) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893198019) (lf 15233974292) (lf 13893198019) (lf 13893198019)) (node (lf 8523735087) (lf 7969732108252646506510) (lf 8523735087) (lf 8523735087)) (node (lf 3375461) (lf 1153012775078117412) (lf 3375461) (lf 3375461))) (node (node (lf 26941189349391) (lf 16912449590) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107603027) (lf 1022425978204897318) (lf 6107603027) (lf 6107603027)) (node (lf 8389566517) (lf 82470351585300) (lf 8389566517) (lf 8389566517)) (node (lf 837765197128482862) (lf 882802290967740464) (lf 837765197128482862) (lf 837765197128482862))))) (node (node (node (node (lf 1204357) (lf 1026919680013271092) (lf 7674701319752812838968) (lf 1204357)) (node (lf 105015105904783) (lf 1135033558256894006) (lf 105015105904783) (lf 105015105904783)) (node (lf 12544308436063486623812) (lf 1022424879901212728) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2089207) (lf 122056931065876) (lf 2089207) (lf 2089207))) (node (node (lf 1663115) (lf 17046683653) (lf 1153040265150922822) (lf 1663115)) (node (lf 93696104730989123407855654) (lf 119861129461846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2072795) (lf 82464848642060) (lf 2072795) (lf 2072795)) (node (lf 3211529) (lf 7010555464011580047382) (lf 3211529) (lf 3211529))) (node (node (lf 14564139161) (lf 102266124582956) (lf 14564139161) (lf 14564139161)) (node (lf 954873085387358340) (lf 1035945568885276758) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 614443) (lf 17180721164) (lf 614443) (lf 614443)) (node (lf 3178821) (lf 122057602236448) (lf 3178821) (lf 3178821))) (node (node (lf 7046897705) (lf 138550545711156) (lf 7046897705) (lf 7046897705)) (node (lf 114912858300615) (lf 855766399216762902) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312605488510795824) (lf 999900281875922958) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3375473) (lf 999913477492047908) (lf 3375473) (lf 3375473)))) (node (node (node (lf 172037) (lf 9060483126) (lf 972881979022753852) (lf 172037)) (node (lf 11216124826914660876304) (lf 102261024456762) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12618104419007622332438) (lf 17180680252) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 135256306548920) (lf 114354578489364) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 2214731791) (lf 139647037456460) (lf 2214731791) (lf 2214731791)) (node (lf 11585104750433446281258) (lf 16912449632) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 827491) (lf 936831191234035724) (lf 827491) (lf 827491)) (node (lf 3227925) (lf 140747555176470) (lf 3227925) (lf 3227925))) (node (node (lf 1297089471455625232) (lf 8855401020266358947884) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 127007486173379) (lf 124807724097604) (lf 127007486173379) (lf 127007486173379)) (node (lf 9224444023323630321834) (lf 675618011578810382) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3490127) (lf 17180360736) (lf 3490127) (lf 3490127))) (node (node (lf 11611234467) (lf 9371909858729212428340) (lf 11611234467) (lf 11611234467)) (node (lf 8191291231262545068174) (lf 15234203680) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 958547) (lf 7969876223440722624526) (lf 958547) (lf 958547)) (node (lf 3375485) (lf 91266444918822) (lf 3375485) (lf 3375485)))) (node (node (node (lf 335879) (lf 13825515598) (lf 14899019836) (lf 335879)) (node (lf 3959857203) (lf 1135009369001033786) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 1022431477910601798) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436586065690684) (lf 140751447654420) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 5570207763) (lf 1080981567373705302) (lf 5570207763) (lf 5570207763)) (node (lf 4228341807) (lf 1080977167783411788) (lf 4228341807) (lf 4228341807)) (node (lf 1099008066820260004) (lf 140748494503948) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260711) (lf 7969930271034297679894) (lf 3260711) (lf 3260711))) (node (node (lf 125906229436579) (lf 119858445107246) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047094345) (lf 17181728780) (lf 7047094345) (lf 7047094345)) (node (lf 15906676909) (lf 828740400520101902) (lf 15906676909) (lf 15906676909)) (node (lf 3342681) (lf 114356189265952) (lf 3342681) (lf 3342681))) (node (node (lf 59926403915789) (lf 102261024309302) (lf 59926403915789) (lf 59926403915789)) (node (lf 101553310987325458780586000) (lf 1022424878559035428) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 122055320993806) (lf 2023635) (lf 2023635)) (node (lf 810742494416699399) (lf 7674674293757002055728) (lf 810742494416699399) (lf 810742494416699399)))) (node (node (node (lf 1646725) (lf 786439) (lf 999907982081310788) (lf 1646725)) (node (lf 33538661720085) (lf 117661569302606) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564368537) (lf 140754334449752) (lf 14564368537) (lf 14564368537)) (node (lf 140203773386943) (lf 140747554947094) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 963853893275631750) (lf 139647037456480) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5570601027) (lf 1135039055815114828) (lf 5570601027) (lf 5570601027)) (node (lf 62129454243881) (lf 17180360716) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473719) (lf 122056796831776) (lf 3473719) (lf 3473719))) (node (node (lf 127005338427555) (lf 1035926877187260468) (lf 127005338427555) (lf 127005338427555)) (node (lf 14698504331) (lf 124806918242324) (lf 14698504331) (lf 14698504331)) (node (lf 16175194319) (lf 747675607495917582) (lf 16175194319) (lf 16175194319)) (node (lf 3506533) (lf 999895885305741348) (lf 3506533) (lf 3506533))) (node (node (lf 34637904994319) (lf 119852807847990) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430150867) (lf 124805710676006) (lf 14430150867) (lf 14430150867)) (node (lf 2072821) (lf 101158828113940) (lf 2072821) (lf 2072821)) (node (lf 927837189810274350) (lf 891809490222497840) (lf 927837189810274350) (lf 927837189810274350))))) (node (node (node (node (lf 1204359) (lf 1035926879402246196) (lf 882806689014251576) (lf 1204359)) (node (lf 7010555477762724118670) (lf 113262180548666) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14564368595) (lf 124807723647036) (lf 14564368595) (lf 14564368595)) (node (lf 17114783959) (lf 891809487940616212) (lf 17114783959) (lf 17114783959))) (node (node (lf 1171471) (lf 116557292929100) (lf 972891875701358672) (lf 1171471)) (node (lf 1515577) (lf 131955757547606) (lf 1515577) (lf 1515577)) (node (lf 140202699612375) (lf 107756703088652) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326217) (lf 999895884366217238) (lf 3326217) (lf 3326217))) (node (node (lf 1794187) (lf 117659287601196) (lf 1794187) (lf 1794187)) (node (lf 1026937276696404100) (lf 9371972927815693402198) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2056429) (lf 747675606019375118) (lf 2056429) (lf 2056429)) (node (lf 3342661) (lf 855785088431357984) (lf 3342661) (lf 3342661))) (node (node (lf 11879653541) (lf 98962489573428) (lf 11879653541) (lf 11879653541)) (node (lf 131405666967751) (lf 1022431474689376278) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419347153) (lf 972855590743670798) (lf 141303419347153) (lf 141303419347153)) (node (lf 3482023) (lf 7231916401692590342182) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1613957) (lf 138547525812278) (lf 936856480001851452) (lf 1613957)) (node (lf 132503030849705) (lf 8412643141396086767674) (lf 132503030849705) (lf 132503030849705)) (node (lf 122610110881943) (lf 1022435875420307518) (lf 122610110881943) (lf 122610110881943)) (node (lf 1024123) (lf 936853181466918932) (lf 1024123) (lf 1024123))) (node (node (lf 3288473613) (lf 963886877550231636) (lf 3288473613) (lf 3288473613)) (node (lf 12550824107) (lf 138553766936676) (lf 12550824107) (lf 12550824107)) (node (lf 1876195) (lf 96760244731916) (lf 1876195) (lf 1876195)) (node (lf 3277079) (lf 855766399552307222) (lf 3277079) (lf 3277079))) (node (node (lf 12013838499) (lf 9298239971626505338924) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 124805575901196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584194637) (lf 675618013457858574) (lf 7584194637) (lf 7584194637)) (node (lf 3375445) (lf 104460584468512) (lf 3375445) (lf 3375445))) (node (node (lf 12550791339) (lf 1080962874132398132) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092016033906830) (lf 124807857881120) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974899) (lf 7674737325460087685134) (lf 974899) (lf 974899)) (node (lf 3473789) (lf 999903582021468198) (lf 3473789) (lf 3473789)))) (node (node (node (lf 335897) (lf 14227767303) (lf 999906882167013438) (lf 335897)) (node (lf 12148170899) (lf 9372080998813587701818) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 140752723689542) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089087) (lf 14899019796) (lf 2089087) (lf 2089087))) (node (node (lf 14161207443) (lf 119855827910746) (lf 14161207443) (lf 14161207443)) (node (lf 69823216672815) (lf 1080981565829988428) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892455) (lf 882802288551657484) (lf 1892455) (lf 1892455)) (node (lf 3440943) (lf 999917874599100438) (lf 3440943) (lf 3440943))) (node (node (lf 6641602578041397330052) (lf 131953073193006) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564270279) (lf 78071969841166) (lf 14564270279) (lf 14564270279)) (node (lf 7584211047) (lf 972855590743441422) (lf 7584211047) (lf 7584211047)) (node (lf 3473755) (lf 140751984590880) (lf 3473755) (lf 3473755))) (node (node (lf 96768634470564) (lf 13825065014) (lf 96768634470564) (lf 96768634470564)) (node (lf 131955422773448) (lf 140752723410980) (lf 131955422773448) (lf 131955422773448)) (node (lf 2056371) (lf 792716001010696212) (lf 2056371) (lf 2056371)) (node (lf 94566926090284) (lf 855780690384879664) (lf 94566926090284) (lf 94566926090284)))) (node (node (node (lf 1384601) (lf 15301927012) (lf 1153035866970128452) (lf 1384601)) (node (lf 134702591025317) (lf 126457662455886) (lf 134702591025317) (lf 134702591025317)) (node (lf 190223699632210) (lf 675618010907656204) (lf 190223699632210) (lf 190223699632210)) (node (lf 9408965512754617893054) (lf 7231862349700968775702) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1677910037) (lf 1080990363332509798) (lf 1677910037) (lf 1677910037)) (node (lf 13624729795) (lf 8855419053356566134862) (lf 13624729795) (lf 13624729795)) (node (lf 13282128667113555558440) (lf 107759119400972) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3277113) (lf 828753594659684384) (lf 3277113) (lf 3277113))) (node (node (lf 1035923583082487942) (lf 837768493180338228) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535388872717) (lf 124807723646996) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 6789194530728616263694) (lf 16040911023) (lf 16040911023)) (node (lf 3506535) (lf 999900283352317988) (lf 3506535) (lf 3506535))) (node (node (lf 91277957943850287122169870) (lf 1144030862041055286) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698602707) (lf 96763667513392) (lf 14698602707) (lf 14698602707)) (node (lf 16980549861) (lf 114354578259988) (lf 16980549861) (lf 16980549861)) (node (lf 1026916381478387758) (lf 936845486496284720) (lf 1026916381478387758) (lf 1026916381478387758)))))))
set_option maxRecDepth 524288 in
private def p31486 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x68c066863d17c20214885805109da2fac481463d8c7a2f8601e803f18f62f842648c548c7b03342e585d30c66238c31e4beb98f62fec2708c608c7b149c2ed85d3221613b40d180850c9218f4326889d108a22142b3860b17d608f48ec87dd059e06a4163882b21be451a5f5c649113a193442287f305b20ba4415816d17d52f9e8f285db0ba6149c32685cb11c647842d485a709aa18cc26b81a3019a00fc042910b00a213b444a8845110a2f9c16382c50fba05744064be7986a2f9c2708c24a3c3479429391e123c6068c2d451e58ba6149c2e585a706ca18c28f1c8e323ce2afc3268c3923c609148f251e78a66193455f8c3903ca479651482c71249478e43e887f010947862e985cb0c65238e2e985cb0c62045c31948e191c6238404251df8d961a5a18fc03f063d1a6e34d80e90f2a1ae28eec46d225701948958752a3b71a643d7873aa3b314cc293910b010a012c11451d78c92193417546cd8f5e1b328eac0cb0109474e08b8084a3a306a416382b4a39f08f42bc8224a39b42e42f685070ca1472e1ff8301067945d6324858322e947263218259057211fc8e3c70d0e2a1d8a8e2c6490c3a15ec33d51c38c8a0b543ad50db896a436c3ac429d8c2a0a723a4c7b10e9147063b68736a37f045c0d180cd010946f638a870ca3771bdc8dcc79f0ef9451e32282d5228d46de322825905a60ac28dac33b09d51f163e287030cc7190433185bf056146ce87187b688fb0fcc23e51b18c8a12028d7c0cd07d2020c12851ada2c214da8d5c7bb0ed11cbe3e3872ea353075466e51a78c16159c33051a5819202aa14ec0f10539458e3499162a34744ac03251a18d921bf63d786fc8f171e2c3dd87308e031d94380519f87e610d28cec5610cc11e3e3c78518a33715d433c51998aa60dc48c051978af208828cac61f0cf11a3634687b8a3270f142cb51538c860dac2a49152a32306fc29b517fa2fe1d228c7c64d037e0b942c182c10bb219fa8c6c7c70eb1458e321848108fe143c8b146678c82199a8c5c56d0ccd1dae2bb910e8eb7183c33246938c7e1f143e486930d1a1edc3ad918a8d1f1a3c3b5512d80ca44b4153518b890211fc28385b70ca1462606d80faa30f1584877518588be10d2126c3fb07fa00c2124c24d00f6092222cc0f105ba05b4744445388b2175c22951838ade190430782df0cc546062bb8536a2ff1ec43e5517d86e60dbc018517b8c82194437291798c82182c2b3866289cb12e42725177898215f419d862109e1196e2a485ed0cb545d6172867aa2e7066426b5171898213140bd47898d261e2428c516f8a321edc3e387888ec31d8485990eea2db1a3c3b0516b8a92434632091690ca21edc34987590f8a43428b4c36d0ada19042d985b70cc20f9423e51678f761d6a8b2c66107cb0f943ad477b8ef61f2a8b1c5bd0cc1458626184c50061457e1e5906aa2bb1834330515b8f7e1cae3cf872a8b27164c8acc7b90f761e628abd0b50f2d45561b5864122a71f24346875b0f8a1a4c3db86510b6e11f28a8c561229f1904331514d897e17fc2aa84d6a29712fc2ab910e8dcb44dc3e246918d221b9236fc4e30dbe1dee3d8877aa293069c11681fca28f096415851458a12145c2cb81ef0725450e1e582030a2e0e4a8a0c1ad04b20ae289fc3ed086519863208660a27b11f41c2913b8eb21f1c39451398eb244de3e387b68dc31e7c37051358dc21e7c3e6513382f215fc0be5131809e05e42bf90f6a25f0a94032912d8dfe44ae3ca869aa2530be419f428b807a066409d816285030a042e8828aa24f013c0cd820b02f1449635a87b50d8d448e12d82c0a24317642f28450a23f10e421e85e6a23b447478681971e3144760c981951e51446e88d8f5d06ae3d4a88dc35906aa3d5a88cc4c109ce14da88bc13b02c144562fe8284a227066c0cc81e0a22344447a4834f1ead3d0e7a18f4f068e3d227a1c34d06a63d0a1d4c3a905fe0cf2888c35706a63d12887c64d037214da775ceeb1e12061477c4eeb83160644775510d830e06547844449809e1122776c19503223bb2885c04f033a0212884c2e70b060baa883c193054111260be802f0681111622484450bcd44161ae839d07cd440e7b2858f1eb1440670386731c0543fe78b86731e3543f626086490c3a179a87dc2ad21f317f414446cb8f6a1b2a87bc199009e04ec0be47218f661c8287ac63f21e6120415987590b72196634987b70cb143ce31f87030e161a4c34787b70ec211fc24085b70a0e1962878c6470aaa17fc32e50ef8c82183c1708668a1db1e9c3d88706a1d701e423c50e98e5a14643478790a1cf0fb422f8432a1cb16141df50e38f8e1c0a870c64104b2183c15c90dfa18e198a86ed0cd0961436e3e3876687cb1a343e443df87be01f41f250d987860da41c250c3896e17cc2a390c2a1af096c14450d588be12c2869c4bf09a94346320856d06da19842de847ca19f0d8c31850cda16a1d9a865c5ef0a960b2432950c98c82199433385b30a0a194a863c7c90e0b1eec38250c584ae0ac2861c14b09a143061e184b0a17f19043ac875b0d261a343db87c90ca2141433050bd835a11fc2e282b8a17719042b781a70cc614643e487bb0f1542e632183ef08f942de17c835b0bf217ec18d50b58f8e1f12859c68f0f9d42c61b48323071d42be03c807f04a1) (ReplayFast.packedGroup 6 0x1d323a2c76d0e891cb63b6872c8f0f1e7c3c747738f3e1e7206cc7b101b11bc63d886f08e831ec43a0471f8f621dca389c7130e3d1d5e38987568e4f1c4c39347658eca1e1a388c7650e211bb63b286ec8db31d9436c46d18eca1b42344c7b30d111b4e3d986d28b8f1eb42e347918f56171a3c6c7a90b8d1ac63d185c68a331e4c28c46af8f22146234fc78d0a31036635780d88d3b1ac406c40658d3e019234bc69d00c91a5634b80648d171a5403240138d16004a921c30b0a8a17c40f3814909a11c36386871524831f448a7518b8c82462a158c64505610ae632282b88567191415942b78c8a0ada328c63f0ca1195e31f86568903190c240447f8c8611fa241c6430905133625b84cc899f12dc26744d1896e134217fc05105fd485e261921692f701344bd51ed8c9247b28d2c04b2349149e3238526a39701448e551cf836a473a8cdc649233546563249194a26306648985133809e44ca8b9c4bf22e544a60289128a31301348c4523f8ada4572891c64d22450ea602883a8a22f066488b4179809e05e20bdc04f02f505f6027817c8303013c0c0434180a20d0219fc051067d0cf6028833c868701441a1467d8c9219f233dc6490cf519e632486788cff192433f417f809e05fa0b0c03d02c1051e2628146860b130c18240ad809602b2058c04b016113c626084f081ef013407b40fb809a03ea07cc04d01f102be02580ae8153012c05440ab809602aa07ac04d01e9135e25f84d689b712fc26d44ef898213ba276c4c109d913ae26084ea82bf00f40af4167807a059a0b1c03d02c5059601e8164863300fc18c4317807e0c5a18ec03f06390c6e01f831a8583193416050cb8c7e432a26cc4bf09b1137625f84dc8cbb191c32e52278096489a593c63f164d483601e920ca47b153c8f151f58aa647d28b8c04f22e142de01f90b68f171e2c28c523b83a6073c66b46898d12004a91cc0c3018e3c8a91bc0a9012248d60498536a467019407386b50d2d48c65648961045a24aa917c34109860c042f3522d8a5e07140e185e7245710042018030a1673cdc82784af20a93096085803b18491cde016802506f119a6320856d072619a48598736a44f032c1cd922685ff0bfc19f52298b9a17543185227812602aa912c04b009e088a911c5f9097e135c31981a1242544d62b780a321de44d410152218bf218c2593c6430c822c9a90fc61b0aee46d626091b48c7718ec90ec05108a5486e262852f02c6078a597c4b709722cba867c36907860e4a26ac5f9219e135290cc61b0bf611bc31a49738ade159c4b9463b8c36114c22a8301067d18e631c85c90c75485e1af83630609485608a81130c69484e3188633022e0ab2908c5fb0846179a907c5fb07f2179a906c06d0042058a905ce531a620e3472752098bf611d431852078aee0f6c2d346598c7e1962901d0b50edd138e25c856b0c26138a900c5eb035a46ae16c92008f7346ac3dc44e382da138a900c56f0f8b18fc3e246ef8dde09e414f8632a3d717ac2a186538c7e194a3bec4c123d51c0e448863f007e478c293877d23ea480443e88090fb2150c2f58829240a21040d482c70e0647b444c8659228d47b630b91ec8e0709648fa87d9058e06a401f91e310fa17ac2a1863f059e1c0a900c77d23ea224401f91e3007a21f43ec82c902963e227ddc61722e91b6e3cf86da9ecf3e2471e827520291df601e877d0b9a178c7b3828910113dbe1b690b89ecf1df426088830fe2019c03a917100e600f41338829055a05b45f18b7504ea2f3262dc32318b51df601f91e300ce006401e80750a4e3dbc901865f240221f43f88841101212dc2b782d902f220a417491eb0c1e0964441816d1f763d9c26484e30efa1e7c37b8297053e0a02902c03d1f55480e9019201807a20247d5c5fd21ad3dbe01f91e300ce006403a817923d648047b7865f00e6099c03a82ad00ce00640bc803d05d21fc4420882911060b640b68faa9edf3dbc43e4fab9f56385413a8f669edf20a43f8888302da019c03a801902f200f48f787d902963dba900c5272402480e44c861705ce47b232ac63f0ca943160d690c4a40301d4038852723de091c44c8617233615d48f685ad002a006c24482bd0a6e0e641bc51eb8c3247aa8ffc5730b5144de1f9847e8f8b194c89b87c4a3fb47f481d47358f3e1cd28fec4c9206147ee00b801523f3122409347038562196632c8702984b104c61251f784ca179a8f7c03d23dd47d601e823d036a078a876d0ed0b8d1b7e2b5861302da1b7c10051f382962f528f8c18517ed2f9e0328be7013947be0dc81e6a3db15d433d51eb8ae613b28f4c03f23cf10b422e84b091d3125447447598eb21f1c3b384b0a3cb44ec1c051e3897e17e426a51e188de11423bac79f0ee9477e324864d041e0bb28edc2e1139d1a663d7869900c947661ec91db00c9437e03291df029931863b987b10f793156105817a8f4b1eec3d285c6986b30d448b82c5121d30d616382c912f91a6e34d8064984b309407487b58e9e1ad63da86b4984b0d442364beb80ca02645f3c5db0d2d1d463a887af17c31b2409b497b822a03d2471c25704b225ea37ac7b10de91e9e2f986ab8f621e9c2e346a18f5e1d4231ec7b30d55172e2e58a2e8bb71ed435045cb85aa27ba293cbe723ca176c2e985270b9616a42d3863311c6)) (q (ReplayFast.packedGroup 6 0x45d6300865c8d8b2b5c4f68ac915be28b4169825925e20b144ca86430ebe1d743b1916d231a1cac37a87490d8a46f43e087670ee20ae44af81a50a12145c2c1917509462a7c97c80f1053a04c40b49329013e19cc1145175950211ec2538ab522ea0fdc3038a6f07860e0418391e6a2eb11ec24d4adfa65a45d49938a8109462b7a993cf6f269145d699686810eba1d2499689ed22ea128c24c92f8a2eb1d7c39a847b094e187c8ba9326a65b197c23d932d15914d2e1e18a6ea6931264548534785ae47229a2c2d7035a1d8c8de82b8a68706d40f25341836a089299fc1b50a6d4cf605e809ca6770fbc23f53398b060b9433f53378616134299ac15d05114cb65659335265926a64d183c313512b5e56f848109462b5a99ac6730cd6193424d85fb14de4cd454f92590bde17ac4ca8abd04b6448c25f92110a46434a99aca6f0bf62234444864d266a496c2f78995245b096c9169122a66b29bc999c36b25d94cbe0cf824ea65b27b49968a9f01e218549978a6f249a1d7430b85fb0e92467c998c45d0c614cbe54892f90f621d1a996c4a30c3e2a048ba836d14de4c9c39891670d1a120c995c5b724b54ca654f8a6f01e218548cf845d0c2e17ec31a925b053e16e414c5327956a2a0453792ff12bd4be655a8a9125f22a7a3d9c25905a61eca992c36b23614c8e8be85368a331a4428c53218dd21bf4153531f8ca21b94332531d8c42179a961c57d25854c6e30290d2a58b17e496253198a26120a98bc6170cf94c562a58650a627159c98787cb21dd4c462b690ee8f671d8c8b691bd0f9e0ae428890ee8ec31ecc23f85110ec146ee0ae84d6852f46ec14b530f8972184c3554a5d85a62972986c6930cc94c2e303842c95bf120423f836b07e62b7a56bc36d06d62b5a984c2b90a2e46c2983c22b03ff028c2b881fea60b1c3c35b80e6a6071ac43db530184b20a727e1c16d1f854bfe0518571219d4bf63a68434a30b03c430a83ed23094bee29a81e4a5f303c430a845f233d4bde0788615233d4bd61b680a30ae20e4a979c25905654bc687982b2a5df045407c51ad833a05fa092c12502460af48d652eda2721202975c60705094ba603c83e8a5cf096c14252e59dbe04a46e852d78ada462c1e192d7219d4b8e35a8694a5c305742ab84dca5bf17b492d913921714b762c28536a5b70fb420b52d983720b0296bc12d09694b5612d85e6a5a745b43e78664a5a31f243468650a59f150c2f58650a59b024405852cb8372448a964c1c3038a0932963c15303c14ad61f792b4a58b18648b952c386760ed2960c2fd062d4afe30e857b0cf142fe85f84830a0e143c32886e50cc14af62fa86aaa56b17b43d890bf09061f2495a517fa2fe10d295dc6512573141433052b7a16a120c95ac50f0cc14ace19084eaa55745b423f517389d613bc28d857f22e64aac0bc52b18dca194a957c13f02bd4ab62ad8536a55704ec26b52a984ae4a9e16292a0a54b0be419e52a3a4b60f0c927d24f0f814a8632991b305654a7e2a2845f0be20fb43a1c30b082e0e0439587428e9b1d343c8529d8af618741af84ea9ea33d647a8838d1ac94a6e3e08650a53318c42fe82aca52f17b492d529588be4272949c30d0e260192948cf5f1ea210c473b528f8d1a1d1a946c64105b6095c8a7928b8f4a1f22944d16d0f2149ae2aa926aa4e70c2c9395287811e02a2942c0db2507044c07a528183460ab2830d16709053b3e767812f20c149fe1128227037a05f293ec6ed0d2d49ee0df82c0a4f349bc240506f9eba3b84095906ea4ef023c05852758d2e1bb411a51cd8a8a4732939d237217149c63e49167217149be89c86528f63459c34687b0a4db0c2c22f83ed0be2105a935c5ff21a549a604791a4a4cf023c05552658b06498e30b8678a4c3160c8ca525f8786423292ec4170e8a1dda92dc5490ca11ea61e187a8a4b315249269257a272194292ac0cb015d494e39a875ea4a316048ca524f8d1e12c2926c3f324970dac24152499aca04ac6a752478bee18ca922c36d090548de20b87410eb9486e06d80f4a41f0dac24042378d2e1bb411b51d18a9245ea8e6c30b099547260d682b8a2ab185c8a4c5810cf1451639991418e9210ca89ec0c9015d0ede29483b6a26f0be41a05135a2da120a870c6890d1543161779074a1730dac85c46ef8be61bba5f3c03517cd42f62b89144a163190c89e4c5585ae42f23e3c04b246d1eee25f921a8f670b4c8e447b18c7e47323d7c2dd2269135625f84d48dbf12e436f47ad8a7a45523d5c2d521c11ea62b490b08f47192c907479f8c8a43123cec04f18a91e5632091368f2719148e8447d8c8611f23c7c11305591e162b291488ee30b448a0475b8c821d6a15ac6450569132e25b84ca81cf00dc073414f8072053a0a6c03902990c3601d830c861f00ec1874099806a026204dc0350135027601a809c81e7011407940eb806e03aa052c043014905c6023817082df011c0b740ed806e03b2188c03b062105ce023817281d300dc074432780920c9a194c04906510c9602483248657012419546658c8219923b6c7bb0ee11ac63e386b08e371e5438d46d78f2a1b5a367c7950d9d1a963ca86a48e7b1e543c246eb8f2a1baa391c7950e791c663ca872280271ebc00947158f5e1c6235bc7af0d6d1a7638a869c8d8b1c54362474d8eda) (ReplayFast.packedGroup 6 0x516e2ea85e10982130c22b8455073a0cfaa2cc5170905515e5de8413178551561f9847e863712fc261842506351eee038807b019a1eeaa29c7650d2d514626084c308760d02a27c1f30dd951362ed809898eb31d463684af1791512e1b08318a8932f442648c16a88f49f41184c5b822e02140d18c5aa88b0a2c1104c5b8342078a45cc5d50a4a14b42f084c1009a012c02888f108b60efc4698c5b1171510e0d08162a883062c9e653df97662eb413a8b6ea37708f42d4512b8ec646f41594b6d819a0f9a5b5c11f023600c2462c6052375111e02284471a9d13a68958466888f2db45b58049008e371c6be844709d22314318863308824f7aa1fc14304c950f6145942f0893155c8694447808e35f40248dc716da2daca1e817d0056050c4628447089203da462c5fb118950f60248dc7010601fca1e8dd508820d0401680f6a87b011c6be819d08ba18e2a1ac2f9063523160248dc7118a112c6ec4d9b8e361d4a462d435008e35f46ed8d9b1baa50f4040808301ee00ac462817ca87b366c6ea8ddb01f650d40248dc7005a0d04462cd350092371c0238d7d09ce17242fe90b70bf250ac6de8d75082613244624d9b8092371c0238d7d1bb650d42fe90b70c5a17e469a8dbd1b360a2c6ba827509922062a1ac0471afa01246e38b6d16d650d408a844106be03dc01680df09d20d02a1dc0df01e950e61b883ba888f111c22785e6a86b01246e39435089e18c2a1ac0471afa01246e3943509d22dac5b6943781be03eaa1ac047286a35f2224c08100fe1122a1ad435022618e2a1ac0f7005618e4a19c19d02f950c62748630a85f04ec0af542d83f23e724a1c5ef0bd6250aa15c28b09d950a613081c30581509e1e783cb12c933d667a8f8703a23f82a12c6250c56179aa11c5a30b3a14da265c30b09955086307914ea83f06840b3541d8ae6169aa0dc55122e94ca61fb93288b6318341f990be8b5f16c428d85aea833194489c9244a82f1d6492254158aba19eaa09c36d0a7a4bb43285411893e19faa07c11301f150363df87730b21502e03c80f488a30ffc2285409867618842284be18d322f82a03c55703c950161b4838ea80742d48d353a5836e06ec9d25401817e08c404c85db0dcd4ffe8a7851105614ff63ba875e8997132c1c087778e5a1dda9fdc5d70c614fe68b687c10cad10d62dc85b30b6e17a437a8749053210d414f845d0c694fde2b0853f079e16429fac1a905614fce1ba8318a7e31db43cc53ef8ac21eb433053ed84be0a129f5c1e903ca054c0dd8030a7d313cc26553e78bae18da9f2d0b50cc14f8e2f782c50ca5455e8ab8660a377155c8dd522d8c9a48b29f0c5ed0ca14f561ef83e901960efa075c06100c60a8c9ea80eaa7bf044c316862727bb03dc06fc0df01ba179a2bfc1bd02ee15fc11053d1a7a21a2a9d7c115275d4f6e12e82aca7b3039c9ebc2a127ab1c0435d53d3817a00d408380ed0d721a948d1800101354f46369816f03d602a29e7c03501821a2a9e6c0bd006a0114069869a8d83018c02f805b0ea2119a1dec7270d810ede1db83bca79701240228ed0a79315ec33f46ed8d2e1bb411953c7895e42aa9e2c30d0d531c4c354529986ca020c0409298a78703341f4535f80fe4d7a9e0c58f2159164e29e8592a1c30d3434c41fd819a0f9c0d7c083049d06ae1ab858f03fa08040d581af017643829dfc5210a6a07829dec18f0072011408191a2a77746e43c653b9810e02929dbc0e10bcd4ed606980e8a76704fc0b146d1833205e2353c06100ba018c0a686d10d761a9c9d8c0e7001202629d5c06100ba002c00793aaa75f110407b53ad8d4602629d5c09926c203a29d4c39d08960cf29d3c6b501d14e9612f8030a747022405253a1a16a438c331539f8b76170c9ced14f2737431c1585399833e058a2c9c5930ca14e5e303828505124e560d08160a3b30d5425780c523b14e4e61a899712560b0c517539187fe11529c7c66d05d14e36303824d08594e2e63084ca8b7f16fc1585389817202dc78a5387818a02ec6aa538586aa0d3c7f65383806e00ec01c8e0aa7030864177537f86aa31a29bec6970eca140a9bdd22b08a944de1ad9136a6f304e40a65377970a09dc5ee5375841e032412353738c1e4c7a06cc48901b14dc633390cda19a12d29b7c54914dd2b7e1f68adea6db08ac0f2536b8ade453a9b4c49715554d9e12a930ea6cb06fc89153638322468a06cc0d915554cde2a29336a6c31a9435c535f80f2093a9aec36b070d4d6e2fb8630a6b3183433253578a92195a9aac5bd26a7143c24153518f9e1f0433386650a0a4d362d98650a65b2f242f34a4181e20a6251dca41078628ea993c2db14590366996934d22da1f3c06c932715954d369a69348a69f156432e534da17229ba996cac901b22b2c5379153264d4ca630385e695af1d8c8b691bd0f9e2b5a993d1e713d946d62be862123694be60a585f30999479e170875a95bf09543554ad785b6199c33285110b7e0ae21f8c2e307e11b16162879e87e315bc33340e58bda195206ccad70d8a27b456f8a2d04b20b4c3af875d0ec61cac39a8749237a0ae415985090a22145c0d981a90362036424c8a8109464be206cc64f145a0964443888b156a29bc1e190d9219e0e041c780b501321a8c353871109320bd400982cd152203bc07283f101b1))) (q (q (ReplayFast.packedGroup 6 0x4b1aaa1d40f050955062a185eb099904961b88124a5db0dac97692cea36f0c04a9951b382a6051a28cc653236646da0ffc36d0a3207faa9fc579036a08f42a9822105160782a94c7b70a2254a2a9ec1b50aa614daa9dc6e507e11dae2a983710ed549e61b592788edb14ec279876d2a714ac6958914e852f184c0b682972a711b169f191b30d8954e627984e2a7eb095c16193f4824b193409255318a6254c2968c53d25a14e9e08593a6969701b45a5442188424fea9ecc10927b1476608791d8a6271904989522f80a248ba858c36b216131563228c548e1b183c3864d9b8696366a354c34f0d514b6e2f692daa97b1934a5e5495820252529e6c10127994e7e285939ea4e717c4939553584b254d2a99c57b2a6550862b09420a94f0d4ca5354af86b652baa41c185290554de08380e8a9630684a585379830a4de23ddc51d0f7530fe28e8c3ea7530d749d453a3816a4e8a9c4c0bb27114e1e06393868f3b066c3ce47718c8a1dc2223c043088d50d61ad943486370d8c18d53c98c3a4f22970c60525c14a961ad92a48a4f147c2935131827644c2894c35b2251445e01e91168e1b0b543869146aa6b06a416a82b0aa671874275553181c6025c093552f8252365a968d2d12841540612f950088cf042c233552d847a4d0aa95d1bd0f861952a7dc61729f554a687182b0aa4f533c275539d8a0a14249ce51d38346474aa92c19f02bd366e08282f508620c3c6cd8468aa47180c26d552186ba0e741a146a981820dfc18886a90139547e2c29286aa3b1884277551b808a041434c531b82be4c6c0b055198bf2135aa8bc08300fa1614a8ac577049d48d60e0821b2469544e06583a524cd54462bb85ab0a420eeaa87c585077154362a985aaaa1700ec38a8699000e0c32a84c0c9250d4eae9d586a6aa0f085c29b55058c36116aa81c097012a14daa80c25d00611b4609d86d0a9ff032c1f054fd8a920dac1c054fb8d06466a96ac64d25a953e688794f7823a04648b054f5a93653ce06487c6a9e30da41c04227a2b2165a10fc2270a56087aa77c4b90abe1e22a76c7d10ccd53ae8b090b705f2179c1308030a9d31efc3ba84d0a7d314ec9f44dd19ba242741c69092a9cf15cc27553b581fe4ed2a72d1a30ea611aaa71c317299e0bec1da53b7867a52b41a040e381c64edaa70c089016a026aa6fc3532345537601d834f2345536e1af8084a9b31c9c03254d78b0e0f7aa6ac6290c46037a0f4c6bb0e020a9a0efc1df0a4607a29c6c025003e005c015938c877b03cc1de8328a74f11a49d3874ea9a704dc9d886c6a9a3057c2248162a99f0be41ad8316a99b0d8c23c54cb81820dfc04d54c98c3e128ca50432586920c92a63c19d055953162a785a8a98704549ee51ed8d0647b2a60c35f067952fe3638136a1c3012487054b5817e52d2a5ec5fd04b6447aa5dc017003e0212a5cc13f04c952de00a801d010909fe13f827d0bcd4ec62ed93b0a96b04240c981d304e20a949ec86fb00125132a59c2fb063152c613e8162a95f0be489b833d295b15f427654ab887e4bbaa17c199285d1a6e01b869aa95300dc08583550d35529e17a84e1064d52961fb845aa9470d941f454a18b0219fa928c4a324a1527e17e831ca93b43c424d43ab87560ec429b549b8412084c29b549980f202041f046d98d2e1c0415041718db205c23dac039020a01141ac936288cf03a43da8466a92f036c4bd5495831e0a4415050eb80fa43aa0a7c1850272053aa44c3f708de51062fd842ca82f0d6c1d792a4a3b700ec1a891a28edb13343b68778969f2d3c2578b5098b72ac42798ab2988b023c8b04c3f8a5e522245ccc5b0ab2173432e86810d0a14bca3f84bf0986125c24c831d291a079c45c939897d30fbca0b4b4b809601a4114824e9173178c26085cd050a18bc15590f7243622e45f49161023a2d2a5f4c11916970bac5a58b9996fa28c416989f096fb0b6c8ed4b4b8e1e2df46228b4b187630fc5f48b9906a6104ca205493944e524616a89e691731754292852d0bc201bc025805100d20fa41dc8457094a319c45c548fa8f62f4460a827716ed523629781e4a91702dc5b3548983ce4e640f254878b1e2f0262dc5590b9a1974342849918b5515e2ea85cd0c6d316e62d86a30d6e12fc261831d0a5e178c2e68b6f03ce07949cc8267050a18bc5e19457021603b262dc4bf09860c745de852f0bc613042e681c716de079c0f28b3d273252141338285178243dc3178c5b07be2ebc5e38bc328ae3d0c5df838b021603b417a84e10d661c84193548586fe030404e547984e2042407354778ee61d7a8f8d47718a20d3c6344bdda8f247c45ee548384ee4de2387c10f020e2e0a166c70f0599520635d8711059951fe01e81e6a8fb1bfc1535399897e13149cc547ba8f62dec1378b72a8f709c413a8bd4985330a42578c2ca8f306440c58bcca8ef0d5c1a98c4aa1bf04e486f54758d6e1c3aa37d46f0d2951ce05e80c5169d51c634c86950d464ec635a93b0a8df1ad4076546d806e00ec5bf546b819251a6107824ea8bb31a42578c7298b7014429784c109860d741a081e703ca00f40d080cd18b65174042544f8b1e513aa28c35f28a131c65e28c6798ce12bc6385467970612bc5c05465816a468aa31c98913220c2c4c25461897e1314a21545f809201145ce545d8226) (ReplayFast.packedGroup 6 0x5a2617792d8ad0f2b1c8da8aa2acfb181c97352dd837e4b72aa0d54118c24b3a9d2d2e12cfa4cd418993a4ad0b034c34d568386d61e1ab40d14d285e13b2b3fc2c5133146463269190ab1b192cac6531d8c964c7299bc5f1266d139630584e4a67f191c99f51cd8be24732578c53d15e14be62a392f8a96304fca5841ab8aca06aa9e8c04727a153ae02894eaacfb155c0ae81e6acf7041c34d566b8a8a59aab3ccf6f14c159de1b283e08a33152c28c56758cf2442433e56738da25572b38d16708f959be16982b8acdb0fbc1f68b12ab7f1554adf566b861653c2b34c7bf0e5653c2874c36921d153c61e194f0accf1da425856658ac60f2c2c856638abe1642a1dc3690f154486324861f0bce116c8908115287559861e58a78acbf0f3c533565d860e49aab2dc995128208b448750ed85a643b2b2cc591070a595e0ca9400acab06b415851938a7e464ab29c23d2a1959469678aa6ac9f12544c6564d85f20c62a2cc70522ce5162b25c603089146ee2a98579237559262bb83b8ac8f0f2c2cb5645879e14fc2cb56438ac21642b20c1d328012bde1e58af6a80b0f0ca0253238aee4c8aad3c5492b4d58fe25b85452c7b19142b781ad0f0d58ee32281a90a821e1ab0cc2590c8a0fbcb0c50bb86d642eab17c3cb079e2b4a4cdc3cf133558ae323962aa4e349c48a745c78b8e58ba3d9c7b3090158e68a791790ada2c12b1bc1b50af208f41105635a37a1f44385916d07e64d4c8a756338a6a088ab18c3cb09611c360d4870cac5f15b48a7514784b20b549ce8653228e4ac2386c5610e1958b60ed81dd0a6d4eee25c93bb09c50cce3108573066613aa3a2c4b706161d12a03c1b9280d55860dc82468c0b153c3029560a5634e7495851478f6e14448719146ac57161499f531d89824c72b14c62122e5589e1f686aaa1db096432190ecac4b037407d56238aa616a232cc659056143963258371093a563410b81bd21ca0cd45b54519858e1462abdc57b0c3a55ea13cc6f104f1588698c961f8a7a1942981c4b726064b3ab0ec335060945ce86994cf22e54c761ff931caa9706a43864b0f87de0fb458752b386d24acc1c753198f7a1edc355918d26311d2eaa5874a86770ffc24e833aab33127cacc5459a8b20ae2b0dcab905c2279aab8c64503520da4ab85619a3861f2c355850b273d0cee310833b2812585ea4b845aac2b0b4c12c864507de43b6b0a84830a2e144c87682b8ac2b0b4c12c958083af07340eb87868c03180491656138a8e1aba9cfc6430cc21f2c9cf87c8ac230b6c9fa560f8196528ab06c6ab0eba120ab05c497154958262b883690f1156961b695a4ac0f19ec33e96058b02129a8a0d1410f95580e1f795dcac0314ac0f255ff8a9e434aafec55303c557ee2a981e489cb159c27251ab858e06a42a591aaabf3495c7b755f78a96495a3cfc2c50f3d57d689c933aabe714ec3c349a785ae1b124cfc9a7133d57c609f85e6937f14d41ba837728fe00c24d3c9bf078a269aaf7c61f0bcd57b6ae991092b9914660d48518aac356fcab055eb86c20ed2af4c03d051150462c19410abcf1284a5054118c3e5042af2cf111d2e04a46c155e38ade4ac2af0c5d90cfd577e346925aaa4f15cca935165a2ca42e2a93d52721a5577656b847eabb745b485c552b82da13929cfc6ab25a7459c98c45158c8214523cad2d30f29171e1f292448a2b14542e386ab237a1f2c9ff45158a2a4e7a3cfd52b0f3d46462bc9190abb3415482184131c7954f62bc953cabaf11542298401067d575632485832321574e30f849f0cf906be03e81aeaba337540948ee2ab9f12848a455cd893e4652ae5d1c72675572612d95c2ab8f0d8418f55c5aab613aaae1c2e524f54cfe2ac88b9267d57061b1831ea1d343a4a7854778a7e51dc85c55bf807e00f426e55bd897e56f2ab0d56109ad56f696a84d7023a055c915527387de49caa3bd477232556ee3a084168ad312e42b4836d0f0d56e62bc82eeab6b0304a384309861256d2adbd5010bcd56d61e68380ab6717b431f83ed2b0956c63b284feab5f0a7c31b55ad8bf218da9f3c5cf27cd290630a8a40ab57186427555a98ba2176431b55a786d21e1aad2c5710f0d568e027805109e15686041817aab3f1524acec36b0709566e09d817aab33187c22844d98aae1362acbc0370076106aac2c4b92b0947de016802f23ed56561e294f0ab270c2c2f884b706d614fc3ba872b0f0e47342c483808e8b105c3a28790ab230ffc2f3558f8a2e0ad2ac4c5632b1156362c283710a6d562e2c283b4ab130f142c85587a7e21642ac2c6110d5546ce12e91b2ab0715ec30e84ecab0319143ae87630d5646f428a82b8aaff0d8c18b51b3836e46caabec03d03bd55ee0b484ec95e314fc29d8af0aaf300b4093557781c6049a99ac605266955d629085aaaae70da41c355718a9a1e1aab7c1a3048d55b617d8378aad73ad40948da0aa5f3c9ca978eaca327158c8c955699fb2362c94181291d3d490e3ba9242aacf1ac43b7556585f60c72ab1c61909d955860ab8030aabf0bec18b555da99e136aaadc051067200c2aacc221043e16149335557822a03daaaac0cd04a1554e890897b08b55546041815f09ad553e114954d81920942aa5d1b909c941868ae83f320c21f22aa4c7890f2d551e2a985acaa8b1b8437b52c7836e)) (q (ReplayFast.packedGroup 6 0x2dce5d784e1178d16a62d484bf09865cd42d484bf09860c645b985e3010243ea5edcbf918f12dce0d084c5097e058445c81490b520c1cb8f8acd161b150c2f594e9259d2b6e1a98359189927fe26084c5286525be21894e4920b0cfc62445a98baa17342d486310b525c742f085e3097e1734216890505122a546168ac112de2f5c5bf8277133125be2648bdb08262dca482c5e10b52173421697192e3a12fc26084c521ee51840d0826702c224142d2823d23e2317c58689ff12de2b6c0b6974117e5317e62f95b5291a2dfaadac1c728da52345f68c4d1896011c0c5810b2b695236ba1971e98bf2d345a884131675241628e84c5097e0684a4681608b535c64292851d0c5e16a41b285a68b53045cb8e97190a4a147426084c50986173431785a70b5219740d180cd02fa52eca5b87030062536c4828bf997f2138462f571d98f218bc6398c510bc21734b938b84ae33131425f97190342058445c971d0d0e31e2b8ed71d15955c66565971d18a25c64ba2862f18e630cc2f185cd05124ddc5c28413135d55560d19554ae8b12643434bdf98f2314c2648bdeae870c2c5395719897e31e4629971917bd30b66168c1f08262deaba0cbed06fe2d02b9fc11329764a0ab9eca3105a227c25ecc4bf098a5c5a59fcbd9167e0dfc5eb573b89322a52b9ccacd2e6f59fc518573581060c62b99cb3d176207445d654f983ca05825e8c99911321494296851d2cfe0b2451894f912592d165fe8bd103a22d12b98c30708595cbe297851d03c95cb626084c308820d025e6cbcd09922fb2b95c48909555ca60e884d0a3e70b248f95727882610b454a4c2998522eda8d0c0c323415c960a5892cae472f7c60681d116ad5c862608ac6ada70a8cb699378ae3b12fc260971d15815c7e25f8ac0ae3b13cc563571b8b1e3032b8cc4c915815c5e0cf8160a90f2f1ca438bb0988b036c622571586ca0f9ab89c5230a5616a2916c5fd2bd248b28eac36b06da29823bdc36523a913968d3877b09c95c464ab822d12415c3e316911eae1b11bc318570ba14a426c1c68dd8ae13187c1ff9552adfb0dc4b7e57078786599eb339705a2ce1a34995d32b24955c0e2bd861d2b455c062bb85210732169aac7c35f06ca0ed2aa9c04d00a2116aaa2c5d92aa5217642e88610109536e02894da8e8b17c43a24203853a55141014201ab1e43d20fdc2010a2207eab7fd4030f6d4c061699300adfb16041df563587e658d4a2c82b90f9214448a756fb86ba0d02b13c5f52c4d5be612b85ef0cb15bde306914eadeb16e432955b78bfa192c29683772b6d14561f6860d0a2912462eb84910cf14af61f792bcabe712dcaf956f38192093a8b7c4b70a8645bc8f556df8f6e195a1c4c1ad2dbd0e0e1c4850707054e6e94b8c61266d1f163e296f30b724e6ab79d14f0b661f12b78c2c72a69508616a9420a7ff183c9ff5613896e19140d49612850717f43688179033a0a0ab6ecd9d1e5a04a475856db9d6e04a46d15591a31a42d4240847f0a1e16f48a755298c965642958d39d256254a432956738c3a15eca99967309d9015635b801300aa039ab6bc4b72dad444e889817ea1bf011c86f47098c8a1c229a3c2b70b8a11fa384c36d2dba1c243af96f1268d50ee1b896daa19f12dc2a2943b219d5bc62e28482addf0b1c496552d8aa654b2b76c51b07694e2e2a1938b259d5b9eb7391ccadd71ef494b56e98b4e16a406683e0adcb0b64b7256e798c24a5ab72c2df139d5aee2bb83b4a56f463495b43e59ede0f94b5d53e58f6e15bc9f256e3866a0ed28d0c10d026e468415056e1a2a6479a2dfc2db0b7d5b7e16b82b4a28f0b1c8a341cd8a2e07322dfc6670cca14442df50e9861643a2b6ec1ad2b495606ac08482adb70cd418295c12b315b5e18585452dad105e1f68416adb31f341f851fda3fa3e0a20bc45f082d198e320856d06d21e1c38487cd0cc55b5e1e190e8adab0dac1f785450616190425b93fd217249cc3af875d0eea1cac3c38741239a0e1c1c08567083606441ab80c102161402b69c6cf0dfd1d2e3a58436a2b714ec185915b252d479629d830b06d642e41e791e4ac33183cb0c56d18c1a4ad22e3c60f0b8d5b3e2b08666a5fb0fb422f92fcad9b0f2c9f096cb8f72435297ec64504b203c430a92fca2b7456caca56c989e6598ab63c3ef0a865062b62c60f228d31568c690e318a95b0e29e93e0ad831ee432a56bf8092011c27255f5abea4f82b5ec6e501c95aee2b68660ad430db4b5056b98bf618d2a29c5f928a507360e68386ad6f0f0c1b4929ea8a715d430b84d48a03514c28056b5879e4372b59c3df1eb14ff685c93fd266d5ac62c083b4ad5f0ed4b56c35f06815aae30d8636abbf1da42f795dea4af15242de85b324ae492a9a8d15326a219948b685bd2495504e2f7941289ab153ca62922109aa169c8dfd1bf0c6555dea819576ad534d849da529b8d26458c986866722da16cc282929aad4f036cb52c08f024d5a8e6ec81291dcd5a862b69060ad3f1584830569da1d659dab4dc60d23395a661b093d4ad2f09542fa87a4ad2b183c8b2569387ee11bc22a56918b6e1942a8ac6170cfd0e5639a8394a1bf061486f54f3819253cca8a80aead1f03e407a861b01bd5a361b1803f009603248e9568b8c8649341f992888c0f181c1444279a1960b240a582790f79) (q (ReplayFast.packedGroup 6 0x102c18e46d78636515a36ac0ff2d090c9e6168bc081ab002c06a84bf09860c7206ac00b078214b41908525013e0ee425f84c1098a130c18c808301aa0c9c58140d5897e130c00583c10a5a0c84292809f07720c640418b6f0932102c18d8bc717862ccc05d80430982131406a8b05064f05f45b940d5821600dc1a485eb259e2c343de81912952019400880d701aa1c9c193958506491b2e163865289eb0fb420d437b8ce612aa142cc792e3631b20fac5eb2715002e0058b7e82e716949e1416f82060a4ca3d82a50dae1bfa0a6c4c109865bea005c00b02e6305c0c9818f18060a845eb400b969a05345cd80d3008a002c6258173182e042401b8b370a4a12fc28e84c5018205bc073826704ea09c45eb82a1051605946018bed18a247c42d581c711720a4c2c78be7142a1bb450c837b03ea07b48b7416f808a05cc60b8109006e523435c414d8016312c0b98c17021200dc0b784f50d7251b436a8b6100861a54365828517ae09d4073800f029a2d340ea8c1e850b002c625946d02de05cc36a8b610bc6173414281730542300c0218c17021200dc25f84c5051605945f68c51038e513a36ac04d0daa2f5c01e8c448dab13d435c86d51806002c625946d02de05cc60b8109006e09d40738003001e1a543658b4d03a2053236ac04d02e6305c08482a117ae09d407380d129ca311227ac00b0daa13d2369c19b0d4f08348b844f5806e002c625816f02e6305c08491a3008e2fb40b98c17097e13d41458bd704ea202a27ac5e30982173487b828682df0d141aa83490da63132005cbbd001602dc27a400b82e6305c0b7800b04e2307a0b7c19718a1002e0b98c1702122b6c61d80370982131426186fd0d461ba43dd8bd700161e745f6816f03d654245b08129189e2e6ca5593a9189a31241a58c5321be16940e38248801705cc2f185cd050e2f5c60b810918062e745a6803703a202649d887d700161a9c34a4b9d8a5e14740f147bb82e612fc26282a118062e740b2828b038e1eec5f6823103d607cc9438b60973b05cc5ce46fd82e6305c37e8109054d2b6e09684f5989e544c5b0417382e62ef4083803718a2300c0ca80c3184614bc25f851d09822d340f2939509ea249a482c089013105ce5a68adb02e6176c48294bb16c202248ec8098a97752ec0b986b50096023c5de810701ce034406991611736539603980f4a977099ca308bd704ee307a8ecc1c70346033412885a518a5308e02389ff17d92b6e6118c0313fe2fb401b80470daa061c5de8107189652ec0f98b6103d62b6c93b838b23b231343178c52a977312c56d91f124e94e5625f84c5038e07449ca8bd698472ef46118b61025a30ecada92851735308e4ff8bed02e61b2c36a94bb17ae2d346118c1ea977012c0d18173097e131401e946102c2099c0e38b4d276203fc6228b9a98470754a41417393fe05ca36ad46d189505ce5f68173173603fcb8f8037008e1b5434a8b4d120b02f45de46d58982130c1a291f118a20d34624833f073a313a0b9c6ad022605cc61d8c232976300c4828b4d0daa2d8410780a9004a03d236ac6ad184652ec60194e5068a044c5f68047006e02d407c8471189a042c36a54e5920a068cb9f49058982130c03e80c9019a2d846258b4d27460e2c1c68904a9775c845f68187008e00dc5de810729ca1a52611c11317da011c01b81eb1846300c0c381f316c203d401280a90166032c5de810723e21a52611c1eb02e630ec61194bb0ce6314aa5dc1a317da00dc2ea85250cf253eca72862f049e314462680b3021653a2611c1eb05dd05ce0898bed059e05cc0f58c2303e22d8460180c9297616a40d181eb059e55bc15692cb2dc952ee0d191ed049d2b6e2c78c5082e7314c5f681731806061c023803718a22b6ca5d86952e43030c5de54bb821618bc6264173859e2fb402380370baa149429781a302e616a433d867f29ca3144317818b0d0631340858695016651b41278c4b2a2608a20b9c17318a51b56b8f869482e7068c167811317da011c36a80370982539462882ad0c5e062c626810b0d2a02cca368c4b0b4a5554a5d92cb189213840b982d5145552ee1ae94bb01e95c7e0c58c50ab6b56d45b0971d81925c661079286ab6b04a45de54e9808e062c34a546d818a2ef20b7c29f054205bc1498b9b29ca2ef414f82a102de0a3c61d8b7f17ae09d42f185cd050e0424a368189008e25041078b61016e44b2a72cc5115b70d1456d834d0da75cb462442a18bc61734142939882df2dfc084818917ae04e413a816f0da61be4150523381a648caa46d1f1234551ee0c4829302dd308e26084c503d607e40c08bec982b2a9c0a5892089eb249427984f5046d2f96025804f045116a62d489f097a31304262819b02f920960768049069a4b8a32cc1a90cb116a6b9088250b512e564cc9725158116a62d485e30b9a0a144cc85a909822e545f290f7291d2ea60449400972b16a460a8293172a099c2d48c150baa12fc26285cd28f6058c619808309c2308cb968636904b16a425f8ba917a24834a47882497a32ea45e888b91132266449682c329ee28c25e8cbd115992ea62d48b9d8bc617341424b8f971e2ea42708b9ca6ff020404182ac97f32fe462b4b7396e62efa634c35b0631317e62f835906ae318a62fd37f18e530b625f84c328952fe663484e117e5) (ReplayFast.packedGroup 6 0x126441e48af90661f24967849911d200fca4488d922ce49344574ba18bd6496a418c8a710621edc85a8833a3ce2422418c03f29121edc8c68831105a493424a8832973f0dac8304813892a204a5cec5bd23392e6e1e7940c971b0f3c8534b83807a00fc301854f09b91e9e25b87a68e9b0fcc3a692f696e7074c7bb490992122dcc44c4b7fa1b649325bac53d0cad2dce00b8015007e12545b981272b9221b442788090bde522492c886496e712644484b61a362145c9a34b558a9249e25a9c5e508592d460c88b4186a64f32484c899114e2d044848121108124265a082af16a221d48fd82af00e601dc4848073002e03d43418071007a00fc58286292946136c01f8889109e21f41e7830b20f92d4615780730b062d0403b95cd121311e44844b4196823eec8fd9264969b44ac23f4b418d062224340886d11222cee29e95f48eb3117c3ac4b398a7a5b3221ac4350eb92426039801701ee21044148865121221d259bc3cf1f1d2cce2a5863f06d6567c0e594ee960b187c9c8490981e200fc22f8ba11bd63b1c20a92fc91f30c8c89f48ab8bfe21f2453c07700e601d4038885c8cb3152c32c488b836a09423f6c2570bea152495347eb8a7a45ea2ffc5ff2b7d139e0da855928fd086e027804b0a6a14a4114409181224f2c10d854f09ce1fac76c80471d1e2424048821b0a9e445c7418cb906fe229c2648ee48fd7011c74789090122086c2a791171d0632e49e5835d0b46593474f8ee51d92074426487ea8437010c6a593cb04363b9459b888b121232e404887ed11560dfc76484d31d06075475a488b921232e40238e8f2796445c7418ee5166e23e445584c9111659347644909997202449e585531dca24241ae888b1db22cdc45549098122155c2a980431a964f2cb268ec912123b640658b04921302442a98ee519722cdc1bf88aa91170d741ad8ed906fe3b22273cec905ff0d6cb26421b9db205060658b328123010c6a580471d1e4f2c5d38ba5012201f406480cb1db2050410a82190436029c75e853705fe3b942d593c9166e27b417089088283010c6a5809101963b6465c80c91d3e01ec0238e8f279605e40bf86d10282139c74181e31dca16ac0e88b370fd902460218d4b008e3a3c9e58ba7174a2ce404883ab0282222c0bc4b37966e163c74f488ba796011c7478ee5174e010c6a58b3901220ec41d08ed903363a7c2d5858f111502460568029004e024404991192b420cfa59cc0431a96011c74793cb174e2e9410a9235075602aa59bc587008e3a3c0218d4b041a066cb794b3386ba2c161d083e2960700d402194648f3b07cc11847258b1e0d5c93a470fa2664d040bc46d792c6132e16d894a87cf128ca0443bd8c264eea0b8c5450995016e83e838d20ed003e364870f017e2ec438780b50d9202cc0078bd117162d6c36b8bae801f1c3c05a86c9001e1b4c5ad400f96060f9c3ce814d0d92016402e805b00162c145e18baf16e62efc17a843106520ef4392800f02e12c163648b8a8f3b17542f0879d08ad0f9e1f38b038e1e03043648bc093ff002c18384c9179a51241498b8c87cf0d9438780bf016a1b240598b5b176227fc1d283e70b4a2f224ffc6c917891e761ae945a8e1f2cf4364c0bd016e51cc59c951316a50c6e30782592c690c36006830c8023030c09b400b80160c6c00843258692468a06ac34d2345017e07686b5297d0046a2b801100be31cc0c589ff17e9017e00883250316515c0058c2d01aa1b245f984af00bd1b264ff9456864f14bc25f851d098a53e45e7405f80be016c0c184bf098a27fc5ba8b4117ba51840b08267038e534a192c01100be016c0c19457001630b406a84bf098a51745c2832528c2058413381c729a62d52192c9ff17b90046193879d18b2004406a800b185a318c0628c730e1e2e0c01b90e10d910046193800b185a317c06a84bf0982319c5a88011226e50d4225840b17464f34a334011a8ae2ccc1938b51001630b462f8b050022316218ec0090d35004606a800b185a318c06284bf09860c7418c840b01021c3ca33869500ca4f342ed87270d362e8c004801101f2026c21783c306490c9e0058c2d01aa51cc06a8327095e515c0058c2d18be1e74582810f097e130c59b803700ca1d5c18e840b160611a259bc0d5064e002c6169466864f515c0058c2d18be1e7406a84bf09860c741938b05021e102c59991dc864f002c61680d5098203140618327180a1b4c5fc8ab28d931b2409b80d4966700dc01a8b3a960b27fc50a4b03885e002c6168c570862503c5cf479d8f3a002a56dc0d101ed13a621884e8942b01240238bee8dfb060c8b88bdc864f0314a4540d5801603545ad8c2d064d1a9e34182ea864f2f1c5e0835716de2cf406086a7064e04240858bb32d1a2f0a193c327175a1b4c5d78139178e064401c803f0da62ebc064804b011e31145c593d10daf0a54b8c8bb88d4f2f0459e80c116de2f1c1ab8327175a0644025803f0a4a14bc28e94870b565ccc0f187ed188a2e2c25f84c30dfa1b52193c6d7178e30b45e084bf098a0684a30816104ce2dbc18d8bc3021600dc0e383570a5e147459e81e501824ec4a7486a7175d0356005832701a91f5e2a382c724011eee069829327b10c9e260838b22522efc1c6832681ab002c06a8bbf0f3b12fc2618c6881ab002c06a83268dfb))))) (q (q (q (ReplayFast.packedGroup 6 0x1f5606d940b250d0ece1d983ad0a6d0a1e2fe8286889b044c07a80f9089a037a3e2c7c51a120d2c68147c586920d54682478f85ea0d1c187470b869e00ec062810d0d291c0e01a80b50d15164e05e80c51a1d139e1fb861b23c11076312862b01c505ce1b28172883300dc01a8c9887c7158c39a83c525650e3e1b48563071d0e4630d85fb2e190bde080810d1a790b4600a85d90bca554cb0e8030852f044c144c78f04f717f4b47424b80724d8a0f6c5fd04be0a220ecc3cf078a28f20d5c41d0b6e106203bc70b237a45b43e184830a0e195a03acd571dfe07cc7864073802a46fa01fc54f2a3100f697a92531edd006601d837f069e4a4a00bc51b0a56079a00ac03f002e09ec00c807502f201dc03988990fe220a412c82d1002a0a7c14b95831105005600a803d050101ce039801704f6226444482e723d901de0398840807f00542fe803d007e136c43e4073a40a0052019cd5503f23bf200ac84f0066005442b407184ee392200ac83309ce06ac00a83c311e50056273880900e201dc01983e3002a09ec056807300ea07640518d2d04ea0ab46ca41d989ce01c403b803307c6005413d80ad007a028c6b641ab849614fc404863f0bde19441e2853f0ae20da4038807709ce00cc1f181d9002a09ec056801900ea1efc3db87350ee6165c0d5839116ca0c84b04953303da05ec6bc41ab878a14fc13d801900ea07bc0f9960902f22fc206bc5ef2c3d00ce00b889904f61fc401980d7045a08ac01e81df0fb1035e27388888067139c444824b101217bc381883309ce09ec038801900ea093c43a8179105209543ea85650a7a0b3c31f8033007e19442c990ff0f7e1ef409986e10ee6560c2cb888302da4c3c27b8f9f1c260bdc06b81aa8e07185ca648809049617bc31f84e72bce2224432886d10520fcc12a86152c411b6e096812f1ccd139e27388088497092c44844e78496224400b86db113200fc91e887d109e092c34187030aa601cc038807500ee139c42e46db8bf6005c44c80750d06185c90945ffa7ea052c87186ee849717fc13d807100ea17dc00d865d0ab2092c3f887d9111208b42ff803d0c0b3f8c67481d51ef517fe34081d88a2b0fcc5a6437d8ae2028c86741d9802e2262033d66b22763dba02dc05b1b71005e41988e91066005c033888904f601c403a824f0ade197c01e81d90fb208b41be9205108220a4174954b23523dca1bec8750bfe21f4444827b00e201d4127803d00ee20240a5884f07d20f3c7ba41d9802e09ec0388075049e55f200bc0171122006e2a885f70035019e00b889080371a1432e4017906623a400d807300e201d403b885d002e15842f692d11051006e13d801b00ce1edc85a87f5230620b2033c01b259e00f401f95231149006e43a80170ac2006cb4d803f2912219200dc3cf0a7a09ec01e803f0f9a1f243b9868d0b2e2e8411595232afa1ffc11687e8802f09ec00b88030ade1454464884f007e522446a8b9f092a239a00bc03f247a20cc3f787d9002e145400d881721961edc85a91831071006e00d82c91011006e0d3856f109e145432091eb22de1efc1b5877500360df486188131021006e8f587bf0db6213c0d3854903b2052c404401784f61fc43f7884f002e48142a4856f00361fa442581a7058e1f1200dc5150fde213c00b920500361f642f584b70a9246ac41384950c1e0b7c85d8848803709ec3fc87e111861f5c423401780ce005c00a801b0c091fbe3f785530a2a17f4327807300e200f401f807500ee57a414085e50e0618bc216885c8fdf213c2a487ef1066229c3628808914f229c42047ef84f61fbc16c87f08fdf154c13d88e923de1fba474c2df105123662b995aa8f8b0b643e248ab858e1f1240bc8111706205a28ac5151051229e2a991ee89cf139c3ec451584f614543f8483384f61fc228ac515230520c612a87a68fc717b42a4926f21711bc68ce86e58dca587a2dfc56105c24b42273c30b0fc5137687190b50b7d0fe63e687732c8509ee273827b09ba48148fa83f9121220a444488411122508428ac6e50a29139e27384dc8a2b4a5c42744dd84f60fe448487d9105220cc28a889109ba183c8a345158fb20fe4038803f00ea17fc43e8515109e1bc418581d5039e340466f868504a1145613d8829240a210412c890905aa0fe441987d92a9614542b0856d10ca20c4444921f10ad20ce2f885ed10fa17fc44848319212159c2b0827b11fe1f96342941a84f700f401f88090fca09ec43e87e78bf2136a13dc7d9029609ec44886f187f201c401e803f00ee213c1858f910d0a21d41f48b37111109ee3ec814b096e0fe448482c923d61efc3de87b70eea1bc486188290bea190430782550d62104413d47e590121f9c43e87e5109d1f9e01e803f09b11f968fa88890fca139c44847e5896e0fe42fa89090c82456c94b96e710ae1ef42798883236a20a4432860f15bd1f8e8658c6121851f7e2f896d487f320c445387df11560fe23efc03f007a548c41c43f9914e20c41fc887d007e48f444443f98fbe0fe443e47df9212183c44887df05c245423efc9090f921c1434696f12196202426ed20510810fe648485610bf600fca44803d09ba155c3f187df173e1f941fc88330fce1f3c1e7868f23d11b5602286d4907b18643184831906220f445348afa2ce492a41ec8af259e) (ReplayFast.packedGroup 6 0x26ca285c3eb256e1edc211880f134248f44d1853d0cae23fc5fa426b87d6301495b87b7217e17ac21189f504d217942a48b9f27de454c32b856f0cca0b3c135881b1386250c47f953f186909ae91e894524f626048e1897884d3301424a8499164e107c21183f70bae0fac2e7826904d618342859257183e2b72285cc1f162109ae2f790bf04d609b4372925b0f7a1edc85a86610a161aac12a8a0f247a282a372cae3247a2b9a136c6e52d3509ae2f790bf152d09a660289f5092a0fdc2eb83eb18964b3c3db90b5098e17bc85f884f04aa469c330855d141a13b414584a904d609a41368e3884d7383c1358f86983f48f460f49f5980a0fdc1f58495184616cc307860d13ea496c3db918d24962802625c60d152e495c5324c238bca301421184951846312c5558a67247a152455385eb259e4c7c3db82cf216a19842b7895724f627948e18a2498970fac85f85eb0bca108c6298c4b266a454c43f89e91026470c62b4c5387d642fc2f592b70f6e175c625854922a6195c33091a70aba314c62b88ff2b46221262bca2d247a28a2629d1c3058e2452625ca6f247a29aa611c41f0bae173c24c8587183d301624c8c0514e11e9e12b87a6983f1a1c3184c05892a12641f58c0522da492c5564c0587ee12643e78aa10c1a199433091a70aba126456282cf0bae179424c95a30b962e941604055839e09bc4874007834606840ef4005800e0014001800100aa4eb2601c0d328f1286601a80bf2345205e1628816942f1a0492849fd8a1e142cb064897a9960dfc9e2488794de08b44a7487b897e17e42f34873a55613d2435d5db09e9218e27a86650cce45b49aa4855a66249ca426c5572a311c960ca87248fa70b649b54777833e0a1a289c60f09ea45b432083ef0906143c289914f2d2e1f22397c6190bf218ca328c35d074253fa282c5f723fe5074ad1863100e70d9403944f589ea1f3cb67801b0eb627b227ac7cf2d9e1f0439787770fa6462c33286670b66141432884f514311f4e3e793588eef1f3c3ad443388ba10ca397c7cf0eb61f3c33387cf0f821414397934d0cc91cbe3e79179142d13d6503921f13f9133e0cc959a8927096c99a43878c865a0a0d5c8810356223c1c3801b110d0e1e0d5888f10e60e1c878887b099e21321c3c681112e469c3e6872b092621320d5c1ab10c621cc27a872f110e2134611854910f6153c1c3872b0f7e1dda1c3c64b0076002c01a8383180a0e1c1e0885506ce15dc24e85ab0776526ca8447778a9212549f0885a8e5f2134249872b0f7e1254b61885a89eb21ac4268c030e521cac8c687bf265506ae0d5887b00722134611888f09ea4cdc24c885a89eb21343b7918d249a125c43544cf899e1ddc24941ab8fa621cc27a888f0356225c30b868117ae221c42684930e524634397924d0f5221acae78854892700d401d8c1e835706ac42d8567092621ac5cf884c8357117c625803b006e06aa27acc5310d6213427a849510b5314e4268c0318a344ec9264bf98a862fe2627c6170c6931360d082ac9897500c39f4c49806a00ec68044cf8a76133a622c0f122fe43ba61dd6332a1d13d62f684f50e825baa611c03900762c3227ac03b006e13d23b6c5f10ed9133e01c803b09e6133a60fc3cf0705305e3bb90c2980b00d401d9572980700d401d854926b92fe62f584d097eb2874162898497e7520c13b86cf0d7200623bdc187052609c49ec4015802a1dea5f8c01518892fbe00a94f697db0054adb4bdd802a536a5ebc01528a5135600a84d497a300549d24bcd802a4c8a5e4c01521c92f1600a95c48c0300543004bc3802a56f25dfc0152ab5049600a8124977b0054a804bb9802a474a5d7c01529d52dae00a8b6a974f00549f54ba5802a4b225d1c01526f52e0e00a922a96cb00548be424d802a09325a6c01522c12d2e00a910a806300540184085802a0212274c10509d12cde0e981cf19a12c1667b81d11f110de62ba95b8812f025c1bc4adf802a53dc43249bf8c9257ba484c0150bbe098c13081b9264523fe00a92c90bca0b04167930c853756bc14d48f38bc2175c2ee85cf286d23a6924812f025a39da02ac03700a9239e1ff943a864b012419248d58c864af23ebc7d70da11e7605c879c82df06240b748c984b648b2461c2c52df1229e2f29544914b17c4b6341cd8a12073213cc5ef04f122662f695f8912317b4b0a484f8bd6213a1c7c3c5071d222632692dc89970b8c26546cb8a961b2a210c421293d006607f80189107127c582487d8802587243ac4a12df921b62fe92e690cb17f496a485d8bfa4fb23fcc3f70ff10246022809090af127cb8441ff8c8607fa427c63f2605212e3219318909317f4aa148478c7e569a3cfc5ef0f3d210629089be9073190cad248338a9e549a416c6432b2520a62969530904f013c5a544218b9e1082073c53f2b29006606980e6801b0dfca8586a3013600040068018864b031419248178d1a1c1412b93e30a120ac2409c0150bfa047486b81530499204630d93289013146c29083b8900704b40978e6e8fff061c93e879c8ff30144026846f078f186c22b40a186d20f1c05083928feb10c46e847f180a201341ff95048fdf3b441c68ed88fd304b40958d4a8fc301440258f551ac20e347a647d9a49a494c3d447d7802a15e487b8619237650bc88b85fd09a9)) (q (ReplayFast.packedGroup 6 0x1b640ca858f2cfa17f4133840b0ffe1a1c31b923508ba528c06580750ce654ba03ac5810456049c04382250da22ea4115927924563c7403a9640a457041c8d080ed26c248aa93cccc1190a04a465847ff9bee4bac3ff8de124f2528c06581291a4549e62ec926f8bfa18da06ac04901a9494e491822d12b148b60e98b04a45708ac0938087011e026404d952f045a19cc337822512c2599c4ab51a1820e03b4892d1250021017e083805e9753030c05f8cc096df102c5b7810904ce03b435d870117521b62883c63708162cf465494d5246932a66548cc3205b0d4c36a4ba9832a0a9a5b8c0cb23852dbe5d486d9093206542c785fd04ce161c6ff8e0716e22dbc34386170c6e109420f94a31bfa179c0658c9906a6097c68d92351bba040c581947ca05719cc7294fb783a60262784c2190da138661ac912c9bc7535407b4d1f9cae3984a898d349753043436c819504ce102c5d4922d10ba0654b3e8d1f092a04a40938087011e34d40948d311a4a31f433981d3280207ac1784d1f90ba59f424a8127011e04a466cc12b1a4d2ea608686d9032a099c205922d0db2217408680c3032a59f413387ff1bc6125464b81d3054e049c37d808728991ffe97585e30bbe21742fe87fe91ff07c40fb8d1e8fff23fc07d46d9acfa099c205858710ba1b647948e2f0186041c07686b50d8e04dc3ff8eaf025240b46cc808f23f11ffe4bd80f5205623cc25790248db32174b3e8ba90ffe064c133840b092a1b6491593b505261ae47848fb719b21a9406181d30f3b026404381268db3040c02281930b0e38647028e3b2342329414980c303a600d488386d90dfe0d141e986eb1caa1e741f480cb1a6546860c98e191c0a0a4c8d052358c6e11dc23780f68fff2ea40c982670816161c91d87fe812b02541114e43a24203ec77247ff90ba59f470c8def1c0a38ec02380c3021a03d44bd808100f2125472d83e9024e329472a808f006a074c1aa87ff1a652ea60c9828104ce102c36892350206494c70281eb175208640958e42a46b4bac140819310ba099c205923b2469497622580faa46b1b440f591310bb243dc275804f0bca178c2ef8def275e4c2c17c82ff177a134c91a8ba9832638ec6528d3303a62ea2929c1e9276949260f582e6a4770424916c1e901d948ae08493d701d9481670286d51ce948062ab91e29f6325244ea82df1299252616a82d91291225e17a88969f4f011c0218d529e0701240238f029f373e9c7cd8195030e3ec27cdcfa71f36062c7ed4fa78312065c0c98fa6a3ff0d3c0448896a3f7065ca6f51f591e603d28f7cfd92046163c8164c458c1a3112453c263114d21ce1f78872a3d7188422b51e985ba252a8f0c1d51acd2c16b5480988c0b181491d8b04a3bb160425196e2a3b327f49cf420382da0c8c10151d38a96069c31f836d0ae2474c3c3875f0f7e49142db9314a3a717042da9418a3870d841f451bf858e06a42a596f5056143b61f990ec89ab17e426a51ab8a7e1cac8d4d65d07012f5e3418bd68ee328bc3b889ee8a0b1864282517f836a1ec625f85570a6d03968bf83ef0f6203943e487b70cce46349a9517f85c24ad4b6880e50c161edc8c68f6f13be278c455d1b513d51bde0d488aa872b438c85a825905aa4ffa101c0a30ae20a7410186f70a2e0e5200ac04b002945f61b093c2a2f704f40af5171832e00dc08490e0a2df14b429283b8844b023c04a8224a2c300dca38514f867a4a941fd842ca28f10c406993a6a27f117c86e969aa277117cb5a969aa19b009c866512b828605f2885d22f18ce0d02872c109021a37724c0c5f313012816307860b0c1a2812861c257218524d61e78934a1bf0d5423650db895e395a86bc0c90109433e1928d2aa19b009413244b38ece12ca861c25513ad42ee2be8c6c9f3f0954307939e9f2f572c15b43bd84aa0ef27c6c2ff2bd60c7a7bbc45d2b753dd62f896189e9b4374b674ed1827e05922ffc257058617fa60bd66b0616305a67ad48905fe139a4e3c5f10bea271a66accf516e72dcc0e781d519cd2dce5b98cd48cd3028c3344971a78e42924b4c971078a25a2763c25903520ae2747c5f10999260630a968a92f3260416a8978926b0f1449a4e0fa08238e420990509a07075463cc4c91249295630d96929477076451d8a5483b3076451b83cb146531ce30d863082733f2c8118f9702723b625f2c5230a362f92636c6192d01207640e96bf104531a621295c098cf00b4017826498c7020c03f847898c3417c83984c91f1905be264835326f904e609c816e98b3085c913853698af15dca1c4c53879e4332625c5ef058a5b12611c2db2535307e12e8160980b23543ae4bed87fe26fa593c259260251643794add83262f821bac37517d91ee625a87b90cad286e183800a941f01e415649f589e64be24d9ccaf0252320a4d8c56b2a55267650d89fb079e284a396c72d07012516185925d266d23fe30d968f08e618da479c08125d1203e2f592588dcb17bc92c426b8a7e0f3cb31426984d212641358acc8a1715249fc924c84d709ac134842307ee126424a8aaf14e649348b687c113e203c425488f31dce4b3c343923d158109ae1fb8aa304d30fdc24a8c0513ea09a4135860d133a495c4d8426b84d227d424a898d07d60fdc2118c0513ea09a485f85eb0a164fbc13589b5247a) (ReplayFast.packedGroup 6 0x1ed477a4711820e1c4474b80ed00ae018c6c68d6704961ae202ec05d1c4d1c4674b8d8d1b12320c3888d3a8d831b04975405d9c2638247118c9d1bbe37d470f8e4d030a00e405e805c9d2f1b6c0948e96a0d302f405b8c82960b38a47518ce9160a02246c75053999a381c5828e76a093129484d8e611dce42ac8528349228d1ece1b587b2a057221c48c4f5d9bfe37a40948d2c814f029c0674ee985ce3ba2798c7f3045a1f72774c67b2c0a59d2728ce2d19d636547818ea892d3064c4b48e51020637a276bc19312d2040c8724e51832604244b44e3f832648ea71dd087213637648528d1505ea47fa6ead503049934ce0838ece9a230f3c1e28a7a92d34c8411849678b0e509c4b489669a13054c12640b981723572663ccc7126a2462663c587045a221c1e2895098bf29c4aa08a6a943717f49858a1b0bcd2e361a4909486b701441ad808480eb32dc0e98eb280a70f341e98a688023014c03a91030022102c5c6858f1cae041c68781950186099c827842503a641fc002835322c12e361338d171cc6440c08380ed0d721a940618b8d214e0f3c71d905a971b440c5c6858f2342395a5c6d1032342398a50cd12b21ee43e203ac0110c5e01d2412cedb025641a2360c1a121f1004602982670816286400886c08e230d649e646c1a2061b042c781951cae42841ac8d108d83440c68b8e631baa468435c90b30d4a074c5c6933c874712bc86f40118b0e01d424c86871432014c205801122360e8c2c781951cde33146ff80bf0da90e8e2fe826708163ba470283a3240a331c025808f221a09f487b813b049a43f2008c5870d0e19242fe82670816030c008858f032a1b04083882501da1ae435d86eb0e2234441ac8c5f06a63424824907b1dae422c0e98423160a014417c82310596021c5de812b03d60abc2f3938f20c9344608380ed0d7200dc06186d523463acc65b81d300091b066f4812b205638fa008c0c30022375435c86a50d8234cc1e784af20a6344471dc1d3013934ce08391248d833b6c09590a30ce641a2008c0c31caa38ec6f78e5b194a49e40e98045095e0d5401a801117c21b1c36085db085e10c404c94851ca2397c69994171c913c760029160904b00dc0ca80c3020e20926d3c04f1b4d3ba606180c71ead3756076801902163b826afc6870c4a19249084cc7999602fc6634d1f817202fc64040f381a603ca663cef91cea332c0c681d127561b525b7c4e9006a017472744e99936328464b803900b905ee1a686d480bb011427440538b0e0f7c03a82670816014c1b2842507d202cc065805d0c5e4a147308f63006e041c0bd80ed032a1ae422391a306a6410c6808ecd1eba36f202ec3c104ce0e74a55862f00ba381c7a183a3032a1b5473b405d80ba00dc08380ed0d7205ec0ca8447234603541a9907880bb347c0948df080a7161c1ef82670816014c02e8a191a264c2c8e180b301962dbc20c8e07198e3d82689c5d7229209a25b7c0c316de00dc08380ed0d723b940ca844723460d6468990551dc63d746ea4b6f9ab634d250cd28500e905360e9916080bb014c2c383df04ce102c1d2839d00ba053420c8e0707463c7466343a39cea3cd46b18ccb01723d720bdcee90252376a0a6c0c308162dbc01b810701da1ae4352814d1a2e416c6ed81d3120905360ca844701aa468c1ac909680bb036c8fa40538b0e125424c807504ce102c0bd8687250a0e8c3368d9f029a10648808f61032a331c02e80531431331e0ca8cc71abe34dc1ac86d4998f06540218a1906b2331c7988e711ebb074c781c0891609367e065808f250e470c172938d024d053606196930c92099c2058d31006e041c07686b91dca065406a8f031b8605347ae922b191e367c9168d48a4570d6404891a29ebb17f407180870002049c8d1825b06b20d4c9088db69e07010c09491a306b23b7a772cdd71bcb04a47724da7977a00c409d90f89a6334c46adc1291bd93516044866b825232e21d1c58707be05ec24c86d90d0d05ee2c383df092a01d411585fd04ce102c1d283a3073a4a14335806f01060d141b0842d271a175c13484eb0ce62b7c0138087044a05ec6a284191e0644346d38a199d9e03b435c91a3143202e46404d4581863514915466b8b0e01d494283df073a0e8c1d2849907d201a40598f5d032a125424c826708161a1c32495330ce619ac91c81ab15be021c6a28d5b1b4f32646fd8da71bf1356e76780ed1bca1ae406a8d5a9d9f042c07f8e709bcb03b435c86b501aa37926d3cd1b03a607dca004d45832a336401b810701da1ae435a80d51bca369c0958d449bcb010c76783590d2933666f28cd91a3149e6080810f1bd53796094812d1bc939361ac834d1c992b7e56f8126a47317f401680e3271a12fc18c4adfa852093456f4f5d816601ec115840b0d0e54cc33984a324fe503c8d6922b1eb934ce699808919493d768868f5d1e9e0d2c902522b9d7e36bc0958d4c9d7f04a40968ebe9f6f37bc0948d329e3b02e46b24b6f9be204a469a46d98b02545203acb6f0db2163c03a840b1c5a099c791810701da1ae43529239092a59f442e9011024e33ac0438fb6975319246f147ff89921e760e8892480eb2dbc5d484952cfa099c205885d00ea3cac7188cef202a041c0e980ed0d721a943ce4075a5d617642c3828110ba0f7c5b784950932))) (q (q (ReplayFast.packedGroup 6 0x2d5e0cb8e18960b001431c8005093217f42c386870c2e18da13dc64904f50c9e2fe81ed01c6052419349b3976237d478c827f1dda42aa482cdf51dfa3c640c590aa8e37062c36a470b8182031466640eb8212041c07f8e68800b161c075862f000a0d941f480cb01664f0c20f88f30022102c237862701f230446068b0504fe1812075c587000a004407546a980760d4ca3740ebacfa0d941f480cb016601ec1ef838b278623cc212849504ce11bc42e80f9088e03ac6fa82f79bbe04a469040eb806a0d9420591a101d61acc35c863d0b26355417b8d3b1b1a35fc6c2804523f5164e92493a2888f26cc65f430d9c423ffc7f58fd725663a6a002c4250022099c20580050c5e0c3438d91f5084a00143178117038e107c205846f08ea189c07c8bfb112e164c2238ca717121aa45c3827e8d53395c7318e4b1c2213243544447a3ea045c5fd862f038e099c08380ed0d721a94223890504ce041c07686b90d4a189c31781c70e162d645ab827e888f099c08380ed0d721a948fa811717f618bc0e38447120b343c4828dce888f041c07686b90d4a1ad401b862f038e111c68b94852111111e1ab84470d2a092c27d8cd70d523e42385d485013202246de45939aca33340449052800b10940088267081600142c98e291e36041c076900d20023f747f880c50d72065ca6e805f079e21422c9c00510ba59f421284950932004438540058e360a040ac92eb0bb2177c42e842525c2071c24c85fd04ce102c5e58c4918be41fc8138f59214e395c687810d0b26065c1a9800528e1317e62f8593190638c46538e6324fe392a641c593020e03b435c86a5190641ec04e4c83820e03b435a8f2b19de015c91d4c5f999a381c0608d2a9797102c2c3868708ea11dc91a889717f62f2c7288c5f1eba31be08680ed0d721a946378099011237346da8d47032e2d02637cd0d19f64acc65b4c5f9bfe33146a28f031cdd2f2e91a814908162f2c6378d951c12317c7178e2b06ae1aa427d800c98bf31ec1a7837f001a065c62f4c7b9bce04a46944c6f820e03b435c86a5190a001404c809d290a002404483cd1b761a6c0cb8d9297f7012c86b4bcb88164444647914919821ae435294851e9239b49158f20912f02cc05d804b01091c6e5e5862f112e1094008826708160c368008e291e36041c07686b90e361a94674900d1fe20d5c1bf830d29952f2eb3e8897084a125424c8011081641a45e58b5d020e21743858ce9201a40047ee927d1fe11c2e205906917962d74b529069019e1c2a5aece211c4e327470d927f1c391c2e20585870d0e11bc23a84770e16060c7cd804f01091c2e133810701da1ae435286b50e162d74a708b03079a2ea67ff83531fd52d765ae8ba924711c2e66d8ce31906337c021870a979741a478a8f1322223c346fa911d192632fa44bc587112e18bc8fa82512a9a2f2c5fd8ca70c4e18bc5c48425083e17f477d827d2a4638f47318e4b1a0638425fdc62f01661094133840b006e041c07686b90d6a34045fd8627084a107c24a8f6497f717f428f85df21a643e488b8c7b18de2fec1ab94e89ecb17f477d86b30c7a161c317824903d642bc13e952308de03e47b2910725553d966de8da31bb6340c6ba4d018166189c3178b59084a107c2fe8d011df743e45ec85e69a0309f42238d011a2e343c66b819129b92f2e44b862f199a189c3178bcb084a107c2fe932d04fa548c7b28f371e96340c77d48978b0e47d412880b300fa55341248425092a12642fe82672cfa4bac42e85df0bb2102c44b9293088e34ac08380ed0d6a3cac91694971c3d3cae6778d0f1a02345c0cb870a9a5744447b28f2b199a3d2c7ac81971927042400648978816161c343846f246a324c6478d951eba3364093820b0ce600a404393b71ab634ac6948053112d365664b812918f9324e91a81eb08164a9c08380ed0d6618f4649922d255637346ca8db51a8e4ace0cb902ca5574e8c094838b094e3b62916c10701da1ae43528127010e026c83dc3cf00bd324e6428ceb20f63432642ccb9192631fc9168c84997304a4659c12d197219cc65952a7881644446a28cc12292441c7ab8e6f24563c8a8a4d3b501da439473451078d661ae431e86a522924e8a660cccb1982065c88352939c0e38c47318e4b1cae329c93fc10d24fb065c1a9800ca3ff326c0c88ca4991f37fc8888df71bba32647028dfd020647fa645cc7f191e451c6454ce1993a3394657914719c14426884950705cd0a8e14982a2a473361c6c690951a7548b61ab922b832e1b5274ed3b501da042c74e51ff832e00328fac19f03460a028d0d3b501da04247495149878a5382892c5fd055218da834d069017a03146715069997e030478a4f119cce04bc78840b5a0d2355405a8cbe8177449405d91489e773cec6ae40bb818202ec6405149998a02d46ae5125817a031405b8c8c9fe73ffc06a8ff2a21b202425351039e36363c0948ea2a1573c5478c8e67212b0d5c36a4f3b90063cea711c1291b1503ae2058e2301664254733911d1e1a3c4406986d5052203aa84ac40b1d2e35fc6c6907b832e48ea711d4b7024d387e6e781291db9351601b8d571aba34dc6b18109008a00640cb835725c50f260218de51a8a04a40cb80a51db20f248d14e09821a04046f0496b89c225aa6b3d389270e361a3dacf571cde) (ReplayFast.packedGroup 6 0x174216826907ee0fec2f2938d0022025c133840b04260a7c15580f721f209f46d386d1226208940f5867303ba55a478a41ddaad237d40ee8e9c84fb359c482827d270a0bec64e8e1d1c2649e4713818b00190bee74e81070d721af43ab83a31b1240147d18ce503162c0a13ecffb1c423ffc7d083590216062c36742138bfa001402e8095885a1794975405d8022025c00282670816017402fcd67200e3c6c8008e29095e017a02ec097019e0c1c0058423000a12642fe85870d0e185c32485e700ba185cad4912505560d6ca998a1880bb025c2c38011093212540028423012a0c1c00585fd0d0e192430b85e704be21940678d6704ce102cad4912505564a1413f835b1366077c22b80cf06b61924183800b1ace102c2c38127296e0c542ad8b89094e01740f68e971b0d0176388805c812b0c1c00585fd0d0e192430b85e704be2194338809483db12bc801409585ce025409341dd997e441c6aa414f91d236c47a081291d81025e58281a3000a12542c3814f04fa012c064954d049e2f44106820f23664d94047824d261645f42c381a30192093c109820d060e002caa691b3009608242fe840b03da077431885d32c5a0bec04b94b316ca0ecc1a280db1cc242947738fd3215a1c2c38d41ed811e07b4093427d960a00142fe858704fa45f41ef9555278610b403795170bba17943da90f884fb053c00285fd04fa2c140a7831101b6044c1c880f68623053c00284950bfa102c1c886310c2e186489b904909520eda13ed3fb085905de2fe8630829f2c140d180050932161c34386250c92053c50d841904fa05dc025954d011e342213ec64907be55549e1858100de1ed20bbc587029e2c1420c84990d0e1924312800514360ff415583f701ee108c0d18495081605dc13e83110492093c03487b50ce23362188c3fd0d0e102cae48cd924f219cc09380871cb23d741d1874f1ab6176c69494cb18f909f605d911b193237fc68d8e011c0a37746fe8089020a0dfca65800d0d4613ec38a831082ef161c0a780bb160a106424c86870c9218940028a1b07fa0aac1fb80f707f6068c133840b02ee092412781af0da2071c0a98069276e09343da80870cde09f408380ed0d721a9404c87c51972322a13ec0bb22363b3c26b827c82ef161c0a780bb160a106424c86870c9218940028a1b07fa0aac1fb80f708460fec2f081a3092a17f4133840b03d657242c184f9020e03b435986bd0c7a1d5c27480510f6a094403e922f276e453c0bb91271b4e0e2c04380a50ea60e8c6a3812b1b511d4e6d5812b1a9113a6133810701da1acc31e84e90b0607ac32485fd0b0e54cc50c82290ce620a409395772c5a021c2ad84c70ea620946da8d471b92366c6df4825a556342a3a9c10701da1af43ab86b90d4a00dc41283a300c61d4c64594cb1b6d1d4e8838cb889f313a42c181eb01760fdc1fe83fb0c9217f4133840b22363b3c07686b30d7218f435284f900a21ed4128807d276e453c3a98da707164ee46ae47b58bc207740a98dd48ea717f49db914f1b4e0e2c04380a51902532c6ac44f99d9e160c133953314323e9c1148b870ce6135a274c523037a06d498d44d79ec2062c7834419829e43e213ec6d5170e06160218d36829f125412f825b2d4a161c24c8b05000a1a1c2f2930b250a45f413e825b04be125420580bb029e10640c284d723fe3d7493c84f907461d3c66c85db024e19cc0438d5b013234940ea8d1c89af0014582858704fa1794985917d250a053c20c80bb1eba001493c8b050bca4c2c13e840b09ae0bfc27c8355095e0e8c2748753006a2c0c86744f99a5e04a46f544d7800a161c58284990d0e1794985827d04ba18942fe84d70a4613e48938cd889f3160c2058229192619cc72c84af09f20d545b78dee89f339345b78dec883302ec20c911b1be632646fc8d1b1c0238146ee81d501120644a8d93ac829f161c00285e52616096c12f8495029e061612481af118a0c640148126829f161c58281a309321a1c00285e5261645f405d928504fa189424a8267081607ac3da82ff2a66115c50c8bcb020e03b40a78185190a37340948eda830b1af43ab83a318be329c0c28fd0829f041c07686b30c7a00dc0a788250d9e13e43e292ab1b99209635e87570d720e8c1928dc1220e34123dac58709321a1c0f58b05034600142f2930b22fa02ec942827d04ba097c2f18625092a17f4133840b098e231418984d704a2148c0348bbd010e320c64991271432137c3da810701da1acc35e863d0eae20940318cd3198211a421792a5071602946e681911ad9334e35e87570746329c0c8906e994f334c8838d6e904b041c65386cf19820d644124cc1a0ca04b46e44ca7820e03b435e87570d721cf41d1805309fe1b5477047b58176446c76780ed0d721cf46538cc10f6a3d4a660ccc10322332c8838d62998332f48838d50994f13fc9024c938b0608a4a5786732d25320e0f580bb0bfa099ca998457101228642538bcb029e018c6418c851c86427c8a3908e990b06440c58f689907041c07686bd0eae0e8c62f8de51ba5317e0c8818b1ed5053e08380ed0d7a1d5c359863d0d7200dc0a786cf0f8a4aac624cdcd01aa36fa367c6d5170e010c6a3414f8d9e0e8c1928fc7029e3e4a5e5d11b1dd63e9c7678b8697131604abb4b87806e51ba5acc5d90c69)) (q (ReplayFast.packedGroup 6 0x441eb800d1d5e163c754400d801a21444498867101617bc92d87b7092a4634926886e801b102c086800d0076468c37f82a71bd209c475943d7996e163c65d435b807611742058587008a040436a83d70782528c1ef80cb07160d6c04b84191a450f5e20586d5020200ec22e83d7001a38b420cc101008a468c37f8be1225e0a9c07884b114ca577c55043d787ae33ac2c78cec87af102c36a8101008a2f8489780f114ca0f3c651430d8b0e0c341eb8ea71d9604342c78ec529460f7c065838b1a86010c04b43d78b0e011408083d729460f7c065838b012e04ac6dc86731b490f5e20586d507650f3680d858f203d0ece722858f1c910c362c38cb519fe163c67d94a3019604a464441858b0e109412582f700b218bc88e830d030a44447a1835307be0e747b041858c5e1094125858705ee016488e830d07660f347348e750b1e39bca5183df01960e2c0c28d3721ca025a1e6d11d08161b541e683d1820637da1e6c40b0daa01142c3800d1bfe528c1ef80cb0716025c68d43b38816332c6548c98861b161c6618e6d1e923c8402281030b1e3d14a5183df01960e2c6ac80971e860e747a34097811200d434c80970d4608b404c42f78166030c06380bf29463312102c2051751092e21280590c5e11d42fd80110816161c1d982f71c363f547498fdb01d64ed41a980450d721b5412582251ee10bde2c3847500b20ecc212862f0bf60044205818f079a04341d4830d07be528c06583cd05ee04341e88ea11d3234ec74a8353008609c45c343d18daa0f441ce8e2287a30f447f783471fed0f461a9834d1fd10ea61e0820516ba1b541d48cae879b37d47898e67205a3c621d9c0b307d241a20c7c225031d0ea636a800d1d310e8e7688165062313142f3427b931e0f3c4c24225830650f47cd4205869e0d5c7f7418f831e065c7bc41dd9bea163c702419b832609c491d405f831e089202cc6230bf6004402c81dd0336017c2fd8623033618bc205842502e63aa4716902520363df45a88cea83371924212841f04f9017e0ee80590d0211dc23a846f0022102c21281732a460bcc02f819b17f6225c1028e55209a34340ea827a840b161c1889533040a071c13d8f5c840b1924124855b0416081488c83a92791017e08680110816560c02f8311831e0c4471b8eb319e62d0481f42f3821a0bca193d0cd024d017e76d904d1a1a07540c7904d1f9a09bc02f431184de264c279899085e73a047068cd11f1e3e6402280d3017a0d4c0cb869a84f709d4637422584ea48ea0eec0590d02188c31785fb0c9211740088495083e10940b9827d2a4637fc7918f571dea3d1413a84c9134226f44e296671371025e381863d2745017e14996d280b31a0423b86230c5e11d423785fb0c92004420f842504fa016402f818317f6025c0ee81f5032204a46b441f58252366202fc0c52706102c02f8311069e07d46f08cb101d600320fac34f018a040400681f480bf03149c195230022102c086805f069e00340fa8c97195632ec13a84c910322e1a0fac0450daa1a5c0328ca519361d9438984c909fe0c3c3c784df05e60d04650405faa46017c1e683d306ae2bb40fa8aea80bf043406280110816017c6f38cb51cfe09d45c393d3079e205202fc10d018a1b54705805f1c6a0324b8e826f04f60892188ce2b203e425475342fb8092011c74542a3808e010c69c405f821a031463d86d500be350c0218b8680b3548c205805905463ca40c88eee80b30f04888832700b20bec1884327878244449028c8f01d632a436a832686b704ac0948c870ce63242193c00d1cd90c4665e8ef30182003217dc0c107aa0f446658cc309922baa151c18f032e3be213ed399033e57c4a684185808a061213dc04f03360212112d3bd0dfe52541518e1484270f048888357069252bc7a741dd9d5e064473c4097831e065c74281291ae5017e13882751cf501766c8812b1a790046008805d250a12540ee4011800a161c2fe805d00be00441ef80cb23860e94689842c8023017c02e8097000a1254008840b200e3c6c7148ea320020d5425780d308ce10bc218900b1ff20ebc253405f8bfa00142c3805d2e8a017c06591c3085a12541ef83a50bae367ca50405f8932161c30b864900ba012c04b8005092a0044133840b20d2023c0ee82a9064e2d340938adf04b63eacae4927710ca19cc4088d5f0da24a1c1c583fb120a560c03e834100be389474e81070d721af439187571ffa07b49c283a307ae0dfc7f641dd811e59f442e8126810f185c937405f8f8a338202ec08700be161c02e83df071623cc04b80050022099c20581dd04d24c2c8038f1b182238a46068d8f238633a408580ed00f61acc31e93a3025a07ac7f382ed051259f20eed25101f1021e02f80970022440a02fc58700ba23cc00285fd010e10b49c683f701ee017a04ace9703b9017e2fe8005010e10b4134938d012e004404a829f00be077474b86732ad1077669d8e23025619cc6c140958bfa001404a808780ba021c2c38499185a23cc13d8686810f161c02e91c3016630b421183df0716025c0028495093200442fe826708161a1c32486170bce219412f805f2b5209fc0938087088e077474e82f683bb1acc35c863d0d4a02640ee85931d2d07768f08d8080bf355487f8f1080bb0014008809704ce102c02f85fd000a) (q (ReplayFast.packedGroup 6 0x43248587001a1a0487580610c5e020407e90af0c4618a4a8a82cf012e0a3c04792870432085cac186a501c6049c246837104fa24d4a71866d04a60f3434d8267013a1a6c7cd81dd054a014c1798075154224ac10289ee80eb4a5c3de87b721c60c3403a8793076603bc4e7430d924e56cc48f42f393ba29c448c8a1d0bda1462029c0530e0617b4b0f87b721c60bcc1e7835a85e724643c98a1c854b2a2c5318a87123a27841e7820581e201d20eec69b040a3ff41d48fd90e061ed42f682a72c3e1bfc3de91a30dea011c14e8866813b3e6c0ee833d013a39bc78a8f231e0a034c3bd4097a672025a147d43910520eea13ec6490bce43f435240978b02192424d834128721f1c04b96730ab5025e2c0864905e61f1c05485210052563cb568934812b0d9423c406188f2063cac74059a5de000400690eb0b0e318c12897150c5e1a0404a866d0ce218a4311813913721924075926709360484246811f023654bc5a685e705ce07ac02c8097051e099c13e806103260a9c37c86fb0dfe18f435a83c9030a011400c830d1a5909f6075911d222209f47aa428f89f2099489581bd04450166a9780eb0b0e43acb8a866d18c64a94abf84eb07ae44ac13382a31f3601640d582a70df21bfc31e91a30792014c6244095a5de26e49e48811001a54542c18c630c5e05fc0fa800121d6161c1288f9b2e2a499c04a8cc7051e0a92137c26f132e261c4c589891672263a1adc87717c1025604a8f168427084c88a433d904a3cd2109cc1f050101667cd952f01d6077402c8f5504263ccc01b827104f908c6a479462827301bc0358478800300348758587294600344dc858721d6318c4de95150d0218a4311862f038e192424d848d25de269c9008139287251a494381df03d60864188826700010276888827c80033e6c336869b01d6000404e8231040a25a48f742318d321ba41188ffc813b19b4029809d04f90006023804500023a1ca008cac813b1a645f086a30dd20f3c04e823119cd09f60ee835b008a48ca09cc00d134e26e431786230d02126c977848d091e047c08d81210b0e43ac63189bd2a2a18a40e39267017604e41af83432b0613e44e28267067a07aca978ed709ad04e69008587137a545416786810c920c1450d824f138a07ac4b38c3f04fa179c12981390b0e28ec35d86d51335286e900972f03be179c1888bbd05ce06d491249a7801a188c340849b091a048431486492b82269cabf42a5817603ac0d5952f225e0a9402986fb0dfe412c7ae86b51fe652d46018cb6938b082c12749bd8b06093c22349b9801a1a044d9c4890935269e46283d693430d8caaf4097807600d404b499b95e2161c51d86bb0e1617cc9508702867b4a74a999583067a00bc0bc418f86e2126a02fc18f00be3dc40c88fda92cf0a04150962c8d4b130c29686a48683130c260852d068224d62c093d52d6124cea28916e922307c40fb8d52920b13cc4f548e9821a44b244bc51d0a5e079a412cf0f0b1e3cba40cc52125f5111e28d960081d7111c075481186be0d0a405c2d323d1200e2c182228f8b2d941dc47b593ba0f3c4f3478f92ea0b2448a4753874652e443d472390b20f2c43c471b945613cc514471592a208b448d47118062093418246d5858a1c0a137c26f0daa38dc13a8f8484df1b54138826f1c191c2eb178ab08e0729c41e78ab6801b11bc977800c8dab3df471682772021116e013845a8d9f067caa782488d3700dc01d8035193d0c46a6893b3062119b634d866c87a304ac0948da881d703ac1e88ddc8d77161c4cf83cb13351ace183800b29664ab2352c3412d61063e02f818e812f025c66f469b818641a2336d069018e02fc66245dd806e00e401a8c9a8ba704ac7204593805255e227dc2bb0bcd13e6ac1943f21f90bce1db835f05e513a600581df168630046048d03179d135e0308f168523358c73a812f1e7d0a3e14790171d760a4c7de428f85223aa41478e8c85230a4414a8fac89930a4414a8efe88b700ac09344198b1a07644b3822d126a24cc4d3891087af130c8fb43cd8c920884ac1866d22150ece7fe8e5320963f2c3bd902286b7399c2c78e74861b53742c78de51b750a8e02282a285f7050c01842f79a8e200c75d42f38b02092e1dd83b706de0d020fac04505f507760ee8dfe83330a3c732405980b2359a05cd4c90c3e4f2405c41859a8e163c6a640b9a252116a030ce231d3d016606380b8801b00442fd862f00b21094125805f0b0e0bdc006818480bf06540c68193044a3e02006c6810c4618bc23a846f0bf6161c0068061061a0d3c1a983470332528c1ef807b0196017c0fa8eae80bf017c6a68ed3073a379202fc011081604a46e282f31ae6017c7db419988ea11bc2fd801108164094847819900f60bcc7cc805f1ca90bcea68802f02764eda0ccc05108ee11d420580851db639549da805f0d760bcc3808199054a0a4c7e6430d8b0e0c34765858f069a3b1476183df073a3b22186c587061a528c1ef80cb025236ec1a68db3073a36e2186c3cd00c2102c02983b3276a1aec38082a505224174339907c812f33fc2c78cfa801b161c186835b001a528c1ef80cb071612541eb84191a7a010c04b8447820e382220cc01108322144449886710161b944374419821a00ec8d180970dfe0a9c68c82711a7d0f5e6598c7e801b) (ReplayFast.packedGroup 6 0x33362f8817099971864ad64cc7837e5582662c61504b21aaa661c579047a551a646d25315691f4e3e990c7191933068de87c316e9051e0e18261028d32fe80c8ebd05263efa65ec1f703f23e92290c5210a52169a65dc5cf0bae18ca3cec79d1fbd32e6b809648996f1b546314cb590ce34cc7004cb380b24d2c54045e18b9a1784b98800a850b0a1413f816685e74dfc47982f307d132c60d0815e995f178c5ec90f8995b16948e14cab9542288c162898a98bf317c5494ca9a2fe06d4a224ca7832650024b8c9711ec51e768fe8f830f3a33c22d1c13d2e2d167691385a30b3a53d2652c0490086370a651c3b52a3e0eda650c577298a512a64fc5230a5616aa64ec11327b9324683a812b1dcd19ae664866b1921326e6d68ebd02523cf264cc60f0bd64c7a088c1050221325e0cb90e0822304447344c93821a04047554c8f9ae23a0c0948ef6991b0b648e44a5d99162972583c58522fd0fe61fc96ce8edb1db45834a5d94ba27b2645c2e113d932261a6908a811b0234045878696af04445ab4c87820639c24d6c5ed0bd617bc4d64c8586c20d741824c838a46088a640cab115160c2c5344c7f839a20b263ec2ff2d3131ee48e8925061624623d3c6450f4d31be4c6924d13092cae3b68b2a98bf24741638a2098bb055401f4c498e0a1a348df4a1b8556286a61fd5a9050d05be0c8816e985b06dc0184c1f8c964662608d35f250130368b485b09813263416489209803117c6e84bf1a49a45b427a4bcf956e289c162898e979735840978e7296df16645b74bc58aa64602583caf907862c1a5d7c195031a061c7b648ff91fe38540f98d2697530fbc8ec4b898aea551a5b7c59f0a6d2db684d90ad09c23f4a5aeced90256419a2e9c5d31bd92d462bb83be969b030c05e8ce69697002c1a9834718b92d0e5488abd061629ba5a0c4890fe12c8e24f94fa960b46f4a764b03809601441db4b018d023eea578d1e7139d08fe11f824101092bb6121824501092bae29085290b552b968f389e495bf4fd449047e3955e1f8c5394ad58aee55d41da4ad38c82182c94591a68daf159c36b4acf95ca0c2c5914a1b855202124f9c3ef246e3dba331c56d0a9a06a49fa8663237a16ec92049c5896227143b385b70b664ada4e2d6c1096126f6a498ab8937304b46e5499ba25608a23b6c99b0eda0f2c56c49a78c3e19f2103c207042214da113c53d044e2dd24cdc3cf0ed925a617a83470651259e5b2958a92cb1c841944935ad463d8a484c5e3121124ceab58f328cef08ac33b43c9a35a0f2218dc2d5063515a632185688a0b154428247d7809e1f5a43ec53d2cc90d7e499835e81e703fc079487786de4772433c10724f121360258bf0904b0dbc43e41ff8ae207fa392c0c70e4918863108bc48ef719345d7476d96020f1457746fb9e163a440948d7c8db7579436d8d3b0256355236bc60b22c9132e36b84cb2e7905d60ba82208df30d8ca71435f8a5a14941dd422586be0cfa02fc22500bd1b562fd86328d4b0d24897469ba14a4f0480546758cea4efcb7644cdab0e133233bc5290a6a48947984675a77e078c29583b48c7b04340808eac89f7146c2918220847308ec11c808489f33f8482b858f20950f3609084a887931b440c0825d050d0c3615d82ea85e30aec178415b82b6213217dc051295a0cdc17d42a5a2ae165a147c53b0a822492142c21302cd09be0659286842f109414240059dca3d82000c61704de17f4002800124c6149432482172cea038c7d588650552146c1e482a5051e4c6c017812108110a3e10b80050002498c28d86490c2e14941e4826f054a17f4b3a852b24ca455493b8fab02920a3c95f88110b0e07940d78b6d00ea498c28d91e324ca455495f970b079a13e4186837f1a2913e6666837f1e950f3656989f312ca2b3c3b68ad4854b0d8c96095c104fe546210bc005000209bc4368216851f1924a6142178c2e59d205ac21701690a161b192c118d255fc2fc83d684df0014000826f0b0e49941e481af26be11e2137c0050002498c28d82a5000a00041e492630a56146c0f28001000a49948aa927724c6146c32486170a4a0f348f192ef0a52161c63183df0936059c08f8121091a0a3c142862d04dd106608381011be10f3691195c087930014000926522aa49dc20592bf102210942c383df1c750eceb6d8f3687532ef487c435b996e04a464643419d4604ac7f3433d8cea13ea05bc21924ed018605b80bd192900162c38061000a43aca514005800201842c386170bf6528c03d800524250c366de81291d990bf68db8408851f1064881420385ba080a142cc63027218cc07182fd022e00c490b847880c3122403090eb18c60a3c33b861700021924253849b0bee197492382850a42045c7dd8bdd250e0ee2142c6331052045c5ee83b92e3a5a9414280e280c31224000828f094e107c03089332e3a0a12030c5fb0c2e192407185e70576185c2fd8477241219dc25396a51052164c09383b9004e4edc8938060851f185c000828e85fb18cc2f3811727b50bce03d82ac854b17dc32e428f8912581a13ec2fd0811085e0618d1e840b17dc9a741dd92460b244c7409d841e44f204bc1a1255d01d670f8f5880c3033c5a5863280b3344453083cb14d1014e1d7820d09e100062c3800106ca003487583e880034bbc4dc80590b02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19d42be84ce8a5f17445ac452d85c2251a292c2db144114762b78d188a1b32e41db44e9994216ba262cb0312cd130eb12884889830334656447184b259ba0b9c47102e512fe2a9890883b7076c2d1435f8c2a1d32193c5fd17850bee2fd923482df00e40b742a18a1a27f211dc6110e9508de2ec82fa80a715f4029423181c20c9a0f2c54b0ded078e1a5914682e732d463940a58be22512039c9650d15017e24b84aa808303341b28bb88077045c00a400f858e1962005c05f00e60294027817300a22d2c005803b008201340078b8b0d2a1ad4028804f009a178c25f84c105420a1ca4788071036207c4ff8b8f183230cc6018b8482e705cc0cb818b17c505ce60c818917ed02960f1805f03ca05cc05241e580e60d7c05281e300160c1c8f8807300be0794205948908ea11dc5f784950982130cb5686d30542523c2f18287097e08c4576823f27262edc5bd86fd0d92225c5c342318d0e00044dd89c9138626d440789a283cb017c2f1800b00e60a8411841e38baa1734319807380be131426094330346029408b862f00160c1c2ea85cd03c60d9406680732e7e2f7411b94891056221443480f1171d078e05281e300be32bc2ea862f0b9a147432e81e5046e13a411d806900160c1ca44849517de0b9c7748b4489d3029431785250a3a169c26084c52866017c0d1811717ba286c0088bdb120108de28e85cd014a18bc32e81e5167a2bfa0f2c0a500de11d40f241e380be029408b928080bf02940f1862f00160c1c2f184bf0982131426185cd046e2cfc2059489222a5ab402f852d1172006c0b284e88a5b02940f1862f0bc6445425f84c51682002c18380a503c6173431785e3167e445402f84c109865224b56840b046e0f0422e852f0a3a523c0f084e90d0616a450a8997101a12545f78c35138a2632274c0a50c5e523c5a5800b0076528cb0780b30d2e14b44748897170e2dda1afc8b90016178c25f84c5222a0594a47849928c508de05281e300160c1c31785e3097e130426284c3222a2cfc20594892d5a2d040058307014a078c2e6862f0bc6445402f91f10a3a14942d58b63097e523c1af852d09d2213444b945f170e08dc5c2858f17010d7e1af86970ffe1aec44b8b8717012cfe2f180a503c618bc88a84bf098a2cfc5a0d72f02c92cfe05281e30c5e002c2f18231a22a12fc1184b3d89362d040f24a15897e263c55b8ab123e6248a0f2c4c509862dac24d41e38baa1734319851d0a5e07945e381e28fff178c14387fe912f041c0868b7683c714bc28e81e300160c1c25f8b90814b0294a2b46d38d2e1b4c50a47ff97824f7c35d45e1944e248c1638ab68a5b225c00584bf1759029605285e10016178c25f84c1245214b445c8685178e555487c84e907d22fbc3ff8b4328c64ddc38d82c318f51ffe00584bf16922f543ff8c328a5b02942f08b3d0a5a1314261849b13662dac686806f00d20f8259ec5e1098a130c24d83e916d51ab6090849a814b17840058307176231c463a848918522d3c0d18b3d136622e4340868517b20924aa681eb01762d6c04484ab0716029435685db013253840ea8b3e969f1784614800b0a5e12fc28e81e5167a2f1c27481d318f52cf65a78b3c96b72d6c5b384af16d12f1e00583070a3a13140d0931a9763178400584bf19012d8e3648bc1018e2ec25a2c4cb188d1c06422880d058a225234bc04900862d8a11bc00b00761a5c38082a717fa2d1411b4bad975a2edc59e8d03178d1bee0f986fa9767161461d43e980de01a41f44b9197be5c8c4924b8b97222ecc0818b8a972304040868b909a8b06f41234d4393be0f2c4f64d3f8a9e445a69ec54f289616ba37fc6ff0dd608d269dcf3b0b1e0a420b1c44703be20648a581628b5b15dc29b83990b5934de3268cc70b4214da649cf1f05263c02643cdaf1d7e3cfa5c6c35706aa2e32087c10f1926321c7924d338aea15dc2554ce38b92338a654cca9285d26a62238819077107de0fb89a89a5f13ec8c840d583160352696c34b06a241e267dc61b08de33ea695c19d0e1d34a699f910f05d1349e1fb845698f3415c7c3904119aa31e20fbc1f103ed346e7d98fdf03e63672433cd1b20a1044643381109747114c0288ba2996b17242e78454822334cc65a81051bb9043e08781109a4b00dc01d8e468b8f279c55c8aa50b8e29ea239c47308e20212690c045008634fa0ccc1991cd107de0fb8d76980b184c6024cb391723482595c19d22651db63b68b2a933f32cc02c8ab48d771aec4cf4d23a91244a42734d218372156422388190a6d347e82884311d6926a6a168d808d771aec4d44a0f80f6283a57fc11708f12b9e57383c315fd2dfe1e78b7e9a3b469c56148f98c2223e2259d2b70965314e629969a8a0b1a142b985049a37412c2578f32980b30147b74d1985b22c14b2a4d17845a089a57bc3c315ed344e561816d12bd3446b888aaa9a1f153c2d347ad8f5a495c8ce44cd8a761332686c04b00a22d42685c3f307de2a1a684c22d12a53416b15942916c9340625c856b070d33fe30a883099f717ec31b4cf3845a2552677c36d06d628ca676c61922e52b4e25c8ad299d712dc8744ce58bfa260a198c57d066256aa671c5d708593386ab28f8c99bf17b42f7898899b70c1c8f14cd78afa558a669d37f0c712d562f78b5499a31f2c3e492d311a9) (ReplayFast.packedGroup 6 0x4f843e0868f0f7e1cac26c8231131a2034250858117ea0f3c62c8b6b104a43544c544d9932a08c44c6864b132e4e4c0db858b13162fd434c8cdf1312496c3df87750e5613644c383710b020cec3d889931322518c9f444d9a2b6039c4c8830702aa136234cc2312c9d162e9c981b7179e2654118898d132e125429e864b19be26249f08b390f7a261c3a083710b02105c3d89462846325f423d89970d32261c3a1858b1846262c4cc864904622fda34cc9970d3232bc4cb4743932e25f466f89890e8659fcb0c89748e87265c66f8743132a587c3db918d12fa4c945fa47438d06265c66f92510e86262a2c5cbcf132e162c4c885eb0e8749644c2458ba726265c23d842f12fa2fd4637836b24b21d7c2da872b0e8653f4183923d0b151d0e2a4880d07820f3c4ca857717ae59fca86963d047a250234cccb91309162e4ca898b272612544c68bf5179e0f3c926875f24b21cac2f594fd13220c1cb254589902218c2225c9890932265a221c3ef06d61d0a1e8c75f0f9a2e74241434f9e8e36e40948ec885ef3cec1e882f686834c948e38ec68543471c992417b85a628b20afc5f507de183c12a82a081bf037c22192ee81ab11bc00040619b463594010806d01aa0d046ba815f241a018469a9201009e35f46ed818b00a2371c0268d4f004601bc18b8ddb081605ea1a0c04f1afa01346a78c9503aa2fcc69a40d580c2099c0268d4f1a6a006435c8037020201446e3804f1afa03546ed409b81363c6a0f4c27103d2300a0b3c39d2549026e674844b1d46440c8058e2901a60d047f184891a6234a4a899001069e023c68f80451a32303c605900d0b5e34dc5f08699234659ec35186b9003209dc7bd81a104ce03641e785890b162f9c04d808d038e0b243af8167267643c45564d378322062c7bd8f091f5134c67ee844b220634a4751900b2a2640041a7808f1a3e011468c8e291fc6300c35c8d31234534a601b8e28869f0d541a4834f200e3fe47f883af08764a92225d00b1a6e34a4803918908963fe402480db1c5200dc9418fdd1fc609c45ab900c9a6f02f46744d31832e4032697c36129fd34a6a55900a9a3f02cc06280ab074a400268cc1071c51109e213841f0679345e6cb9023071a40823f7c7ef1a95340e86d8e5c99e740a41388e5899a301d425795d0998f26644ba91830f921a344c2925b092a337a65cd16b133220345eb92ed132132be4c28995078a158c2a4836b25be26244c792ed09025c144c8875f22da1e6439587c12c8a5674a78935703a60c1cb25890e995b18041678872935b0bbc1bc82228ca715244d6865280b7016c90584131ba13286a198636993b160c33d4c81a1ee04ec89995aa81bf037c4bd4c7b809a487263ad2832b5120b641681a5248531c606f80fa98b30c1ca67838106ce24ee1df8b71076924be2fb934f0bee24ec6198855125d311e1c987352db110e621c8000900f186c59f42a18542201a61dc5f90c364b1421d8630986b14fcac44c33a1e24d3c4924c2d85aa096425b85f10d561f2c8a84c2994ca30a453483ed13ba006c537856108be3112614c49914c5307e24b8a6685bf0b7c30795e298330b6c5fec2c509ba205c3db87c92191024e966809301610e569ce83952dbd2fde30d85fb07ee179a5f7c15317152fb60d4825705863e5a5f1c1af27852b9eb308ae697bf18348ae83f3228124460dd8c2c806724440194bdb944a0b1c4904bd9adde28c2290c5212b1d2f562bb83ba849715dc1254bcda58221ea5e4c2c5131922e62a988b8978f2d94b718030978b330c5e1c9a3244e473a506c60f1419198e16186628d3f12e49b3869e978350844f24bb98bf2155c8b94bb78146372a5d6cbad21712ec62b28d16877b13cc1de4bada2da1f3cb674b918c1e277231ac44d0c692e3e90a8b3c9717186c5c188648127024c29b4b878a7e15344944b859a3e41125a4c0f113dd19a6171866892cb331c4b2421da4aa08745a44b818196499a005c00b1a5d2dee0058d368b5b002c2d64b77801634a25b7c00b19390a1600582848b3b002c2ce4b6980162dba5b3c00b183d2d8e0058bc496b7002ca1242078016081a5acc00b27b92d3e0058de29697002c8844b49801631625a2c00b17d90a5e00582968513002c144444d8016113220ec00b0839222600588889687002cb1649bf801626fa5a0c00b2e1d2cfe0059528967b002cb474a15801653ca4ffc00b2aed27f600591209393002c5e649c580162f224e1c00b232126ee00595d4936b002cac649a3801654f23b5c00b0ed52196005886492cf002ca5e40e38016038a1d5c00b075509fe005827e92cb002ca11494d80164ca206fc00b01bd1f1e00587c68f47002c3d1494580164842222c00b08892426005911e9173002c8874537801614da2f3c00b0bcd225e005864d0bf6486452a81132d1d213616e89f0909329f4249891a903f25244ea91831299206e17a8328900f334487747ff8b66587a3a6c5792ca51d2e4ab82df13c91bf618981608def00dc376423b8b8a08ea369c12d1d490cf6005864906791b262a785aa8d7717bc2f589908d2f29cc9768ac08d2b34c4701468ba5ca3d6a33ac00509ae34ec2c78b5c8cbb0654a23416f82de3e0a32cc00b04b6509443645e385c227ba2eace53082641f22e9ccf3123d17368ac95888b53174c70145a3876a)) (q (ReplayFast.packedGroup 6 0x144025804d11be215c46987ef01e220da146c05b2e061c8c028804b10f20a341f28dd10fb20f2c006908d17d2231c4b9893a8fb353ec028804d11ae241c30f94a5119617b444c88a513e614e466d88fa87cb016c1468051009a11742298868851b21e40258051009a1fbc217828d079600043fa908c851b21e4b81868312021f64456405b8e4621ec02d828d07ca30340258051009a1fbc1f988f7248a1d7c8b6872b0f824b3c3f8840b116e15241e194f12e0e366c84647f191ee10bc0358051009601bc23c8c01119d0f96391805b051a21ec1f288f711ba31ec22e9707116d0f96391805b051a21ec1f2916b14c90f9602d872310f60a34028804f22d2186ca8e955307d642fc307860b10750a3643d828d119a242c1f2860f107d0a3643d828d0ff2236a146d6a11215016e391828d11d6125443d805b11990a3614688350ff21fc44604835851a20d4545849511bd20d643d804b00a2013441a849511da234445087ef247e0f0c3e7908d0d1e10c4860483580d60144025804d00de22fc23c8dd10fde227c218925e851b21ec0358051009601bc20585ed1362016c476828d11a211e4600428d80a2013c63d861b0c5e554ca8e893b07d623945698973106a3f24146902080b7102c011806f062e1fc4037806b081611e4028804b00b526c643d88f711be1fc4469923f0f921a3494b88a292e7013c02584e11af60e347e5493b80a2012c84c8dd7071a428a391c4990e4521ee0258051076e2162391c04b00a20edc42c868500a20134391845d08a621e4430845f10d11c8e0258051076e21e4446872310c22fa46e888710fe204e243bc4ab22ee12a23e9d24f0cad1ce62a4966927c11c1e2b196468e03184c4d845d58c2e1a049ad44d987fe192c30d887a882f094c12a8ce50bcd103e24c8a8a879344dc49d437dae0a29ba182c2ff29110ac62fe8bbd0bcd085e2798ccc826706a41638cc10561024e8d991b5079101c65e784d9132e18740498ac90e06085c03897390d0e1584099849d067612545628a930972182c2e585f5251a3d342078e60826713640498ac900e25ce43818cab092a44fc549407189b2085c24a8a932726024c56489970e0604cc0388cab08be000425082f319e501c624a8a930b0212841b8864b29920cec0388b0705cd01c6562855f0bea29c455f8c7d09e60c2c03884cc8267085c1b884d901262b243818895132e4e4c3258133092a12842c08a93287217d418294c9258621dc08d971d158a24440ef855f0f62052455f84f309990c1626c8217026612542508a9301262b243818304842f024c1ef813309b22b243818a712726192c24a8a930c2e1224182837d042e2a4c83e830b24022afa1bed599213a533c2ea430580024a54655409389b218749c9864b132e095c049811f06fa0dc41ee89a30152258416b91c90e0e1d0424a8a930bea0c1418394cf082e2d4424e8caa8d3315bcb7b437d89b21a64538430589b218749c98a71132e095c44a864b02361a641b88b67134624444b08405060a0b5c8e4837d104a0cdc8de9739195625cc3e896f68d33187426c899704ae4e4c3e98a8286fb136430e899704ae1c0434c8a82812713649c9861d14e20df454183c3026615d42a9864b15ee258404981ad01464bfc16b8dcb1b521ce43398691260e2e2257bc68319851f4e380952d12c11c0697f82d70e620fe638291c886fb1a64099d39309b21874325973902660dc41fc870315920df44d1825712c21f4c306860b19560cec56243f989b25ce430e86452726192c1b885cb07f20df44d1825705da25848338c3d0ade1274655860d2dee1f2c24a962715250fe626c86872e72172c175906a826704cc26c973915061c0422e85cb23161f3c34790c082671364b9c85cb15062bdc09983f895ef0f0c38043f985d64192099c4d92e72172c541856d2726071c6018af70d0e462c8359371111e224c5388ac90f9a0bb409a81330a7e0fe43b981eb0b2e0d6432e4c0389b25ce454193930e02172c1e183690c960bac833848713462e744b0470189b229c230eca2f09b30df416284d92e6e187451686990e012fce43b833504de21d2380c37d058a1c04591c49514411c06380837d058a1364b9b861d145a2f3c50f8bf517ae2c8c51496b7195518765fa837d058a1364b9b853d0b0e4e4c30e8a1f0942160424a8a21252e1efc3de872b0ee61d045e783cf18b22f9c19d9201195649b45144be794562f9c135461d8a7a1364b9b837d0bde0b149c9925b0f7e1cac3b980e72b12464c183822b03be111c5f3861d240250aa5f3d2010e3513661be82c509b217bc50f8bf50e862f3a5cec56d0146311a3a1d25b0f7e1edc3e08735216a1a3c96b44d997ea0dc41be82c52726192c26c8a2d13462e744a544d986fa0b142f7826d24b632ac3db833b216a469c515437da726265c4be8231131a192c26c837d06e2268c4a087432cfe2e7624a8cdf17ea54ec92d474386fa08c44c684d90d331284a7d437d979e26144c38699133213644cb863f12fa20349c98bd7132254b44a081ad06f91a6626c8231131a265c9c9865f198e54b44a044d98d3226244cb8bf5252e1edc85a897d132e1364b3f89950b170b6cb6744d98462263424a8995132e14f49c9898927c21efc39584d9130e2fd48ad80e713220c1c90044d9932e265429e8bcf1312) (ReplayFast.packedGroup 6 0x1fbc846875f2172078a0aac171023258ac0938155229905c60ec8205100208140ec8499152a08140ec87f7133229cc55c85f506d60f3c3948ac100ce4a7c0b8968715091ca655c872914e51abe25b830b0e5a1aba394c7f707f30f3c29f836b24d60c1c1c08729231a42e20b8c4f302e10766407849703b20fe43fb849910260dacb018a629027209c531894f07de0b644094827ac062a2c4a983d10fde58fc546480f892e07641fc85590fee158424c880f104e20ac4ee880d07a120ae2b0942105aa1f344068a630a262612406c7730a7e20342cb482786ce58ac8ea4813a26a13d2407c49703b20fe43fb8499101e0f3cb018a8a901f1fdc2b0849914c60fbc4c285f51f3e27721fcca6707f215643fb8561154a2f043e687732c8a2036115934287f31fdc53383f9079e2a921fcc94909322a243fb85610c822a9489f8a9707f229e44ab96cf06d206b43e691ab2be62a9a1fcc949131a255c12b91b5155245e41fc87c883b3125c512849914421fdc1f7880d19de0764241916d0f9e2df48c5480d901a1fdc2b091b51456182c8b28a1c901b15643fb856118520dac85c90610ebe293441687ef149d07660ec8cef146628f41e891e5235628fa402c497094d1fde00d87f69003125c55747fd892e29e23fdcc2914e51fe61e1856d003d1fde9b49349040a29bc5658c8b10d5081634082048feb14ac33891228fe718645dc47f191b218642fe883d0c6610ec63190eb05562f722e2d5dd0b8a0b6c98447ef86d60f3c8d547e1a3da46ec17347dd8aea22e23eccb4d1e2e02fc66447c586aa0d648474795822a2d3a158c5590c8e081c1ef972b20cd007600e82b08e4700746564711803a244237dc01d178d1bc600e8b8a8c0b00745f74041803a0102300c01d0f8911ce00e84728b63007468244d5803a286a11fc01d047d132600e8aec8473007411c43a9803a0ea225fc01d0e21114e00e84d48887007440943e9803a12fa1bac01d06e90f9600e8bd6864f00745e842a5803a2722128c01d1389093e00e8840849b0074300421f803a0c9a092c01d0249086e00e8b6a83db00745d34199803a2e9209cc01d1705049e00e8b64810b00741264031803a00c2037c01d010901b600e88c880d701ac2648c9280d70664735406983da3ff2030d06d095e419a028c0511dc5016e681910080a339dc2578edc809f1584152404dad363472025c53b2d91008698e8876803f4374330401d803a122400e8021003e197c0278877003e21c444288730c162184986849911290086010801e803b007c025801d00430b84415401d809a007c028801d08a621a40108870803b117400f801d078221e425887672b2221c2025c01d00d201bc24783e11a1a0fa2010c60d0f29007e44e801f0d060082011c5450885007e00e806900de22741f080510096494443a801f093604e42ea401f8046007424c8051009621d492883c10c2e17ec998806b00d201b4037805b00c212c43b491670d1a049c926801f11d5049e45892cf1151018647a88df1146203c477405b91b6234c468966714c9008e0108051009621d4a4e8023084a48f2011c617244100861f4801d80b6227400e8127111a008401190f11129008e02d889d024e223429e821b00c2008c438421b8bda17bc43080111019008e43c805b113a049c44688530e8609b442c8869093a2c0a010c879004601bc43f853b004222542f5806110e2214c18c83cf20fe1254185886080c3013c86885b10de22164434860b22ee2212010c069004201b410282510fba0584302405b824e007402d804b009a0f9449a405b80c2086c02d821f049e1f643fe915f0fed093e10f806100b65c0c025824f11e21f6445d80a3079636a2127c0611056016c0278fc2843f018410d882b00b65c0c02789011f862012030c2e50fe601a403682e5049e013c025804d00c21bec04d405b843e0b3c02586170cf6160416e805b105d087e167821f043620143ec87f70ffa0f2c39147d98b02185c33d421b84362f944dd421f843e1fcc16b88448cef08b404d421f859e1924034804f009601b410f821b17ca160c445853683f3069c6804127824e007442c804b00a23d44030804d00ea04a41c68ed4824f007402580510a19016e0518060803f4b3c470401d80b607e400e864f09121f6200ec05b0912016c337867303f21a0c06c805100961f843fc8011094e0ee429a8827003e0074010804b009a01b409381630cee1b6a3f0c64f13651f6625487f909350f9600f801d23f10a3624b84a883f30a341f2888d10f21a043ec889d0fc201a4028804f009601b42b087ef04a22ecc7988d871f42214cb228797216a5a6c8d396cf03f220048bb87fa8fdf125c429856110e20dac1e8805100961dccb22822b13511f8602f805a8fb30f3c42943e5851a016c48388f50d0e19cc1f287238096013417b43e5879e22c2146c05b00a2012c34288f50d0623644858903234e1f343e4873522ce0a3446687f911b622c43d4924d117a23ac1b89648851b242c02888d9120623d414688db0816014446c8903234e1f3439585670c16008c03788b1062e459491e88eb11fa1274b3588bc851b469c3e587490ace0144025845f11f222f4b24836706e24184475405b809601441db885900b60a341f2804b0e46372c1e594fb11191c8e0258051009a1fbc09487e087cb))) (q (q (ReplayFast.packedGroup 6 0x498a0aecedd21220c8c0ae416b93aa274c93989d882bb03c44e8415589322882085c00114590096102855902aa125c3fb8499021621b4140814902ba00940b58c2902e2081c1e781d9227e4cdc9fe876f1402292c85a942083b30f3c2b08a8906d641841e88a452c7e20344b6417198521584103817115122e7c5844171879e158489f8b112d2a280a0b5c02502aa042c140815d0fee081424b84990ff605ac5928b0b16522c7c92683cf0eb105ae24c8155092e08140858281029200943fd886d02d6076454a402582aa042c88a87f70b0e081424b8499004a298c0b889fb15d22bbc0f3861315ea46d456c876d17d21174ad441e782aa12640128a63092e08140b88ae907de190c085828102ba2bcc2f887f70a7612dc88a825302921ac43c8876f22da3a3c7b784f315b246d457a4171804a29a40aa8499004a298c24b87f7021621b488a828102ba05c4129814913ba17c429d84b70c82183c5d48a3528421f343e587cf0eea1aac3478e8f09a213cc2068acf2c6246d4568417194c628e44fc8ae307de1d82012c15502160a040ae886d0fee156424b849902e2158401281e7079e07b454482b1148d07b63fb849902aa125c2ac810b10da0a040ae81710ac200940f383cf03da276450582b186d60f44406881283db1fdc0aa849702160a040ae81710ac200943079165154d079e5458b212c06294a012c7f702e215840aa810b0502054c0a4886d10ba156424b8499004a2a2c513933729221dbc85a8666804b12dc2b0853f004a2a241b583d10ee60e1cb2281a526d900961e785610be24cdc9fe84cd0ede1c7c27990b50f36591411580252686111c40f8621141a45420b8c20509322a540aa8497040a042c140815d155e05240f6410b82aa081424b849902e205240ae94b102160ac40f38301152a2abc0f6d3fd15810096014802503d90c063fb85610ab205548ba84970932191c5ad83eb0802100c0f6822b060259143cd87990f2e1c7c8b390b524962a2451293372842282a180ca8b144e0c043078a0927fa2842180d49122a21f343ba933714221d8459041e78fee05542ac917502e2042c158815d2962125c24c864703ce2d6c1f58b910c82298c18089f7146a30b45714301a33a1f24166d16709010ac608e860483cf081453941d9acda4ff4052845f162505ae25b8a8b14b2284c58d8b0f266e17c4322861504b2559a085c497040a042c158855909321fdc0aa849722ea08142c381710292057410381e70c5e52c40a981d90bfa099c32383cf07aa0f4c61486250556267445988b515e62d641668a1915ea13cc7708fd11cb6006407f816b25c50b3666b8331050608e49a142b189321fdc0aa8497040a05c40a4815d040e0b341584207951611a4552836b27fa081a166c3cf05990ac624b8205021712a40f3838b093215640aa91750c5e05c40ae94b103b2081424b85fd04ce1fdc0e386470c4a0aac5ad8b5905620c046408397073e042c72c90a91dbe3f3c00c86b90e32529c849439f95161024234439783ce15640aa917502e20764312815d2962191c5ad81c70932099c2fe82ab05620c046408cd7293e2d643179081210a3b2483b8fc5021610c42708b16860305540a982050fee161c2ac8647073e0d740a0839706022d0c5bb8d2b276d10261858409164111a66148aee88130c2c1b5820796525a7c58a410b82aa05c40ae94b10ab245d43238b5b055617f43128b5903ce054c102810b01c6081c177968909963902085c499040a0b3424b810b1512117c54b42cd94c630a422f8ae08217042c1f5820502aa125c2fe82670fee12640e386470a7e0dac92590b10ebe46343958767070212d42098351017a038c9d8820708121d3c177968909960c042348ebd0862418a158c64716b2193c729904b1db2520400c41e7893215640aa91750c5e05c40ae94b10292081424b82670fee161c0e3864f0c8e0f7c25281e71ca6412c84e810b0562520407642b1894a104c83e949f16b5079e2c3876d0e1630a41e783c515164ff457e41718ab205c40da81e682e3055446290f904ba3eac0ec820504ce1fdc2c381c705de05e426582b102e22f8c0ef41718c9e40d47de81711f150ac610284970fee126415883cf14c60f3c3da8a73143a29ac7ba8a668563081424b87f70932289c55c8a69154a0dac40941d982aa05641548280837706ec1b9853682e34de436682cc82ab08140aa8171092e1fdc24c8647196607643f9822b0ac20ac43e687c90ee6459c2408aa52c8a299a240d33b09020dac53142b18ac219848d3860f13d507660b881d90c8e32cc0dc855903ce067c9d99688845314fc29d8a6a840f049cb1541d98fee05c40aa8119092e12642ac8647023a32cc0ec85b1234a05c4323855909321fdc24b8119037205542c38cb303ce076493d819f276617645dc912b0b6212ac1ef82290a52016415889b91ea9076611582cf040e0d9c0ec8a8b154a2eb453441d98ac25b3c3e687c90ee6459cb22848114cd055624c81550fee125c54a8aaf14e62ae40add1e51581055655c8a731002190c0b887f709320554b4482530bb22ee44cc8a9513e22b1c1f785f50972184c3f7878c82ab26643fb83cf1002161c24b815507be12ac825815b204609c4729415b892e12ac3fb858707be0f3c0ad90f10932191c3178297213a49ac76c8e53299e) (ReplayFast.packedGroup 6 0x1b1c81e8137041e086404d8fb9030e59ec1e9823480330ca482780891d6e102c79b83b3025640f4b8e809b015243ac03980d101123adc79b9059025640f41d9927724a20062039c19520b5006621d90471e6e022475b8e3d01fe00dc61c83250d721afc00c807305e22d02068d71d0136413c0448eb71c7a03fc01b804501a102a60448eb71e6e04ac81e83b32e3a4a1c0f5809b01123adc71e80ff006e01140544329a0b2544c144c0890765059e0b390428113022482c40f381e63cda0cfd2a5226e42dca188cd681e702f467b40df8816533caec4089a3124a1421f863880e7102c7b390151d6e011401b8f37021a04ac1d9903d20b25c74a89809b209e01cc079842f011203460f580a98e4a416a044c08f21d602a2039c2931e123ee2032c58711e5010e01786fc807300e40398bb48073022461b803917262ed461784890256306c0328c27097612e4339837b09520e2c1d7842f18420d241958727008501965da803900ca2e4a039c039172604a45af9513185d01960948b5e808700e45c98045099a04a40958b5f18365c745ff80c300ca06546184039976a2de401c8c1d097214a4615835108260d3461787170e261c8435e953701a2462492e842f1036308201cc039184e4a14a4b9189176a304c615842f095e0d5402187550eca141c6184039966a00e4615836112f6037c0168429062d00e601c8bff099a2ed40448b792436044c609807318420be49d48c2e80e7064c0618049069601cc8d18add085e1ae422f80fb01a254da039c4bb09720d2c0394089806e2de201cc039098230da021c4cd08d500e601c9189085e2ed46138c2b095e0d540628c2b176a13343a8846a80732ed41448c13184e0d8c6188115018a133425e84bb032e0d5c01c8bd3033e2fec5af8b47008600d49e7808906522b6c3444039832e00e419492ee85132cd408981a3051114a6a558c2e8a0f12e425b819706b213fa1a6c4bb096e104c18743298882308402484cd06520d34a6c4329897612e4217844118420d3419444cd976a041c5bc448199b237ea234c20d2a11112e07f8037008a0d2c4b7441b8bf6113490c4417a43654ba206c1ad2801102662894fc8803219417543fd803e16cc951423b8f7e1f343ff919c8407080c078832304750f5629f85cd252d0e9616d866287270f2c383850707250db616b836d0e1217042da85bb0b8656020f2c2db03c9082e1059562873f00944964397847a06d4afe4023952a0e5c01180251599008e539802307de42e418585f3098e1d7c3ae916d0eea1d043e09337083609dc329439794e62a54011892d0603052c9fe4023935e26944e0802308ba117c4db861b23ca272c96f89cd0bee1a143184023934a270403389ab098e271c01183c106024b7c4e589cd0aa215dc34285a686870ff413185e6860327041e789a4856312640f342058ce63f820f3c1e700362a420f3c025040a079c5468a89152a2a2c531829986d61fbc1e842079a1224720f3c1e7152a081648e85870d022c04124867712a5079e545891d1512158429d84b703ce1f34395877314c607b61e7836b070e59140e5838483cf461c4f0415dac220b6c582410b82ba1a04085415d945e289c085868302ba288c51683cf0a92160c30f81e7093e07b450f83df092a158c5108c65252e1ce43df83070e561dcc1f1884717ce4364b2281cb122d07b630f81e7093e28b42c1864916460cec51583cf0a92102c94b87bf02361cac3b98c5904d6209438d81710bf21364a5c84da83cf28b41e78a2525be2884008897d01ae1efc39594fd060e52220b8c3ff02d7047c00e415d944e042c3418a2d079e057451096cb252d05760858683145a12540088a250dca25f2085c15d24a2288c2c1926302ba1284512810b02e2079c0b5840b07e6190c926875d22da273c51487c119fe4b3c008844a82d7185c0b8810b02d607b422f8a2083db294c42a8a8a83cf05742c186170cf60b3c9318a2d03ce07b422e816b08ee11d411f85af0c665c4c1d294c7100507b61f9883d189e28ac14f8611139e03c44be8255053222bc37941e78c2e18c40ae861708ba05ac23b8475047e16bc31981d987ba13520b5c3f30216160c931815d094205ac97b88af0e8d05c62f485f724b228ba085c15d24a217e41f28617021618c20aec58302ba1224931415d82ba28ac2c192630c2e19242538c3b02e207640f685f70a0a079c51d83df171e387c07196a483db290c5288a5714b6019c52441d9987607620b8c4a7187605c40ecc3f70bf64864237844d060a47aa0aec58324c605740ec84a7072205c20ecca2f03b2287a0f3ca3b2d6507660ec815d144a289c1e18025122e15340f38a2d093228847b783ef28ee1d7c85881cb0ad1079e30b83e5093228a442a8a2082bb05742c181e683b305742c181d903cf573451141d98bf617dc2fe85cf0972185c324817113b6290c524841713063014528417194424b7c512415d8c2205740b885fd0bee17ec2fc897f14ae2a2c52990c307da213a0b8c42f09be185c3248c710b12287c1918ed501e2275a0aec42f0b06498c30b8649094e05c450f85fd085e0f0c0ae86330c62526494c849508f105c60b8842f0b06498c25384df0c3a287c1e1832303b2548482341d9885e137c191909106862044669415d885e137c638858902b905c62178583100a)) (q (ReplayFast.packedGroup 6 0x1f2c3e487050d5a095c12a89ce8d5b009404bc8d50d590086a178ccb012e0082358c561004a28ac0ae89268d5b125c33346a5892e009449685130d4a28c2355c513004a2df44968a31092e1a965578bed2e75144e2aa86a104ce006c2fb8025092e126415884ab07f2144c16782e328525544869955f11120f321fccab914e60fe45574513892e0ac4b6787c922ce144c53490b91549144eb6787c922ce1f343b98561092e0ac42aa80250a2642e41e796451a2246ac1b388888a27299c28989dc8d43006c06c469b85aa54d4863875a8d1313cc8e693f1009519f624b8a248cef0094331466795be2892331c4991239196624b8aaf04ce1264011412f89322a2202ec05d1cd2355c0978f1e8ca7125c490464f804a247a30ec3ef0bee190c85c885527fa1d74304814b10621e9c30e402380462b021d2c929145a0e945404633a83e32ea310c2491a22026a30ec0251225184608e808489db03e407d807f005605e4276460585ae273a2e6c583265e005a15bcc911ec501de32a86570b6e16e42848077056d15c68098673201d14ee08582e68a5b042c4a5434b802226320fbc1f71a3501be037834a86533444918850b0651017602e81290da5081e1038a90852b15e42d5950d1a7e0a52248cd1313d9108676c8b5d02525c746e5406980d23c5a1ecc2e310990f36296896286ef0ddc018435f8796076e051821c80a3010402885ae80b72ac453493fd1549014612d81db2b8615d42e6804100a2091c2a985a680a3076c2ba825b2b8644541e691230bfa498c19e84910082343c210861721f21b443be92852e3a506c2c382670c9a01f44d9840b07ee109c253922f071602ec1af811100ea0f64028805b19a2034c7af9291274d0f661ec873b0d6e1a8407690df1cb90f3615e91ec83b7096c87c8041079a448c2958d0f03b51436134930a879b096c02085fd0c9a5c741e6853b088a122428684aa8a77096c29d9114879b096c88a83cd0a774a14b8e893489d32d2455043618c9a489c06589c3015d062e804818b1f490a9698d90f880df32f46bd81f11b15010e32682a5038a00c2020c041055621b2020c041055221b2020c01b04b617f4326804117ee201c24d4041803601042fe8043019a1694037863106c214ea021c60529f6006c020825b0bfa193443685711f56048424d826916b610b4b89804306c2448c2748d3d06f25ba2302c25b0bfa1934308806f07b61812308c25b0bfa19341ee8605894e12142f386170959010612d85fd0c9a0d9488a90f9022e01040d0806f002a0f74313862f0bce5c4c3eb912306f2088c17792630922242425345cd83461dda2e2d6ff252d0c8e1f687a90646117c8a245c38e7e1d0485a87bd257516268ef937528d6083c2a98a1488332aac565815f13290c7e5e6831e852b146c6414163a852058a144cfdf1d2a0a547ce40f7824206e40ef82892bf6078c2b882af038e1a1c00c809b1ec6126c08c840b112e11dc07b8e6108323b9c0cd80d3205e14a41338c4c8ae306e4a0381df0b8615c40f195fb0512111c343812109361714145813b286609a42c445c58bf609a421682ff2ac61a6c5b68ac28b8706e431c81e32bf60a2434345b18c3243da2c4c61910c915c60dc940703c657ec1448819088e31f4343853b0c6217ec3564569891a09a424d4559832606247d2453b99c61ab220fc0d30a51078e30b81b903be111c40c82892bf614ec15d8121083e001c8c786d10cf2558c315864d052e18bc2ac849b02a6102c5fb82f3141e4dfc9178ca3133e394c76c909d03c6423220fc447051214ec15d864d0242126c2fd85e7083e18da2acc64d0242047424d80850bf6179a29dd5e125b101860308f3c818303043524529a60a0b2a283c359274d133675c8da502523ce225ec48510c911b6264962288d72b045578a9524e629ca233c3210e01112e0d482c721e62d8415b916d0b721f04365443fa1e61edc8c68b608863218c3e4870509ea45b42e2439585aa096430783948853117c30690e717be1d1c287967087a70fcc593421d8c3e19248ca867d214a376428d821c827b00fc364813d168654921d9d39300310dee4f280f1152d0d7e6969083068e425a1a6c2cf0bfd02be05785770f8d0d2e7df8fe503e636b21a1c3690c8a06b497f85710f150d062a4836b21e90cae3228cc482e3192c0b843298ba62a7a192c2d306810b46326865885131934659419f86961f120b3c64d068505060ef8c78826f077c3ce40f38c860d7a06fc12705a103763268b3c81a311d423b806e818b17445a940a981ea03e420180dd137d0226341839080e7161c0a040638b4a46ba00cc0f30512416403180192a2642ca031c01920aa018c8238e3d01123adc79b83b3025640f4b8e809b00e6112a031c0630032037c00c905501123adc71e80d308ce0d6482d4063803241540448eb71c7a034c07f8045085e41642189047015203a435c80632952476c0b3904e80c7022475b8e3d01a603fc05480e90d7a1d5c00c905500c611b2054c01920aa022475b8431208e10bc0cf95d880e7061c0c68fb91e123e2200cd05900e60064194904f01123adc71e80d301fe00dc79b83b32a1249dc04d83af01d2411c35c8325030e06347dc86d11f1101ce00c8329209e02241d980891d6e38f479b80c503d6034c07f804501d21ae435a812b0dd6) (q (ReplayFast.packedGroup 6 0x6c14c805f051a25e2033c3ef24961d743a0875f23721cac32f85f123ca0c2c9fe9597039a1f7c41085051039008e0aa803d009a0b0c010898b004626440338a17130d0b0e0ae802282ab0b0c01e804d00362a6455a83a30d0243c40aa8ab08747279c00d8ab506d60fbc24b8ab90ac2183c1d18a27137a171c1e6963b0f9a50821e6c4b9236a2aca1d1c61b00da0b3c938421f8aaa087a01ec3a314e600f41f795dd14390e8e01e8021009a29943408a17130a287453091d50fca3dbc8788a6f22da29ac2b19612807b006c0268a650c3600844c28a6f0e4629cc50b8b0100b2298401e894e83f3153451581f90a59017e00d805f15850b363a3874922ce1f2c23e850f22b9017e012805e82ab42e43af872b061631fc9fe404d892e01345528a6906d6006c55a81552d3e2ae20aac04d0586006c55a8011151629a42fb8497154a185c340885502a9013624b8021009a263424c898908be261463792730ebe26443958021004a243c4c2854d092e26341b5801b132a0f3c8d4404d8fca12641d1842f059a1a043fd924d22da1f3c0268a912d362a52026d24d231a1d9c8b687cf08be12c41e78acb0c1a10a48b2804d06421574ad542cd89320e8c0128497059a079c48e83bd94c6288419289e0859b43c424c83a3085e125c22f82cd0ff611ac939913b15790b3622f90f109320e8c1668a6b249a1d744f4874925ed0b3630b85fd10aa277497b82cd0e8d0e8e21784971512299c3f28aab22762abc00085d486cf01240228436869b14b451b4301804a243a161c021131d017e30c805e854f122c1ba423787b20f320ffc17b13d907b6177888905d507265ad911482bf1bfc153414f878615b41fe412f98aa1edcb0f85b70b724d1423f40f3a4ee053a010c49900421a0430b85f7004a057c07981c9056204bc50b84972c0e0d34490412f825e057c0e482b1004a125c4908a671512305c53c41c981e6057c01281c9124a2fb454641c981e6095c322812f0bee00843408617004a12dc0e491d503ae06a41618547029617fc37782cf282a1e220ebc919123a019c48d41c988f603cc15785f700421a0430b8025142e581c16785ff09d503ce0af85f700421a0430b8025039203cc492891910aa24720e4c021092e1a040e4809b004a2894580801b1a2107260128497144a2c0400d8248834f18cc1d140f382be008434081d703da14148e282cf01e62a3455e8a6b145242e4580875f12b61b84abd878481e70084340812f02be075c0f691c5059e141425b85f30a8e07245318a1d1602253c44389dd034e09540ff8a61142e299422f80f28393008434085f702be11ec30b81c910aa079a0f6ca6d151e0c0455d41d78c86057c01081d714c629ac50e85f507de2c0400d894f14de0ef44ee41d78c8611ec0af80210a9a0dac0e48b0103ce0c044ad85f507de27a40d3801b157a159434f41c994520c04510415f8042057634090f0825f00843408a8b025e05568788ab0825f125c5528a69004a0c044914021892e08dc0af812f004229a4558814b27fa103a010c3f9025e0d9c2b0823702be05740108155145100861fc8367025e158411b854102be008413381c90f9a1f24395877322ce075c1b583cf249659141c285c103960e1a0ebc26700420fe40af823706ce04bc0e487c922ce30a424c81ed2cf2079a0e4c025233a461cb6785bd0b760b3ca14816513ba15842a0864106d60f3c85883d103ae1dcc1c38f8703925912097c36707f2299c09787cd074b461c4f2412f82be2a9c0128c150eea4cdc097436786ce006c5554367846e057c00d8abd14de052c9fe9348846f057c0128497124208dc147c01b125108de01289250cc6009411b892282bf0fe4012801b02be24a4329802512460a6448c415f82be582c0af849904ce006c1fc83a526d2150433e801b26d21554012849703ce299c1e7913b051e186c02f8aa90c16469c02787cd2e2246ac1b38369111229e202fc55500bd0e961fc82670036009415782db2c2246f43e8858b22f229bc56190bb0749057e24c83f908322a2c0af89e680bf017ca6791e2883311ec133801b09de2a4420c89ec89df0fe414c8a6302be27721fcc2670047125c5578499152a008c00d83f9159513ae48c861d123905560aa814b27fa2872158c497154d0a3e54c8a97153e0a643fd428d8ace182c8b282b080bf13bca17914c80b71c344f2402180b6008432c405b80421a84012805f092e12a4255849903ce016c4918921124a08de8f2891880b7125c0f68ab10296016a0f6c4970ac21904012828f03da2a9c535836b079e0f443958773070a59140e581d300721e1a0f6c4970ac212dc11b87cd0eea1cac3b989f5236a2aa40f68a6c846f158487791a71155017e3508561046e017c3e690ef139d017e3508021051a08dc5148025122e1dd497c871b236a017a11bc4eb092e08da275d1bd0fa2162a11bc2db004a58443338ad7264a246204bc23709d500863508267004a144c35586a5012e008435891790f921c1424c8a212c222472010c5f718da15f48a684ad285e1ad401040978d4a144c350802504ce1ab404b86b118da15f48a684ad285e1ad621d951c812f1ab435286ab0a2617dc01286470972182c8bc87cb0f921c14146890904a6025a356c28d04ce00948a686a50d56144c35085f700421ac425c860b22f2) (ReplayFast.packedGroup 6 0x19c400e82ab167a025c4338933190a032c26a409784ba0aac59e8111003a09fc154826700be029c8d783df190a025c26a8a19079202cc06582a30d161a5400284d708ca104c0ca814d19f9029e1558b3d0552029caa683bb133e10847aa40a785ce0aac59e826706b6029c262832d09a90d6e034899f166e0d6c5a5819d09b60c1c48c828d0e72246a1adc0690cda04443458695000a3d5423281951e3a0d6a09bc6830c96009c155862b167a1894a8a95e70b060f7c058813705ed0ca631786250c96009c13f81cf05d62e6401f832900c21694ae3802318c22492194c359207108a61148596826f04dc0e7401b80360ca21d1c01b09d10e7e00d8568871b006cb9c4071803601c20c7c01b031d08c600d82308707006c2f14377803658e21acc01b0bc10d5600d9392867f006c5e7431f803626ca18bc01b0d650c0e00d87028603006c3b842fd803648c2174c01b165d0b0e00d88e28563006c2e5429980362afa147c01b111d0a3600d892a84cb006c538424f8036224a126c01b13dd091e00d8a068443006c4b0421f80362b1210bc01b165907e600d8b1883cf006c51741d780362a0a0eac01b14bd073600d8acc838b006c56441c38036265a0e0c01b093506de00d89388347006c49f419d8036156a0c3c01b163905be00d8a9282a3283c9bf83e0826f579c4cf4113817e2faa082c2630061031e0ca81871f81009e2448121018e18bc013849500360bcc03888671c1e2a2a070c64b080a0f5a063c4950242192c312937f062e319c18f40ad86ae0d6464440278242192c312862b01c61a9c05680270af2068c32580c70b42123c29b40c78af215fc110819d2256192c0e240ad8036068c013857900e24dfc341864b0c4a09945ad87a3063e073491e8537288616841758b99026d009e00d81a300e24dfc07086830b0e192c312862b0c5e0ba42659035207640dc1aa81131fbe031c0ca802704ca2d6c59f840516de3ac40228105015a54343648319196205bc81840ad8b0e15dc2b98b2b23963ecc81984e111021402013d03b206a4dfc507802f004e05440db85770ae602b48d6833f1b3a3ecc0fb9033071a25aa0dbc6c90632507c09b4151804e40ec7ef8195206a031c81b835526fe283c2c381c70aa654345b381e102a215cc05690f72e7e34840888e3303ee1bda089c01b0d060ba4038862f099640dc070903503464dfc507864b2502166c2d0956f022614dc7198f2d1d62093c06984af18ba4fcc61290308347283c0708c9f0346070c0e081b71a89070e325841c8383068c507864b04ca2d6c20287110062070412340e18c96167c2cc81d50a6e070c07081c5891a2d6a070c14501c1070e325859f0b32075429b81c50386048c0188405057e2d6a070c0e104c907569bf8371141e0f820e7c01b0d0d0736181840706ed063600d8ab682bb006c556415b832606347bf4155ad864a3c8c24067ac3e1efc3b987350a7a0f2ca0c90bd0b8220e202fc01b18bd016e00d8bd91599013600d83b2807b006c550402586d22e72011c023004a33740e78cce804b07540e98f7280473e0c7ef81d119e100860898b3c80370094010801b051d0086010802300360c02011c03d0d02008a01ec023007a49442fe801b002230cc0268025092e075c490404d804600f430f801b092e24bc545403d803601343274023803619dc011801b004a125c01089231242243c3f289191252009414c91e51249008e1cf801b8036125c24c8a8903ce0ef200dc023003615443429175092e00844c6401b8046125c55580230036582c0268025092e017c6888a9714ce28941e786450352016c0338a792dae0da401e8aa7155e46ac3e68bc080b70f3c24b8a17155e05543e6872b236a2aa43448aa724d60c1c1c181d300b5055624b8a1717822aba02fc0230036582c026849700be307c54b8a25142e2abc2b096450f2e42d45e0405f8046006cb05849700ce017c5334067892e158c53c405f87be125c5738541004a055412487fd06d228940d4806700be05741584155892e29e424b8155035228920aac369092e2b9c2a0803d00bf125c5128aaf0c8a013c38385bb2a9100f61b48541092e042c34080210c8a1abc4c682b10aaa45d200dc0230036017c01e40678a9a0f146038cea80bf009458084970d02188201ec01b00460134012849700422a5c5338b87154a2aac55789e5131a186c1e785610c1e087c87782b10f9a17c4185804f0eea1cacb9483828047019c01e81550046017c1b5815b039a1f9430d8ac7159627c41e782171582087c1928a3082b7019c01185fd007a0dac1f7804d0d02185c8ba8555090621543af89e915361a048ba851b24c6056c19281f882b7259c2ea4067804617f420584970c8e1864033825b10ca056c340857b257e46dc08e81191b4e0bf422284f082b7008c282803d02aa017c2fe840b02b607360268aa280cf00f40aa802300be01340338aa3007a055401180670a0a017c2fe840b02b707340ad8aca839b1554b1440678c3217f43409175238a155442a89e905ce0c94085405f809a017c0e683ef249645b43e7886b00ce1f9468e40678a0a186403341cd87de492c8b687cf23ca461c4f44067953e0b3c32f824d14b9017e1f7924b22da1f3c2fe840b0aaa0a648ba91a70d0a33b4561402380420554011803d10d6102c24b80671322))))) (q (q (q (ReplayFast.packedGroup 6 0xb3c30f840b038a29bc3f6899502e22314473419f838a04840bfcaab25be29ba097cab5038a17b4537925b0f7a1d248c289ec81730a7c22e8c4e813f186c43283eb090501ae30f867f0b065324024d277025d001630f867f019204bc4d380490c5e187ca64867f01924f24691800500d60ae419f40058b0614ac28d93c9259623148899497000a027c4058cbe813f27a448289ec80d7269c024862f0c3e19fc06493c90b0614ac28d809f0582444ca4b85e50546017434a8005020202e40cb803723c60d3c1a9813100d627a44f684f312ed04c609a88e8813f269c02493c90c3e532433f862f0192160c0388593044a111c0fe82ab013e345c138920a813f29e45408a1f013e075a024c61f0cfe160c223935f035e486c024412f9e66368409690388193067c0648446820f483ca2a8a64820324cca9782710d2903de74481f31a8103ce8d68cb702fd023e04786172c0e122498b408f811e185c64e867b0b0203ca04fc12f1282504c4a8408fa62e192420d95d3038101e644c8aa480c305740eb81e706da0882024d3c92992187caeb4047808e193432484cb1885011e0239287285201ec03c80cb019203dc93b86d900921f540bc8237008a32fc67c8fe503a62452024c6d9055e0ab413391230a56012402285a9046e33e479e8fe51d7a041c0e9841e808f1f54a848045008e015e4058605128d011e75e8f3d1fca0404648834d2032064c0f485a8808b3ad481c812b1e65000e001809124ce01e490d400380c2027c00182cf008a21bc09886c322ce483c42840038006024403096a7008e0ec4024c08f01b650a437d9188808f024403080db2d4e011ca148126808f01240238fc908d23fd400183b50b0a15f426785a31a0e3e540e887da8007024403096a70c9a000c02b804700920e841d3839b04de3f241068215231e086494291231c9e418c8108ca91f2a09d441182e127b10186090806107760ea4a64884305b6226a030c3bb01220ea4024906320720e842278335088201840b8833e8777462404843a981224624048864b008e01241ff808f250a1f54a4b82191f9e3c1c7d78fc90742113c19a8fcb003a12bc1d488148297070c146814b05310ee61f7860d08be12ca1d9d21b292e23cc4b841758a46146c0ba43a99c2e09c47da435d9fb2389474f8fe11f4a156413887ba86b705bc01e913b03190d5e1638928869b005c20e96a4868b073c00c432f924e264c164821e865b04743784245848a57ea194c44303810c568b3868d2d224912184c6550cae16cc95c42d98ce6148c16c85e505810b663398617063e17eca148167023a00c40ce8313291210b400080d8857304840e042b3851a246449092ed1249033630b83df0c92526406685a507c259dc8cd808306ba259424381c1094e1cdc07a8d26855708c44c642a58a7e0c22150c0191d6219cc75a427f8ade552a13ecb9b24b509ae15082b88473028c8a141299de239f40948d6a840706b416c856f274107e60a4939a833f17342234007a596001c0b140ad971a02b40cf909e83bb07740c641d98c5611320d1c5d305fa34449fc94548323179c22492af09b505ee279826b22b22e820a9c16d0ad6080a0a6c637002e18c209bd2ff0a59038e5fa8264818f1e3c12640bb837e4b3205ad55716b200b429896ae816716bc940863881530bbc891406382ae0ea2011c2ab002e1894315862f0046073c25584a91a66029c942806301520bac5cc88292dba0ee417b832f09aa033c2d084c913fe0d645dd84af188102a61cf886480c70ebc69381c0804f115c30084a6804718ac33986490552005c31280270046018c2f29123285201b4291819901c609f415240638046009c315866f0ce61a0c00b86250c5e018c0ff809780220702031c5e5055602a432482a904ce116c4ff80e32d4a148c08890f90902321c0b084c709a60704266840b00220d4c07686b90e7a13f428184df032a328436786da804718bc3158625002e0aac054864916b609fc088825f10ca009c33786730d060aa413381c108164c2c00889ed02f627fc291819d098e0c5426a96a500c60f7c1ce802280c7033c031824909be266a031c481190e0bdc07683570d721cf427e40238ce653244f6817b060e20241e08063004624dc49e81a3081224c2013c673002e189431592cb105219cc965862b055602a433786830c920aa413380170c4a18bc01385e501c6070408890f908162514008815316865a944f680b50e1e0a8c0bd86db0902321c26680c70d51009e33992cb118a18ac15580a90cde192400b86250c5e2d6c13f825f03be5a944ff831f26160bfc26084572219005e24a831f091a18ac31280270c9618bc0598097054e038c09b8b6f0242071c155826716b609fc08f825d003a005c0ef9515224e5c741738239068a321405d82a302221a54002866b191e06448b04137900e31d444140b38c5e009c04b864b0c4a18ac07180b3100e31d49c840b38242073c32582a71346132c1778b6f091a09fc0ef95091935025e24a8489012d029e1ed81d8812f009c31282a705520aac325862b0c5e12340908b3d16b609fc9c8825306521a0c04b8359126655347f08c8d03d6160c1a69515059e2d2c1598539033a46f4aae87c3170a195c0fc4097891a048401386250c96047c19486830c5e0aac3158b3d27222d6c15380e3026e) (ReplayFast.packedGroup 6 0x1ca848049299249a2024c22b094e014c024827b00ba1edc8c681072cbe2a92024c04900ba26340e1898b0812261202ec20d01ae0574126826505320ba44c040498f7e1edc3b9918d0452041c2af8aa8800f4b642e880070c6d009e08e81210066185c33f92d904c61794a14806300920ae406a80c50ef6009c8be91c300f6058a024c0330c2e19fc96c8263295631d2019c0332b86098c7dd918f2852018c08e812105b226ec18f81272ada07ba019c00500c62434110854100660b244a081210022255cafa89528067018c002890d0a82251c12494290c2e012433f8033097a096c03682830986068c144404980321604337804880672504110894f16aa04844ab4005800a07ac0d78033278654249af811901ea185c03182f700ba01640f58033000a09249658c1125b2018c25180012b510176a50899e806707ac00282490242185c019832910c900ce0f580050492542403a867326be046407a81c7182224cc15782b901d6040434a840b059651d4076400580c6036c116807503d6185c0028671006601740338c8d122a0bf4031902b00de248409287a3033a247426c8155123d01be17e80630a7a57d4907820722da00443e080d7121d019e03a80050ce6078a02ec2bb000900ce00282bb006600140f580db24ee018c03a86710ce608b430b81e31236245448f80a3019203c42768d4a8067018c03a80db045a00143268bf7006607ac93b867303c6246c05183cb07be372a019c18d14f62a2c090853d00f10016090861700ba19fca50806301b608b403a81eb000a323417e89211236019c2f787f52cb5001602e8033000a462202ec03301b601d432681d900ba01bc90d807f02c501be031822d03d60bf4490918910da5324487941312350176091849f01f500ce03180db03d6054c019942902f20604a99807b2792441417b858f0522321c095812d030900ce0a980db006650a40a981f702a6046408e812101b603dc037807500c608bc11686170c9a0abc08784a702721bc424080ff01a607a4294805d04ee18bc315812908ae06843bd80d8821f054c06d80f700de018c11784a30002076c087805d03d223fa0edc06301b6054c0378075190e163c17b802305e500ce019812b025a07c469c415383d6185c0a981eb00c6036c1169277250e0ebc251807b2852058ca998179123e245422c892682a7528493b40db80ea076c339815303d6018c06d84d7024209bc0f18fe103ba01a400681c083b7076c36d80dba50a04840e080db0c2e0bea0edc1eb0c2e193408e811924ee4a1c2c094a1075e0eb403e807b03b650a40b18031097e02141898317057e10ac2f341db83d649dc30b831f2941054e0318011057103264938153122901d60f58075019245540ff40c9811e185c03a86790a3645541678063112e032411881db043a05b411287012a720c8445381fb0146075c53e922309b2124c0f941fb80c615940fd86dd0dc61a4434691c10f420e4c10041db93be350c0ed4231a57e0d7c53f421d845a023c44b86170cf2146c8aa82cf02da089427195390b1e08740518849244629f210ed155043908962b287790efe1e0434691c10d2208e4100c1d72d8629d2064c08f0c2e01d433c852b0a364afc8aa82cf03d6018c53d8ab313ce028c0b682010dbe3234064911307be01646bc420198b654649118157065907ce0f5824900c614f4310809b0e2a0f2c18a873125e907be06a80c480eb185c03a85fd00c6219421c863080eb023c15d81eb0c2e193403180750136048410081ef17ee07020f7c2cf231207bc0e18975131a262c4c2945501e210d492c41ef8aca08340f980d7074609940ae94551a9e2eac29f875f03de0e1a0f9c7bd0f6e1bd48c6945506f627946a7825503e60a72106ca97007a041c89c80d68403185c0319277250e128c50780012d720c7a03ac08f2e3a4d7c90d8c11035e185c0318121278601d44cf84a300025ae40e041ffa31249dc49a4163a596058a0e9c2db086107462bb8520838b01c4155419f85c61a62001c0031949064687982b50a120802097c7e3039903660c8831080c704bc54881ff145a03642fe820d03a60714326825b2cfa1b0430380190c5e05244f6862505a20a5c0b383fb03320474891803100c6067c0e8850d16621efc183877517f1067e167820d003204bc33982a11c72414482b80f101de141a06cc1c5132a17bc0ff8a2d03a62b2c11287b7231a1efc8dc8735033e2ad44f6820d0bf603648c78a6f12be142c97f924b153e2a041f589fd236a0c843808ac2844b083432a81c483ff067c157820d038a27b40ff825925e108360cf812f038a083415782c515220d5c1188327157a4bb4537420d841a28b4097861715222ad44f6822512be09c4398877904ea2a7c53792ff150246d42518ac308ce139a13ac2710e8e1bcc4f6895f05ba04bc548819f07e6185407892f7086e117419085fb2a66124414d4271833e0df40e24225838a067cae489950bde29bc999925a841b074c56541fd8d260fc20e9c9ed033e07148f3915314dd07460e2935715f1067e5558495025e2a420bfd6bd23cd04be0e2817f033e07142f6812f15964c9c4f6860f26de4c7a097c12f153e067c51681c50bda0744494851913d9074655a81c50bda127c537925b0f7e1cac2a481d11502267c1ef94f12546104c72941d1a992)) (q (ReplayFast.packedGroup 6 0x50e402e85c92bce5c74250822f000a0f0403884f880bb016411784a107821604a1c849502360dc408f96b10c9609042ec95e72e3a038c37d813f028a077c1d5955d00b9038e02c801d048217641e084a10b0250e4af3971d059e094c1178005092a038c0388fe10b1a0c0c5138cdf2541038e1178001000a0f041e780e310cd090632586170bcd007630b822f00b212841e084950bfa091c1b8811f2d62533c325801d104a0902123c22f0bae0ffc120c001029908fe54583cf14c5016602c822e8227028c18c40bf83c618641908433029900de01b80bf063a044a11ac1d704ca009411041b7a9824f9a0c8d509004d02e6563918713d5023e0db808f0c2a02e42f490ec811f093404782cf03220abc163829b122906de928808f055e0b9c8aa82cf0c92299411a81b7048d08d6157808f059e0d04163829b123d06de12c832504d606dc0d2824081730fcc04782cf04b251643798747148202e497b42338abe12e429f836b079e483c3af872b0ee60e1cb1d959d2c8a16440d681b309ee50020e2c2c5038908be24481848327526407c402b805605f20afc19302bd08ae89b94b3076907d617f82748357173c2f285d707ee48ba0c5c0eb053d04e60eb83c504c904c60988be081b70afc00340678952009e06d8c9a800f06e411f81b9048a046407a807900ce001c0138c752d11032e63a8bf6804f11cc977400780ce06e41228121000e03440e0400780f2019c062864d142a048408e80f50196189409c85e504c20bc40f98027000e00ea09cc0f50c9a0e7c5ad40cb80f203d4ad49688818301e414181cf05220a2a057c0c50c9a02bc14f8248816f49dc0f592690fb2499c06592ef0c5e04e405b810f102204247cd80910356062c7ec8e9f1fea3ff46738fa505260302084c1090c7a3c9a0c5c2350dd249d40c590a3211a325c811418b8e4a0d2484c413981223f9479e906719f241cc31e80350e49035693380cb24d249dc256845d059e035406c82910546014c27d9117008a2dcc491892512360a3448c85eb2545035625680d5056d00ee256803b01b71fa45e540d58c4603fc06a949701fe0c7c33f858324ee535c33a403b895a326a004c00901b6455449a83a1074e0e6c09c808305d600ec15c40e980e2006201dc3a1074e0e6c01d822f0272338c904409b821a10b2004c06301b624d406d915505d60bbc0df81eb020a034c11583a107364e040a9820d283e0b7431382b90bba102c3ec8cd51a2a00245d7818a801304440fa809b0dda08cc37486e70d6e176c04c800901d2393472f42dd81b6455416e42e598d212fa16ec10505d60c3409082e50c5a0b72172c6310bf6070206dd1d701b50afe00280fe81b7036c00b80970459036e07a82eb0c4a18ac00b80db057e179c0cc81c081b718ac31280db01d603d429b837306de009c16ec39f0bcd043613481c0821304340848e0285b30efc13783b4859b0ffcb0b84508393004407a826903910906062807904810b2e325826305450846306845f059a467a105c2ef0422082a064c0c9000b161c00242ad8b0e0eca053c5870689018e0538062816702cc031405180a2018a122c24500c50aae3ee806285471d340314295852a018a020c04100c5022604480628087010c03142a1935a018a14fc36100c50a762368062815f02bc031413d827a018a14dc7e100c50a46364806285131fc40314283872e018a13dc58718b109e65e2806284ef465c031424b8496018a13ad6bb00c509c65ea806283a3074403142639786018a124ccc300c5002e005806284872dec03142418b5a018a11fd5fb00c508f668780628473539c031423198ae018a117c58716e108b62c382f284571674031422995d6018a112cc9f00c508765b48062841b2d8c0314207ac46018a102c23f00c5080656a806283ff114c03141fbabfe018a0fbc7d700c507ce1f48062807f00fc03141f186f2018a0f7c33300c5078e46c806283b746ec03141d987ca018a0e7d63700c506be4e18062834720cc03141a19346018a0cec76b00c50616a7d8062830354440314163aa1a018a0a9d4c500c504e62c393d4825b487c0314129a47a018a092d1ed00c5048e9038062821f1df403141058a4e018a07fc587039d03de120806281eb1a0c03140ed8b42018a075c59f00c5036e2cc806281b315e403140d38aee018a064c57500c503162a980628147153c0314079847a018a03ac5a500c501be1ee806280d30f6c03140678486018a02ec5870339014e2d580628037169c031400d8b5e018a003cba308ae0cd4255400580360484002894f12ae0884003800d035e4d7c03193c312b20f3cb82966702321da422e80f5096a1084339971d19a1009e1308104801b0484006801b85ca001a006c0050382009c00d806301360034008800700a619cc26b826f040a01a40ee40538c2e17ec0b3928305f5009e03180050382078ca038011004e128c4ab8221129e25544a19258804f009c031401b80c634448158c8d05fa251c48683cf2cce495c96f845d12a60044b2d80d70bde0b2412a94130f7e1edc425801b12a21cac59983eb07ce2572024c2530ba256bc13c40339a4603ea003c12100664b2c0028063000e16042c1802792a208844a0941312ad001e090803300c6009c30b867f28524b64131811d0062094c96586170572035406283070626) (ReplayFast.packedGroup 6 0x480486a871b0676288a01cc0390042185c02580130cb6013c16795e7004a127c035404f8096004c32d87b721c61efc3b9872b003a013a045c0010c6d013e29e8793056a0e2428885170366596411340258f7a004c2f68a7707da0cac4ef4021803e1254025838b29ae00941e283690ac6004c29e915b27c21efc395877301ce0e148c983070042001407f8ac118d6211c0e5920112590086012801307aa14f49f087bf0ee6464c0ca872b01ce0c1c1e28369070a456c0278ab1144e480401083590071013e00983d50a7a4f843df87732326065439580e7078a0da41c282a50e6a456c59c804f004204dc518404f832a158c25c84ff0f061c844b49404804b0da42b180130a7a18fc5458a95000a2884012827d10fa16d42f58cdf0f2e1e2454681a9118a2472012ca21002614f402787bf0ee600948c9404fa4b62e8432b8cdf151a231402f4025832a0f141b480130a7a1cac073838506a6008425b84b909760c3cad8871c80430da42b1853d0c7e58ec423808d0819007e02580130a7a197c2b080ff003e0e2c1b483c529ae31ac11d872b0ee6211c0128385232630d404581cb2cad007e0098561092a012c29e80211516217c42d823f14ea02e4543915d04da183462987cd0f9616e42f7804f003e030c3b986f527ee27845ab82e1148102e632f80ff0242127417582ad056d008632f804b002617b494b87b7216a008409080c706762e643f580b8818f277ca108a1e816301c405340218096004c94b87b7216a1584b4d80b10cc1004e01081cd002600f4b4d87c922ce012c063835a81931cbc57f863080270324066815d00420734009887302dd033601080c901fe04841759075093a03da064c02107060732010c65f0041031e24a80608027004c05ec0ff0721004e00280128043001401040b18c1e278a050c237218901de03b8c230d262bc203bca31089624b403b838d118a1a5a03bc43f00ed026694d82e10d26036c8b1916d0f82031c184409781ea2abc0ae8ae50f961f2437a868d013226340508a2505b6025c6248aa91242043c02e816913ca4c0454b40a181ea2abc57287c90d1a02644c6815d0c9a096c06d89210a964f840e48a88813305742f7925b0095025e2b382db03ca30648bc8921131a1f24462868d2ca1008601081cc80cb12540b74061807a49340ae4021831a079c01084950042004c000806100ca535c07c84a1074600d476f406180420074009806100e6000401a906480e70b4c126406180420074009824d00c219cc01e80f123123b62030c001214200d601e845f02dd00860ae8013007a093402580210a5a0fcc1b5853f0c2a06341e7924d16fe1d7c3ae918d21621cac37a87490ece00d405e838106ce12c41a8846304b2185416990ed07a61454520818904e604c2010c04b249a1d8c8de8300802701cca6b81390042004c025853f00c257b400b849f204501ce01082e72991008600980990142025c0098099094602840398303004101ce03984e70381008605084a324a21924811862b004101ce032822d00e6105a050d4c9059e128c928861f002e0b3419a817100e215c204cc04b0132127c0eb83690272042c29f815d23621d7c3958381060e52240e040998272004c93094d70c92408c31580170043008452a81c08027012c009801d093e0264a6b80a1021619140eb818d049a158c12c849502de02c4038904a816309341ff849f0c3e17f40b889fd06720be41908e53043e41f4a02841508224c3c39940a18132535c009849f023e007405881d7176e088204cc013003a0324173811b067612541ff849f0c3e1924025825102de087c1668689066a533c14c81710bf2155c3a987e68027012c00981e7236a06340ae8233043d004e064804b0a7e018409c82cf009614fc0f5810b049e0a3c0eb815d049a0da42b191b1064a09643af876304d61cac39a8773036206ccace8381071e028404c8ca705ea1a8c2ca801322e203bc1fa869c8193187c025853f299204e4a6b81e703ae063406483690442160ca08815d236208cc3af83e3043d032616b8c3d0685012e13280c9143a012c48c80cd14c617b428c89dc819b012c0648a1d1232112c09f404b809627740648a1d130a03342f7853d05a64aa2025c0cd0bfa0044462804b0bca277453180cd028a29cc0838a67168a29940aa8a68809729ac066801114c60514539810714ce19242fe86170bce097412f89dd009629b453481552a66299408f8bbe820f2cec066404b819a051453980c9143a184c4488a67003a5b0c8ac804a819b051453980c9143a08bc533844b123203d414d40c9828a0324539800501ea3eea064c0c9028a29cc5338005045d03264a78145020e29cc48c801b800a032415580c5030a03d4103801b07320332083d1d3028a29cc5308005020e4b3c0ec8a6a820f051453980050f6e46340c284a3020d05160a2826513ba479c090869314cd056603c864d03424efc0dc824504f202bc0fb82a0828b277450e8265028a312c4c2414593ba28741328145058e0e520a2c2d504ca24644628a6b0bd6150c9b9413f892a299a02ec1b5018a01e40f08159258e0914239805d02fa0bac0e7405d8bfa07bc08784d500b903dea6b813920d5038e19891b508f1033e30c814c80bb18dc2d88c3e80b303dc067401d803a173c123401d803a016425083c10b02))) (q (q (ReplayFast.packedGroup 6 0x3af2014c00101a61934005819d10da45ec29b401f85320ae4008845d03ce00040098645039a00f41f6860d014a1d140a4825304ae0a1c0e140118c5e004200ec48d02d5006e0c683230079004608b809500360c7c008804a8027004c092401b822e5332009c01b003a004c000861701ea05dc000822f01ea3eec14d81eb030a129c025852d011e00a430b81d9003e2a24015865b0f7a1d0454b926d154d00ae000822f02b900a65ed815c803f11dc23a8205001a018c36a401d800203d400d8fbb0536013200dc001045e002417340138002061407a822f094e012c00d80130a75006e000822f0011004e0478aa480130704001c0010012129c005818500360bbc00992a503c600a40df864d003a0474ab68003008208740a88638800700040c282ef035e028c15d81110096000c0f8840b00b224cc00f802f063202b404080830056090c02880b2805719ac34a8001052a135c66a90fb02b600da00fc001035e028c15d82cf030a00149cb8165003e323a014c5fb0066037401687370102044c0d7401d8012007403e9266803b000400d80050012129c0f8809d002634bc1488319005200bc055807b02c2335415940138bf6000400484a70016004c216401b8002002400584a7030a007495281e32312009c00d80bb24d249dc03d8277285205f2009c18504d100260058013001200761349440801300740058009002612a4000802b0c9a00c401c82d100a100c608e80308073034c29a813d03e900c6a1482c102321764093877b04e900ae005801304d100760058009002612a42fd8001003a0bbc9f38039085a44dc100820f076d00760058009002612a400e80390c9a0004177800b006200aa01cc2ef0002082c0878219030100c6312937f0a1a108c200402b81a617ec125820f0522080411581ab0859007600080d30bf6002c028823d107a4dfc115809a802700042fd8012801317ec00580010012004e30b80f50c610026000800b0952004c00e80750c72503c0048026803b004c254840b003a00ac26b80092a5e040471f86948057000406985fb0c9a0bbc63880f901f606fc111861900fe00aa00ed18900cd004e25480010bf6002c0c5829f0a4618c431c85d9281e0024160400b800a000400980d3003a049415c847708ea4bbc2548119023a019c012800b031609bc14f80150ca2489c0a9817505c9009610281908017000408e8119024a034c148822904ea0c840229429008e00c49b2800b066e05940b4832f19aa139449640219812057200fc14b18124d445ca401d8002007407a86230c52193415d810d0bcd007600980050c9a0004028801d003e12a41ce861703b23eec0f180f3038217ec0d38147023a021419e401f8026000400e818500de01a400281c1081611dc068842505de4bbc0108d25030607ac004809102121f6401282190ca20d7493a801f06a60d1c84c401fa08240740cd8e46803b0004009801d030a07440e08477003e0bba00ec4a9084e0702009c00500260704253801d0002009404e8b810019009615e8001030a4bbc23a847700a224cc01084d705de036411181f7298e323c02a952e8043000410282ee803f0814006401da5de129c15b80138026070200dd26700cd004e00084a70c9a1e5400980f500ce035405b4013800203d431486230c9a09a418685e68023421c68a837f2149001e20d81c0800b006c0dc8001048a00140f984ab0022001c18692670a5e4a140134011823225ec06d81b900020914057815905de009a002c0012d12001c0ac40018096004c000801d0022007c002802112fa4ccc06b40218026012c000801d0022007c00281c516ea1edc8c693248003007c0098001003a0d2c2f78011000a28945e4804b13ca496c3db90e305a64bca00fc013004a008400f800100961eb4544834b1242432c3db90b5074900960258001155e007c54a8021125a004c008899921961edc8c6924d017a2a8a010c01f0002012c009802100222a243d68a94804300840128ac1096e007c54a85fb00960004557801313321aec4f8825500722a8c23780ff18e500e631f83f30c2a4a249264025802600040124021802600040108025809600942f787ad131900960098001009616fc3d689e4804300040258aaf002626642f7836b0c7e27c412a802501fe0082012c6090c32186c5638aa309720fcc944847c8043155c911401f881600760e080018242008400f84950096004c00080ff15722a1454a96c30f7a1d0400e8ac702f62b0405880a7118a016a00eca9515720cec1988619154649b456085f9019100060108495004a29d41b884a10b022884545864b0096004ca8a82cf00020cec547811b02f62a3426c82530266247458387b117e61c42000c021092a009453a8581094254541678a2110b6217c545801d0096004c29e8a870002337c4c4807104ae230c36288170fa61ee409985110f32118c230813504fa1974b224001892a00840128a75000212848aa8017010d0096010804b092a00e4038804f0026287c163891b29ae14f49f0801d00d631acaf6802480d7008400980170096231453e81f90501013e009853d27c21efc39585fd003a1604250827b0c2e455400b804f104a05c2027c617011500e602580130cb61f0434787bf0ee61cac00e8021092a14f401c8a270a5a287c2b28bb10b0212842c8891704f6) (ReplayFast.packedGroup 6 0x78c13a801f08be006200fc00913d2183c53e87f9001d006e63191248027012c0008129060e102c00494cf03c6004c00cc03d0b8a2a72009c009140a003c22f83ed0026021c00440138bda170c96d400d8bda4742004c00100a6000c0048081001a006432680050076004c02782c9009601ec92c802500b217ec237861b17ee0984024802f004d004e009804a80330024040803700a5004e001800901020034029925b06d649643db8059231a027c9928060801b000402985b70bd617b42f78027004a013c01f8157064e012c015805b0c220b42004c009000200341b8864b00a60484030804b24b61edc871806f0a3200ec10681a508e10036019800900960004029800f0a92496c3df872b092a53c40128307061604a4013400980a617b424a80248007000c009800c80070004004800306e2192c00d81a1092a0c7c00c805b16fa01da00dc00900d6015c83a80138912000a004c1210007007c0e083910005001e9ab850b0f6e0204512820312ad000e00180670025000e00380090005001e00080d3038217ec08280c50062068403c812300ea054ca5940038032000c01b8bda8007000400d801f01a60414003845d0006186c0ff807d0bf601341fb8635060a0f1a03ec0010036007c001812d0096014c0ae821f0dae05ba001c01b0382006c033800300a60e0c03bc04120e9001e00d805302ba001c02581c1009a00f41c18bf0809b00042fd81050c362e3c52a40078036057400f8067000e10f400080d308de07fc0b7829924e6012a003c01b00ce013463b8006809b006c033815d00a631dc7718f5f025621cc838816f00ee2fda014c7c922ce00a201ac1d303cd007e031800c80370134029800f038617f424a816f003601f401e8035003e0fb441e8087843e09342b38c4480fb186c1ff8121093a01f402a90748037000424a816f009601340e18053001e00340eb82890ada0f0c1b4821f0972182c00d861b07fe048403e824d03ce4c4433487cd044255c4165828c809b021c0e3826702420132043c28d0002099c029812100e2079c12b851d03b6088203ac075085901a6090800480630004237806908ee00c2034c069001901ce2a493510c1a4c7c5128bdb0bd62f244628aa680ab0ac40398054810b3ec404040138026028202ec01300b9020e00980a88103004c557405b8026016a03fc013173101f6009840080f7004c097407780260c3203ac01304d101be00989f080d7004c176406980261292033c0130951018e00984aa80c3004c518405980262a8a02ac01303a9014e00981cc809f004c4cc403b802624b2013c013158100960098a94801b013c01d8001004a009c934800c804b0094028c49505720102012c013001e00ec4b8804f0382295423b847500120bac00080250019013e01d800f292e25c201dc04f292e013c1b294ff007611bc30d80271266004c0e082b907fe1004038404f807601440b9804e80a352640008105167a17f42fd81c1057203a2027ccb5107a18ea01dc013009e064c5c0803b05720baa027c0130326125400482eb1702009a023c01305dd010600982ea806f004c03b403380262a12016c3eb252e1ef47bb93e6803b004c175864b0002036402e82630181003e000802d0026586c00e8121001d00760098ab90c1e279a007c013001e263c5138257067e06342f792b11571003e009801d0242289c2fe8ab9031a000416d8495151617b4019880700ba094c00789228067004c24a8a8b15320fb455c860d031a17b40908a2705b617f4325863f0002279c17580f104b24c4c5598619017e31c43a38b970f4900764f389590002010400989591572007454c819f0f961bd401993010242289a00ec01312b22ae4019864b00020ffc01b8121144e279c0d6861b06ea011c3d78a7b01a6127400e833505b1011e4f38959000201060b4816d021e2aca01cc0c50c96034c0dd849d01be1254670403780262ae44ac82e3031a263c01b879f144d00de0908033802606345528ab903fa2562018c0c501a6048c14e402d805a00240188aa5144e2a6418d89e6805b00b45458031031a00cc01c800503ba00da01cc33f006f0394552403380662a941f795dd144d00ce30d800510ca0fac55285ed124657dc23f403180262ae2016c46f13ce0fdc2fd861b154a00b4326800510ca2fdc4918261009600bc01896e1031900c6009821713820124594402f807e32c4b55402d944e2a94009804b0f662ae2015d3572272492a00ac0010c0600aa009c01500020224009402b83f64a9411c402980c2012a00ac001045e0702008c0110002034c63190eb005200b4977802b004e4a1c00a829102c60894aac911705720a041aa8044802b00040098027250e07ac314862301d61944913818b002a078c07e802f043a27fc10a81bd04362e64070901904ce0d743ec815e805f14cc325955908b605f2015c02d0002034c009802f06c61be4aaf802a805f0004009802f01d6063c0f6402f800204a4016802918c6034c311801102c6014c28f81c1091a0484109828506aa0502016c00100261224254402b81d607b2014c31f000201d40768c630c52188c01580290b1209c41188009105100ae06986290c46045407180b48053009c0c88209136a070200fc04b0022318c000801f014600fc09489a100520d8c23c811500262e64175831f0746)) (q (ReplayFast.packedGroup 5 0x2f6c0048013144a27944ab827f12410036006804100fe001c00180050c3618bc00b82a900c6310c14b845508060062006c001008201fc00580070bfa001430d8cfb0c6e217422e897b003610ec0f1800f0012012c0a78a7f001a29d200dd03920e6406475e8197020607a47204019808201fc03196a51935002e0018005000e002c00a8055008200640e0861b19f625340118c428033000c00280070bbe097c00c846f19f6032c0118a548033002c0028007038200562fe861b167e127412e821b066a0b32008c001000e17f400180050c36231402e80930022005c59f885d0071004600388c5000600140e08cfb004633d2005c001000a001c005805d0096002400781d7078608d2005c00903ce075c126828d035215b43d54007800e004400580711449002e008800b001200140018015002e33ec510817f139d0056008800714490046005800905b607145fe84dd0f6e4d5c4c2400b8012079c003800b000a0b0c28e815d049a088434d801d0519002e038815c800f00dc01a8008800b001400880090052479c12640058002006400180110012002c0038005152e025c4ab89210c1a15bc33087c90d1a432c4c682d10332020a003c0010096002c008800900062a5c04b801500e6001a00ac001012e0212005c04b0012000c92b91530cc215bc9a882cf234e006c005895d26ca0262005c001002200249a8801b001600642fd81e3002a0bfc03a4015800218642fd8167021e028c094803f002a0c4c09d804280370044009805680330004004804b0032006c685915325be495c85f91a70bd217ac5478a8d0c32068a00dc00100220064025800900062a2454b809712ae4a5c30693e480330044004800f009600f40b7815d04220ee40958bf0802700040018037012d004602584950242004c2a480110012149400c807100be23144f08c99151900669ab87b7216a13749ac8a4480270194008c121008200448c4807109120112008c1210006003c2058013009617f4004801b00fe004400f86650f961f243a087490d1a4a5c067802524da0062012c9e9230a061a00fc6090299006e00080030c96009420580130bfa005c00f8619021e0dd42f3801b028605e40d08212803f192c0128013009617f40048641140a007c2f885450616009c0a4802b0bce094c0a6845d0e8a0fb400c402b8006005c2ec8286804f2c34268805524060dda012c40b0006005c013802527ce0044b4e40278bae0a9a012c4850049007e0078009003e117c0c38afb0bda1d0a012c0130816527c0258003002e04840288027004a17c4185802d00aa417a013c4050006005c0db801127cd0096000800f0012) (q (ReplayFast.packedGroup 2 0x24023806c80130004004800b001a000c04b8957001e001c03489210a96263401085ef05be2792006c00f001a4a6c004400f80120034005815d09ea45b4907804a801b00241c18003000a186c00382cf00da002400580990002025c3a5400b8242001e0028007001a01fc00a800b001a0024008929b0016) (ReplayFast.packedGroup 0 0x4001800b000a001c30d800d012e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31486 : (runProg 6 (evenMask 217) (s31486,get4 s31486 0) p31486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h77 h78 h91 h96 h102 h110 h112 h116 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u80 := (R u110 (R u78 (R u77 Z682 77) 78) 110)
  have u74 := (R u110 (R u78 (R u77 Z685 77) 78) 110)
  have u70 := (R u110 (R u78 (R u77 Z687 77) 78) 110)
  have u94 := (R u110 (R u78 (R u77 Z688 77) 78) 110)
  have u79 := (R u15 Z705 15)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31486 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4236,(R Z7677 u64 64),(R u1 Z8 1)⟩,⟨Z1154,(R Z5473 u91 91),Z1154,Z1154⟩,⟨(R u121 Z2123 121),(R Z6454 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2979 121),(R (R Z7077 u74 74) u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4449 u32 32) u96 96),(R Z7809 u47 47),(R u68 Z172 68)⟩,⟨(R (R Z1335 u74 74) u94 94),(R (R Z5604 u32 32) u96 96),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R Z6716 u70 70) u80 80),(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47)⟩,⟨(R u124 Z3291 124),Z7209,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4696,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1700 65),(R Z5737 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2691 u60 60),(R (R Z6862 u64 64) u70 70),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3586,(R Z7414 u80 80),Z3586,Z3586⟩⟩,⟨⟨(R Z969 u91 91),Z5336,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1945 u46 46),(R Z6146 u74 74),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2846 117),(R Z6972 u94 94),(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3792,(R Z7520 u116 116),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4299,(R Z7715 u47 47),(R u65 Z26 65)⟩,⟨Z1177,(R (R Z5511 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2164,(R Z6541 u94 94),Z2164,Z2164⟩,⟨(R u121 Z3039 121),(R Z7112 u74 74),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4484 u102 102),(R Z7836 u64 64),(R u15 Z290 15)⟩,⟨(R Z1415 u32 32),(R (R Z5623 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2441,(R (R Z6741 u70 70) u74 74),Z2441,Z2441⟩,⟨Z3373,(R Z7236 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u78 (R u77 Z635 77) 78),(R (R Z5119 u32 32) u96 96),(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,⟨Z1765,(R Z5817 u112 112),Z1765,Z1765⟩,⟨(R u117 Z2740 117),(R Z6889 u74 74),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3642,(R Z7436 u80 80),Z3642,Z3642⟩⟩,⟨⟨(R u68 Z1010 68),(R Z5357 u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2010,Z6213,Z2010,Z2010⟩,⟨Z2900,(R (R Z6998 u47 47) u94 94),Z2900,Z2900⟩,⟨Z3832,Z7572,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4370 u32 32) u96 96),(R (R Z7745 u47 47) u94 94),Z88⟩,⟨Z1218,Z5538,Z1218,Z1218⟩,⟨Z2224,Z6584,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7142 u47 47) u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4560,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1495 u94 94),(R (R Z5642 u32 32) u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6782 u70 70) u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3430,(R Z7264 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5195 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1815,(R Z5978 u70 70),Z1815,Z1815⟩,⟨(R u53 Z2757 53),Z6908,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3710,(R (R Z7460 u64 64) u80 80),Z3710,Z3710⟩⟩,⟨⟨(R u117 Z1065 117),(R Z5402 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2030,(R Z6326 u80 80),Z2030,Z2030⟩,⟨(R u57 Z2926 57),Z7017,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3878,(R Z7603 u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4432 u32 32) u96 96),Z7777,(R u4 Z156 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5587 u32 32) u96 96) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2247,(R Z6652 u64 64),Z2247,Z2247⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R (R Z7171 u47 47) u64 64) u74 74),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4626,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u15 Z1572 15),(R Z5679 u102 102),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2623,(R Z6822 u70 70),Z2623,Z2623⟩,⟨Z3540,(R Z7285 u116 116),Z3540,Z3540⟩⟩,⟨⟨Z913,(R (R Z5245 u32 32) u96 96),Z913,Z913⟩,⟨(R u68 Z1857 68),Z6070,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2808 53),(R (R Z6943 u47 47) u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3739,(R (R (R Z7486 u47 47) u80 80) u116 116),Z3739,Z3739⟩⟩,⟨⟨(R Z1124 u94 94),(R (R (R Z5433 u32 32) u91 91) u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z6400 u64 64),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u121 Z2942 121),(R Z7042 u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z4150,(R (R Z7649 u47 47) u94 94),Z4150,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4262 u32 32) u96 96),(R (R Z7685 u47 47) u116 116),(R u1 Z12 1)⟩,⟨Z1158,(R (R Z5481 u91 91) u112 112),Z1158,Z1158⟩,⟨Z2131,(R Z6486 u116 116),Z2131,Z2131⟩,⟨Z2999,(R Z7083 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4454 u32 32) u96 96),(R (R Z7817 u64 64) u116 116),(R u1 Z176 1)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z5609 u32 32) u96 96),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R u110 (R u77 Z2325 77) 110),(R Z6723 u70 70),(R u110 (R u77 Z2325 77) 110),(R u110 (R u77 Z2325 77) 110)⟩,⟨Z3317,Z7218,Z3317,Z3317⟩⟩,⟨⟨(R u4 Z560 4),Z4719,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1723,Z5755,Z1723,Z1723⟩,⟨(R u53 Z2725 53),(R Z6869 u70 70),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3594,(R (R Z7421 u80 80) u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5342 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1950 u46 46),(R (R Z6168 u64 64) u74 74),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2865,Z6977,Z2865,Z2865⟩,⟨Z3801,(R (R Z7530 u64 64) u94 94),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7724 u47 47),(R u65 Z30 65)⟩,⟨Z1181,(R (R Z5515 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2176,(R Z6546 u94 94),Z2176,Z2176⟩,⟨(R u124 Z3090 124),(R (R Z7117 u64 64) u74 74),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4492 u102 102),(R (R Z7846 u47 47) u116 116),(R Z328 u79 79)⟩,⟨(R u124 Z1435 124),(R (R Z5627 u32 32) u96 96),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2450 u79 79) u112 112),(R (R Z6749 u70 70) u80 80),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3380,Z7242,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z5123 u32 32) u96 96),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1789,(R Z5842 u112 112),Z1789,Z1789⟩,⟨(R u117 Z2744 117),(R Z6893 u74 74),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3671,(R (R Z7442 u80 80) u116 116),Z3671,Z3671⟩⟩,⟨⟨(R u53 Z1032 53),Z5369,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2014,(R Z6226 u116 116),Z2014,Z2014⟩,⟨(R Z2907 u116 116),Z7003,(R Z2907 u116 116),(R Z2907 u116 116)⟩,⟨Z3839,(R Z7577 u64 64),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4390,(R Z7754 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1230 u96 96),Z5549,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2232,Z6602,Z2232,Z2232⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7150 u74 74) u116 116),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4574,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1518,(R (R Z5648 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2576,(R (R (R Z6790 u47 47) u70 70) u80 80),Z2576,Z2576⟩,⟨Z3471,(R Z7269 u47 47),Z3471,Z3471⟩⟩,⟨⟨Z864,(R Z5214 u91 91),Z864,Z864⟩,⟨(R u4 Z1825 4),(R (R Z5990 u70 70) u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2761 53),Z6912,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3719,(R (R Z7466 u80 80) u116 116),Z3719,Z3719⟩⟩,⟨⟨Z1078,Z5413,Z1078,Z1078⟩,⟨Z2036,(R (R Z6346 u64 64) u80 80),Z2036,Z2036⟩,⟨(R u121 Z2930 121),Z7022,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3882,(R Z7615 u47 47),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4436 u32 32) u96 96),(R Z7785 u116 116),(R u68 Z160 68)⟩,⟨Z1293,(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112),Z1293,Z1293⟩,⟨(R Z2266 u60 60),(R Z6666 u116 116),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3237 u47 47),(R Z7191 u80 80),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z462 u14 14),Z4642,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5686 u102 102),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2659,(R (R Z6828 u64 64) u70 70),Z2659,Z2659⟩,⟨Z3547,(R (R Z7292 u64 64) u116 116),Z3547,Z3547⟩⟩,⟨⟨Z917,(R Z5261 u112 112),Z917,Z917⟩,⟨(R u53 Z1874 53),Z6082,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2818 53),Z6948,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3759,Z7495,Z3759,Z3759⟩⟩,⟨⟨(R (R Z1128 u70 70) u94 94),(R (R (R Z5437 u32 32) u91 91) u96 96),(R (R Z1128 u70 70) u94 94),(R (R Z1128 u70 70) u94 94)⟩,⟨(R (R Z2082 u102 102) u112 112),Z6414,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z2946,(R Z7047 u74 74),Z2946,Z2946⟩,⟨Z4166,Z7660,Z4166,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4274,(R Z7691 u94 94),(R u1 Z16 1)⟩,⟨Z1164,(R (R Z5488 u91 91) u112 112),Z1164,Z1164⟩,⟨Z2145,(R Z6492 u64 64),Z2145,Z2145⟩,⟨(R u57 Z3013 57),(R (R Z7094 u64 64) u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4462 u32 32) u96 96),(R Z7822 u64 64),(R u65 Z213 65)⟩,⟨Z1347,(R (R Z5613 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u77 Z2334 77),(R (R Z6728 u47 47) u70 70),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3339,(R Z7226 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z566 4),(R Z5076 u102 102),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1738,Z5790,Z1738,Z1738⟩,⟨(R u53 Z2729 53),(R (R Z6876 u70 70) u116 116),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3603,(R Z7425 u80 80),Z3603,Z3603⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5346 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2000,Z6190,Z2000,Z2000⟩,⟨(R Z2880 u64 64),Z6983,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3808,(R Z7545 u64 64),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4334 u91 91),(R Z7733 u94 94),(R u65 Z34 65)⟩,⟨(R Z1203 u32 32),(R (R Z5520 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2198,(R (R Z6561 u94 94) u116 116),Z2198,Z2198⟩,⟨(R u124 (R Z3099 u116 116) 124),(R (R Z7127 u64 64) u74 74),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4508 u102 102),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1469,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1469,Z1469⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6753 u70 70),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3410,(R Z7248 u94 94),Z3410,Z3410⟩⟩,⟨⟨(R (R u15 (R Z731 u13 13) 15) u47 47),(R Z5134 u102 102),(R (R u15 (R Z731 u13 13) 15) u47 47),(R (R u15 (R Z731 u13 13) 15) u47 47)⟩,⟨Z1797,Z5859,Z1797,Z1797⟩,⟨(R u117 Z2749 117),(R (R Z6898 u47 47) u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3682,(R (R Z7448 u80 80) u94 94),Z3682,Z3682⟩⟩,⟨⟨(R u53 Z1041 53),Z5382,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2022,(R Z6302 u80 80),Z2022,Z2022⟩,⟨(R Z2911 u116 116),(R Z7008 u64 64),(R Z2911 u116 116),(R Z2911 u116 116)⟩,⟨Z3861,(R Z7586 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4423 u32 32) u96 96) u102 102),(R (R Z7760 u47 47) u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1234 u96 96),Z5564,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2236,(R Z6622 u116 116),Z2236,Z2236⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7156 u74 74) u116 116),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z387,Z4592,Z387,Z387⟩,⟨Z1564,(R Z5655 u102 102),Z1564,Z1564⟩,⟨Z2585,(R Z6800 u70 70),Z2585,Z2585⟩,⟨Z3495,(R Z7275 u47 47),Z3495,Z3495⟩⟩,⟨⟨Z891,(R (R Z5236 u32 32) u96 96),Z891,Z891⟩,⟨(R u4 Z1833 4),(R Z6010 u70 70),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2781 117),(R Z6932 u80 80),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3727,(R (R Z7473 u64 64) u80 80),Z3727,Z3727⟩⟩,⟨⟨Z1088,(R Z5420 u91 91),Z1088,Z1088⟩,⟨Z2046,Z6358,Z2046,Z2046⟩,⟨(R u121 Z2934 121),(R Z7028 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3886,(R Z7625 u116 116),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4440 u32 32) u96 96),(R Z7790 u64 64),(R u68 Z164 68)⟩,⟨Z1300,(R (R (R Z5596 u32 32) u96 96) u102 102),Z1300,Z1300⟩,⟨(R u124 Z2276 124),(R Z6678 u47 47),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3246,(R Z7197 u80 80),Z3246,Z3246⟩⟩,⟨⟨(R u15 Z512 15),(R Z4656 u112 112),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5696 u102 102),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2665,(R (R Z6839 u70 70) u94 94),Z2665,Z2665⟩,⟨Z3566,(R Z7402 u80 80),Z3566,Z3566⟩⟩,⟨⟨Z941,(R Z5294 u112 112),Z941,Z941⟩,⟨(R u117 Z1911 117),(R (R Z6112 u74 74) u80 80),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2822 53),(R Z6956 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3776,Z7501,Z3776,Z3776⟩⟩,⟨⟨Z1134,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1134,Z1134⟩,⟨(R u57 Z2093 57),Z6425,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2954 57),(R (R Z7052 u64 64) u74 74),(R u57 Z2954 57),(R u57 Z2954 57)⟩,⟨(R (R Z4202 u32 32) u96 96),(R Z7666 u64 64),(R (R Z4202 u32 32) u96 96),(R (R Z4202 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4291,(R Z7702 u47 47),(R u65 Z22 65)⟩,⟨Z1172,(R Z5504 u91 91),Z1172,Z1172⟩,⟨(R Z2158 u46 46),(R Z6526 u116 116),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7105 u74 74) u116 116),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4466 u32 32) u96 96),(R (R Z7830 u47 47) u116 116),(R Z249 u14 14)⟩,⟨Z1364,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1364,Z1364⟩,⟨(R u110 (R u78 Z2393 78) 110),(R (R (R Z6733 u70 70) u74 74) u80 80),(R u110 (R u78 Z2393 78) 110),(R u110 (R u78 Z2393 78) 110)⟩,⟨Z3353,Z7230,Z3353,Z3353⟩⟩,⟨⟨(R u78 (R u77 Z631 77) 78),(R (R (R Z5115 u32 32) u96 96) u102 102),(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨(R Z1761 u102 102),(R Z5800 u112 112),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2736 53),(R Z6884 u74 74),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3635,(R (R Z7432 u80 80) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z5351 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2005,Z6198,Z2005,Z2005⟩,⟨Z2893,(R Z6990 u116 116),Z2893,Z2893⟩,⟨Z3827,(R Z7555 u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4346 u91 91),(R (R Z7738 u47 47) u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1209,(R Z5526 u102 102),Z1209,Z1209⟩,⟨Z2216,(R (R Z6568 u64 64) u94 94),Z2216,Z2216⟩,⟨(R u124 (R Z3103 u116 116) 124),(R (R (R Z7134 u47 47) u74 74) u94 94),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4528 u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1473 u13 13),(R (R (R Z5637 u32 32) u96 96) u112 112),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6761 u47 47) u70 70),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3417,Z7257,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z814 1),Z5163,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,(R Z5954 u70 70),Z1805,Z1805⟩,⟨Z2753,Z6904,Z2753,Z2753⟩,⟨Z3688,(R Z7453 u80 80),Z3688,Z3688⟩⟩,⟨⟨(R u117 Z1058 117),Z5391,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2026,(R Z6314 u80 80),Z2026,Z2026⟩,⟨(R u57 Z2918 57),(R Z7013 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3874,(R (R Z7596 u64 64) u94 94),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4428 u32 32) u96 96),(R (R (R Z7767 u47 47) u64 64) u94 94),(R u4 Z152 4)⟩,⟨(R u57 Z1248 57),(R Z5571 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2240,Z6634,Z2240,Z2240⟩,⟨(R Z3183 u46 46),(R (R Z7164 u47 47) u74 74),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z410 u13 13),Z4614,(R Z410 u13 13),(R Z410 u13 13)⟩,⟨Z1568,(R Z5662 u102 102),Z1568,Z1568⟩,⟨(R Z2609 u116 116),(R (R Z6816 u70 70) u116 116),(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3505,(R Z7280 u47 47),Z3505,Z3505⟩⟩,⟨⟨Z901,(R (R (R Z5240 u32 32) u96 96) u112 112),Z901,Z901⟩,⟨(R u4 Z1838 4),(R (R Z6028 u64 64) u70 70),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2788 117),(R Z6938 u80 80),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3733,(R (R Z7478 u64 64) u80 80),Z3733,Z3733⟩⟩,⟨⟨Z1101,(R Z5425 u91 91),Z1101,Z1101⟩,⟨Z2055,Z6378,Z2055,Z2055⟩,⟨(R u121 Z2938 121),(R (R Z7035 u47 47) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R (R Z4138 u32 32) u96 96),(R Z7640 u47 47),(R (R Z4138 u32 32) u96 96),(R (R Z4138 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4444 u32 32) u96 96) u112 112),(R Z7802 u64 64),(R u68 Z168 68)⟩,⟨Z1310,(R (R Z5600 u32 32) u96 96),Z1310,Z1310⟩,⟨(R Z2290 u112 112),(R (R Z6710 u64 64) u116 116),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3258,Z7204,Z3258,Z3258⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4679,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u65 Z1689 65),(R Z5704 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2678,(R (R Z6853 u47 47) u70 70),Z2678,Z2678⟩,⟨Z3581,(R (R Z7409 u80 80) u116 116),Z3581,Z3581⟩⟩,⟨⟨(R Z964 u91 91),(R Z5323 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1919 u102 102),(R (R Z6129 u74 74) u94 94),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 Z2836 117),Z6965,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3786,(R Z7510 u116 116),Z3786,Z3786⟩⟩,⟨⟨Z1146,(R (R Z5448 u91 91) u102 102),Z1146,Z1146⟩,⟨(R u121 Z2115 121),(R Z6446 u64 64),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R (R Z7072 u74 74) u80 80) u94 94),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩,⟨Z4214,(R Z7672 u64 64),Z4214,Z4214⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4238,(R Z7679 u47 47),(R u1 Z9 1)⟩,⟨Z1155,(R Z5475 u91 91),Z1155,Z1155⟩,⟨(R u121 Z2125 121),Z6462,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2980 121),(R (R (R Z7079 u47 47) u74 74) u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4450 u32 32) u96 96),(R Z7811 u64 64),(R u68 Z173 68)⟩,⟨(R Z1336 u94 94),(R (R Z5606 u32 32) u96 96),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2320 u13 13) u46 46),(R Z6719 u70 70),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨(R u124 Z3295 124),(R Z7212 u47 47),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4704,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1703 65),Z5738,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2692 u60 60),(R Z6863 u70 70),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3589,(R Z7416 u80 80),Z3589,Z3589⟩⟩,⟨⟨Z970,Z5338,Z970,Z970⟩,⟨(R Z1946 u46 46),(R Z6150 u74 74),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2847 117),Z6973,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3793,(R Z7522 u94 94),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4311,(R Z7720 u47 47),(R u65 Z27 65)⟩,⟨Z1178,(R (R Z5512 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u110 Z2167 110),(R Z6542 u94 94),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u124 Z3084 124),(R Z7113 u74 74),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4488 u102 102) u112 112),(R (R Z7840 u47 47) u116 116),(R u15 Z301 15)⟩,⟨(R Z1418 u60 60),(R (R Z5624 u32 32) u96 96),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2444,(R (R Z6742 u70 70) u74 74),Z2444,Z2444⟩,⟨Z3375,(R Z7237 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u77 Z644 77),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1782,Z5823,Z1782,Z1782⟩,⟨(R u117 Z2741 117),(R Z6890 u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3647,(R Z7438 u80 80),Z3647,Z3647⟩⟩,⟨⟨(R u68 Z1013 68),(R Z5359 u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2011,Z6214,Z2011,Z2011⟩,⟨Z2901,(R (R Z7000 u64 64) u94 94),Z2901,Z2901⟩,⟨Z3833,Z7573,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4371 u32 32) u96 96),(R (R Z7747 u64 64) u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1221,Z5540,Z1221,Z1221⟩,⟨Z2225,(R Z6592 u47 47),Z2225,Z2225⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7143 u74 74) u116 116),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4566,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1505,(R (R Z5643 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6785 u70 70) u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3462,Z7265,Z3462,Z3462⟩⟩,⟨⟨(R u65 Z851 65),Z5202,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1816,(R Z5982 u70 70),Z1816,Z1816⟩,⟨(R u53 Z2758 53),Z6909,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3712,(R Z7461 u80 80),Z3712,Z3712⟩⟩,⟨⟨(R u117 Z1067 117),Z5404,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2032,(R Z6330 u80 80),Z2032,Z2032⟩,⟨(R u57 Z2927 57),(R Z7019 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3879,(R Z7604 u64 64),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4433 u32 32) u96 96),(R Z7779 u47 47),(R u4 Z157 4)⟩,⟨(R u121 Z1280 121),(R (R (R Z5588 u32 32) u96 96) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2249,Z6654,Z2249,Z2249⟩,⟨(R Z3233 u64 64),(R (R (R Z7172 u64 64) u74 74) u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4628,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u15 Z1573 15),(R Z5681 u102 102),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2635,(R Z6823 u70 70),Z2635,Z2635⟩,⟨Z3542,(R Z7286 u64 64),Z3542,Z3542⟩⟩,⟨⟨Z914,(R (R Z5246 u32 32) u96 96),Z914,Z914⟩,⟨(R u68 Z1859 68),Z6074,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2809 53),(R (R Z6944 u80 80) u116 116),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3741,(R (R (R Z7487 u47 47) u64 64) u80 80),Z3741,Z3741⟩⟩,⟨⟨(R Z1125 u70 70),(R (R (R Z5434 u32 32) u91 91) u96 96),(R Z1125 u70 70),(R Z1125 u70 70)⟩,⟨(R Z2079 u102 102),Z6406,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2943 121),(R (R Z7043 u74 74) u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z4154,(R (R Z7651 u64 64) u94 94),Z4154,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4263 u32 32) u96 96),(R (R Z7686 u47 47) u64 64),(R u1 Z13 1)⟩,⟨Z1160,(R Z5482 u91 91),Z1160,Z1160⟩,⟨Z2136,(R Z6489 u64 64),Z2136,Z2136⟩,⟨(R u57 Z3010 57),(R Z7087 u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4455 u32 32) u96 96),Z7818,(R u1 Z181 1)⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R (R Z5610 u32 32) u96 96) u112 112),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R u110 Z2326 110),(R Z6724 u70 70),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3321,Z7220,Z3321,Z3321⟩⟩,⟨⟨(R u4 Z561 4),Z4732,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1729,Z5778,Z1729,Z1729⟩,⟨(R u53 Z2726 53),(R (R Z6871 u47 47) u70 70),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3595,(R (R Z7422 u64 64) u80 80),Z3595,Z3595⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5343 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1977,(R Z6174 u80 80),Z1977,Z1977⟩,⟨Z2871,(R Z6979 u47 47),Z2871,Z2871⟩,⟨Z3803,Z7533,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4320 u32 32) u91 91) u96 96),(R Z7725 u116 116),(R u65 Z31 65)⟩,⟨Z1182,(R (R Z5516 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u110 Z2179 110),(R Z6549 u94 94),(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u124 Z3091 124),(R Z7120 u74 74),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4499 u102 102),(R (R Z7847 u47 47) u64 64),(R Z329 u79 79)⟩,⟨(R u124 Z1436 124),(R (R Z5628 u32 32) u96 96),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z6750 u70 70),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3382,Z7243,Z3382,Z3382⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z5125 u32 32) u96 96),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1791,(R Z5849 u112 112),Z1791,Z1791⟩,⟨(R u117 Z2745 117),(R Z6894 u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3675,(R (R Z7443 u64 64) u80 80),Z3675,Z3675⟩⟩,⟨⟨(R u53 Z1036 53),Z5372,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2016,(R Z6229 u64 64),Z2016,Z2016⟩,⟨(R Z2908 u116 116),Z7004,(R Z2908 u116 116),(R Z2908 u116 116)⟩,⟨Z3840,Z7579,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4398,(R (R Z7756 u47 47) u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1231,Z5551,Z1231,Z1231⟩,⟨Z2233,Z6606,Z2233,Z2233⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7151 u64 64) u74 74),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4576,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5649 u32 32) u96 96),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2581,(R (R (R Z6791 u70 70) u80 80) u116 116),Z2581,Z2581⟩,⟨Z3489,(R Z7270 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z882,(R (R Z5222 u32 32) u96 96),Z882,Z882⟩,⟨(R u4 Z1827 4),(R Z5994 u70 70),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2762 53),(R Z6914 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3721,(R (R Z7467 u64 64) u80 80),Z3721,Z3721⟩⟩,⟨⟨Z1079,Z5414,Z1079,Z1079⟩,⟨Z2038,(R (R Z6348 u64 64) u80 80),Z2038,Z2038⟩,⟨(R u121 Z2931 121),(R Z7024 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3883,(R Z7620 u47 47),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4437 u32 32) u96 96),(R Z7786 u64 64),(R u68 Z161 68)⟩,⟨Z1294,(R (R (R Z5592 u32 32) u96 96) u102 102),Z1294,Z1294⟩,⟨(R Z2267 u60 60),(R Z6669 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3243,(R Z7193 u80 80),Z3243,Z3243⟩⟩,⟨⟨Z464,Z4644,Z464,Z464⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R Z5687 u102 102) u112 112),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R Z2660 u116 116),(R Z6833 u70 70),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3548,(R Z7398 u80 80),Z3548,Z3548⟩⟩,⟨⟨Z926,Z5263,Z926,Z926⟩,⟨(R u53 Z1879 53),(R Z6098 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2819 53),Z6950,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3762,Z7496,Z3762,Z3762⟩⟩,⟨⟨Z1129,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1129,Z1129⟩,⟨Z2083,Z6416,Z2083,Z2083⟩,⟨(R u57 Z2951 57),(R Z7048 u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨Z4167,Z7661,Z4167,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4282,(R (R Z7694 u47 47) u94 94),(R u1 Z18 1)⟩,⟨Z1165,(R (R Z5493 u91 91) u112 112),Z1165,Z1165⟩,⟨Z2151,(R Z6493 u94 94),Z2151,Z2151⟩,⟨(R u57 Z3014 57),(R Z7095 u74 74),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4463 u32 32) u96 96),(R Z7824 u47 47),(R u65 Z214 65)⟩,⟨Z1349,(R (R Z5615 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u110 Z2380 110),(R (R Z6729 u70 70) u116 116),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3341,Z7227,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z580 68),(R Z5088 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1746,Z5795,Z1746,Z1746⟩,⟨(R u53 Z2731 53),(R (R Z6877 u64 64) u70 70),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3613,(R Z7426 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z5347 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2001 u47 47),(R Z6193 u94 94),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2881 u64 64),Z6984,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3809,Z7547,Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z35,(R Z4338 u91 91),(R Z7734 u94 94),Z35⟩,⟨Z1205,(R Z5521 u102 102),Z1205,Z1205⟩,⟨(R Z2210 u47 47),(R (R Z6562 u94 94) u116 116),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 (R Z3100 u116 116) 124),(R (R Z7128 u74 74) u94 94),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨Z334,(R Z4509 u102 102),Z334,Z334⟩,⟨(R Z1470 u13 13),(R (R (R Z5633 u32 32) u96 96) u112 112),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6755 u70 70),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3412,(R Z7251 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z765 15),(R Z5136 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1799,(R Z5895 u80 80),Z1799,Z1799⟩,⟨(R u117 Z2750 117),(R (R Z6899 u74 74) u116 116),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3683,(R (R (R Z7450 u47 47) u80 80) u94 94),Z3683,Z3683⟩⟩,⟨⟨(R u53 Z1043 53),Z5384,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2023,(R Z6306 u80 80),Z2023,Z2023⟩,⟨(R u57 Z2914 57),Z7009,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3866,(R Z7588 u94 94),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z4424 u32 32) u96 96) u102 102),(R (R Z7761 u94 94) u116 116),(R u4 Z144 4)⟩,⟨Z1235,(R Z5566 u112 112),Z1235,Z1235⟩,⟨Z2237,(R Z6626 u64 64),Z2237,Z2237⟩,⟨(R Z3180 u64 64),(R (R Z7160 u47 47) u74 74),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4596 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u15 Z1565 15),(R Z5657 u102 102),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2605,(R Z6801 u70 70),Z2605,Z2605⟩,⟨Z3498,(R Z7276 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z895,(R (R Z5237 u32 32) u96 96),Z895,Z895⟩,⟨(R u4 Z1834 4),(R (R Z6018 u47 47) u70 70),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2783 117),(R Z6933 u80 80),(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3729,(R Z7474 u80 80),Z3729,Z3729⟩⟩,⟨⟨Z1090,(R Z5421 u91 91),Z1090,Z1090⟩,⟨Z2047,(R Z6361 u94 94),Z2047,Z2047⟩,⟨(R u121 Z2935 121),(R Z7029 u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨(R (R Z3922 u32 32) u96 96),(R (R Z7631 u47 47) u64 64),(R (R Z3922 u32 32) u96 96),(R (R Z3922 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4441 u32 32) u96 96) u112 112),(R (R Z7794 u47 47) u116 116),(R u68 Z165 68)⟩,⟨Z1301,(R (R (R Z5597 u32 32) u96 96) u102 102),Z1301,Z1301⟩,⟨(R u124 Z2278 124),(R Z6682 u116 116),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3247,(R (R Z7199 u47 47) u80 80),Z3247,Z3247⟩⟩,⟨⟨Z517,(R Z4658 u112 112),Z517,Z517⟩,⟨Z1659,(R Z5697 u102 102),Z1659,Z1659⟩,⟨Z2667,(R (R Z6842 u70 70) u94 94),Z2667,Z2667⟩,⟨Z3574,(R Z7403 u80 80),Z3574,Z3574⟩⟩,⟨⟨Z942,Z5305,Z942,Z942⟩,⟨(R u117 Z1913 117),(R Z6114 u74 74),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2833 117),(R Z6957 u116 116),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3778,Z7503,Z3778,Z3778⟩⟩,⟨⟨Z1135,(R (R Z5443 u91 91) u102 102),Z1135,Z1135⟩,⟨(R u57 Z2095 57),Z6426,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2955 57),(R (R Z7068 u74 74) u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩,⟨(R (R Z4204 u32 32) u96 96),Z7667,(R (R Z4204 u32 32) u96 96),(R (R Z4204 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4292,Z7706,(R u65 Z23 65)⟩,⟨Z1174,(R Z5505 u91 91),Z1174,Z1174⟩,⟨(R Z2161 u46 46),(R Z6533 u94 94),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7107 u74 74),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4467 u32 32) u96 96),(R (R Z7831 u47 47) u64 64),(R Z250 u14 14)⟩,⟨Z1366,(R (R Z5619 u32 32) u96 96),Z1366,Z1366⟩,⟨(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R Z6734 u70 70) u74 74),(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R u110 (R Z2395 u102 102) 110) u112 112)⟩,⟨Z3355,Z7232,Z3355,Z3355⟩⟩,⟨⟨(R u78 (R u77 Z632 77) 78),(R (R Z5116 u32 32) u96 96),(R u78 (R u77 Z632 77) 78),(R u78 (R u77 Z632 77) 78)⟩,⟨Z1762,(R Z5801 u112 112),Z1762,Z1762⟩,⟨(R u117 Z2737 117),(R (R Z6886 u74 74) u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3637,(R (R Z7433 u64 64) u80 80),Z3637,Z3637⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5352 u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2007,Z6202,Z2007,Z2007⟩,⟨Z2894,(R Z6991 u64 64),Z2894,Z2894⟩,⟨Z3828,Z7567,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4352 u91 91),(R (R Z7739 u94 94) u116 116),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1211,(R Z5528 u102 102),Z1211,Z1211⟩,⟨Z2220,Z6570,Z2220,Z2220⟩,⟨(R u124 (R Z3104 u116 116) 124),(R (R (R Z7135 u74 74) u94 94) u116 116),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨(R u4 Z341 4),Z4536,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u77 Z1485 77),(R (R Z5638 u32 32) u96 96),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6762 u70 70) u116 116),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3418,Z7259,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z840 65),(R Z5165 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1808,(R (R Z5958 u70 70) u74 74),Z1808,Z1808⟩,⟨(R u53 Z2754 53),Z6905,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3691,(R Z7455 u80 80),Z3691,Z3691⟩⟩,⟨⟨(R u117 Z1059 117),Z5393,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2027,(R Z6316 u80 80),Z2027,Z2027⟩,⟨(R u57 Z2920 57),(R Z7014 u116 116),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3875,Z7597,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4429 u32 32) u96 96),(R (R (R Z7768 u64 64) u94 94) u116 116),(R u4 Z153 4)⟩,⟨(R u121 Z1268 121),Z5575,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2241,(R Z6642 u47 47),Z2241,Z2241⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z7165 u74 74) u116 116),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4616,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u15 Z1569 15),(R Z5671 u102 102),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2610 u116 116),(R Z6818 u70 70),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3531,(R Z7281 u116 116),Z3531,Z3531⟩⟩,⟨⟨Z903,(R (R Z5241 u32 32) u96 96),Z903,Z903⟩,⟨(R u68 Z1848 68),(R Z6042 u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2805 u102 102),(R Z6939 u80 80),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3735,(R (R Z7480 u47 47) u80 80),Z3735,Z3735⟩⟩,⟨⟨Z1103,(R Z5429 u91 91),Z1103,Z1103⟩,⟨Z2062,Z6382,Z2062,Z2062⟩,⟨(R u121 Z2939 121),(R (R Z7036 u64 64) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨(R (R Z4139 u32 32) u96 96),(R Z7641 u116 116),(R (R Z4139 u32 32) u96 96),(R (R Z4139 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4445 u32 32) u96 96),Z7803,(R u68 Z169 68)⟩,⟨Z1313,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1313,Z1313⟩,⟨Z2295,(R (R Z6712 u64 64) u116 116),Z2295,Z2295⟩,⟨Z3259,(R Z7205 u94 94),Z3259,Z3259⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4680,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u65 Z1692 65),Z5719,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2679,(R Z6857 u70 70),Z2679,Z2679⟩,⟨Z3582,(R (R Z7410 u64 64) u80 80),Z3582,Z3582⟩⟩,⟨⟨Z966,(R Z5325 u91 91),Z966,Z966⟩,⟨Z1928,(R (R Z6130 u74 74) u94 94),Z1928,Z1928⟩,⟨(R u117 Z2843 117),(R Z6968 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3787,(R Z7511 u64 64),Z3787,Z3787⟩⟩,⟨⟨Z1150,(R (R Z5453 u91 91) u102 102),Z1150,Z1150⟩,⟨(R u121 Z2117 121),(R Z6448 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u124 (R u121 Z2975 121) 124),(R (R Z7073 u74 74) u80 80),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩,⟨Z4220,Z7673,Z4220,Z4220⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4240,(R Z7680 u116 116),(R u1 Z10 1)⟩,⟨Z1156,(R Z5476 u91 91),Z1156,Z1156⟩,⟨(R u121 Z2126 121),Z6470,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2981 121),(R (R (R Z7080 u74 74) u80 80) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4452 u32 32) u96 96),(R (R Z7815 u47 47) u116 116),(R u68 Z174 68)⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z5607 u32 32) u96 96),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u110 Z2322 110),(R Z6720 u70 70),(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨(R u124 Z3301 124),(R Z7213 u116 116),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4708,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1706,Z5745,Z1706,Z1706⟩,⟨(R u53 Z2721 53),(R Z6864 u70 70),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3591,(R Z7417 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5340 u32 32) u96 96) u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1948 u46 46),(R (R Z6162 u74 74) u116 116),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2848 117),Z6974,(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3797,(R Z7525 u94 94),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4312,(R Z7721 u116 116),(R u65 Z28 65)⟩,⟨Z1179,(R (R Z5513 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u110 Z2173 110),(R Z6544 u94 94),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u124 Z3085 124),(R (R Z7115 u47 47) u74 74),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z304,(R Z4490 u102 102),(R (R Z7841 u47 47) u64 64),Z304⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R (R Z5625 u32 32) u96 96) u112 112),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R Z2448 u112 112),(R (R (R Z6746 u70 70) u74 74) u116 116),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3376,Z7239,Z3376,Z3376⟩⟩,⟨⟨(R u77 Z645 77),(R (R Z5121 u32 32) u96 96),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1787,Z5827,Z1787,Z1787⟩,⟨(R u117 Z2742 117),(R (R Z6891 u74 74) u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3649,(R Z7439 u80 80),Z3649,Z3649⟩⟩,⟨⟨Z1023,(R Z5362 u102 102),Z1023,Z1023⟩,⟨Z2012,(R Z6222 u47 47),Z2012,Z2012⟩,⟨Z2905,Z7001,Z2905,Z2905⟩,⟨Z3835,(R Z7575 u47 47),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4372 u32 32) u96 96),(R (R Z7751 u47 47) u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1224,Z5542,Z1224,Z1224⟩,⟨Z2226,(R Z6594 u116 116),Z2226,Z2226⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7146 u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4567,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1507,(R (R Z5645 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6787 u70 70) u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3467,Z7266,Z3467,Z3467⟩⟩,⟨⟨(R u65 Z854 65),Z5204,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R Z5986 u70 70),Z1818,Z1818⟩,⟨(R u53 Z2759 53),Z6910,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3713,(R Z7462 u80 80),Z3713,Z3713⟩⟩,⟨⟨(R u117 Z1069 117),Z5406,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2033,(R (R Z6338 u47 47) u80 80),Z2033,Z2033⟩,⟨(R u57 Z2928 57),(R Z7020 u116 116),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3880,(R Z7609 u47 47),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4434 u32 32) u96 96),Z7782,(R u4 Z158 4)⟩,⟨(R Z1282 u91 91),(R (R (R Z5589 u32 32) u96 96) u102 102),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2253,(R Z6661 u47 47),Z2253,Z2253⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7189 u80 80),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z450,Z4632,Z450,Z450⟩,⟨Z1594,(R Z5682 u102 102),Z1594,Z1594⟩,⟨Z2639,(R Z6824 u70 70),Z2639,Z2639⟩,⟨Z3543,(R (R Z7290 u47 47) u116 116),Z3543,Z3543⟩⟩,⟨⟨Z915,(R Z5247 u102 102),Z915,Z915⟩,⟨(R u68 Z1862 68),Z6077,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2810 53),(R (R Z6945 u64 64) u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3756,(R (R (R Z7488 u64 64) u80 80) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R (R Z1126 u70 70) u94 94),(R (R (R Z5435 u32 32) u91 91) u96 96),(R (R Z1126 u70 70) u94 94),(R (R Z1126 u70 70) u94 94)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6410 u94 94),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u121 Z2944 121),(R Z7044 u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨Z4158,(R Z7657 u47 47),Z4158,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4264 u32 32) u96 96),(R (R Z7687 u64 64) u116 116),(R u1 Z14 1)⟩,⟨Z1161,(R Z5483 u91 91),Z1161,Z1161⟩,⟨Z2138,(R Z6490 u64 64),Z2138,Z2138⟩,⟨(R u57 Z3011 57),(R Z7089 u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4456 u32 32) u96 96),(R Z7820 u47 47),(R u1 Z182 1)⟩,⟨Z1343,(R (R Z5611 u32 32) u96 96),Z1343,Z1343⟩,⟨(R u110 (R u77 Z2328 77) 110),(R Z6725 u70 70),(R u110 (R u77 Z2328 77) 110),(R u110 (R u77 Z2328 77) 110)⟩,⟨Z3331,Z7221,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z5060 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1734,Z5782,Z1734,Z1734⟩,⟨(R u53 Z2727 53),(R (R Z6872 u70 70) u116 116),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3596,(R Z7423 u80 80),Z3596,Z3596⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5344 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1984,Z6178,Z1984,Z1984⟩,⟨Z2875,(R Z6980 u116 116),Z2875,Z2875⟩,⟨Z3805,(R Z7536 u47 47),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4322 u91 91) u102 102),(R (R Z7730 u47 47) u116 116),(R u65 Z32 65)⟩,⟨Z1186,(R (R Z5517 u32 32) u96 96),Z1186,Z1186⟩,⟨(R Z2186 u74 74),(R Z6550 u94 94),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u124 Z3094 124),(R Z7122 u74 74),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z330,(R Z4500 u102 102),(R (R (R Z7852 u47 47) u64 64) u116 116),Z330⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5630 u32 32) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z6751 u70 70),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3384,(R Z7245 u47 47),Z3384,Z3384⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z5126 u32 32) u96 96),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1792,(R Z5852 u112 112),Z1792,Z1792⟩,⟨(R u117 Z2747 117),(R Z6895 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3677,(R (R Z7444 u80 80) u94 94),Z3677,Z3677⟩⟩,⟨⟨(R u53 Z1038 53),Z5376,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2018,(R Z6294 u80 80),Z2018,Z2018⟩,⟨Z2909,(R Z7006 u47 47),Z2909,Z2909⟩,⟨Z3841,Z7582,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4421 u32 32) u96 96) u102 102),(R (R Z7757 u94 94) u116 116),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1232 u96 96),(R Z5552 u112 112),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2234,Z6610,Z2234,Z2234⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7153 u74 74),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4584,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5652 u32 32) u96 96),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2582,(R (R (R Z6792 u64 64) u70 70) u80 80),Z2582,Z2582⟩,⟨Z3491,(R Z7271 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z885,Z5227,Z885,Z885⟩,⟨(R u4 Z1828 4),(R Z5998 u70 70),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2763 53),(R Z6915 u116 116),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3722,(R (R Z7471 u47 47) u80 80),Z3722,Z3722⟩⟩,⟨⟨Z1082,Z5417,Z1082,Z1082⟩,⟨Z2042,Z6350,Z2042,Z2042⟩,⟨(R u121 Z2932 121),(R Z7025 u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3884,(R Z7621 u116 116),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4438 u32 32) u96 96),(R Z7788 u47 47),(R u68 Z162 68)⟩,⟨Z1296,(R (R (R Z5593 u32 32) u96 96) u102 102),Z1296,Z1296⟩,⟨(R Z2268 u60 60),(R Z6670 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3244,(R Z7194 u80 80),Z3244,Z3244⟩⟩,⟨⟨(R Z466 u14 14),Z4648,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5691 u102 102) u112 112),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2661 u116 116),(R (R Z6837 u70 70) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3550,(R Z7399 u80 80),Z3550,Z3550⟩⟩,⟨⟨Z935,Z5268,Z935,Z935⟩,⟨(R u53 Z1885 53),(R Z6100 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2820 53),Z6953,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3763,(R Z7499 u116 116),Z3763,Z3763⟩⟩,⟨⟨Z1130,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1130,Z1130⟩,⟨(R u57 Z2086 57),Z6418,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2952 57),(R (R Z7050 u47 47) u74 74),(R u57 Z2952 57),(R u57 Z2952 57)⟩,⟨Z4175,Z7662,Z4175,Z4175⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4287 u112 112),(R (R Z7696 u64 64) u94 94),(R u65 Z20 65)⟩,⟨Z1167,(R Z5495 u91 91),Z1167,Z1167⟩,⟨Z2156,(R Z6494 u94 94),Z2156,Z2156⟩,⟨(R u57 Z3015 57),(R Z7098 u74 74),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R (R Z4464 u32 32) u96 96),(R Z7825 u116 116),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1358,(R (R Z5616 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u110 (R u78 Z2381 78) 110),(R (R Z6730 u64 64) u70 70),(R u110 (R u78 Z2381 78) 110),(R u110 (R u78 Z2381 78) 110)⟩,⟨Z3351,(R Z7228 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1752,(R Z5796 u112 112),Z1752,Z1752⟩,⟨(R u53 Z2732 53),(R (R (R Z6882 u47 47) u64 64) u70 70),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3620,(R Z7428 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z5348 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2003 u47 47),(R Z6194 u94 94),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2882,Z6986,Z2882,Z2882⟩,⟨Z3823,(R Z7549 u47 47),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4340 u91 91),(R Z7735 u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1207 u32 32),(R Z5524 u102 102),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2212 u47 47),(R (R Z6564 u94 94) u116 116),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 Z3101 124),(R (R Z7129 u74 74) u94 94),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4511 u102 102),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1471 u13 13),(R (R (R Z5634 u32 32) u96 96) u112 112),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6756 u70 70),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3413,(R (R Z7254 u47 47) u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z767 15),(R Z5141 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1802,(R Z5914 u94 94),Z1802,Z1802⟩,⟨(R u117 Z2751 117),(R (R Z6900 u64 64) u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3684,(R (R (R Z7451 u80 80) u94 94) u116 116),Z3684,Z3684⟩⟩,⟨⟨(R u117 Z1053 117),Z5386,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2024,(R (R Z6309 u80 80) u94 94),Z2024,Z2024⟩,⟨(R u57 Z2916 57),Z7010,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3868,(R (R Z7594 u47 47) u94 94),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4425 u32 32) u96 96),(R (R Z7762 u64 64) u94 94),(R u4 Z145 4)⟩,⟨(R u57 Z1239 57),(R Z5568 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2238,(R Z6628 u64 64),Z2238,Z2238⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7161 u74 74) u116 116),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),Z4606,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1566,(R Z5658 u102 102),Z1566,Z1566⟩,⟨(R Z2607 u116 116),(R (R Z6803 u47 47) u70 70),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3500,(R Z7277 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z897,(R (R Z5238 u32 32) u96 96),Z897,Z897⟩,⟨(R u4 Z1836 4),(R (R Z6022 u70 70) u116 116),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2784 117),(R Z6934 u80 80),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3730,(R (R Z7476 u47 47) u80 80),Z3730,Z3730⟩⟩,⟨⟨Z1093,(R Z5423 u91 91),Z1093,Z1093⟩,⟨Z2050,(R Z6362 u94 94),Z2050,Z2050⟩,⟨(R u121 Z2936 121),(R Z7030 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R (R Z3923 u32 32) u96 96),Z7635,(R (R Z3923 u32 32) u96 96),(R (R Z3923 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4442 u32 32) u96 96) u112 112),(R (R Z7795 u47 47) u64 64),(R u68 Z166 68)⟩,⟨Z1302,(R (R Z5598 u32 32) u96 96),Z1302,Z1302⟩,⟨(R u124 Z2282 124),(R Z6686 u64 64),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3256,(R (R Z7200 u80 80) u116 116),Z3256,Z3256⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4668 u112 112),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u1 Z1663 1),(R Z5701 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,(R (R (R Z6845 u47 47) u70 70) u94 94),Z2669,Z2669⟩,⟨Z3575,(R Z7405 u80 80),Z3575,Z3575⟩⟩,⟨⟨Z944,(R (R (R Z5314 u32 32) u91 91) u96 96),Z944,Z944⟩,⟨(R u117 Z1914 117),(R Z6118 u74 74),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2834 117),(R Z6958 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3780,Z7506,Z3780,Z3780⟩⟩,⟨⟨Z1136,(R (R Z5445 u91 91) u102 102),Z1136,Z1136⟩,⟨(R u57 Z2102 57),Z6430,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2956 57),(R (R Z7070 u74 74) u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩,⟨(R Z4206 u102 102),(R Z7670 u47 47),(R Z4206 u102 102),(R Z4206 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4295,(R Z7709 u47 47),(R u65 Z24 65)⟩,⟨Z1175,(R (R (R Z5509 u32 32) u96 96) u102 102),Z1175,Z1175⟩,⟨(R Z2162 u46 46),(R Z6537 u94 94),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3036 121),(R Z7110 u74 74),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4468 u32 32) u96 96),(R Z7834 u47 47),(R Z254 u14 14)⟩,⟨Z1367,(R (R Z5620 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2438,(R (R Z6736 u70 70) u74 74),Z2438,Z2438⟩,⟨Z3357,Z7233,Z3357,Z3357⟩⟩,⟨⟨(R u78 (R u77 Z633 77) 78),(R (R Z5117 u32 32) u96 96),(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,⟨(R Z1763 u102 102),Z5805,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u117 Z2738 117),(R Z6887 u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3639,(R (R Z7434 u80 80) u94 94),Z3639,Z3639⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5354 u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2008,Z6206,Z2008,Z2008⟩,⟨Z2895,(R Z6992 u94 94),Z2895,Z2895⟩,⟨Z3829,(R Z7568 u94 94),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4362 u91 91),(R (R Z7740 u64 64) u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1212,(R Z5535 u112 112),Z1212,Z1212⟩,⟨Z2221,Z6577,Z2221,Z2221⟩,⟨Z3105,(R (R (R Z7136 u64 64) u74 74) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u4 Z345 4),Z4548,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u77 Z1487 77),(R (R Z5639 u32 32) u96 96),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6779 u70 70) u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3420,(R Z7262 u47 47),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z843 65),Z5168,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1813,(R (R Z5970 u70 70) u80 80),Z1813,Z1813⟩,⟨(R u53 Z2755 53),Z6906,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3692,(R (R Z7458 u47 47) u80 80),Z3692,Z3692⟩⟩,⟨⟨(R u117 Z1062 117),(R Z5397 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2028,(R Z6318 u80 80),Z2028,Z2028⟩,⟨(R u57 Z2921 57),(R Z7015 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3876,Z7599,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4430 u32 32) u96 96),Z7770,(R u4 Z154 4)⟩,⟨(R u121 Z1270 121),Z5583,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,(R Z6646 u116 116),Z2242,Z2242⟩,⟨(R Z3206 u94 94),(R (R Z7166 u64 64) u74 74),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u65 Z427 65),Z4620,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u15 Z1570 15),(R Z5674 u102 102),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2611,(R Z6820 u70 70),Z2611,Z2611⟩,⟨Z3538,(R Z7282 u64 64),Z3538,Z3538⟩⟩,⟨⟨Z908,(R (R Z5242 u32 32) u96 96),Z908,Z908⟩,⟨(R u68 Z1851 68),Z6054,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2806,(R Z6940 u80 80),Z2806,Z2806⟩,⟨Z3737,(R (R Z7481 u80 80) u116 116),Z3737,Z3737⟩⟩,⟨⟨Z1115,(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),Z1115,Z1115⟩,⟨Z2066,(R Z6394 u116 116),Z2066,Z2066⟩,⟨(R u121 Z2940 121),(R (R Z7038 u74 74) u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨(R (R Z4140 u32 32) u96 96),(R Z7642 u64 64),(R (R Z4140 u32 32) u96 96),(R (R Z4140 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4446 u32 32) u96 96),(R Z7805 u47 47),(R u68 Z170 68)⟩,⟨Z1316,(R (R Z5602 u32 32) u96 96),Z1316,Z1316⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z6713 u70 70) u74 74),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3260,Z7206,Z3260,Z3260⟩⟩,⟨⟨Z546,Z4688,Z546,Z546⟩,⟨(R u65 Z1694 65),(R Z5725 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2687 u60 60),(R (R Z6860 u47 47) u70 70),(R Z2687 u60 60),(R Z2687 u60 60)⟩,⟨Z3583,(R Z7411 u80 80),Z3583,Z3583⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z5327 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1931,(R Z6134 u74 74),Z1931,Z1931⟩,⟨(R u117 Z2844 117),(R Z6970 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3789,Z7516,Z3789,Z3789⟩⟩,⟨⟨Z1151,(R Z5462 u91 91),Z1151,Z1151⟩,⟨(R u121 Z2119 121),Z6450,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7074 u74 74) u80 80),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩,⟨(R Z4228 u112 112),(R Z7675 u47 47),(R Z4228 u112 112),(R Z4228 u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4256 u91 91),(R Z7681 u64 64),(R u1 Z11 1)⟩,⟨Z1157,(R Z5479 u91 91),Z1157,Z1157⟩,⟨(R u121 Z2128 121),Z6471,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2982 121),(R (R (R Z7081 u64 64) u74 74) u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z175,(R (R Z4453 u32 32) u96 96),(R (R Z7816 u47 47) u64 64),Z175⟩,⟨(R Z1338 u74 74),(R (R Z5608 u32 32) u96 96),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u110 Z2323 110),(R Z6722 u70 70),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨(R (R Z3314 u96 96) u112 112),Z7215,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u4 Z557 4),Z4716,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1712,Z5749,Z1712,Z1712⟩,⟨(R u53 Z2724 53),(R (R Z6866 u47 47) u70 70),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3593,(R (R Z7420 u47 47) u80 80),Z3593,Z3593⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5341 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1949 u46 46),(R (R Z6166 u64 64) u74 74),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2859,Z6976,Z2859,Z2859⟩,⟨Z3799,(R (R Z7528 u47 47) u94 94),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4314 u91 91),(R Z7722 u64 64),(R u65 Z29 65)⟩,⟨Z1180,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1180,Z1180⟩,⟨(R u110 Z2174 110),(R Z6545 u94 94),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u124 Z3088 124),(R (R Z7116 u74 74) u116 116),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z317,(R Z4491 u102 102),(R (R Z7842 u64 64) u116 116),Z317⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z5626 u32 32) u96 96),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R (R Z2449 u79 79) u112 112),(R (R (R Z6747 u64 64) u70 70) u74 74),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3378,Z7240,Z3378,Z3378⟩⟩,⟨⟨(R (R u77 Z651 77) u79 79),(R (R Z5122 u32 32) u96 96),(R (R u77 Z651 77) u79 79),(R (R u77 Z651 77) u79 79)⟩,⟨Z1788,Z5837,Z1788,Z1788⟩,⟨(R u117 Z2743 117),(R Z6892 u74 74),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3651,(R (R Z7441 u47 47) u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u53 Z1027 53),(R Z5366 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2013,(R Z6224 u47 47),Z2013,Z2013⟩,⟨(R Z2906 u116 116),Z7002,(R Z2906 u116 116),(R Z2906 u116 116)⟩,⟨Z3837,(R Z7576 u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4382,(R (R Z7753 u64 64) u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1229 u96 96),Z5545,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2230,(R Z6598 u64 64),Z2230,Z2230⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7149 u47 47) u74 74),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4572,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1509,(R (R Z5646 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2560,(R (R Z6788 u70 70) u80 80),Z2560,Z2560⟩,⟨Z3470,Z7267,Z3470,Z3470⟩⟩,⟨⟨Z859,(R (R (R Z5209 u32 32) u91 91) u96 96),Z859,Z859⟩,⟨(R u4 Z1822 4),(R (R Z5989 u70 70) u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2760 53),Z6911,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3718,(R (R Z7465 u47 47) u80 80),Z3718,Z3718⟩⟩,⟨⟨Z1076,Z5407,Z1076,Z1076⟩,⟨Z2034,(R (R Z6342 u80 80) u116 116),Z2034,Z2034⟩,⟨(R u57 Z2929 57),(R Z7021 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3881,Z7613,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4435 u32 32) u96 96),(R Z7784 u47 47),(R u68 Z159 68)⟩,⟨Z1288,(R (R (R Z5590 u32 32) u96 96) u102 102),Z1288,Z1288⟩,⟨Z2264,(R Z6662 u47 47),Z2264,Z2264⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7190 u80 80),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z461 u14 14),Z4634,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5683 u102 102),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2658,(R (R Z6826 u47 47) u70 70),Z2658,Z2658⟩,⟨Z3546,(R (R Z7291 u47 47) u64 64),Z3546,Z3546⟩⟩,⟨⟨Z916,(R (R Z5251 u102 102) u112 112),Z916,Z916⟩,⟨Z1871,Z6078,Z1871,Z1871⟩,⟨(R u53 Z2817 53),Z6947,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3758,Z7492,Z3758,Z3758⟩⟩,⟨⟨(R (R Z1127 u70 70) u94 94),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R (R Z1127 u70 70) u94 94),(R (R Z1127 u70 70) u94 94)⟩,⟨(R Z2081 u112 112),(R Z6412 u94 94),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2945 121),(R Z7045 u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨(R Z4162 u112 112),(R Z7659 u64 64),(R Z4162 u112 112),(R Z4162 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4268 u102 102),(R Z7688 u94 94),(R u1 Z15 1)⟩,⟨Z1163,(R Z5484 u91 91),Z1163,Z1163⟩,⟨Z2140,(R Z6491 u64 64),Z2140,Z2140⟩,⟨(R u57 Z3012 57),(R (R Z7092 u47 47) u74 74),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R (R Z4461 u32 32) u96 96),(R Z7821 u116 116),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1346,(R (R Z5612 u32 32) u96 96),Z1346,Z1346⟩,⟨(R u110 (R u77 Z2330 77) 110),(R Z6726 u70 70),(R u110 (R u77 Z2330 77) 110),(R u110 (R u77 Z2330 77) 110)⟩,⟨Z3337,(R Z7224 u47 47),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z5075 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1736,(R Z5789 u112 112),Z1736,Z1736⟩,⟨(R u53 Z2728 53),(R (R Z6873 u64 64) u70 70),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3601,(R (R Z7424 u80 80) u94 94),Z3601,Z3601⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1998 u47 47),Z6182,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2878,(R Z6981 u64 64),Z2878,Z2878⟩,⟨Z3806,Z7540,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4328 u91 91),(R (R Z7731 u47 47) u64 64),(R u65 Z33 65)⟩,⟨Z1189,(R (R Z5519 u32 32) u96 96),Z1189,Z1189⟩,⟨Z2189,(R (R Z6557 u47 47) u94 94),Z2189,Z2189⟩,⟨(R u124 Z3097 124),(R (R Z7126 u74 74) u116 116),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4506 u102 102),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1447,(R (R Z5631 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2472,(R Z6752 u70 70),Z2472,Z2472⟩,⟨Z3405,(R Z7246 u116 116),Z3405,Z3405⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z5131 u102 102) u112 112),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1796,Z5855,Z1796,Z1796⟩,⟨(R u117 Z2748 117),(R Z6896 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3680,(R (R Z7447 u80 80) u94 94),Z3680,Z3680⟩⟩,⟨⟨(R u53 Z1039 53),Z5381,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2021,(R Z6298 u80 80),Z2021,Z2021⟩,⟨(R Z2910 u116 116),(R Z7007 u116 116),(R Z2910 u116 116),(R Z2910 u116 116)⟩,⟨Z3854,(R Z7585 u47 47),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4422 u32 32) u96 96) u102 102),(R (R Z7758 u64 64) u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1233 u96 96),Z5553,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2235,(R Z6618 u47 47),Z2235,Z2235⟩,⟨Z3158,(R (R Z7155 u47 47) u74 74),Z3158,Z3158⟩⟩,⟨⟨(R (R Z384 u70 70) u80 80),Z4588,(R (R Z384 u70 70) u80 80),(R (R Z384 u70 70) u80 80)⟩,⟨Z1553,(R Z5653 u102 102),Z1553,Z1553⟩,⟨Z2583,(R Z6797 u70 70),Z2583,Z2583⟩,⟨Z3493,Z7273,Z3493,Z3493⟩⟩,⟨⟨Z888,(R (R (R Z5235 u32 32) u96 96) u102 102),Z888,Z888⟩,⟨(R u4 Z1831 4),(R Z6006 u70 70),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2780 117),(R Z6916 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3726,(R (R Z7472 u80 80) u116 116),Z3726,Z3726⟩⟩,⟨⟨Z1087,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1087,Z1087⟩,⟨Z2044,Z6354,Z2044,Z2044⟩,⟨(R u121 Z2933 121),(R Z7026 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3885,(R Z7624 u47 47),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4439 u32 32) u96 96),(R Z7789 u116 116),(R u68 Z163 68)⟩,⟨Z1299,(R (R (R Z5594 u32 32) u96 96) u102 102),Z1299,Z1299⟩,⟨(R u124 Z2271 124),(R Z6672 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3245,(R Z7196 u80 80),Z3245,Z3245⟩⟩,⟨⟨(R u15 Z505 15),(R Z4652 u112 112),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R Z5692 u102 102) u112 112),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R Z2663 u116 116),(R (R Z6838 u64 64) u70 70),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3563,(R Z7400 u80 80),Z3563,Z3563⟩⟩,⟨⟨Z938,Z5276,Z938,Z938⟩,⟨(R u117 Z1909 117),(R (R Z6110 u74 74) u80 80),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2821 53),Z6954,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3775,(R Z7500 u64 64),Z3775,Z3775⟩⟩,⟨⟨Z1132,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1132,Z1132⟩,⟨(R u57 Z2089 57),Z6422,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2953 57),(R (R Z7051 u74 74) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨Z4198,(R Z7665 u116 116),Z4198,Z4198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4290,Z7699,(R u65 Z21 65)⟩,⟨Z1169,(R Z5501 u91 91),Z1169,Z1169⟩,⟨(R Z2157 u46 46),Z6502,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R Z7104 u47 47) u74 74),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z4465 u32 32) u96 96),(R Z7826 u64 64),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1363,(R (R Z5617 u32 32) u96 96),Z1363,Z1363⟩,⟨(R u110 (R u78 Z2384 78) 110),(R (R Z6731 u70 70) u74 74),(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨Z3352,Z7229,Z3352,Z3352⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5102 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1760 u102 102),(R Z5797 u112 112),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u53 Z2735 53),(R (R (R Z6883 u64 64) u70 70) u116 116),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3632,(R (R Z7431 u47 47) u80 80),Z3632,Z3632⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z5350 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2004,Z6197,Z2004,Z2004⟩,⟨(R Z2883 u64 64),(R Z6989 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3826,(R Z7554 u47 47),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4344 u91 91) u112 112),(R Z7736 u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1208 u32 32),(R (R Z5525 u102 102) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2215 u47 47),(R (R Z6565 u64 64) u94 94),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 (R Z3102 u116 116) 124),(R (R Z7131 u74 74) u94 94),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4512 u102 102),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1472 u13 13),(R (R (R Z5636 u32 32) u96 96) u112 112),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6758 u70 70),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3415,(R (R Z7256 u64 64) u94 94),Z3415,Z3415⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5161,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1803,Z5923,Z1803,Z1803⟩,⟨(R u117 Z2752 117),(R Z6902 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3686,(R (R (R Z7452 u64 64) u80 80) u94 94),Z3686,Z3686⟩⟩,⟨⟨(R u117 Z1056 117),Z5389,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2025,(R (R Z6310 u80 80) u94 94),Z2025,Z2025⟩,⟨(R u57 Z2917 57),Z7011,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3873,(R (R Z7595 u94 94) u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4426 u32 32) u96 96),(R (R (R Z7766 u47 47) u94 94) u116 116),(R u4 Z146 4)⟩,⟨(R u57 Z1242 57),(R Z5570 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,Z6630,Z2239,Z2239⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7162 u64 64) u74 74),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4608,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u15 Z1567 15),(R Z5659 u102 102),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2608 u116 116),(R (R Z6805 u64 64) u70 70),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3503,Z7278,Z3503,Z3503⟩⟩,⟨⟨Z899,(R (R Z5239 u32 32) u96 96),Z899,Z899⟩,⟨(R u4 Z1837 4),(R (R Z6026 u64 64) u70 70),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2786 117),(R Z6935 u80 80),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3732,(R (R Z7477 u80 80) u116 116),Z3732,Z3732⟩⟩,⟨⟨Z1095,(R (R Z5424 u91 91) u112 112),Z1095,Z1095⟩,⟨Z2052,Z6370,Z2052,Z2052⟩,⟨(R u121 Z2937 121),(R (R Z7034 u47 47) u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z4127,Z7637,Z4127,Z4127⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4443 u32 32) u96 96) u112 112),(R Z7800 u47 47),(R u68 Z167 68)⟩,⟨Z1305,(R (R Z5599 u32 32) u96 96),Z1305,Z1305⟩,⟨(R u124 Z2284 124),(R Z6688 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3257,(R (R Z7201 u64 64) u80 80),Z3257,Z3257⟩⟩,⟨⟨(R Z543 u91 91),(R Z4672 u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u1 Z1668 1),(R Z5703 u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2673,(R (R (R Z6847 u64 64) u70 70) u94 94),Z2673,Z2673⟩,⟨Z3577,(R (R Z7408 u47 47) u80 80),Z3577,Z3577⟩⟩,⟨⟨Z956,(R Z5322 u91 91),Z956,Z956⟩,⟨(R u117 Z1917 117),(R Z6126 u74 74),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2835 117),(R Z6961 u94 94),(R u117 Z2835 117),(R u117 Z2835 117)⟩,⟨Z3782,(R Z7509 u47 47),Z3782,Z3782⟩⟩,⟨⟨Z1137,(R (R Z5446 u91 91) u102 102),Z1137,Z1137⟩,⟨(R u121 Z2112 121),(R Z6442 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7071 u74 74) u80 80),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩,⟨Z4212,(R Z7671 u116 116),Z4212,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4296,(R Z7710 u116 116),(R u65 Z25 65)⟩,⟨Z1176,(R (R Z5510 u32 32) u96 96),Z1176,Z1176⟩,⟨(R u110 Z2163 110),(R Z6538 u94 94),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u121 Z3037 121),(R Z7111 u74 74),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z281,(R Z4476 u102 102),(R Z7835 u116 116),Z281⟩,⟨Z1394,(R (R Z5621 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2439,(R (R Z6740 u70 70) u74 74),Z2439,Z2439⟩,⟨Z3359,(R Z7235 u47 47),Z3359,Z3359⟩⟩,⟨⟨(R u78 (R u77 Z634 77) 78),(R (R Z5118 u32 32) u96 96),(R u78 (R u77 Z634 77) 78),(R u78 (R u77 Z634 77) 78)⟩,⟨(R Z1764 u102 102),Z5806,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u117 Z2739 117),(R Z6888 u74 74),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3641,(R Z7435 u80 80),Z3641,Z3641⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z5356 u102 102) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2009,Z6210,Z2009,Z2009⟩,⟨Z2899,(R Z6996 u94 94),Z2899,Z2899⟩,⟨Z3830,Z7570,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4364 u91 91),(R Z7742 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1215,Z5536,Z1215,Z1215⟩,⟨Z2222,Z6582,Z2222,Z2222⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7139 u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4556,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u77 Z1490 77),(R (R Z5641 u32 32) u96 96),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6781 u70 70) u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3427,(R Z7263 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z845 65),Z5188,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,(R Z5974 u70 70),Z1814,Z1814⟩,⟨(R u53 Z2756 53),(R Z6907 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3707,(R (R Z7459 u80 80) u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u117 Z1064 117),(R Z5399 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2029,(R Z6322 u80 80),Z2029,Z2029⟩,⟨(R u57 Z2922 57),Z7016,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3877,(R Z7602 u47 47),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4431 u32 32) u96 96),(R Z7773 u47 47),(R u4 Z155 4)⟩,⟨(R u121 Z1271 121),Z5586,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2243,(R Z6650 u64 64),Z2243,Z2243⟩,⟨Z3211,(R (R (R Z7170 u47 47) u74 74) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z428 65),(R Z4624 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1571,(R Z5676 u102 102),Z1571,Z1571⟩,⟨Z2613,(R Z6821 u70 70),Z2613,Z2613⟩,⟨Z3539,(R Z7284 u47 47),Z3539,Z3539⟩⟩,⟨⟨Z911,(R (R Z5243 u32 32) u96 96),Z911,Z911⟩,⟨(R u68 Z1853 68),(R Z6061 u94 94),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2807 53),(R Z6941 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3738,(R (R Z7482 u64 64) u80 80),Z3738,Z3738⟩⟩,⟨⟨(R (R Z1123 u70 70) u94 94),(R (R (R Z5432 u32 32) u91 91) u96 96),(R (R Z1123 u70 70) u94 94),(R (R Z1123 u70 70) u94 94)⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z6398 u64 64),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u121 Z2941 121),(R Z7041 u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨(R Z4142 u102 102),(R Z7643 u94 94),(R Z4142 u102 102),(R Z4142 u102 102)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4448 u32 32) u96 96),(R Z7807 u64 64),(R u68 Z171 68)⟩,⟨Z1329,(R (R Z5603 u32 32) u96 96),Z1329,Z1329⟩,⟨(R (R (R Z2318 u13 13) u46 46) u47 47),(R Z6714 u70 70),(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47)⟩,⟨Z3263,Z7207,Z3263,Z3263⟩⟩,⟨⟨(R u4 Z548 4),Z4694,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1698 65),Z5728,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2690 u60 60),(R (R Z6861 u70 70) u116 116),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3585,(R Z7412 u80 80),Z3585,Z3585⟩⟩,⟨⟨(R Z968 u91 91),(R Z5333 u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1937,(R Z6138 u74 74),Z1937,Z1937⟩,⟨(R u117 Z2845 117),Z6971,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3791,(R Z7519 u47 47),Z3791,Z3791⟩⟩,⟨⟨Z1153,(R Z5472 u91 91),Z1153,Z1153⟩,⟨(R u121 Z2121 121),(R Z6453 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2977 121),(R (R Z7076 u74 74) u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩,⟨Z4230,(R Z7676 u116 116),Z4230,Z4230⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31486 ok31486)
