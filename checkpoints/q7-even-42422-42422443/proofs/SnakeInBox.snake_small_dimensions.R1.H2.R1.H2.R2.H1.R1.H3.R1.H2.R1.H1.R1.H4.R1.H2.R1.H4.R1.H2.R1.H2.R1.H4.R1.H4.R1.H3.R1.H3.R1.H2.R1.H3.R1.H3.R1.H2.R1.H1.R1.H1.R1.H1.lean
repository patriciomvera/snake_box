import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s33820 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391803) (lf 10737877024) (lf 90117)) (node (lf 11745435815) (lf 138547525812308) (lf 11745435815) (lf 11745435815)) (node (lf 15638012101) (lf 1144016568389845050) (lf 15638012101) (lf 15638012101)) (node (lf 9150634525732254580904) (lf 1022408385615937568) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1384593) (lf 3424615) (lf 120958090969136) (lf 1384593)) (node (lf 26941189349415) (lf 8412526040109193527340) (lf 26941189349415) (lf 26941189349415)) (node (lf 102762974708232082422267924) (lf 138553095848026) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13577312605488510992432) (lf 1022435876628267088) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013707411) (lf 810743599364210734) (lf 14899970140) (lf 12013707411)) (node (lf 33538930286613) (lf 9371756733043346669614) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733373595) (lf 1135032458745249876) (lf 121510733373595) (lf 121510733373595)) (node (lf 8523800663) (lf 84671925010446) (lf 8523800663) (lf 8523800663))) (node (node (lf 14832279693) (lf 638983) (lf 14832279693) (lf 14832279693)) (node (lf 12819325103) (lf 8855274923874838855732) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076771388835266596) (lf 1022413881831981068) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 1044916484390223892) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 3293511) (lf 747687702123823140) (lf 1204359)) (node (lf 7046832169) (lf 1144031961552699397) (lf 7046832169) (lf 7046832169)) (node (lf 44535523139599) (lf 9298140900131284402234) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941731) (lf 124805576097828) (lf 1941731) (lf 1941731))) (node (node (lf 11476885643) (lf 3359091) (lf 1818680) (lf 11476885643)) (node (lf 105015105904807) (lf 11543412780) (lf 105015105904807) (lf 105015105904807)) (node (lf 119311441649815) (lf 139653412798566) (lf 119311441649815) (lf 119311441649815)) (node (lf 974965) (lf 15571116136) (lf 974965) (lf 974965))) (node (node (lf 810731505810817156) (lf 1026916381612605486) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819161239) (lf 126455514972206) (lf 12819161239) (lf 12819161239)) (node (lf 16980386013) (lf 8486511197877514797142) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543863466164280) (lf 7305658328797149446158) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4228046863) (lf 15301927012) (lf 4228046863) (lf 4228046863)) (node (lf 13624729795) (lf 963869282075836468) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 1022425976594284558) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227925) (lf 7305631311597431685142) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1220741) (lf 3490133) (lf 8560145024297365651492) (lf 1220741)) (node (lf 11611234443) (lf 1117018060839911524) (lf 11611234443) (lf 11611234443)) (node (lf 12396716465226540187664) (lf 688206) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7584194605) (lf 1022431476434206768) (lf 7584194605) (lf 7584194605))) (node (node (lf 95667176464518) (lf 3473789) (lf 1818684) (lf 95667176464518)) (node (lf 132503030849709) (lf 1135001672419541036) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106603545) (lf 1080981565829988430) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056439) (lf 87970325725196) (lf 2056439) (lf 2056439))) (node (node (lf 3825475609) (lf 98961684070407) (lf 3825475609) (lf 3825475609)) (node (lf 1405189058262794264) (lf 1116988373153251374) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 53332287299617) (lf 9150621008329054142554) (lf 53332287299617) (lf 53332287299617)) (node (lf 2072827) (lf 999907978457432078) (lf 2072827) (lf 2072827))) (node (node (lf 1335331) (lf 17046683653) (lf 1335331) (lf 1335331)) (node (lf 56630151028807) (lf 9371927873127721943092) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273498697) (lf 1022435872601735188) (lf 57731273498697) (lf 57731273498697)) (node (lf 3195173) (lf 114359276273686) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335889) (lf 3539291) (lf 108862791794726) (lf 335889)) (node (lf 90673421238059478307651620) (lf 1144050653250650119) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698602707) (lf 16643981396) (lf 14698602707) (lf 14698602707)) (node (lf 8523735143) (lf 124809065988156) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940559) (lf 837764097616855084) (lf 999920076709396548) (lf 14026940559)) (node (lf 1482931) (lf 8855464070661142249516) (lf 1482931) (lf 1482931)) (node (lf 136904298930377) (lf 1144050653250650190) (lf 136904298930377) (lf 136904298930377)) (node (lf 8389566517) (lf 999920072951300108) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550627475) (lf 12483338298) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504365) (lf 9371954891426951331886) (lf 33539064504365) (lf 33539064504365)) (node (lf 1013431976714764448) (lf 9150621013826612281444) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1720444884832141422) (lf 720657308266528788) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 125905692565667) (lf 138547391594574) (lf 125905692565667) (lf 125905692565667)) (node (lf 4899528773) (lf 12482936890) (lf 4899528773) (lf 4899528773)) (node (lf 136904835916005) (lf 15234940950) (lf 136904835916005) (lf 136904835916005)) (node (lf 3522863) (lf 104463939911706) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 548871) (lf 3522875) (lf 104464342564896) (lf 548871)) (node (lf 15503515811) (lf 1026938369496236037) (lf 15503515811) (lf 15503515811)) (node (lf 8560262142083443769540) (lf 1080966172667183162) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 893027) (lf 1022424878290599968) (lf 893027) (lf 893027))) (node (node (lf 1646761) (lf 3359083) (lf 114354578489400) (lf 1646761)) (node (lf 34637770711055) (lf 9297969755648862617644) (lf 34637770711055) (lf 34637770711055)) (node (lf 48934106587207) (lf 131956428636256) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507192074417) (lf 124809469689944) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161207443) (lf 11678031918) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 8043618181331607306286) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9224371956933029675162) (lf 1135033558256894036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712130775) (lf 7969714093854136991758) (lf 16712130775) (lf 16712130775))) (node (node (lf 120957017735308) (lf 688135) (lf 120957017735308) (lf 120957017735308)) (node (lf 12752126112) (lf 12080283700) (lf 12752126112) (lf 12752126112)) (node (lf 134705812644005) (lf 1022431474018287628) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227913) (lf 108861583835156) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3440975) (lf 792723698397610020) (lf 1335435)) (node (lf 15637749927) (lf 1080983764853276677) (lf 15637749927) (lf 15637749927)) (node (lf 12322920481182758551622) (lf 8855446063959214129210) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1958115) (lf 1044959919126413348) (lf 1958115) (lf 1958115))) (node (node (lf 9887652990688889487364) (lf 3375481) (lf 1044939574134423612) (lf 9887652990688889487364)) (node (lf 8781442908838841073806) (lf 125355869110316) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804653068439) (lf 138555109113976) (lf 135804653068439) (lf 135804653068439)) (node (lf 974947) (lf 78074720927756) (lf 974947) (lf 974947))) (node (node (lf 10256777027746147745798) (lf 1116988374160179246) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 104465551376534) (lf 139649654702126) (lf 104465551376534) (lf 104465551376534)) (node (lf 140202833862871) (lf 8855473100950141190230) (lf 140202833862871) (lf 140202833862871)) (node (lf 136905641238745) (lf 891790796243009550) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1288063580033433614) (lf 16107044869) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 1613893) (lf 1080962874132299828) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 138003608616974) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162391) (lf 90170020102166) (lf 3162391) (lf 3162391)))) (node (node (node (lf 122887) (lf 3473751) (lf 118758262374436) (lf 122887)) (node (lf 12550758563) (lf 1135032459349426276) (lf 12550758563) (lf 12550758563)) (node (lf 132506252353681) (lf 15301640270) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177957) (lf 15235153968) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731791) (lf 3383707) (lf 7969930293024530235454) (lf 2214731791)) (node (lf 11879686313) (lf 9150548925446248644652) (lf 11879686313) (lf 11879686313)) (node (lf 66526426865737) (lf 1035947767908483150) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056371) (lf 90169349013516) (lf 2056371) (lf 2056371))) (node (node (lf 10805780631) (lf 1026919677798285317) (lf 10805780631) (lf 10805780631)) (node (lf 33539064487963) (lf 8412679163596036030510) (lf 33539064487963) (lf 33539064487963)) (node (lf 1585320401054597152) (lf 9298276025712291807322) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 2072701) (lf 999913476015652878) (lf 2072701) (lf 2072701))) (node (node (lf 11476967587) (lf 5637783557) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 9371954894725486215220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 16845537300) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162407) (lf 14899396630) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598057) (lf 3440993) (lf 127554489745446) (lf 598057)) (node (lf 97318390292645) (lf 6862972516317008347180) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 123159664394326) (lf 14698569875) (lf 14698569875)) (node (lf 8523735087) (lf 1007676) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879587985) (lf 94563234840581) (lf 999920076843614278) (lf 11879587985)) (node (lf 1532083) (lf 9150620983040286703660) (lf 1532083) (lf 1532083)) (node (lf 1117015867454570648) (lf 1080981565829988436) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16980582645) (lf 8559955861018387841038) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698373275) (lf 963872580610506757) (lf 14698373275) (lf 14698373275)) (node (lf 1423171021246464044) (lf 8855473078959908634670) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 827491) (lf 9372026978707803340900) (lf 827491) (lf 827491)) (node (lf 14093884496544902529086) (lf 7674584206371291693076) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6641602578041397330052) (lf 139647037456462) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416069) (lf 125356808634426) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404841) (lf 1022408385213284378) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260721) (lf 14899429402) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286739) (lf 3178821) (lf 108862389141536) (lf 286739)) (node (lf 2751782949) (lf 1035945571099918422) (lf 2751782949) (lf 2751782949)) (node (lf 5302214667) (lf 8043744288718243676218) (lf 5302214667) (lf 5302214667)) (node (lf 1007727) (lf 1022438072430329888) (lf 1007727) (lf 1007727))) (node (node (lf 1812045835) (lf 3539307) (lf 972881979022753848) (lf 1812045835)) (node (lf 91277957943849737030778894) (lf 837764094328520748) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 103367511405016791359471638) (lf 126459138850916) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507057660081) (lf 14496522328) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1220629) (lf 95666571952174) (lf 1220629) (lf 1220629)) (node (lf 134152566751396) (lf 9150422825756193669166) (lf 134152566751396) (lf 134152566751396)) (node (lf 1810525) (lf 1144046255204073556) (lf 1810525) (lf 1810525)) (node (lf 2089207) (lf 6125057700878335901710) (lf 2089207) (lf 2089207))) (node (node (lf 2214813711) (lf 14362402902) (lf 2214813711) (lf 2214813711)) (node (lf 1441952) (lf 125356405981236) (lf 1441952) (lf 1441952)) (node (lf 9003074085041039229092) (lf 1022398488803180558) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195149) (lf 120956211920916) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597603) (lf 3244369) (lf 855774093315080228) (lf 1597603)) (node (lf 1400875) (lf 1135026961925505114) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 8855464078357723643962) (lf 1712209) (lf 1712209)) (node (lf 1859787) (lf 1022425978204897318) (lf 1859787) (lf 1859787))) (node (node (lf 11611021453) (lf 3473785) (lf 122059078811708) (lf 11611021453)) (node (lf 1450033) (lf 138550008840236) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571222) (lf 123151745450062) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 811059) (lf 675616913677795340) (lf 811059) (lf 811059))) (node (node (lf 1253401) (lf 1144009971790233646) (lf 1253401) (lf 1253401)) (node (lf 135252682260630) (lf 1026916379263615022) (lf 135252682260630) (lf 135252682260630)) (node (lf 1144037465621479638) (lf 8486511200076538052698) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1121531563521933528) (lf 122055320633358) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1297089471455625232) (lf 16643981317) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 11953940559313576148996) (lf 9298122882434240004148) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266394310) (lf 16845488142) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293463) (lf 10066788374) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1171591) (lf 3227993) (lf 8560081975002093977638) (lf 1171591)) (node (lf 26941055131661) (lf 1080990363466727526) (lf 26941055131661) (lf 26941055131661)) (node (lf 131956429430928) (lf 16912449614) (lf 131956429430928) (lf 131956429430928)) (node (lf 15906676909) (lf 124807857881144) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 3506559) (lf 118760007204926) (lf 3288473613)) (node (lf 16174686377) (lf 8855419034664868462636) (lf 16174686377) (lf 16174686377)) (node (lf 103972048106303450790821912) (lf 1135030259721961550) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 9224480056518695862450) (lf 891789696731381772) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563942553) (lf 1035926879268028468) (lf 14563942553) (lf 14563942553)) (node (lf 94905178115550791936065562) (lf 8412697177994545545262) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123710025179345) (lf 9298185957018279116896) (lf 123710025179345) (lf 123710025179345)) (node (lf 14020088513050675216444) (lf 999920073085517838) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1351717) (lf 125351037091845) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 9298185932829023305780) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454227497) (lf 1022413882503069718) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309863) (lf 87971265249306) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253511) (lf 3375461) (lf 11811651632) (lf 1253511)) (node (lf 130303739076749) (lf 8855220876281263800364) (lf 130303739076749) (lf 130303739076749)) (node (lf 46734814781461) (lf 136353804124246) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194287) (lf 1022425980218163268) (lf 16175194287) (lf 16175194287))) (node (node (lf 1543675923) (lf 1026915282100977708) (lf 118761215164496) (lf 1543675923)) (node (lf 12550824083) (lf 9372062976718496792620) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 1117012562409111636) (lf 1794139) (lf 1794139)) (node (lf 16980549813) (lf 675618013189423118) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805797005) (lf 1026922978682372154) (lf 10805797005) (lf 10805797005)) (node (lf 8523341883) (lf 9298276001523035996206) (lf 8523341883) (lf 8523341883)) (node (lf 1892579) (lf 9298276032309361573990) (lf 1892579) (lf 1892579)) (node (lf 1148555360443678910) (lf 96766955749396) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 8412526040113757855876) (lf 126452763508820) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047094345) (lf 138550948364346) (lf 7047094345) (lf 7047094345)) (node (lf 132506789388457) (lf 1022431474957811738) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424565) (lf 999889287967440928) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 999920074293477408) (lf 1138821)) (node (lf 3288670245) (lf 1117010364258517078) (lf 3288670245) (lf 3288670245)) (node (lf 14698504387) (lf 8265123232001670463546) (lf 14698504387) (lf 14698504387)) (node (lf 811051) (lf 16845635616) (lf 811051) (lf 811051))) (node (node (lf 13624254603) (lf 3441009) (lf 13288128568) (lf 13624254603)) (node (lf 97318524477583) (lf 9150422824656682041388) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311441748119) (lf 139653278580836) (lf 119311441748119) (lf 119311441748119)) (node (lf 8892402629997261095088) (lf 127558584352872) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10182981044251920580612) (lf 981880385204600878) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 134152566636692) (lf 117659421818926) (lf 134152566636692) (lf 134152566636692)) (node (lf 68725987057749) (lf 8265123247394833252438) (lf 68725987057749) (lf 68725987057749)) (node (lf 2039929) (lf 7305649321597894688782) (lf 2039929) (lf 2039929))) (node (node (lf 4228128783) (lf 15033171973) (lf 4228128783) (lf 4228128783)) (node (lf 5570617411) (lf 139650057355316) (lf 5570617411) (lf 5570617411)) (node (lf 1892455) (lf 1022407284896333838) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 7010456384819777716246) (lf 3326221) (lf 3326221)))) (node (node (node (lf 172037) (lf 3375445) (lf 855774093315112996) (lf 172037)) (node (lf 3959775267) (lf 1080989262411497477) (lf 3959775267) (lf 3959775267)) (node (lf 62127843434513) (lf 9372026955618059157562) (lf 62127843434513) (lf 62127843434513)) (node (lf 9224444023323630321834) (lf 16845684774) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5301985295) (lf 3375485) (lf 122060286918716) (lf 5301985295)) (node (lf 11215841098488869093392) (lf 1026915279751987244) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 981902372551442510) (lf 1777753) (lf 1777753)) (node (lf 2056437) (lf 6125039685380314759180) (lf 2056437) (lf 2056437))) (node (node (lf 5972893719) (lf 12080685108) (lf 5972893719) (lf 5972893719)) (node (lf 1405154423310975000) (lf 1135002771931119662) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1843297) (lf 9371954915616207143002) (lf 1843297) (lf 1843297)) (node (lf 1024123) (lf 7969849201842958352398) (lf 1024123) (lf 1024123))) (node (node (lf 15100813457) (lf 16912449541) (lf 15100813457) (lf 15100813457)) (node (lf 1026930679425286276) (lf 8486484157588052852788) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870067985174806694) (lf 1022413882368851988) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244321) (lf 104463671476246) (lf 3244321) (lf 3244321)))) (node (node (node (lf 139271) (lf 3391835) (lf 122056931246118) (lf 139271)) (node (lf 33538393350157) (lf 1135033558256893959) (lf 33538393350157) (lf 33538393350157)) (node (lf 5839167571) (lf 15033172052) (lf 5839167571) (lf 5839167571)) (node (lf 7584211047) (lf 2056248) (lf 7584211047) (lf 7584211047))) (node (node (lf 5436219409) (lf 138547391594503) (lf 14899724350) (lf 5436219409)) (node (lf 3959857203) (lf 8486511174787770613804) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930391) (lf 1135032458745249870) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121131093) (lf 104463000387596) (lf 8121131093) (lf 8121131093))) (node (node (lf 3959644171) (lf 1116991671687872519) (lf 3959644171) (lf 3959644171)) (node (lf 1126004372998078634) (lf 9371927869829187059758) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709890961569) (lf 9298240000213807661152) (lf 123709890961569) (lf 123709890961569)) (node (lf 139105000128748) (lf 82473304375316) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 88253503491431971867082756) (lf 126452897726542) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 9150666023434607001652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751456828358694338600) (lf 1022435872735952918) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359023) (lf 10335223834) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1253509) (lf 3506533) (lf 108863462883376) (lf 1253509)) (node (lf 1062946280693907596) (lf 810742496161595436) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51132995510293) (lf 125358956118106) (lf 51132995510293) (lf 51132995510293)) (node (lf 1144046262788341934) (lf 124809469542470) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 3422740499) (lf 1080958477629521964) (lf 127557308317776) (lf 3422740499)) (node (lf 31339638579221) (lf 8264952088618760306734) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584816600607743361050) (lf 1144037459110920276) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8523817079) (lf 82472901722126) (lf 8523817079) (lf 8523817079))) (node (node (lf 14832328845) (lf 1135009369605242938) (lf 14832328845) (lf 14832328845)) (node (lf 17114325179) (lf 837768492375031860) (lf 17114325179) (lf 17114325179)) (node (lf 59930430971973) (lf 1022401787203895308) (lf 59930430971973) (lf 59930430971973)) (node (lf 3293443) (lf 855765297222090772) (lf 3293443) (lf 3293443))) (node (node (lf 10846892702916925472774) (lf 136348502523988) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14564270279) (lf 1026922976333381690) (lf 14564270279) (lf 14564270279)) (node (lf 136905372803241) (lf 1044959918455324698) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227961) (lf 91270202834976) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 90119) (lf 3440955) (lf 122056528592928) (lf 90119)) (node (lf 127005338443943) (lf 139646433132549) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564335817) (lf 981886979388637242) (lf 14564335817) (lf 14564335817)) (node (lf 9150666052579047833768) (lf 1022413883174158368) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1646737) (lf 3457383) (lf 14899609648) (lf 1646737)) (node (lf 34637904994343) (lf 8486313016404165951532) (lf 34637904994343) (lf 34637904994343)) (node (lf 102762974726246480931749908) (lf 139652607492186) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 111225344864161882050265136) (lf 1044959922079203408) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14161191059) (lf 837765197128482862) (lf 127558113624156) (lf 14161191059)) (node (lf 31339638464533) (lf 102266258800686) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610245066907) (lf 1144039658134208596) (lf 122610245066907) (lf 122610245066907)) (node (lf 7986798679) (lf 6051252710184853962766) (lf 7986798679) (lf 7986798679))) (node (node (lf 87971266199692) (lf 1105998) (lf 87971266199692) (lf 87971266199692)) (node (lf 17114325179) (lf 9297996781644673400884) (lf 17114325179) (lf 17114325179)) (node (lf 130307766132933) (lf 124803965485068) (lf 130307766132933) (lf 130307766132933)) (node (lf 3383707) (lf 9932603412) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335431) (lf 3342663) (lf 8560036937906308562980) (lf 1335431)) (node (lf 7046897705) (lf 1008926172224684122) (lf 7046897705) (lf 7046897705)) (node (lf 44535523106831) (lf 9371927876426256826426) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056429) (lf 1022425978070679588) (lf 2056429) (lf 2056429))) (node (node (lf 13624369291) (lf 3391859) (lf 15570108472) (lf 13624369291)) (node (lf 105015105872015) (lf 117659287601196) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609976631447) (lf 136355548954736) (lf 122609976631447) (lf 122609976631447)) (node (lf 958563) (lf 5903597691702104670220) (lf 958563) (lf 958563))) (node (node (lf 1237015) (lf 1035923580867362862) (lf 1237015) (lf 1237015)) (node (lf 16577454247) (lf 131953073193006) (lf 16577454247) (lf 16577454247)) (node (lf 138553499295962) (lf 8855446079352376918102) (lf 138553499295962) (lf 138553499295962)) (node (lf 13872496543863466033208) (lf 91268994875406) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1288063580436119574) (lf 15435874309) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 14161600707) (lf 981883680853753908) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 1022431474152505358) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277077) (lf 7674566193072293806102) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1351813) (lf 3359063) (lf 104464611000356) (lf 1351813)) (node (lf 11745452195) (lf 1117018059967332359) (lf 11745452195) (lf 11745452195)) (node (lf 101553901350691461298454544) (lf 14362001486) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8389501029) (lf 1022435874480783408) (lf 8389501029) (lf 8389501029))) (node (node (lf 95667109314694) (lf 3506557) (lf 15570108476) (lf 95667109314694)) (node (lf 11879702697) (lf 1144008871808499756) (lf 11879702697) (lf 11879702697)) (node (lf 66526963769431) (lf 1135024762163740750) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023651) (lf 7010501415318493364236) (lf 2023651) (lf 2023651))) (node (node (lf 5972959257) (lf 98965106884660) (lf 5972959257) (lf 5972959257)) (node (lf 11511308765289616048152) (lf 1135002771931168814) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1585320401323098192) (lf 9298194960918998990938) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2089211) (lf 108861181181966) (lf 2089211) (lf 2089211))) (node (node (lf 2617548835) (lf 17046741118) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 8486511179185817124916) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498665) (lf 1022438071625023508) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227941) (lf 118757322850326) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598033) (lf 3318163) (lf 114360350015526) (lf 598033)) (node (lf 90673421184014633310388236) (lf 1144052852273938437) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14430134467) (lf 16912449620) (lf 14430134467) (lf 14430134467)) (node (lf 7449927759) (lf 127558583386172) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715085) (lf 837764092583575559) (lf 127556503011396) (lf 10805715085)) (node (lf 12550840499) (lf 9298185928430976794668) (lf 12550840499) (lf 12550840499)) (node (lf 136904298930329) (lf 981902372551442516) (lf 136904298930329) (lf 136904298930329)) (node (lf 7852564565) (lf 14899314700) (lf 7852564565) (lf 7852564565))) (node (node (lf 14698111123) (lf 12483354682) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860085) (lf 8486529190285791756334) (lf 68723570860085) (lf 68723570860085)) (node (lf 1013431976714698912) (lf 9298194966416557129828) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 14093884496544902529086) (lf 999887088138846228) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125906229436579) (lf 138546787237895) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416071) (lf 117660227125306) (lf 5436416071) (lf 5436416071)) (node (lf 128108608659657) (lf 16845553686) (lf 128108608659657) (lf 128108608659657)) (node (lf 3178801) (lf 114359544709146) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 155659) (lf 3244349) (lf 7674728328156437577760) (lf 155659)) (node (lf 15503581351) (lf 1026938371845161046) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 1116994970223018042) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 1022425977802244128) (lf 893003) (lf 893003))) (node (node (lf 7379454317793767374980) (lf 3391851) (lf 14898659384) (lf 7379454317793767374980)) (node (lf 91277957943850287122169894) (lf 9371756731943835041836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48934106488855) (lf 136354475212896) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507191877809) (lf 1044959922616074328) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013756563) (lf 11678048302) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 8264979110216524578862) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029609626) (lf 1144040757645852756) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2040055) (lf 8117288046444081840142) (lf 2040055) (lf 2040055))) (node (node (lf 120956615032972) (lf 1106004) (lf 120956615032972) (lf 120956615032972)) (node (lf 1556656) (lf 117659824472116) (lf 1556656) (lf 1556656)) (node (lf 128108474179749) (lf 1044959917515800588) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260681) (lf 114359142055956) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3457359) (lf 7010555471708161441828) (lf 1597579)) (node (lf 11879653541) (lf 1080983766262743130) (lf 11879653541) (lf 11879653541)) (node (lf 12322920481182758551566) (lf 9298167921729048674362) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2056431) (lf 15235055652) (lf 2056431) (lf 2056431))) (node (node (lf 1206973497100812292) (lf 3408249) (lf 12751192124) (lf 1206973497100812292)) (node (lf 8781505959783715651726) (lf 126455380754476) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804116066455) (lf 139654620758136) (lf 135804116066455) (lf 135804116066455)) (node (lf 974931) (lf 6051198665889813790732) (lf 974931) (lf 974931))) (node (node (lf 14429659287) (lf 1135002772535476270) (lf 14429659287) (lf 14429659287)) (node (lf 135252682358950) (lf 95663149400110) (lf 135252682358950) (lf 135252682358950)) (node (lf 140202699612375) (lf 9298194958719975735382) (lf 140202699612375) (lf 140202699612375)) (node (lf 1121531563521933528) (lf 9529917454) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1318945) (lf 16107217008) (lf 1318945) (lf 1318945)) (node (lf 55531042021443) (lf 1135006070466052148) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608413863) (lf 1044959917650018318) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211543) (lf 747680005273993238) (lf 3211543) (lf 3211543)))) (node (node (node (lf 188423) (lf 3490135) (lf 14899511332) (lf 188423)) (node (lf 12550758539) (lf 1135032459483644004) (lf 12550758539) (lf 12550758539)) (node (lf 131956429430984) (lf 15435874382) (lf 131956429430984) (lf 131956429430984)) (node (lf 16980517101) (lf 16845766704) (lf 16980517101) (lf 16980517101))) (node (node (lf 3288473615) (lf 3408255) (lf 114361960628286) (lf 3288473615)) (node (lf 11879686289) (lf 8265123224305089069100) (lf 11879686289) (lf 11879686289)) (node (lf 66526426865689) (lf 1135026961187029070) (lf 66526426865689) (lf 66526426865689)) (node (lf 1859795) (lf 91268860657676) (lf 1859795) (lf 1859795))) (node (node (lf 14563877015) (lf 1026919680013271092) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665770) (lf 8855401021365870575662) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123710025212121) (lf 9372063002007264231514) (lf 123710025212121) (lf 123710025212121)) (node (lf 68726792364093) (lf 114358739402766) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12013838499) (lf 117656804573262) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 8486529193584326639668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 1022401787874983958) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211559) (lf 127553416003606) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605869320014184452) (lf 3473761) (lf 1044931877552980016) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 95669054717996) (lf 95119232770189) (lf 95119232770189)) (node (lf 981902380672499858) (lf 125358687682646) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7449731119) (lf 2056252) (lf 7449731119) (lf 7449731119))) (node (node (lf 14027071633) (lf 94566926155820) (lf 120959567364166) (lf 14027071633)) (node (lf 1466531) (lf 9298194935630231552044) (lf 1466531) (lf 1466531)) (node (lf 1117012018962432152) (lf 1117010363385823316) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712114405) (lf 81373390077966) (lf 16712114405) (lf 16712114405))) (node (node (lf 120409073868939) (lf 1008908577555300357) (lf 120409073868939) (lf 120409073868939)) (node (lf 1564735) (lf 9298194936729743179822) (lf 1564735) (lf 1564735)) (node (lf 843875) (lf 9298276031209849946212) (lf 843875) (lf 843875)) (node (lf 140204310257855) (lf 8560027921910960783380) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8412490009117514285188) (lf 119852807913477) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286981) (lf 126456320278586) (lf 5973286981) (lf 5973286981)) (node (lf 136904835915977) (lf 1130494776270176282) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309873) (lf 127553684439066) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3195205) (lf 7969930276531855818784) (lf 548883)) (node (lf 3288670247) (lf 1080981565829988357) (lf 3288670247) (lf 3288670247)) (node (lf 6107521091) (lf 8265105217603160948794) (lf 6107521091) (lf 6107521091)) (node (lf 909387) (lf 138003608764448) (lf 909387) (lf 909387))) (node (node (lf 9597722763) (lf 3285391) (lf 12751192120) (lf 9597722763)) (node (lf 97318524510375) (lf 8043618180232095678508) (lf 97318524510375) (lf 97318524510375)) (node (lf 12618104419007622332438) (lf 131956697071716) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 132506789224625) (lf 16846094424) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 46732801122323) (lf 963865983540641797) (lf 46732801122323) (lf 46732801122323)) (node (lf 134152566751380) (lf 9297996778346138517550) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332555817045) (lf 1135043453861691476) (lf 53332555817045) (lf 53332555817045)) (node (lf 16577781975) (lf 738668407972724750) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228128795) (lf 14630469637) (lf 4228128795) (lf 4228128795)) (node (lf 1597507) (lf 131953475846196) (lf 1597507) (lf 1597507)) (node (lf 8707908163813707907236) (lf 1022399588314824718) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244301) (lf 14899380244) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3260753) (lf 936838887815708708) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 1026943869269082208) (lf 3154485291) (lf 3154485291)) (node (lf 53331750412361) (lf 9150611983537613340730) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859755) (lf 1022431475763118118) (lf 1859755) (lf 1859755))) (node (node (lf 774698310208405636) (lf 3506553) (lf 13288128572) (lf 774698310208405636)) (node (lf 62125695688749) (lf 139649520484396) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076770979996205891734) (lf 131948912214094) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 679987) (lf 82472767504396) (lf 679987) (lf 679987))) (node (node (lf 1677910037) (lf 1144009971924451374) (lf 1677910037) (lf 1677910037)) (node (lf 1107989973884518550) (lf 1035923578652573742) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 139653010940122) (lf 8855446081551400173658) (lf 139653010940122) (lf 139653010940122)) (node (lf 136905708339416) (lf 1044913185855340558) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1319065) (lf 16644087928) (lf 1319065) (lf 1319065)) (node (lf 97926681115941660810297348) (lf 9371909858729212428340) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394278) (lf 1022399588717477908) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408159) (lf 122055857504278) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1237127) (lf 3277145) (lf 96768163708966) (lf 1237127)) (node (lf 33538124898341) (lf 1117019160351539302) (lf 33538124898341) (lf 33538124898341)) (node (lf 1080987069898621072) (lf 17046683726) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16980484269) (lf 124809065988152) (lf 16980484269) (lf 16980484269))) (node (node (lf 5435957261) (lf 3539327) (lf 999920076306743358) (lf 5435957261)) (node (lf 16174686353) (lf 9150566939844758159404) (lf 16174686353) (lf 16174686353)) (node (lf 103972048137830297584074776) (lf 1144037459110920270) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007157) (lf 9395699724) (lf 2007157) (lf 2007157))) (node (node (lf 972865490711134356) (lf 1080962875541815348) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 94905178124557991190806554) (lf 8855419035764380090414) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025179297) (lf 9371972933313251541088) (lf 123710025179297) (lf 123710025179297)) (node (lf 14020088513050138345532) (lf 120955809267726) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 29140078338083) (lf 125353251864654) (lf 29140078338083) (lf 29140078338083)) (node (lf 127008023044291) (lf 8855473082258443518004) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738633) (lf 124804636573718) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440941) (lf 90170288537626) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384583) (lf 3391845) (lf 7969849220534656024624) (lf 1384583)) (node (lf 792728653582860428) (lf 9150368781461153497132) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 51133264076869) (lf 138552827412566) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114718439) (lf 15235317828) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812111379) (lf 1035922481221517356) (lf 999920077514702928) (lf 1812111379)) (node (lf 1482805) (lf 9372080991117006307372) (lf 1482805) (lf 1482805)) (node (lf 12765696388745191374922) (lf 1035951066443415636) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16443547829) (lf 7010438366023221690382) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832378011) (lf 1080966174076698682) (lf 14832378011) (lf 14832378011)) (node (lf 8523341871) (lf 9372080992216517935150) (lf 8523341871) (lf 8523341871)) (node (lf 1859779) (lf 9298276037806919712880) (lf 1859779) (lf 1859779)) (node (lf 1148555360443547838) (lf 855765297222058004) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1368103) (lf 131950321729620) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 139650460008506) (lf 7047159881) (lf 7047159881)) (node (lf 136904835899593) (lf 1022438072027676698) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473717) (lf 90170691190816) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 120957017227296) (lf 1335429)) (node (lf 3825541157) (lf 1135024762163740677) (lf 3825541157) (lf 3825541157)) (node (lf 14698504331) (lf 8412697184591615311930) (lf 14698504331) (lf 14698504331)) (node (lf 614443) (lf 1022408385884373028) (lf 614443) (lf 614443))) (node (node (lf 10403045515) (lf 3457393) (lf 13959299128) (lf 10403045515)) (node (lf 131403519221927) (lf 9297996777246626889772) (lf 131403519221927) (lf 131403519221927)) (node (lf 122610110881991) (lf 131956831289446) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085498367919390896) (lf 1818723) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10182981059645284720644) (lf 981880382318559239) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12819259559) (lf 119858445107246) (lf 12819259559) (lf 12819259559)) (node (lf 139103322218715) (lf 8486484176279750525014) (lf 139103322218715) (lf 139103322218715)) (node (lf 66528440295481) (lf 8560027918612425900046) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1812127759) (lf 15033475168) (lf 1812127759) (lf 1812127759)) (node (lf 13356277955) (lf 1008905279020580916) (lf 13356277955) (lf 13356277955)) (node (lf 65427989127207) (lf 1022408384407977998) (lf 65427989127207) (lf 65427989127207)) (node (lf 3162383) (lf 999883789738131478) (lf 3162383) (lf 3162383)))) (node (node (node (lf 303109) (lf 3391829) (lf 936838887815741476) (lf 303109)) (node (lf 11745468587) (lf 1080989263820882020) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192777) (lf 9298276008120105762874) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941613) (lf 124806381404208) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723237347941498886) (lf 3391869) (lf 14496235580) (lf 81605370723237347941498886)) (node (lf 11216124826914795094032) (lf 981879282807242796) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332287348821) (lf 1008923970718318670) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007267) (lf 7305631306099873546252) (lf 2007267) (lf 2007267))) (node (node (lf 2214797333) (lf 12080021511) (lf 2214797333) (lf 2214797333)) (node (lf 1405189058262892584) (lf 981880382318870574) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 53332555800657) (lf 8486529214475047567450) (lf 53332555800657) (lf 53332555800657)) (node (lf 1040507) (lf 999903580410855438) (lf 1040507) (lf 1040507))) (node (node (lf 1843361) (lf 16912523388) (lf 1843361) (lf 1843361)) (node (lf 125357547602052) (lf 8855419039062914973748) (lf 125357547602052) (lf 125357547602052)) (node (lf 1908841) (lf 124804502323220) (lf 1908841) (lf 1908841)) (node (lf 3277089) (lf 107762206408726) (lf 3277089) (lf 3277089)))) (node (node (node (lf 335879) (lf 3440987) (lf 11140562982) (lf 335879)) (node (lf 59926672416781) (lf 1135033558995271782) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107603027) (lf 15301640276) (lf 6107603027) (lf 6107603027)) (node (lf 8523751535) (lf 104460248924220) (lf 8523751535) (lf 8523751535))) (node (node (lf 9731956877) (lf 783720902088310828) (lf 127556100358206) (lf 9731956877)) (node (lf 3557187619) (lf 8855446056262632734764) (lf 3557187619) (lf 3557187619)) (node (lf 123709622509721) (lf 1135033558256894030) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121131061) (lf 999907978323214348) (lf 8121131061) (lf 8121131061))) (node (node (lf 6107389979) (lf 1135006071070359604) (lf 6107389979) (lf 6107389979)) (node (lf 1126004372998078618) (lf 8486511175887282241582) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709890896033) (lf 9372026976508780085344) (lf 123709890896033) (lf 123709890896033)) (node (lf 139105000128732) (lf 84672327663636) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 88255274414891845003001860) (lf 131948912164869) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575462789254) (lf 9372026952319524274228) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 108807751488355205487591464) (lf 1022438071759241238) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3408175) (lf 122056125939738) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384581) (lf 3539301) (lf 114361021104176) (lf 1384581)) (node (lf 1062944631225090188) (lf 810742496564248620) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400632900) (lf 126458467762266) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1974385) (lf 1044959921408114758) (lf 1974385) (lf 1974385))) (node (node (lf 5570256915) (lf 1116987273641295877) (lf 999920078051573848) (lf 5570256915)) (node (lf 33538661834789) (lf 8412526041208705155118) (lf 33538661834789) (lf 33538661834789)) (node (lf 12765696388194831515674) (lf 1035953265466703956) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8121147495) (lf 5903651735997144842254) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805747853) (lf 1144016568860000314) (lf 10805747853) (lf 10805747853)) (node (lf 1564847) (lf 8043618184630142189620) (lf 1564847) (lf 1564847)) (node (lf 57731139018789) (lf 1022405085738827788) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326211) (lf 936830091722719252) (lf 3326211) (lf 3326211))) (node (node (lf 88859811084653856798556166) (lf 138546787287045) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 1080966172667134010) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063176) (lf 15234973722) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3277113) (lf 96767761055776) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 155655) (lf 3473723) (lf 10737909792) (lf 155655)) (node (lf 11745419427) (lf 139646433132551) (lf 11745419427) (lf 11745419427)) (node (lf 15638077641) (lf 1008908577555513402) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052578913616040) (lf 124805307629600) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1384601) (lf 3506535) (lf 127555160834096) (lf 1384601)) (node (lf 26941189316623) (lf 8855247897879028072492) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400518164) (lf 125359358771296) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13577312605488510795824) (lf 15235416144) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403111059) (lf 837765197262700590) (lf 15571075176) (lf 10403111059)) (node (lf 33538661720085) (lf 837765193437495342) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610245001371) (lf 1080990361923141716) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114800375) (lf 7010483402019495477262) (lf 17114800375) (lf 17114800375))) (node (node (lf 990879889287708812) (lf 688133) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 140200551866543) (lf 9371783757939645825076) (lf 140200551866543) (lf 140200551866543)) (node (lf 130307766132901) (lf 1022421578413490188) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178761) (lf 104463537258516) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3162443) (lf 91270471270436) (lf 1597575)) (node (lf 11342766245) (lf 1008926172358901850) (lf 11342766245) (lf 11342766245)) (node (lf 43435743043599) (lf 8412724206189379584058) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941707) (lf 1022431475628900388) (lf 1941707) (lf 1941707))) (node (node (lf 7453250302387237781643) (lf 3424627) (lf 882809985133166652) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 119858310889516) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 118211661586583) (lf 138554572243056) (lf 118211661586583) (lf 118211661586583)) (node (lf 958547) (lf 6051171644292049518604) (lf 958547) (lf 958547))) (node (node (lf 5838675991) (lf 1080959575597105157) (lf 5838675991) (lf 5838675991)) (node (lf 16577454231) (lf 136351119769646) (lf 16577454231) (lf 16577454231)) (node (lf 123710025195735) (lf 9298167937122211463254) (lf 123710025195735) (lf 123710025195735)) (node (lf 13872496542763149099064) (lf 96766553096206) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1288063580436119566) (lf 15436128358) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 14161633475) (lf 1008905279020630068) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563297027211302) (lf 1022435872199081998) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293461) (lf 999887088273063958) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1613957) (lf 3408215) (lf 108862657576996) (lf 1613957)) (node (lf 12550791339) (lf 1117018060974129252) (lf 12550791339) (lf 12550791339)) (node (lf 12396716473473078722576) (lf 14630469710) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7315693613) (lf 1022438073504071728) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187857) (lf 3539325) (lf 7674737351848366751806) (lf 1187857)) (node (lf 11879702673) (lf 8265105209906579554348) (lf 11879702673) (lf 11879702673)) (node (lf 53332287332425) (lf 1008926169741606990) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023635) (lf 7231862344203410636812) (lf 2023635) (lf 2023635))) (node (node (lf 5973155865) (lf 981883683739484212) (lf 5973155865) (lf 5973155865)) (node (lf 1531963) (lf 8043744282121173909550) (lf 1531963) (lf 1531963)) (node (lf 1585320401323098144) (lf 9298239996915272777818) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 2056411) (lf 7969930266636251168782) (lf 2056411) (lf 2056411))) (node (node (lf 87650737709102135901454371) (lf 17046683655) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 47834057990211) (lf 8855446060660679245876) (lf 47834057990211) (lf 47834057990211)) (node (lf 66528037642343) (lf 1044959918052671508) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260709) (lf 999920073622388758) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335897) (lf 3375457) (lf 118758396592166) (lf 335897)) (node (lf 90673421238059478307651596) (lf 1144052852743716988) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430134419) (lf 17046683732) (lf 14430134419) (lf 14430134419)) (node (lf 7449927727) (lf 811068) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456909) (lf 11543814188) (lf 114362497499206) (lf 11879456909)) (node (lf 12148170915) (lf 9371972904725949218860) (lf 12148170915) (lf 12148170915)) (node (lf 1117015867454570696) (lf 1008923970718318676) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7852564533) (lf 127552744914956) (lf 7852564533) (lf 7852564533))) (node (node (lf 12550627467) (lf 102259816349701) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860077) (lf 8855464071760653877294) (lf 68723570860077) (lf 68723570860077)) (node (lf 1013431976446263456) (lf 9371981942711529554020) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1720444884832141374) (lf 87970862596116) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 99517413531813) (lf 138547525812302) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973286983) (lf 119859250413626) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803303) (lf 1022405086678351898) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211569) (lf 118757591285786) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286731) (lf 3350935) (lf 7969876233336327274528) (lf 286731)) (node (lf 8486285992611741450374) (lf 1035945568885194757) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302214723) (lf 1135009369000935482) (lf 5302214723) (lf 5302214723)) (node (lf 892971) (lf 1022431475360464928) (lf 892971) (lf 892971))) (node (node (lf 1138699) (lf 3457387) (lf 127550328635448) (lf 1138699)) (node (lf 91277957880799342247591950) (lf 102266124582956) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12618104419557713788998) (lf 138553498501216) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 132507057856721) (lf 14496325720) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161240211) (lf 95662746484741) (lf 14161240211) (lf 14161240211)) (node (lf 134702322458773) (lf 8412553062806469427246) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224362949183415074970) (lf 1117024657037197396) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17114783975) (lf 999887087736193038) (lf 17114783975) (lf 17114783975))) (node (node (lf 120957017686156) (lf 14362001413) (lf 120957017686156) (lf 120957017686156)) (node (lf 1556640) (lf 119858847760436) (lf 1556640) (lf 1556640)) (node (lf 134705543946405) (lf 15234859020) (lf 134705543946405) (lf 134705543946405)) (node (lf 3293449) (lf 118757188632596) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3490127) (lf 8560081973902582349860) (lf 1335443)) (node (lf 15637749925) (lf 1135026961187028997) (lf 15637749925) (lf 15637749925)) (node (lf 12322920481182758518798) (lf 9371954898024021098554) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1958091) (lf 1022413883576811558) (lf 1958091) (lf 1958091))) (node (node (lf 1206988890464952324) (lf 3424633) (lf 122058944577596) (lf 1206988890464952324)) (node (lf 8781505959783715618958) (lf 131952938975276) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076798002144061571270) (lf 139654889193596) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974899) (lf 6493920523659648335884) (lf 974899) (lf 974899))) (node (node (lf 14429642899) (lf 1135002771930857479) (lf 14429642899) (lf 14429642899)) (node (lf 135252682358934) (lf 963865983540903982) (lf 135252682358934) (lf 135252682358934)) (node (lf 1144037465621479638) (lf 9298239994716249522262) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 136905708437736) (lf 882783596854083598) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 6509830169) (lf 16107044871) (lf 6509830169) (lf 6509830169)) (node (lf 55531042054213) (lf 1144013269855010868) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 9530269710) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227927) (lf 91269531746326) (lf 3227927) (lf 3227927)))) (node (node (node (lf 319495) (lf 3178841) (lf 127554355527716) (lf 319495)) (node (lf 6862972516324592599178) (lf 1144039658134208517) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123159329702032) (lf 16107044942) (lf 123159329702032) (lf 123159329702032)) (node (lf 16175177901) (lf 15234203704) (lf 16175177901) (lf 16175177901))) (node (node (lf 5435957263) (lf 3441023) (lf 8117540274411494113342) (lf 5435957263)) (node (lf 16174686381) (lf 8412697176895033917484) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769417) (lf 1035951066443415630) (lf 66526963769417) (lf 66526963769417)) (node (lf 1859763) (lf 8560081960708442816524) (lf 1859763) (lf 1859763))) (node (node (lf 10805780629) (lf 1026919677798285319) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665754) (lf 9298122879135705120814) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025212113) (lf 9372081016405773746266) (lf 123710025212113) (lf 123710025212113)) (node (lf 14020088513050675347548) (lf 8117540248023215046670) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11476983971) (lf 119852807864325) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 8855464075059188760628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642341) (lf 1022405086409916438) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227943) (lf 7010483408616565243930) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1106053) (lf 3490145) (lf 11811618864) (lf 1106053)) (node (lf 97318390243469) (lf 783720898799976492) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972369477) (lf 126458199326806) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194343) (lf 972881979761164350) (lf 16175194343) (lf 16175194343))) (node (node (lf 14027202705) (lf 981879285692973100) (lf 14899789894) (lf 14027202705)) (node (lf 1466515) (lf 9372026947921477763116) (lf 1466515) (lf 1466515)) (node (lf 9150593986187843141784) (lf 1135024762163740756) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712114357) (lf 5682272792713718054926) (lf 16712114357) (lf 16712114357))) (node (node (lf 981886983751221386) (lf 1026922976333217797) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4228341807) (lf 9298239972726016966702) (lf 4228341807) (lf 4228341807)) (node (lf 811043) (lf 9372081021903331885156) (lf 811043) (lf 811043)) (node (lf 140203773386943) (lf 90169885884436) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8412526037914533249156) (lf 125351037140997) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 131953878499386) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803301) (lf 137999044509722) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375413) (lf 738678303577374752) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548899) (lf 3227973) (lf 114359947362336) (lf 548899)) (node (lf 3825541159) (lf 1080981565829988359) (lf 3825541159) (lf 3825541159)) (node (lf 6107521035) (lf 8855401027962940342330) (lf 6107521035) (lf 6107521035)) (node (lf 909355) (lf 1044959918857977888) (lf 909355) (lf 909355))) (node (node (lf 10403029131) (lf 3375473) (lf 891820483057057848) (lf 10403029131)) (node (lf 97318524510351) (lf 8264979109117012951084) (lf 97318524510351) (lf 97318524510351)) (node (lf 122610110882003) (lf 136354743648356) (lf 122610110882003) (lf 122610110882003)) (node (lf 1085498367919587536) (lf 15235514460) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 46732801155093) (lf 963865986829303854) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098977826827436180) (lf 11677581358) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 68725987057755) (lf 1144050653250650196) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023655) (lf 738668408241160206) (lf 2023655) (lf 2023655))) (node (node (lf 2214780943) (lf 14630821978) (lf 2214780943) (lf 2214780943)) (node (lf 4765294659) (lf 136351522422836) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 1022401787338113038) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260685) (lf 127553281785876) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1089541) (lf 3342673) (lf 1044925280483213348) (lf 1089541)) (node (lf 3959791659) (lf 1035953267547095140) (lf 3959791659) (lf 3959791659)) (node (lf 62128917192783) (lf 9371972912422530613306) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056363) (lf 1044959919260631078) (lf 2056363) (lf 2056363))) (node (node (lf 3154255887) (lf 3187075) (lf 122059749982268) (lf 3154255887)) (node (lf 62125695688745) (lf 94563637772332) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798002144061472918) (lf 136347495596110) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 111830139851395718072385586) (lf 84671790792716) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797335) (lf 837768495663366196) (lf 2214797335) (lf 2214797335)) (node (lf 66524279119913) (lf 1080959575597367342) (lf 66524279119913) (lf 66524279119913)) (node (lf 139653010940118) (lf 9150593986731289870426) (lf 139653010940118) (lf 139653010940118)) (node (lf 136905574121688) (lf 9529950222) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 15100813465) (lf 16643981319) (lf 15100813465) (lf 15100813465)) (node (lf 125907571876035) (lf 8265123228703135580212) (lf 125907571876035) (lf 125907571876035)) (node (lf 8781695141208057757862) (lf 1022405086275698708) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490079) (lf 10066821142) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1368199) (lf 3342681) (lf 1044926379994841126) (lf 1368199)) (node (lf 33538393350181) (lf 1135033558256893957) (lf 33538393350181) (lf 33538393350181)) (node (lf 1080987069898621072) (lf 14362001492) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1135039063399366828) (lf 127558583386168) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 3288604689) (lf 98965106622469) (lf 120959030493246) (lf 3288604689)) (node (lf 8855234388183685070992) (lf 9298140892434703007788) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103972048137830297449857048) (lf 1035953265466703950) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8389599349) (lf 122055186415628) (lf 8389599349) (lf 8389599349))) (node (node (lf 1269787) (lf 1080962874132037639) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 9150566940944269787182) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025113761) (lf 8855473106447699329120) (lf 123710025113761) (lf 123710025113761)) (node (lf 114852565098911132447113276) (lf 14899331086) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 55528894308389) (lf 125353386082382) (lf 55528894308389) (lf 55528894308389)) (node (lf 963880284776317062) (lf 9150620987438333214772) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66527500738601) (lf 1022425977131155478) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457325) (lf 91269800181786) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646727) (lf 3424613) (lf 104465416306736) (lf 1646727)) (node (lf 1062946280693907620) (lf 6862999537914772619308) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 51133264076821) (lf 139652339056726) (lf 51133264076821) (lf 51133264076821)) (node (lf 16040911023) (lf 1022435875957178438) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422724115) (lf 1035922481355735084) (lf 120960238452816) (lf 3422724115)) (node (lf 33538930286643) (lf 6862999539014284247086) (lf 33538930286643) (lf 33538930286643)) (node (lf 12765696388745191374874) (lf 1080987063388209236) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1135043461982748852) (lf 7305586271203111387150) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10403094669) (lf 1080966174210916410) (lf 10403094669) (lf 10403094669)) (node (lf 1564859) (lf 102266661453876) (lf 1564859) (lf 1564859)) (node (lf 1859747) (lf 1022395190134030348) (lf 1859747) (lf 1859747)) (node (lf 9408965512754617893054) (lf 936830091722686484) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 56628003282983) (lf 136348368306260) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490512069) (lf 102260219166778) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899561) (lf 1130524463084568602) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178809) (lf 747685502832132128) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 14899478560) (lf 1597573)) (node (lf 7046766629) (lf 1135024762768031830) (lf 7046766629) (lf 7046766629)) (node (lf 119860392116362) (lf 8855419042361449857082) (lf 119860392116362) (lf 119860392116362)) (node (lf 109412288176133264657432618) (lf 1022413883442593828) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476787339) (lf 3482023) (lf 14496235576) (lf 11476787339)) (node (lf 105015240155279) (lf 9371783753541599313964) (lf 105015240155279) (lf 105015240155279)) (node (lf 135804653084887) (lf 136354877866086) (lf 135804653084887) (lf 135804653084887)) (node (lf 1085498367650955440) (lf 1859806) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12147925139) (lf 1008901983103090734) (lf 12147925139) (lf 12147925139)) (node (lf 12819259543) (lf 123156980039726) (lf 12819259543) (lf 12819259543)) (node (lf 15101305051) (lf 9298140915524447191126) (lf 15101305051) (lf 15101305051)) (node (lf 66527500640313) (lf 90169483231246) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4228079639) (lf 15033491552) (lf 4228079639) (lf 4228079639)) (node (lf 13624713411) (lf 1026919677798498356) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 1022413881966198798) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178773) (lf 84672461881366) (lf 3178773) (lf 3178773)))) (node (node (node (lf 565253) (lf 3424597) (lf 122056797028388) (lf 565253)) (node (lf 11611234467) (lf 1080989262411497479) (lf 11611234467) (lf 11611234467)) (node (lf 62128917192721) (lf 9372062984415078187066) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194661) (lf 1022424879364341808) (lf 7584194661) (lf 7584194661))) (node (node (lf 783705509597364358) (lf 3416479) (lf 122060555386940) (lf 783705509597364358)) (node (lf 11216124826914660876304) (lf 1008900880974118956) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48934106603593) (lf 1026938369496236110) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007251) (lf 7674566187574735667212) (lf 2007251) (lf 2007251))) (node (node (lf 3825410069) (lf 12080701492) (lf 3825410069) (lf 3825410069)) (node (lf 1405189058262892568) (lf 1008901980485746734) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 53332555800609) (lf 8855464095949909688410) (lf 53332555800609) (lf 53332555800609)) (node (lf 1007707) (lf 104463134605326) (lf 1007707) (lf 1007707))) (node (node (lf 15100813465) (lf 16912449543) (lf 15100813465) (lf 15100813465)) (node (lf 125357748953220) (lf 9150566944242804670516) (lf 125357748953220) (lf 125357748953220)) (node (lf 62129454243941) (lf 124804502355988) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359011) (lf 108861718052886) (lf 3359011) (lf 3359011)))) (node (node (node (lf 335877) (lf 3473755) (lf 104464745218086) (lf 335877)) (node (lf 33538124849165) (lf 1135039055815114757) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107619411) (lf 15435874388) (lf 6107619411) (lf 6107619411)) (node (lf 7584211023) (lf 124807857881148) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715087) (lf 783720902222528556) (lf 108864805060676) (lf 10805715087)) (node (lf 3959840803) (lf 9298167914032467279916) (lf 3959840803) (lf 3959840803)) (node (lf 136903762043081) (lf 1135039055815114830) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389566565) (lf 114358605185036) (lf 8389566565) (lf 8389566565))) (node (node (lf 50031738707987) (lf 1144013270325116980) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126004372998013082) (lf 8855446057362144362542) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709622460577) (lf 9372081019704308629600) (lf 123709622460577) (lf 123709622460577)) (node (lf 139105000063196) (lf 6051252713483388846100) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 88255274414894044227608580) (lf 131950321729614) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1035945575395639430) (lf 9372080995515052818484) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751488355205353373736) (lf 124809469149206) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3457327) (lf 10335256602) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646725) (lf 3359079) (lf 118759067680816) (lf 1646725)) (node (lf 1062946280693858444) (lf 8043591158634331406380) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 102762089264516544363790356) (lf 131956025983066) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129454063665) (lf 15235334214) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 1116987274514333740) (lf 120960775323736) (lf 10134659219)) (node (lf 29140480991253) (lf 8855247898978539700270) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610379350171) (lf 1080989262411497556) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121147479) (lf 7010456380421731205134) (lf 8121147479) (lf 8121147479))) (node (node (lf 14832378005) (lf 638981) (lf 14832378005) (lf 14832378005)) (node (lf 2089151) (lf 8264979113515059462196) (lf 2089151) (lf 2089151)) (node (lf 107598678076773038304280644) (lf 1022407284762116108) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3416479) (lf 972858889278554132) (lf 3416479) (lf 3416479))) (node (node (lf 10847144904496058220550) (lf 138547391594580) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399365) (lf 1116994970222968890) (lf 14027399365) (lf 14027399365)) (node (lf 9150666052579048063144) (lf 16845586458) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3309881) (lf 87964957212704) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 286727) (lf 3506491) (lf 999903581618815008) (lf 286727)) (node (lf 127005338427555) (lf 981902372551442437) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638143177) (lf 1026922976333430842) (lf 15638143177) (lf 15638143177)) (node (lf 909421) (lf 124805307662368) (lf 909421) (lf 909421))) (node (node (lf 1646745) (lf 3309929) (lf 104457765879864) (lf 1646745)) (node (lf 25841409253391) (lf 9150395803058917769260) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 126458870415456) (lf 1761367) (lf 1761367)) (node (lf 132507192074449) (lf 1022438076188426328) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 11677319173) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 837765193840148526) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9224371956933029675210) (lf 1117019159478976596) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130791) (lf 7674566188674247294990) (lf 16712130791) (lf 16712130791))) (node (node (lf 120957017735316) (lf 1089620) (lf 120957017735316) (lf 120957017735316)) (node (lf 12819243169) (lf 12080234548) (lf 12819243169) (lf 12819243169)) (node (lf 134705812644037) (lf 1022425976460066828) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211529) (lf 107762072190996) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3408207) (lf 792723698129174564) (lf 1204363)) (node (lf 11879653543) (lf 1026940568519524357) (lf 11879653543) (lf 11879653543)) (node (lf 61028197523471) (lf 8486511182484352008250) (lf 61028197523471) (lf 61028197523471)) (node (lf 1941675) (lf 1022435873675477028) (lf 1941675) (lf 1941675))) (node (node (lf 1155085) (lf 3252619) (lf 972881979022753852) (lf 1155085)) (node (lf 8781505959783715651750) (lf 123156845821996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609976533143) (lf 139654083887216) (lf 122609976533143) (lf 122609976533143)) (node (lf 958515) (lf 7674485122781442850828) (lf 958515) (lf 958515))) (node (node (lf 5838659603) (lf 1116988373152940039) (lf 5838659603) (lf 5838659603)) (node (lf 16577257623) (lf 138550143057966) (lf 16577257623) (lf 16577257623)) (node (lf 140202833862875) (lf 8855464093750886432854) (lf 140202833862875) (lf 140202833862875)) (node (lf 136905775456473) (lf 882783596854050830) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1288063580436086798) (lf 15436144742) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 8338874188302428700867) (lf 1026919677798547508) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 1022438071222370318) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326229) (lf 87970996813846) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3424599) (lf 114360215797796) (lf 1105927)) (node (lf 11745452171) (lf 1135032458745249797) (lf 11745452171) (lf 11745452171)) (node (lf 132506252353737) (lf 15033172046) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389500973) (lf 1044959919931719728) (lf 8389500973) (lf 8389500973))) (node (node (lf 1140973581) (lf 3359103) (lf 108864402407486) (lf 1140973581)) (node (lf 16174686383) (lf 8855401020266358947884) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769429) (lf 1026940568519524430) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023603) (lf 7674584201973245181964) (lf 2023603) (lf 2023603))) (node (node (lf 10268893333) (lf 1008905279020367879) (lf 10268893333) (lf 10268893333)) (node (lf 33539064487979) (lf 8265105211006091182126) (lf 33539064487979) (lf 33539064487979)) (node (lf 1585320401323032608) (lf 9372026973210245202010) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 2056379) (lf 8117504219226196017166) (lf 2056379) (lf 2056379))) (node (node (lf 11208532131) (lf 17046757502) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 9298167918430513791028) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243881) (lf 15234924564) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309861) (lf 120956346138646) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598041) (lf 3408225) (lf 14899527718) (lf 598041)) (node (lf 90673421238057828838834188) (lf 6641611587432091074604) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698569923) (lf 119861129461846) (lf 14698569923) (lf 14698569923)) (node (lf 8523735119) (lf 1859644) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940557) (lf 11543830572) (lf 118760544075846) (lf 14026940557)) (node (lf 12148170899) (lf 8855473077860397006892) (lf 12148170899) (lf 12148170899)) (node (lf 1008925627905540248) (lf 1026938369496236116) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852433461) (lf 6051198666989325418510) (lf 7852433461) (lf 7852433461))) (node (node (lf 14698111115) (lf 102263507550266) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810925) (lf 9371972905825460846638) (lf 68723570810925) (lf 68723570810925)) (node (lf 1013430876934635680) (lf 9298240002412830916708) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 1720444884832075838) (lf 7010501419716539875348) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 125906229502117) (lf 139646433083397) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 123157785346106) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404873) (lf 1130491477735243802) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244337) (lf 999920073890824218) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 107762877497376) (lf 548875)) (node (lf 1384489) (lf 1035945568885194759) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 1144016568389894202) (lf 6107553867) (lf 6107553867)) (node (lf 909411) (lf 1022435873407041568) (lf 909411) (lf 909411))) (node (node (lf 1006739467) (lf 3506539) (lf 491576) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 837764093925867564) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12618104419557713788950) (lf 139653010145376) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 132507057856689) (lf 15235481688) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7748434236364146507923) (lf 95666437734446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517749035156) (lf 8855274920576303972398) (lf 99517749035156) (lf 99517749035156)) (node (lf 9224371956382669815962) (lf 1135039055815114836) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114783959) (lf 87970459942926) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214813719) (lf 14362001415) (lf 2214813719) (lf 2214813719)) (node (lf 12752126112) (lf 123157382692916) (lf 12752126112) (lf 12752126112)) (node (lf 9003074085041039229124) (lf 16845471756) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326217) (lf 999920073488171028) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3211601) (lf 96768029491236) (lf 1597587)) (node (lf 15637815465) (lf 1135026961187028999) (lf 15637815465) (lf 15637815465)) (node (lf 12322920480632667160590) (lf 8486529196882861523002) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1958059) (lf 124805710282790) (lf 1958059) (lf 1958059))) (node (node (lf 11610988683) (lf 3449251) (lf 13153894460) (lf 11610988683)) (node (lf 8781505959233624260750) (lf 136350985551916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191327264458147414166) (lf 117653516222542) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 811091) (lf 81373255860236) (lf 811091) (lf 811091))) (node (node (lf 963853893275631750) (lf 1135002772669693998) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135251876954262) (lf 1008901980485697582) (lf 135251876954262) (lf 135251876954262)) (node (lf 123160269373654) (lf 8412724223781565628506) (lf 123160269373654) (lf 123160269373654)) (node (lf 136905708437720) (lf 990869989521588238) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 6509830161) (lf 16107233392) (lf 6509830161) (lf 6509830161)) (node (lf 11953868501719538221060) (lf 8265105214304626065460) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135805189808295) (lf 15234875406) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277079) (lf 96767089967126) (lf 3277079) (lf 3277079)))) (node (node (node (lf 581639) (lf 3211609) (lf 792724797640802342) (lf 581639)) (node (lf 1417261) (lf 1144039658604183652) (lf 1417261) (lf 1417261)) (node (lf 131955422724240) (lf 16643981390) (lf 131955422724240) (lf 131955422724240)) (node (lf 16980484325) (lf 124807723647032) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214731789) (lf 3473791) (lf 999917877283455038) (lf 2214731789)) (node (lf 132503030833297) (lf 8486484153190006341676) (lf 132503030833297) (lf 132503030833297)) (node (lf 103971162662587912732344344) (lf 1080987063388209230) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1728691) (lf 96766418878476) (lf 1728691) (lf 1728691))) (node (node (lf 14563877013) (lf 1026919680147488820) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550600218) (lf 8265123225404600696878) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123710025212065) (lf 8486529217773582450784) (lf 123710025212065) (lf 123710025212065)) (node (lf 14020088513050675347516) (lf 118756785979406) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8338730055520019054755) (lf 123154362794062) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007083520195) (lf 9150611980239078457396) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129454227529) (lf 1022407285433204758) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260711) (lf 999887088541499418) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1187975) (lf 3514795) (lf 1044931877553012784) (lf 1187975)) (node (lf 130304007577765) (lf 8264925065921484406828) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132995625029) (lf 131955757547606) (lf 51132995625029) (lf 51132995625029)) (node (lf 17114734831) (lf 16845881406) (lf 17114734831) (lf 17114734831))) (node (node (lf 1204243) (lf 1026915281966759980) (lf 127556637229126) (lf 1204243)) (node (lf 12550824099) (lf 9298276000423524368428) (lf 12550824099) (lf 12550824099)) (node (lf 1117015867454455960) (lf 1080983764853276756) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16980549861) (lf 5903633721598635327502) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805797013) (lf 1026922978548154426) (lf 10805797013) (lf 10805797013)) (node (lf 69823216705583) (lf 9372026949020989390894) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876195) (lf 9298240003512342544486) (lf 1876195) (lf 1876195)) (node (lf 1148555360443678942) (lf 91269397528596) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8412526040113556504708) (lf 125353251864660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973352521) (lf 136351925076026) (lf 5973352521) (lf 5973352521)) (node (lf 132506789388489) (lf 124804905009178) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391797) (lf 738678303845810208) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 118757993938976) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 1080981567373705302) (lf 7046766631) (lf 7046766631)) (node (lf 12175256455500754599946) (lf 9298122885732774887482) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 811083) (lf 15235022880) (lf 811083) (lf 811083))) (node (node (lf 11476770955) (lf 3408241) (lf 936857579513495608) (lf 11476770955)) (node (lf 105015240155303) (lf 8855274919476792344620) (lf 105015240155303) (lf 105015240155303)) (node (lf 119311441748167) (lf 138553766936676) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367919587504) (lf 16846127196) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10182836929063844724740) (lf 981880382318559237) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098977826827436180) (lf 11677630510) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 68725718605909) (lf 1144052852273938516) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023639) (lf 7231862345302922264590) (lf 2023639) (lf 2023639))) (node (node (lf 4228128791) (lf 14630838362) (lf 4228128791) (lf 4228128791)) (node (lf 5033730115) (lf 138550545711156) (lf 5033730115) (lf 5033730115)) (node (lf 9003074083391570215076) (lf 1022405085873045518) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293453) (lf 5903651740395191353366) (lf 3293453) (lf 3293453)))) (node (node (node (lf 106501) (lf 3342675) (lf 11006312484) (lf 106501)) (node (lf 3959808043) (lf 1035953267681312868) (lf 3959808043) (lf 3959808043)) (node (lf 53331750412305) (lf 9298239979323086733370) (lf 53331750412305) (lf 53331750412305)) (node (lf 1663147) (lf 15235072038) (lf 1663147) (lf 1663147))) (node (node (lf 3154239499) (lf 3219847) (lf 13959299132) (lf 3154239499)) (node (lf 62125695688721) (lf 1008900880974069804) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076798001593970114710) (lf 138546787287118) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023669) (lf 6051252709085342334988) (lf 2023669) (lf 2023669))) (node (node (lf 3825410071) (lf 12080021509) (lf 3825410071) (lf 3825410071)) (node (lf 66524279119897) (lf 1116988373153202222) (lf 66524279119897) (lf 66524279119897)) (node (lf 139652943790294) (lf 9298167939321234718810) (lf 139652943790294) (lf 139652943790294)) (node (lf 2056315) (lf 7231979438893234110478) (lf 2056315) (lf 2056315))) (node (node (lf 1319057) (lf 16644104312) (lf 1319057) (lf 1319057)) (node (lf 109964384813188) (lf 8412697181293080428596) (lf 109964384813188) (lf 109964384813188)) (node (lf 9076843046387410583718) (lf 1022407285298987028) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211553) (lf 999903580947726358) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1630343) (lf 3359067) (lf 11140530214) (lf 1630343)) (node (lf 26941055082509) (lf 1135033558861054054) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 14630469716) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 1859640) (lf 1957999) (lf 1957999))) (node (node (lf 5436088337) (lf 1105925) (lf 1044957172092174398) (lf 5436088337)) (node (lf 1466419) (lf 8412724198492798189612) (lf 1466419) (lf 1466419)) (node (lf 123709622509769) (lf 1080989262411497550) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121131109) (lf 9395732492) (lf 8121131109) (lf 8121131109))) (node (node (lf 3959644179) (lf 1116991672560844852) (lf 3959644179) (lf 3959644179)) (node (lf 105015911211163) (lf 9298140893534214635566) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709890961617) (lf 9298194964217533874272) (lf 123709890961617) (lf 123709890961617)) (node (lf 1139548161054703836) (lf 127552879132686) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 55528894341157) (lf 126452763508814) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035937878814244998) (lf 9298194940028278063156) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66528037642281) (lf 1022431474689376278) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522861) (lf 96767358402586) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1187973) (lf 3457381) (lf 107763951239216) (lf 1187973)) (node (lf 8707655931444491223180) (lf 98967589650476) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933972254741) (lf 123159932829786) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114718383) (lf 1022438074980466758) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812127763) (lf 1080958477495304236) (lf 14899871824) (lf 1812127763)) (node (lf 31339638579237) (lf 98967723868206) (lf 31339638579237) (lf 31339638579237)) (node (lf 12765696388745191309338) (lf 1135030259721961556) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2023543) (lf 999881590177972238) (lf 2023543) (lf 2023543))) (node (node (lf 14832328853) (lf 1116994971095728186) (lf 14832328853) (lf 14832328853)) (node (lf 12819325103) (lf 837768491972378676) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 1022399588180606988) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 9932570644) (lf 3227907) (lf 3227907))) (node (node (lf 56628003266595) (lf 136347495596039) (lf 56628003266595) (lf 56628003266595)) (node (lf 14027399367) (lf 1008908577555464250) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803273) (lf 138003608715290) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211577) (lf 999890387479085088) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 127554087092256) (lf 1138823)) (node (lf 3825606697) (lf 1135024762163740679) (lf 3825606697) (lf 3825606697)) (node (lf 44535523139655) (lf 9150566947541339553850) (lf 44535523139655) (lf 44535523139655)) (node (lf 1958125) (lf 124805576065060) (lf 1958125) (lf 1958125))) (node (node (lf 13624270987) (lf 3506545) (lf 14764703800) (lf 13624270987)) (node (lf 131403519221903) (lf 11543363628) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610110881943) (lf 138553901154406) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085497268139327664) (lf 2056414) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12147957909) (lf 1026916381478387758) (lf 12147957909) (lf 12147957909)) (node (lf 12013854871) (lf 125356003328046) (lf 12013854871) (lf 12013854871)) (node (lf 16980353243) (lf 8412724221582542372950) (lf 16980353243) (lf 16980353243)) (node (lf 13872496543863466164312) (lf 747675607227482126) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228079631) (lf 15301910628) (lf 4228079631) (lf 4228079631)) (node (lf 14161584323) (lf 1135006070466002996) (lf 14161584323) (lf 14161584323)) (node (lf 65427854647335) (lf 124804099702798) (lf 65427854647335) (lf 65427854647335)) (node (lf 3195157) (lf 7010483406417541988374) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1155205) (lf 3473749) (lf 11006345252) (lf 1155205)) (node (lf 12550774955) (lf 1080989263955099748) (lf 12550774955) (lf 12550774955)) (node (lf 12396644407632502259728) (lf 9372080998813587701818) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8389533805) (lf 1022425978875985968) (lf 8389533805) (lf 8389533805))) (node (node (lf 79174434898054) (lf 3441021) (lf 14764703804) (lf 79174434898054)) (node (lf 11879702701) (lf 1116987273641623596) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882133) (lf 1035945568885194830) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007219) (lf 8560009903114404757516) (lf 2007219) (lf 2007219))) (node (node (lf 5972893717) (lf 98964972666932) (lf 5972893717) (lf 5972893717)) (node (lf 11511308765289616048152) (lf 1080959575597416494) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332555735073) (lf 8855473103149164445786) (lf 53332555735073) (lf 53332555735073)) (node (lf 1007675) (lf 107761669537806) (lf 1007675) (lf 1007675))) (node (node (lf 15100813457) (lf 16912539772) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 9298140896832749518900) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 1022425976996937748) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178789) (lf 7969930271034297679894) (lf 3178789) (lf 3178789)))) (node (node (node (lf 204817) (lf 3490139) (lf 107763280150566) (lf 204817)) (node (lf 59927477723149) (lf 1135039056553410672) (lf 59927477723149) (lf 59927477723149)) (node (lf 102157552558725185994768402) (lf 16107044948) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7584210991) (lf 118753900298300) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879456911) (lf 810742499852582956) (lf 114362363281476) (lf 11879456911)) (node (lf 3959840787) (lf 9371954890327439704108) (lf 3959840787) (lf 3959840787)) (node (lf 136903762043033) (lf 1135043453861691470) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389566549) (lf 118756651761676) (lf 8389566549) (lf 8389566549))) (node (node (lf 50031738707979) (lf 12482723845) (lf 50031738707979) (lf 50031738707979)) (node (lf 1126002723126591642) (lf 9298167915131978907694) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1013431976714764496) (lf 8855473108646722584676) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 2089087) (lf 720657307998093332) (lf 2089087) (lf 2089087))) (node (node (lf 99517413499043) (lf 138546787237893) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646665) (lf 12482887738) (lf 1646665) (lf 1646665)) (node (lf 132506789404901) (lf 1044959918186889238) (lf 132506789404901) (lf 132506789404901)) (node (lf 3506479) (lf 999903581216161818) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1253521) (lf 3408231) (lf 999920075367219248) (lf 1253521)) (node (lf 1433647) (lf 8264952087519248678956) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632852) (lf 136354072559706) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510992464) (lf 16845946950) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403094675) (lf 1135001673023848492) (lf 14899937368) (lf 10403094675)) (node (lf 33538930286629) (lf 9297969756748374245422) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510733439179) (lf 1117018059967332436) (lf 121510733439179) (lf 121510733439179)) (node (lf 8523800679) (lf 999883789201260558) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832377997) (lf 1089614) (lf 14832377997) (lf 14832377997)) (node (lf 17114325167) (lf 8412553066105004310580) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280612) (lf 1022408384273760268) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3514795) (lf 122055723286548) (lf 3514795) (lf 3514795))) (node (node (lf 10847144907794660253702) (lf 138546787287047) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14564270277) (lf 1135009369000886330) (lf 14564270277) (lf 14564270277)) (node (lf 8855486620552901755048) (lf 1022407286104293408) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359035) (lf 122056528560160) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p33820 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cb24a7c6c10c561ae42fb869508061caa478c0eb011502c65bf86c10d721cb42fc85f71cb239ac47880b106c20d8c1808ae3129e3722478c62b0e8e25c44b792391502022a058c6c90c6a18ac35c80b1062601044788a4b011648b4540c69b01d60e42478c3650082253c478808b245a06dc1c8494f8c6a0b341c8817b04f102c64a78bd112960d94045922d150202c413c4b7f8d921b043a386b9247a17b4735872f1cb205440a783131b920c045e88b7f07220d941668a80a47b1b0435c872c93ab0f1c4ea523b9bfa063c6f1523992e225bc91652378f821e1a3c5c78b0232224c3d1519180d646444295233a4661e2291ac8512467229c41842cf859e022a3e1c8a70f8548c60ad8dfca45f07cc197522d85a60b44045522b846a0d941a752298582489e33882aaa44b445c36f860b0e9920261a7880909f5477e3a1867723bd2026404880f10c1488e3a1870d0ce61dc28a4d14910ad488611a823903b10d661ac8770908f22bc423521f90de20b290ec0ed0115231e4078808910722744414763918e1ffc39d87630d5a0d2a90dc371069548664338544a42f453445c52158d020ac415352138e7e056c27b5211917a219a907c16906b916962b585a4a41b1bfc3308760a41718c4365850ca4130f1c2d051c990da4722895c747048a44aa903c0df017d48163258758a407129c19951cf824606a28a2c40101150d7e0c8828e85e31d1c885835f221a0bbc17891ce8eb71d1c3ad875d0d7e4512900d19100d5442e3a386370492092c88551ff8f721fe645387f88ffb218c3fe51fd88ba123a8fdc5ab0c0147ae32d91ea86b31b1c1ac51f98cb61d828fbc6710d3547d6446861ca3e719bc3b751f18a361d6c35e8506a3df1c3c3b751cd8e8e1b3c17782f1239a143a3bec77d11751e0e3c188b90e9d0d763a3824506ee0d728f6c2450c7147ae39e886d2392215c3b087830d4222e43a651e99192215a8e4c73d09ee13d430991c88ecf1cec3b3416b8e8e092c0b5835ea3cf199c3b351e586ea1d1c174835a90db1ce446388cb0f061df445c885923c91dfe3bf886ca32701ac8c98342a3cb13dc27a860b0d4a1d328f1c74706b913a625d848e89cb0ac41c444b589ca021c27444af896a1b1425751e18e761bfc3308762a3bf0e143b851dd845208942c851db8ae215d410651d9837a0e32444c857111213cc357861ca3af1e0c444861ca3ab187445c88c91111217e3bf885ea3a71d1c1af513d8e76474c3a688b90f06215c463913ca3a7103c333873b0d421a943b0845109e5474645e8858a39f106c8e6c419006511462288858a39746dc46651c98d561d828e3c5730aea00ca8e2c7010ec144ae1bb912aa3871a048e0c8bb117a225a8dfd111112946ce32091b30d021f644648894a37b196c8ddc73b0ec546e615986848fc3468c46347818f021f828d5c2e9235546de4578880a36b08dc14551b384660acc14551b18c5e18ac1ac5119a23218722d2c3c70b492126441889d109146be3b4919f051546b630e885d113a22328d5c62f0c560dd41ac51a988b212328d3c6290c3e469a3b0c73b0ec1469e3778590a34b215c8d1c8c911711f7644e87dca3431cec11b836f05221da48cfc7dd113a233a8cec0c30182009c03f812ea33703f409051998e161cc28cbc341232b01ac8c9c7fb2323224c3c5429b80aa16a414d820c8633010c11281c703d90c3e18786bf0631463e23085088203040c08086d080bb018402e8091015146361718358a3171c5c097518985c20cb2883c715220d461e086850308d516b62b885ad0c7146160e381eb03d2460e3798312a303071c0f5517780ae45da8bfc365100145f62a8844ca2f7015411d823d041945e6113822504e945de1d083d485430a841ab81cd049945d610f833880030034000821b03b145ce2828638a2d345a415c5171916e1f928b7c05707f6022a8b6d01f0cfa40528b5c17b062d45a63f287c1916e1f0240dc8b51035459e3a1870522c145963c188b90ea9458e39c87ff100e1e0c3bf88b910be13d427b86a50c161d528b0c67706fe1dc28afc36d017206928aec7410c9e1bbc3ac515b8e821484374875aa2b30dec1c65157880a022a8aad1550eaa22e43c187ff11420d2c30c86b4a2ab182430686b50696454e45288af1005454603f84e6a29f116425d848ca29b23243ff514ba26e150a8a4c8c910c911463be88ca8897112c0418450a213442428751478ca609e2893c5690dca191489351458c4e0d628a1c4bb0a8545062b7858ea27f1c5c368513d8e76199c20787610d5613ca89dc6e90e82147c3ad513982b60d4a89bd11110c944d637491338e821d6a898c6e10c8e0d9c3a7512b85d20d62892c73b2261200639d912b0f0622e489288010efa232c898c7650ece1a84303874ea24b0d343539124a25f232c896c8bd100144ae39d87ff118e0d343568764a2530b641a5512783ae1602892c34f0c1a1d3a891c2e922431d1c1ac511f8e76215c42c87830efa22e4465874d0c0e1d8288ec15b046e13d43598352a2371be439d823505b20d841b8834b10021df44658764a23322f444551178e7a116c28b84f2a22b0e6c1fa86eb0771444e39e815b069d444646488c6a21f1dfc468510d8a1a1b3c1af510b8a1a442623384690065441e2b88675041616e22fec7110ee917ee2fd80890bf9) (ReplayFast.packedGroup 6 0x7600e88db858e0dec1c54035a22221c200ec04100860c3c0588035003a01142c7925d205242a446d8901129624d44ae86430dba08dc4bd48db816240a48548035003a4974022858f0dc2236c3238931123e25bc527823312f70dbc9304931816200d400e925d2052236c0eb90a912f6240c4988371243525ee05890a924220db41b9897aa423010c894c1d72085236e01f80432252236a45dd211117544a600e912906da498a814c035003a497481448dba4aa236a931c03f00864954470525d807e010c92a8a81126a0d9c470502986d60074022858f24ba191c8148901129624d411986dd06fa2574930c6690ec71ce43b1525f827a465a92ec03f0086497492a88dea4bb0dac894c01d007e010c92a86e10e7201142c788db11c223bc78a86430f0501b635e84990e5d0076036807b003601f400e9128a437010c82151df8ad221c42bf85bb0e59468e36e86430e9f1ce43a751298e160ba41ba8a1d065a476c10685e50cda1ccc2d884a107a942a63829154a14b1c148ef505f8fe61f5644e87d4a05301040219021a07e3e0c181908e9e33103c88b47518e721d4278ac23722513c462f2870711113c0e0f98a6585620a2a524c1d7207d256e22e84f48ec71d3c8d18762925724ac854482b913a20aa495c57b21491ffe27e816c8f071e0c3ff4737a0be167486e4035806a179452b85bb008a163c524804100861cdc338902311fe0b1c8b38a6512563c4433086ff0e7619142b486e50afe21c446487ff10fa0dec2d181f3054e08c4122897905b20d8490d492b8082010c0eb8f108e6f3c6439b91f312b51cde385892b00f601b401a85e50036083478185bb008a163c52485690dca3c5419582d705d225e439f82370e6e23fc32283610afe21c446487ff06da0d2a78ac92b00ee00fc00c806d00860e1c1ba897904fa02f447f8361204240a41428f14a4ab0b3413e494f807e010c4a74f199e324946163923d86f60e3a8f9c04100860c3a8a9c30710ef21dc44e87f2a04700fc02182c1047609da78cc041008624ac7818f11008a163c52480350b760e44372856905620b3447f8645046615fc43a88af0fa609841b0838d06ea25e2789c875115e1f4a781c04100863c0c788c30f12b53c0e022858f1492075c39b88fe9dcf18bc34d4eb787de18d2752d1530d69236643887d991921f6201ac03500862364715488f842238d231ad25500d500d6440892b1d6e18d452b807b00da006c10680450b1e292441386b70dda00d492886bf00f201dc00c804300fa06ec399832f017a139c2508f111e36167478c488b80d649540564035806a18d452b88270dda256c022858f149201b400d804300f6170c0ea9035042a223c8114035911600d250ec3750655253e11f827a91172364445888100ee006403680bc9117222c01f80431d4a033c781488b807e010c44548d9904e1bb44ad80450b1e28745244035808a163c52488270c6a253c376923d24a247cc41386ed12b627f446c827f00ee010401a801900da010c38c80bd1dce3c4c08a9196a4a3256c50ec1d711fe0b3450e523d9d6e47ce440892aa2ab19bc3b84eb78172278250ec03f00861a5c3178276929f295c4fe80450b820eb4871488f91020832445c0c9018e3ada31ac8270d6e2224105866d0d2a1a5c2d886bf003201b400d801d00fa02c41ea888b14ca18d416687330c721284126888d86ea0cb2445d1f309361cca444c66d0b65215e42b88c910ca150a440c671058e1a5a39bc2cd0e6d209e385872c8b1f15bc2c74737807e010c13e463593c210c403b803f003201b40218045081618dc31686310b1e29242b487370bca1a4c13b88ff0c8a18d405f837b055518d6333873b125608cc30e888b117a209c4658635085120a644088af10511cde02286310b1e29242b4862d0816199c39d8697059a0b1c47f892b0c8a08cc30e888d111e227443788cf105a10a41df86350e0e16c231ac92b0cce1cec036801b00f6295c10686ff078e1da450e836b06de1c244bc82e90655163e37585ed0b1d02c64a7803f008648f4058863522aa1a4c13b85e50e8a1d0c39b87471111459644e88769113270c4d28961137623944ca8661046a190c36e836512fe261c207851722ca22228aac94f247a1794058862b0d3626ec16682c7130e1b7402080430e8a1d0c39b86c90e8e1ae44e189a512c223944ca89090dfe0d9428b845b06de455416c83151271493633085a08f13229c3c4806a8887110c919d23300d548de035923703b1492643a88af117d253e92492510c561a6c4a787450e861b0435c922d0e5e137c271924ca4b70a5c10647a9916a1ea292cc4e30115228e45e88a30d69492691e894f0d821ae4924872e8f171e2c035523fa47e1eb28b8c84f0f3f22dc3cf47918f2245c415e525786c62a52545ca8b06c62a7292acb7f0f0d214642888a724a71ee40d85249a492112474f87450e8614ca927c51524a549262fc924f24a24922929c51718b1493e927925180aa014c36086c9065d493e3a287430116137c926c52d1d3d492e6408c8d0a26318a924c4e3248f1124045524580a6015419952438dca229645788a50d691fbe45e87eea483229c428479b916a1e6a91fc8a70f7148e6381848d109216825e8c82f16ff22dc3c84ae382a203a40454a8186ca0d8c46f40b18d821ae405889718bda)) (q (ReplayFast.packedGroup 6 0x40442458fa6a57b06ec2b352bb8e760dc416c91bb2573228c46552b7813602f295ac6e924e6101c39752b38efa22aa958c6d70b7e1c82957c23f23a5486650e9218910b103c22e887f110a474490f884b09f610bc0cd8492a55b117425f9117091a211c42d517d83ae45f2955c09b01854aa680f90170e3a40023e4c7870f920aea8d0c1e7062144168d09104a54f1e3c1d752a5a34a1d52951c24522414a861118215105928768e8877d14394a7e3768312a53b04a43d4877aa537026c9035299813602fa94bc5bf21ad4a5638188cf252a2332162c2c50586022a94ac883108e226c24685bb09721cca949c37f0cee17f2948c2d906a54a3e8a48544a51b210443c528b8e1e4582944d1a50ea14a1e8d2874ca50b0384060527b881e49ec88b528390562172940c4c321fd49fe26385130a8549f624d84eca28714648a1527b90ba20ac21552799e1e065c77c5277845607c2939c6e90e5949be11785fea4b7116c92ac40f09e5493616582c9011548e6412885aa457217c88b52258db2131c38f52218f0e1f2415e52098a4a118428351f589861c7a8f8c23706a5477e06f80c0a367145c50e51af846620f28d0d0a10e3a43fa8cec5bf0e3d461e0a09196a30b12fc38f517d8dca477a89cc04f24e5222e01b888a90131cfc404511d8e7646ba886c36d2239442611a92769e2b01449374b6b8ad648e250ec7392449256e15991b291931d1488448bd8086461245bc703241122d63a291f086b31d0c1ac48af8cd24682456c7472219229e39f9138905b15ac41648a18e122daa036c6c500d9227639f8f14913715ac92648938c9a4952448c05524b5221e1748a1c90fb1cec4ad487580764882439c73f245521be029919c90c7100c8be4859892a461a1a7c73f069d15f62b4857c822f00e408b45a18ad616820edc03b03b5076601d81d8876300f41d843af807a0eba1d9c03d076502a601b80a8815700dc05540ad806e02b2094c04b025102ee02480ba83f701340fd41fd809a07f20fcc04d03f1046e01c811a83bb00ec0ee41ff809a07fa08cc03902310f2e02783ca879b013c1e643c9809e0f223b2c73b0ec9168e2b585a2907722f441d4855917a21ca35ac8c90d69071646481c49087232443e48339192210a40bc893102d1f3e44987ce8f8b224c3e2479591261e523f4c8930fd1207e44988328eef229c3bb4815914e20523e6c8a70f991eb645387ac8f43229c3d0480f914e207a3ebc80f0fad212e437884a908321bc42047b590de1ed241ec89d23e920de44e889a906b22bc45647f1915e1fc2412c8af10792036457887488bf203422f4819901a2062411c80d10a9204e40688348fd7203441147d190c6221a3e4c8630fd51f1e43187d08f7b218c3e3478f916e204a20bc8b5082d1e3645a87c88d6b228435a461d9122187222fc83708bd105e4128416838b1ef40e2406b8f1e01aa3c3c78d00d51e163c3806a8ef71e1403540178ef6005a3bcc779002d1dde3bb8016869b0dc40ad834d0d661cec1a7861b0d5a18548dd88cb117a216427d51e78e76479a1a5c73f06950d4e39f8352869b1cfc1a643518e7e0d423a6c7390e991d5639c87548ea71ce43a944f78e7a13da27dc73d09f513ce39e84f289eb1cf427a44f98e7a13e22bfc5690afd16062b48580a4c3015c930525d80a249724bdc57312f542a63a190a8a2ab1d0c8aa520780a2481a444c571111102c63a080b0a45308ec91452058e8248128f7c74323dd462e029918a8537089c14d51dd8ade47728cdc0412335471633391c4a31f1d148c7518d8e8e46328c0c22523010a8605082a0a2c31d0c8b0420d80aa08321ecc05707b10f7602b83dc87af015c1eb43d580ae0f521edc05707b51dce3a187728ee31d0c3b8476f8e861dba3bac7430ee917f63a185fc83d7010c0f5450b8e8a142a284c7450a11143e3a2850e8a0f1d14283450d8e8a14320e7c575039d0e9e2b983a68187014406145b98ae216e2097c053025d030602880c0817b014405e40bf80a202fa059c03f0165048602081208b2315bc2c845958ade16522dbc5710b6d16d62b885b48b6715c42d945b18ae216c20f4c04303d107c602181f083db010c0f641ef808607ba1dbc045076d0eee02283ba877301141dc43bd808a0ef21adc74706b544c639c91308b2715bc2c945978ade165a3aec7410eb91d663a087588eaf1d043ab526380a2498a92cc73924b1240602189008b1f19242c750238c9a408a905c7452415476e02a91daa22b011488a527786ca056c8b19112a4eb096412a8ec8a4e70f8c221527183223c92937c0bd013a027c31c526d80d6045c3cf87869fab3f547fc81911e4549ae7ab81911fd549a61ec857307461b42232c63304960924368846388c611940195267a00a42dc2a090baa4cb18cc31880a5238d443e0c68187012a02ca416c6610b451da639d866708561da4887882ca4c7038492e526187420f5a92ec09f017d3c462b8820b1e21496639e873f1841486e37585ed0e550d5e1ab8638a42319140eb8260896312c4871c057095d40a62b4856b1ac534ae37f87011a551cde39b90e296d704ac19747358cd219845b544b18e1212bc25883a307ad1cce39986b70e69293e394815292f70fe41ff83a692bb138492c493182961cba48fc70b0bf21cb2480c073004607b23c1c7390f05) (q (ReplayFast.packedGroup 6 0x145c89e539d8e8e4e72a3fc8cd106a1c7a8c7c525231d51f6106832a8fcb034415c80a916fe1f92a3dc71f25861682a3cc72128ef20d444c54758bbe19b434a54738cde47ba3b7c5270edd51c611681f0a8df10041de546d88020ee2a35c3c7238a233c4158428a8d3469427a5467878e2daaa32c2e10da1518e11a834aa8c316ec1588680a8bf1c54368543f8cb61be42e6943f2375517646791650afe0744188545b8d8e0c42a26d44d119d516629284ac83cf079c328827490ab215444b53e1a7c22332a2bc5cd0af9515642a88aaa72f45949cb5453a22246eaa28c2e7023a0c4aa27c27d04f2077c1208032a89b20dc340544b8d8a1cc2a24c70b2311511e8888760a88b1b841b1874ea88744dc3b05441a37e1d829a1c651268550fe8df867ea877146436f874c957750eca1f8abb0a2a2b02a1fc5130a322b52a1ec5f9003a022aa1dcabd1596145c56e54398e521c9c368543786060762a1ac109020e1b42a19c675054d501e0a59406a6af17fc9ab8604a863004c1d8542f822e50b619c942b8ffa1e92a14c3e1072a0464a0d83ae83f716740fd468d8f1a07e413f80bc8d0f1a34343863880cb01a4032806110a2133aa13c6f30b2d50961ca83aea84719cc3ba54218a8243faa0fc3af10321e6222ac0ed08a950761fd83daa83720643d351c38c7e470aa0cc3e70f11505e38a8675041616caa0ac6250c6e09d2a09c65306631bc43ab432986621b1c1945411827e03c424581288beb0ef41db84e709d600942fa895ca7c7036c9f1540f8b160ee2a06c10b0da1072e0e581eca81716240f647bd8b1618123cbc06700c601a40ec87bd0f4a1e5ca04c117001602a2a03c4a1025d501618f86d0a8071e4c0545401a76a04629ffc0f302314ff625383d4a7f71e7c08c47bf83fa1e343df53f98f7a1e9205dc08f01754fde5bf80aaa7eb024c06d80bea7e71b34361832ea7e346ec9f7d12f06954fb611581eca387470c3a653eb8e160caa99cc51526714fa636f85190ea14f9e0e181db03fa15dc2cc8600a28b01148a2444387de150406b8442a7cb162c1de53e3812602ca9f0c8350e414f7e42588b2a7bb181c8dd53db8e464f6635a88a8a7af1ab41a553d588ea04629e9c6470dbe1d3a9e8c6ff23c2472c44d53cf846e0a3a9e6c83511994f2e0e181d8a79309b40f545478ece44dc2a353c7877e124a89fc74705d244fa9e2c3bf08594f0e22c847ea783037406047ab822e1e7c3d553bfa3ca0dd49dec17307194eee33491ba9e0b066c78253b98daa1d4298ec2e926394ede25d8544a76b1e543d153b1a4024ec29d9c6f90ec94ec642984d0a75f1c2c9a3433384160cca9d6c105025d4eae355861309e54ea63219368a74f08cc99753a58ece1d9430393a38d421d329d0c3830ee14e7e11b9112a73b0ba4368539b8df24da29c8c86110be231c4689390a733194c3ac511d8cd24472890c2e906ea44829cbc1d10afd4e560eb86e50afd4e4e1b98764a7230dc43b3938f8eca18543568352a7170dcc9c5518385c2460a9c6c36311394e2e3348766a7130b8494f538786ea0e321acc379264a0d643ac53858e2245829c1c6e90e5d4e0637d88a4a6ff1bc43ac537d85d608329bdc36d046e229a9bcc2d917254dde1708310a6eb08ec15553738de61b429b8c15b06a14dbe0ef820c95fb2c3c1b18afca3630e0c174871123614db6321864715c14dae22d84f48f03103c335842e8c3b1e0430e51a18de646829b4c74d26cf1f843b2483b9076232a9b2c4d926994d8e38986d08c2f185c279533d8dc2191c99e5361907621129afc7050ee54d760498032a63719dc98d535b8c8e1d329acc237265d4d5e38385b8a6ab19a45b453538e0e4d1a9a8c37726614d3e15f838ea69b1c249a3534b8e0a4d1a9a4c4bf091d4d1e376872ea23f447c8e4534585c6474a9a1c1e70b214d063238aaca67f1c4c2d9533d86ce1d5299dc2e306b54ce64368764a35f19ac8d753378b7616ca99ac15b06a6186c909533385624cba998c24523194cbe05c866b051d4cb635a88b889d31164274532b8c6e09e2993d32719654ca620780b90cd610aa993c40f24250d6630f862706b14c9635b86bf236346c43b8532384924482990c07f08a94c7e1718312a63b0de41ad531b86fe1dd298cc79f0f094c5e0f393158ca2165a989c60b0e994c4611a82d906a14c3e3298756a61b1c0425d8765226e1512985c23f22414c2617186d0a60f209441a88a508fe0be4391530587e2088c919d23308814c0e37c86d525e14c063be874ca5ff190c36e874ca5fb027406152fb83be09d2974c45b25d14be69768544a5ef0e7c1db52f58e1a19cc3b752f386ee4a8a978d11f09e6182c309874d0fc21d82974c6df0a2e287488f84f311964ba2977c63b0e994bb643388650efa44443a686070ec14bae88884f325d3184c3b052e78b760efc2d852e590be13d2971c23f02d2474a970c7e10e9d29261b38a48a5bf072c0f452dd82d20bc296dc1690a194b061cd83d4a55b1b5437e92ad097e445c1df885b258216c296cc6730e1a0fe420385b0a5af19cc38685b90b6208a430252d58372159a2f5c4e10bd61caa969d0152022108c78752d191861d32967c10523154b360dd8564a5970ebc40c806aa593193c3778756a58f22dc962c71f2587210c45452c1906a16ec38f52bfa02e) (ReplayFast.packedGroup 6 0x1132478c14911e1559e3879154a6131d1c9844f1582ca05848e344af852a12b606f8f1487af1af4362872e80db12bc384806d09590ab61fb83d6854b0ab431782a4966719dc3398b32aacb15ac32c91d6aac71784a0b5561a2661ba43788b94aabf463437886270ead55764698766aab7142c286955988c214d2aabc5e50e65555617483752615429e1b690a6911b0ba44465553aa960692aa8d1f9226e1522aa7c0dd25315536230852b0a0d552e3da88d0a44f0b1c913554986e23032aa3c6bf06594b1e38184bf258d551631f9444aa8719b42d85541a3160424368553f894e04baa06d20110a6134a673c57b19cd0436086940caa7b023c06380aa84d709ac31c553b838607e2a9cc03d07d24802a9bc3f9011554d633d844aaa670244a9055318122034c31ac6352a4154be07080beaa5b10041db55298ab20544277427d880e54a2139c2730c4e09f2a95c7150c0154a60a894fea8bf00b410682ed28bd16a62d4820d0ce2180a9fdc4d127f6213aa93c5ab07f60f5aa92c3f707a920761fd83d48b5f16bc40e537385c24dca1fac39b07ea0edaa91c3ff09cd548606980aaaa3f0244055551d87c60f22a8dc0c106fe14d2a8cc0dd017d545e02283ff01155456a1a812eaa270c7419286d0aa230fe41ea550f8f6e06c2a86c0fd025d542e3888772a833013ca0c540996fe5022a15d42b023554262018926aa0f0e741dc5139843600ec0a080d72271026604b80990c71541624f9500a81f1004a0754b3844a52ca3c5c0390f15540e04780a8aa03052c9d654ff807e038c04554fd87c20e541e4924f875e492e3c7881c853f0a7c9258c770a32315a14fd24f24950a5614a829f0c7153ee0798479285153e60798303022d53de04280870b56180aa7ac21506711ef620087bca9e7162418c54f18296127c09754ef8f0e53b63fe8338a9d701341f3859d0f0e1f1c0fe54e9806207b28b8c11922e2133a084c4a3021204baa73c21b067145460419150a9cb06ec1be853483b708440e181daa5830fd4960515781da455aa71c29929c3083401480bca9bf101422754dd807a0fac90054db8916377aa6cc09b238d393631994d89c3f014c02a93f290af116c42b4dbd9b7a387c72683051b75536613d93ed04f1535e33e8e0ca9ab36d409f8e0ea9a71aec3ac4cfb8b8a33ea056c0d301595346180813d022d53362b894cd1946533e2de8c9ca99b17342df8c9a979f15bc2b88bcb179e17145e654cb8f82386e3fb8338911f386c4478e28a993050c09d8dc0a87f036ca1f54c7808600fc13d54c5a4021c743fd8342a987024405453ed8ade15d49f64da381b2032c6d14bd997b22f52a60c305174d36f6a608dbd05fe36daa60c3010606388270dc21d042e386a91bc1c3246d362606780d71b1152fe3c487850f2650263cf94089b3701340248d9aa87f024c05e4dbf9b7e122c6d94d078c7a50fa67fccff0b7a341a5ecc5bd17b152f65e685bf17a552ee8a687ec9c1315ec7044dd5809e012c6ea54b981aa4882a02c6c30d9615c42b983d709654d0e23c8ba6a4d33a84747871d1cad47ee27a923908fd464673984771d1d445622e84f49d131f443c34e799d1e3a142a08e169c9f387c2bd8e4e9bbb0c641534a618f1a1dea521ce791d12122c6ee49f785821a5a4acc4050d2611524a6c16702c600ca395c65b0df246ea2c6c6f326850c36025830d1df112ae8c884ce864f1e1c3fe9174863f0c64a59865122810c360278f43063e3cac19386ed0de6161c7a784ab07f60fd47ab830d1e7d12ae37986ed009a3c8c0278f4309563cfc3958f57061b1c742c689f71e3a11dc1868eea8b0f052c25083dd87f213aa193c04d1e463cac18f804f1e8652d477583dd1e9e052c25083f909d6445437587291e7e0c641938f5687bb52d47758f2b063e013c7a1858708ee3cfc1fa83dc8b0f0134791894106063c7418c85890dd63d5c38e89f687bb52d4775831f009e3d0c88a839b0956161c1ee8f56924f03ac226472b845247ea2c6c71d0af6290a255c39b0771129640b885287bb0c7c795871d13ee256423b83031e7e3c742c683b8864f3c74181857b12990c7e0268f23009e3d0c6d883dd029612841fc84eb00a60c9c18f872d0b5649a21eec04d1e46013c7a18db11b5e0f7425284ab280916be3cf811687bb3d3c0268f23009e3d0c1ee85ab0b5e3d5c190820b1e7a488c795871d124e0dcc53043dd809a3c8c0278f431b6236bc193831f0da20e8c1ee45af8b5616bc39554b7a3165012a5ac147233552ce0e381e8a9630ba438a832ca64707b418c822d0b650bbe1779322a95f165c1169140a95b10d458a54578dae515aa21c4c70df2510c2a254ab81ba4ada8e6c6cf2399232631b824904962322a54c45d09f5529e2b281bd037e529c2fb8732a94f022c2fc8732a94b0b3434b5447a88e22a2a51c6430b7e5172a50c515098e4862a4fc64b26fd52764548722a9331c0422e9498a9374b843b054998a2a4bc2a4bd4970e661384271869fa45a1a7634f861f0d39525e2a88732916f15ac45b54958dd24812a49c149025d52463a691a524a9215e42b9254a293452493f548f8e9a4acc38f548d8b421c7c1df84b90959522e2958774a91351dc33f52c78cba15ac2e292c6a90f210c45c51cd8a1e106c8e6548588c212b2929c78924a5520e2e6871ea903)))) (q (q (ReplayFast.packedGroup 6 0x4d12b45c16903115a2638f84730af95a1e2ef9416a70315ac9c05685acd611eab41c26d061d5a0638b8464acff045c3d08830acfb469497f567b8a2e320ab3cd56d0da159de2f983b6aceb047ca86562b8dbe1ce4a30c4592c55073e17581cf040a07243169206840f081ca304185807e01040c256738a2e4daaafec5172bf959c6097832cacdf1baca57544b8d7a512ab36c3f10f110d7e32f823306bd59ae2dd83a9228159a638385b0accf19ac41e5665a31e31c2b31c71f08da515ab30c05500ae16e2b2fc5c5230959760c884f30c360a3ab2dcbd1087d59660e3820cacaf19642e286fb0b4559563288592aca70ba41c1930aaca305540d4564f81e6045ab26c039007a120ab25c831102a0ec2b24c5c50df61c82b23c3832bed59160ad9616ac5715acb15564382aa06ac0c3528da51a1602b20c41b083255b401981df062158fe3769376ac7b044423f563b8c8a15f2b1cc11f0256054ab1bc56b0cc620f245ec8bd061d58d623086d0a90b1494a4251d78cc6475ab19c2ed0065461636c9184ac630dacaf0562f83e616dab04c6d92c11461637e9184ac5b18f42e6867e90ab215433f562b8e06229299bc7dd106e0a2c34081f3266d573617295ccac5303fc09046198e7e216c43088a5118e18641a9562787fe0edab10c3c7110a22daae6c23d2b995856312863704f54c5e11d856f0ca24c5cb0a9620abeb57d40b65625808600fc139552d82da03fc0c6542783e616ca2c8d4272a5a1642b11d3170b1a4dcc1cf952ca6931bf49a45621a62e54b42c6561f8c7a325ab0ec02f02d90436086816cac371c4c444561981ca02cab0bc45b081e13ea8e6c24523c5232646491cd23a5359e6b98d670b7e35ba6b8c5cd1ae158561ce8638ac27197c3405611831a0394887560f83c600cab06d4af2bf20edab05c06b102610fab04c6fd097e1c8ab03c14f0241581602b83d30065580e8d684f8ac034a6415255ff829604baa19c20b28650cce38a8332abfb116c27c43a5874a11aaafdd3df0e3d481e1539207055d469e30185908b5352cc2d491a6abf352bc04484012bf147768ee820cabf307a42c855f7a24618bc2fe42658c820992afac02b08d557ce39e845b114557c636c92c6a95f165ca5781e8abdf475c44a53978b9a1b5c31e95c50e560ac4467939704e957b616695eb8c9a1a6a781c66d0d323c0c44455e9a086097476c545b8d6e516a97dc23d25f5579e8b288370afe095434055e585c2077c0e755e384160caaaf0c20b0e2a0caaa30c675054e51842d955df8b761a02aeed2ab018602748e955db8ce20b04326869704ea16ecaecc1d12bad073e1218205039d575e32186dd0afd575628e95d3ab9e2534284850b08d2574620d8032ab9f119c20c8506ab9b077c0e752af85c64abaae5d5cb0d9e141aae4c30f282a09cc0ba850c856b571439582b5056e233cae487dd009a012414855cb8a16141c35e84670622077c4a655c98e56233c8b29457119a20d4ae285cd0df2571c38f814529ba1fec8ba461d881e187499755c78b9a4f869f0872aab8b196c31e872b0b9a513290ac675282e082c2dd9214ab474b8445c86152b45570e11f9122ab8308ec32686389013056c3b387650c2a184c3558808ab7f441c40e9416ab7b147496e55bba2621f849c555538cd202e4aa991baab731d7489995b78c3e1adc3b855b58c7a317aad9c51b0a4e22d63ae8625116951e6a3c8680ab5b0d84ad655b186ce08cc159913124221f5c46252e1a5c246ea923c447248d56bea2292172719518e16c836128c556b616c8235069620143ea9211287b0ac41c54cfb8b9a33ea9f3c21127cd4fee2fb943c8beb0ffc2fa413f827e4feaa75c21729d548662899218a85f04f4a1744438286110a232c74708c9443639f910c894b0f942525587828a561aa2fd1db28bd51ae333946a92b7197c4ad48bd844a22f2abec22f2af90ebe1f983ae91e3014c47854f9827a53e29b9c56f26e516a611485a8a9c70334a81543781be538a0fdc21703f54ac610d94368bd71c1c2f54a1d8a2e28722b6c6fb256107162b681c4ab570ffc275557b845a55eaa05c22d281556a60a3950c8f7b08b43de55a78aba54229e5c2112795515e31e94569c9b188472648b78cc622daa3ac64928e94ff61fb93fc8177031c05d53c984564f22950c6ff25414d0631f9340a6db18fc9b6482d8dfe20b244dc6ff113522461138890910f1c2c4434859873e2162186c0490619508e3869422a62f1bcc98b40b18c4602c28c0c043230155b6173956ca2e304fc8b855a5918e23143a855a3a29a0d2aad0c51f2591567e1fa85b0ab3b1bbc902559b88a246eaaccc6070c1a4fc28d0c2e12341565e2f695958dd6209aac9c7150b71564605c866b06e646ec46787dd10560a4430d842ea407441c1059202ab1f08ac0f4558d845e1812252c139072a122c1d984a509a1562e1f780d90ef5562620184eaab0f1c741a055858e2616daac1c04b02721e22ac0c089010619d433682d4aaff1bac2c8557d8d1e09bc16a40e181c24a629f2c40127c955ee2c581eca7ab03cc09f93d4aaf305143c455778c9a1a621d7c1450e3a1352004c03d102a1e2400483aeaaeb037c95b557381c202f2ab8c0e70165455e11791568143028c0508638aadf03b4117869305a955b61728032aad700c40f5556981c2) (ReplayFast.packedGroup 6 0xb64b1546578e2214acb75948b2846455430f862f0c5a195caa696d70a2205cc0bc815515b209e41588c8d1aa230a46138d578b8a470a6a8d1830c7e1d348c1863f118220dc6a88b8f1aae2d6a8c1cbc516ba355e1b6838495b33234b7693410e9a230445c8837229a354456c8c269aa31714272868095b32b645ad836d10e5236605f871105c2355c8c491550656048c0f99675230622f418781d123aa473c46c8d2508b2354246cc24f11b211649a488331152461464285cd1911236638887431826348c65d8b472c46197c2e6823706da02e4aeb88d9052147566ab92c6a2f30db405c8f389e6f0d949e94d5785c21c4429596eb2916508c30f862f0c5a0cacaa696d702ee22f4187917926dd02fe1be80be913b47a49b5438586c6227205fc0bf070a1b64b778d571e6e34dc6158bc719a20b64b228861118e4dec5af91cf84760afca194d578db202fcb7783851e6e496436c8d3718562f1c6688d5708b60b64b22938110b53cde63b85171e6e473c31f874d117247a478c967302b62fda8e7cc29178a2d741b1815b22c64e7a79bc517047619dc15f91d526ea217c9fa88c325de09e2422c363251102fe1c28711017e5bbc8d0918902463cdc22d88451aa31b646ac8d251aa212fc37e93490b9a57ea422c45b0a2e287442293491a3e5bd497f91a5a34a59ca79bcd331a3234bc22c84bf0dfa17342478409a7be461205fc2e1070a496438886d90e325bbc05f86732846480c8d091890656129c24f81f325ae16c404184010182102469b8c2b1ab233445af8d51046e103cb22866b0ad25be2204c711081218fc79b85170e9a22e48f491d49e6f30646628b4f046e0db433580b91e6e0a4479c847326021f6a05fc3852dde496438c80bf239e34dc6158d5919a22d7c6ab91a1046e103cb22866b0ad63544b7cc85d2de318f441e51cf8e320e14b7780bf0e22473a98bc23706da0a2a8e7c2e10db2102431f8c770a2e28743a6887f11720cac8f481f32de110266998c29199e2d7450e918902b60db405c87b3239d02fe38882e1248a1d0c11d867725264c5c2fd82bf231258949ba82a7071204ac253849f0896037405f8201011600ac1dd8408adef03cca1756f582b6304ab78d6572de10e161be8384ade735646688d252be2355ab78cf19199958aeb1588bea63745349b851a7830e063404a816c9cb707a4afc91a6870b4e141c296ef24b21b6498d8d3715ba30ac5e38d5919a22d7c11a83610c820db433582b31cb6187298dd6ed263618fc28b8c19169e5abc5da531badda18fc98d5437844e50da98dd31b0e995bb656d8c29178a2d7432396af86da56bab50d3f503054756b7696ae9a632b2c6988bb5290e44c21c2c38523a95436074936d844e0b528eac2e10e220df41958ad7917a047ca869188956f4db43a64a6f8d7615bc8c08310870b0b84388837d065622f408e811f23121d0c1c28a6f0ade1bcc81495410c3e17f2537c2e10e220df419581f32dde496436c96f126da5a845378c19152a2fdc6128b0b2d5e103c2b491af10b929be9b6836515762b2c56d8ab715ae29bc3a6865f081e15a411b91d4ade32b746158d591aa22d7c1b685cd12b55a8636c936d0e9e4c6e46088b90fba47a4b5796ed159634cc6628b4f046a0db4159932ea0531d0c37983112a82078ca1191dc870b0df438891892dde1d0c98d84a326e60e149b6961f1ab10e163a1871106fa462498d84a326e60b84195820b03e65bbc81483852de140a692c8d3715ba30ac6ac8cd1205208d432e840f235a59121c2c48705c21c4436c838506ca2b2c56d96a1143a21fcb2b56f18db20e143a788c11172220c8f496ed1a6334ccb2b8d30addf1c441be9154a73f0db49cf56ed82b659ca963c6d918d2322462392c7190d5bae2959292ac670bacb1955db8476576ab74d3f504f15b9e85d90c30e3a423ab72c6370832106ca638032adc7147ca0956e18c5a5b5ab6fc52b28e55b7638786d0adb71be459792e08b23583c2c856d9ad6e30a24cdc745248a1b442b985752416266c4a656d788c214ac28756d58c6e1432b68c74508c21c5cb6856d38086010418b56d18de25192a45c70f2915567e33685df2b3e45029c8c15b272213d230bc8a523a2185ab67d20d091a309c1df9106ad9b1c5444456cb844a0832597c669165d4e762b786ef27395b262e6945708e61c7aa29d453117149562289254ad8f145c3a655a582b64e44b224b2f8cce2cba44ed5a5113947b633891ecad8b42ec85784771f055b0e60c8c2b185a5b0637c92e8ab8319c4ae056bf87fe13bab5ec6bd096d5aee1df9698ad7305a499d56b798262fdcaf88c26ad6b1c3cb59c52b0ee50e161c28c1917ee5a4628b92871e3147be29591eea45f048c9174bc3975e2e6c5e18459097e1bf4b4856539596594c60c56b1969e3c6459756af98323c645fb5623958a588c68f56ad877e0f1c8838d56870b0b8c1c256ab82aa59cab54c3fd07795a9e97f8c84ad4b30ac97f8c24ad4757c45e1528f8a264a3cb4e56a195b2480c562569f8a264a3c9b54ae79106595a570cae10b7e2b9a8a4c43522925a721c2c38525455a76289925aad370b8408f8312ad3319cc2d853d98dfa4f648c25697906e21aab4ac4572c79583e02280430b2d1646b078590ad2709cc0c0830ead230f1c246568f88b24d22b46c169048a)) (q (ReplayFast.packedGroup 6 0x3546325875c9a73147c96482e10de25b8c18983112cea46041944d3386a234c68a688709337118438b851f05c21bc44cd4c87990e323a691c2e10655321e05f871106fa0d643b895b90c3e144428f937f17ce488c63b845b0e7e1b640ad84f510b62e3c64382d927013486a45862d2a993466465912d28c5334e2ef8696999b056c28b9113100e231c42f88c5199933462079666999f1c442978772999b1d5430595fc913b0b1c152465788b64e4205fc0bf1919058636c84cb0e46050409b81a2817f22741ba80bf02c2323c5f386f90db2195c5c74b2f8c5e09e20b0c0bf0e32058424384bf096a14d487f416198d202fc0b0889d191e1be459788cb06f623443da82e106d61d14230871726e62c745f387170efa5a9c11b86690e7214446238c85017215a43218ccd22320554205955a999b33344574b2f86d646ec1bd8b2e999b48bc0d44cc58c9245025a3c6cf2c6610642874b0b97ce0dbc58e4ad7917e209423f4a95a7ba1d3244ec16104961c645a384b5113a1be436c8ad7152a331422c84bf19a21be439c86d91cda1d944669307171d2a5656b889d168e1be436c8ccd06e20dcc6098b0b08b212fc667874d2d4a191c8d08a94999b2b5c44e86f926ce1b643a686472d4e46845534ad7913a2d1c37c86d915ae33146668cd186e22f9a667c8bf1172211c88896ce999b12fc38c8b47096a02fc29a90ce998b304c32b8bae95af144405f8b4702c22b5c17086b728b60c4cb699675065201540e38cc495af0b845a38161017e49148c4832b2cea2b5c187804303be331629a95d2984f1b6426583370e452fdeae795d10a0d2f0e1958bb583e62d725a3c16104962d1a5cdc1670836143a5a3cb4717cd2d7e333876096bb16fc4164b47913a1be436c83710cae2e3c5a3871702c2118444e86f90e8a4dcc9b396a696b7321caf08b1c968f058444e86d90a221be45a3865717cd2d1e5c7871708c21d14170918926e64914195812d17ce048c37c8371168e2a9c5ad8155188e1d9446887b5034606a40d580b907120afc58e4b5b8a1a189431b96e5190a4e5c0ef8c89059a57225a3c6f906ca191c97096db0cc2199c1058ccc95bf088ca174adb8c9a09e256cc2bf04f24fd49ba4ac5859a1934914823b2dd123662b591d6913b02fc647416182c20dd40b080bf11b20ba436c8a2308b6145c981851726162b7c323835b0e9a055444e88b894471c6425a8d391a3212fc8958b4f0a620dcc86748d982c202fc38b86d911b2116c28b93030a2e0ba498586d915be191c3a688b923d23c6466948d985d24c2c69c8acb0df2191c891912b06b608c45a7866906e64b848dd8367119e2ed43ee832b03e622f4145884582de1392204d1d10efa4c4cafe4161817e5b0c0b086d9108a145c22d8408908b34e45da86f90caf0dc41b182d92b32568ca2242ab86de4eea0b0c0bf0db20a7c0b0845b02b64c0cb39885f11864bfc79b8d5323422b7a0b0c16123420aaa204c15b260659cc4228bc8855734e469786f906e24ea20b0cd3915961be41b8864726d102fe64680bf04960582132d12b05de0832125c16923c9058605f83830e22455412582e90db24c2c895931d05de46ac0aa8161065607cc56b826505560834204863f0e9a22fc45c896b23d259cc68c44099a66348c9b5896b10b50aae042967084cb145c55d8bb51a623464898896b117d092e05f838305d20d1438886d90e324c2cb7791ab2242479497982ef2bee189c319824b25fa05540b0829f04ca0aac31f874d118222e441b91e926d65ac42048a23198a594c33582b32c0a577c2d84409865607cc69842ab978a333c56d8b5d06ce02e49df8f2e84cb1c448c4832b0256129c45e902902de0e24113820d05aa020c96b41d390de45e205fc37d017e1c4436c871911b2195c25a915503a609941558b5f18562f1c6ac8d2519a20db405c873f05b2116425f86fd1cda3ce435a91df250a22a483990c90cfa4612155c71104ca4554204867317ce0aac31f8b4712d622fca228b8e92d71bf425f8459108e20d424692e72309102638891552db21c448aa8265055618fc5a38409117e5114b518b9a88131ce438c84b5108e2f0c1b182d9184d0aae38c84b5178a348c5ae8363097e429a132c23b0cee0afc15582a727ea0804102827904e619440f641d38e2202fc46c86d90cae455438c84b503a62b746158bc71a4a5bcc668873f05b2116425f86fd04ca2d7c1b68e6d1d4a518a132c6fd097e1164a0b96ad0b76102424641d38e2245545628ad92dda18fc5ad896b152a2df45fb8b0b182608cc1b391310cba0acc05c8459097e1bf446088bf0faa1f7441b8847106a0994130828d0d0a1a049a4848d2c12034c0e9813729d52d6e69088bf108e20d45a38459097e1bf48c2848d0b765aea5a3cbaf2d5e2d1a562c7390e22455456c96ed0c7e5adc69088c1117e22e44418837108e1c6425a86d9158a2f0c22c84bf0dfa0b6445293811cda0db45ad4ad98e22455438c867715b2082caf19417220e56fc35f82eb05da0fec960802b240e189ca57860519770ca4042812e95b35b6456c863f19763486a228f3714fd32ee31f87390e3212d446088bf1172220c41b884717860d8c16c8c27158b32ec5628d210cba08d437d85c52aca19fc20f85a0984f1b6422c84bf0dfa397c4524ad995b62f146918d551e6e) (q (ReplayFast.packedGroup 6 0x4bfab76c767143a232a797c6d90c7e145c7979184a46f084491b56e98dd21d5a924d5d724924bfab71c83710095ade078878a90130dc44044d2f8ade34ba537c6cd14dd561e1119586ab131c04ac450738e8a41ca8e7c37b239d587e31f961ea72b19149ca53838e164e0a456c51f02d2474c35f96b71159528e36e94a2a8bb1b5ca2e53078db64c1a8a9c645272a075c8a956e182761e2ab6dc391059a443aa29c5270a3a06eca2991ef0c5a4822b6cc51d0c5a141ab68c6490bbe5b3e389866d0d2e1a542d882d307a21132b4cc70d2d312bce1b08af2a8a7158ca2996b3810e5acab64c44b21e15b0e1158390979b17142df8bcc8923013c02584909a4314441bf8d20a5674acc97f486b846e21aab07c64f2c1d5aee2e696b0a56716fc95956b78c4a1d5aa3bc63d0b9a520ca3b96b0ad6701fc22754898cb21714a4456b18cba10d433f56ad8cb219fa9e2c83524494ace959922490d7197c21a80b92d5a150c0f9886b0b7220ac9e256ad8172150c14887d910c95a9e32786ef098e1b6441288352d095226a449224ad4b20643d38116ad0b5a1491256a38a4257daa39c52928e558b632e84352c595a4e290875caceb49243a65577858255da4fbc64d0ce227dab38c4350d0959ae32d867eaccf14cc86956638c862aa2b2fd2ed0a852a5645588a90efa444454a56538b1a316ab15c72b119a20d4683853b2905117e0ec8580802f117c00b56239a322e9aafdc73f0cd208dc41e55f78de244caaefc5211aa1520e36b9482aba310d462454438cce510a92ad2552b115726329937e916b146c45a4809869a44bc40455a3847619c416082a6ab3310d42a1558b8c962202ac4c66723754fc6af686970bd2491a9eec66927b901e603c811f2c214f7e292851d27e24f7aab2c7130cea16caa8ec1bb071952ee0dd838ea8a71584ac48562a82709a41378638a7e303b42b153df8a4a14740dd85610ac6135c22753dd8cce2ce29ecc6810cfe562c38f53d383760e429d4c0ff2c0d16d633685b48bcf179c389866d07a216c29cfc2b107214dd63f382b8a6df0acc9d344098efa10241a48750a6c75b848f745918de616429a4d59925c1182622d8608a65b08dc6ac531384660acc13150738ae241ca985c66d0e26177c2d853018db25b220c2c169030a0bc49808189003e01bc95780b2a60305a40c2818705e246560109194a42f05a40c2818905e201bc0594d598696485c3aa4cd38cda334a304c5171ab2182430794530e994bbe28f92e78ca61d72963c6bd0c4a1432944c3bf0b7616da92cd6932b9148be2e695e6a3ef19b44b551edac0a16e28f1c51f25b9475e31f874ca3ab0ff4229519580e204828c1d1e92bf945e603f82d4a22715a499692fea19f1d1c97986cd23d943260b496d523c5079e15f81e6a14f147cadc4ad984762b6268ccd190e5541ce23093629aa7354c39550298a3e354279cc81b2a39090e15282472a5d081e12182069e5f4c044554f1386ce4b82669c64919a53a96202844c83cf08ec0f34e6d846a0d9479b92170695356639c88a3114a232c45f8a949a9f1be48fc46178e7a1d844668617119534e636c845927b134be2b885fb1d41347e8c0832e990f3c4c9084c298e2e0df4b594c2585b20c225e2c835104a1b64242966b0e3d2d6e1b7872a90ef075c9ca887706112d3e16c823503ae0d44a5d830896170dc4a314af98cda2b2e38a896a94470b1c8fb4947897e116436c8825106a251c240499b86de19a411b93f0928f59ac8c240bf990e1be44a38a2308b62c2c4cd8acb017e321c37c865b169e0dd4aaa82e925e6557c3b085cd0c7a196c46782f7106e29fc57c82b30d012d3e4a38be685ef173431e86f90db20bda565ca2308b6321c37c894715962c2e2888b0a959702fc4a392c9184a28961ba875a9447321c4a3899b14462d6c5f3824b2aaa0ba49798acb169e0dcc15995c485ef233c4668d5322ca20d42bf82f70e41288e05f8c87128e1d7c96486ef0c9e583c28f8c19144a44841ba82e92d02288a5adcd2f04963092585cbe723ca0ba49798155163a4e4c22884f4933702fc643894716b6266c58582f30aee2f9c89083752aaa0ba49798249154e2c740f781d706e6410a585cb0b0de22e3a5adcc850dde34e2585d20518522f148f282e902ee0c4a4a3cc87128e31dc5858b5b06e2173437c86d90e56571cae28d07119e23344658d53043e03648b2883523a20b64a2b871f07d60514239833924b61fec40f843e96b7251c63b8d5919092c2e64486d9017e321c37c894718ee347c6428569240a1afc6a782d92be6232c5ad834511b62c2a5adc6f923c246ec3348b1d06f62d6a6a7cd4f171d397e163838a9a9f02fc3788d39a40a322268fc9471ab231da4cdcd39017d251e64386f90db2266c1b58e6d0e56233c4669165106a347c6a785cd2b8e57146838d5328ae1c7c10f80d905b200f41f581450672251c8ca4d4f817e147c9648c849a3f02fc28f92c9119a20d436c941305c21bc4198969b1cbe1884a2883112da24604097832f0e2a347c2e6945c9a3f347cb2f8d4e933702fc28f8c871cda266c5c7837105b202fc964872b1aa63212736c0bf0a3e34e66a88c889337266c69c4e5f8c822a9a6acc45b190e02fc964851127213556452885b09e5354e2e685690df21cec36c88cf119a459441a96631149) (ReplayFast.packedGroup 6 0x21ac58f43698446131c28c854307e23352178c3690df24c0417880bf098e146420486f30da61adc3348acd152a46ec91288cf119623442dd87dd0efa1dfca1d860d0c7618fc2a184311e06324a566c37306d10bc61b486f905e222e4888939305e222e4888886b06d21be498086f315ca0dac5668b0d2d724ba45a84ae58df246ec3338b30959b0dc41b442f186d221ac20486f30d6e0bc45668ae505e24c043798be91e6e2aa2572c6f9163e312405c938b119a211c41a8ae51aae2fa2572c99f13425734aea852518d6116425f918525121232566d30106d21be497486f318f10bc698083690df21bcc35f82f125c64ba463c42f18da61bcc98083690df24ba4566935b0a2231e40b481851342267c1784acd95ca2b325b3c36b23192d96b18876490d71024304c37b1abd0da6204860906d24bd2209c3fb045a18121b4c369017e1adc20486090ce64c043798527082621ac28b93a1183521ae3048369017e149c3798c7906d202fc3048529081219cc98086f318d61b4c35b92ad12d6182c45f874c88270da405f86090a4e14a420486730de6104c3048369017e149c98086f30fb7145c63c44138d6e31e40ad936b10b625ac63543698de64c04204860916ce0da420986730d6e21ac29587db197a25acb7788bf19ae2ade31f943a90d714642638be90a7219cc35f86b7198e0df429792032dde2d4469e836d10d51f6e9808413098e1bcc20486090a3219cc35b852b18d625ac4348543086a5bbc64944138c124bd42044369898e4c0417986d329420da445c91e908250da63799301081218242638519143a219c2a194a103561f6c22d82f30da61adca1d91b30c0e18fc42d882508fe04ec1b496ef156e473c1be8d2316ca0e240f9836d1869104e28c845b143a46ccb3984f310ce22fc2098543104a11ec23f83e901e604ec6b2d6a507612d9e5b3860895bf131c45f88b9104a20d48a683530d661ab416f847f244a2b7c3914d5f8d7e1adcaf145878666161c88348c98d1e18e23c0c85d10561e02178c2f10a9e23226abc1f3115d2b9635f8ae499ff0dacb5c42818cca1bec2b5851708b61ce431f85c5290e523c3a691c31e5e01340fa84cb118222fc1408883106e334441e8825106a168433f84132c9a3ce49ec42658d7e1adc1ba91e51a460994acd822702de0e22666c039007a1212617c1bb242d2b969718aa8881310241ba8ae496934694a1d4ae588121adc6918265044e0e2a204cd5f16921bcc35b840915ca359461786f90cd20dbc11b91bb119e348c3ee81f3287a0a2a572cae50de62fa2572d3010de633346af84090da62d2435b8d2319fe07cc3328519290e35a41c582b1059a2b949ad88c10fba4c5a666cb4908124c0437986d306de4784465877d1e6e547405f8519098e523c1c58c93059a2aa261ac2b1236910266af84090c131bcc64c4409881202fc980851906d62d2437986f90cd246ec465877d2876183462486690df246ec46787dd288606ac999839088131bcc5f4840906d6357c5a493010de608dc61a8d650df219a430491ba986b357c3798c991692199411b840906d64c048f08609919e232c3ee877d1e6e06ec1b586f30c120e44158932f1571182635f86b7037614741c882b1059a4f7c14581f3065e56a4b41818c8813357c5a493010de61b4c61a8c79046e0dac22d8517266219942048ccd03760e4415882cd1aae35a2204c6fb0c12478420488caa6634e446b24ccd86d62b941b28ccc986b30d4b608c1a9abf1adc8e493310eda357c67f53318d6e5c4266ac5450a86050406b94ee96cf0de4992480b86f25ae23bac379231a18bc3ba436988b614649f4935b23660da442d880b104a1e8440a847f08f6045c1f4943096c719bc3b74b498de65c6c05f8cd526622d8c5a48b66ab471af435b85272db21dba5a4c6b70de62cc41be96ef0ee62d9429495f116914cc61bd971b19ff547405f4201ab46193416082010d2e1a6c202860099ab5c741bd971d2e3602fcb8f8cd50de64cc45f44cd58de65c8466a86f318f24c04465877d1e6e1bcc35f86b7248a33fc292899f15525794aea4cff8a3a33fa66ac6f923c246ec3338cd48813145c20457218df24ba4980571fae3a4cc4379837117d15c6eb8d971d8de62c7ab8dcd5f0de63264980837b25f206ac1c652c58df64b1441657198ce20b1c34c571791724444b8ac3710ec95c4e31f874d117244448fc4d5f898e4c0428c86f30da65c4cb778d5f0c7e1d34461877f0a8610d466a548f8df618fc2e2948eae271bccb7786d32602146435f837d0d6e0cac0f98c93290f18fcb2b94870e99566eaaa88bc90fb566c43e571186fa1dca980c6f30de2325a744c6f11959344e46788cd22ca20d49804d0d8dda1bc46544cff83761afc35b8d23231252ecad4818d061e09b445e4cfd99fa34342df8d0499f733ec67f4d019a1e344c2e68d009ad717142de8d6a92e31bac38289708bb73a242ed570f85ee353a980c6f926014be628c86df098e1be497c570d8a4e542ab85c3f907b14ce61668adaa5a30df466751c986fa1dc2086c0a1021921b643691c926721d9c42f86a10c0e4b42b84c09b02d95c1e2118fc0ae0b4fd479a550b86fa542ab81cf55032a3f22b80c51f0eb95bfe38091f8adfb10d431f854311761d32b7dc70b0e5d5be637c8760adeb16ec9ca56f38a2a))))) (q (q (q (ReplayFast.packedGroup 6 0x29840ff446f830a232c3be88cd05e235a423780f905e220d437c92250b7e16ec37885b7282e2c9a2dbc6f1193d11be35b86f101f2061446682f111961df46b486f9106a131ca4192250b7616fc23783710da61c8c2ea85d311a21ed43bf91d1119e20ac3ee8669046e23ecb4e80b9052201340f985b70b66327a2dbc5390ebe1bc417986bf0d6e18b42db8a551a863354197851102465944aad45b78de20bcc35f86b70cda16dc52e83bf065e335421681230a7e069a47dc6f1030a0bc4465877d1ad23142237c6f917d630dc33685b30b62505c0f983bf162656445ff418581f21be490687610eca4e2c5af860706e22fac07c846f030a18245834185830a1ae645f943a88df1bc43048b12830b2fac41a92250b76505c58240f9830a44ac07c86b905e2343423791a28d73343417888fb01f2468c45c8615a29a44441b8861481f303e40c2c1851a1a0bc432188fb13f250ec45c91111e061bb435c83710ece479c3348b368d73061468682f10c8650ec237c8b9222211ba07cc1851a1a0bc432189f9287622e48888f0301f211be23788fa81f334341b289f9030a34341788643287622e488880f911f61bb4906860915d103e607c82c70ce2061468682f10c8650ec46091650d761ae432695c1282a0744aeb85bb0d32498c1bd9228993b19a464e4f038dda31840c28d0d05e2190c47d943b117244448f485190dda4d449c5824b23ca2d540aa936a91f71bb447d8caa9ad3190ca1d4d3589764f0a0c2c6ed11f606146554c9d86de1d9a0c2c6ed191606144fc4abf837630ea4fcc6ed18c10d363aa88b9229a0d320c2c9f901f21bb4781885d118206140dd8abe830b3434178864301f21bb43698c9d088e11246b481851e72145c69a41858dda06ec28e818517dd35a612783650eaa14440dd89b71366443c08f922d27a5327668682f10c861bb43698d690eaa144464e81bb18fe158c0c2852517de3cbc6274d69849e343437683651ad2144464e81bb17de061463f4d698dda35a479c8bef0d7e05ac28e8c2e9e731bb461a8c1e9e0727e43768f03186a2fba781c6ed22ca0bc468686430e7203e42b48f03189e199c41e840b081e31fc28e92091e5f31c41b895889e0708d411b8aaf2bb62c926b4c6ed1a6b496c6274c0b82aa102c28649f98dda322c68682f111961df48d192ff1a6a27e43768c7f0376232c3be82f11a1a4bfc28880f90dda06145f78f37157f30ec55749f98dda33c407c86ed13ea27e468695bd0376302c1b28c3b157d18563b387650c2a4f5a6a4c23719a134d63768d0d193b145c6304c3b859a0e42598cf190a2e4a9230cc61909f524ae1bc915491f75bbc07c47c588b21f1243ac8cf271521ae49590388f5703c409987aa8f8b12ec23d461d8f8a1fea25ec37b2a390ade28e81bb0ac503e63768c610dda1bc465480f905e22cc431e86ed056e50ec64542b790d62cc432d88b922221d9c25e82b689830dc45f744bd86e2092c237d20d0dda2fac9c5860916210ade07c886b1662196c178863d0c3a1bb43788d491a6a0adca1d40f98c3a1bb407c8c7e856f22e488887670c3a21ac376938b06e22d548958c1e81f321ac598865b05e2343407c91a3117244443b386ed27160dc4592912b17dd03e637684bd05e230ec47d81550a3a196c31e873b0ad203e4592968d17de0dc48f388cf119a232c8b28837225a1df415b8347107a102c9048c70856f0bc497f82b708de0d9432d863d0e7615a417986d306a6229437f84c1282e16ecaeb867f0d02086443a843922d10ade178863d0da615f42dd85bd282e130207cc5390cb64e2c1b980b9119e232c46887dd225a1ed447d815502d206a40d2813517de4f3c8f882b701f206c491f812891f71474b3244bd9876196c178863d0e7615a437686d30e02471422c949b119e233446888a5106e1ed425e83c7098226c44d989b72b7a2fbc1a482dd06e20d941a388fb107a473c20f8425193a2c9247dd1c511a21ed446788370e02196c178863d0e7615a43768a9911f60b741b88347107a182420f842514e6327633f8685035222bc15b812529d513063768c9c897b1bb461d91c511961df417892ff119a211c46791650da618f43808459091a11cc2be85bd193a0bc431e8c3b238a233c8b286d311961df497f88cd108e1c0422c848d08e615f42dd8581097a1304249804b10561f7437682f31ad2505c5924d7386e245fa6b4c03b0cb656441b980b926de48dc21c842c98771bb46274c358d7e1adc9c3837523ca05bc61a4b718e024ba230ec6ed18c21874178864310d61bb4a408c4e8c3b21ac17885690dda1bc435f8d7319be18f4ad28c3b26a22dc4207865d0e760dcc6b4961702aa4abc8e98aef04620acc30e4d698e76217441e82312241355e4658cd78cb61d9a45dc8bb276d0e2635f86bb0d721adc6918389061e504c45e4cc7886a50ec45d9142997b1c0cb104c35ab36348a435c6ed0de232a4376886b18c12c36076844e90d72cc44358b0d05e21bb461a8c7f0a324bfc461877f0a72112c627843521ee450c2958c70986b1bb4645886b0dda31fcad18b0c96631bb4651486b961a0bc443586ed2ce605540ad8bef06f24cea586c6ed19552b962de96ac959b1ce42b4851719a2230497f486b8a2e59f2178c6ed05e21bcc64a42f18de60bc462d440986fe4552178c2f10de6) (ReplayFast.packedGroup 6 0x2dc0b086f117e109966898d4e834f190c37c85bf241a233c46688cb22ca20d43be816bad124bfa05bc0b702d603e437c82f10c86058436981a726d21d9446788cd22ca20d4b4485bf04c9069e05b816106d6099490681a7119909961328bea869f19b4b0d85b1030b07cc0c240b781f20bc40b080b702d602fc37c8609069e092c1b483530ec2233c68987dd16062fb412581bb2a3a4f4c61d836b05622a349d38bde86d318241a7824b01f20bc40b086f925fe22e4888876106a7199c3348b04869f05ac07c80b7017e54740b580f90df24ba40b0837517c90d1e288832782d25b549a242b58d7a1adca2c41a7a36e03e417886bf0d6e2f0a0b0c16101f21be41788371034e4d9c8d141a7834e03e405b816b056a02fa16ec141036247fc19c41a781f202dc0b580bf03760dbc0b082370df219a48dd88cb225a0d3c46787dd27a60ac49e781912009058607c81a705ba0b1c378816106e21be419393dd23750c9e07c80b702d602fc16e82b102c20dc446787dd0de20ad411b932f18a10b7607c80b702d64f4c05f42b98cda1934b1293f0856b1bc425e8b26834f0bc407c816b034e132c1cb81610569069e37882f101f205841b881a72b8a32920d3c16101f205ac37886d305e60bc41b881a719490ad63788ca4834f1be46a7863d0cb6354cae38d07119e0d1c10f917501b248bc15a87fb0fd20ae20b0c37101f205ac05b80bf034e2afc0d380f902d61b4c37c82f10c864da43b28d1325d231f407c816b0da61be4178864326d21d946898511016e02fc17986bd02c208dc59182bd857e0deca5d4161989a199c4d689a90df21d9446887b5119644b44668835119e190c39d8569107a102c208840d0a1a48240aa8c6f02c20d4cb04918505be0b742ea94ed0ef1069e07c86f90eca233c3ee816b06ca02dc05f8a9f097a4f4c53582b126b105ae36982f101f2069c15e816b064e0bcc1b88c5f0df21d9446791650c8615a41cb95c52b8e341ca2b8145043e03641f780090ada4dd2193c0b7064e4f4c62c432782d603e437c8327119e5c52193c2b102d60af43ee82cd06e20b1c5368237265e2ad20b5c16b17c10af60b580b7057a30140b582bd01f2069c17886430df21b4c1b483270cce2d7c46787dd245e30249e982b1058e2c1c1198373265d0da60b58bf4864f03e417886430df21b4c35f91a3293622e4330866922222fac5b28b06857b03e40d382f10df20d94b8b91a2834f05ac05b86f119ee303415e86f101f20dc456082350df21d9446787dd037612f45a181a707210af6378816b181a0dc407c89fb13fe1be417882f30da60af468783972b8a571c683814507de087c06c8326857b1bc405b8abf19ed069e9998cb682d705ac3789351034e2d0a0b5c2bd2aaa4d440b58a6d034f0dcc1b4416ba6a203e41788643016e15a435f86bd034e05ac288845f185e2cf222fc6f90e7619a41198761119e20f420592da834f4d4417886430e7615a462b8b17271608cc4678cd1188102de05b81a708be14e43788511053e261c4c592dc88bf02dc0d382bd07131bc4631436981f21be435f86b72aaa0dd48f28d23224207cc45e8231108a447215ec0f90df20bc4369864325fe4da445c837322222d7c9a88b2a834f0af405b81a726a20da407c86f9098e0bc437882f30da60e243b288cd11a2209441a877f199a489439185d30baa3354027804d125a56444f1438986d6463499d862f0c6e05dc0b9838886d303e426386f905e20bcc36986bf0c8635a4974936925da22fc1b58373104a20d4b5c8368834f02dc15e80f9098e1be417882f30da61afc35e81a70c8635a4974936925da22fc1b58373104a20d48648369a5463334912872312360da21cbc6f91a9e4f34a4141a7816e1bc40d382bd0ebe0e5c9a880f9098e14e435f837523ca0554aee85332d3e105e86981991ea10e5e05b9351057a14e43af86f116ae0dd41b99666857b02dc29c86f10a22146414f81a78d7e05a44df89bb2216474a0c2c3bf2b2102de07c82f10d7e1adc0c288cf1196220c3be846f034e468c05b82bd160e0dec304832b176a2faa15ec365057a2c5c8e78aa0857b03e417886bf0d6e2c5c4fc8c5c816f061417880f9034e11bc4668835119e23ec05b85bf18b902de07c82f1030a233c466883508de069c465877d23464bfc28a86f906e658ac47d85d50b76190c8b2856917c20d94afd8c5f046e0dcc07c86f905e20bcc36986b70cda22242d881f3077e44744579591016e02d415e87e70fc61f0c20b8015072e117a47dc2f10c86459407c86f90ad20bcc36987210e3e575c2be8145099a086c5f0856dabf60ce41cb92a70fed069e237818511a21ed44668835119e20dc41582f10de61bb43788c0d11f615b468481a70cda343c6808cb70c7a5ac20d3c0f90df21bc435b81a70b7616cc2d881f3077e564465b41a7846e19a41b886f113f627fc07c86f905e61b4c390871f028a13340d381f3223a22bc10f80b5064d069e37886bf0d6e16e419783bf024632dc05c842d0a82069a2b6c185119e233441a88d10f6a11bc3788c0d11f60dc44fd89ff110603e437c82f105e61b4c35f86b70b7e2d742b693d10e3e07cc0fa814507ca0cbc09183390ff648040d780b5034d23ee378888301f20bc435f86b7168623ec68489f996ba07cc1bd832a91f71bc43048b428b6f)) (q (ReplayFast.packedGroup 6 0x3324b5d8d3e8f0314ac2a18cc9086a1e023d9d6eb19925aec3c0d6ef1a7d1c9637d947688df08dc28c8ade87130eb42e9857c835f131c2e681ae86a70df405b428d816e0df40e980f9098e0e24947969d23d2219493f80d7086a21743ee845b0da6144c237882508fe04ec178898108f60eac1d683530df6593441a880d05e61ecc33587810172013c1e6882110361ff43bd85d50e4a086c8ba94f50afe183414647b3816e1bc4b778d6f1abe2db21c4c46f03a603e417882f30da60e2428984c708b6209423d83ad08fe1f8ca508a1d117204ec43391e924fe4dac06b80f3022e1e8c40f84410b9a23ea1c4c0f903a6131c22d86d30a2611bc412847f02220d4c37d86ad016e1bc435f86b719860e2466d936b2846218490188c71672348cacd937b17fd11be0e9851305e21bc442d88bf2d3a4dac6b4838982aa056c99d8bfe86a7074c289845b09e203e426380b705e21bc417986d30d7e1adc412883508f659349128723075a16ec2df85d5065a0e244c0969d23d2219429c83532d32508c253852e87131afc35b80f90da6074c26388350e460cb417892250b7e16ec39e856908b62294289882508fe03d4a4180b70de20bcc1c48cc319b604ac09696992a7e508a1c4c4c708b6144c23f813d143a219cb3f846e86a7296466a41d383a60d4c3d98389186a0bc43e18cf51812145497f88b923d24c9a3e1d6ef016d074e1a980b703a65bbc67741d3816e5bbc3e18353016e03e417886f30dda0df40e98ce9291614acb758673167e17ec682836d252d074e35b80b706a60df435f832d19661f0c07c88d90f660bc437686d3090e130c25a816b1a0a18240e98b3e86a70e2407c88d905e2173432183530a2a4bfc46088372d6231021a9cc571352236405b83530cee0e2407c82f10b9a190c4d688c1106e5ac465789e386fe522a4d6d2ff1a4231524d4c8d901f20bc437e84c328ee310248dc15b26e21acc27a48d98f6631621a9c38901f21ecc17886f111b2246c65886d30de20bc407c83890f66236448d85cd016e0a7c97f88c1117e4594441883528ae227c58b888918ba53f41a9491b8b9a190c62c96b1112e1df414f92fe91b30bc407c83890f661f0c62085cd0c861ce405b8c59162e222462e96b1046e1bec44b889511b251dc3be840b09864bfc62a85112a991f0e61a8be08f671adc05b9161162e310461a8be1016e1adcb8880b705e20e2432187390ad2149c62b82b782b6103c6a4880510ba0adc9bd41ad86da056c20787b3035a201442e87c2856f1acc27d41ad835a02e4335840f06da08dc39f85690fba20ac6a482b7265e0a44994863d042610cca5c47b382b6103c8af87b323a244b43e1c4fb0d6647c20b5c6fd078e198c3e140b7816e05ac632489f8dfa47d2421c2cd0d391e0605c878124b50d4e37d86650b410ade2b48352856b05548f241af8c7a5ac421a8899113e203441a877f0afa15fc3928549075a086c0d681af29dd05ae17882b70c86246c05b80f90da601e465086fb064e02fc15a8871115222e40b543278df6146495942b5908603e405b807919421bec4d482f1056e190c48d86d30d7a26b463a832725fe22fc41a871f09720ad41df85a10cc6314a193c5251086271c4e187390a220c9cae9920917e6314c205866311b2168c11a81f32b9a2aca4d6c8b718a526a615b80b705e259ec97f88b923d2320c78c8c529303190cb48492d8df6523248dc2f101f216fc05b80791941202e32694a489ef147490442b7816e3a2203cc0b701f20bc437886bd1112319465682b7190601e463a84bf0dfa182459484f7194e1734a41880b116113de3368889016e01e463a82f10de232b432184f717e6319407c86b712d622fc79b943b15662afc6474079816e222415b8c8318ca03e427b8bf305e21bc465686431386271c35e8609165201e465385cd1016230479b943b1566323c29295d504125732405c65f0c86459441b95d70d02074415882b324b22aca15bc889016e13dc5f986f1195a319417887e302b622e48f4880a80f319b405b88890da613dc5f98c6501f21824594836d0de232b411b89c3138e0bc417986b718a602e43358079017e35a446088fb0fba16eca13829080f314940dd93d30a3a0adc61d82d100f2491a47dc519098e35a445f8825199a230c3bf88351182459432192250afa575c39286ab075a086c23f8cd5000a50ba45ed6ef18dd22261be922289ef02dc37884f7195a19cc35b93a089ef02dc35e86b709ee0c9c33993a0864f144463283272cf513de1ba84f6901702dc632961718a513de05b84f718a602dc27b8c6505e25ae4641840f0fc64cec45c8155230513de17884f710160de497f88b923d222f4b39480b86f213dc339888901f20bc437986ed0de21adca1192ff117e25acb5c8c670a520da429190cd25b2126c49592d689ef13dc4058c5689ef0bc41bc92ff117247a427b488985e20dac44492ff117247a4b5c8c5709ef13dc45ec155267513de27b889b881e3102444c36b19fe488c05b8c8316ce02dc1788643046209145948acd18a521162df889a8fcf0dc41b292e08fc7145c97f47c38b7e51ea3bcc36f2b8915b613380d104c112f610d95d688df174c38e85430a8a035c220445fa3d24baa208c45116bd10364c0923286d3131c05f43538c8a46ba05bcc35016d058689593dc816f) (q (ReplayFast.packedGroup 6 0x190c5b34e0982924eb20d7c053020a06ba6e5c6c30d9636560298057096535be31086bb0ead357e028935c996703f48e347cf826e32cc1a087cf0ff5356607e94f08f0715c42b987829a8b2dfca614d43899e0da426941af8aea15cc01f81ae9a7f089c14c91da9a63024406880a8915722ac38f4d2d827a086c18183389a530a7495b41fb860a045a00ac1fb0b3a00541e64d2181e204cc0944d1d801a02a268dc6cd0d760c4c9f64d1581e249b2659c21503f12d1606480d51b39236e31486211966236c5a286969a2716fc2de8ca297bb2f740c781911b25344634091c108dd343e31486210d3603ac9fd4b078d8615bc2b886bb160e1cb25eecdcd0336365a579c2351ab12a2e5458c3f15e62f72686ce0b1c02167470a4d059a0a3a82685c48b28193426738857b1c45341671b859d1cf934067508e730af638aa5e1cbc31c292d5e5ab8e42981b18cc3668c0c99ff4e54698946299eb101c66ac22f0c11332e2b7857516592a2e545836706ca2e12664c56f0ae60eea661d1911b8d33066ef818f1bf132fe6e58d95032a379265cc229041932de11391da996715c42ba82d1058e0832657c6c30d761cba63dc6930721312e717859d1ca10b3e2b78575008608ac16781ea986b14646324c2f89fa14ca60bc71d232d2a7689894451539305668585bf1a29303678a91d297eb1b0c36685710aea0cb444893f2978738246ff4bb5860650ba5b6c6cd0d760c4a59ec5750ae62cf25b3d6750af92d9606a82dc96bb0b641b1830696af36e423b8e3c969b188435d817f0ead2d2e7158e4904ae36325a2c22923b52d0e04180810bfd2cf64a6920a967319f47244b338d861b3414e829906552cb611581ea96573854a6b8e02960f1cbc203926e960b0414a6c47c38f860ec2573c40308a52b065608c8a95bf10143044acd9a2234542e68d028ee714a43b94ac1817e33e2536c0bf1915298680d90fd0a8243d252ec53f0a7a43c252cc6f90a261b641b4845f29391dbe382876e94ab17dc2fc808a945f43cc7a8842321d128b687b90ed08463d5250fc6fb2339285633396f8941f19cc3869660941b49ac80f49ff8bca59a225bc05300ae12da4fcc71705d61b424d6c371272644bc8f849a986e6554a47dc0572a6d23660aa8b489163490426a482d86ca08d41b788218cd2169240ec8070c1648aa3f1c6471e25077e03c81df26ed1f0e92583cc8f7f064479d47b3a3c2472c416478387ee0f623c0c2d90dc235623bac6a70e9d0bc638182f08ec701e43a28631083659e2392c3612ac11bce16c8e6c81eb119c234862501e91bc62b496f08ddb1e0c1a846098ae215bc30045fda3fe06c22d7d165272916963b185a50d4e4fba2d2d1bb0d421d8a2c8d223041912361be95c90e2201e4691831122ba4602237c63f0e9d11762dc85b307422072209c7dd265d0e2611681ea864f3ed40ca8f3485e3198c2d241d388ba1c0497841af812a00ca0b5c7452c6903e603c96d281eb106c2c840b7a30216e420985b280f30bcc36982f101f206bc0e986fd08b212fc03c873d016e190c28b87e32226230445f88b922ca2094423883523d20e2423d847f0e461c7c1d580f5027a16fc78c8459091a16bc1e540b780f203e40e981af097e1bf436980b70e3e22a441991fd0246182205bc2f101f216fc2fe407982d611bc07c81d3016e0bc403c86ed18960c9cad180be8ddb1bc46284609816e1adc248c37d231111be622816b85e203e40e981af0c120bcc3698491017e02dcad186d305e203e40e981af097e05ac23746098da60bc407c81d3035e12fc0b585fd8de201e464f449188b21bf425f86431ad2146446088bf118645944128847106a1dfc1c48ccd09224614b0485d519a911be05b888918f50d4e7958fb1032a4002146c1c30f7e4f2a0d7c0b706fa06ba140c73f056d06be35b80b701f2074c0d780bf22aa0bc437986ed270a1dcc91185290a4e17ec1408cb9168a346c05c85bf1eae436c955836d263a3042140c2f1051a02dc07c81d3035e02fc35b87730a52488c9c291550da626045968cc1050232fa146c0b701f2074c0d780bf0d6e1dcc2938529270a455417885690de22d3468e8d2d19861cf431e82b7186a305a0d7c0b72dde17f43768539051a0d4c23784b501f2074c26382f105e61b4c35f86b7035e190c28c8d69118222fc4619165104a1dfc1c48ccd1a464624ad4959b11f617342ea8a151696305466a836d212106be0e980f905e21bc417986d3143e286c69681af198517f6146835308de074c07c82f10de21adc3e18d230c1207cc2fe86fb0b7e0c9c9128d2d15ce22c22fec1d301f20bc417986d31a52283c50681af197d11be07c81d3098e02dc17886f108de17f43ba96eb2dde1c923bac5fd08de02dc07c81d3098e0bc437986ed0de20bcc36986b70f8617ec392852b1a461dd40f9878119b6337437d96572586520a3c0c4c70f02296452a81af1add1e0637d85bf28ee435c5b6836d186d1c966658d430e4a35122fec46f016e03e40e982f10de20bcc3698673291628bc5168ccb035e5bbc6a2446f816e03e40e982f105e61b4c35b846f284623ec2dd9699094e4622237c2f101f2074c6b488c30efe230441b83270a32190c05b84c705e61b4c35b87b30f0217f4316866f0eea2fac41096d702aa11bc59996bb16d111be1b6846e9043) (ReplayFast.packedGroup 6 0x27f423688eb2262230445c9165222248344f89563282e5bd44f7446d99c627f423691f3127e1b846c3823b204627cc32d863f0e9e526c46088b90dfe20dc88889f11b6e1d9a236d1f3127e0d8c8958966834f012c72440f981f2274c6c38da5118222e48b29111241a369c4f840f993a6361c6da89b30daa36940d388b92222285407c85bb12a103e66c38db513661be46d288b922221d941b588bf106a23048b289d30daa069c2b48a81049e1d2439d963b0e3e11b423988a505ae578407c88f293a7361c6d288b9222248344d98d871b4a22e48888a1513ba274cb4389d693a726cc6c38da5117244444e94da59b6a2a0432389b30daa44ac8f98da493bb361c4d98d4f142a27726dcc6490b252a065408d7511d52a065408d751b0e36d44d986f906ba05a497488ec950336d46dc8d7511c247cc5404db99b0e36d44d986d50df236e432d863f293536e64729023135536de1b592149b6b26ec6da8d5f133d36d66da91f3127136d667189b31b0e0decb878e5f135536ce29084ee9b4f0deca0b820b0e2a473c2dd8d2311d64e5449f4ce3a3e624fc67188eb2256259c1b08d5f13de075c6c3804306f60dc481c4da5a2621d3c1b2893494af012c94e4951a82e275a479ca5711e625446d1c1d72491367e89b8a149b3b44446a749d3942a274a6ccc5692485365e31f87529237484c30d891a9b27066c7d24d919fda0c147fe4d8b9f9a3c147cf4cc78c7e331a456c2451159362637593149b0f4e144e14d85878e46a24bcc25d11bd25be4b78d5f12f135f637d85c524492bce3238af29af314848994c87a72a0d846434d778e2e01e4170816a9aeb0afcb124d5f8dde583a684c52125cd339e1b882d906c64d22671c23b0ca6531a31bc05500a218dc31682ae9787549c14b85ab006208325d5d53d0846596a5b2c0df26d92d5e11483fb0b5617fa04fc09f01852d3695893f929f12d1633e83f10f911f9e32387e69287089c1c383288f07087c5b2431786063e02077c37d0ee5017e5828b770d961b342b785750d7635dc02f8dcd02fe05ec0b88ddb1b66043c6e9847919da364c06580ef1ba2377c9e48dcf22d615eca6040ef80be03340658dd71c6e374202fcd77160a017c0bd8e1680c30c64197405f9aee2c145bb80ef02e205e46da8e1108f2017c70180cb27ea365a02fcb051c0e36d46bb8b7707521b342b785750d764f2402f8dff062e01846cb40ef9aee2c1436586cd021e33b45e186cb0d9a043c0778d770c6205fc5a6850d0f0603345a2855d053e066c6f947838d9a18cc8e986cb0c6205fc2868b4d19da15bc2ba8d911b4e1e0c9e48d9d1b46157414f478396ee33b40bf8da708f2367c5a6803f0d9a15d42b986bb22d6250c6cc40ef9aee00fc5bb86cb0c661b342b785750ae61aec5ab93c900be03bc0878d5f169a45ac8e987831b4a36446cf8d9908ee250e182894316f22eac0198365015e2a823c1c6cd1aee2d5c02f80ef1abe05fc35d85750ade4f248b58b77019a2d1471b87831d1637047138e611d0e15ec1829342968b066c6f847838aea35dc2b793c916ee2d143c18e3719c6370c6db8dbf1b8a11cc6734ce396ee0ea42b7847719c639ec72e8e231a125302671c0f119c5357e5828bc397ba3792077c5750ade4f245bb83a90d762c1436681711c1e36d46ff8d971c0e0c5c23b8061860a03345d38e0d1c6e2f0a02fc5751aee15bc9e48b0500be018436586cd19da043c0b880ee96af2c145ab8e031c1e36d406c80f11c1a0ab46718e0a96af35dc31886cb0d9a05fc0b88b4d0a1a043c6768b571abe36942458d749abf121c06680cb1c82390c3c1848b1c7d2d5e0318d5f1aea03340658e41168a2d5a6bacd9d1b4235d46d14d5f8d96018c36183bf09662d5c0658d9101e2338c6d24ced807e15d42b98d5e99c7017c5bb847728512d5e5bb83a91c8636e45ab8e4501e245c4676851519c535de582805f16ee0ea46c680d11afa35e45a2878317ea38fc7018dd11c86122c6bb817d1b722d5c07894289aef2ddc6bb8e44968b1b0c3658b45096535e66bc8d8c9afb36340698e852b4e2c1470b4d7981a63a126bbc47318a935d63c18b4587ee5012582c0cf01923cdc6c48d75160a35dc0708e30960b033c79b8b451b1238dc6c580c91aea34fc6bf82ad1b0e16746be8051160a35e26becb770ade15c40218a350af635f26bcc0cf1e6e35e479b80cf168a03246ba8d891e72064c6c24f39853a4a1279bc0c927ea36ba156c5710ae60ab2729c29d017938de2028e36968b394c9fa8b449e5f4ed4a8f4f1587c64802789c3e724013c0e14e943e9d13046c3cf950e9a53037c6944e8381e61e2a73bc56f0ae217342e28a369967014c6594e738dca21da738c3ef087e48d42674e6d87ca494a729c0d5019e36026ecc143026a3762718c18f1af13326027804d1c612f666648e7697a72dfca9e4bcf8282394a447c20f23b6223a346ce8b29b639ea049c0930136062a0fdc571179e2f6468985cd17a503be6ff8d3f1c02070c077809301b636d43468e070f3a07ea5ecc57117b22f3a728c6290ade18842b885fb19aa1a6a66cce83084639ea55cccd915720d945fc4e4982665ada71bc56f0ae238da71ec3e52af138de349926e99933a1c2458dda973f0d943aa4b77999239ca53ccb77173e0d9453c4b399d422ce47424b678dba)))) (q (q (ReplayFast.packedGroup 6 0xf406b81410f090f2601b80c70ef50e4e01b877b10360f241c983b68ef3033c06b8edc8d73333c29846038106020430146a58dfa19741e385c50853168441484288b270ca49be832c890b1be437f8d4088fb1b5436f8cf08623033ca8f428b8dfa130ca4142899a06075c372864505b208d41b08289272a21dc8a9887110f604f48a687d706a215b41338f2f27fd0a261448d030c8a093c68b8345140a2a74130c361046a0b640eb86e50c8a230445f88b922ca1f543f8914d224e09842b68b5d06120d441f6821f027a3a0a144c5bb06c2340c0eb82f3049e0a245668c150c9619b434b82d103e240fa144c5bb0dd2209a0f6c079062103e609a81411de101f624286a508f901ee329827304f207240f640778032022c117872c808b00648ab872c80870cb4448832e80831b7c28b92a52bf9007699492832c2d006e01e83e9259500668f9801d01f2224c03e801b00820064484401b808601142ca95b70b25006603e801b00f603e400e88932446083403b801880fb007444992230516006c022807b00fa17fc30186b905fa187cb374077a1b60a248344041803a224c9118779134a16f44cf401981f2006403b80bd127201040218f1b1dd20c14799489386fa0072435c6e106c64cb23bcc28b13551ae6021804500f601f447986510c06164a302c6e123ad16ce31f96ae862f25ac35c42fd8e0a1dc2145d6ef003900fe38891c8803b270c4498d5f05fa240c334801d007e194c48c9625298e328c52082b1047e18f44bb836f0516294c2de944d23c10a2e449803f123200748f989570ca6531c11f897713ea0b64481836f1abe2904372856905fa328c31e862f0462589415886690e760a2c8de88cf119a4cdc452871308b22862145c893007e246400e8653298e08fc4bb890306de357c52082fd194618f431782312c4a0ac433486f7266e233c66b403f91ca240c17e91f3007e0c5c449828b03ae23fa18bc9530566237a01fc2fd23e601dc07c807b05aa00fc021831711be11c681788ed1d9d0c5e03b82fd01f201ec16a8041008640bc7b8830520e10a2e03b80f900f60b546af8043147623bc4a582b3205e16cc838401d91260a2c00e8653129d00761458893120619a48f986f900f60bf403e8d5f0e32181400e807701f20b5418b8471133d16ce020803f04ba0c147564471807e010c36b863d0b9a40b4a3c8ecd20de0bfc4bc431780ee0bf407c807b05aa224c8f98d5f1206010c51d895311ee0dd40eb8470803b224c145807b05fa01f46af87190c0a47cc481803f008601141589625003a28ec4a988f706ea075c1b9886b04b23b0a00ec89305625894145807b05fa01f46af87190c0a47cc481801d0566259c46f837506e6173436b86f900860114ae3886b05fe4102145c07b05fa01f44498d5f0e32181437c91f3120600740208043062e0a2c15882b32c4a259c47088df0dae17341b788eb27c20bfc1808f6a862f1be44498d5f05fa240c020803f147625cc4a985690dae0dbc16c93bb119644b48f889f302aa57cc0c5851f14550a2e03d82fd00fa224c6af87190c0a47cc4818669003a1de432994c7046218bc18b896f06de1cac46788cd0fba20d4b49828b13de28cc0f98d7d146a1c542d9431780f60bf403e88931abe1c6430286f9120619a402086d70c7a1734ae2868128f20dbc44c8935101a0c5c2bf477985fa240c00e80f900ee01ec16a896112ce1de4470496180f60bf403e88931abe1c643028903003a25844b7894b06de34624b0c0430b9a5714816836f03ae24d24a2cd9d112923b612e9070912700744dd42fd85fa224c01f88ed128a095c76b494591260bf447fc8ed008640fa476c03f008649d217ec89305fa23b41b08961112623fc17e48fd85fe0c047b648ed85fa23b4a4f889311fa24d447fc903007e010c1ba83732bd123f6476949f1aa21444a4a89570df2240c1b793bb119640a48e8912d221a2512476c903003a224c1b982330cd21d9c46787dd265e2782475c2d913350bf600e82fd137511c61b9902a85fb47cc4498041008601146af9495240a399481f8f83215e1b4c17e81d712710bf639d894b148227bc18182fd0df211dc23893da912700fc0218893130223f437c801d12ce15a448188ff293e237c325873b1aa21444b809393119a23ac476845b260e577c1b448ff807e010c47f4981803a00fc021949511ff224c47f431785fe0c5a48cc6e92731243e1b186f2803b240c1b9801d121e355a481c0f912111bce1b786f2904319b44ff46f3846e20822d2c3650b4900764c38749008601144d589030b1e00748f9899f0de6292449c49039232240c37c89b29233232c487d12d0efa47cc07c8909127225fc89889612aaa2392481c0f912064eec8dd8667121d240e07c939306e24ba4481824b123125fe1b7938c8de71934472446d8fc2475a07cc97f13fa275c379846d0dbe26544c080f893fb275c31f86f308da275c36f89952d2225fa379d20f1aea47cc6c389d708da258447286f3127103e64d580f9008a163c4cf46f386e21bca4ebc9d7137527c61b88cd693bb233c41b966a93af275c33d80f90dd2357c00c807b00fa1d6430f862706f6209c2ff820b240d275e07c86e9240a26aa4e9c0790e59259e47f8d5f11dd254632d8680927f192cb7448f3808601146c4446d99c603e48f98d87127e) (ReplayFast.packedGroup 6 0x181c4b493a30ec925a646891e10cce336a4b2cf1127b90586278853911a24ecc461897d23ce1d9c291896519ae05840ad896892fb5bb4303943a92db4f743b3496592ca23449d98cd723ce1d9c3038b4902c22ffc4b4cbfb292a2ff20b0c66902c244ac59a9495166d25964688807271e23443b34949828a53ba48bc4c72d09244e112965881330264059490d8a865a5c33f49078566584a474c3792151235e0db81b314a921fe38484d9243520fe82690450b3a40922f6c5ed0b19112622492d48fdf1c145b147d98a4224fa2f9c8b72396471215bc9a31b7e1f644d882b7148e1bac2f98a630e0a277c3978663097213644fd8a1b08b20f1c6db8b6a8be726c44d18dbf0fb20adc5238da7143617cc25c89fb08b256542dd89df0cc2519a32cc0e505a917ce6df82b713621f6452386eb2df50ade4d887d912fa0adc2f99595149917ce4d1959501de27444f68a090dbe1c0c1e38dcf0e650ade2f989a30b760adc52680ef141227b436f89d10e060f1c45b89ff1b9e21fc513934b0fde149c4a4935f184a0de44b642b78b76268c32c86eb056e279c501870b0e5e12e426c8a21078e11645b542b78c7e268c32c916701de241c29382b7121a27344e486df11ae145c41f88390faa47a48a68da5221a23a4aaa8964856f1c1437587390e5e149c8b385bb0972154c15b837907190ade2b58913056e0f1c4ff8b6b08b227aa15bc969056e281a489c91313fe245a492c1012c0d17ce4d189c122ce1c144c985bb147217cc2f689db124a02e407789db134600dc1ed8a13078e27fc51485271db64fd47a04a3993a228e4a398b63141227fc5134993ab2a5bbc51c497d92fa26c43ec89a31b8227b436f8dd1077e0f1c50484d912be264c5134dd193da1b7c33086ff1b9e1ccc9d785bb1292168443f91d10fde3c646128a27049625b26e7c03d007212e426c8a0908b246a49b084809b83268c33086ff13621bac6e083c7238a233c4418db70b4137066d3898c9b6f16ec4134da789b21c24375872e9327235c91c8f1892bf1c24a42490786fa4d7a3eccdbf136226e43218da710f2210436e87d9130a235c28e89928fb3190c6d3887910821b743ec8993130a235e28b8db68fb3370448386431b4e21c43ec88d719c6257c4be823706da4cbc15893d29b83268c8b389c10c86369c6e088709b870dac1c54dc1a2224832612c03b00720d8c6124dbfa2b626c203ec03d00720da403e4db788b659326dac30920be099a6d3c03b007a1b742c04da5806e00ec9894cb3860250ba00cc0191965303600c8c0c967b006459e4a55803229523b1c0190ec523ee00c88fa8d3f006434f4d9d80325b6a6c4c01923d9361e00c91e29afb0064b194bf780322fda5a3c019168d35d600c96809abf0064aea4d57803259026a4c0192c09350600c96109a630064ae94d178032491a681c0192b9523c600c88f099e30064ab64ce380324b724a6c0191299334600c94a6999f00648ab4cbd8032525a643c019289d17d600c85f488c7006423142c580320b12232c01908c9305600c910e973f00649324b65803249324aec01912b92b8e00c8ae296bb00649164b4f8032471a5a6c01922dd00ce00c8032811700640454b318cd221f2566c9ff1549095612c82551d8d2a7676b8257207d2a06051841c94b31d0cb6e455f89b2157a339c6770ce608322c8d3850b21294e00c84032439292693c81a103323e9a520c53914b10ae616682b8929f013c4a7486b85b221aa51dc04f1c791f3e10a87ce8f030d8c3c0487d8e0221f251ac73d1a9128ce36f9690945f1b7c5984a2b8c8a39ca077c70f01dd286611a8c86940b191c5cf445d8c5a11724fcc57513f10a36108828c93ff198c65e497786c225da08bc6d7022d0026099800893fb03cca6849f581be394a4f9c29916c927be108953a8ee71c3c3b944918e221242246c2e10919278603c969a93af01e498f49c380f24c224ddc07926ed26ce03c9450862701e418946f580f21bd24d5c04b1f91269603c940a933f053c399499b832659724cac0792945261e03c945c930318f4af349798df652224bbc6e5169d0e16370838492e71894b72496f8e7a33424b3c6492b3d258e37c93e0822f1be4ae3401b8032101c1178ae2801303c408b400380121e4c0558003001e006a4b0c109296d255e03c94f292a70254b0c494f81ae3c524a5c6270eb124e680e90d903323d5249ac77d225a0b64a22860d069523ce7e38f53032a406a476c7132cc100d66a7803528ad22b64e3899d130622b421a89af11e623b48148909927226fa476c051126a3d4a456c07511da00941dc89831296267447980b912162424038805300ea262c28c89bf115a258c1b891e711a21dfc86f84730a9206547df913509dd252e0288f4a921301444a548ed930624244ce88ed127314644c548ed933a24e448488f300a223b429a894b127a10d4230866700ae1b844d7930b134e1bfc673896306ea43224a5c9351e8d24e64c188f300ae014449c8535145924e62b78d76926b015c87a842321d5240e02b805308c2240a484c9bf2b4223ca481c709096523fe0a181410e4523de37c947f16bd23ce299805700a223be516898291db015c0288a2e91cb2adc3f096fe91c30c7436848df83862d3218ac0790629224e03c94b490ef096469843b3872a0f841d9482987d2)) (q (ReplayFast.packedGroup 6 0x3bca470c49911c1336e6f88cdb031e3bda6f8cfcf19b63c326edc13d0f15375e1d38cf09ba73c9421190789ba33bac2118f88953b086c10f902e80070fa4001447188e249d454e4dcf9dd63d6c0cd8f589b87183c30b4dc18d8e1afc396477586ca08d43238775069536fe03c85710e2a51924b2c70712c936de11d856f0ca218e22d2c2350b4920b6323882c9b4f1c043b244d38272122c2694da5839207a26cfc0270179366601c94be8fd7162cab5940e802b1e3440d80148f33039c1fe844c887f0fa4b25843e87970f841ca842329c60f2c3f587988d2703b434994de9b27071c14d84010b164604a8394129aab05442734cdf88b6245e36c891699bb367cacc4cdb8322364a65ac08522f130a62a08fe2981f037c0454ac3a00242742a0909a94d7162ca384a4d80a6015419445ff90ca151224bc40f235908a602a822901150d7689d835c87b742bcb5490b686bf430ca38903e86bb4e0c56184970bfe1ba41ae8b8d1af20f6a1aec4b90dd229ac6078d79092e17fc37491330a2252541ed8b8f149a2e4c0b08cd70efe151446787dd02b62dd41ae8af705660d7a607c4970bfe25bc8ad83db02b62dd2535c6e9181e35e424b85ff0dd21d6430f83db14d62e62607c4970bfe1ba4899851122b60f6c65a8b8e95871ba46bc8ac3092e2e3c6078ac302aa125c2ff86e9226614446148cb5939a116c5c44c299586125c5cc86e90eb2187c5354c0f9586125c5c64bada296335a561c6e9226617fc29083da94d70df417e4a4d892e17fc48c83db14ed28d605c87689297508487b4497ac7e1ba424b88268bfb17f41a14497a2ba2464374913312960c4c0be8a4d00620e441159181136644ec3ac86210c3e52543a093832872101c235849726ad2746371857e92971b1c172838924e523b612e88e78af62aa242ec08301120b523efcbed0e9b2f9c21a8bde8d073f5c7f1867d1fd50a265d68ac30512303a2ffc6e9226614841b587590c3e4574a4a8dc327061c2c413838d256a1d3411785ff036623b42734413807a00ec01b8ec487b724641ed88cb225a104ca3188e705b21c2c3a6837b14d64dec65a44139232104c4a58a8c88270f6c46791650dd2209c4a585bb272a45745f443db90ba0f6c623899d0826562463487090d0627445f3468387b6311c42e84132b1231a43849495191219043749463229a45f48ae8c8488275254644896f191e2f9c8b3823528c62c7440282b308250f6ea4a844b10ba1ba41ed9463229a1a0c62686410fbe314c382917d146a31223efd49519ae3132341c85d292a112c1ed86e90d06335c413915d0b7633fc6494683a8c6201c42f94950d061f7c89d8c7c8fbf5254b4e8c5e8d07518c8a686e90c821a0c384917d0fbe2c868ae8c988fbf1ba4a31914d0c821c248be84350cba459c3ef8b1f146b193c3ac4683886a19743209463100a20dc441914d0dd21c2c413917d0b761a0c1598a3522ce0df458c9223116e2c8251ac5bb18ea326445b85e119411f7e3209463100a20dc8dc43dba92a28d466d896f17da2fcc21a87df17c61c141be92b524460f6c5f583c721891f7e8b38b03292a2fb421a936f0fbe487c9948c2917c9336ea4a95890cce335c8dd89af17da31bc37b89d0946b52546268a3517bd2176a4a8919154e2ab442e8a8d146b335c4b7485d9232525455686e922661d648ae863b1552147c2b48aa515422a7cb4e885d19ae28d4559916714d532d689d8aa4984b33fc2dd873297fb3e6c0ca8efe976b022404284e696f723348f04a6986e629a257ac37315e92dae1b68b0086930d244524b63871207b25a2d039210e0c0c7bc480186e22002436c37102b621b20dfc2e503d506f60df81bd168a2954270855d0d3d2d160df81bd14aa1cca53ec21f24a51c3638691608ec710643b14a6382e63fea244c6fd236e20d49c085a109121c7a4ebc37523ca275caaf4a4dad8607aa4ebc17713ad291e36b880d0afe07440f6423f847e451a51ccf7f060640f24b7d15d12dd1d363a6838a94530efcac2496faaaa25bc1ac824b190525be1ac896f08b631924b7ca29144a14441ac912123ca44ac1188155193215a43228b2909ea21744b78c5294530d645594a278e7a580a510c6272241252e374894b22410abe33a82450702082c1ae920701360aba50dc0872641284e53e836516f511b623696fe94130b646cc47318b761cc2503c6610cb64d521cfc401073e0ee2501c0f3176927ee07894d093db00dc0689200926b0d8c49a49eb8a3e4c3a486c0d70e461c7c47f93048c27197421a890c8c1f184c3078d5493cf507ca9049df80aa071c69849db8ade1bac36849d185d21ba42329120939b4b940b049c982c21d943b3885f275512f611184bc93271944abf497d84422d124b6c14f2a45058646881610ecd25a638385e10dd61cb20b0c8d119ae25a40b08667189925a646888c30a2a4e92350c3f72ad1058646891e70d42058446891e119b63c444b646a182c223449d986a10ece199c66f46a191a24ecc46185150d4105860b08d5092cb1794939474d8dd249cc397801b071905864b288d119ae1d34a4a816118bd25960b088d12766479c65a474d91a24ecc4b2851111861a868f387650ece1a84303874d19bd259628888d119ae230c4b491e70eca1d9c35086070e9a259466e496991a21d9c28888d11186) (q (ReplayFast.packedGroup 6 0xe0c78e43579fe60974760410180f203fc185822d0da204041d28f5f0b0a0d5a086c67b021a2c1c648410d80ee3efc0868d40870706547598bab1f79072e7518ec11e1e2eac808410d8e861c145ee85270eda03fc0a7812100f21cb41c1810d1ebe194436881cb13752f7607f8bdc9f7f350403b816f07193bee0bb9134864f0c9c80243558da20d5408641cb861608b40e54d419f7e4fd41be8d410aa63bec03b4ec39d12407a6a0c4b500ee3b0c29385530a963efc7f38d409fdb3af42eb92529a831384271809502da00841c88b651a813f9e7618fbf27ea01dc2a9950506f229227dfcfbf1d853f362a5818c9f7f152c2a9818c9f3f0a8c9554acd95562a7c5668aa29f1303240678ea89ed73cfc0ca8fba9ebf140cafa4efbaa0a29226a4cd4920293b0e1be8077244654145da8f98997f04cc09e8fb097bb12d40a7960709ce01e4203872c963b2f7465f49e7826a05047d846839f963ebc33e8fc080ef01dc25a85530a96061c0c495a927ea1a0a2fac26d2ca90bf6b5192e71d16048203bc7430cf61c148b3835d05fa154c2a8854b09c2138c0c38189287e17d47af89e701ca01cc164838d00ee2c1c3b686eb1d8517d6382872907220e3403b80e50eda007c2fa8efa93cf459ca1f867b1ebe039416a895d04da46546e081ec85fb0bf45da8f6b22a2459c060868386fa362a17ec67b22a22b9c5da9167263a1c146aa84071ed61a0c1c3852f05fa279c396862d0d7a01e4286817d1f022c743a68dcf1d563e241b6830121251a0e8b38d55176a3dac20391510cf62b9c06086829f330df47624f9786ca2faa7b5c70529e200b4083837d1ed51a0e3418f811db619f47e5819b1ead3bee0728ef100ee3bec396807300ae4d5a7c4cf351f6a066c7ee4f819e963f8c0cd8fc09eff0a748ef407781ca01da772cecf1dca19f476e4ec5a70a3b127b5c59106553da67bf8f709ebf3d7c7b58f690cfa49aa50dc4030aa2286c2764f7f9f2a19f47c54f7b98ae310462a89ff18b93de687a90810cfa440a7bad0811ee211e483b4f6b9ebe1a0c0c88f4a9ed349c43414e879d0e3da478081951f393da60c8818f1df13d8606f80769ebf45b47fd4f5d9fce063c7e24f41812a02ca6ebcb3d0a0a375a187c4fd0a450406080830b03d61b44018846a837f0c4c0df830e9baf059c2818dd70da1239e02588e69e0b02247824f3b80ea01c42754f39810601fc2754f05810a13aa339c1c70ce5391e7238f05204e08748354f37845e303a799c14123253c86310863304f501869c481cb00c13216ae88c84992318843198278965f189499548ab8c3e2cba451c6db114622aa138c5cd0b8a32420e4c1c903dd09ae138826a95df19ec5e685cd17952a66577836315313c6e7148dc51bf2280c72a4d919b223d747af82ff1ec13c6678d8f191ef60c0c81d4f1b9e320c0417f8f689ae318fc3208ab09ad735ac6b88d629e3340cc7ba830521113bde027804d00923c82473c04f11cd3aae5c78435170d391e7828ef6965719ec2b885fb165538ee01c803b006e3aaa70ec02b2c3936065bb82731b0238ec72388ed1c3938461fc927c9b1738446c54efbac32390c98a4ec58e22164a6f9c03d01ae3b126c5cd8b1be63bec0d08f969e2b01cc6be4f13831e065c7ef4f058442086410f831f20693bf60248efc801f00f43c487930156003c9654efd811e00dc3c480bb0f260acc0544ef7863e3bca77ac0a100650c7e107831f1c813bce10d822320593b161f492528f370c0476240bb87921e6c05d4ef180aa089c0454d919b220c041818fee9ddb16a46454ee9a53e1b1c9a34edb9e4a3f5c0cd8fae9493292479e9009032a3ee2766c0d3018e3d2a72fc2231cbd358606980d71d813446014802d02d9279e8b091de8baf035c68845d187d2279a2e3c5d70ba2171c6b04c0f80a2303a763c055011538466f98e110332065c7764ebd9d7a43e41f390e49d7b0fc41f190ee9d4f08ac1874ea39d4e3af406980cd1d453af675e80c71e0d3a9e06780d701923a9a00ac3e700293a1e7e88f0f03363e9a6a4cf4b032a3f0206dc05101b6022a688c0c91e9506e67438f64836b06d40dc808a85cf18fc36a8d1085cb0b941738cf11a920e9a756cfe31d5a405272dc39102a2396a2c1c5830ca93b1609e942b06852c76a568b1c9d87195404c4ead831e3f02473c0491de9095e12b88e69d17009c0594e899f9606547ab4e879eb206547754e83809e3c4a739c13b1d11397e1f994c490531e7c414411b827a50b408d4a118916284272ec1512a45396e0db808a9ca70fa4a984e4987d20e544f348e1a96a01e44704e4580f20c2c3684e4384da5862720ce411c86088410990549c873904827821720d5390610a8223043e414271fd057042641b271ec301060a40c2718c6390a0a0432713d41b0765388e0a588fa9aeb088cb364cbb85d235d2520c45b148108feaaa8375047d273622d89cc8b53328c21a8c4e847f193c37782ef2c1a00bca5795f925ee08fa161c713096508fe177823f0dde4814327835d0ade4e7489f87151cb6477465d423f86ee0bbc8e6824525921bbc902874702f20b0c15f823e85871bbc327835d0ade52bcafc960d073a18e433a85a91cb6020416196009433173467f44e589ca2862708cf991f9a065477e4df39be6067c0c9819d1ddd37ce6c58191031e) (ReplayFast.packedGroup 6 0x77e07a8ce3053d03d629a80f52006078c7ed86ed030d03d60f181870a6a160c29a81e30312077c57a88011f7e0ef407a818715762b741b28d5d2b5234dc5fe8371287e0dec7ef40f58a1614243b1841b01ea512c059918108ba2d0a376d5a9031e3eca0efc53503c6077c0c3829f0b0756a42c141df8312061c69881df296a3e921decee90e660e441aac11f0bee2d720f1c1e30a6a0ef414f89b306aa469a1dec1e30a6a2bd414f90bd21f62e944c98355234e3e3c08284771f8a438424583f521d10d5607f97091d75078e3768af506aa14d40aa95cf02ce34c467881ed03c6573c1dd83bd191a2a9c1b28be68ddb2bd455e83550a6a0554400844b216a1f7c5c78c8d154e0b649a086e10dd90d5629a835502c6355c68149939a4a304c1b18bae86ab055457a853519f2573c6988ac10dd607841aa967713252b06ae783bb077a2b045f343bda15a0ef485e847321712b065c7836319192af60aa8af5187630ac9d78c8b158202fc67b8c051ae62af2615caf50a6a055461d88011856565c85c95cf02c642f41dd9009215a0f5423988212162339465883c719e533e661581df1a6130ae6458ac1017e33dc8278c04983317344c34bc78e661cbc375946e96fb0dcc81143558ca20d5256ecc191856145c602488d8e16223253fc3631ebd200653f880106ce495a53fcbc716fa0d9453f480195ba0d8461543bd99ee30144008cf881130ef41dd808929d13efe5368fbf180a0d9455e504f90022e9667b8c0506c62e920d1d54b03453ff613686549e9b088ca0c4f0b9e163d327d2d3f517f91b267e7819d1f491b0636086c906593d1e34882cd1ff93c2e7a385411e153afe0828375234d3aeead4876a9d733ae475d8ebea0830dbc8f84c37810211320d2c53f034927764ee8cd688bb1c1c22e4a9b86e22a6a5c0cc3706e22a5e54b8367170140ee385859296df082c19445af8b5e2dba81cc07928c930d661a8cac9d77167475d4e5f828a397a819c0e71e812e9e36f86dd0dc22e9a503ca070ecd09161228377244d40c637c84c72cbd40be1b188eaa05b0ff41fb83a68903131c36c8480a0570d941b38b789627191cb31476383da516c36787630a192bd629a8ff694d32c4c1b88af506ce29a2589c3711625409e1f194eea0471b549cd4b1386e62c4a504c6f9288e1c8239fc73f1411347e170963f0e16347a804c083010e29860908c1494bb29745304ff79fee440211ec23d00653ffe29a850894bb297480b853b20293ff607380989fef407429e90fe9fe3524460042e580f2118417245af86e216ba77acc610a2631fa728c6290c42394434a4dc38a26116c6e14e1d9a2238740828ef49a6f056c69b4fef880e100c34c46ed846a1bb27f6c14f2d7d3f9e20384030d3939ee5bb83ed07c239ea1c2c36d07093efe5368cf69f3b231caae4f6b8e761bfc95c920c90af144c42b486588be2192587c36d10d516be1b98b0e84c3230413085ae98730dbc4354c3786e230da5b7cc3906da2dba660ccc11c290a5692e82949ec301447b04f63991e10d46294f5f8c7e1bca7aed10121ee14fc80e4f518c7e47aa709ce131ea206740cf8ef89ea33c040d08f9c9c273cf47dc819b1fc10b9617290729be3322c05f8c5899b70e541f083cc97fb336c5fe8df09bef384c6d4cdf7032236a210ec21d0446390418c9026968f2e6c5a34e479ade391c74a4f2fa5323c56b81901c9df743547e381a11ea53bce01396069d1335f41964e47967a0a7a6f9c6d52385000e069800297570f8c5d543a585c20e924e6c5131399336e0aa8cda89a70f94269486d8a2a21b2483c641120d36be31f96b0879301241e44bc3845e2f0a4afc21f1de51fae11687ea8ce713644af4225844a19ca1c9c0c70725362632f9336869f1c4c1a742018ce20802214c66308512eae0698baa92fb03644be4ce78dc2339a6abc0791aad35063898d8899233fe47d681951e45105e20b901895af0a7c74a47538ea61b7c56b4bdd8d6e5af25b1ce191bc606546d8431f863e391a566c0d31e5d215642a857e874b3c5496f427184e20e9246fcfcf1ffe3d8c7f888df1fed286e8de91bf12a10a9e30f8627054d1db655282b316351dae7a89019032a3f12382c36706c22fc232ac22b03e1171e01c925e8b2f510434245958c7a190455441f1837e07c22c1cf5d20310f7680e8fe9031e3f221d2d4cf19290e0e0ba8e8686af11c4a61435583c2165a185c0cd01b23c9203bc0772a15072e06880d320f5043610d82152049040609d81411eed01de03b8d4102ea19ec0808a1b00ee35040a784b51e7205bc27583dd0a724a641ef8ea3021a36346d78e85175639f2086c1011a8201dc0b78f3925325414086876b1491043603b95051a82053c08083dd096a3ce494c867b143605bc07f812109d60ffc20392d907be14e4086841300f216544738d490396279c7f685c71d1104367df876d00ee35040a780ff024201e43a1830b0da24e847af410180ee35040ba80771a82040438280ff25562f7485285272e11040608085751a8201dc07f814f02421c14086856f0d9a01e45b1872c8203350403b816f0e861c147df8bdd0aa2149c086876d01fe053c09080791df6541433d872d0b7604040f686cf05c60d5470e85830caa54442f08d490a4e14e44738ea3159a0d4c193835713ce3dac6f983e90436)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3804a668a3c88bb20a40c1899d08ba18a43108b4a88bb3ecc7408539059e18a42b785710bf619ec22e95ed11b63a8c6cd8ccb10252d2e34a8b39859e2ddc1d48cc3166718c46974af3859e18a42b786210ae21a6c2fd488f8d2a3b9a318c2cf0ade15c467d8630905306040bc85390ade15c42ba899d2792223c9f1838d1122366c414488f8ade15d49e480e51d020b3c3148571015e57b415f8b4f0bf6223c65b8fb31b3e366c70b8ad796ee00f45829252948709c46494813902637fc0d887bb103e1114712481396ee00f40359253102611147064631859e15bc2b88cfc803318c43198019014a037c59980c0933b0b3c314856f0c4215c434d85fb167249a465142cf9c3e0b3a49ec36515e524266e5805700a626444ce890917b1114e5218990859f2b5c1678caf02a224f407584030aba1884b7486c30d7601143968d0f08a52b5e167893d0d861aec6578151008a0b3c6578151127a156c07586c30c421aec3ac872d1a1e2b9a4c9c471157524f649e8993167a1884b748ad693270b3c65786c30d76264c00d872c93270b3c31486210d3605f42ba817f0c6609e42b786cd062607bc6de81730ab236dc4c94b0788e63a3a49ec1bb059d15ce2b98223042e38ba2b9ce55042a38d2188cd83062237ba167c3910ade15d436682cf03da4f243198b072672332a167c2cf195e0084b03839127da0b3c6de893c859f0e4436186bb0e5a32bc2038b071a7e0b3c2b98e46859f1b3418981ed029e0b3a2b9c39127da34fc36186bb0e5a38dc3108759195e15c42ba85731b02137c0a785232e1625345a54d8187221b0c35d872d195e101c5ae8b069a7f0e4436186bb0e5a32bc2038b0709c62d72476cf2104af2ddc2b78e671d4236344768e2a84ab1b342b781ed1b0252d412b82550cfa330209dc13b028236ea5a5ccc910532ddc70b8e851c56371c6fd8e57043620a4a7c42778c66188413b8b77075215bc5a54cc99b4234fc664425796ee15bc6c18e2104ae398a705c07500de1132676cb051c1a0364701410f821e33b458e4dcd9cea2dda269ce0f1b9a134c7054e0196ee00f43c2925316fe38346f295331af537fe6ff82111c0138ce70381431cc137666ec8e32979f3e945e78e0e9b43013c0248da09d032ddc1f483eb1d013ecea6494d49f4b05140a18e049c67383c09c8dcc9c4b38cc1088e249f3712d40564f8fa31226ec19487152d9534061f99582969734045a58aa88c1301d403986089f171c5c81c84a3231135ae2118d6a91931a244644e3f826e05047d34c058e8a45ca31ccc051c7d027e04f86389efb0ca4a58820c95832b047f240a18d121a3c0504f73a17e42ec29d90b69ceb0f841f58e749ed7517ca5b4eff9dfe428a3b5c76b21a119be33785329ecf1c5c1974f5f825e00b4083947c80f7457403d4f478436088c8264f13807200f47c34eff86064132036c06d169a1cca773cd2f1b7a07ea770cf89174a3b02147c669051d2af655e8ede87af1c241eb84b29d7f189c7734ebb8b5632e2755c39507c2493c1e645938e2e164a744c145027a3df25a1c0f114ad180e5a185ab0c0538f671e901307d6402a71ec3ef07d24032708c4df09ba022a6eece3d1ece0bfc7b94ddb8b4e19e26dbceab172536160eb864504cd33ce679925a8e071c0c6c245ff88be17fa6cbcc43086a31ba6b9c22329dd35ae1f19232921b20d44864d67a60e233269bc407043934965ae838a90ab18f442a43d980620f6267cd56f0e65286650c85cd09cb0dac2724cf390be234450a47e1881e2f7a3e3c56b1ed519fe6b58d668b431b5438f446f96ca0e4221cd10719e60cca20fca150fc24ee2173c6f9277508e62b587390c7e1b542e286fb08de0b9c46088bf110620dc41a96570b4219fcb24871f04260f0421c841f028a1e1c41e87c7046e08e40fc48a385b2228a2f5c07926a617ac1c884e316c92a0622c873e862b0e845404225844a0c5267bc6c70e5d33ce09193c699cb17349ca46378836106431b803299630b1c17888b703e616ec15388808e9f468c3a78647155130ae0a78e10858319c416095ea985344bc82048c5918e23146cb4a39884644e24afca39211502ee02480ba8d9318943168694843b1af4362872c8433257c10e9035043241aa0b2c6c902ca401a3f2c08f050a1f92526ca4d1d111646388837d07160cac1138590982700e498c89fc980b085410f90529327264c84d4ba59f12031c78740cb843e032c6ed4b4387f653dc114421d8442087257ac21f0442423256ec1e318aa131c6384ac198523f4255ecec10a823b72553cdb7047637724c9cedd20f63e2c85b89931fc51f9610f87e49297252c80e41f1845a07c22f8c0d1043e1e422f7c5f10bde022a257d2630d221a2c257479184b21e4443b499393fa4ed443b47bf8c4a18b434c46c982ca1b223b5d0cb0a7643523b1c70b20711bb6385872f0d7e0cba2c1c2e10625142ea97802b2a49105e20b81930f7d105e7ef81991dfd05960b2841688bb0b1caba44179e263e6a1dece4304da00a4ac741e3898612ec63041df8d163d1a0b2c193031e3eda056caf5015a03d61ae8df0815b03d48f280f519c614d457a81df21f640640a1816503c605d477080cf03621edc5bf95a91f8a3b8480c90bd1d76065c86983772aea55cc83f90f304b202b20f1d12b031a50fc3b58ebf082d) (ReplayFast.packedGroup 6 0x3ba41c883551979197e34983908caf28bc62944cb98062cec5878ba2888b11141be838c88fb28cc5ef44458a4214742228c81088a147463e84cb088a147428893bf0cae11f48eb88b92222353c66b8371183d195e31f86570dbe475c46088370e6616ec9cf89508caf300c9d79159174616cc59d44cb888a147464144458a4214449c384cb088a2fc432b8c62888b11145f6865718bd111631f865f08b64e44222465f97c2056c7a844cb8a4232b49c3851118ca27144e08ca717e618fc0ad8041173254749d7858327a60dec655817703020ac45948fe51d6a3f4432f8fd90992132c0678d731be501060ad86df05b20d8c3aa80411172186c98d48299dd20e44399811f199d204e28e85368fb733e41c8479197c22fbc25f8be28d271a4c3994771a56e3c523b1c37314691d5ead48bfc8033006460246d180323e2a343c0190d0d1b3600c88c88143006405046cb80323daa04fc019013d1b0e00c9512895f006425746bb8032391234dc0190ec5077e00c81de8d33006481c469780323872346c0192a2909ae00c826a8cff00644704633803238c2318c0191b25026600c80988c53006449246218032258230ec0192825185e00c8a588c2300646bb416b803205aa307c0192b8112b600c84ac8c1300644e145f1803255022d2c019286915ee00c94388aeb006436845738c8e2aca208c41124b515c610994b88adf5b8c483455b968233ac1b98b308ab3189c31786948a5319c4abb44d380324b3ca8a44b78c3a34b222ec15b1661114e1b88373162111165f98417a27a2f7a14ad1df0032037c14a4393a82e2faa0cfc393082e3f3c0cf8f0c8727105c803433f843e470a18fc6bf19ed017e1f4805e86231b3c5a342fd814e2e9209dc137027501260248392859f1d146eb42ad8a26337a13bc52105f90186385806084ab095430b42578072394a12ac6110c1d07ee9118ec483df191c2d2413b842a0cfa021c21b14050066167813b00ea01c402184ef0032188435d8757027600640218908827700646b7813b00322cf4021829e835f03443c8405f81a654845e88444808706ec16785710086015402b860900be34344d3410f8af628da02fc043021e0b3c021860900a601446ef81951b55010e00c8e470086017c0f78551021e0b3c3048e9880bf010c02f810f859e15bc2b889b7134e16fc4d0405f80a2015c16786091b5633644c1404384aa043c0d7805f03f61884314869708062d7436186cd0ae215d40a5804283f70b3c0fd8d2e821f043c0d741fb859e15c42b782711926344c64d41af84ae18a4310869502760b3c0d781fb1a5d095e02f82cf19ea2bca0fdc2cf0ade15c433f8631299a1f6a0d7c0191679017e00c853916ee00f436186290c4215c42ba85610ace0ab46e681fb035e14a43b882572b52017c6ec8dd518f61a5c44892690ae648044298ad709a5095e00c856703f611243148c1518f6202a0d7c0190ace2cf40fd8561055a1b0c31486cb0d9a18840d785370966051ca5a8d1718f607b41158696835f00642b38b3d0ac20ab436186cb0a6e12cc0c381af031907ee5bb813b160e0b3c599413b9d2a00661678019027607ec038807509dd07ee00c81ef9b960b3c304805700aa014c2b88e8f1bc234145088e7c8277006402b8053059e1b0c365813b096e3cec229413b859e0064304805700a601d42b7854b0a9a39446e5813b13221a3473b94cd148904ee6e582cf0c12015c029856f0ae2285c51f8a511a261a3200cc0191d39043e167856f0ae231ec2fd401983de0064087817d02fe346c7908e3704ad043e0f78019021e06040bb8e3711da4fb466589b3057e4a145cf410f83de346c5b680191c6e09dc71b85750ae20e3444885731a3636f45b682ad1cf63324167862902f2043c09d93f503f6202cb0c802729e22f3c9348bd5063e343200cc1ef059e18a43668621003205f468d83131b7a0e1c188869503f63a82188c6cd059e1b0c2b785710bf6236c19540198c421aec3ac8c0d03de006422e818102ee0c449f68ccb13660b2c15f80c1173d0c4600c81ef181a11740c0831111d911761888d1b16da1172087c6cb0d9a043a09dce631c2a39547148dc51bf22c1409d821b18250c4616786290d9a15bc2b88cf50bf6335473c867b2bda236c1fd8ccb199207b44008e07160a0c4222ec2cf0c52188444742779c9a095a0f7c1ef02fa0e4212ac62129a507be12a82cf0c5218841c881ef1fde54a20f7c6330c4205fc13c82cf0ade15c42fd82770d9a15bc2ba831303dd0c7e5828b1d16ee00f41d4856f0ae20c8478d94ef1c9e312c5e542558c52188412a862100320b3c314856f0ae217ec34d8adf080a30da12ac6971671006600c82551c6e155c2ad85390ae215d45e7838d112215cc70b82ad1b9a332456b42558032156c1c840198c520064167856f0c4215c412a8cf50d2a3a84a668a4284ab00642ac8390803306ec414845d02ee006412a43119d0238cc409401980322fd212ac45d181a05dc41485210a720b3c2b78af304aa35ec7038de51656380c2f88e0484ab2f3c319862104f233b474081b10f6e2dfc188825514de3904700804d1afe38b443b8de884ab2f3c31086290d3218cc13c8ced1d020b3c5bb83a90ade15c42ba86bb296a07bc18f8cc1133a380433f81fb04aa0d8c471499d9d020b3c2b78dd91982)) (q (ReplayFast.packedGroup 6 0x15945f1823f18aa31ac17b93928acb138463a822518e60ab41b78d191a122a8a271d6a3171513861128c73055a1246290823986fa56e2112c4e118ea08e4248871106fa00fc69182e12b52089211cc4e317c6138463a8b8b0aca31bc11c8c7122ce16cc58c42398aca31bc621865d0c7e138c5f18b8b06c6138463a898f131a08e4b578c6d0e1a2c622b2c4e12dde31d2271c4e1236231d2270c4e318de18fc15681bb0aca13845f186f322b22c622b2c2ad037615949c38be28acb138c637865b06e207bc1b18aa3171626ec0f291a118d601e4156899127a60ac416595c518e21c2c4ae872e89c7310c33382ad09c22f8c1b881ef157e2a8a270c2ad03764e1a156cc6909c20d7415684b515ba5bbc6cb96c8855b13841ae8c69055a31bc8148531096a2b7487f42ad98d231d4270835d18e2353c46684e318d656841568c6689c731d42b28be306e213841ae8c7118d21734271456598ea13841ae8c7118d2353c46688350df226446c38c67055a31ac56e9482855b20d441286f90dde193c1568c5489c7114c62a44e189c22e2c63984e318ea156c5f19555154644acadd8b188ab70dc42abc3630c2a24d445c88cb2249138e2708b8b18e631a4b778c6f09c62f8c2d99545163223048b3883718e2310c6d785bb0b8a505c636452f8a2a246a271c24b0a5e591a270c4e118ea138c9a589b32bfe1242271c4e118ea22f46388c6915ba31cc6348c550a321b54b7e8c4289c331cc63484e116324e2c465877d09c631c462a85190dbe2adc6b4935b18de31ac2f68aa289c731a42708b192716232c3be837318aa1b5428c8d6908a64d6c63585bb0b1a2a8a270cc6900f24d445f1837105c2160c1bd81112b5231545b791892892146463686f718e22b7481191e1132a18ec4668bc518d5137e22d85fe813f4bf404f44db86ba31ca229c6f92766111e9e6922484870b1c511837b2866082c12143558b8a27fa1a6c85f0efe212c88a8545031e47f219ec4dd09be3492120c0790e124d1c39684df14a908f6120823c82a7059492893d305a20f7419e854d250a345c095815302ee2ff219ec16527a60f7428e82cd24a20cf43a485110aca1f841a694750bce2c4c27083550d590f7626b84db16b90d5640e835485533afc154416582ca5bbca85819f8a9611120b2c33d07ba11142a581652a023ce47974165867a0f7422284470a963c1479c874902ca114c12784e317fa067c0a595a92bfe0c8419295ab09d6060c1c8840704da17d437a85a51b52237a271d43f017a3bcc0c1445385aa0e420b2c37b269e067c0b293e32b52060a223c54b071a4f4c4d985832bfe05dc7bf8bfc87bb147419e83dd09c6153422384e124a2144432b8155071a31ec1c88375220a0b342ab862b08a6156a32bd251250a2ff4ad48391030637dc0ef462b8d261ab22abc7490ae61ab432b8c6489c70f7428e85370ac913869e989e116b90a9e1638a2306f6082c15343dd867a494479c854b07ba540422e43dda4a2152c27183dd029657fc275802709c23f9a271d5a90722477c5fe44e1859a58640c1446f871a34a41c8445d8ee20f7219fc6df23ad0cf6228844509c2138c315854b2a1613642ab85390a2214749c3833d18ca144429c8451088a152c2ab84d909c2138ca85862b0a3a4e1c19e845d18460cfc237878088bb1444228844509c2138c2a5950b0c5614749c385390aae136419e8ca70c7e14742a5950b0a220cfc414845d00822c0222ec63f06da21ac5cc433f8e16138c27084d90a9601e417093d3253e3d840bb8756867b1c6422e865b203a43dc85080d7028206c43dc87f9067a0d043708223067d11762d7869f19de3024674845d167d1a7e5f68c6f0dbe1c04591939311964744896877d221a28142378ad08c570b1491e45ef90921c0a02fc08f00bd114622885e50e6611442f285ef0aae1cca2f7c4e109c61a7a265c6bf0655114622884e309c22d741c84451adde0d343998c7b25990d362a684450a3a14842888451069a315c1aa87e10a6d0d56288838d18760dac429434da4a20d54447938718762e9c5898be111b6132c1a6828888a31534222851d0a421444409871705561f8443e807905c20e349e99639187649441b582d323be2d742c189bb13660f7c0bb818112263a8c19784a70be23bdc31585ef162623b4228923111c5114615b845119c22bc461e8365145d1146228815b2212379c6f68deb15d229cc0fa918691db2c4c63f9023190521f629084450a9a204c288851d05561f8443e8c3b1039238e22d93030dbe3fc240ec45b0cae4c0c5f7881d164a288c31d80411729207622d930306de238c4bf881d10d5238e8848a8690fb147461d85110d26494435647e1a2420dd43178cbb1d7e476437a82d30bdd0aae9288355111e4e1c61d8b130556195c1c6836b08a201048848a7688a32fac3f091e108a2445a229c45b0f024c0c2298b2517de19a40ad910910fa2b223c0c57317e601045cc46578ae62a2c32b46ad8d5a1e044148371204520a65e08b0f16b11e065848b7d18451ab660f8d4b177a30e45aa42ab96362f9458986df154a08dc1b68a05127a1e0445c86ad1782444415545ef8c9217bc34a435590520d5466848e18c8631e246dd02b15220d8c53d48c98c1e0b02447c87f0a6d183e30792632451214e5f0910915411a4e3238aa486ab) (q (ReplayFast.packedGroup 6 0x125c0be87a50b0e1e4c3d685f88f4b4a141bf955b0a65161e0248fd709623fec24b817b1d9e02442c345f980923f5c2fb84b11ff6112476d80dd1f5e067483a906d026e420c07b8129090e546a24bc4b11ff611240248edb1f5e3f5c0ce907520da03dc7b884971d9e50fc83882a3060218e4a1744979ee212c47fd844900923ebc7eb906d01ee41c418081b3285e3dc42588ffb0892012476d8faf1fae067483a906d20e227ec3d1879501ba01441078639153a088c02e808b0546421412794e10bc607c2024d08309623fec0b88ecf20e211247d7816f1ee204cc01c88130bf241e424b8f7500920384792808f018e41b44fd87a30f2a1f640549085049e1fac238404989623fec0d9881d20fa204c0b784971eea0ffc3d28487036e05c476784491f5e3dc409985f920f241ec1f1954f1e4a374c024820f1d8e18e224bc81d20fa12c47fd81b7036605c476784491f5e05bc7b88133092e17e483c81190f461e5440b882920f6072c1f1953d284a069c7929077041e0144a8b482989623fec2fb881d2a1241f240ec4b11ff611247d7816f1ee204cc4099081092e17e483c847502321e743d49410892f12c424b8ffa8bf312c47fd8813092e17e2409c4b114c517e62588ffb0bf242042588ffb2a9e3c940b78f71102611d483e849b0f49204e2588ffb08923ebc09986728f4b12c47fd85f71cba3dd22d5c14f2b5203f4a5a918b09321a622d3c5a728390f661fd8ebb0b560f62343c0c729dd125e2248faf01ee03c43438fd6889311247b8906d20e2204c7eb89fd0f4a1ff424b481382e23b3c2248f712a9e3c94838953d0f261fe48368497827a0c041c584970671200e13988ab165e2a9a224d06d1c9603f40a4838b2926462c0bd867f06423b3c83e90530c7201341bd81b7089203047924449828a031c3f0907b100611248414803828a00dca7782f329691f8606380371d6e54f219ac7b9066a22c23ecc2231d0517de0dd85f68d0f05bc7b84673a80254f22fcc1711d9d17de2588ffa8b0f072c055455fa81e00c4abd44b389364b02258c1ab0721125e190863888a315341fe956888930fac1f2907720f20e6c9fe44298e664414645423384660acc6c442ab89b21ccc2f285f709660aaa20eccad193e314459386ff13510aae15584b10fb23202155c7d90bf210742fb81b50b0e17942dd84d90556318c6208c5d08a2103c37f84490ace022c2188429077e0f5e09583d6855717e420e85f7036a161c2f284d908b60aac2588c9f0dfe125c2b3851124aa0dcc1b88b2722562fc224bc5f9083a17dc0da8496896317e420e85f7036a13642af42ab8bf210742fb81b50bca51cc26c8c510a2e114415584b08b0f10742fb85f928e613643ec8cad036a157e228865f0acd12c626c85f70bf217942af856111e212c2259c67324c213da24bc4d90cbd10762f2887f28e613640588025003e161c481841d138e12cc2a68687127e08c44df873b1316260c4d389a1132e145c92d86670ad6190c24b44b389b2240ca3989c700a61c2402b84b30d9e115c2f281bb0ace14444c189a7132e1bfc92a836b24891e060298e868ee311d4267475786c60d94533472f9e6a4014386c1911fb91ab63ed85668d3f136403b46578b8a16f4619462b9fea3c7c0ca8faa8c4f235c39645c992621a321e0c3c10b924f422ffc5ff14260d9c1b18a928bff308456a8361177d17b603c8cbb224116961c6839106d629922c3c05321c51596215882b10e913d6ad48582897f01e441393af123e27842fb8b5d1cb50d661b088ea869b08941ac85211be2147c62b8c610dfa078c288915d18b6520c1a688b286b308942908df103c619ec28f835918fe3bb442b8c4e86b3089437e84590a4237c40f184b50a3e144417b835909c64524459828b18921bf427188b308b21bbc32796a7122e216c434883909ea1514419818f09d10d666418359091a0df48ae8e8d1d222f945c6922304e2228a17bc4e5044a0d7417b852114da12ec28f875f096a14b487f42f79aa217b417b95f717250bde9648d510bda324c2b489af09ca08942d284bf06ba1164380875f0e76161c5368f9b035617fc17b93070a2615922ffc869119a15149d9851306e215922c3d2c91aa2324c2b496931af24b9c31386bf155a44845f688a30e7e0b6411a83610b7e200c1a590bb19360dac2c385ae8bdb139411285a5097e0d7496487011a9e233441a9483230a268413887150bda5a4c30f896a8bdb12fc380883529061d7c5368f9b03565744aa845a5844a0d7427292c91aa2328c64a95f70b4a28945f745a588b21c045ca873f119a0dc48de44e586ba31842d285ed0bea173462c85212d2606ecafb92e70c4e2e24550912117c2139468c45f598b2577c62f45a5844a0d742fa8c610a721d7c62f84b5205216922facc6109861c048fc839711a2316cad092c918ae14441a645ed9be214849648c5a8b4b14c4940456597da26bc6c38c7c89c712ec289834c89b74ecc8fb88cc85ef317c5408c92855b05544e64225844a31cc15684e305ee136c63842f785ee2f8c1128c73055a17b458c85650b4917b617b8be309c231d41128c7318aa457463582d90e820dec1b88d532b5a31bc4648aa285ef0bdc8958b1885ef0bcc1128c73055a0bdc2d2d5df18dd136e11284da85ef2e2c2708c75044a31cc1ae8c710df2) (ReplayFast.packedGroup 6 0x21a2023c0570376011a155c63d15c90a1e432854280431b7c28c9030803b014c00e805100ae06ec78a401d803a06ec02b401f8a9244dc9c5401d80ae0aac0aa80230862008400f805100a615442a68525008e21240b692f3003a0a1c47942ab80a21e02154d14b0ec1009601289c6850f265c28b898a834301bc03a844e803b28044f28a31003a24ba09dc37d2acd043e296910080e704dc25840579c16008e0118057135d01c60be858280af0094028805300ae22b40388f15185e3a1a038c02500ae01c4456805102760154029817302fa05fc7098f81070e18e46e78049197e01cc028813b019a01544e7891108760a1477e8eca80e702e421a891c80e322b4028805300e205cc1bd8e1280e301440298f1514923a1c1bb87fe80af06ec0878982808f01c403780210a425a8c9738a60804b283c02980731f31008e01281a10046011c4f4837310d22442023c71122a9008e0d080250cf6015c028805302763ee486590c707c6008c1438f848047008c17980252196015c86383e300a204ec06680531f72068433d80090f46207c2204023804a432c02b90c707c6014409d80cd00aa41740298fb9034219ec023802300e60aa47c28039026611046b5882f042608445bf8049208654f40f4826d1db10aa601290cb00ae431c1f180510276014c7dc81a10cf60a1e0668441105e2dfc0cd953d1fc205d476c41a1804a015c028805302760a1c0d097071f790a1e8658423218d07ae3218280804b00941be89e900a204ec02a80b9021e24cc1c386710551043e028805725a604ec0298d49032a108c7de4025855607ac4c1864b26fe45744808075004a0ee401080710242014409d805700aa011c029810f019a108c6e88fbd20c24374822813301e20fa4108878b08ee11e48738db321d5043e40b802500ea0ee448090df208e015c87280510276015403980750c0243e443e810e83d70aac028813b06d601cc03a898323ce233c4658883076e1cdc41481eb1496205c300884514b507ae3be916506d601cc03a81eb050e205c30042878efa199c39d80510276015c02a8ebd0b6a268c51b85692346190c25e82c121ca418c2129119050e248caed838110d50b06028813b00ae01540238053019a108c2108fbd20c2446409b82870b6d07ae36a88830e76014409d805700aa01cc03a85990c022114425887d21ca108416081eb0e9d0b06028813b058202e449041eb80ae01540118073162607ac554963704a620fa43ec4230b3a418a425c84b27a121162df88451097108c87c4829855626da39bc0510276015c39b43b780a204ec32483b7144602e449743b78c9251d4028813b076e288c05c8922876f1924155805102760edc51180b912510ede1db88291087014405c813a90530dac3248667144623740f7837512090ede1b591e7119a20d41db85bb10851cde84d842321310ede16086ff00a204ec2f985a1097202e402a805310962452155c05700a223bc1559495137d0aae02b882106d621f4465877d0ebe20a415585370556015c410836b10fa232c3be802500ea14741db858f0e6e4bfc8758a0b13aa28da39bc02500ea0edc02b882106d621f44668847119e220c02a887f0b7608944d3898313161cdc239870290ff08944d388b7130520a63af882925fe009403a83b70b1e268243ed20d23ce2762435cf9711e921a602a805111391ffe010801f0ffd111e6a786f9088d214e21295ee90973d9c424c7170d9e3652414c5111159207611182dc902f015c02a866d2b25204e32e96708fd711843a2870913b51ec60c493a903191b2e24c86ca8f573c5419089388d031be4a3f872a8cff01e46788574869708d41b288c5069519ae37394608acb199c05c85648ae302e4335932f0ae20a42122ca23219e498c12246778cee0dfc56c45f9864a19fcad445f7819e032476a943f1e61161e0a080d514f90f4e10f82230d010e9622b93908667172468f424785c607b2103d5ed10163a940db8c3a825b1c5c90a820b220e19d4103824707a635046be812d06650e7e2c5839f0d750c2e713811885fb05dc7a9413b9e56014c77c813b06160bf42c38eea85fb014c77c82fd02f605d41d28f0e85fb3aa401b813b00ae3d0c01285f905fa1eac1f383e11eae3cfca07946d1e3a15dc2fb47ab861601540298f23042a3be409b830d29dd17e6185813b00a63be409b816f1e0203dc09487b10ffa45d42fc430b8f560c2c77547ab85e646522fcc19d00920e1c79e43a5831e3c02185c3011e690c0e38c83408277014c77c80571e86122c7a784871e7617e409d82f300a6015401287190e160cbc8ca86bf1dd61cb418183a51e3a503c79f413b8bf2014c77c80571e86122c7a784871e963cec02b8f4307c6014c02a83291df23c8c10a8137061a1c64385813b065e1fec17088d5061648021d2cf4b00a601541948ef900ae3d0c7918215026e0c3401e83a502761feca9c830b929e0c2c1c38f0e874b00f402b8f431e960f8c0298ef900aa0cbc7918215026e007c012830d1e6a0bfc78e9197074a3b34185826d1d5117e60298ef900ae3d0c2458f4f1eaa01bc43145f780aa3c8c10880531df204dc2fb8eeb232a0bcca6581da8bef0c0c2c3c7ab1a4112c610a8a56892f0fbc0a287868893224c0c140498bee12c47fd84491f5e01247eb8edb033a037483a908324ba)))) (q (q (ReplayFast.packedGroup 6 0x317c11e8c5f00f6192c037837306e22c5c1228be080df01ec1ae8c6118be527c5c4806f18ba047c5f081b518b616fc07d8cff162e2a841bd8200836b01ecace8c5e81f7317c03d949f1712047c5f082d900de3174330835d18c21bec36d856b130a26242df81b50ffe1ecc9e892bb135a07dc07d839902b2056c00b41b58bea01ea08fc07b18be527c5c4823f06ea55548908c5b15420724894407b80f6547408f4153908a2f8203dc1eb18c2318c0da8c6506d601bc62e8c41078201ec58b82e7119a20d4467888310561f743328c5f023e26144c480b9040608940a98431250a4ca47aa852518ad054e36a86fb0a72054c024869d0b76282438f92a1028a12ac06280d901823d2a0a9c38707ba054c2b34203817219941e388b7085a10bc2dd84310c364ccc34e407b80de31740f58c610df6317c08f807b18ca0dfca39929318aa31042938663078e32c44428c5680f7318c0f58c610daa01bc62e86fb18be19841bd912b17c20dc43f38e6f00f507ae41f811f18c601bc62e856b18be080c632897122ce1fbc62d8b1718ae07ac6204203823e317c0de8c6300de31741b891e1119644b49288b17271a12fc5c4411f823e0cf45f08c6318be080c5c4855b0479080e62f84bf023f3164631811f036a31941018be10ab621b4421420380de31746318c61023e06d4632920d11961df436a86fb0406315c14f82b5223d080e36a8461108a44c49ad8347171106d6b778c5e823f31646308c5f18aa08f436a806f18ba1bec33087ff293248342df8c571196316c3be811f17c25554550935b0a220e0208fc6d50ab61f9c5c491a1154101ee4648aa080df317c037826b18ca047c2f38b8900f631641218b17040606d4928424384c2318437c84870db619b42cc824318b60b8c2dd8c4106e619a405c9393119e45944159395154257b42188769085a182c755857c85c7098463086f905c5090e1308c610df20eda03dc26118c209ac63286f9023e2e241218b1700f6316c1dbc5df05c70d3c62042438486192c631855b055e2f8203dc26b18ca0984630853917124e2c467916500f60dcc33485390df2318c673864320462f8415cc51107020a7a03dc11f0bce2e2432596cf0b7617a49ca8aa1059a0e4403d81b3076d09ae08f87130cda26144c4947318b224ac20496d117c247bc58b8c4118b606b462b411f823e08f6b778c64823f1394631811f18a9074eaaa91cf17c240bc58b411f971231041308c610db619b433391c5119e232c8b2877d22622a84166880b19a616ec62d95d714120bfc8d1406f98be01bca4f8c6280df074c0378be1047a31943088c57101221b41b28c590b062a8408f82b8847b01bc5f0807903a61c4c4b38c5b28e60b8462c87490c2e05ac22b8c57053e056ca3496f280df074c389826118c201bc4958c6480df1c4c03c82e302d6315c304845700de1be49a2918d02aa0dac3b288cb23a2226c27d41d398aa5bbc632826118c2074c3a286fd0cda36fc3f1846908ce2f841b88765119644b43be8775154226ec166823d15b6113c13541d39882315c2078c5504c2318437e86d50e725bbc632853716be074c3338e9b119e232c8e894a902aa056c5f09345218208c43a5883c84c31bcc63290a906d62594631882107ea163c62d85e510922f844258b890c862624a2295af04c22c5c4fb8aa090971c1c2f289d290931bcc4748c64908b555455048439712184462b46f38de620fe19e8be08de72594631866d0bca202c550836510420fd42c78c5b0c861bcc7888b168d674e44359883e874b2f841d28be117120d7463082d90dde568462b92052592317c2888d4f11964744896883f86e24cd21d2d5a10c9e0cc4288874118ae139438b83a526e520a64eb823e903f18f42e682e1130e353a1afc24f05e60d840eb835e902f148451245eda256092603c8747224247941ba85ed13c209242698f8e8fff227c9e6920c8fc70dd42f685832b5252c2101c66d0bd2080c99f47818db61be43f1474f894e14d219ec33d111a4e1c0a4888706ea55540db912b07162174778433da70e22341ba82e906b6382419e85b50e651cde0a585968cff45742fd401d803a19fa096c01d0259189e00e86268bdb00742f644bf803a12fa0a9c01d02a50cf600e833c84830074120423d803a08f21eec01d07b9059600e81648d2f007470845eb803a17aa172c01d05c902b600e80ac8c03007434b4311803a0c42167c01d059d06d600e81b48b6f007472d41bd803a06f22dac01d11ad165e00e8a528037007400d4045803a011229dc01d14a90ae600e82b88a5b00746c344bd803a25ca258c01d17ed119600e8cba88c700746af444f803a355a212c01d1a61108600e8d168773007468143b7803a53fa13ec01d04f90e0600e8ce2858b00744a642c1803a333a152c01d190d068600e9144811700742314075803a0b12037c01d08c9015e00e8b6480ab00744ae4053803a2b8a028c01d16b900ce00e8032808f007404540258a7a14ec78340238c8208ca00ec04700de008c03a801d0582297a00ec02300de015c0dd802500aa014402981a110d20a946c58975057e05541b888f910e6231c469801c83430dec037401d804a369c00e4023804619ec0d043778cb6165a03ad12b00df260c421890a803b007403789151086272a037c02300de01d422782c186f6) (ReplayFast.packedGroup 6 0x165411985cd128a2542123d5550ed908ce2ca86f916a22aa41b993930566233c50d91650b8a091c38a8232848f2b3c5dc8ce51a7509166a7938b22560d745aa424396160dc47ce423d8b7e17146184207956e146445d4201985232720fbc6b72a8d079eae481e6815f00ac01380af054907be371928d08f5079eaaa807a823f4dac03b407b83ce01ec08f92e70a3e320a0f5c65d10a9047e03b811f00f6079c1ae8caa823f01ec0f3811f0ca6074c8a48c52835b54b40c4407ba5ce01dc48c8d09023e06b428f8df1069a01ec5f2914917bd01ee387867b03d645841be915d1636488c1b6827100f507ae8a4915d0e1e19ec8b08b1518920df41b685cd244601ea0d6c51f123234246f8811f18fe0d344d889b517de4a2c8ae8b25189e06b464a41e786ba079c5f781e703d6342463f8df106e2056c4e6807683d7194c08f81e70a3e27ac35e86e90dde074c33d8b95192a18f432d873b17de0bdc1b887670b52233c46589dd106e44b42dd82710d0a0ac40f586f118164a420f5c231046e09d459283192ac9079e03b81e70ca65a4c1b481eb13d61bbc5f48b9105b2047c329969313d61bbc36986bd0a3e1be438c8371190a31243408271239e2c7c4d68c0b0ac907ae03b811f0b9a194c22381d283cf01dc0f581e7023e194cb4981d306d25c3c08f8c792592144466e8c4483d72e340f3c65303ce2dd422d81d30a264e420f3c45b0db21be408f865b0e76194cb4981d306d25be46e18513119a1ac4983411f8ca6047c0e9c35d2d2637c20e4d17b122609ea0dac1490c02112208fc11f0a7235440da862f040d06d6166933902fe0e420b2c74106621a642c185112d29055e38b8698823f047c9778c7c823f0d7465180772aaa047c5f686d90a26116c329815b26d6216c43088c7091a19dc1be922326f21cf49c0937b16d1047e03b95550a26116c653939117d903eeb59856680ef01bc33d80fb162e310405c811f18c601dc62c844b086a3d2ca1f91df25fa451c83d82b3154101de00b8c6500ee03bc270411f802e319403b84e1188201bc1be87490cf61dccb5a8c5908960a7c291843521e901de037807718b2121c07d8b17188219ec05c84350896054a03bc01718ca047c631806f090e01dc0ab81bb02b305942b34157988203ec58b80b9002e3194037811f18c618fc24387430cf65acc9428f551b5a149c2aa8c5705022f8498e8379264a134c52441539e964f0443792ab1d59047e00b848718ca0df400b835d18ca488c630806f18ba171403b867b18823decad98c59089610d456e90f081f7005c9c28c64802f005c58b80fb18c2047c9a88be106f601bc1b8872b119e220c2c1815303e6082cb2b8c5c82a7348c19487172b51047e00b8b17023e44ac5f0411f971203ec63086f9002e2c5c037865b068a339c1b88c631a322a8411d8653272e0e9462d40fb86ba318c07d811f05722f840a9855b1711054e1ae8c6301f6047c4d982b917c20a7c288806f0c7e005c58b865b0ebe0dc40f787671542233c15f81e7089e459462d83b90dba55641dc806f24b214340e881670afe16042de83a918ba0b9429a411f86ba318c00b8b1700de196c08f935117c20dc40f782bd1541047e5c4806f06ba318c31f8017162e196c19e837b17c2339c1b886ff0e02055c62e812d044903ee037835d18c618fc00b8b170cb603ec5c48605118222e441b91112dfe089419e837b025a2f8462e86ff19cd03ee07d835d18c601bc9b28c5508da005c58b935117c20d74631806f0d4e1b7462d81e715420dc41a540fb86ba318c07d8c5d0dfe054c37086dd1712047c62d415398c65c4c037411f86ba318c00b8b1700de196c9a881e717c22a841b881ee81f731641ae8c6300de03ec2dd85e118b64bfc46088371b5e310207dc017282e2c5a00bc0fb0b76054c63080172b2a316a00bc06f023e318c31f80171712243c5f095b11089005e00b815318c21c1c07d85bb13a5054e037811f18c603ec2dd827f0b9a316c0a9858d154220b41248be082a701bc08f8c630c7e196c5c483730f02243c0a9411f81f601bc1ae8c610b9a316c41483a481f703ec170811f17c20dbc037867b137607440ac8c6306ba318439588cf119a20dc4838aa12342316cada8a4682b301bc32d81ef1542468462d95d710e244443b3411f81f609fc12440fb86e62e2403780fb17c2047c630835d14fe318a08fc06f17120dcc07d8be1023e2a8400b867b0df21cac36d896311d6074c46782ff18c645941d28c5b2b6a15fa0abc06f112e225449a911118c61cac1ae8c60823f15bca3140fb80de555455086410566256c50d81f30df2221c630401780de317437f801718c618fc07d8be1023e555455082b306e6286a08fc0fb17c2005c631811f1712055c1b3884482af005c631811f17121b8462e806f0c7e1bfc32d837325c1047e62e806f0b8a318407d8be104fe091c489888681f701bc00b8c630c7e317432d836f121e07bc5c48aa101f616ec2de965281f701bc00b8c6318ba1bfc1b793bb119e459432d81ef154218fc4878b89234226ecaec8c5a802f317437f806f0cb61cec33d898513120d7463085c506e64e4c3d993d1119e233446581f7106e44b44838aa12aaa2f8411b8017171246841708c5b2b6a306200bc6db05b24a4424488a72702055c0ac8399002d01ee33f90da80df)) (q (ReplayFast.packedGroup 6 0xa120ead0050072050c929908f200a050c0d883351ce501968028249090e127c25384a9217642cc0a1804f07ca08fc7c18039211e094476b825b0b0e075483890bf051201942554289a11e3e0c01c804f21764014b628bc71be211142a6867b030642dc94d8f350846110c89c8285851240fa12dd0bb07ca013c80281430a72499c12d9005217614f485f9267211e3e0c0a18049002a087c4f6845101c21e8cb6293ff1fb9096e8478f83007242ec4ac80ed21865b9c111878727621f44b6296a923aa15dc33d85dc84a308fc24f90bb094e42cc80284a90492094429e93f5217e3cd40bc870c84a3423c7c1803921760f9402790050286121c2c381d520e242fc12896c5178e423c8028df1088a153433d90b70b064fd41de8f35147240fa128d17101e605e47ee4249819e0324b828ed6847f128c73581e982ae52d20ccc14701fa39ac10a82230436416c861903f12ae188205dc3ef049202169fe90b6802b3cd41869005211e01247348e6b1cca029c0cc90ab03220c9c8608fdd020a53c485d82b520b61f941278471064a0054859953f094e021405d808707a902ee01883a30d3207a200ac7e504b609441428037043e050406a83e5047e0f243e480bb232e130c00a96b1084e214a15ad00503320c848554297852e2244489802d1376581a152c139091642bc86183e7006e012c152907105720ecc25288111032206c66d85990b3a172c82d82b500d50ae602590c3215e122c09c84b907ce0ae440d884d2dce134215cc2a520e20f9c01b8cdb0b3216742df85c320b64ec415ad437018e3cd2152c3e7006e034411087850ef64ec43c7881b076616fc66d40db83660b0204dc4450ac100360889021211e0be47da804b007240140a08e691cca065c19390ab218234a40708049216e035410f8d21090e3e7c82d809b04fe25f48618d39080e08b41a087cf01b61fdc00693f71dad026e04d943f017a3f348a84289a11e39ac10a821f0446416c83886312185071696090b281ef04dc025821b007607442a9816f02f63f7476b80f7050e01cc3c2905b16fe07141ab428781a6031c85b8283aad23cd2140cf37064d09d61fc855309363552135c1731fb9099e2118263aa9e3cd2130c26f0b0a0e22124c3e507d642cc1cd90ae848f035c1f1960b27ea108c79a4245959a4ffa0f6d6c303d908fe02783e50b0d08ce07e940680a708ac0294231880615746aa41ff8aaa55a20f7c4e70e1213ba0eac8510ee1074e20089bb073e08b42c5870b2a550716113805282bf04cc01c804b07ca342a0aec4af089504567598ea9032a3b02089c22d034102ae1b6840f02b60a0435786a30d521ac430c404180ee02ac0208b99022a05742bc81150dca079c65692870226045628b811482bb02ac5cc815d046620e20aec6e503ce32b4321815d0b0208cc438415d88b61b9424183050462079c65686430eaa22e48f4845b09e504560f38cac815701045cc86e50aee15a439e823f0512116c4e289c115662fcc32281d705b20d8411a81ef03aa48442b682670442057c0e980ab022a1e4c18489770f9a1fcc3f6815d22ca453435a858128c60eac3bb81c5050607fa0eac36105b2075c322845b0dca1f4c3ea880d0fe21cfc460858106120c1c23c871b267a0754655415f846a0d8416c81d70c8a116c37287890f26057c12282670fa61fc439f83070e36171a0ffc59b03fd09160e980aa82bf08d41b082d903ae191437289771b6a057c05541ef88b6174c1f983ed0b82173c65581ef1942329c28b89651959074e1b08091082a074a11fcb9918ca2acc4b78cad0a2e4cf445c8233a3d2044e92d8c5280833194020863d17321b94089887111724e5455981e72d8e32b2089c1130463103c6294113a3d231940898bf32c8a314a089c4f1004632b48f49116808301dc0208ca702262e6465685171b462afc5594113abbe329a020c11306d2010465541d586ba32b2020c35d1732323c2898cad0c86368c0208ab32aaa2fca089cc8f0a2627044e2845b17321b940898cad0c865244b79924916ce486450e88bf03aa0eb443388250a8611fc06b81152465044e28989c1138a116c37281e7156619140eb939503de21c443c887b075a0eac8f4877f10821f5cb4e84f308fe186c20a8115022615142a180d7088248cc418882f0eee2dfc16d81c52a42084c13141d388b608d416c897706a22014403916510be449c23c84f8804b00947a2853f1e11008e03b835d0046205c536402383a625bc4eb823f004608c489581d3046625ba118c53906d21b6437c865b0e76116c28996f91b860a1c26f8447072e233c46688cb0d620b5c33e87dd23a24c1c979936b13362bea011c96f03a6196c0118761119647441188513056a4daa118c35d18fd008e1ae89d712de074c37b8231090a44ac122955523562d544678ad306e6008a118c23f2256144c4b786a90d56196c1ae955523ca44842ca815504622734513840f06e62cda0e9c37503a6481435f8d51277a0d6a03ec45b240a1b4c29c86f9098e290422f8411050e137c41c88a901ae050403e847b244a0fa4111840c83a7074c29c807712de1cec1ae8ca30df21b642638c7d08b6370c520851319e6137c22f828705ae050441c88a901ae01f423d847f244a0fa408882f904460c4c4aa923283a728840e94233aaaa46ac4eb8247047e) (q (ReplayFast.packedGroup 6 0x3ed40d08fdd005e03740cd8f34805f01140d08fdd005e0054860855302f625b476b90af0122034c1f49521044a2dfc00a817b1dae00dc0a6800f1f6a012c092819d0f0a42ac1078387008e01242038af4808b00540be80d521760fbc76b80d3217e10c47b981a11fba547c3c99241001e3ed485d8139002a06ec62c8d4308e60114857405b9efe0a8c02d8048805f00540b790c11fba00bc857806b21760fac0078fb50272121c00a80930a72153c85f8473099e03544278ed716fe038a049cfdd00d600bc00a817d020e024a035c02f215e01ac1fc90b3072a101c8618403216e13741ef801502de3f74243800f1f6a05ec76b80912a421e4c0cd880f102a3cd41e683b11a264f041638fe680d700540b78fdd005e42bc01e8487001e3ed4025817b1dae43042a980cb050e423c07b951f026e40fc3c9878900a6087c024402f802a01ac0178553218100be735801500d60ffc0be90bf02de05347f681ef226a43040bd84952c4e00bc1ce96070a1a01e435d872d003609cc4c9406b80d643020d0c16f002906660b78fdc820f00540078fb502aa066c0ce8f35215605f406e925d0f4a3dca035c00f1f6a00540b78fdd00d614e408383fd0227066c1414107802a05f47b9406b802a05bc7ee80d51dae00dc0078fb5217604e4243804b0336067479a90ab020e01ac2aa80e3216e4f047bf879301a60a8c024805b0f1101ae00a810701ba05f492e8037001e3ed409c804b1a860e1c41187a5039608fc035410787be0fbc0ff90b681c702442aa9521216d036e0b88fdc81ab05ec00a40cb87d60f8485d849b216502ee07080ba817f4b048574083801e0c9a00ac00f1f6a401400a80ba808b42ec0078fb5090e122c0e24015802a42ec0078fb5200a012c0bb90bf0a7a05d476b8037032e0c9c85580e11a5242dc02483ef00890056802800f1f6a02ec04190af07fe430400a854b029e39ac0ba88590f6202fc34d84ea817f430407f800f093a14943049709064d020e802800f1f6a041c86080150aa242dc2a583e9007a401429c800f1f6a012c0c48197064e42ac6948049008b161c8474015801e3ed480280cb211e401402290b7002a3164536814f001e3ed409a804b017e07bc393808307fe0fe486190af2166088c01e8247064e4a640c440bf808a42dc00a8c5914da053c0078fb5200a04d402580bf09ce25b41fc8407215e42cc861872d007a088c03c82470f6102fe8028045216e035c00a8c5914da053c860800f1f6a04d4025849b09ba063c8598fdd07c605d476b87b1006e01e453e872d050241c2022c01518b229b405f814f2182003c7da9005026a39ac20184e703de125484780e3029e0bcc03c86bb008a012454e80d50bf900560a7900501b642fc29f90b7080607bc27781131dae06243d880e100f2011400a4113801e3ed4802810782ea02ea071d60701fe02ea06dd005001e3ed4065c1770177063c7ee4093a17e42ec857847318b102161249004801f003c860405b8426416a007c05b001e154c24f94f1005a041c2c8853480b3095c72e90ae801f016c735800f00b23b5c06380d301a23cd485b90710aaa057202cc00f010a0164859408580b605249fa953f1e6a00bc066808480b30164857805b211e044c0bf817b1fba3e0c85d90bf028a53ea02cc05b211e044c007817f02f63f747c180f3217642fc23a805920e24f543d38823018a05247358093216e3dcc06683af1e6a430c2008f36812715540ef91d480b33e0c02c806301963cd40499518801f42ec02d800f1dae05ec02d817f217e3e0c23a81131fba3e0c079908f028a02ec859804f07ca1e2c10f821b047e41c481f90af1ffa15dc18540bb82263f74079805b01c6423c0a2814927ea02ec186878b041e088c5a690c2801f423c85d814502263f7402d8149001e42cc253953f2b5200bc7c193fd216e0914044d2c12d89003e0898fdd006e423c85d814500b605240848e6b009e0f9406d8a3b24021e1c3c987a30fa2530c127800f025e3e0cb6293d529f2593c85f903f05e6153c9f2808929660da4861857720b616742ec412f83d256a2007d08f217605141f28037009e036c90087a302263f7402d814927fe3e0cad4817d090e003a06dc1131fba0244847805b0292087c1118199047e41c48618065058242da007d0bb07ca013c0538037211e051451d84ab001e4ec43c98f73215e5b9ca6180eb01b6068411684708227423c02d81491c1254140b78487094e42ec7448f83216600e402783e502e23b5caa781731e6a42fc0638475025e03ac0ea85c71292003cb739021022642ba0eac20f0446011c20290c2825f42ec85b8f7304ce39c2032d0af2d8a392202dd00500b604bc85d853d217e14e403281d509fa1ae41be853083ab0194ad490051fba0644b508f34825f54140978d592d4104bea82872e80b709448598065200a09248478141025e42ec05d825b2582142c9fa95a9215e5b1485b8ed703aa016c001425b84a242cc09790bb017640140328249061a56a40ea412f84a242cc032814b2a2200bc0974251a00a39ac0278251029654147ee825b1f0600e48478191032653c40848f35215600b40138107064a15d44fa80490b0e1e0c1f39021134a430a12dc0652b51094603295a921760f94802804f049207567c18039200a42ec0a181d52d8a494c11fd08f0436) (ReplayFast.packedGroup 6 0xb3402b83df003602fc03a80d501063e148498ed91e7a00e409e8301018e53bc10d82232086436c18c85e3122503565b08d5d1792356c2d98c2c817f435406980be80eb052496781052a9e05c400d8c3502e605c40828e0900ea071c688961508c2112c283950501061daa03ac173053e0b14212850301a9006e1ef817302de003c19586cf05d6006c6f8807501a60a7c61a82c501ab12f4225808312f61daa069cf910602427a066c36d06c62dca03ac075017f020c05dcb6b170901d61868f852126417476c8f3d007204f410a868680d705240b7858302e2553c9678e0902aa003c03f808902460e1c54580bf06560bac00d958f00ea29a40488f8500d641748218ed92bd2070c3cb4075801e06ec4008387035601d406580cd017601ac54c8a9b25f2236a066d58107a216e2065d5e906e21c145c18b7925f22e5205fc00f00fe022407481bb029205bc2c18801151605c4aa7815502460e1c0d582b11de252cc1ef8091058e082c05f95e917020dc43208beb0dfe0ddc21a8a7906ce2ffa05fc801151602ec0358b8115360dc431f8beb0dfe0ddc21a8a8e81772a0c53a920d06e2068a048ce3b061a29a47c2909300d6410caf48f3d027a086c53380b529dd02260a480e9070e0bbc8f2912b2b860ba470492cf0656089c778950d0bce0832041c37106e62c0a03fc3870112020c8ae81bb03ce49dc1ae80f500fe05cc28f85330121024e7c290932086010c7f040919fd23e4c8508043209501fe0f3808322ba1d6c899875d1aa218ec369800f00ca07cc113950d041601fc046cab317320d845f9407fa4ee0ac404684c100fd02362fd808d04e21be47ca90a312a23bfc7a38899278a046a046cc9b011a3e5488192c51dfe11d45d4408d979a08f41b08ae08113052407e817d2bee0482041cea70105021614c8e1281074574ae481be80ff19540df806b1729006e18f86bf0d8e006c396406b9bba2d12032c6b70995016e35b86bf2a1a0caa029c29923bd00be2038228802b00bc042800f805e003c7da80151e6a031c0cd80db1dad0056aa790c127ea00bc00a8e6b1dae062c06980d10a9e42dc0ae9070805f00bc022805b1ee6499c0298f35001e3ed40cd826a80b7014c007832700b642cc1fb80450a72249a02dc053008a14e401790bb001e3ed400a8f8301e204cc02583e52182016c3c5808301d608fc857802f2176003c7da848b07ca00547c180f1026604fc18585d51d4a430a02dc431005e42ec00a8f832d8a11d423b83fd0f3242fc22683db01d64574187818280a7011429c802f2176014c1ef83ef2ad242da029c045005e014c859805b216e499c01790bb001e3ed424580152a324fd40468ed700ca003c7da80151f0603c4099803900d5016e01790bb001e3ed429c801527ea55a476b83fd080a5b141524053808a00bc0078fb500a6401405d926680a7011429c93f52a9e3b5c7ee86a1216e0fd4017800f1f6a00547c181332d8a0912022c02f217601fc85983e5002a3e0c022800f1f6a04cc01c805b200a063c7ee8327032e42ac694804900a62d0a02dc07f216600bc85d80151f06011402d8475217e5b140078fb52182153c1b4823f02bd01fe0178015008a016c1fa96c480b7003c7da80151f0603c409981190f3a1ea46904045805e42ec0078fb5002a3e0c07881330096121c24590b3008a04643d1805b29ba02fa02dc00f1f6a00547c180f10266011408c87a7104600bc85d848b2166121c735806909aa1c6484796e7043e08541fd907120b645dc1ec860305261b32022c02f2176003c7da848b2166121c00a8088805f00340229005049214e40078fb5002a3e0c099803900960c9c0c781971fba42ac694804900a6494c0229005001e3ed40c78fdd005e42dc86083e307d242cc25990ae80a7087c847404583760036006800f1f6a00547c180f102660114029805b295605c479a86731dad016e0298045001e016a029c00f1f6a3f74029818f20090166a1f818280a73f74022800f1f6a066c9e08f34808b003402290b7001e3ed400a8f8301e204cc025805900fe3f740cd819d1e6a42ac1c382a30092423c31c80d90f16046408d83df00a61e8a03fc05902e23b5c0078fb5002a3e0c0788133001a19cc1314059801a011485b800f064e003c7da80151f06401406b827f01e204cc02581190f461e7c0cb87e90f6e42ac0d8829d0546012482d82132dc210ec15d400d808a003c7da8059200a0c9c0c781971fba4304855809122a2126c859800d001e3ed4802818f1fba016e9558326801b01fc80290b7001e3ed400a8f83026600e402d894f0f461ebc00680088123003c7da9005064e063c94c8fdc80b3054402290b7002a3e0c02c90bf08f242bc1ff90c10122034c06c80cd1dae41c479a8075287d024600a8f8300b242fc23c90af07fe35542438045216e003c7da80f1026600e413a90b307c601ae11f8a5680b3011485b800f1f6a00547c181330072012c0b9817f1fba3b5c0ce80d3218242ac13a83872166012484783e3043e480402c87af090e3482029c2f3001e3ed400a8f83026600e4025908f2042014c02480d9043e4804a9c83f1215e157c8614045880601147ee800f02263ed2022d5a7005f03840414015802a066400a802f216e03ac0078fb502aa066c0ce90c11e6a42ac2aa817d24ba1e92017c015001e))))) (q (q (q (ReplayFast.packedGroup 6 0x1167e3901b11e6065c69490d4803b053c168859700be011401884b500a2101c00786c9027612d46f88f5d029e127424a853312f61d14aad8167003a58a202fc045029e014420382d10b2e0b4c47d8031096a017c3a0864b0b561a54b80866f17ba481202fc14f00a200c402284b5080e0ffc168859705a623ec16681810a4611843a28177029e156436480a50122143c24e801d024218a401686f52b1e36e2022c00f07ba56a402281770a962ff2022c3dd2b520b440a7859705a623ec028840707fe0f7c00795df016658a45248079198a0bcc00782cd05a63d0475181550ac6239c3648539058e19ec1be85370e8a5a2c2818091058a01940e083231b7e017c5f589a3008a3b0c06e881d0c56085c0fe92530f9604d407c8b7f2a7a3ac206ec41d06ca2aaa022cea30089017e29c80dd056e3b0c75188e700be088c8cb8f33026e3ae47d18fa117563bba06ecea3008a3b0c2df85cb1572017c16e92d280bf18ac2ce90971da2425402f8f288167053c02882d3080e0ffc16680dd016600a4013812100f2331459689ba81bb003c0c440db888a159a06ac1e722ba01dc0358b750e322e4c5c885cd14ee035457b89070566226444a8049106a444442e918516b656341128b99161a43e40778db681ab0dec02d404180823262069c0d901a23b72012c0251e15033611a836502b6458c297835110be1a9c4618a048197056c9dc9163117247a429740bf9392232c896816110be1aca05dc6d5121a2332058ca15237e58b204cc371180d025e1b18014812700c41c881bd0b6a1ccc7f38391124e1a72048c467074d00c6018837d215102260788cb2810b0dac02d407f83a6160a03ac54d02b901b636b8a1e80b7016c1c5406580f20b3a02ec69700d9015639e8dc2807f060c187818c80630b44169805b0062036c34b86bf0e6614ec1eb8bc3114100c6032805b0e160b4416980550062209c35f832f007e267c14b88fb2a8500fe00782cd058e1c2c02d82d300ba01540328031104e1afc19782d106d600fc1ae807508de01fc3d8830f0f5501fe16982cd1e8101d603282c7001e060ca1f8e868063015400782d3059a0b1c168805b06d6019401f833d06ba14ec0a78d9d0e1602c4018832f05d601fc366853500e901fe12680970142060a03ac5230a020c42018c5e501620c6c65c857b006200b40e6846b09fe1b3202ac00f05a60b3416382d100b60dac032803f015a1cccb7d86ed2aae14ec52794e102ee14d45fe403f80ba565c19e835d00aa1ab428e865f0e661bb4aab81590b7607cc01f8d2b0e6a46ec46788830b462fac5758bd7184a358a032c33d0e1602c416882c7059a0b4c00785c900ca0154356851d0e661a2429d868f013206d2032c05b06420b4c166805d296a565c93b833d058e0d7400780650fb614d44a588012006257c81e9059211617dc10882dc80cb1c2c05885c905a60b3400795012bfe3a2c224405dab2e1c2c058807904820cca02dc00f071900fe6b680411a99006e5cb8bf111d62c9a007c01b0e8606cc388950b00ca01d4346810902ae01d4a5a81b3003600fc03a8743070e1c44032800f0d1a5ad49c296ef0c3e016c0dd8522801f006c1c380650e8606cc38880750d1a5ad49c296ef007e187c02d800f0376017203ac01b070e250c0fd4065870e006c9c296ef007e187c02d87110366488c00781bb00f207dc03282272a1a07247af817b02fe5ad402ec29f0896034c6db90f480b7079c02d8758803701d400d894301d206cc023838700ba0ca40fb800f037606ac042817102e644cc03f82bf05320814a598a8b10023bec04485ff1576145428995492bd102260b182c50c6e119c4bd902d2df61dac06583711522146454d407f80360e1c0fb894301d206cc023807500fe02140b9913302e20f7c02e8329001e52ac04494b301222a2a044c387001e006c4a1805d01d206cc023807500fe02140b980bf03ee44cc0b88329037602240e38319122609bc2f19141076a0b1414f408983ee44cc02e9615053e059c0448593207612d46f88c3515ba020c868408986521c54104832d149a1094367897b079e0b0c29a4085865203a47098299018101fe03a81b3070e006c4a183290d8207dc0b7812102060214a2f4075870e006c1948583231226ec0b78715010a244a035c52d00450176177912b1ef9006e00d8583037626cca49861102fa01fc14f85332201006e02e801b001e01fc0448387151601ac1b88b750e0a2a32035d4b51fc2424c7c2809301e60c04a1794b3042a417202ec1bb00fe0e1c02e89b30b06524c0be8611053e3a5c368910080bb0b3415f80750036003c03f8089070e0ac402e80bb0a220224a5a806a81772fcc5cc80bb21260c04a5a8f848177033405d405d849e017407080bb0b5e033461f863f0c0a230441b8813180101d600d81bb001e01fc044838701ba200412782bf059a01d406a80e18106017684990d51fc205f40bf8f851db227f418096f70f461e5402e40dd81d206ec03c89b31376524c6f8822b01b71a5cb7d4075837601fc044801b02920e1c15f82c9059a01d45b08c2d01aa0db403c89b305c239bc8c594931be20cac36596fa80eb14440dd808900d656a4a5a8611053d01ae15f8387031609b40418092803706ec0a4800f00fe02241c3816f259e0414aa7817102e6160c186806b057e) (ReplayFast.packedGroup 6 0x1e4c1ef87f9060613b20ccc27308e22ab2034c06906021e6c2668e728047053c2cb401b8046006a01fc023007d065e0118c348317008c4004187804635c20b5c02314f1059e011961e82cb008c14f4163804626f20b0c02315fd057e0118ca882bb008c6464159804632b20abc023176105260118a88827f008c62841398046329209ac023164d047e0118c808233008c5cb411780462fc2089c023193d042e01189b8820f008c55840fb8046325a07cc0230de903de8cd818280f7160c03d86712dde18bc29a80f7059a56a4455943f02ea2ff207bc17b001e2b6a03dc1e50b0630ec0a695ed00f6202a07ac00f0f6103ce2b085970ac503be33c861d10b903ae011852281d303642a4404f809e012c24940e79e4e3c5c17f8f2c80670e8401940e38bde0bc2040c43513b900d6b7f88d10e02138a011c0230069010684e909f08ea3dda011c52100464af429096a3008206ec17b84d70f62038c04080e50b6d038e29081e701d23052011c52125ce038c01180ef0aaa57dcaef80e7206606b40c6802701d5039eaef852101de15540c3818901ce5acc13b40ef8a4257dc0f381bb0ac21ec481980e7030e03a60a7827681c7146c6a881e706ba146cafb81bb116a038c292816301d6063460a903301d103aeb14960701f503a679c80da81c744cc963875c8133463c292809900e103862dd85c507262c0a06ed5f117d50356292846109ee118c5cd81ce816f0b8438a837b2bc502c61368658815706ec04d40998d9e0bac08584b080fb0f841ca87c280f71014075804680e31c5c0b5406b829e015a032c7f7068500f6136822b03be1962005c00b280500d603580dd00ca2dd4032807d006a0104038803d0a222fb403b865b01a900f603280dd00f601f4964803d17d9019603880410df203d4032803480fb3544288867b01ea010401a807100fa01da01ac0b7006a40a462b4035816e315c06e807b016e00d407080e90a3e568406e807b01ea01040388099016202ac55a409981322aa2070d5a101ba01ec604803d80e2010437c91f9119e45945f4807119ca2a3201ad5a101ba01ec05b8b7501ba01c402080f506e203842ca8b910cb64ecc4678837072e045c6838035099a0f4c21e803d12822522070c0dd172502de06e80b700f603840718b9301d30104038911b1559038e038804101ea037405b807b01c20dc422980e3276623443bf85bb06d21d7c3258d512052457428885430a8a10c40d5869501f214cc336904b159e2ee40eb8d3a81c716ec03880410df216fc07190292b1645745a88aa906b22eda071c0410cc201c407195a11776090c56840e38b7e19842cc94bd04862aa2070c071008203d405b836901c2020c22980e317d616fc0748c1d2b4208f2074d02922ba306a071c04101ea01c41b480b701c2020c9d988cd08a616ec38a80e30c9640a48fb96cf1821038e05b8bec81c3010403886d901c62faca0b80e10b76144447b8d5117f5038e03880410df248344668835244a01b42dd958b183a568461840e1808201c436c86f9282e16ec91288f711661dfc2a18bfb08620a9a05bc04100e20da406e80f5088e0e5c03d80b72b422f94552911b171902de06e807b00e201041ae8aa90df247e446787dd0b7602dc1b8911b173a2bbc9b7941715f502de05b8bf901064dbc58140dd81ea010403880dd01c2207c071871701d2315c1b486d917ca31e432789f110760592074c07706d20152071c2f70081038606e949f00e2010407a86f917da0384032c06500ed0386a4f8c7c81bb147cafb4099980e0264b1140558a261b6437c805508b60b5c22f8313107258f206ac3690db61be439d845b2df2359c35786b104a902ae11a85cd05b20d8467280f3145621ec0aa81110fae062c0538d84808325bc02080ab091a079c8ae8b9101c62fa2055cb21008325bc0208bf300e202acad98be52dde22240778bed17be2fac11285cd13fd02ae03881e700ee2a343228be706fa5bbc9118bed17d61d344bc404181ba02ac2bb8c8301aa329ca4f804081ab079c06e80ab1566320c06a8071191e1b5c0ad80f3173201dc2c1845b0a260da408891fa81ab037405595df01c102aeb77849103ce4b4494580d5155a31f46268b230c8a02aa06ac07700e20da41ae8df103ce15dc2e6863d0472144424680d506be184c54f40dd81ba0df485340dda0520374070c1e700e206ecb518ab3194e28645cc40dda052079c03880dd01c203a2079c2d919ca08d41b08d3281d31b5c5598ca7173217340eb8c531ec607aa070c6110449037628f95f72052079c0388ab3194e323c5cc8ce528aa0a2a05bc5bb0cae0e4a038c35d00e22e5407080dd06ba079c557407180e20d7407b8c7e80e303849bf861f06ba527c651807101e603dc0748c8b1dea45740f3815b023e217c468834d0e2e12341c689bb06f602dc655836b140d01c61ae81e701c200540388b9506c22aba038c07101e5040e2c18b9481e70d7407980e081d3079c070852106ba03a207cd2770721038603580e081ef01ac1ae8bef0a3e0d74079c1e701d32abc392801481c7037455440e186ba2fba06ec3610029029609980a480a305bc02840b383da1082052c04b00723452048c1951e39019622d851308be22a441c86d906d22904912805508fe088c16c82df285d017e11d82790c46200a028c1770159)) (q (ReplayFast.packedGroup 6 0x346a6180a91fb2023c6948f2a816308ac05840ab81563c3a052ccd72766328a030c435027d012680090171cbe407a017c201026900365d78ba10a32055a002c0a5005e06ec002817f176a09f410e8fff02ca043a002c1bb001a003c02480a50e3200bc0a682311aaa0f7c20383ff1e26001484d90a31fb23b4c110867d035d001602480d3043e0184180813d06861fdc3fd879f24020014a68406180923d6c7b481af1d5d00be0dd84b5037600bc704870b01c20cba017c37b036e054401794ab00c202960dd84b480c305342c18e0902e606ec0a88171036e003c41380930dd62b9c5da8d5500c2086447d83df07fe38ec02488e703323de477286831ed2034409980a5034e1e2423c87932a7a039a070c4b501c2355209dc465224504b633a932282470dd402d411780f200c47f3839102a207bc31340f58e7619ac5bd40e1863e101c6e040dbadda01da06acb8f00ee2adc5c9403f9296035429c8111007d035652e8179202e2b040c893f51e9d02ae7a785411e95027e10a82dc802f190c36e85ed137607442c181110e16024c00b85192876492445f88b90b7620948888733097211fc22b86ab08b61a643a291f90c861b7460e837126d1026e170870b09ea0cba03dc07b137502660f98a28810703540558bf3022e02645f6809317de1b5437c808317d62f7c33380db2936177c3218be88107027c04d822508c21c5c0558bf3022e02645f6809317de1b5437c866117be2d7c04188cf119a16ec441883511ee24b429280dd86d201da041c09b044a03540558bf3022e02645f6809317de1b5437c809f0e8a2d7c20f949b11a2182c32387b5151a0b3404184310ec62c0c1bd860e810714440558bf3013e118404c8bed0a521efc58180830a1a482405c856502aa06945f3409b81aa02ac5f9811701322fb40498bef0daa1be404d85bb01ba2fac330920d2936233c31d860b10562f7c1e3946b085e10c4b8c80b91605037604d85bb01562fcc04c8bed01262fbc37c80e0813702ac5f980d5022e02645f6809317de1b5437c812317d603d42ef8be90c86026a06ac0ab17e6045c04c8bed01262fbc39c80d5044a03740918beb01ea177c5f4856900ee1c5437c8459230a34e426d88a905ae0dac1b9883308722c0a091c0ab17e617cc5ef40f581562fcc37c809917da038606d8bde81bb2f7c2dd80ab17e60354112809917da024c5f786f901b62fac2df8be90c9203744408b0281bb4714467888310561f741b9820281b71c54a0b96cd2a86061458140d581322fb408b809317de02ac5f980d5035606ec5f392f900ed035604c8bed022e027c3088b7506ce30ec546409f97ca01dc22d81170a2e02645f680ab17e64c0c0498bee8137526c3338bde813301dc08b86df01562fcc04c822517be4714465877d23ae1c0432d863f293623945f384590cf6027c35e80db17d6026c06a40db8d8a1af411280ab17e6471446688470e0617cc25c87310f21027e5ef811701562fcc04c822516e22f943a2809f0d3636fc06e8bee813f045c36f80ab17e602641128bdf238a232c3be91d70a22233441a88cf10561c0432d863f29362dc45f288e517ce116433d873916ea026c5f791852c1257c42dd80e105ea2faca0b809f0172229428692ab1b5902660558bf3022e196c06d85110a32145c5f38be524122f7c0bd88cf11a220ac3da809881b72f7c08b86df015604b45f940c38dbe1464b8940abadde036c5f380ab17de030c1128bed1112542c5ef8beb0a4e0d545f240db8186089408b8bdf00ee331c06d40ab8156036eb778bec8187030c09d8bec8187030c5f280db022d030e08b96df17da030caa6851109ee2f9c03b86df01ea2fbc1b496fd17bd03d6b6f8bed0157045c0558be501b718fc23e8076815719ec06d8be70d3e149c05540db97be19ec29c84350896459c58180b91e96054c9559362813701dc06d8bf30136136407a409b81b62fcc33d81230376026c29280f597be03d4112412397e618fc5f28517082d036e33d91670d3e2f7c581865d01725c345f2927b086206ec06d40f58dbe197431f87390e024714091949b119e23344658beb22ca1df4383896923ae2fa428885690376229407a89d30bd616ec4c08a8c81eb06ec5f48b7522620bd417d8a8d13a240dc1c885bb0e6609b407a4123878e4a54b7f40d597da14645f3851717ca514c5f78bf304ca353c5f488cd108e20d438a968f2c1246144b581270446187c6598946813f02e428c8be7037609fc24385110e8a1894205862d0aca10bc04f8431077e0f1c5f580d502462b2c5f741238e8a1c1c2b185c90a0a3a1a06ac6b712d616c45f7872901b502662058525231e02640aa80d51606020c05c842f03520efc0918bdc81ab0dec06a417ba716335c8e28b0306d60354112412d8cba18fc8eb88c1117220dc888938b19ae47149068b0306d608940968bea8187030c316876f0cf6514a061c67b0c5a030c5818bdf13c605ea061cbdf083609fc061867b08961f7c0bd80b90a563d220bdc2250fbe1064205817b1606459c5f786a52b7e2faa0bdc44b0fbe106c13f80c301723d2a0a6c1bb029a016a0b7c197191d05361be814c819b1454066414d82de05f40bd95a9001e0534a7281a1002a067402441a18a1212d469b8d54833b14c44d590a11fd23f24771821f026e034412c88771116) (q (ReplayFast.packedGroup 6 0x8541bd822320d238e4000822b01be0b54abe86890959007600780411c7e0004015927705e60ce43fe8b2d00521954004804b06f6000c115819500620b5405e801d004e3b8408a8f4f0d2200dc24b8d488063003c06280df01da0b74743803b1a9100ae004804b06f6000c00780411c7e00041158015005632d442e82d5181e03140768089032a04547438d49037200dc01881b1007714fc17e40319c7e1ee43dd8d752a723b0c2c58f3e80571924013c00900960dec001800f008238fc00a8089004e3b8401582dd032a04540dc8037003a53bc7a780ab07e655bc761402b85a60dec000822b06fa003c179958f1b4a52cc96f83751ece117474381b90a6a344400e81770ace1a2c00c402785a60302004c37b0006003c0208e3f23be003c76080371c32000402080151dc23c3c0478009202a009c1118215203e3fe40e394b3122646041918ebb053601fc2cc89690aee4044969900f072a0f2c03e843f0ba204fc627825f062d009e0078ec1006e3b8400490151e1e023c0258001004e407c01583e307d24044807839b281d00ae01b8634804f003c80a8ec11e1e3b8401b80411aea1e4ca9e4009809600041158041002a003c076956f05aa407c11180891eca007480b92a907e6465a003c3df07de0fc41f480471f863b0c7dd814f0b1607c2001c007287e0004058800300820054004802702f202540ba9571001e175ca3a8913008a06e46a48c910a7e0c0404f4027801e3a1a004cb2d0052390a001c00f1f4e001ca1f8383000202c40208015001e000a003c0e5001e0a747a08e8680073d947fe80f11966088c10a901f1ff2177c48940018082003c003802700060024031806700023b040728f410085009e007800700820024031806700023b044dd81751e0652d474340019fe6086c00a82ff0002386a004c9bb0082003c0038ff30436005417f803b00060df41bd8375011a002412e8ec11e060c34787802729de02d40b087571605009e09e8e3f296a3d92004c375002a0dec7f9821b05fe0dac0a48a6714ea08dc0138ff900124f2c14685bb0f821bfc8f087f7119a0ce419d8835028a1682013c66903e616943ee88748013407c7f9821b002a0bfc7fc802727960a343e0859d0fee404419c833b1c7e08cc95440078082016410d801505fe0504001837d001e0dec1ba89bb067202343fb879f0062018c06b80cf0192001c0158e87022a3be40ba8009037100ae69492851d59001e0a0821b05fe0ce43fa878d06d60ac4190800704a600ac0e189ef03fa0a3c8cf920c806301040a0821b002a0bfc19c87f70f821fd43c687fb06f600ec1b5800f05ba0004024832100ea0c3490083df010e254c7ea81c303b607f42bb85990b822834117926f00624f9a043cea91dc63b2c0c881c303b63ad40fe95050b824f441f28ede80eb0c7406f8d291e06367c22481831dc6363c0a385f0809301d46948f03009101d60078e87022a02540bc80450a7e55c46a440018f822dfc17f825d000202a202cc075002a26ec007805900820c840869025009a02cc78e8d291e06021c0c140b38322412c7e995052092029ca5a8f6c814f050404ec0390602046ca7784c505b9024618084750235021e0a380f680b3032402c8f031e3901d67d48195031e3c746948fd280b33fcc0678ec880933acc0c78eb4800f050401d82ff06721fdc3e081d92796001ca7780c9019e00ae7918f031d95000e1278041002a003c0018d29005601647d38ff3026e00ec17f821b06721fdc3cf87c103ba4f2c2bb8ff9009227ec0dc40499a52003c787830d0092031c0ba8ec080930b34020800f29de0f7c02b814f202e01241f28b57202101660018d29059a093c0208015001e050402c80ff137605d409096071f1205dc043807503621edc3dc8b7f0ff2024417f94e681233c74a818ec880eb14e422a8a5c80b300ac0018d29049e010400a800f0282016417f821b06721fdc3e081d9002250bc0dc405981223ea2015c0031a520c341278041002a003c4dd8321296a0434013814100563c747b680c900720c0408d94ef05ba0f7c262805702964122015c2ff06721fdc3cf87c1014d009e7f98ff91eca364425b93ca800726ec16682cb057e093c0208015001e02cc743943f017a00ac013809d04f619441dd841300b20484b038189010e04c4222845500ea3e9c7f98ec1201e405c80a8e3d0096086c00183691ac2465a03ac77900ea0bfc10d833905ba1fdc55e8d45158102cea5a83210086050447e810d06721fdc3cf87c1014e3db44fe8fd2814f07649e5801129a23dba021cf651fa2010c7f940759f52063c7e9404180ea3b4c007900101a242847818f2b03223f64a82909d001e400403a8ed3002a34a404a8f2b02f2032484f853d02ea3ddc0208e73060a390c81b40759cb2003c800837d014e02cc29c80d12142034c561909d0a7a427c03a8f2b032230bc7ec40d3aa0a060c18e8e59028e03f485088930be102ce00780b301a33ec48008353031e34a47ec40b3802a003c80080cf01a606c43db8b7f01a2097481b824f014e39641ba832501ce0384059818b268e37c2059ce5901fa051c18e800f014e04040c480f70892111405985f125990406694953d1e5503862c1818b2b1e03840c140e7829617e42c1818b2b1e03dc070c18d0a3a3442069ce59028604044f385f92139) (ReplayFast.packedGroup 6 0xabc53886470496479446c8b528027006445c9111271648348f380131935006600881392aaa146436f943b26b6181cb7691e502d22b42009c2af166900460008c88801f000c1c8400d86fa016a005c7011501002654b836306ca2a12003c37b057e017c0b8838e80034f4c000951c8007016c000cf7f0002000c190822b008200541be800f061a001c1bd800900161cdc0a58375063a17e4189800d020a5414a809407145a1264361801105960b34137805700ba101c07c958503c219e407784bd0c010046020801502d60c047c9400d8002003c1de818280170104007800d00060c8400a830d000e002480e80030082003c1908ff9042a00540088fd100160c04b7b401180060c9418e83750082003c00083211ff2085480b830d06fa004c00c84fd02f200447708177203e4aa47b283f30b8d006680b8015203602b404884a3025e3d92009c0030082003c1908ff9042a405c00a801320360244005c00b1ec9004e29c8375000200540078179033e05dc16680e0801b003c00a804100060004190830d000e00241be81410192004c01c81110602003404e8e5f042a3f548339069020a0dd418e8325003205b48d380110142067a00cc4fd0a06063436185891ff900466888531134a128c2ba400d8192010400080030642419410a90ff002a0c040888039028208ac1be800f0b0650bca7782dd067200441ef8539007e1fd43a7843101da1e34873804703fa07e409586650786167c5d9800d0551004e0038041001e00540018321061a002400c80131f1a002c87f4019801e01040018321000e088c10a8fd51ede419c83495a9028e129c160817502ee41848318ecb14ba2eaa009c0070322032418680131eb63e4c020814100020df42c18019036214e429e8c2f1f2100663dc87bb0ff253741a095871f0e1c647ca8a6b059a1ef2009c007032201040a0800f002a000c0008321061a0024115814700263fa40ba81771dc63fdc07987e108520b0487b40138006002e0a38109025d00263a387451c3238e40a080c9032208546fe8e9f020a05b4a8280951d26363c04e80371b9256a40bb84a71d2e39fc29e8e6c800f0dec00780011e1e36c400380130082000c1908f23042a0504186822b002a00242fc873700163bac7a58f4300720c048134009801e3c3c6d88013042a0504186822b1e9e029c775814700323aa401b801d01da55bc16a804700123d5c33d83df1e861674013401d9e9e3c3c1868f4b01560fbc9294019801e3c3c6d88013061a08ac072803d0302011c012856707be266492940139dc200f42eb400b8942501c27a802d2b1d001e020800f1e1e05041868003000208ac00a824f059609b47708ea906423c8c10a80071e86388c7a780091dd60c046cc8069281213240324009ab52129c7aa40078082000400183211e4608541368ea9001e3b84166824f1e1e050400a80071dd60c04a0487f7061a36641a183e707c21c647ab87bd1e7d001e000826d1d5200dc0078ee1049e010478781411b620c3400185f9028e0c847a78f2307ca085400c92531eae0b040554003800208ac0208015001e38fc001824f057e0b2c136826f04d2001c0258009032a004c14a800b1dc23a1c08a8ec3006e088c00e81c7122602240dc80ff00463d0c1f3919729de1c7417996071e9d008e2d680a3006500761118037009638fc6488089037200647a1801d1e9e0fcc60b401d829e23ea00cc0371e9a53ac3c98d1c802736c4694923a8017001c0048195001e000c16582bf08ba0004134826f04da0b3412780411c7e00541be82951dc23a1c08a80131922085404481b9003a00647a78f43042a00dc02583e5091601cc3c4800a8027071c191895705360dd43194009801e000c16582bf08ba001c000826f04da0b3412780411c7e08ac00a837d1c323b0414a80371dc23a1c787808f01521e4c40787a10f5a27ec7b28009203e007480b80230252004c00c901107ca28ec1e682150b32244c7fc40199bb609a4137861d00320c52011ce19090e4afc1fd85a722ee187200ec40700d5002602582231aea340480a8023202d001e0078fa70002000c1368eb3019e00dc6f1826f049e010471f8015052a0c3477c808f01521e4c5bf87f90f6e06c400381c71f5a085400440078082003c000800304de378c16582bf08ba0a54743826d1d66093c7d380cf1df2023c0548e3f16fe1edc0d8853904d20df400380190a65001e00780411c7e3e9c000800304da3acc067824f04de378c14a8ef9011e02a45bf87b703621e4c3fc830d006e005400380098f120f7c02b833906820c042668f59029e3f0a003c223042a3f2c14d8fac80070dec8ef8041001200747d68215009a003c7d380031d66033c01b8e3f1df2001c5e98784804f1c742ed400780120dec000800f004e3f04ab78fcb000e0fcc7e14007804e001c7e040279bc60fc41f48fcb1f7601fc535400781da3c54115800710c63f0200ec00123020dec489896929660bcc1ba800f0b060c8c0048fa700063acc0678037008238fc00e822306720b743fd85390fb23ef4029830d1e2a397c6158fc2803b46047e580290bbe27ca004c37b000201040078009003a088c013891323020c8c1ba818f005234a44f985df1fd500a6a598079038e3b0c78a8e8716c6098414d82a10c65009e020801d042a003c6488041003a)))) (q (q (ReplayFast.packedGroup 5 0x2332005c07700020574004815f0032047c308822508b2131c2c181110bda020c03c83712766114c46685bb104a20d4018848102260ea4036802b01f50026000875f000e0016001839100b6002401680050e65001e0ae80470232004c03b8007044a1c04b7f84bb0096233408988472352002c274400782ba004c08f824b0106196c1b889f1119e1f744158837027e011400387eb02ce03ec04082ab0b76044ca0b8135046e02e421680990521001e009811f008e092c041815d0cb604641218107000e011409f89f1119644b4467882b06e2118435f82eb05da007c25e91990b760204306860b252200740c8850d0a22151a003c11905b20554003802e8027057403b801323ca0214156401382ba13c40b28012803f12e40ae8047023201dc0298113003e089438080352dfe116446688472352123c005c3bf2dfe233408f87010e0e092c8838083026a0b64005820101f6066c2f0962f115d007e0ae801f02ca047c02180138026020a00fc7070972057408c874520e6118431482d72a6a011402189f91e32020c01f8371026a2eb4100801f0a22590a029c047023201dc025822509720574021808313e20136468877f001e06ac022854880971b9c0ae803508b2047c3e382d90496020a023c079000201dc02385bb05c2466425c804b016e0dec08993eb03e6057409f804510ae038c08f80710449012e03c80470b76466425c85ed01060b843af800102ba01dc09a836f027e011442b811f00e2026c024851117590126170807900e226ec29a89de808f01dc0008047234203ec371865b137607440228854808f00040ae81870bda1c2c0418049026a0dbc02340498bda020c17080b706f6044c19581f306e21eca023c081027d0116030815c80870dd409d404186d214642a2400980124d3201fc70b2ac604b201ec02315b1002608b8008807701ec0044039958a002201bc67b01a900ce049800880632be4004402d8b6a0022015ccc5001100a61a78008804f177c00440258ce20022011c64d0011007621a842a8033131c02a40178a2a032a009c371017d0026004806e80230d943a94009801200346534009802604e4008886d0ab60dc41a2801d117e22e441291110c2a4e2c90680a506ca326c00480170031002609c8009239e2bf200ec0110272146429c86df2876281497f86070ece233441280d5003304e400885190dbe160c0888d35003246845688611158d006669386111a79004e008800d0272146404195550bda004c5ed8aed267a22e48f4824b23ca5aac6a34013aaaa04e400885190dbe004c1b9801919364834465877d26b644ac538401980260dcc00881392aaa) (ReplayFast.packedGroup 4 0x37c40f188e50a32450c9868d35199a02ec08881028017002403b8007006623946234009801237c400380830aae5624468877f11961df44668847104a1c0403b86df0a3235a42749143229e1f1469a8125024e10cc1e28d648013001c04186670aae5624465877d090e1d7c0198009171e01dc06d833f18ee1444024809a80131c0400380c300ed001e00481190246020c003803302be002c1bd911b0072041a005c0130016233441a88cf0fba45940048119000e00cc0af86db0df200040ae81230106058c085813500360dbc11b8359002a04fc9978029017216ec01388af0e421c7c07d8213066e0bfc266857f2442182c06c8564802b002c091813500120464003803302be23443bf88cd106a233c3ee8113010600040ae86f906b208dc1b78163021604fc1e080b9115e07d403b932f184e131c2b880e92441004e00588cd00120464003803302be048c04182d9044a004c09a836f00ee03d401881128027001c019815f0df2002408c86db00020574261800b119a20d438f85bb0246020c16c873b282e044c33580768017001c019815f142a04fa003c001000e057c06e800102ba001c0af86f9009a47e2004c00102ba1d7c39d85ed0b06020c03b800902be1be400c84c70db2047c3088225096a1164028800b002a353c7468fe50692)) (q (ReplayFast.packedGroup 3 0xec03b8add02222acc2b984590021000e0018007191e020c278815b019a14545598023006632ac00b8363173201e405792fb0b0600ec170811d01d61c5c045857502da37d2004c15b00ee18fc5a440078246000404183710016001c0418557001208940198cd711961df401b861100ee059419f400b8026001c0418557171e002c03b40138012089404180070c2201dc6f8816510da31fc009902323421a4a009c6f920464ba4470400b800e146436f80830aae24ec49b8b95170e1be401092f908a6131c54a8433086e23fc6b98722801300243808083000e1d942ab88cd11a22094423877f00ee1b7c22c804f0016) (q (ReplayFast.packedGroup 2 0x346478003000a002c03b8611001e08940d58206800b001c64780091905000e003808300060014005c0971731000e003816f000e000c6418083000e32ac0058b99070a2ca4012837b002200f45594011800e323c36a83630ea2230c3bf88b9229a0b64988893d0326010403b400b800e323c3088583044a) (ReplayFast.packedGroup 0 0x2001c0068158800300040918083000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33820 : (runProg 6 (evenMask 217) (s33820,get4 s33820 0) p33820).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h38 h47 h64 h78 h91 h92 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33820 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R (R (R Z7443 u64 64) u92 92) u128 128),(R u1 Z4 1)⟩,⟨(R u91 Z948 91),(R Z4584 u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1860 68),(R Z5541 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2716,Z6298,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z169 68),Z3787,(R (R Z7684 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1130,Z5082,Z1130,Z1130⟩,⟨Z2160,(R (R Z5685 u38 38) u102 102),Z2160,Z2160⟩,⟨(R Z2881 u64 64),Z6654,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4190,(R (R (R Z7850 u47 47) u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1300,Z5207,Z1300,Z1300⟩,⟨Z2330,(R Z5777 u106 106),Z2330,Z2330⟩,⟨(R u57 Z3011 57),(R (R Z6931 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z696 78),(R (R (R Z4471 u38 38) u102 102) u103 103),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u91 Z1590 91),Z5336,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2585,Z5982,Z2585,Z2585⟩,⟨Z3339,(R Z7135 u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3649,(R Z7491 u94 94),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),Z4617,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1981,Z5564,Z1981,Z1981⟩,⟨(R u117 Z2738 117),(R Z6362 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3833,(R (R (R (R Z7731 u47 47) u64 64) u92 92) u128 128),(R u65 Z218 65)⟩,⟨Z1166,(R (R (R Z5128 u38 38) u102 102) u106 106),Z1166,Z1166⟩,⟨Z2224,(R (R Z5701 u38 38) u102 102),Z2224,Z2224⟩,⟨(R u57 Z2914 57),(R (R Z6710 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4232,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1384 91),(R (R Z5253 u38 38) u102 102),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u78 Z2390 78),Z5797,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R Z3074 u64 64),Z6964,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4492 u38 38) u102 102),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u65 Z1698 65),(R Z5373 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,Z6074,Z2634,Z2634⟩,⟨Z3415,Z7195,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3713,Z7537,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1059 117),Z4682,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2053 u38 38),(R (R (R (R Z5653 u38 38) u102 102) u103 103) u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u53 Z2757 53),Z6470,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3877,(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),(R (R Z332 u79 79) u103 103)⟩,⟨Z1212,(R Z5155 u106 106),Z1212,Z1212⟩,⟨Z2246,(R Z5721 u103 103),Z2246,Z2246⟩,⟨(R u121 Z2935 121),(R (R Z6792 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4275 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5274 u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2472,Z5829,Z2472,Z2472⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7019 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z811,(R (R Z4509 u38 38) u102 102),Z811,Z811⟩,⟨Z1771,Z5396,Z1771,Z1771⟩,⟨Z2669,Z6150,Z2669,Z2669⟩,⟨Z3489,(R (R Z7282 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3741,(R (R Z7617 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1098,Z4727,Z1098,Z1098⟩,⟨(R u121 Z2121 121),(R (R (R Z5669 u38 38) u102 102) u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2817 53),(R Z6550 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4134,(R Z7812 u47 47),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5179,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2285,(R Z5751 u103 103),Z2285,Z2285⟩,⟨(R u57 Z2953 57),(R Z6878 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4374 u38 38) u102 102),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1505,Z5297,Z1505,Z1505⟩,⟨(R Z2503 u128 128),Z5854,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7072 u94 94),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z897,(R Z4546 u103 103),Z897,Z897⟩,⟨(R u4 Z1822 4),(R (R (R Z5522 u38 38) u102 102) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2694,(R (R Z6230 u64 64) u128 128),Z2694,Z2694⟩,⟨Z3543,(R (R Z7369 u64 64) u128 128),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3596,(R (R Z7460 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u91 Z958 91),Z4597,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1865,(R Z5547 u106 106),Z1865,Z1865⟩,⟨(R u53 Z2722 53),Z6318,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3801,(R (R Z7691 u92 92) u94 94),(R u68 Z173 68)⟩,⟨Z1146,Z5086,Z1146,Z1146⟩,⟨Z2191,(R (R Z5689 u38 38) u102 102),Z2191,Z2191⟩,⟨Z2892,(R Z6678 u47 47),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4206 u38 38) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1313,Z5227,Z1313,Z1313⟩,⟨Z2344,(R Z5781 u106 106),Z2344,Z2344⟩,⟨(R u121 Z3028 121),Z6941,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R (R Z4475 u38 38) u102 102) u106 106),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R (R (R Z5353 u38 38) u102 102) u106 106),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2601,Z6006,Z2601,Z2601⟩,⟨Z3353,(R (R Z7157 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3683,(R Z7502 u94 94),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),Z4633,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1998 u47 47),Z5568,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2742 117),Z6394,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3858,(R Z7739 u94 94),(R Z249 u14 14)⟩,⟨Z1178,(R (R Z5132 u38 38) u102 102),Z1178,Z1178⟩,⟨Z2234,(R (R Z5705 u38 38) u102 102),Z2234,Z2234⟩,⟨(R u57 Z2920 57),(R (R Z6730 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4244,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R u91 Z1388 91) u92 92),(R (R Z5257 u38 38) u102 102),(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨Z2433,Z5807,Z2433,Z2433⟩,⟨Z3092,(R Z6985 u92 92),Z3092,Z3092⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z4497 u38 38) u102 102),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1712,(R Z5378 u106 106),Z1712,Z1712⟩,⟨Z2646,(R Z6092 u47 47),Z2646,Z2646⟩,⟨Z3422,(R (R Z7214 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3721,(R (R Z7560 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),Z4686,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2076,(R (R (R Z5657 u38 38) u102 102) u103 103),Z2076,Z2076⟩,⟨(R u117 Z2780 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3881,Z7782,(R u4 Z339 4)⟩,⟨(R u96 Z1219 96),Z5162,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2256,(R Z5727 u103 103),Z2256,Z2256⟩,⟨(R u121 Z2941 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4289,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1453,Z5279,Z1453,Z1453⟩,⟨(R (R Z2479 u47 47) u64 64),Z5835,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3158,(R Z7024 u47 47),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4513 u103 103) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,Z5402,Z1787,Z1787⟩,⟨Z2674,(R (R Z6168 u64 64) u128 128),Z2674,Z2674⟩,⟨Z3498,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3760,(R (R Z7632 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1103,Z5059,Z1103,Z1103⟩,⟨(R u121 Z2128 121),(R (R Z5673 u38 38) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2821 53),(R (R (R Z6567 u64 64) u94 94) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4145 u103 103),(R Z7827 u47 47),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5184,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2291 u106 106),(R Z5757 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2973 121),Z6899,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4385,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5303,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5859,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3237 u47 47),Z7089,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z911,(R Z4552 u103 103),Z911,Z911⟩,⟨(R u4 Z1831 4),(R (R Z5526 u38 38) u102 102),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2699,Z6242,Z2699,Z2699⟩,⟨Z3548,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,(R (R Z7473 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),Z4604,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1887 53),Z5551,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2727 53),Z6334,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3809,(R Z7700 u92 92),(R u1 Z180 1)⟩,⟨Z1155,(R Z5105 u106 106),Z1155,Z1155⟩,⟨Z2213,(R (R Z5693 u38 38) u102 102),Z2213,Z2213⟩,⟨Z2901,(R (R Z6687 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨Z440,(R Z4212 u103 103),Z440,Z440⟩,⟨(R (R Z1336 u92 92) u94 94),Z5232,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2348,(R Z5785 u106 106),Z2348,Z2348⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6946,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4480 u38 38) u102 102),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R Z5357 u38 38) u102 102),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨Z2608,Z6030,Z2608,Z2608⟩,⟨Z3373,(R (R Z7169 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,(R Z7513 u92 92),(R u65 Z33 65)⟩,⟨Z1023,Z4644,Z1023,Z1023⟩,⟨Z2030,Z5573,Z2030,Z2030⟩,⟨(R u117 Z2747 117),Z6422,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3862,(R (R Z7751 u47 47) u94 94),(R u78 Z268 78)⟩,⟨Z1182,(R (R Z5136 u38 38) u102 102),Z1182,Z1182⟩,⟨Z2238,(R (R Z5710 u103 103) u106 106),Z2238,Z2238⟩,⟨(R u57 Z2927 57),(R Z6753 u92 92),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z546,Z4250,Z546,Z546⟩,⟨(R (R u91 Z1392 91) u92 92),(R Z5262 u103 103),(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨(R Z2450 u79 79),Z5818,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R Z3102 u92 92),(R (R Z6998 u47 47) u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4501 u38 38) u102 102),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1735 u38 38),Z5388,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2660,(R (R Z6100 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3428,(R (R (R Z7247 u64 64) u92 92) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3727,Z7576,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1079,Z4696,Z1079,Z1079⟩,⟨(R (R Z2080 u102 102) u103 103),(R (R (R Z5661 u38 38) u102 102) u103 103),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u117 Z2786 117),(R Z6506 u92 92),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3885,(R (R Z7790 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R u96 Z1226 96),Z5168,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2266,(R Z5736 u103 103),Z2266,Z2266⟩,⟨(R u121 Z2945 121),(R Z6832 u92 92),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4294,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1472,Z5286,Z1472,Z1472⟩,⟨Z2485,Z5841,Z2485,Z2485⟩,⟨(R Z3181 u64 64),(R Z7031 u47 47),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z864,(R Z4529 u103 103),Z864,Z864⟩,⟨Z1799,Z5406,Z1799,Z1799⟩,⟨Z2679,Z6186,Z2679,Z2679⟩,⟨Z3505,(R (R Z7306 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3775,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u68 Z161 68)⟩,⟨Z1121,Z5069,Z1121,Z1121⟩,⟨Z2145,(R (R Z5677 u38 38) u102 102),Z2145,Z2145⟩,⟨(R u117 Z2836 117),Z6602,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4168,(R (R Z7836 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z5191,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,(R Z5765 u106 106),Z2295,Z2295⟩,⟨(R u121 Z2979 121),(R Z6906 u92 92),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4400,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u15 Z1569 15),Z5310,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5866,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3259 u128 128),(R (R Z7117 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z916,(R Z4570 u106 106),Z916,Z916⟩,⟨(R u4 Z1837 4),(R (R Z5530 u38 38) u102 102),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2705,Z6270,Z2705,Z2705⟩,⟨Z3566,(R Z7408 u47 47),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R Z7483 u47 47),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),Z4610,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1914 117),Z5559,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2732 53),(R (R Z6348 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3828,(R (R (R Z7717 u64 64) u92 92) u128 128),(R u65 Z208 65)⟩,⟨Z1161,Z5112,Z1161,Z1161⟩,⟨Z2219,(R (R Z5697 u38 38) u102 102),Z2219,Z2219⟩,⟨Z2908,(R Z6702 u47 47),Z2908,Z2908⟩⟩,⟨⟨(R Z462 u14 14),Z4222,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5249 u38 38) u102 102),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2360,Z5789,Z2360,Z2360⟩,⟨Z3052,Z6952,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4485 u38 38) u102 102),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u1 Z1674 1),(R (R Z5362 u38 38) u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2613,Z6046,Z2613,Z2613⟩,⟨Z3380,Z7179,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3707,(R Z7522 u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1041 53),Z4677,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2040,Z5583,Z2040,Z2040⟩,⟨(R u117 Z2752 117),(R (R Z6448 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u15 Z301 15),Z3873,(R (R Z7760 u47 47) u94 94),(R u15 Z301 15)⟩,⟨(R Z1203 u32 32),(R Z5142 u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2242,(R Z5717 u103 103),Z2242,Z2242⟩,⟨(R u121 Z2931 121),Z6780,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4266 u38 38) u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5266 u103 103),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2454,Z5822,Z2454,Z2454⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7004,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4505 u38 38) u102 102),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1762 u106 106),Z5392,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2665,Z6122,Z2665,Z2665⟩,⟨Z3471,(R (R Z7264 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3735,(R (R Z7594 u47 47) u94 94),(R u4 Z144 4)⟩,⟨Z1090,Z4703,Z1090,Z1090⟩,⟨(R u57 Z2086 57),(R (R (R Z5665 u38 38) u102 102) u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2807 53),(R (R (R Z6532 u64 64) u92 92) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3967,(R (R (R Z7795 u47 47) u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R u57 Z1242 57),Z5173,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2274,(R Z5741 u103 103),Z2274,Z2274⟩,⟨(R u57 Z2949 57),(R (R Z6855 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z613 15),Z4303,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R Z1495 u94 94),Z5291,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2493,Z5848,Z2493,Z2493⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z7052 u64 64) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z885,(R Z4536 u103 103),Z885,Z885⟩,⟨Z1815,Z5412,Z1815,Z1815⟩,⟨Z2690,Z6214,Z2690,Z2690⟩,⟨Z3536,(R (R (R Z7352 u64 64) u92 92) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3782,(R (R Z7672 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R Z1126 u94 94),(R Z5077 u103 103),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2154,(R (R Z5681 u38 38) u102 102),Z2154,Z2154⟩,⟨(R Z2857 u103 103),(R Z6642 u47 47),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u1 Z401 1),Z4176,(R (R Z7842 u64 64) u128 128),(R u1 Z401 1)⟩,⟨Z1291,Z5201,Z1291,Z1291⟩,⟨Z2320,(R Z5773 u106 106),Z2320,Z2320⟩,⟨(R u57 Z3000 57),(R (R Z6916 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4414,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1583 96),(R Z5330 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2572,Z5966,Z2572,Z2572⟩,⟨Z3325,(R Z7128 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R Z938 u27 27),(R Z4580 u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1853 68),(R Z5536 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2710,Z6286,Z2710,Z2710⟩,⟨Z3583,(R (R Z7422 u64 64) u128 128),Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3593,(R (R Z7450 u47 47) u94 94),(R u1 Z8 1)⟩,⟨Z950,(R Z4585 u106 106),Z950,Z950⟩,⟨(R u68 Z1862 68),(R Z5543 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2717,Z6302,Z2717,Z2717⟩⟩,⟨⟨(R u68 Z170 68),Z3789,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1134,Z5083,Z1134,Z1134⟩,⟨Z2161,(R (R Z5686 u38 38) u102 102),Z2161,Z2161⟩,⟨Z2882,Z6666,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z422 65),Z4198,(R (R Z7851 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1302,(R (R Z5223 u38 38) u102 102),Z1302,Z1302⟩,⟨Z2334,(R Z5778 u106 106),Z2334,Z2334⟩,⟨(R u57 Z3013 57),Z6932,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R (R Z4472 u38 38) u102 102) u103 103),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u91 Z1592 91),Z5338,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2598,(R Z5990 u94 94),Z2598,Z2598⟩,⟨Z3341,(R (R (R Z7136 u64 64) u94 94) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3651,Z7499,(R u65 Z26 65)⟩,⟨(R u4 Z990 4),Z4622,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1984,Z5565,Z1984,Z1984⟩,⟨(R u117 Z2739 117),Z6374,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3835,(R (R (R Z7732 u64 64) u92 92) u128 128),(R u65 Z219 65)⟩,⟨Z1172,(R (R Z5129 u38 38) u102 102),Z1172,Z1172⟩,⟨Z2228,(R (R Z5702 u38 38) u102 102),Z2228,Z2228⟩,⟨(R u57 Z2916 57),Z6716,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z493,Z4236,Z493,Z493⟩,⟨(R u91 Z1385 91),(R (R Z5254 u38 38) u102 102),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2395 u102 102) u106 106),Z5798,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R Z3075 u64 64),(R (R Z6970 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R (R Z4493 u38 38) u102 102),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u65 Z1700 65),(R Z5374 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,Z6078,Z2635,Z2635⟩,⟨Z3417,Z7196,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3716,(R (R Z7538 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),Z4683,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2055,(R (R (R Z5654 u38 38) u102 102) u103 103),Z2055,Z2055⟩,⟨(R u53 Z2758 53),Z6474,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3878,(R (R (R Z7768 u64 64) u94 94) u128 128),(R (R Z333 u79 79) u103 103)⟩,⟨(R u96 Z1213 96),(R Z5156 u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2248,(R Z5723 u103 103),Z2248,Z2248⟩,⟨(R u121 Z2936 121),Z6797,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4276 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1420 u32 32),(R Z5275 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2475 u47 47) u64 64),Z5830,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7021 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4510 u38 38) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,Z5398,Z1773,Z1773⟩,⟨Z2670,Z6154,Z2670,Z2670⟩,⟨Z3491,(R (R Z7286 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3756,(R (R Z7622 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1099,Z4729,Z1099,Z1099⟩,⟨(R u121 Z2123 121),(R (R (R Z5670 u38 38) u102 102) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2818 53),(R Z6562 u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4135,(R (R Z7817 u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R u121 Z1268 121),Z5181,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2287,(R Z5753 u106 106),Z2287,Z2287⟩,⟨(R u57 Z2954 57),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4376 u38 38) u102 102),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1507,Z5298,Z1507,Z1507⟩,⟨(R Z2504 u128 128),Z5855,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R Z3233 u64 64),(R Z7079 u47 47),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z899,(R Z4547 u103 103),Z899,Z899⟩,⟨(R u4 Z1825 4),(R (R Z5523 u38 38) u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2695,(R (R Z6232 u64 64) u128 128),Z2695,Z2695⟩,⟨Z3545,(R (R Z7387 u64 64) u128 128),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3601,Z7462,(R u1 Z12 1)⟩,⟨(R u91 Z961 91),Z4600,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1871,(R Z5548 u106 106),Z1871,Z1871⟩,⟨(R u53 Z2724 53),Z6322,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3803,(R (R (R Z7694 u47 47) u92 92) u94 94),(R u68 Z174 68)⟩,⟨Z1151,Z5087,Z1151,Z1151⟩,⟨Z2198,(R (R Z5690 u38 38) u102 102),Z2198,Z2198⟩,⟨Z2895,Z6682,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4208 u38 38) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,Z5228,Z1322,Z1322⟩,⟨Z2345,(R Z5782 u106 106),Z2345,Z2345⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6942,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R (R Z4476 u38 38) u102 102) u106 106),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R Z5354 u38 38) u102 102),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨Z2602,Z6022,Z2602,Z2602⟩,⟨Z3355,(R (R Z7162 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,Z7503,(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),Z4634,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2001 u47 47),Z5570,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2743 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3859,(R (R (R Z7740 u64 64) u94 94) u128 128),(R (R Z250 u14 14) u38 38)⟩,⟨Z1179,(R (R Z5133 u38 38) u102 102),Z1179,Z1179⟩,⟨Z2235,(R (R Z5706 u38 38) u102 102),Z2235,Z2235⟩,⟨(R u57 Z2921 57),Z6734,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u91 Z529 91),Z4246,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R (R u91 Z1389 91) u92 92),(R (R Z5258 u103 103) u106 106),(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨Z2439,Z5809,Z2439,Z2439⟩,⟨(R Z3099 u128 128),(R (R (R Z6991 u64 64) u92 92) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z758,(R (R Z4498 u38 38) u102 102),Z758,Z758⟩,⟨Z1720,(R Z5380 u106 106),Z1720,Z1720⟩,⟨Z2649,Z6094,Z2649,Z2649⟩,⟨Z3424,(R Z7216 u92 92),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3722,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),Z4688,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2077 u102 102) u103 103),(R (R (R Z5658 u38 38) u102 102) u103 103),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u117 Z2781 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3882,(R (R Z7786 u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R u96 Z1222 96),Z5165,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2258,(R Z5730 u103 103),Z2258,Z2258⟩,⟨(R u121 Z2942 121),(R (R Z6817 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4290,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1469,Z5281,Z1469,Z1469⟩,⟨Z2481,Z5836,Z2481,Z2481⟩,⟨Z3178,(R (R Z7026 u64 64) u128 128),Z3178,Z3178⟩⟩,⟨⟨(R u65 Z845 65),(R Z4520 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z5403,Z1788,Z1788⟩,⟨Z2675,Z6170,Z2675,Z2675⟩,⟨Z3500,(R (R Z7292 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3761,(R Z7641 u92 92),(R u4 Z158 4)⟩,⟨Z1108,(R (R Z5061 u38 38) u102 102),Z1108,Z1108⟩,⟨(R Z2131 u106 106),(R (R Z5674 u38 38) u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2822 53),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4150 u106 106),(R (R Z7829 u64 64) u128 128),(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5185,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2292 u106 106),(R Z5758 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2974 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z645,Z4393,Z645,Z645⟩,⟨Z1553,Z5305,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5860,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3256,Z7093,Z3256,Z3256⟩⟩,⟨⟨Z913,(R Z4557 u106 106),Z913,Z913⟩,⟨(R u4 Z1833 4),(R (R Z5527 u38 38) u102 102),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2700,Z6244,Z2700,Z2700⟩,⟨Z3550,(R (R Z7397 u64 64) u128 128),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3633,Z7474,(R u1 Z16 1)⟩,⟨(R u4 Z976 4),Z4605,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1888 53),Z5552,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2728 53),(R Z6340 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3823,(R (R (R Z7704 u64 64) u92 92) u128 128),(R u65 Z202 65)⟩,⟨Z1156,Z5107,Z1156,Z1156⟩,⟨(R Z2215 u47 47),(R (R Z5694 u38 38) u102 102),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z2904,(R (R Z6688 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z450,Z4217,Z450,Z450⟩,⟨(R (R Z1337 u92 92) u94 94),Z5233,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2349,(R Z5786 u106 106),Z2349,Z2349⟩,⟨(R u121 Z3039 121),(R Z6948 u92 92),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4481 u38 38) u102 102),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1659,(R (R Z5359 u38 38) u102 102),Z1659,Z1659⟩,⟨Z2609,Z6034,Z2609,Z2609⟩,⟨Z3375,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3692,(R Z7516 u92 92),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),Z4650,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2035,Z5574,Z2035,Z2035⟩,⟨(R u117 Z2748 117),Z6426,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z277 u102 102),Z3863,(R (R (R Z7753 u64 64) u94 94) u128 128),(R Z277 u102 102)⟩,⟨Z1186,(R (R Z5137 u38 38) u102 102),Z1186,Z1186⟩,⟨Z2239,(R (R Z5713 u103 103) u106 106),Z2239,Z2239⟩,⟨(R u57 Z2928 57),(R (R Z6763 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4252,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1393 91),(R Z5263 u103 103),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2451 u79 79) u103 103),Z5819,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z6999 u94 94),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4502 u38 38) u102 102),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1736,Z5389,Z1736,Z1736⟩,⟨Z2661,Z6102,Z2661,Z2661⟩,⟨Z3462,(R (R Z7254 u47 47) u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3729,(R (R Z7577 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1081,Z4698,Z1081,Z1081⟩,⟨(R Z2081 u103 103),(R (R (R Z5662 u38 38) u102 102) u103 103),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2788 117),(R Z6514 u92 92),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3886,(R Z7791 u47 47),(R u4 Z347 4)⟩,⟨(R u96 Z1228 96),Z5169,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2267,(R Z5737 u103 103),Z2267,Z2267⟩,⟨Z2946,(R (R (R Z6838 u64 64) u92 92) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z595 u92 92),Z4298,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1473,Z5288,Z1473,Z1473⟩,⟨Z2487,Z5842,Z2487,Z2487⟩,⟨(R Z3182 u64 64),(R (R Z7033 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z869,(R Z4530 u103 103),Z869,Z869⟩,⟨Z1805,Z5408,Z1805,Z1805⟩,⟨Z2680,(R Z6194 u94 94),Z2680,Z2680⟩,⟨Z3530,(R (R Z7319 u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3776,Z7655,(R u68 Z162 68)⟩,⟨(R Z1123 u94 94),Z5070,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2147,(R (R Z5678 u38 38) u102 102),Z2147,Z2147⟩,⟨(R u117 Z2843 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4170,(R Z7837 u47 47),(R u1 Z392 1)⟩,⟨Z1288,Z5192,Z1288,Z1288⟩,⟨(R Z2316 u47 47),(R Z5769 u106 106),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u121 Z2981 121),Z6908,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4406,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u15 Z1573 15),Z5312,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5869,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3260 u128 128),(R Z7119 u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z917,(R Z4574 u106 106),Z917,Z917⟩,⟨(R u4 Z1838 4),(R (R Z5531 u38 38) u102 102),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2706,Z6278,Z2706,Z2706⟩,⟨Z3568,(R (R Z7410 u64 64) u128 128),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R (R Z7485 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),Z4613,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1917 117),Z5560,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2735 53),Z6350,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3829,(R (R (R Z7722 u64 64) u92 92) u128 128),(R u65 Z212 65)⟩,⟨Z1162,Z5113,Z1162,Z1162⟩,⟨Z2220,(R (R Z5698 u38 38) u102 102),Z2220,Z2220⟩,⟨(R Z2909 u128 128),(R (R (R Z6705 u47 47) u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z466 u14 14),Z4223,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u91 Z1378 91),(R (R Z5250 u38 38) u102 102),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2377,Z5791,Z2377,Z2377⟩,⟨Z3061,Z6957,Z3061,Z3061⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4486 u38 38) u102 102),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1689 65),(R Z5366 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2622,Z6050,Z2622,Z2622⟩,⟨Z3382,(R Z7185 u47 47),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3708,(R Z7525 u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1053 117),Z4678,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2047,Z5584,Z2047,Z2047⟩,⟨Z2753,(R Z6454 u94 94),Z2753,Z2753⟩⟩,⟨⟨Z304,Z3874,(R (R (R Z7762 u64 64) u94 94) u128 128),Z304⟩,⟨(R Z1207 u32 32),(R Z5149 u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2243,(R Z5718 u103 103),Z2243,Z2243⟩,⟨(R u121 Z2932 121),Z6786,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4267 u38 38) u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1416 u27 27) u32 32),(R Z5269 u106 106),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2465,Z5823,Z2465,Z2465⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7006 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z4506 u38 38) u102 102),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5393,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2666,(R Z6126 u92 92),Z2666,Z2666⟩,⟨Z3472,(R (R Z7271 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3737,(R (R (R Z7596 u64 64) u94 94) u128 128),(R u4 Z146 4)⟩,⟨Z1092,Z4704,Z1092,Z1092⟩,⟨(R u57 Z2089 57),(R (R (R Z5666 u38 38) u102 102) u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2808 53),(R Z6533 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4122,(R (R Z7796 u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R u57 Z1244 57),Z5174,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2275,(R Z5745 u103 103),Z2275,Z2275⟩,⟨(R u57 Z2950 57),(R Z6866 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4306,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1496 u94 94),Z5293,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2495,Z5849,Z2495,Z2495⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z7067 u64 64) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z888,(R Z4537 u103 103),Z888,Z888⟩,⟨(R Z1816 u103 103),Z5414,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2691,Z6218,Z2691,Z2691⟩,⟨Z3538,(R (R Z7359 u47 47) u94 94),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3783,(R (R Z7677 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R Z1127 u94 94),(R Z5078 u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2157,(R (R Z5682 u38 38) u102 102),Z2157,Z2157⟩,⟨Z2859,Z6646,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z405 1),Z4177,(R Z7843 u47 47),(R u1 Z405 1)⟩,⟨Z1293,Z5202,Z1293,Z1293⟩,⟨(R Z2321 u47 47),(R Z5774 u106 106),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u57 Z3001 57),Z6917,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4418,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5332,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2576,Z5970,Z2576,Z2576⟩,⟨Z3327,(R Z7131 u94 94),Z3327,Z3327⟩⟩,⟨⟨Z940,(R Z4581 u106 106),Z940,Z940⟩,⟨(R u68 Z1854 68),(R Z5538 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2713,(R (R Z6290 u64 64) u128 128),Z2713,Z2713⟩,⟨Z3585,(R (R Z7433 u64 64) u128 128),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3594,(R (R (R Z7452 u64 64) u94 94) u128 128),(R u1 Z9 1)⟩,⟨(R u91 Z954 91),(R Z4587 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1863 68),(R Z5544 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2718,(R Z6306 u92 92),Z2718,Z2718⟩⟩,⟨⟨(R u68 Z171 68),Z3791,(R (R Z7687 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1135,Z5084,Z1135,Z1135⟩,⟨Z2162,(R (R Z5687 u38 38) u102 102),Z2162,Z2162⟩,⟨(R Z2883 u64 64),(R (R Z6670 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4200,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1305,(R Z5224 u103 103),Z1305,Z1305⟩,⟨Z2336,(R Z5779 u106 106),Z2336,Z2336⟩,⟨(R u121 Z3026 121),Z6937,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z700 78),(R (R (R Z4473 u38 38) u102 102) u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1594,Z5339,Z1594,Z1594⟩,⟨Z2599,Z5994,Z2599,Z2599⟩,⟨Z3351,(R (R Z7144 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3661,(R (R Z7500 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u68 Z999 68),Z4624,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1990,Z5566,Z1990,Z1990⟩,⟨(R u117 Z2740 117),Z6378,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z225,Z3837,(R Z7733 u94 94),Z225⟩,⟨Z1176,(R (R Z5130 u38 38) u102 102),Z1176,Z1176⟩,⟨Z2230,(R (R Z5703 u38 38) u102 102),Z2230,Z2230⟩,⟨(R u57 Z2917 57),Z6717,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4237,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u91 Z1386 91),(R (R Z5255 u38 38) u102 102),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2428,Z5800,Z2428,Z2428⟩,⟨(R Z3078 u64 64),(R (R Z6981 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R Z4494 u38 38) u102 102),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u65 Z1703 65),(R Z5375 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2639,Z6082,Z2639,Z2639⟩,⟨Z3418,(R Z7199 u47 47),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3718,(R (R Z7551 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),Z4684,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2056 u38 38),(R (R (R Z5655 u38 38) u102 102) u103 103),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u53 Z2760 53),Z6478,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z334,Z3879,Z7776,Z334⟩,⟨(R u96 Z1216 96),Z5158,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2253,(R Z5725 u103 103),Z2253,Z2253⟩,⟨(R u121 Z2937 121),Z6798,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4282,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1447,Z5277,Z1447,Z1447⟩,⟨(R (R Z2477 u47 47) u64 64),Z5833,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7022,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z833,(R (R Z4511 u38 38) u102 102),Z833,Z833⟩,⟨Z1776,Z5399,Z1776,Z1776⟩,⟨Z2671,Z6162,Z2671,Z2671⟩,⟨Z3493,(R Z7287 u47 47),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3758,(R (R Z7626 u64 64) u128 128),(R u4 Z155 4)⟩,⟨Z1100,Z4730,Z1100,Z1100⟩,⟨(R u121 Z2125 121),(R (R (R Z5671 u38 38) u102 102) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2819 53),(R (R (R Z6565 u64 64) u94 94) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4142 u38 38) u102 102),(R (R Z7822 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),Z5182,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2289 u106 106),(R Z5754 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2955 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4377 u103 103),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1509,Z5299,Z1509,Z1509⟩,⟨(R Z2505 u128 128),Z5856,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7081 u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z901,(R Z4548 u103 103),Z901,Z901⟩,⟨(R u4 Z1827 4),(R (R Z5524 u38 38) u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2697,Z6234,Z2697,Z2697⟩,⟨Z3546,(R (R Z7391 u64 64) u128 128),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3613,Z7463,(R u1 Z13 1)⟩,⟨Z966,Z4601,Z966,Z966⟩,⟨(R u53 Z1883 53),(R Z5549 u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2725 53),Z6326,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z175,Z3806,(R (R Z7695 u92 92) u94 94),Z175⟩,⟨Z1152,(R (R Z5103 u38 38) u102 102),Z1152,Z1152⟩,⟨(R Z2210 u47 47),(R (R Z5691 u38 38) u102 102),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2897,(R (R Z6685 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z431 65),(R Z4209 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1334,Z5229,Z1334,Z1334⟩,⟨Z2346,(R Z5783 u106 106),Z2346,Z2346⟩,⟨(R u121 Z3036 121),(R Z6943 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z4477 u38 38) u102 102),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R Z5355 u38 38) u102 102),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,⟨Z2606,(R (R Z6026 u64 64) u128 128),Z2606,Z2606⟩,⟨Z3357,(R (R Z7166 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,Z7510,(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),Z4641,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2002 u47 47),Z5571,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2744 117),Z6402,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3860,(R (R Z7745 u47 47) u94 94),(R (R Z254 u14 14) u38 38)⟩,⟨Z1180,(R (R Z5134 u38 38) u102 102),Z1180,Z1180⟩,⟨Z2236,(R (R Z5707 u38 38) u102 102),Z2236,Z2236⟩,⟨(R u57 Z2922 57),Z6736,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4247,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R u91 Z1390 91) u92 92),(R Z5259 u103 103),(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨(R Z2448 u103 103),Z5812,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6993 u94 94),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4499 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1726,(R Z5381 u106 106),Z1726,Z1726⟩,⟨Z2658,(R (R Z6097 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3425,(R (R Z7226 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3725,(R (R Z7566 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1070,Z4689,Z1070,Z1070⟩,⟨(R (R Z2078 u102 102) u103 103),(R (R (R Z5659 u38 38) u102 102) u103 103),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u117 Z2783 117),(R (R Z6494 u92 92) u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3883,Z7787,(R u4 Z341 4)⟩,⟨(R u96 Z1223 96),Z5166,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2259,(R Z5733 u103 103),Z2259,Z2259⟩,⟨(R u121 Z2943 121),Z6827,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4291,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1470,Z5283,Z1470,Z1470⟩,⟨Z2482,Z5837,Z2482,Z2482⟩,⟨(R Z3179 u64 64),Z7027,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4521 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,Z5404,Z1789,Z1789⟩,⟨Z2677,Z6174,Z2677,Z2677⟩,⟨Z3501,Z7298,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3762,(R (R (R Z7642 u64 64) u92 92) u128 128),(R u68 Z159 68)⟩,⟨Z1114,(R Z5063 u106 106),Z1114,Z1114⟩,⟨Z2138,(R (R Z5675 u38 38) u102 102),Z2138,Z2138⟩,⟨(R u117 Z2833 117),Z6581,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4158,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5189,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2293,(R Z5759 u106 106),Z2293,Z2293⟩,⟨(R u121 Z2976 121),Z6901,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4397,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u15 Z1567 15),Z5308,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5862,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3257,(R (R Z7094 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨Z914,(R Z4565 u106 106),Z914,Z914⟩,⟨(R u4 Z1834 4),(R (R Z5528 u38 38) u102 102),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2703,(R Z6252 u92 92),Z2703,Z2703⟩,⟨Z3563,(R Z7400 u92 92),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3635,(R (R Z7478 u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R u4 Z978 4),Z4607,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1891 53),Z5555,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2729 53),Z6342,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3826,(R Z7705 u92 92),(R u65 Z206 65)⟩,⟨Z1158,Z5108,Z1158,Z1158⟩,⟨Z2216,(R (R Z5695 u38 38) u102 102),Z2216,Z2216⟩,⟨(R Z2906 u128 128),(R (R Z6698 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z456,Z4220,Z456,Z456⟩,⟨(R Z1338 u92 92),(R (R (R Z5247 u38 38) u102 102) u103 103),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2351,(R Z5787 u106 106),Z2351,Z2351⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6949 u94 94),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4482 u38 38) u102 102),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u1 Z1663 1),(R (R Z5360 u38 38) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,Z6038,Z2610,Z2610⟩,⟨Z3376,(R (R Z7172 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z35,Z3696,(R Z7520 u92 92),Z35⟩,⟨(R u53 Z1032 53),Z4674,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2038,Z5576,Z2038,Z2038⟩,⟨(R u117 Z2750 117),Z6442,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u15 Z289 15),Z3866,(R (R Z7756 u47 47) u94 94),(R u15 Z289 15)⟩,⟨Z1189,(R (R Z5138 u103 103) u106 106),Z1189,Z1189⟩,⟨Z2240,(R (R Z5714 u103 103) u106 106),Z2240,Z2240⟩,⟨(R u57 Z2929 57),(R (R Z6778 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4258,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1409,(R Z5264 u103 103),Z1409,Z1409⟩,⟨(R (R Z2452 u79 79) u103 103),Z5820,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R (R Z7000 u64 64) u94 94) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4503 u38 38) u102 102),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1741,Z5390,Z1741,Z1741⟩,⟨Z2662,Z6110,Z2662,Z2662⟩,⟨Z3465,(R (R (R Z7256 u64 64) u94 94) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3732,(R Z7586 u92 92),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1087,Z4701,Z1087,Z1087⟩,⟨(R Z2082 u102 102),(R (R (R Z5663 u38 38) u102 102) u106 106),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R Z2805 u102 102),(R Z6526 u92 92),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u4 Z351 4),Z3910,(R (R Z7793 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1231,Z5170,Z1231,Z1231⟩,⟨Z2268,(R Z5738 u103 103),Z2268,Z2268⟩,⟨(R u57 Z2947 57),(R (R Z6845 u47 47) u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z599,Z4299,Z599,Z599⟩,⟨Z1485,Z5289,Z1485,Z1485⟩,⟨Z2489,Z5843,Z2489,Z2489⟩,⟨Z3183,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨Z879,(R Z4532 u103 103),Z879,Z879⟩,⟨(R Z1813 u103 103),Z5409,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2681,Z6206,Z2681,Z2681⟩,⟨Z3531,(R (R Z7331 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3778,(R (R Z7659 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R Z1124 u94 94),Z5074,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2149,(R (R Z5679 u38 38) u102 102),Z2149,Z2149⟩,⟨(R u117 Z2845 117),Z6634,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z395 1),Z4172,(R (R Z7839 u64 64) u128 128),(R u1 Z395 1)⟩,⟨Z1289,Z5194,Z1289,Z1289⟩,⟨(R Z2318 u47 47),(R Z5770 u106 106),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z2998 u106 106),Z6910,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u78 Z683 78),Z4408,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z5328 u38 38) u102 102),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5954,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3263,(R Z7122 u92 92),Z3263,Z3263⟩⟩,⟨⟨Z924,(R Z4578 u106 106),Z924,Z924⟩,⟨(R u68 Z1848 68),(R (R Z5532 u103 103) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2707,Z6280,Z2707,Z2707⟩,⟨Z3581,(R Z7412 u92 92),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z986 4),Z4614,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5562,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u53 Z2736 53),Z6354,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3830,(R (R (R Z7726 u64 64) u92 92) u128 128),(R u65 Z213 65)⟩,⟨Z1163,Z5114,Z1163,Z1163⟩,⟨Z2221,(R (R Z5699 u38 38) u102 102),Z2221,Z2221⟩,⟨(R Z2910 u128 128),(R (R (R Z6706 u47 47) u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u78 Z472 78),Z4228,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1379 91),(R (R Z5251 u38 38) u102 102),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u78 Z2378 78),Z5794,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3072,(R (R Z6958 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4488 u38 38) u102 102),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u65 Z1692 65),(R Z5367 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z6054,Z2623,Z2623⟩,⟨Z3412,(R (R Z7187 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3710,(R (R Z7528 u47 47) u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),Z4679,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2050,Z5585,Z2050,Z2050⟩,⟨(R u53 Z2754 53),Z6462,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3875,(R (R Z7763 u47 47) u94 94),(R Z328 u79 79)⟩,⟨(R Z1208 u32 32),(R Z5150 u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2244,(R Z5719 u103 103),Z2244,Z2244⟩,⟨(R u121 Z2933 121),Z6787,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4268 u38 38) u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1417 u27 27) u32 32),(R Z5270 u106 106),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2467,Z5824,Z2467,Z2467⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7008 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4507 u38 38) u102 102),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5394,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2667,(R Z6130 u94 94),Z2667,Z2667⟩,⟨Z3477,(R (R Z7277 u64 64) u128 128),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3738,(R (R Z7604 u64 64) u128 128),(R u4 Z150 4)⟩,⟨Z1093,Z4713,Z1093,Z1093⟩,⟨(R u57 Z2095 57),(R (R (R Z5667 u38 38) u102 102) u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2809 53),(R Z6542 u94 94),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4124,(R (R Z7802 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R u57 Z1253 57),Z5176,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2276,(R Z5748 u103 103),Z2276,Z2276⟩,⟨(R u57 Z2951 57),(R (R Z6873 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z618,Z4310,Z618,Z618⟩,⟨(R Z1497 u94 94),Z5294,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2498,Z5852,Z2498,Z2498⟩,⟨(R (R Z3208 u94 94) u128 128),Z7068,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z890,(R Z4538 u103 103),Z890,Z890⟩,⟨(R Z1817 u103 103),Z5417,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2692,(R Z6222 u47 47),Z2692,Z2692⟩,⟨Z3540,(R (R (R Z7361 u64 64) u94 94) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3784,(R (R Z7681 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R Z1128 u94 94),Z5080,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2158,(R (R Z5683 u38 38) u102 102),Z2158,Z2158⟩,⟨Z2878,(R (R Z6650 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),Z4178,(R (R Z7845 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1296,Z5204,Z1296,Z1296⟩,⟨Z2325,(R Z5775 u106 106),Z2325,Z2325⟩,⟨(R u57 Z3002 57),Z6923,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z691 78),(R (R (R Z4469 u38 38) u102 102) u103 103),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5333,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2581,Z5974,Z2581,Z2581⟩,⟨Z3331,(R Z7132 u94 94),Z3331,Z3331⟩⟩,⟨⟨(R Z941 u27 27),(R Z4582 u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1857 68),(R Z5539 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2714,(R (R Z6292 u64 64) u128 128),Z2714,Z2714⟩,⟨Z3586,(R (R Z7434 u92 92) u94 94),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3595,(R Z7458 u47 47),(R u1 Z10 1)⟩,⟨Z956,Z4589,Z956,Z956⟩,⟨(R u68 Z1864 68),(R Z5545 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2721 53),(R Z6310 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3799,(R (R Z7688 u92 92) u94 94),(R u68 Z172 68)⟩,⟨Z1141,Z5085,Z1141,Z1141⟩,⟨Z2189,(R (R Z5688 u38 38) u102 102),Z2189,Z2189⟩,⟨Z2891,Z6674,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4205 u38 38) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1310,(R Z5225 u106 106),Z1310,Z1310⟩,⟨Z2342,(R Z5780 u106 106),Z2342,Z2342⟩,⟨(R u121 Z3027 121),Z6940,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R (R Z4474 u38 38) u102 102) u106 106),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u96 Z1640 96),(R (R (R Z5352 u38 38) u102 102) u103 103),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2600,Z6002,Z2600,Z2600⟩,⟨Z3352,(R (R Z7151 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3682,(R Z7501 u92 92),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),Z4625,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1996,Z5567,Z1996,Z1996⟩,⟨(R u117 Z2741 117),Z6382,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z228,Z3854,(R Z7736 u94 94),Z228⟩,⟨Z1177,(R (R Z5131 u38 38) u102 102),Z1177,Z1177⟩,⟨Z2233,(R (R Z5704 u38 38) u102 102),Z2233,Z2233⟩,⟨(R u57 Z2918 57),Z6725,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z506 15),Z4243,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u91 Z1387 91),(R (R Z5256 u38 38) u102 102),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2430,Z5803,Z2430,Z2430⟩,⟨Z3086,(R Z6984 u92 92),Z3086,Z3086⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R Z4496 u38 38) u102 102),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨Z1706,(R Z5376 u106 106),Z1706,Z1706⟩,⟨Z2645,Z6086,Z2645,Z2645⟩,⟨Z3420,(R (R Z7201 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3719,(R (R Z7556 u64 64) u128 128),Z88⟩,⟨(R u117 Z1065 117),Z4685,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2073,(R (R (R Z5656 u38 38) u102 102) u103 103),Z2073,Z2073⟩,⟨(R u53 Z2762 53),Z6486,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3880,(R (R Z7781 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u96 Z1217 96),Z5161,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2254,(R Z5726 u103 103),Z2254,Z2254⟩,⟨(R u121 Z2938 121),Z6800,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4287,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1452,Z5278,Z1452,Z1452⟩,⟨(R (R Z2478 u47 47) u64 64),Z5834,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7023,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4512 u38 38) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,Z5401,Z1782,Z1782⟩,⟨Z2673,(R (R Z6166 u64 64) u128 128),Z2673,Z2673⟩,⟨Z3495,(R (R Z7289 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3759,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u4 Z156 4)⟩,⟨Z1101,Z5057,Z1101,Z1101⟩,⟨(R u121 Z2126 121),(R (R Z5672 u38 38) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2820 53),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4144 u38 38) u102 102),(R (R Z7826 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),Z5183,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2290 u106 106),(R Z5755 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2956 57),Z6887,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4382 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1518,Z5302,Z1518,Z1518⟩,⟨(R Z2506 u128 128),Z5858,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7086,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z908,(R Z4549 u103 103),Z908,Z908⟩,⟨(R u4 Z1828 4),(R (R Z5525 u38 38) u102 102),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2698,Z6236,Z2698,Z2698⟩,⟨Z3547,(R Z7392 u47 47),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,(R (R Z7467 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z970,Z4603,Z970,Z970⟩,⟨(R u53 Z1885 53),(R Z5550 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2726 53),Z6330,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3808,(R (R (R (R Z7696 u64 64) u92 92) u94 94) u128 128),(R u1 Z176 1)⟩,⟨Z1153,(R Z5104 u103 103),Z1153,Z1153⟩,⟨(R Z2212 u47 47),(R (R Z5692 u38 38) u102 102),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2898,(R (R Z6686 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨Z436,(R Z4210 u103 103),Z436,Z436⟩,⟨(R (R Z1335 u92 92) u94 94),Z5231,(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨Z2347,(R Z5784 u106 106),Z2347,Z2347⟩,⟨(R u121 Z3037 121),(R (R Z6945 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4479 u38 38) u102 102),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R Z5356 u38 38) u102 102),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2607,(R (R Z6028 u64 64) u128 128),Z2607,Z2607⟩,⟨Z3359,(R Z7167 u47 47),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R (R Z7511 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),Z4643,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2003 u47 47),Z5572,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2745 117),(R Z6406 u92 92),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3861,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u78 Z262 78)⟩,⟨Z1181,(R (R Z5135 u38 38) u102 102),Z1181,Z1181⟩,⟨Z2237,(R (R Z5708 u103 103) u106 106),Z2237,Z2237⟩,⟨(R u57 Z2926 57),(R (R Z6747 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4248,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R u91 Z1391 91) u92 92),(R Z5261 u103 103),(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨(R (R Z2449 u79 79) u103 103),Z5817,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z6997 u94 94),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4500 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1734 u38 38),Z5383,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2659,(R (R Z6098 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3427,(R (R Z7237 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3726,(R Z7567 u92 92),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,Z4690,Z1076,Z1076⟩,⟨(R (R Z2079 u102 102) u103 103),(R (R (R Z5660 u38 38) u102 102) u103 103),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u117 Z2784 117),(R Z6502 u92 92),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3884,(R Z7788 u47 47),(R u4 Z345 4)⟩,⟨Z1224,Z5167,Z1224,Z1224⟩,⟨Z2264,(R Z5734 u103 103),Z2264,Z2264⟩,⟨(R u121 Z2944 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4292,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1471,Z5285,Z1471,Z1471⟩,⟨Z2484,Z5838,Z2484,Z2484⟩,⟨(R Z3180 u64 64),(R (R Z7030 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z859,(R Z4528 u103 103),Z859,Z859⟩,⟨Z1794,Z5405,Z1794,Z1794⟩,⟨Z2678,Z6178,Z2678,Z2678⟩,⟨Z3503,(R Z7304 u47 47),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3763,(R Z7650 u94 94),(R u68 Z160 68)⟩,⟨Z1115,Z5066,Z1115,Z1115⟩,⟨Z2141,(R (R Z5676 u38 38) u102 102),Z2141,Z2141⟩,⟨(R u117 Z2834 117),(R (R Z6600 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z387,Z4166,(R (R Z7832 u64 64) u128 128),Z387⟩,⟨(R u121 Z1279 121),Z5190,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2294 u106 106),(R Z5764 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2977 121),Z6902,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4398,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1568,Z5309,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5864,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3258 u128 128),(R (R Z7106 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z915,(R Z4566 u106 106),Z915,Z915⟩,⟨(R u4 Z1836 4),(R (R Z5529 u38 38) u102 102),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2704,(R Z6254 u94 94),Z2704,Z2704⟩,⟨Z3564,(R Z7401 u94 94),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R (R Z7482 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),Z4608,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1893 u38 38),Z5557,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u53 Z2731 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3827,(R Z7712 u92 92),(R u65 Z207 65)⟩,⟨Z1160,Z5111,Z1160,Z1160⟩,⟨Z2217,(R (R Z5696 u38 38) u102 102),Z2217,Z2217⟩,⟨(R Z2907 u128 128),(R (R Z6700 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z461 u14 14),Z4221,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1339 u94 94),(R (R (R Z5248 u38 38) u102 102) u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2354,(R Z5788 u106 106),Z2354,Z2354⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6951,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4484 u38 38) u102 102),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u1 Z1666 1),(R (R Z5361 u38 38) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2611,Z6042,Z2611,Z2611⟩,⟨Z3378,Z7173,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3706,(R (R (R Z7521 u64 64) u92 92) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),Z4676,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2039,Z5582,Z2039,Z2039⟩,⟨(R u117 Z2751 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u15 Z295 15),Z3868,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u15 Z295 15)⟩,⟨Z1192,(R Z5141 u103 103),Z1192,Z1192⟩,⟨Z2241,(R (R Z5715 u103 103) u106 106),Z2241,Z2241⟩,⟨(R u121 Z2930 121),Z6779,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4265 u38 38) u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1410,(R Z5265 u103 103),Z1410,Z1410⟩,⟨(R (R Z2453 u79 79) u103 103),Z5821,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3105,Z7001,Z3105,Z3105⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4504 u38 38) u102 102),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5391,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2663,Z6114,Z2663,Z2663⟩,⟨Z3470,(R Z7262 u47 47),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3733,(R (R (R Z7587 u64 64) u92 92) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,Z4702,Z1088,Z1088⟩,⟨Z2083,(R (R (R Z5664 u38 38) u102 102) u106 106),Z2083,Z2083⟩,⟨Z2806,(R (R (R Z6530 u64 64) u92 92) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z3926 u38 38) u102 102),(R Z7794 u47 47),(R u4 Z352 4)⟩,⟨Z1235,Z5172,Z1235,Z1235⟩,⟨Z2273,(R Z5739 u103 103),Z2273,Z2273⟩,⟨(R u57 Z2948 57),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z611 15),Z4302,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1487,Z5290,Z1487,Z1487⟩,⟨Z2491,Z5845,Z2491,Z2491⟩,⟨(R Z3205 u128 128),(R (R Z7036 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z882,(R Z4534 u103 103),Z882,Z882⟩,⟨(R Z1814 u103 103),Z5410,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2684,Z6210,Z2684,Z2684⟩,⟨Z3534,(R (R Z7342 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3780,(R (R Z7666 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1125,(R (R Z5076 u38 38) u102 102),Z1125,Z1125⟩,⟨Z2151,(R (R Z5680 u38 38) u102 102),Z2151,Z2151⟩,⟨(R u117 Z2847 117),Z6638,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4174,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1290,(R (R Z5196 u38 38) u102 102),Z1290,Z1290⟩,⟨(R Z2319 u47 47),(R Z5772 u106 106),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z2999,(R Z6914 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z685 78),Z4410,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 Z1581 96),(R Z5329 u103 103),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2560,Z5962,Z2560,Z2560⟩,⟨Z3321,(R (R (R Z7127 u64 64) u92 92) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z930,(R Z4579 u106 106),Z930,Z930⟩,⟨(R u68 Z1851 68),(R Z5535 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2709,(R Z6284 u47 47),Z2709,Z2709⟩,⟨Z3582,(R Z7420 u47 47),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R (R Z7488 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),Z4615,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1978,Z5563,Z1978,Z1978⟩,⟨(R u117 Z2737 117),(R Z6358 u92 92),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3831,(R (R (R Z7729 u64 64) u92 92) u128 128),(R u65 Z214 65)⟩,⟨Z1165,(R (R (R Z5127 u38 38) u102 102) u103 103),Z1165,Z1165⟩,⟨Z2222,(R (R Z5700 u38 38) u102 102),Z2222,Z2222⟩,⟨(R Z2911 u128 128),(R (R (R Z6708 u47 47) u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u78 Z478 78),Z4230,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 Z1381 91),(R (R Z5252 u38 38) u102 102),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u78 Z2384 78),Z5796,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3073 u64 64),(R Z6960 u92 92),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4490 u38 38) u102 102),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u65 Z1694 65),(R Z5371 u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2633,(R Z6062 u94 94),Z2633,Z2633⟩,⟨Z3413,Z7193,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3712,(R (R (R Z7530 u64 64) u94 94) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),Z4680,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2052 u38 38),Z5586,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u53 Z2755 53),Z6466,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3876,(R (R (R Z7765 u64 64) u94 94) u128 128),(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1210 96),(R Z5154 u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2245,(R Z5720 u103 103),Z2245,Z2245⟩,⟨(R u121 Z2934 121),Z6791,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4274 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1418 u27 27),(R Z5273 u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2469,Z5828,Z2469,Z2469⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7015 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4508 u38 38) u102 102),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1765,Z5395,Z1765,Z1765⟩,⟨Z2668,Z6142,Z2668,Z2668⟩,⟨Z3488,Z7278,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3739,(R (R Z7611 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1096,Z4716,Z1096,Z1096⟩,⟨Z2105,(R (R (R Z5668 u38 38) u102 102) u106 106),Z2105,Z2105⟩,⟨(R u53 Z2810 53),(R Z6549 u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4126,(R (R Z7807 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R u57 Z1254 57),Z5177,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2278,(R Z5750 u103 103),Z2278,Z2278⟩,⟨(R u57 Z2952 57),(R (R Z6877 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z619,(R (R Z4373 u38 38) u102 102),Z619,Z619⟩,⟨(R Z1498 u94 94),Z5296,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2501 u128 128),Z5853,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3211,(R Z7071 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z895,(R Z4545 u103 103),Z895,Z895⟩,⟨Z1818,(R (R (R Z5521 u38 38) u102 102) u103 103),Z1818,Z1818⟩,⟨Z2693,Z6226,Z2693,Z2693⟩,⟨Z3542,(R Z7367 u47 47),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3786,(R Z7682 u47 47),(R u68 Z168 68)⟩,⟨Z1129,Z5081,Z1129,Z1129⟩,⟨Z2159,(R (R Z5684 u38 38) u102 102),Z2159,Z2159⟩,⟨(R Z2880 u64 64),(R (R Z6652 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4182,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1299,Z5206,Z1299,Z1299⟩,⟨Z2326,(R Z5776 u106 106),Z2326,Z2326⟩,⟨(R u57 Z3010 57),(R Z6929 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z693 78),(R (R (R Z4470 u38 38) u102 102) u103 103),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1588 96),Z5334,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2582,Z5978,Z2582,Z2582⟩,⟨Z3337,(R (R Z7134 u47 47) u94 94),Z3337,Z3337⟩⟩,⟨⟨(R Z942 u27 27),(R Z4583 u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1859 68),(R Z5540 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2715,Z6294,Z2715,Z2715⟩,⟨Z3589,(R (R Z7441 u47 47) u92 92),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33820 ok33820)
