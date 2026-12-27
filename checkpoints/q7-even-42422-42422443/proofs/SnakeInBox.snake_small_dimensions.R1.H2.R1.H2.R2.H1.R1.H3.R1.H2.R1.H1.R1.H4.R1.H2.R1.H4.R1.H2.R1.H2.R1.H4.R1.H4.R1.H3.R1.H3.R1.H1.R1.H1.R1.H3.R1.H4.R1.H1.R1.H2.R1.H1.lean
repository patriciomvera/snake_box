import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s38605 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1148555360443678910) (lf 990895281644732430) (lf 90117)) (node (lf 88521357615255) (lf 1035922481221517356) (lf 8117450199120411656248) (lf 88521357615255)) (node (lf 8523341855) (lf 837756397210255390) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 9371981930616901648462) (lf 8523604055) (lf 8523604055))) (node (node (lf 1646745) (lf 3309863) (lf 855765299369590804) (lf 1646745)) (node (lf 1035923583082487942) (lf 954865381221548037) (lf 120960238452816) (lf 1035923583082487942)) (node (lf 4899528773) (lf 927836086473424940) (lf 4899528773) (lf 4899528773)) (node (lf 128108608659625) (lf 1022438071759241238) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10805715087) (lf 3277145) (lf 7010555466210603302938) (lf 10805715087)) (node (lf 8707709976289488486564) (lf 1144040758250029158) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071971074416656582) (lf 131953475846196) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8523735087) (lf 16846094424) (lf 8523735087) (lf 8523735087))) (node (node (lf 5973155865) (lf 86870478536732) (lf 936836689732173856) (lf 5973155865)) (node (lf 1482805) (lf 963883575726948380) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 138554572243056) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 101164465455116) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1138823) (lf 3227913) (lf 114358739402766) (lf 1138823)) (node (lf 1318945) (lf 1080959577006932014) (lf 13289095238) (lf 1318945)) (node (lf 4228259873) (lf 8412643126002923978782) (lf 4228259873) (lf 4228259873)) (node (lf 14765719712) (lf 8855473100950141190230) (lf 14765719712) (lf 14765719712))) (node (node (lf 13624369291) (lf 3211577) (lf 7231817313704694988822) (lf 13624369291)) (node (lf 15637749927) (lf 125353251864652) (lf 15637749927) (lf 15637749927)) (node (lf 15638012101) (lf 9298122878036193493036) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 124805307940896) (lf 909411) (lf 909411))) (node (node (lf 10403094675) (lf 3424613) (lf 1044938477978583066) (lf 10403094675)) (node (lf 91277957943850287122137102) (lf 1035914782559158300) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132505178595529) (lf 8412670159695316156468) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695761) (lf 639588119208902668) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1946378251) (lf 116557158711324) (lf 107763145932836) (lf 1946378251)) (node (lf 101716973625493) (lf 1144031961552699420) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 8412670162993851039802) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 936825694615896076) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1155205) (lf 3227925) (lf 846761402273316884) (lf 1155205)) (node (lf 12013838499) (lf 1135006071070359604) (lf 972881979425620030) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 9371972897029367824414) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598382910851810972958756) (lf 1022438071088152588) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 1171471) (lf 3260741) (lf 91269531746326) (lf 1171471)) (node (lf 3959775267) (lf 1144027563976278094) (lf 3959775267) (lf 3959775267)) (node (lf 42336231399437) (lf 125356003328046) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859755) (lf 96763667791920) (lf 1859755) (lf 1859755))) (node (node (lf 83418980840614172431630340) (lf 3375473) (lf 10335535130) (lf 83418980840614172431630340)) (node (lf 8781505959783715618958) (lf 12080021532) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 131953878499386) (lf 14430134419) (lf 14430134419)) (node (lf 8892402629997261095088) (lf 5903651734897633214476) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 51129237069845) (lf 10604290078) (lf 891803991993270310) (lf 51129237069845)) (node (lf 1414164371814629418) (lf 7600833264370896437278) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14564384969) (lf 1144027563506122828) (lf 14564384969) (lf 14564384969)) (node (lf 16443449529) (lf 7305586271203111387150) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 598041) (lf 3490077) (lf 7231862348601457147924) (lf 598041)) (node (lf 125905692598437) (lf 15435874309) (lf 13154107460) (lf 125905692598437)) (node (lf 56630687948871) (lf 8486313016404165951532) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777063) (lf 1022401787740766228) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7600770206283894702214) (lf 3211601) (lf 114359276273686) (lf 7600770206283894702214)) (node (lf 11068262641749675245580) (lf 1035945570965700694) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 61029271347279) (lf 9298086850338686091310) (lf 61029271347279) (lf 61029271347279)) (node (lf 16175177957) (lf 124807723860036) (lf 16175177957) (lf 16175177957))) (node (node (lf 118208171532435) (lf 3219847) (lf 855787294031331360) (lf 118208171532435)) (node (lf 1080961229026328744) (lf 17046683676) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 119311307530389) (lf 117661971955796) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056437) (lf 846766899294666764) (lf 2056437) (lf 2056437))) (node (node (lf 34636831121431) (lf 1144001175831429150) (lf 8117450194722365145136) (lf 34636831121431)) (node (lf 9224227823600260169882) (lf 7896017198347805163550) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1558296054108602394) (lf 7896161339924160348238) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 1711436585663037532) (lf 87970459942926) (lf 1711436585663037532) (lf 1711436585663037532))))) (node (node (node (node (lf 155655) (lf 3162371) (lf 8117423154432903200782) (lf 155655)) (node (lf 105014166282391) (lf 1144008871808172039) (lf 12348801080) (lf 105014166282391)) (node (lf 69823216607263) (lf 8412553054010376405022) (lf 69823216607263) (lf 69823216607263)) (node (lf 8523603999) (lf 8412679184486756958292) (lf 8523603999) (lf 8523603999))) (node (node (lf 1812045835) (lf 3440941) (lf 107762072190996) (lf 1812045835)) (node (lf 3288670247) (lf 1035930177802911802) (lf 120960775323736) (lf 3288670247)) (node (lf 5436416069) (lf 7822347323339725979692) (lf 5436416069) (lf 5436416069)) (node (lf 16175145189) (lf 1022405086678351898) (lf 16175145189) (lf 16175145189))) (node (node (lf 11879456909) (lf 3391835) (lf 8117360110635189665818) (lf 11879456909)) (node (lf 8707709976289488437388) (lf 1144052852743716988) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071971074416623758) (lf 9371783757939645825076) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16175194319) (lf 16846127196) (lf 16175194319) (lf 16175194319))) (node (node (lf 14563877015) (lf 98959536390149) (lf 10738188320) (lf 14563877015)) (node (lf 64324987297813) (lf 1135020364117164060) (lf 64324987297813) (lf 64324987297813)) (node (lf 52232775720983) (lf 954865381221695546) (lf 52232775720983) (lf 52232775720983)) (node (lf 7852564533) (lf 990895281510514700) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1204363) (lf 3195149) (lf 120955809267726) (lf 1204363)) (node (lf 2214846481) (lf 12080685108) (lf 118759873036376) (lf 2214846481)) (node (lf 175926021586976) (lf 9371873817837565493278) (lf 175926021586976) (lf 175926021586976)) (node (lf 827491) (lf 9372026971011221946454) (lf 827491) (lf 827491))) (node (node (lf 24740957921293) (lf 3391803) (lf 84672461881366) (lf 24740957921293)) (node (lf 12416589993) (lf 138547391594572) (lf 12416589993) (lf 12416589993)) (node (lf 8560262142083443769540) (lf 9298239971626505338924) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 614443) (lf 1022408385884373028) (lf 614443) (lf 614443))) (node (node (lf 12013723795) (lf 3424615) (lf 7674701303260138422298) (lf 12013723795)) (node (lf 97318524477583) (lf 783720896249823260) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948553) (lf 8855401024664405458996) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510795824) (lf 7010429357724455305228) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 102815008776339) (lf 125353251864604) (lf 120957285662756) (lf 102815008776339)) (node (lf 6936804533563976614036) (lf 1144039658134208540) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 8855401027962940342330) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1684415537855905878) (lf 120955675049996) (lf 1684415537855905878) (lf 1684415537855905878)))) (node (node (node (lf 122887) (lf 3162391) (lf 8117261028144852451348) (lf 122887)) (node (lf 29140078338083) (lf 12483338298) (lf 12751454270) (lf 29140078338083)) (node (lf 55530505183301) (lf 9372026940224896368670) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307497435301) (lf 1022399588314824718) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81604190059559036492267526) (lf 3260743) (lf 891816090379272214) (lf 81604190059559036492267526)) (node (lf 12550774955) (lf 963886877416013908) (lf 12550774955) (lf 12550774955)) (node (lf 51132727140365) (lf 139649654702126) (lf 51132727140365) (lf 51132727140365)) (node (lf 9224444023323630321834) (lf 15235219512) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 954846693886673028) (lf 3482023) (lf 90170691190816) (lf 954846693886673028)) (node (lf 62125695688749) (lf 1035926877187244060) (lf 62125695688749) (lf 62125695688749)) (node (lf 51133264076869) (lf 14227767372) (lf 51133264076869) (lf 51133264076869)) (node (lf 974965) (lf 7674539165976971395084) (lf 974965) (lf 974965))) (node (node (lf 51129505521677) (lf 954849988058529797) (lf 120957419880486) (lf 51129505521677)) (node (lf 11584834533905444192282) (lf 6641611579735509680158) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14564384921) (lf 1135023662652096588) (lf 14564384921) (lf 14564384921)) (node (lf 135256306548920) (lf 5903651735997144842254) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 1187975) (lf 3211553) (lf 7674638249566820237332) (lf 1187975)) (node (lf 8412490009117514285188) (lf 16107217008) (lf 936857580453101638) (lf 8412490009117514285188)) (node (lf 118211393167559) (lf 113261241024556) (lf 118211393167559) (lf 118211393167559)) (node (lf 135805189808295) (lf 1022425976996937748) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187857) (lf 3342673) (lf 10067099670) (lf 1187857)) (node (lf 11068532859376786243596) (lf 1144031961552699399) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100949364644900102929465414) (lf 8486466139891008454702) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676909) (lf 1022435875957178438) (lf 15906676909) (lf 15906676909))) (node (node (lf 963857191877664902) (lf 3441021) (lf 103364831199264) (lf 963857191877664902)) (node (lf 1080961228892078224) (lf 963872580610506780) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 121510599237829) (lf 139652204838996) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056439) (lf 846767998806310924) (lf 2056439) (lf 2056439))) (node (node (lf 52231030448159) (lf 810742499852582956) (lf 108863462883376) (lf 52231030448159)) (node (lf 139100905971885) (lf 9297969747952281223198) (lf 139100905971885) (lf 139100905971885)) (node (lf 8389369941) (lf 9298113889528636407886) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054703836) (lf 7674593210272011567118) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 548875) (lf 3326211) (lf 7674728318260832927758) (lf 548875)) (node (lf 105014032031887) (lf 11678048302) (lf 12752224318) (lf 105014032031887)) (node (lf 140200551768223) (lf 9371783745845017919518) (lf 140200551768223) (lf 140200551768223)) (node (lf 69825364353055) (lf 9371972926716181774420) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 9597722763) (lf 3359023) (lf 118757188632596) (lf 9597722763)) (node (lf 3825541157) (lf 1135009369605242938) (lf 127558113624156) (lf 3825541157)) (node (lf 7047094345) (lf 9298086849239174463532) (lf 7047094345) (lf 7047094345)) (node (lf 15638241449) (lf 1022438072027676698) (lf 15638241449) (lf 15638241449))) (node (node (lf 14027202705) (lf 3539291) (lf 828747000140202010) (lf 14027202705)) (node (lf 34637904994343) (lf 810734797835190300) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523155985) (lf 1080962874132234292) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040911023) (lf 16846225512) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416458905) (lf 229383) (lf 8117360116132747804708) (lf 12416458905)) (node (lf 11363716797751741415444) (lf 1035944469373550620) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 103367511432038939215151126) (lf 1135009369000869946) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007253) (lf 8117423153333391573004) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1597587) (lf 3326221) (lf 6789077440436839301140) (lf 1597587)) (node (lf 10805829785) (lf 98964972601396) (lf 127555966140510) (lf 10805829785)) (node (lf 4765294659) (lf 9298113863140357341214) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 9372081021903331885156) (lf 1892579) (lf 1892579))) (node (node (lf 80999653353768227677749252) (lf 3522875) (lf 7010483406417541988374) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 963883575726948357) (lf 1400875) (lf 1400875)) (node (lf 630859) (lf 810743595539005486) (lf 630859) (lf 630859)) (node (lf 2056429) (lf 15235055652) (lf 2056429) (lf 2056429))) (node (node (lf 7748434236364146507923) (lf 3260777) (lf 7305793443383040573466) (lf 7748434236364146507923)) (node (lf 131403519221903) (lf 927836086473162780) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 9372026952319524274228) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074417) (lf 8117234002149041668108) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 102265185853586) (lf 131950321729564) (lf 8560081975002093977638) (lf 102265185853586)) (node (lf 9002857884217955877012) (lf 1135039055815114780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106603593) (lf 9371972912422530613306) (lf 48934106603593) (lf 48934106603593)) (node (lf 17114783975) (lf 6493920524759159963662) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1171591) (lf 3293463) (lf 6789122476433113088020) (lf 1171591)) (node (lf 88253503491431971867082756) (lf 13825515598) (lf 8560181070686570725444) (lf 88253503491431971867082756)) (node (lf 97926681115941660810297348) (lf 783720898263105580) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003056068993060733092) (lf 1022413881966198798) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 96217938927759) (lf 3457357) (lf 12617695254) (lf 96217938927759)) (node (lf 11745452171) (lf 1080980466318344197) (lf 11745452171) (lf 11745452171)) (node (lf 100344237589254090412032012) (lf 9371783754641110941742) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584194637) (lf 1859772) (lf 7584194637) (lf 7584194637))) (node (node (lf 1237015) (lf 3391859) (lf 846773497706709024) (lf 1237015)) (node (lf 91882494582086001678942224) (lf 622620) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 51132995510293) (lf 16912449612) (lf 51132995510293) (lf 51132995510293)) (node (lf 974947) (lf 84671790792716) (lf 974947) (lf 974947))) (node (node (lf 10478164980977407000588) (lf 1035914784640122910) (lf 101166881374256) (lf 10478164980977407000588)) (node (lf 103916399648923) (lf 7600842271570151194654) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368537) (lf 1135024762163740748) (lf 14564368537) (lf 14564368537)) (node (lf 2072827) (lf 8117261024846317568014) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1187973) (lf 3178789) (lf 101165002326036) (lf 1187973)) (node (lf 56628003282983) (lf 16912523388) (lf 118760544075846) (lf 56628003282983)) (node (lf 127008023044291) (lf 126455380754476) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 15234924564) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957263) (lf 3490133) (lf 7010483408616565243930) (lf 5435957263)) (node (lf 103915728511141) (lf 1080989262411497477) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644899552838074382) (lf 9371972905825460846638) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211047) (lf 16845946950) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214797335) (lf 3359103) (lf 104464342564896) (lf 2214797335)) (node (lf 3959840803) (lf 116553870311452) (lf 3959840803) (lf 3959840803)) (node (lf 121510330671253) (lf 138552827412566) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056419) (lf 7231916387398939181068) (lf 2056419) (lf 2056419))) (node (node (lf 34636696870927) (lf 94563100622853) (lf 118759067680816) (lf 34636696870927)) (node (lf 138551150198956) (lf 113260301500446) (lf 138551150198956) (lf 138551150198956)) (node (lf 8389369885) (lf 8855401038958056620110) (lf 8389369885) (lf 8389369885)) (node (lf 9335178535360133824700) (lf 7305703364793423233038) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 8117459183229922230286) (lf 1138821)) (node (lf 855771900802187414) (lf 954858784151683077) (lf 13154877508) (lf 855771900802187414)) (node (lf 1144019321196232862) (lf 1134993975838081054) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 14832771233) (lf 9372081013107238862932) (lf 14832771233) (lf 14832771233))) (node (node (lf 10403045515) (lf 3375413) (lf 127553281785876) (lf 10403045515)) (node (lf 7046897705) (lf 116553870311429) (lf 7046897705) (lf 7046897705)) (node (lf 14564270279) (lf 8855392013067104190508) (lf 14564270279) (lf 14564270279)) (node (lf 909421) (lf 16845586458) (lf 909421) (lf 909421))) (node (node (lf 1812111379) (lf 3342687) (lf 936852086921494554) (lf 1812111379)) (node (lf 34637770743823) (lf 927828389891653660) (lf 34637770743823) (lf 34637770743823)) (node (lf 101553901283135817486237712) (lf 8412643138097551884340) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9372026984762097385646) (lf 7010402336126691033100) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1269787) (lf 9060319260) (lf 12617809956) (lf 1269787)) (node (lf 103915996995749) (lf 1026938369496236060) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804250415303) (lf 8855364999165921312826) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549813) (lf 882782499087351820) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 106501) (lf 3260687) (lf 8117243013746342936596) (lf 106501)) (node (lf 2885984291) (lf 1026919677798285319) (lf 107764890763326) (lf 2885984291)) (node (lf 14161584323) (lf 9298122870339612098590) (lf 14161584323) (lf 14161584323)) (node (lf 59930430971941) (lf 1022405085738827788) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 774698310208405636) (lf 3522881) (lf 720658410059857942) (lf 774698310208405636)) (node (lf 3020251147) (lf 1080977169192976462) (lf 3020251147) (lf 3020251147)) (node (lf 13893197963) (lf 11677564974) (lf 13893197963) (lf 13893197963)) (node (lf 2056431) (lf 15235072038) (lf 2056431) (lf 2056431))) (node (node (lf 29139004497941) (lf 3457387) (lf 972862188216320026) (lf 29139004497941)) (node (lf 7010555477762724118670) (lf 1080958476085461020) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430150867) (lf 116560715481146) (lf 14430150867) (lf 14430150867)) (node (lf 132507057660081) (lf 6493929530858903093260) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 18143888236565) (lf 774706006252159006) (lf 103365233852454) (lf 18143888236565)) (node (lf 12416622761) (lf 6641602572536254922782) (lf 12416622761) (lf 12416622761)) (node (lf 1549287205854838808) (lf 963883575726948428) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16577798329) (lf 81373390077966) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 204807) (lf 3277083) (lf 7969714097152671875092) (lf 204807)) (node (lf 99517413499043) (lf 14362386518) (lf 114362363281476) (lf 99517413499043)) (node (lf 8412670170696942895236) (lf 9297942734051098345516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118798918) (lf 1022438071222370318) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 113810124955787) (lf 3440975) (lf 107762206408726) (lf 113810124955787)) (node (lf 26941055131661) (lf 1144030862041055237) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 7822347324439237607470) (lf 1695823) (lf 1695823)) (node (lf 7315693613) (lf 15235268670) (lf 7315693613) (lf 7315693613))) (node (node (lf 10256777027746147745798) (lf 3252619) (lf 792721501656055840) (lf 10256777027746147745798)) (node (lf 132503030849681) (lf 15301640220) (lf 132503030849681) (lf 132503030849681)) (node (lf 102762974708232082422267924) (lf 125358150811726) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 811059) (lf 7674566187574735667212) (lf 811059) (lf 811059))) (node (node (lf 18144022454287) (lf 1080950781048127518) (lf 8117423173124600873008) (lf 18144022454287)) (node (lf 9224227824150620029098) (lf 6862999530218191224862) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6375956507) (lf 1144039658134208588) (lf 6375956507) (lf 6375956507)) (node (lf 1711436585663037532) (lf 7010483402019495477262) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1253521) (lf 3309861) (lf 990895282047385620) (lf 1253521)) (node (lf 127005338427555) (lf 17046683655) (lf 127556637229126) (lf 127005338427555)) (node (lf 8486466154191170060422) (lf 837764093791649836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282128667113555558440) (lf 1022405086409916438) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3288604689) (lf 3490135) (lf 720660609083113498) (lf 3288604689)) (node (lf 130304812916909) (lf 1144039658738401380) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858267791) (lf 9298239972726016966702) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735143) (lf 15235416144) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825410069) (lf 3473791) (lf 107762877497376) (lf 3825410069)) (node (lf 12148170899) (lf 131948912148508) (lf 12148170899) (lf 12148170899)) (node (lf 8117540287063797563540) (lf 138553766936676) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1859763) (lf 792710506539778060) (lf 1859763) (lf 1859763))) (node (node (lf 52228882882575) (lf 954857687928700972) (lf 127555160834096) (lf 52228882882575)) (node (lf 4228341791) (lf 126454441230366) (lf 4228341791) (lf 4228341791)) (node (lf 68725718491165) (lf 8855464089352839921742) (lf 68725718491165) (lf 68725718491165)) (node (lf 1720444884563509310) (lf 96766553096206) (lf 1720444884563509310) (lf 1720444884563509310)))))) (node (node (node (node (node (lf 155653) (lf 140204511772862) (lf 103363623239694) (lf 155653)) (node (lf 88521357615247) (lf 1080958477495304236) (lf 114361557975096) (lf 88521357615247)) (node (lf 34638576082975) (lf 7600896314765679738910) (lf 34638576082975) (lf 34638576082975)) (node (lf 6376054815) (lf 9298239990318203011150) (lf 6376054815) (lf 6376054815))) (node (node (lf 1646761) (lf 3326247) (lf 104463537258516) (lf 1646761)) (node (lf 1035923583015338118) (lf 954865384510095418) (lf 13959413840) (lf 1035923583015338118)) (node (lf 5436416071) (lf 954857684640301100) (lf 5436416071) (lf 5436416071)) (node (lf 16175145191) (lf 124804636852246) (lf 16175145191) (lf 16175145191))) (node (node (lf 11879456911) (lf 3293529) (lf 7231916395095520575514) (lf 11879456911)) (node (lf 8707655931444491223180) (lf 1135039056419192944) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 936862535504150670) (lf 138550545711156) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7449731119) (lf 120952923603036) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268893333) (lf 94566925828124) (lf 114359947362336) (lf 10268893333)) (node (lf 29140480991253) (lf 1026933971449659420) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232775721043) (lf 139654083887216) (lf 52232775721043) (lf 52232775721043)) (node (lf 8389566549) (lf 855787292689154060) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1204359) (lf 3260681) (lf 972855591146553358) (lf 1204359)) (node (lf 18144022470673) (lf 1135002772535476270) (lf 114361826525264) (lf 18144022470673)) (node (lf 3825606689) (lf 8486430102297896402974) (lf 3825606689) (lf 3825606689)) (node (lf 14765654176) (lf 9298194958719975735382) (lf 14765654176) (lf 14765654176))) (node (node (lf 7453250302387237781643) (lf 3277113) (lf 7305604289999667413014) (lf 7453250302387237781643)) (node (lf 11879653541) (lf 126452763508812) (lf 11879653541) (lf 11879653541)) (node (lf 14564335817) (lf 9371909854331165917228) (lf 14564335817) (lf 14564335817)) (node (lf 909387) (lf 137999447474208) (lf 909387) (lf 909387))) (node (node (lf 12013707411) (lf 3457381) (lf 12617728026) (lf 12013707411)) (node (lf 105015240155307) (lf 1080950779503951900) (lf 105015240155307) (lf 105015240155307)) (node (lf 16174948559) (lf 8855392017465150701620) (lf 16174948559) (lf 16174948559)) (node (lf 62129454063665) (lf 6051198665889813790732) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3959660571) (lf 116553869918215) (lf 7674737337554715590692) (lf 3959660571)) (node (lf 134702591025317) (lf 1035953265466703900) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108004270019068102) (lf 8855392020763685584954) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8523800679) (lf 114358605185036) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1220741) (lf 3277077) (lf 7010456383720266088468) (lf 1220741)) (node (lf 12013854883) (lf 1144013269854748677) (lf 118760007204926) (lf 12013854883)) (node (lf 1613893) (lf 8855473070163815612446) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 124803965763596) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 43432789811215) (lf 3342661) (lf 8117360108436166410262) (lf 43432789811215)) (node (lf 3959775243) (lf 1144027563506122759) (lf 3959775243) (lf 3959775243)) (node (lf 51132458688525) (lf 126455514972206) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056395) (lf 11811971120) (lf 2056395) (lf 2056395))) (node (node (lf 83418980840616371656237060) (lf 3408241) (lf 127553684439066) (lf 83418980840616371656237060)) (node (lf 8781505959233624260750) (lf 98961147199516) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 963886882651390098) (lf 138550948364346) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1085498367919390896) (lf 6493947545257412608012) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 51129237069837) (lf 10604306462) (lf 108862791794726) (lf 51129237069837)) (node (lf 1414164371814629402) (lf 7822194193255813709854) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1777879) (lf 963886874261880908) (lf 1777879) (lf 1777879)) (node (lf 15638143161) (lf 8117243010447808053262) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 598057) (lf 3522845) (lf 90169885884436) (lf 598057)) (node (lf 125906229469349) (lf 15436128358) (lf 127556503011396) (lf 125906229469349)) (node (lf 98530627489893313900199942) (lf 9371756731943835041836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805324288199) (lf 1022405086275698708) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7600842263877932630150) (lf 3244369) (lf 118757322850326) (lf 7600842263877932630150)) (node (lf 11068532859376786292772) (lf 1080981567239487574) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232238784527) (lf 9371873826633658515502) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980517101) (lf 15235317828) (lf 16980517101) (lf 16980517101))) (node (node (lf 711652314142883974) (lf 3375485) (lf 882808891795603488) (lf 711652314142883974)) (node (lf 8855234388183685070992) (lf 102259682131996) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 121510330785989) (lf 125358553464916) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007267) (lf 7674584201973245181964) (lf 2007267) (lf 2007267))) (node (node (lf 52229017165847) (lf 783720902088310828) (lf 107763951239216) (lf 52229017165847)) (node (lf 103916399665325) (lf 8412526032412612132894) (lf 103916399665325) (lf 103916399665325)) (node (lf 1558297153620230170) (lf 8412670173988967317582) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 1711436585663037532) (lf 7674584203072756809742) (lf 1711436585663037532) (lf 1711436585663037532))))) (node (node (node (node (lf 548871) (lf 3227907) (lf 855762000834707470) (lf 548871)) (node (lf 105014166282383) (lf 1144008872412823596) (lf 882809993186279486) (lf 105014166282383)) (node (lf 105015911243935) (lf 8486340030305348829214) (lf 105015911243935) (lf 105015911243935)) (node (lf 69825364418639) (lf 8855401042256591503444) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 2885787659) (lf 3457325) (lf 891794096388620308) (lf 2885787659)) (node (lf 3825541159) (lf 1035930177937129530) (lf 14496284760) (lf 3825541159)) (node (lf 5973286981) (lf 7896134299634698403884) (lf 5973286981) (lf 5973286981)) (node (lf 132506789388489) (lf 1130491477735243802) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14026940557) (lf 3440987) (lf 792718203121172506) (lf 14026940557)) (node (lf 1433647) (lf 1144052852877934716) (lf 1433647) (lf 1433647)) (node (lf 1071970524325265550) (lf 927840484519936052) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175194287) (lf 1859678) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805780629) (lf 98964972404764) (lf 127554087092256) (lf 10805780629)) (node (lf 11363716797751741530148) (lf 1144027563506122780) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 48934106488855) (lf 963872580610654266) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852433461) (lf 103363489021964) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1335435) (lf 3244301) (lf 9530228750) (lf 1335435)) (node (lf 2214830105) (lf 837768490630152197) (lf 14497054808) (lf 2214830105)) (node (lf 1441185969377509408) (lf 7896161313535881281566) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 843875) (lf 9372081014206750490710) (lf 843875) (lf 843875))) (node (node (lf 42333143965709) (lf 3440955) (lf 6493974572352735019030) (lf 42333143965709)) (node (lf 15637815465) (lf 138547525812300) (lf 15637815465) (lf 15637815465)) (node (lf 1663051) (lf 9372026947921477763116) (lf 1663051) (lf 1663051)) (node (lf 13355938164704931299370) (lf 1022424878559035428) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 14161207443) (lf 3457383) (lf 7969849208440028119066) (lf 14161207443)) (node (lf 131403519221927) (lf 11543085084) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948497) (lf 9371909858729212428340) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488242360368) (lf 7231790286609372577804) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 102815008776331) (lf 126452763508764) (lf 11006623780) (lf 102815008776331)) (node (lf 9002857885867424759972) (lf 1080990361923141660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108004270018969750) (lf 9298122885732774887482) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2089207) (lf 9396011020) (lf 2089207) (lf 2089207)))) (node (node (node (lf 188423) (lf 3211543) (lf 693635712783958036) (lf 188423)) (node (lf 55528894275619) (lf 12483354682) (lf 127556100358206) (lf 55528894275619)) (node (lf 55531042054213) (lf 9372080983420424912926) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229124) (lf 1022401787338113038) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 81605370651179753903570950) (lf 3342663) (lf 972880883672088598) (lf 81605370651179753903570950)) (node (lf 11611234443) (lf 963886877550231636) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 837765193303277614) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 16845832248) (lf 1941613) (lf 1941613))) (node (node (lf 7822230218758660702340) (lf 3506545) (lf 6494001599448057430048) (lf 7822230218758660702340)) (node (lf 7583703087) (lf 1080962874132037660) (lf 7583703087) (lf 7583703087)) (node (lf 51133264076821) (lf 14362001484) (lf 51133264076821) (lf 51133264076821)) (node (lf 958563) (lf 7969687071156861091852) (lf 958563) (lf 958563))) (node (node (lf 51129237020685) (lf 954849991481524254) (lf 11140841510) (lf 51129237020685)) (node (lf 105016045559987) (lf 95668115193886) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564368585) (lf 1144030862041055308) (lf 14564368585) (lf 14564368585)) (node (lf 1108019664322756792) (lf 6493947546356924235790) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1253511) (lf 3244321) (lf 8117360107336654782484) (lf 1253511)) (node (lf 8412526037914533249156) (lf 16107044871) (lf 8560226107782356140102) (lf 8412526037914533249156)) (node (lf 127007486189767) (lf 116559775957036) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266394310) (lf 1022431474555158548) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1140973581) (lf 3375445) (lf 127553416003606) (lf 1140973581)) (node (lf 97318390292645) (lf 1144031962157006934) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364581849158054887438) (lf 8855401021365870575662) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980484269) (lf 1022438074980466758) (lf 16980484269) (lf 16980484269))) (node (node (lf 963857191810515078) (lf 3473789) (lf 12617777184) (lf 963857191810515078)) (node (lf 1466419) (lf 1080966172666970140) (lf 1466419) (lf 1466419)) (node (lf 121510599237781) (lf 125358687682646) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023651) (lf 7674593209172499939340) (lf 2023651) (lf 2023651))) (node (node (lf 17044242358287) (lf 11543085061) (lf 8117504237917893689392) (lf 17044242358287)) (node (lf 103916332548268) (lf 9371756724247253647390) (lf 103916332548268) (lf 103916332548268)) (node (lf 6241820701) (lf 9371900865823608832078) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054703804) (lf 8117315068041846112270) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 882783598598979598) (lf 286739)) (node (lf 105014031999119) (lf 837765197128482862) (lf 972885284268736580) (lf 105014031999119)) (node (lf 105015844126878) (lf 927828389892030494) (lf 105015844126878) (lf 105015844126878)) (node (lf 12913288357382309134366) (lf 8855473099850629562452) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 10403029131) (lf 3408175) (lf 990873288190951444) (lf 10403029131)) (node (lf 7046766629) (lf 1144016568860000314) (lf 15570108510) (lf 7046766629)) (node (lf 7047159881) (lf 9371873825534146887724) (lf 7047159881) (lf 7047159881)) (node (lf 16175145161) (lf 124804905287706) (lf 16175145161) (lf 16175145161))) (node (node (lf 7674638256168252850316) (lf 3162463) (lf 101165404979226) (lf 7674638256168252850316)) (node (lf 26941189316623) (lf 10603446300) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434569) (lf 1144013269854945332) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718415) (lf 5460875833932270125068) (lf 17114718415) (lf 17114718415))) (node (node (lf 14563942553) (lf 1105948) (lf 96768029491236) (lf 14563942553)) (node (lf 103916265447603) (lf 1080980466318344220) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038389123694614) (lf 1144016568389828666) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007221) (lf 855760901323079692) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1597603) (lf 3162383) (lf 7010438369321756573716) (lf 1597603)) (node (lf 10805829777) (lf 954862082686615557) (lf 1540190) (lf 10805829777)) (node (lf 97322144410151951708749891) (lf 9371900839435329765406) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1859779) (lf 9298240003512342544486) (lf 1859779) (lf 1859779))) (node (node (lf 81000833945388945089052676) (lf 3350935) (lf 7305631311597431685142) (lf 81000833945388945089052676)) (node (lf 3154485291) (lf 963883579015348302) (lf 3154485291) (lf 3154485291)) (node (lf 5167996939) (lf 7896017207143898185774) (lf 5167996939) (lf 5167996939)) (node (lf 1941707) (lf 16845668388) (lf 1941707) (lf 1941707))) (node (node (lf 1220629) (lf 3309929) (lf 882790195668746266) (lf 1220629)) (node (lf 105015105904783) (lf 954857684640038940) (lf 105015105904783) (lf 105015105904783)) (node (lf 696403) (lf 9372080995515052818484) (lf 696403) (lf 696403)) (node (lf 132507191877809) (lf 666609716973174796) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 102265185853578) (lf 139646432673797) (lf 96768163708966) (lf 102265185853578)) (node (lf 9002857885867424645268) (lf 1144046255204073500) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106603545) (lf 9372026955618059157562) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783959) (lf 7674512145478718750734) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1237127) (lf 3326231) (lf 846764700808249364) (lf 1237127)) (node (lf 88255274414891845003001860) (lf 13825064967) (lf 108864805060676) (lf 88255274414891845003001860)) (node (lf 125908377215173) (lf 7600842279266732589100) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074083391570215076) (lf 1130507969604599822) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 113810124972175) (lf 3490125) (lf 8117423158830949711894) (lf 113810124972175)) (node (lf 12550758563) (lf 1080980467727859796) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114947084) (lf 1080959575597350958) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194605) (lf 2056380) (lf 7584194605) (lf 7584194605))) (node (node (lf 47830836387863) (lf 3424627) (lf 7305703374689027883040) (lf 47830836387863)) (node (lf 97318524526737) (lf 13825064988) (lf 97318524526737) (lf 97318524526737)) (node (lf 102762974726248130400632900) (lf 17046683724) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974931) (lf 6493974566855176880140) (lf 974931) (lf 974931))) (node (node (lf 10478164982626875768844) (lf 1035914782559158279) (lf 990895283926433840) (lf 10478164982626875768844)) (node (lf 103916399583387) (lf 7895990176750040891422) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777865) (lf 1144031961552699468) (lf 1777865) (lf 1777865)) (node (lf 2089211) (lf 693632414249074702) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1253509) (lf 3195173) (lf 855787293226024980) (lf 1253509)) (node (lf 10846892702916925472774) (lf 16912539772) (lf 990900775981645894) (lf 10846892702916925472774)) (node (lf 127008023109831) (lf 131952938975276) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 16845537300) (lf 1908841) (lf 1908841))) (node (node (lf 2214731789) (lf 3408215) (lf 7674566195271317061658) (lf 2214731789)) (node (lf 97318390243469) (lf 1135032459349426276) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300615) (lf 8855473078959908634670) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523751535) (lf 1022435876628267088) (lf 8523751535) (lf 8523751535))) (node (node (lf 3825410071) (lf 3383707) (lf 7305793446681575456800) (lf 3825410071)) (node (lf 3959840787) (lf 117653516156956) (lf 3959840787) (lf 3959840787)) (node (lf 134705007206549) (lf 139652339056726) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056403) (lf 7305703363693911605260) (lf 2056403) (lf 2056403))) (node (node (lf 52228882915343) (lf 94566926090284) (lf 990888681353740336) (lf 52228882915343)) (node (lf 138551150149804) (lf 116558836432926) (lf 138551150149804) (lf 138551150149804)) (node (lf 68725718556749) (lf 9298122896727891165262) (lf 68725718556749) (lf 68725718556749)) (node (lf 2089087) (lf 7674638246268285353998) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 891790797853736974) (lf 1204357)) (node (lf 855771900802187406) (lf 963865986829303854) (lf 972886383780364358) (lf 855771900802187406)) (node (lf 139650795946142) (lf 1144001175227039774) (lf 139650795946142) (lf 139650795946142)) (node (lf 14564335777) (lf 8486529212276024311894) (lf 14564335777) (lf 14564335777))) (node (node (lf 11476787339) (lf 3424565) (lf 5903651740395191353366) (lf 11476787339)) (node (lf 11342766245) (lf 116557158711372) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 9371900847131911159852) (lf 15638012103) (lf 15638012103)) (node (lf 893027) (lf 124807187529760) (lf 893027) (lf 893027))) (node (node (lf 5570207763) (lf 3514795) (lf 972880883940524058) (lf 5570207763)) (node (lf 34637770711055) (lf 954849988058529820) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396716465226540187664) (lf 8855364995867386429492) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1974385) (lf 7305550241306580729868) (lf 1974385) (lf 1974385))) (node (node (lf 32437673631771) (lf 113254932381703) (lf 7674701308757696561188) (lf 32437673631771)) (node (lf 103915996995733) (lf 1035945568885194780) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441649815) (lf 9298086856935755857978) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547861) (lf 107761535320076) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 172037) (lf 3326223) (lf 82473304375316) (lf 172037)) (node (lf 3422871587) (lf 1035926879268028468) (lf 891817186132803646) (lf 3422871587)) (node (lf 13624729795) (lf 9371909846634584522782) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 1022407284762116108) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 79174300680324) (lf 3547567) (lf 87970996813846) (lf 79174300680324)) (node (lf 3154468899) (lf 1135020364721520718) (lf 3154468899) (lf 3154468899)) (node (lf 113263322349706) (lf 113261375242286) (lf 113263322349706) (lf 113263322349706)) (node (lf 1958091) (lf 16845684774) (lf 1958091) (lf 1958091))) (node (node (lf 46732801187861) (lf 3506539) (lf 118757591285786) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 1135001672419213340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916739) (lf 117660227125306) (lf 14295916739) (lf 14295916739)) (node (lf 132506789224625) (lf 7010438364923710062604) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 18143888236557) (lf 774706006386376734) (lf 12617826342) (lf 18143888236557)) (node (lf 12416622745) (lf 94568603549726) (lf 12416622745) (lf 12416622745)) (node (lf 1549287205720621080) (lf 1026933971449659468) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 16577667257) (lf 5903633721598635327502) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 598023) (lf 3375389) (lf 8117288049742616723476) (lf 598023)) (node (lf 125905692565667) (lf 14362001415) (lf 118760409858116) (lf 125905692565667)) (node (lf 1026937276495052932) (lf 9371729710346070769708) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108203214782563847118798886) (lf 124804099981326) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 113811198697611) (lf 3457359) (lf 7674737329858134196246) (lf 113811198697611)) (node (lf 24741897609229) (lf 1144030862511161428) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523139599) (lf 7896134300734210031662) (lf 44535523139599) (lf 44535523139599)) (node (lf 8389501005) (lf 16845881406) (lf 8389501005) (lf 8389501005))) (node (node (lf 10256777031044749778950) (lf 3309943) (lf 96767761055776) (lf 10256777031044749778950)) (node (lf 132503030833321) (lf 15435874332) (lf 132503030833321) (lf 132503030833321)) (node (lf 102762974726246480931749908) (lf 131955220676686) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 679987) (lf 7969714092754625363980) (lf 679987) (lf 679987))) (node (node (lf 34636831121435) (lf 1134993976576671774) (lf 855780692532379696) (lf 34636831121435)) (node (lf 9224227824150620029082) (lf 810734799445983262) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1558297154291384394) (lf 1144040757645852748) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 208915598835820) (lf 7674566188674247294990) (lf 208915598835820) (lf 208915598835820)))) (node (node (node (lf 1384593) (lf 3211559) (lf 103364025892884) (lf 1384593)) (node (lf 783718705347707014) (lf 17046757502) (lf 972891875030270032) (lf 783718705347707014)) (node (lf 8486466157489772093574) (lf 7822257251347178405932) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13282160193960214593576) (lf 1130507970141470742) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 5436088337) (lf 3178841) (lf 87971265249306) (lf 5436088337)) (node (lf 103915460010125) (lf 1080990363332509798) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967695) (lf 9372026949020989390894) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449927759) (lf 16846028880) (lf 7449927759) (lf 7449927759))) (node (node (lf 5972893717) (lf 3506559) (lf 7674737335355692335136) (lf 5972893717)) (node (lf 12550824099) (lf 138546787221532) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834406036) (lf 139653278580836) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1728691) (lf 96766418878476) (lf 1728691) (lf 1728691))) (node (node (lf 52231030431767) (lf 963864887183458348) (lf 855787295641944120) (lf 52231030431767)) (node (lf 8523341883) (lf 131951999451166) (lf 8523341883) (lf 8523341883)) (node (lf 16980353237) (lf 9298185947122674466894) (lf 16980353237) (lf 16980353237)) (node (lf 1720444884026638398) (lf 7674674275065304383502) (lf 1720444884026638398) (lf 1720444884026638398)))))) (node (node (node (node (node (lf 548869) (lf 140204511707326) (lf 12617629710) (lf 548869)) (node (lf 105014166282395) (lf 1135001673023848492) (lf 990893079400251448) (lf 105014166282395)) (node (lf 69823216705583) (lf 7822257243650597011486) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523604047) (lf 9372026966613175435342) (lf 8523604047) (lf 8523604047))) (node (node (lf 7379454317793767374980) (lf 3375405) (lf 8117450179329202356244) (lf 7379454317793767374980)) (node (lf 1384489) (lf 1026922976333217797) (lf 127557308317776) (lf 1384489)) (node (lf 5973286983) (lf 1135001672419475500) (lf 5973286983) (lf 5973286983)) (node (lf 15638257865) (lf 137998776385558) (lf 15638257865) (lf 15638257865))) (node (node (lf 14026940559) (lf 3342681) (lf 7674638252865355120666) (lf 14026940559)) (node (lf 8707709976289488486540) (lf 1135039056553410672) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781587041621250719886) (lf 139650057355316) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194343) (lf 124809334472796) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805780631) (lf 95666437472284) (lf 990879885260718112) (lf 10805780631)) (node (lf 31339638464533) (lf 1035941170838618140) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775721031) (lf 139654889193596) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566517) (lf 882808890453426188) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1335431) (lf 3293449) (lf 118756785979406) (lf 1335431)) (node (lf 2214846493) (lf 1144009971319816197) (lf 13960183888) (lf 2214846493)) (node (lf 175926021652528) (lf 8855364983772758523934) (lf 175926021652528) (lf 175926021652528)) (node (lf 14497218720) (lf 9371981935014948159574) (lf 14497218720) (lf 14497218720))) (node (node (lf 1155085) (lf 3309881) (lf 8117261029244364079126) (lf 1155085)) (node (lf 12416524453) (lf 131948912148485) (lf 12416524453) (lf 12416524453)) (node (lf 15638077641) (lf 9371972904725949218860) (lf 15638077641) (lf 15638077641)) (node (lf 909355) (lf 15235022880) (lf 909355) (lf 909355))) (node (node (lf 14161191059) (lf 3506533) (lf 7231979445490303877146) (lf 14161191059)) (node (lf 97318524510351) (lf 1134993975837704220) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448465) (lf 9371900851529957670964) (lf 14027448465) (lf 14027448465)) (node (lf 13577312605488510992464) (lf 6493920523659648335884) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3959676955) (lf 117656804573212) (lf 108862657576996) (lf 3959676955)) (node (lf 134702591025301) (lf 1080989262411497500) (lf 134702591025301) (lf 134702591025301)) (node (lf 972895731106496662) (lf 9371900854828492554298) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523800663) (lf 118756651761676) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1351813) (lf 3293461) (lf 7674539170375017906196) (lf 1351813)) (node (lf 8338730055520019054755) (lf 1144013270325116980) (lf 990896377935134782) (lf 8338730055520019054755)) (node (lf 46734412128323) (lf 9371981904228622581790) (lf 46734412128323) (lf 46734412128323)) (node (lf 130307766132933) (lf 15234859020) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 43433863553039) (lf 3162439) (lf 96767089967126) (lf 43433863553039)) (node (lf 11745468587) (lf 1144027564110495822) (lf 11745468587) (lf 11745468587)) (node (lf 51132727140421) (lf 131953073193006) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056363) (lf 15235153968) (lf 2056363) (lf 2056363))) (node (node (lf 117110136316053) (lf 3441009) (lf 6493992592248802672672) (lf 117110136316053)) (node (lf 1450033) (lf 954862082686615580) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 139650460008506) (lf 1744981) (lf 1744981)) (node (lf 1085498367650955440) (lf 846761401736445964) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 18143888187405) (lf 86870478913566) (lf 936839988267057190) (lf 18143888187405)) (node (lf 1414164371814563866) (lf 7895981169550786134046) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14564384921) (lf 1026937269984591948) (lf 14564384921) (lf 14564384921)) (node (lf 135256306680024) (lf 675618015739559950) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 79791760605869320014184452) (lf 3522847) (lf 846767999343181844) (lf 79791760605869320014184452)) (node (lf 125906229502117) (lf 15436144742) (lf 7969930297422576746566) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 102266124582956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608413863) (lf 124807187431444) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7600842271574581174406) (lf 3260753) (lf 990874387702579222) (lf 7600842271574581174406)) (node (lf 11068532859376786292748) (lf 1080981567373705302) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232104534031) (lf 8855392014166615818286) (lf 52232104534031) (lf 52232104534031)) (node (lf 16175177901) (lf 16845930564) (lf 16175177901) (lf 16175177901))) (node (node (lf 7895918115861830975622) (lf 3391869) (lf 972880884343177248) (lf 7895918115861830975622)) (node (lf 1080961229026328720) (lf 927843783054671900) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 121510330785941) (lf 131955623329876) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007251) (lf 738667311011233804) (lf 2007251) (lf 2007251))) (node (node (lf 34636831121423) (lf 783720896249823239) (lf 7674737344151785357360) (lf 34636831121423)) (node (lf 139100906021045) (lf 8486313008707584557086) (lf 139100906021045) (lf 139100906021045)) (node (lf 1810525) (lf 8486457150283939741774) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 90169483231246) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 155659) (lf 3260675) (lf 104463134605326) (lf 155659)) (node (lf 87421577519247) (lf 810743599364210734) (lf 936853188714823742) (lf 87421577519247)) (node (lf 140200551866543) (lf 8855274911780210950174) (lf 140200551866543) (lf 140200551866543)) (node (lf 52232641437727) (lf 9371909876321398472788) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 1812062219) (lf 3506477) (lf 936830092662407188) (lf 1812062219)) (node (lf 7046766631) (lf 1080966172666970117) (lf 1044956066809102428) (lf 7046766631)) (node (lf 7047028805) (lf 8486430109994477797420) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388457) (lf 124807187480602) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11879587985) (lf 3473755) (lf 96767358402586) (lf 11879587985)) (node (lf 26941189349415) (lf 774706000279355420) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 963869282075770932) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 2056286) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416393365) (lf 98965106622492) (lf 7010555471708161441828) (lf 12416393365)) (node (lf 11363716797751741530132) (lf 963886874261880860) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 52232641372183) (lf 1026922976333365306) (lf 52232641372183) (lf 52232641372183)) (node (lf 2072821) (lf 12617613324) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1597579) (lf 3260685) (lf 127552879132686) (lf 1597579)) (node (lf 2214830097) (lf 837768495663366196) (lf 120958896291932) (lf 2214830097)) (node (lf 175925618933792) (lf 8486457123895660675102) (lf 175925618933792) (lf 175925618933792)) (node (lf 811075) (lf 9371981942711529554020) (lf 811075) (lf 811075))) (node (node (lf 42334217707533) (lf 3473723) (lf 6789122477532624715798) (lf 42334217707533)) (node (lf 15637881001) (lf 139646903238732) (lf 15637881001) (lf 15637881001)) (node (lf 5302231115) (lf 9372080991117006307372) (lf 5302231115) (lf 5302231115)) (node (lf 1958125) (lf 936838889090973732) (lf 1958125) (lf 1958125))) (node (node (lf 12013756563) (lf 3506535) (lf 855768597904474138) (lf 12013756563)) (node (lf 105015240155279) (lf 837764092583575580) (lf 105015240155279) (lf 105015240155279)) (node (lf 1080978823360086160) (lf 9371972909123995729972) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 13577312604388730732592) (lf 7674512144379207122956) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 837756402512576650) (lf 126452897726492) (lf 6789194543922755797030) (lf 837756402512576650)) (node (lf 9002857885867424759956) (lf 1135033558256893980) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108003719927611542) (lf 9371909862027747311674) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023655) (lf 127552744914956) (lf 2023655) (lf 2023655)))) (node (node (node (lf 319495) (lf 3227927) (lf 84672327663636) (lf 319495)) (node (lf 55528894308389) (lf 622597) (lf 7674737355146901635140) (lf 55528894308389)) (node (lf 55531042086981) (lf 6641611587432091074604) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229092) (lf 1130488178395004942) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 81605370723245044590043142) (lf 3375437) (lf 990895282181603350) (lf 81605370723245044590043142)) (node (lf 11745452195) (lf 1026937269984591879) (lf 11745452195) (lf 11745452195)) (node (lf 51132458639373) (lf 7600896323561772761134) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194661) (lf 124809335242844) (lf 7584194661) (lf 7584194661))) (node (node (lf 954862087049461892) (lf 3539313) (lf 6789149504627947126816) (lf 954862087049461892)) (node (lf 7583703085) (lf 1144013269854748700) (lf 7583703085) (lf 7583703085)) (node (lf 48933972254741) (lf 15301640268) (lf 48933972254741) (lf 48933972254741)) (node (lf 958547) (lf 8117261023746805940236) (lf 958547) (lf 958547))) (node (node (lf 10478164982626875818004) (lf 963857190736281630) (lf 8117396151526836600880) (lf 10478164982626875818004)) (node (lf 105016045559979) (lf 6862972508620426952734) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777877) (lf 1035945568885194828) (lf 1777877) (lf 1777877)) (node (lf 135255501242552) (lf 846761401870663694) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 1384583) (lf 3277089) (lf 792714904586289172) (lf 1384583)) (node (lf 8412526040113757855876) (lf 16107233392) (lf 114362497499206) (lf 8412526040113757855876)) (node (lf 118211393151171) (lf 117659287601196) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870068535266394278) (lf 1022438071625023508) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214731791) (lf 3424597) (lf 6493974574551758274586) (lf 2214731791)) (node (lf 103915728511147) (lf 1035953267547095140) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644900102929465358) (lf 9298122879135705120814) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135039063399366828) (lf 124807858077766) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1253401) (lf 3506557) (lf 8117423164328507850784) (lf 1253401)) (node (lf 3959857203) (lf 1144016568389681180) (lf 3959857203) (lf 3959857203)) (node (lf 119311307415701) (lf 126458199326806) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023635) (lf 846773496364531724) (lf 2023635) (lf 2023635))) (node (node (lf 34636696870935) (lf 11543814188) (lf 936845485825196080) (lf 34636696870935)) (node (lf 1135011022429913260) (lf 102265185058846) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8389369933) (lf 8412679181188222074958) (lf 8389369933) (lf 8389369933)) (node (lf 1139548161054572732) (lf 747675609777618958) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 548883) (lf 3449251) (lf 107761669537806) (lf 548883)) (node (lf 7010483411371519295630) (lf 95666437718062) (lf 990899682778251332) (lf 7010483411371519295630)) (node (lf 139650796044462) (lf 954849988058906654) (lf 139650796044462) (lf 139650796044462)) (node (lf 14832836817) (lf 9371981933915436531796) (lf 14832836817) (lf 14832836817))) (node (node (lf 11476770955) (lf 3457327) (lf 120956211920916) (lf 11476770955)) (node (lf 3825606697) (lf 1144016568994218042) (lf 3825606697) (lf 3825606697)) (node (lf 13490512069) (lf 7896161321232462676012) (lf 13490512069) (lf 13490512069)) (node (lf 16175145129) (lf 137999044821018) (lf 16175145129) (lf 16175145129))) (node (node (lf 1204243) (lf 3277151) (lf 855787293628678170) (lf 1204243)) (node (lf 34637904994319) (lf 837756396002066460) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434513) (lf 7822347327737772490804) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718383) (lf 5903597691702104670220) (lf 17114718383) (lf 17114718383))) (node (node (lf 14564139161) (lf 102258473926661) (lf 990895283121127460) (lf 14564139161)) (node (lf 101716973740197) (lf 1135023662652096540) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 7822347331036307374138) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549861) (lf 104463000387596) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 7158066364012550996100) (lf 3211535) (lf 7305586274501646270484) (lf 7158066364012550996100)) (node (lf 88521290481808) (lf 954862082686615559) (lf 15570796648) (lf 88521290481808)) (node (lf 13356277955) (lf 8412679154799943008286) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 1022398488668962828) (lf 1859747) (lf 1859747))) (node (node (lf 81000834017446539126980612) (lf 3375425) (lf 7969714098252183502870) (lf 81000834017446539126980612)) (node (lf 3020251171) (lf 1026933971449659397) (lf 3020251171) (lf 3020251171)) (node (lf 647243) (lf 9371756733043346669614) (lf 647243) (lf 647243)) (node (lf 1941675) (lf 1022425978204897318) (lf 1941675) (lf 1941675))) (node (node (lf 29139004465171) (lf 3359083) (lf 891797394923503642) (lf 29139004465171)) (node (lf 105015105872015) (lf 963864884028997660) (lf 105015105872015) (lf 105015105872015)) (node (lf 712787) (lf 12482871354) (lf 712787) (lf 712787)) (node (lf 132507057856721) (lf 81373255860236) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 102264984453258) (lf 139646903238684) (lf 8560118003799113007142) (lf 102264984453258)) (node (lf 1515577) (lf 1144052852273938460) (lf 1515577) (lf 1515577)) (node (lf 12691760790363645214744) (lf 9372080998813587701818) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577781975) (lf 8117234003248553295886) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1368199) (lf 3162395) (lf 7010483405318030360596) (lf 1368199)) (node (lf 88255274414894044227608580) (lf 13825531982) (lf 936856480941473860) (lf 88255274414894044227608580)) (node (lf 954873085387358340) (lf 7822203208151649861676) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1892455) (lf 936826794463068174) (lf 1892455) (lf 1892455))) (node (node (lf 113811198713999) (lf 3539277) (lf 855766398881218582) (lf 113811198713999)) (node (lf 12550758539) (lf 1135023663256404052) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939107644646129676) (lf 1135002771931103278) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389501029) (lf 124807321206846) (lf 8389501029) (lf 8389501029))) (node (node (lf 10256524826167014998022) (lf 3473779) (lf 7674638256163890004000) (lf 10256524826167014998022)) (node (lf 132503030849709) (lf 14227767324) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762089264516544363790356) (lf 116562057658446) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 974899) (lf 846764700271378444) (lf 974899) (lf 974899))) (node (node (lf 1302559) (lf 1035914784774340638) (lf 12617908272) (lf 1302559)) (node (lf 105015911276699) (lf 9371729702649489375262) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777817) (lf 1035953265466703948) (lf 1777817) (lf 1777817)) (node (lf 2056379) (lf 84671925010446) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1384581) (lf 3227941) (lf 882808890990297108) (lf 1384581)) (node (lf 127004935774371) (lf 17046683653) (lf 120959567364166) (lf 127004935774371)) (node (lf 7896134315035445444742) (lf 138550008840236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243941) (lf 1022401787874983958) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473613) (lf 3424599) (lf 7969714100451206758426) (lf 3288473613)) (node (lf 130304007577765) (lf 1144039658134208517) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858300559) (lf 9298194936729743179822) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211023) (lf 1022438075651555408) (lf 7584211023) (lf 7584211023))) (node (node (lf 5972893719) (lf 3408255) (lf 7674728328156437577760) (lf 5972893719)) (node (lf 12550840499) (lf 125351037075484) (lf 12550840499) (lf 12550840499)) (node (lf 134704470204565) (lf 126459138850916) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056371) (lf 7674638245168773726220) (lf 2056371) (lf 2056371))) (node (node (lf 52231030431771) (lf 927836090164428844) (lf 120958090969136) (lf 52231030431771)) (node (lf 1564735) (lf 117658348077086) (lf 1564735) (lf 1564735)) (node (lf 51132995575837) (lf 9371909873022863589454) (lf 51132995575837) (lf 51132995575837)) (node (lf 1720444884563640414) (lf 8117360104038119899150) (lf 1720444884563640414) (lf 1720444884563640414))))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 108861181181966) (lf 1335429)) (node (lf 855771900802154638) (lf 1026916381478387758) (lf 990900782289879110) (lf 855771900802154638)) (node (lf 4228325425) (lf 7822347315643144585246) (lf 4228325425) (lf 4228325425)) (node (lf 14765719760) (lf 8855464093750886432854) (lf 14765719760) (lf 14765719760))) (node (node (lf 13624270987) (lf 3473717) (lf 846761402407534614) (lf 13624270987)) (node (lf 11879653543) (lf 117656804573260) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 8486466138791496826924) (lf 14027399365) (lf 14027399365)) (node (lf 893003) (lf 1130507970812559392) (lf 893003) (lf 893003))) (node (node (lf 1812127763) (lf 3375461) (lf 990895282450038810) (lf 1812127763)) (node (lf 91277957943850287122169894) (lf 963857187447488540) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396716465226405969936) (lf 9371873829932193398836) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129856913489) (lf 7674485122781442850828) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080612379) (lf 113258757996572) (lf 104464611000356) (lf 2080612379)) (node (lf 103916265447589) (lf 1080981565829988380) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 9371873833230728282170) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443547829) (lf 7674737324360576057356) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 303109) (lf 3178773) (lf 5903651739295679725588) (lf 303109)) (node (lf 11208532131) (lf 1080962874132037637) (lf 108864402407486) (lf 11208532131)) (node (lf 14161600707) (lf 8486529181489698734110) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 792710506875322380) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 94567463469188) (lf 3490115) (lf 90170020102166) (lf 94567463469188)) (node (lf 3959808043) (lf 1135020364855738446) (lf 3959808043) (lf 3959808043)) (node (lf 44535388921869) (lf 116559910174766) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958059) (lf 936845486160740400) (lf 1958059) (lf 1958059))) (node (node (lf 83417800140907063963435012) (lf 3539307) (lf 990876586725834778) (lf 83417800140907063963435012)) (node (lf 8781442908838841073806) (lf 1144008871808172060) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14295916691) (lf 125356808634426) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367919587536) (lf 8117243009348296425484) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 51129505521691) (lf 783713205506916382) (lf 8117423167627042734118) (lf 51129505521691)) (node (lf 101716906541208) (lf 6862963501421172195358) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564384981) (lf 1080977167783411788) (lf 14564384981) (lf 14564384981)) (node (lf 16443580633) (lf 6124994650483552600078) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 335889) (lf 3440925) (lf 720657310548230164) (lf 335889)) (node (lf 125906229436579) (lf 14362402902) (lf 990899676470018116) (lf 125906229436579)) (node (lf 1026937276696404100) (lf 810742496027377708) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 108203214782563297027211302) (lf 15234875406) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 113811198828687) (lf 3490127) (lf 891795195900248086) (lf 113811198828687)) (node (lf 26941055082509) (lf 1144030862041055239) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784583) (lf 8486430111093989425198) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389500973) (lf 1022425980218163268) (lf 8389500973) (lf 8389500973))) (node (node (lf 118207768879251) (lf 3449251) (lf 8117396142730743578656) (lf 118207768879251)) (node (lf 132503030833297) (lf 16107044892) (lf 132503030833297) (lf 132503030833297)) (node (lf 102762974726248130400518164) (lf 138552290541646) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13651122103079349665842) (lf 720652912501719052) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 52229017165851) (lf 1144001175697211422) (lf 104465416306736) (lf 52229017165851)) (node (lf 9224227824150619963546) (lf 7600869293167915466782) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1558297154291384346) (lf 1144046255204073548) (lf 1558297154291384346) (lf 1558297154291384346)) (node (lf 208915598835804) (lf 8117288046444081840142) (lf 208915598835804) (lf 208915598835804)))) (node (node (node (lf 1646737) (lf 3227943) (lf 12617678868) (lf 1646737)) (node (lf 8486285992611741450374) (lf 102259682131973) (lf 118761215164496) (lf 8486285992611741450374)) (node (lf 8486466157489704943750) (lf 8855274919476792344620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404901) (lf 1022425977131155478) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5436219409) (lf 3211609) (lf 846766900234190874) (lf 5436219409)) (node (lf 130304812884133) (lf 1135033558861054054) (lf 130304812884133) (lf 130304812884133)) (node (lf 113813078204559) (lf 9372080992216517935150) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927727) (lf 124809066037336) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825475609) (lf 3539327) (lf 891800693458386976) (lf 3825475609)) (node (lf 12550824083) (lf 139646433067036) (lf 12550824083) (lf 12550824083)) (node (lf 9002984002601856041108) (lf 131956831289446) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9224480056518695862450) (lf 7674674273965792755724) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52231030431759) (lf 1026915279751708677) (lf 12617973816) (lf 52231030431759)) (node (lf 4228243487) (lf 138549069316126) (lf 4228243487) (lf 4228243487)) (node (lf 16913244372) (lf 9371972923417646891086) (lf 16913244372) (lf 16913244372)) (node (lf 14093884494345342271550) (lf 101164599672846) (lf 14093884494345342271550) (lf 14093884494345342271550)))))) (node (node (node (node (node (lf 90119) (lf 1148555360443678910) (lf 7231979438893234110478) (lf 90119)) (node (lf 88521357582479) (lf 1144008872278605868) (lf 120958627840056) (lf 88521357582479)) (node (lf 69823216705567) (lf 7896044219945569435678) (lf 69823216705567) (lf 69823216705567)) (node (lf 6375989279) (lf 9372081009808703979598) (lf 6375989279) (lf 6375989279))) (node (node (lf 1006739467) (lf 3391789) (lf 882786897133862932) (lf 1006739467)) (node (lf 2751782949) (lf 1026922978548154426) (lf 990910671586295896) (lf 2751782949)) (node (lf 7047028807) (lf 1144008871808434220) (lf 7047028807) (lf 7047028807)) (node (lf 15638257833) (lf 16845553686) (lf 15638257833) (lf 15638257833))) (node (node (lf 10805715085) (lf 3359067) (lf 7969786158045244817434) (lf 10805715085)) (node (lf 8707709974640019669132) (lf 1144046255673950320) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071971074416656526) (lf 8855274923874838855732) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 17114734831) (lf 15235514460) (lf 17114734831) (lf 17114734831))) (node (node (lf 12416393367) (lf 95666571690012) (lf 120957017227296) (lf 12416393367)) (node (lf 64325255864341) (lf 1080977167783411740) (lf 64325255864341) (lf 64325255864341)) (node (lf 65427317923927) (lf 927843783054819386) (lf 65427317923927) (lf 65427317923927)) (node (lf 7852564565) (lf 972880883000999948) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1597575) (lf 3326217) (lf 990869989656068110) (lf 1597575)) (node (lf 2214846489) (lf 1144009971790233646) (lf 990910677894529112) (lf 2214846489)) (node (lf 175926021652512) (lf 9298086841542593069086) (lf 175926021652512) (lf 175926021652512)) (node (lf 120960776274080) (lf 9298239994716249522262) (lf 120960776274080) (lf 120960776274080))) (node (node (lf 42333143932939) (lf 3359035) (lf 693636812295585814) (lf 42333143932939)) (node (lf 15637749925) (lf 131950321729612) (lf 15637749925) (lf 15637749925)) (node (lf 15638143177) (lf 9371981911925203976236) (lf 15638143177) (lf 15638143177)) (node (lf 811051) (lf 16845635616) (lf 811051) (lf 811051))) (node (node (lf 10403111059) (lf 3408231) (lf 7305766421785276301338) (lf 10403111059)) (node (lf 105015240155303) (lf 1144001175226662940) (lf 105015240155303) (lf 105015240155303)) (node (lf 132505178595473) (lf 8486466143189543338036) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510992432) (lf 846758103201513484) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 85231410240267290920763402) (lf 125351036682245) (lf 990882084283973668) (lf 85231410240267290920763402)) (node (lf 103915996881045) (lf 1135032458745249820) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108004270019068054) (lf 8412679170193105797178) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7986798679) (lf 990868890144440332) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1613957) (lf 3326229) (lf 7969687075554907602964) (lf 1613957)) (node (lf 1351717) (lf 1144013269854748679) (lf 120959030493246) (lf 1351717)) (node (lf 55530505150531) (lf 9298239963929923944478) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108474179749) (lf 16845471756) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 43433863667727) (lf 3227975) (lf 855787293360242710) (lf 43433863667727)) (node (lf 11611234467) (lf 963886874261880837) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 138550143057966) (lf 44535388872717) (lf 44535388872717)) (node (lf 1663147) (lf 16845766704) (lf 1663147) (lf 1663147))) (node (node (lf 810731505810817156) (lf 3457393) (lf 8117306070738196004896) (lf 810731505810817156)) (node (lf 3288719405) (lf 1026919677798285340) (lf 3288719405) (lf 3288719405)) (node (lf 48933972369429) (lf 13825065036) (lf 48933972369429) (lf 48933972369429)) (node (lf 1085497268139327664) (lf 7010456379322219577356) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 51129505521685) (lf 927828393717252126) (lf 990883183795601446) (lf 51129505521685)) (node (lf 1414162721943142426) (lf 9371720695450234617886) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14564384969) (lf 1080980466318344268) (lf 14564384969) (lf 14564384969)) (node (lf 135256306679992) (lf 82472901722126) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1106053) (lf 3178785) (lf 846773496901402644) (lf 1106053)) (node (lf 6641602578041397330052) (lf 16107044869) (lf 8117504250012521594950) (lf 6641602578041397330052)) (node (lf 98531217821735768226848774) (lf 11543347244) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143297191) (lf 1022424877485293588) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7600842271574514024582) (lf 3293521) (lf 120956346138646) (lf 7600842271574514024582)) (node (lf 11068532857727317475340) (lf 1135024762902249558) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232104501263) (lf 9371900848231422787630) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484325) (lf 1022431477910601798) (lf 16980484325) (lf 16980484325))) (node (node (lf 963853893275631750) (lf 3416479) (lf 990895282852692000) (lf 963853893275631750)) (node (lf 1080961229026295952) (lf 954865381221548060) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 117112149942421) (lf 138552693194836) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007219) (lf 90169349013516) (lf 2007219) (lf 2007219))) (node (node (lf 52229017165839) (lf 783720902222528556) (lf 891809489551409200) (lf 52229017165839)) (node (lf 139100906021037) (lf 8855247890182446678046) (lf 139100906021037) (lf 139100906021037)) (node (lf 6241820749) (lf 8855392031758801862734) (lf 6241820749) (lf 6241820749)) (node (lf 139104127525053) (lf 7305658328797149446158) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 286731) (lf 3293443) (lf 7305793436785970806798) (lf 286731)) (node (lf 105014032031895) (lf 11678031918) (lf 990896384243367998) (lf 105014032031895)) (node (lf 140200551866527) (lf 9297996769550045495326) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364418591) (lf 8486529211176512684116) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 2885902347) (lf 3522861) (lf 114359142055956) (lf 2885902347)) (node (lf 3288670245) (lf 1080966174076698682) (lf 14764720220) (lf 3288670245)) (node (lf 5973352521) (lf 8855364991469339918380) (lf 5973352521) (lf 5973352521)) (node (lf 15638241481) (lf 1130507970409906202) (lf 15638241481) (lf 15638241481))) (node (node (lf 14027071633) (lf 3490139) (lf 8117396139432208695322) (lf 14027071633)) (node (lf 26941189349391) (lf 783713199668314140) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843434573) (lf 1035926877187440692) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 15571116136) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563877013) (lf 1089564) (lf 7674638258362913259556) (lf 14563877013)) (node (lf 11363716796102272647188) (lf 1026937269984591900) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103367511432038939215151174) (lf 1080966172667117626) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007269) (lf 7969849200743446724620) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1335443) (lf 3293453) (lf 5903633724897170210836) (lf 1335443)) (node (lf 10625473221738958618640) (lf 98961147199493) (lf 14765490268) (lf 10625473221738958618640)) (node (lf 1597507) (lf 8855392005370522796062) (lf 1597507) (lf 1597507)) (node (lf 1876195) (lf 9372026978707803340900) (lf 1876195) (lf 1876195))) (node (node (lf 42334217805837) (lf 3506491) (lf 846764700942467094) (lf 42334217805837)) (node (lf 8560118009301034123428) (lf 954876379626373198) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5167996995) (lf 98967723868206) (lf 5167996995) (lf 5167996995)) (node (lf 1941731) (lf 124805576376356) (lf 1941731) (lf 1941731))) (node (node (lf 14161240211) (lf 3211625) (lf 104463939911706) (lf 14161240211)) (node (lf 131404458762415) (lf 94563100622876) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 9371981916323250487348) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 7969660049559096819724) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 86871821664394) (lf 131948911755269) (lf 8117360117232259432486) (lf 86871821664394)) (node (lf 9002839869819446395028) (lf 1144040757645852700) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 8855464078357723643962) (lf 1777753) (lf 1777753)) (node (lf 2023639) (lf 5903624714399380570126) (lf 2023639) (lf 2023639)))) (node (node (node (lf 581639) (lf 3277079) (lf 6493974571253223391252) (lf 581639)) (node (lf 55528894341157) (lf 1089612) (lf 891820484667686980) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 95669054717996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8707908163813707907236) (lf 1022405085873045518) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 96216999387275) (lf 3440973) (lf 103364160110614) (lf 96216999387275)) (node (lf 12550791339) (lf 1035944471454072916) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114947140) (lf 8855274920576303972398) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389533805) (lf 138003474776156) (lf 8389533805) (lf 8389533805))) (node (node (lf 954862087250813060) (lf 3359091) (lf 846768000148488224) (lf 954862087250813060)) (node (lf 7583703081) (lf 12482723868) (lf 7583703081) (lf 7583703081)) (node (lf 64327403610133) (lf 16107044940) (lf 64327403610133) (lf 64327403610133)) (node (lf 958515) (lf 693631314737446924) (lf 958515) (lf 958515))) (node (node (lf 10478164982626875817996) (lf 1026907585385365534) (lf 8560118009296671146032) (lf 10478164982626875817996)) (node (lf 105016045559963) (lf 783713201681711134) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564368585) (lf 1080981565829988428) (lf 14564368585) (lf 14564368585)) (node (lf 134155989614776) (lf 7010456380421731205134) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 1646727) (lf 3326241) (lf 96766955749396) (lf 1646727)) (node (lf 1368103) (lf 16912449541) (lf 972886377472131142) (lf 1368103)) (node (lf 127007486173379) (lf 125355869110316) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076843046387410583718) (lf 124804502634516) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288473615) (lf 3473749) (lf 846764701210902554) (lf 3288473615)) (node (lf 103915460059301) (lf 1035953267681312868) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929432590) (lf 9371909855430677545006) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 15235334214) (lf 1957999) (lf 1957999))) (node (node (lf 1677910037) (lf 3539325) (lf 855771896439357472) (lf 1677910037)) (node (lf 3557187619) (lf 113254932774940) (lf 3557187619) (lf 3557187619)) (node (lf 134704738771093) (lf 131955757547606) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023603) (lf 7010555458514021908492) (lf 2023603) (lf 2023603))) (node (node (lf 52228882915351) (lf 837764097616855084) (lf 114361021104176) (lf 52228882915351)) (node (lf 138551150198964) (lf 10603823134) (lf 138551150198964) (lf 138551150198964)) (node (lf 6241755165) (lf 8486466157483194499150) (lf 6241755165) (lf 6241755165)) (node (lf 1139548160517701820) (lf 91268994875406) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 7969885230639977381902) (lf 77978150488493595035746308)) (node (lf 720663361889681550) (lf 927837189676056622) (lf 107764756758596) (lf 720663361889681550)) (node (lf 139650796044446) (lf 1080950779504328734) (lf 139650796044446) (lf 139650796044446)) (node (lf 14832836769) (lf 9372026969911710318676) (lf 14832836769) (lf 14832836769))) (node (node (lf 13624254603) (lf 3309873) (lf 9932881940) (lf 13624254603)) (node (lf 7046832169) (lf 113258623778892) (lf 7046832169) (lf 7046832169)) (node (lf 14027399367) (lf 8486457131592242069548) (lf 14027399367) (lf 14027399367)) (node (lf 8855486620552901755048) (lf 15234973722) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1543675923) (lf 3318163) (lf 882808891392950298) (lf 1543675923)) (node (lf 25841409253391) (lf 86866519113756) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396576851988690042896) (lf 7896134304032744914996) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040714415) (lf 6493893502061884063756) (lf 16040714415) (lf 16040714415))) (node (node (lf 7969822190145161576596) (lf 5100503045) (lf 103365099634724) (lf 7969822190145161576596)) (node (lf 101716973740181) (lf 1144030862041055260) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 7896134307331279798330) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549845) (lf 8117450174931155845132) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1089541) (lf 3244303) (lf 7969669061156398088212) (lf 1089541)) (node (lf 2617548835) (lf 1026919680013271092) (lf 882809986878046270) (lf 2617548835)) (node (lf 13624713411) (lf 8855401012569777553438) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1022401787203895308) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017453136398098436) (lf 3408193) (lf 8117288050842128351254) (lf 81000834017453136398098436)) (node (lf 3959791659) (lf 1026933973798649934) (lf 3959791659) (lf 3959791659)) (node (lf 13893198019) (lf 102266258800686) (lf 13893198019) (lf 13893198019)) (node (lf 1958115) (lf 936839988602601510) (lf 1958115) (lf 1958115))) (node (node (lf 46732801122323) (lf 3391851) (lf 114359544709146) (lf 46732801122323)) (node (lf 131404458745999) (lf 1035922479140667420) (lf 131404458745999) (lf 131404458745999)) (node (lf 679955) (lf 113262180548666) (lf 679955) (lf 679955)) (node (lf 132507057856689) (lf 5903633720499123699724) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 837756402512576650) (lf 139646432673799) (lf 855787294433984550) (lf 837756402512576650)) (node (lf 1405154423310975000) (lf 6420241643651337650206) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12691760790363645214744) (lf 954876376337989708) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577798361) (lf 666610816484802574) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1630343) (lf 3195163) (lf 7674566191972782178324) (lf 1630343)) (node (lf 125905424130211) (lf 14228168788) (lf 8560226106682844512324) (lf 125905424130211)) (node (lf 1026930679425286276) (lf 7895990184446622285868) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273252903) (lf 1022431474152505358) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 96217938911371) (lf 3408207) (lf 104463671476246) (lf 96217938911371)) (node (lf 1417261) (lf 1135023663390621780) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 1144009971320061998) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315693645) (lf 138001460740158) (lf 7315693645) (lf 7315693645))) (node (node (lf 84023517438318590189256710) (lf 3539315) (lf 8117360113933724549152) (lf 84023517438318590189256710)) (node (lf 132503030849705) (lf 14362001436) (lf 132503030849705) (lf 132503030849705)) (node (lf 102762974726248130400632852) (lf 117661569302606) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 811091) (lf 7010483400919983849484) (lf 811091) (lf 811091))) (node (node (lf 18144022454295) (lf 1080950780913909790) (lf 7231979457584931782704) (lf 18144022454295)) (node (lf 105015911211163) (lf 98966650126366) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376103963) (lf 1080989262411497548) (lf 6376103963) (lf 6376103963)) (node (lf 2072701) (lf 6493974567954688507918) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1646725) (lf 3260709) (lf 972880883537870868) (lf 1646725)) (node (lf 127005338443943) (lf 17046741118) (lf 13288325190) (lf 127005338443943)) (node (lf 8486430125394151096454) (lf 139649520484396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243881) (lf 1130488178931875862) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5435957261) (lf 3473751) (lf 8117288053041151606810) (lf 5435957261)) (node (lf 103915728511117) (lf 1144039658604183652) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405666967751) (lf 9371981913024715604014) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584210991) (lf 124808529166416) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214797333) (lf 3441023) (lf 882793494203629600) (lf 2214797333)) (node (lf 12148170915) (lf 126450682920988) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834406084) (lf 131956697071716) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1859795) (lf 8117360102938608271372) (lf 1859795) (lf 1859795))) (node (node (lf 34636696838159) (lf 954857684640038917) (lf 11811930160) (lf 34636696838159)) (node (lf 4228341807) (lf 125354929586206) (lf 4228341807) (lf 4228341807)) (node (lf 68725718556701) (lf 8486529207877977800782) (lf 68725718556701) (lf 68725718556701)) (node (lf 1720444884563640382) (lf 792711606051405838) (lf 1720444884563640382) (lf 1720444884563640382))))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 8117504219226196017166) (lf 1597573)) (node (lf 855771350710796430) (lf 1035923580733145134) (lf 108864268386374) (lf 855771350710796430)) (node (lf 4228325409) (lf 7896134291938117009438) (lf 4228325409) (lf 4228325409)) (node (lf 120960776274080) (lf 9371972927815693402198) (lf 120960776274080) (lf 120960776274080))) (node (node (lf 11476885643) (lf 3506485) (lf 7010456384819777716246) (lf 11476885643)) (node (lf 12416524455) (lf 125351037075461) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 8855401020266358947884) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 1022438072430329888) (lf 892971) (lf 892971))) (node (node (lf 10134659219) (lf 3391845) (lf 103364428546074) (lf 10134659219)) (node (lf 91277957943850287122169870) (lf 1026907583170199580) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448521) (lf 7896161325630509187124) (lf 14027448521) (lf 14027448521)) (node (lf 62129856716849) (lf 8117206980551277395980) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1946378259) (lf 116553869918213) (lf 7674728330355460833316) (lf 1946378259)) (node (lf 103916265447573) (lf 1135024762163740700) (lf 103916265447573) (lf 103916265447573)) (node (lf 118211661586583) (lf 7896161328929044070458) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443416757) (lf 108861046964236) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 565253) (lf 3195157) (lf 6493947549655459119124) (lf 565253)) (node (lf 11476967587) (lf 1080962875541815348) (lf 114361960628286) (lf 11476967587)) (node (lf 14161633475) (lf 8855464062964560855070) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280612) (lf 124807187365900) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 94567664820356) (lf 3227973) (lf 7305658333195195957270) (lf 94567664820356)) (node (lf 3154468875) (lf 1144027563506122757) (lf 3154468875) (lf 3154468875)) (node (lf 51132458688581) (lf 117659421818926) (lf 51132458688581) (lf 51132458688581)) (node (lf 1859787) (lf 1022431476434206768) (lf 1859787) (lf 1859787))) (node (node (lf 83418980732527781374738436) (lf 3285391) (lf 120956614574106) (lf 83418980732527781374738436)) (node (lf 8781505959783715651726) (lf 11677319196) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134467) (lf 126456320278586) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367919587504) (lf 82472767504396) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 15944730714125) (lf 783713205641134110) (lf 104464745218086) (lf 15944730714125)) (node (lf 1531963) (lf 774706002426953758) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 1135020364117164108) (lf 14564384981) (lf 14564384981)) (node (lf 16443580601) (lf 846759202847375374) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 598033) (lf 3473693) (lf 87970862596116) (lf 598033)) (node (lf 99517413531813) (lf 15301910628) (lf 120959433146436) (lf 99517413531813)) (node (lf 1630279) (lf 7896017206044386557996) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 16845488142) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 6420178585566483398790) (lf 3178833) (lf 936831192174034966) (lf 6420178585566483398790)) (node (lf 59926403915789) (lf 1026938371845161046) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523106831) (lf 8855364992568851546158) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315497005) (lf 1022431477776384068) (lf 7315497005) (lf 7315497005))) (node (node (lf 118208171548823) (lf 3187075) (lf 101165807632416) (lf 118208171548823)) (node (lf 797232803100295312) (lf 16912449564) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311307530437) (lf 139651802185806) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023669) (lf 87970325725196) (lf 2023669) (lf 2023669))) (node (node (lf 18144022421519) (lf 1144001175226662919) (lf 7674728336952530599984) (lf 18144022421519)) (node (lf 9224218816401005428890) (lf 7822230222052832739358) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1558297154291318810) (lf 1144052852273938508) (lf 1558297154291318810) (lf 1558297154291318810)) (node (lf 208915598770268) (lf 720654012013346830) (lf 208915598770268) (lf 208915598770268)))) (node (node (node (lf 1384601) (lf 3260711) (lf 8117423157731438084116) (lf 1384601)) (node (lf 1035920284480454790) (lf 102263507484730) (lf 990906273539784784) (lf 1035920284480454790)) (node (lf 1646665) (lf 9371783753541599313964) (lf 1646665) (lf 1646665)) (node (lf 15638257893) (lf 1022435872735952918) (lf 15638257893) (lf 15638257893))) (node (node (lf 9731956877) (lf 3227993) (lf 738675007592628250) (lf 9731956877)) (node (lf 6936768500368374268044) (lf 1135033558995271782) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532684431) (lf 117659824472116) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735119) (lf 15235481688) (lf 8523735119) (lf 8523735119))) (node (node (lf 5972959257) (lf 98964972404743) (lf 108862389141536) (lf 5972959257)) (node (lf 837768498751226002) (lf 954876376337989660) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9003002018649834291348) (lf 139653412798566) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007157) (lf 828739303558807564) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572614550798350) (lf 1026915281966759980) (lf 104465953177656) (lf 86441664369572614550798350)) (node (lf 8523341871) (lf 139648580960286) (lf 8523341871) (lf 8523341871)) (node (lf 6376054863) (lf 9298194954321929224270) (lf 6376054863) (lf 6376054863)) (node (lf 140204511772910) (lf 855787292823371790) (lf 140204511772910) (lf 140204511772910)))))))
set_option maxRecDepth 524288 in
private def p38605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x503439f864d05e20fb2a0bd29b084950564bc93f727bd504e0ca8084921f1e9430085350bba243c48d88af12f60f140d9c6a50ff906c60d98029036150463028df2a81f0bdc1f8540d8ee21da43c986890f8e0e74326540b86aa5026385833ea80f05cc0c08590a5e74a8c3c192f28aff0f14a0085e28af315e43b2857ea80b10f421a8576a8071b743ef539d8fa61c549ce5401916222ec48853ff8fa61ec43868800a68f1f449a352c787f64b1c1e153fd92ba23d246ec91b11b94fee0ca82a902220212978c1a30bde4bc29fcc8bb11614fde4a4892aa7eb0d1c18f53f388e619aa453c971114e4fc63fb93ef8eaa0f029f6d2df12c54fae1fc81a527d60f0c35492eea7d70fe494f53e988c23bba9f3c7d50fd61d9c1ec53e58da64d829a9c62b26a54f8e3d186f90fe94f8608180e0a7bf118432c53dd8cea1c9a9edc0af089a13529ecc4a101094f5e339873ca5af1f543f687ef0ece4b5a42ac95f10a94cc69988064914b245c45253bf8b7a4efa97cc6f325f14f5640d87f4a7a71bcc3fa53d18e161d0a9e7c9390d554f3638387fea7971c2c19d53c98f661ffa9e3c46124ed4f163d287f89027204c4b2534d8a1e1ca240dc5f112e225d440d881312c624249a693c38d3a1f7a9b2c4b10db64d929e0c2cf0d914dee06e8506a5f34bd497c937aa77f14e42d352f9920e1fd440d874925f14ef64b98906a6f7177c2ee86a326f54eee37f87faa7731c1c40253b788524ed64b28967116d4bd64b889751036204c4b1890925e94ece093816aa7631e5c2bd53af8a7614f401a53ad8faa103c40353ab81a60d7a1b2c2ab06bd0d861b2807b06c116ae36d93a48b4b16ac3b685a4a7531c2436453a7897212dc01a53a58fb24e8e9ac93a18f461be43fb465d8c5619729cfc6310e1e11cc3da86708fc71b6c3c187e2a73b1034400539b85420a6c3264935920e24d42ed87570d554e6640d89350d554e5e3f093958d56258c4b98934a727234c48d888c902f205c48753918db617b49c7c605271a1f644b1881b120e25c4966538d8c0a12d437f87490e9a1fd49c5d2dd0bb54e264b38908a70f1fd496ed2dd12114e1601881aea707028421f812f00694e061f386eb06014dfe1a68726a6fb4d5c4bb537b8ea61fd29bcc6330c6a00d29bbc7a50c161fd29bac96b11a3252446853738da6143c2569371815e134a9b7c50d0a0d4db64b2896712854dae94c8940a6d31b4c9aa8727112225cc4a053678a66179c2ed536592ea204c48489711036258c2f687d90e9a176a9b1c6f30fed4d861a68728a6bf18bc3ca86e70c994d768b89083038a3e529adc0dd059e102c19f5359a67225c29abc95d12514d561598349063924de49b86aaa6a7118432e53519256252447b534f8d5624344a48938a5b34b643fe534d8be2176c9a5c74d0fb94d26298858ea68f17ec3cb87e8a68b176c9a1c4d32683241c4b988cca67f0af41a5831ca67b14d425a85e2a677241c99cc97312c522564a48894a66f039c072802900f2059299ac27b0e2209fa999c05504f61c449805331927e208a330c43508ed0cae02a8661065609f21d9c045053608f413543a987521d9c1d9532f907e4cb64b08868a6570494091877ca6530dd41ec532780861e443c9814ea64b125c27b852ca647010c0c68084a643199424d9314a63f08f4134517b8f260eb28bac62f0c66115a8b9d173090612048ba5173a2f612248b94001802200042a8844ea62b015498a531d80aa0a7c042531b8242051a98cc4130e2a105a98bc121031a051a98ac27f006611e2989c19104694c4602b849b0109462e8c5872323054c3e17b8368a61b1f5420b530b8f260ec2984c39d07794c1e09083a1028d4c1608382348173010405c530392c221ca97fc05525fd4c0614d8055047a09fa97fc27f003a021297ec055053a0a02462c95f11894bee40d92f992c61f8297bc8a7115e206c40b8963121e4bd62ee85df0e9a4bce34e87e0a5e30f1c977c75b0bc14bb608480baa5d7093c40a52e98fa21b9c3ca87ea91571294042469b8d361f844b1881b114e253c1e086a70eb91a6e34d869f0eba0f044a9895d11554b9e2e68620a5cb047c0a648158bea11343c380af0c52190c490881525c7222446792b9a5721aa426a493b91a61aac40b893aa5c31c5c28552df92e6229a96ec81312e94b1e3aa87f6a41b11b401a520ba4163e0c263920c915325c44ba881b1026258c45487dd0e9e4b1a96dc3f124214ae636f92b8a5b34b041e252b58c521e2436c92b4a5af1ad41ec52d586ea0ec2969c219065a085a968c62f0c954b3e4268959106d4b3637f84b50fea1d4c2ed52cb856e0f1245cc97d0852206640c88b8a593127c3e252c78fbe1a7c1e052c58f0a4b0e36e87daa57b4af440d8963256222a440989750ff21fec3a486990fb54ac61e1874f25614b064ba92bf92ce22a295ec8a712e24aee1e187550ff14ae605782e6a56f0db41e052b5849e190a959c44d24294ac61e2869f0fb54abe48389091036204c4b189750fb21a643fa52ad9066257c46f52ab8ff225d4409890909621b7c95487570bb54aa638082b30fee4a9e3558975126f259c49b52a586f609fa951c5330bd2176a950c435092a1e3c3c88458a53f06941e2529d868e1c041ff84250fee4a6e45a929992e625c294bc0af039d4a5603c807f06d1) (ReplayFast.packedGroup 6 0x23fc4ac88e30a3a4bb452e85a9020650d60c38084a5db11dc330802d1dca131c9768e46a8673beca1985c9010a040c72f84e31e1950ce26c847b14ba040c52a540f8b36087275dd40f0b713ace56b8a1b0f913a1608b858b0b72055c545c8fb1093257c4244a658fa61f540ea84171d0a078476b4a558baa021250dc1911515284635c86830ce618a4361805100ae141450887c31436297452a495192ce25443ae4a5d9df63bc426f8e5e94ab1dcc02980570ed216a45598f010b163bc250dc0531d0d284636180510d72015c28287d30ed21d843e485af14f6299452a86f90c0a170c52e853508c24bf2411c255155621cc34a867315de1cec508852b1046286c3b487610f921e0436a86290ee64c8c2be857b088617943ecc63d124225744b487d890471da43b08a110f921cec34186950c6e3b1c7808a1b010a4c8c0b683bb0322061c7398ea71d0e00ec07c804b1d7650cc13f83b300663acc22c828f1dca122c2a68065104624fc480942ca867012c76380f90fa61b1435c87d5067a0cec20b81d504223a6478681b90b123634a06c22f281a213275dc7d30faa10542108eda94373c0476387730ed21b1435c805300a2015402b8e871cbe3aec19e8ef10b520c4c2c58a1aa86350b409f942f91fa20fe4b0883ea85b122c2dd542b80ca02c4707cdc5103d284639d87c31422043c7658e0f1d8d28463e1873b0d2a3b2c7638a11010a064c707c4231d4d284635c80510d8a015419e8ec71cbe3aec1898a109b1b045c0ab4aab90e61a5412a8aef0fa61da435c87611b1a1d0c70787c91556509a986c7d326194cb60c4816290534cb4414542988f2142aa13c5d5161714ac0424aab95562c2a707ce0f0fa61f54a12cda11b0950861b68d029c1f21cc34a8aef1c1e5094a1083bb07db1f541f68ed2a84b1ae46c6852b0e85383e43987c30d7236343a186830d2a2bbc3628e0f2842042c1829309060550865398084a6a31e244a9c95d12a61d72707c6c50faa01ac1dd81871c1e4d4413f823d07de0c02a0ac95911fd5046433883392be20caa07c8ff281b256443553518fa61dcc3b486c50d721f5419e833b082e03742d38f0d0fa63c4470385ff1c553c4630094109c1f1f4c3ea8e0e9b1b21cc12a8aef0ed21d8439d8f110f9236340c886249c1f105476d4da187f6350a6c6c6950d061da43b087c926a21cec33986290ee61b0c35c8d8d06b25084042931107ea0cb40298aff0b52141437c87a31b42383c5734d8da6a21f546a187d30faa10546c653518fa6361297ec7a70b1e4d4432c4f1195de21cc34a87d31e222c2c39d86c30d7217542e180851c56040c2838f0d0bfe381a92ec5e71bbd3c46439873b0d2a2bbc36186b90baa170c6d08f0c9c1f1ff4a0a8abc9bab23846e2c96110513686300860515ce37cc04281030a0d36361fd8eda95af064c545c10d010921ce12a8aef0ee21da435c87610e7e1cf43e38873055204445458da1010a4c7402b866d1b1a2bfa555c0270c6e148c30a85cd1556115c55e8ad7089a18142f3925c95172a2c6d0c045008e3c44759863b1dc92a2e08887610ed21f1c154834510e6021498e86b90ee21da433680570f021b543b087c7076a1f4c3ea8d8d15162c041fd8425276a1f6a6c6cf111d76195c7784aef8ed21ae43b086930e7a2b7e25187c4956f043c042425584aa3b4a439c7690ec21f140ca87c684ab1da43b082550f922b7c43981931d4d21ce56f87610ed209543e386930d2a1f24a068ea70c361b0c35c87431df621cc08680852622014477885051cbe137c55b4adf8ec21da412a87c70d061a4c34a87c9281a35e435c8dc51baa36343a185c310e61b0c35c8da1010a4c440288aef15be3bc42828461156d368636186b902063c342838da09b1b363430a8f089b1b17a42e68d8c9bab1d843b482550baa1f226e2c7690ec209543e485d50ec21da412a87c7281a1f4c3ea8ecb0d261a54a0c8423083e3b1c76d83590829368630086051bd924be981881e84ab09543418693281a1f544978da11d8e1cec4398dc507da0d541788eb3050e4bf475d4dc587760e7475982871d764c741ac92fc9b430a241478ebb1d660e741d9492f84aa1f0c78086830d2650346bc86b90faa24bc3a18da11d4e37546e286190ee61d84784857b1b1936867808da11bab15143ea8dc51ce61534772845d808e11726d0cec701f23c040bf87d30faa503c2f28dc51baa36847088e0f084222a49d04dd59ce600ec3b987610afa011c7808457086a3bc402784851ba9503e3b987d50ec23c246c6857b1b8b0e7c1f74d8d8bda3712497c7d5281e503412a873b10e61f0c7808efb068a1a0c34983b51c8e24bc6c65417a82e2082a11c8ff282f2564471492f81ee00e4247845d08ae151421a8ef1009e24bc2648f090ae239cc0bd8dd580ca208c49f89010b7524be3e987d5125d36367238efb0fa61f5477284c7125f37546c68dd907f6505c9d048739df6011c0208ee51c8e131c55042558ed21ae43b0871b0e7e1cf43e282a90222128c0ca8f1128460b5c17b82f11c8e3acc01c8293284a19ec497896110e609541c083bca84b121c2468ef11dca015c0238084a8471f541f854218d8a1ae498e8085283f01441a1541d809200e404380eb0192094ca0dc83710eb256443a541995ee2be4042540d8ee21ae43ea87610d12)) (q (ReplayFast.packedGroup 6 0x51f637e947b8f461ff2a3cc6350d8209ac18145d18f2217443e4547786ba50caa3ad20908464622711c7a30f4a388aa39c20b0c4951c68068313237d192e3c792c90c9551bea35842328db44340dd8f7aa8d741c40dc9112a8d31ebc2d387650f91519e3d787910b7e1f22a32c15f0b925192a14c02d097250a2a1ec7af0b4a50f42d354658f5e16942d38497287b10f423b507f8a7215f2508c5fd0f9f1e4450847cd8f9a1d7c3e74f919f2241fc0e2916c94ab174c52a4dc9a87a2dec2f58dc89e9b06e40e28f4ca8c706240c387c8a8c31dbc3b3945f8f8a1f1c0ca83bca8bb175431245638f22158c3be54558b921692a26d44d038e0724799544da12607147d354459eae41540e5916c9f6f42347db84df2115510e7e48f15037e3eba87bd0f7216e07ac7ee54418042008c0d7543d8bde179c5ca45cf8f22173c3e254338e12149c3a145218e121a4c290873ca5f7263c2fb8a569de30af44e8c4050e02229a4e7c043008e284a4b2c7650b2e1f2249ac7810daa1f6a483c6312879200602383ed14be29c4a218801120e011c1f6893512ca26ae1fd8a4892cb0114023919d288a1a0ca194935808e0fb41fa94450c621eb4a2a490790021c2c538804707da010c0228255059e516c53b944d0f260dd41d783b513560f840cc8a5f0daa1e0449a87db0eda1dac3d787bb12c6263c3648a590afa25cc2558a57120e17dc29885e0926b3a9c38586d50f021f6c4b18973120e24d44c78965080227024b2c2cf07c20664039807100ea01dc2f8938f28ba294431880dd25fe0d0a49ac7810daa1f6c4b28967116e01040228047233a3e5497d842528660b7449a49ab808a0dd43c98043075e0ed4a28804707da0fd42058ef1079e26ac4e79441135126ae36a87810fb64bec4b28967116e109c2128345286e274411289aaa89b5134514545d8d921df4255852f0bc1516e3d5939ca8af100497d489d913a222e4a4888aa89b2004039838100ea0ef475383f32899515638586830cda0c9ca1b544d80860114a23d19920fa0e148fe4a138b9a15e249ac6831401200612a8935288e1daca26880114ee284c76c544d8ed64f3420a5447926a1dac3188a71008e0fb4021804104aa511ca2a8a771002103ca2b944d141a26f4a2883cf130a08947318e3928b306fc744544d8c625154a268a76a8af01cc0388234a88f24d43188a71008e0fb412a94470ed64f3453b493594e2095449a804707da019c00e807504f650f4a2ad44507fe283aa29c6d50f024beaa28c043008a513e3c992d4a88b297c3c09444a89b103c03880430082011403a8a2913821e4c1ba83b107c60f3c1af89ed131e0d1c112944ba1da413c0df8f52a8931c242918508a5374a6c2135447941e1e141ff944594be298c36a92faa887095449ac93514ed4ade15e92b6a88308940218041287550fe82f81bf1ebd50f634187ad14c90bb617686c8a877417c7af81bf21f550e638485230e8550de34187050e7d4ce629a86010bb9229e3ed9339114d50ce925863b247150c64a488da94270ffc1fd8a12a82f18043fa53a3a7463d540df90eea74706e40e28f44a72f25bc40c8424a5f74e8c3ed52ed8a9a50c2780c5950ef93bee137833a9d0f093c7434ef180e601c420582349dcb1eac20b4ecb8716248e491894911393a9e020804506aa0b141814e878f1218a436c8347056618fc1718e73924225744444873868e21ca723c6bd0e85383e18f8895115922464b9889095df383c0324ad5864a0cb41f048018e0e200255dc041008a1cfc35e830294cb1c1433649358f564f32494d2df116923fe38485230e7921ce159831c8fb31ebc2e187c487db18bc1f647619252257446c43ed8f1e1a2432542558d8a095443983ed008a01043b089350082011c47f8aa88ec30fb40218041008e21cc341867304aa1f4c3b987d50ec21b543c08a6514221f6447f8aa314fe2a6c1fd8aab8bd24e923ecc7810daa18a455687d915b5299612a83ed0082011443986c5126b1cec1818043008e1a0c31487d30ee61f543b089350dae29945848a9115fa281425882b70df21aac49c8949121a148c5088abb15aa18149b34a978b7e168a532c6d70086011c33986290fa61dcc3ea87610f0229745088a649507252449149358086011c3148aad154629fc55489f30df20adc36a87810a46284454b8a650c0a12d42f492fb1269299654189f915362b6c56782b70df212c42f6939694bb1e0436a86290fb311342f987d8942317342be48ff9df63b942638e4690df1f4c3ea832d0831208e37c86589043256441080648eeb23a411788b310dd1da628d941700c90fb652e87610ed22bbc43986950d72208c3a182551556284475986830ce61dd438d8ea711fe1f0c5328085031e3a1c35c874307da0d54739492f80ca24bc1284e878f021b5431483af048e18fc3ed8e85924225744b44e739d961f4c3ea8415083e3b6a532c35d0faa0fc476948ff9df61d843b48eb31d4e03ec3e48f01091e05fc28d88e312b223fc2dd85b90a8a16045328479006210d4772854d1ce606340a44a659de216147864a5d8ec21da457788730d2a1ae4411874304aa284475986830e36136477d8ea701f650cc3e48f01091e05fc976847b14ba3bc4081804f09ba021499181871ce63a1c5328e84a5db3bec780848f09b21dcc3b485810b72) (q (ReplayFast.packedGroup 6 0x2482987c19d16b9140e35d850282a729b40a98973261d4f3e21a8478a6d335f46b784610c56257c49688dd293d25ce6b78bfb0f1a1eac3e487c712e618349aa49738ce635f44b98cc4a6cf1ab43ff49738b5e35bc37e853512e611849aacd5b266f1c4c3ff530f998a2fec6c184091ade183c6be947d12ea4e2453681530f4e18ac98486cb0dd6353c63984b125514c265fd8d831ade183c97e53078836492297ed34725e3353c6b292cd89624d9a04ec05101393d361a9948c9b1b18bca3c4ad580d6519250dc021285125ce31592fc92cf14a4a13496589624bc24b0c34926d1192e317864a92bf1e9c9ef48158dbe20524aec6052599256e315948e92b31db44b24957838e3d324aac7d515a9253e0258d8c904718ac41149498552286a4a3c187077924fe37b9354927b014c99b4933831a4c1a498c2a52611247e084930e8c7b18a431e413d807604f232cc62b0cb1094e01e825284a300f4128444f807e113a228c03f08a102d601c80b4816300e405840b3807202ca05bc039016d0566025815882af012c0ab415b8096056a0aac04b02a9050601d81408193012406440cb8092032a066c049019909ce0268272828700ec0a1413f807604fa232c04f08c9118e027846288cf013c233465b8c56196a443c967110d246e4b3891e904b25cc412480d927e2032460c93f118121fe49f887e90ef24fc43b482d927e20b2472c93f126120e649f8838919324fc47248c7927e2322405c959101522fe4ac88be90fb256443e484d92b22132420c959108122ee4ac88c6911f22ec447486591762192431c8bb10c510ce48d843291f3246c47c48f1923623c2469c91b11a5218648d8860924325249e749199292251a44dc95d113523b64ae88ec922f257449048b391662462461c8b311852416459890491d322cc47448cb9166232a3d4c9170f51244e48b8932912f245c44b4881922e220243cc91710f1215e4b088569013257c40448bd92be244a3d4c95b0f511d764ab875c904f25543ae4825929e1d72355c93d0d5510ce45e843280cb209c032481f904a019240ec81f00c9204640e8064802f204400b480d901a005a407c80f002d202e4058016a7c3113436b878709aa029418382470c854b66202870103460af496c48b1916222ec4be87fc9213182420381a507861d6c1e286a90eaa1a943fe897512ce24242f1463f8c5218fa320c6290c81190e3148642a5d71b7c97553cd8dca51da996c05326594f2602893e094cb18c453242558fa209529dcc2c528154ece3e993b8a7371f4c9e653818fa64f22195c29d06554cce14d9332a66b015499a53778c5e4e6a330c0570cc14d6e1649380a6531c5c9ad532180a64eca98fc6ff26ed4c6e3ea9328a62f0a6c98f52e580864c5a952c2a126414a86021931a84f7015413d427d80aa09f213fc05504fd0a0e02a828288f3015c23c447d80ae11f223bc05708ed11d602b847488f7015c23d48038fa6200a402c7d310091ffe3e987fe900f1f4c403428180aa0a02134c04504d145d602a92a487c31f541f047ed8fa21fb205ec041017902ee02080ba848b18d412244418c6611020a6c043029905260218148828f010c0a340e380a2038a073c05101cd19c631886709d4f010c972416580a605920b3c05302cd05ae029816a82d3014c0b440e580a2039206fc05101bd038602880e0817f010405f414b8086052a0b1c05302c5053e021814e8c9b18bc32646518c5e1942337c6310cdd19b6318866c8cd718c43354267808a099a136c04504d909ae022826a88af011c22b4455808e115222dc04708b51166023845887b31f541ec43db8faa0f6a1eec7d507b90f7e3ea83de8c9f18bc32746538c5e194a3f8c7d10fe11fbe3e887ee8fd71f443f547e98fa21fa24b8c05129110fb637083ec92731b94753492b808e45d247bc047254123d635694a082a735f46b787a7198a36045fd8169295a25c46c187190812183c9d0897712ba23d447b86730f9a16bca518971198a2fec6c18409294a05a46be8d6f12e21c6447b8297198a2fec6c1840909b229ac533841b21ae48fc0a994a691ef33145fd8d83081252945fd8cc51b06102431593a112f2252449587a7291e09c437e8659295e136449c48db8f5635bc3e687c70b5e1e446b285310b1e23dc4a488db293f12d427849719ade35f45fd871308f6356c30693c6927329a418684bf1aee1a4404280e9198a2fec6c1840914d6299c20d90d7247e054ca4f44bfa74225e44a4893912e225cc48e862b0daa1e0431e93a50d5612fc6a754af8836492aa56cd811afa35bc6628bfb2942360c204860f295751f4a54d3651a9d0afe4af82bb057e20264048016a94f03f4a4f54a588364772a51c5350b1d52863e987ab0ffd527e2418768813b037c04d809d0d9132a6032813d107e207a62ccca906960d3462c4ca999f20d1c654549d88f218cc21e877ca9373cdc81781bf2135526636082d505a61df4a4bc53f0a8200d2a4ac6c129294bb60bd803f25d9525635f80a326f1524e8b591fd08464752a48c43f097600a42a1548f8df2196aa44c10509ea5222a46c2c5020a042c19e93010605522e3b1876b0f89522604e80e0a90f014402a833ca90b18bc32687c7054a517aa41c78f0d121f12a40c6d9049e0b8a9f9c7af0e1218c434193f2a87b50f4a3fc0570b49) (ReplayFast.packedGroup 6 0x1eb4a7d551b92da546643081ceaa2f11cc28053098cfe4c2436b8d76a98b1eb42998e99298a1e946bb8d6f0cfe11cc337551588024eeaa89c43908a954363d8870d0ffd4bce3c8878d0f1e35946c08d770bd25312957d2af0bb61a7435187e126b21fd274cc7830bd24bcc95785db12ea543225fc53901861ed42398bfb097e16fca3387d50b5235040c381a502c6049c74c55119176238aa87d2990bb6543635187f4a98b1e1c29986d50fc2258c9de94c4aa17089494b53098ce619fc9848d76aa1319cc3e2550780560dfa25fc7ad0c6211cc29c94670b7e12faa7dc67f0cdf19ac33786ad0e224ddca7d827aaa0b4d643ed55038e2219aa120c24104cd540609d855b29ff1f84a7ec8f112d953ee11e864ca9f310d423a54f7889a154c26794f591a223baa73c5d30d0a1f12a65c5390aed52ee0eb90d6819f0b44067833ea97350044844d7d88ae15da49ec2a104f5171e9958397028d12fe3be85a9025245f20a9c54d212d030e5fd80c31ab652ec0618d5b1afa2fec0a98d6f28ca12fa0a9c0c31ab6171c0a940c3896a2fec30381531afa174c49e8d6f08c214d406192771b06125c9f1861d29ce25d249ec1530ba62fec303808114d21ebc49e8aab1aca125c24d861d0f8a17943bf878d2946360440b94b92995171e04087af0b8e11a455554f3889e230c03254f18dce1e543f454ef8932126c3e254b98d961b546bb864b8d1e192a4a8c95112e924f63d785d30106020403e85390b9e4c4425085a9127a1f3aa3ac2cf06854bc637392f0a61f1134a4752fd8132037a951c78d294e129c3e4493d823e058a0a9cd7d17f64a8c0a98d6f127a12fe9878d8282a74a8c0a98d7d0f5e170c25f8d8327c625d49c494a91b021e3497e892d0f894a8e5fd94b902a62fec2e19475254553b6093917d830e058a49ecd6f1afa2feca3294891ab611ec6628461018e406c49e80e5020252f486e917d03ae44d2a75c5250c494a8e3d7943d030e058c535caab14cf00c423b44bf8f5e2feca3294c91ab6331425f80c700f20394815492d855a1a5a479c2a90779030e37d862b0f4e118447c895f0ce614d43d580c31b021e343e285af0b9a163c6b288f327125352061c6fb0c561e9c23088f912be19cc25a8a6714d653ac06187c50f22359247cc4b50a6a249c496938911ba23e42f184f103d6164a061c4610df612d429a87a70c561e0c951890d121650c49fb93fd12a613c4274895f0cba163c06380c309220a3411d85b3103e220413954eb8a6a16bc2e6858f1aca23cc9c492a2a9d317ec2bd42cd867e0d04166827ea9cf4e242f285daa9cb163c9fe890aa9c706340a354e1859e0f62a5ec09901cd4f1e995814682a72fec9e394bb02a551d646d94bc904751d48fb41539afa054c4118d6f0f4e4f1c2ea94650f9a4a2c6c186730df24f8c4bc93f70cb2162c874818503064c848c49097228206e45ae49738dae25caa47c5e7291e4b32a57c97527124b329e3c15317f652bc41193c6a9bf1b743f054dd88021ff2a68c44d24bd4bce9c4881325e54da6221844d1aee1b9c96852f18f2a4b42411c7af00fe17243e693690f91054e6be8bfb02a652246c1882302d235bc30790e927c625d49c4853529a2162c94585cd25e1536e9c88d4ea5fb1b9c97e530fa7c625d49c4930f0a6a178c2588d4ea79302649e454d981320382a6bc61d0c42043c29654898e2a5282411cd7d29121ebca3385c31b0635943e68aab0f921e8c339845f0efe1e343c788231b0235dc49385e90daa204c3f054d5a94617ac5ae54d38b9a1f32a68c7a712f225dc9fb93fd1046163ca67c673299b16bc3e654cb92da1f82a64c71527014f1e6ad8d7d1ade11ec9e354c78e2a2012a62d30f0bb9530e31e94c18aa652fe4788924a96f1b6c3f0415397f6054ca5b8d5b297752eca5ec6091b0552ee46d94b98c0635baa5bc60717f552d63739346a9671b6c2f688d929634cec3f05355820a0392983d4311219236e389938082a733145fd81531b06102498348d98a6a17b4277c4b10bb5054e0a98cc51afa2fec3d5948926aa35bc3d3850d0dfa031c23084ef11b24d5c46d8658a95f181c6ad44bf998a2fec3ff87131ab6031c81580e501ce040401480992312058c8a081d721d1054e0a99489097d52b67f081e11f8d52ae151826ca94f1e343e354a585561a5aa51c533293f12d42ed548f8aa65236476890aa9131ecc2e187ff155651a4389847728fb00c40b144bf97f6360c30484bea8f3049c0b14aab8b4a168c2a08162897f054c6628bfb1b0610246be947d12f22a0c55584bf29121ebc15594790d2d2aaea338d650f5e1b2c5558d810f1a1b9c6bb8d4f0f0e11343e386730c792aae3658783155512fe6628bfb1b0610246be947d12ea4e2497e8d81097e52262e187cc897f35f46628bfb1b061024a3e897927ee1e8c37e86730cb61ebc25f94798f1e51de2e187c8897f19cc6628bfb1b0610246be86fd1aee12fc18694a4a6d31e3c34b53098f0e25ce226863c82a74da46c0897302a651dc9b48d811afa33145fd8d83081251f44ba938926121bac1b054779ade180c5fd540b857a0f229b4cd6f17f6180c6628bfb28164da46ad94658e2652829b4cd7d1ade1e9c37e8461018e4da446dc67311b550a646c93fd0b1d509e08180e4a81733145fd8d83081252ac6be53df8566)))) (q (q (ReplayFast.packedGroup 6 0x18f426796a991a62492964c45d09424b22b53c4a108b95a962bb85790eda14f4a7187c8ad471db429d87c52d43128422b569f8aee15e43b6839f0f915a7637983fb2c115a6e33f87caad331b84344864d07421f32b4bc3b50b5e1f22b4ac92908495a4e469894aad230d34212568f856e0f02594c2b716515a363b783aaad17089420088b90fed5a262f89684ad0f0dd496a83ab031a0522b42c6cf0fbd246e48d8942ad0719d431e5681a6d61fd2b3fc657252155263749548aac31f54ab0567d8d2a2004042567b825204acb10c7bd2c410576017802902ba579ab3cd32b2cc559de0c387c10f7659d60b39673825604a43be5671812203fc05d566f802a003426f80cb08c620ee465883aacdb00bc103951eacd704041018234acd315acb3156678a9a045c0a0477581f61dd428b566586f60b4c1ef566383160522b30c6e90c99597e00380b2acbb00e407b88108cc7198c2cc8478acb700bc01581b4acb3064408093d88e5f1cd439786c8acaf04640dc813eacab0e840a55653894258d244bc6150e8514263ce86528a07140c2844351903e225c1a848c387fe0fdc6a24831889e230c4185651894a128c0418081077a1e4c3e255ad80fe56b2009c155002609cab27c36705520aac3e6564d893611eab25c75f0eda15eab24c71508222012949c7232525591e4988302ac8b049c9965643abb605243c9932aac83020c1b3563f8d9e58f63c287daac771bac3cc87f0ac7313e40715637821600b405d412d825a024c1e881b4ac6b191422b56338c8e1162b18c12d0ef958be08b813eac5b04fc425894eac570a6c13d48458ada0522417c06100be018c1288879108a20bcb14c13d2c4f003405856258b36059ab11c78f0c9958863db877cac3f04840a4561d8b86059ab0dd5b5027d586604980baac2f10d49e7867f08b1585604380cb0166584e6e28834ac2304f44258156ac1f15ac0a4560d812203fc07053f1a5324b7c9f8560b916e22d495f929927e15826b038921115a25e49f856078ea21d64b02c7f72c074b041e05601812a57fe08580baa41b525caf385a302c24832afec2a304d557ee1528268abf3077c0b895f1023a20dc4268156a7b3011c9ec55f78c8e1172afac41501ba105aaf9c0ef01da4552af8c08d0195418607d80f11fad244e01d803f007a4182473c91311cd57be2a5813eabdb040c196886f013957ae40f89130cf557a636e87830fb5579ea4b85a6aa031e14a8055e5857a0c7a9e7c495279d578e11b8250abc30cb4081835eabbf0dd49d7c3df275e0f6aaeec2c92baa566aaedc18f029d576616483dcabaf385c6ee8d311c5e4bac65555d58ece0f7aae9d3590fbd574605781d284930dbc124838eab9f0df41ef55cda6b21f72ae5c107017d57260c28168ab8f040407255c5827a212e41f884aab87024c0d755c1813206baadfc0ff017d56f63cc83e506ea1fac35a83de871b04ec1c655bb87c20df40b555b98ede0f82adbc78329bd558e36b9562ab6b20b442155b386da0f0aad8c2252b5f105c87855ad80f20d9aad5c43d0a8556a625884d4ab4f19fc5d255a58276156aacfd3312b3d568e9de885aab4304bc2a1802d035d567e48085b6ab3b1e343e2559b8dd60f9c3f555998f1a1faa6eac4012b2502d66ea80b4ab2f1b6c3ef5595824e0592ac9c97b12da1fec3fc86990e921f82ac8c6bd07c1563e15e857eab1b091c1c8558b8dd61faaa84c5af2a1156263cf877ca577244440b93f912f64aeaac3c0790291561638787b508e619aaac1c13b1765560612787890c7d55fe35483c8aafb10243fc52bb880e4aeaabdc7010ff555e63c187dcaaef1e643f555758f1a1f22ab9c2c5060955c6162833eaadf0b14364556d834a0f1aab5c24f071555a629985dcaacf1eacab2c5cd0f89558e2268642aac30dd4a4c931aaabf12d438184f0aabb0f443be555ba2e20f3c87d5559a74e1b22a97c803100a1dbca9755178e1e545aaabc79d25a153ee3c794faaaab1e14a6f55538f56200a679c70119e555460d1890eaa9f1e143f0554d8db652c2aa5c18302c55526132864caa8f0dd41ed52f5a5ea1fe29efc70327bd551616a83dcaa8719cc3365541896a12c46de553f8f0a1f72a9ec821106d54eea0085deaa7314d42998e0aaa6f06240b4553583fe54ce4328910aa630a7c140552f8d7a0f62a96c57b0af254ae3cd8456aa5314e42bd552783360f0aa92c3750759548e8b4916f21f254861e781b0aa2b1844a8a42fd85fa1b22a8fc18502c5547641f881ca9bb0994a6dc6e90ca5535e1b683c6a9ab1c5c36454c58a62154aa54c3cf082d523e1ba877ca75f0b3c20d52f3902e25ec3fc4e998daa1e043f0409b8136039a5fdc2c9263512fe16982d5275d030e5fd80c32a1a360c30484bf25e62fea25fc0c32a1a360c5fd8609097d29b62998e98897f29b46c080c32a1a360c5fd8401291e356ca5493c51ade12fc6b285e92989523ea8694db1b054da60c88084a61317bc2ef4a6d81862fec3d694e714da29a4a6a870f261235942fd85cd0c3a18843e287c90a4a06443438084a6131eb46a78533259a24344858a8327fa4c243e293690cd616bc2e1845f291e35bc3a4858ea9ab1eb4a73950d1b06356ca6a8d650bf61734a6b54d58dfe1eb46a794d50a66243440b8a8312f64c243e293690b5e523c3a494dca9f7) (q (ReplayFast.packedGroup 6 0x18ec26e8d18823739a41f4892b0ed61d8c37587e9268e5c4c3e28ea5023639c24d1c73b1259046e08d8efe922703cc0449726823705dc317863308b65c1c16b891302363aac71d854d285a03cc47e81c51b8a589c976411b8236244e317863308b605dc74196191dc61534a1688fd107e595c74b411b8c5e18cc22d97250bca5c1cb89862f0c66116c4899737171e268c5a28b71049a1b5c77184b102ee122ca1692ed1202046408d93310bc203cc07d93429d071adc03e971d2e3e5c6a735cf05037a3a4a734c6eb0ec65d1c1f493151256064411a97452e0e0f9c3b586b70d7e18bc319934708b65c4c3ff8eff1d063b542808e691dee3b7c7358ee70a9a161470686051bc13b56318863329de11e2741c7770ec65ac2734c62f0c66116c35b876b0ffe1afc3bb85010b4639a47418eef09ba3abe2c28de09d0718bc319845b122639bc7768eaf02f6013c76e858b1d0608241038ed51cb6137c6ca83fb1bd53b762478dc31a3e38246f0824d0a22567a734ce691dba3b842a68e6e9dbb13742c297209cd339a42a68edcae4318bc68b8db917025c846f64d199a32378c09d8b82ae8f185c3f457458c321fa2ba1c185041208d298ac07126295d060c5814eae7f0f0c0e68861115d5cf60ba85891517055c54585b4925724ac764573b82420532495c92b2e731dac3b187c6ae6f0714722405b8306016ab93c0b1254720a4117492ba5460fa43b186eb0fd224ac9a397270ed61adc35f862f0c6218cc3b187c90c2a170c7fe84790a023b8c7588eef1df239c4785838509ba342c68c844d1a294a8e3b592a2ae0f18bc31a9706ae6b00a405d573389f211dab98c17102ad5cbe3b587770b4d5cb60698506ae570f1cb94c6a90bc15c9e3178635054e09aaa61c6d7089a530ab92c54d1dc55c8e771854d1dfd5c8609d844d1ccd5c7e1ae8742ae3b01c403d810b02223632b8dc62f0c6224b4a529624ae330ed4212498d931626340424987930a261c0425717893a115ab8ac35b055a1cfab89c18d029d5c464ba92bf07855c3e317863100de01b434b570dae1a39040e28e6cae1b071c0e48e34ae131a4c39e4adf8ed61d8c2528adea9df1dac3b194eeae0f0a9413556259d4a3b242118ec49dfb3bb477e858b1d0556ae1aa873eaa930ab41de55118c5e18c4a66c08100fe1a5a98ac07b021a041c6c64ffd8ad6576a7f2c91127f20f0a72fc1a32b6524a649484289cbb1e74aa44009809600247e34acdaa22145a334c6ad0d6a0cfa2dbc5b708a3231c48040099cbe3974027804d203a3fbc22886650cd200243e287c70b3659da51ac6e925a111460268fef009e407472f8e5d08a209fc01782430012168498a816680131e44004479f83125892228c04f203a020c03f8451204a166c23c86678062059a228c04d1fde0a7c15094cc80b7047c0a340598f3e16841cb9466801356ac027901d001223dc80a4009959a3ee4027901d0cce166c81285812b5601347f7854d001228d4228863707663f9431d8385205a1efc7fe40098a9a1604004805900b60e040a096fb908e24142da4acdab561e4c7534a39886a1162228c00b00b2016c2da8451118323044804667ab5601347f7804f203a4a948168a39204a2b34040808302ce00bc08f866704fd2b3651c9025009e40740268fef254a40b4566970902cd2b36ad5804f203a00c4017811f08f2199e7dc804f203a01347f786670ebe1e4c47b878f2df640547f2854d0c762b3251cc04f203a01347f792a5205a56ac0c48167023e1e4c47b87c10f1e3ee480a8ffd07663f941c2863b147156ae0268fef009e407472f8e5d2b5606242cd849902ce00c4b39866908f156aead58fe1009a3fbc027901d2e0201347f7804f203a397c72e9707006200bc094827f0b42020c23c5707830a01347f7804f203a397c72e816702c616841048243201a09fc14e829f1ff210747fe55ab809a3fbc027901d1cbe3974b8685a12e0e19a4b3995ab0ef916862cf85a10ef95c360268fef2e1a013c80e82432e0209fab86c29d053e3fe42118ffcae1721a441f813cae0f01347f7804f2e0e407298ac08100fe4c52b83d2a52e0e5c260c387ccae0f059c952802f0f9a5c1614f827eae07047c0c18166ae03199433487c4adff08f413356fd821202e2b7dc26b07660a9c33656f986f60b4c1ec56f78316051a49ec671127a19aab7ac653054e4b42b79c18f25415bc608092fc8e731ce439986c8addf014c028821eaddb14d42f156eb8f564e6ab74c44d2d555b9e017826aad7f241ca1b96e3053a5afab72c78d2b355b8e38286830e795216370878f0d125212b70c6310f6a5622b6fc6e32dbb0f94abb55898a725622b6dc40f27651d1e2f1881712f64c7a3a2c7470d5a1d124afc62b12bd5b660c28164adaf4cec2f056d58fc24ceca4f53ad8e264eb2b69d2c326da4dfab68c7b310055b3e0c38168ad9b25ac48c8724ad9711cc3da85a2a82f1e94a0b56c98ce61c92b63d5050fe9054e930815325155b1633a86f126fd5b0e151835ead830d841a691d4ad7f04441af56bd8fee1a941e056bb869a0b8ab5cc7b50cd54dfe369937ead6f19f4382873cad6b08c42e28624a7031c1c9c044c389860b92b59d3991109209e4908826a9d708cca7556b18f5e170c3e287c9055a169ca3183bcad5f544c22a84350b455ab6541890cad57) (ReplayFast.packedGroup 6 0x1eb4a7344338c5a10cac13c109304d605e1539816ac6b1294b1a44f7893613dac04c49d301121160c78844aecb1284bb257b385425ecabb9c49f2ee5578e14395e2acab0634b2a495f8df6257a331c4a70cc55ade37096b6abbb0f9caee55b78bee56daaf9c0f12be5418607e906092b71e8c4ad494f82de253a499c0431265247e154891ea9f3062cb0f40098092002251cc4951471346607f8d18a9bb1e74a6e46b1892a53e212ac6b104a94cce11e93328cc312543305317808a4c5ac1dc71701ba0d0a953c62b254e4e82c05c34b272e58fa1bcc379301560e645788170bc15bee0bd96faaae70d54ab95837a5be0f02abbc3e92aed60d63448e5cb06718142ef58318d121cf2c17d401078d60b696e87fcb0571a6434f96049d5f139c75754138552504ac14c457005a02e2c13c2a305e60da21d2c18d029e0e941d14575821602fa2b3c5670aea1df22dbc5850b6e161426e8462b04b012c0ba8820aaaf099caab8268b047020c03e835f0e160da2c10c70906cd607e3848741303b1acc283581b8b861692c0cc7170a0957de25095f6b02f191c13555ef823205ec0e095eeb02b16142dc45bb830216ea005c03f117e2084005844ea4f7042493d5813a55a145ab93c5512e4d60460859618b01f1334b0a4027804e1152180c6ad0d7a0c02c06c10501c522ae15588aa813f028404f86c88cbf028425d44f78cbe13dc23b5377a6ee09fac05c377006960263248456b00f00cc134562b847a58aab90c4352e41523e36d84b10bda133a55bc185156d2306460844e900f1f54a4744118e2a1044403580586ee0de49d342e985d2600e081809ca98b17cca625801895a133abffc34d25865ff69b68728aff70d2c39357f98eca1db43e449598b4a1ebc4ac85a2afef18cc31887770ed6168cbfac49708ed5fcebf98c3b0bfe30a2bf9c6030c0e37d2bf8c18b04695d7e3719346a59f5d7c08e92ce868320cc42480cb001a055219cc3410d7a0ce2bf7c6f7063d5fb63a886aaafd718ac3789398afd31e343f657e78d6a1fc2811c60d018e3f14811858b20355f969bc88f7086a1df41bd8034afc718cc3178458ad071b34b4157e182025362befc10724f7024c05c526fa04649ec26f926eafbb122421884dd2f1558be0b7962eafb75ea428157d988aa5ea421b8500afaf1b84326579f876e5e7c0aa563188ea5dac23c412f825e58c2beac4c903965f4e04380eb01655f4621897a2af9f1374bd157cd80fe01ec11a57cb807e122499852a3a54602cabe4c49901095d8e0469762af8f125c27c8474af8b4cc448085b8af871eb433557c183aa08d2bdfc15710a624142dc57bda66221b411757bb837e022407b8aef2f4d0c2625397b685ff0bfc35a8308af731ee43be52cfa59e0552bdbc1930a31230646085b4af6b4ab428d57b38cca09fab85d70b045d5ec62508458af5f126c23c57ad84ce28d413557ab820e02eabd4c435092a1152bd3c0f7098e02cabd2c08901655e8e2418462a81b05c40eb940d02ad5e861568084af3f2294428579d853e0ef2bcdc6b30a155e6607584c709c65852acac2012b295e5e04380eb01955e5634486e10e7d5e4e24c8474af23049c0b3578f8912131c0e287750bfe2dcabc6c20d2ead5e2e2c68462af130a9c98849e18a2e238c46f88bf1066113c00880ca93bb27844ee80848e271c4c40257878242583abc2c01b00460212bc1c01900420212bbad77502910e8e9958148872b0e8c1ca877caf03120c26e85169dbb371476e577f899a02cabbec07900f60e4c1de577b886e115abbcc00d01655dde0a39775a64e4caabb9c56908a95dc63d787ad08f15dbe94a82c52b59052e0a58397074a1df2bb6c1e32e615dae387866caed30e7ca715767873e4b9204ac095012e1b22bb2c64708ad5bfe27181e7019558ce250963285370a6cb7f576389be032abb0c1eb06260322bafc1eb2be13a3601d817b091e3a32baec21125f921160908844ae3f1b94b8f575b8bf65d663cb87ecaeaf0624aca57559632181459345198082041c04240b5891203c42638087016a146227ac4f509f61b22ba9c3f7256d5d461fd82b727e158ee1f4963a9b9310e422d44ff8dc223fa198cdc90be217a42f68b70864b13f427f86c885d30c9419886c885c30b8434f82e8ae9f05c408e81d7281a0552ba6c11903825d2e0bd854b2df75bec09f560f831e583aba4c287046e094aba3c2ad054a1932b9bc5390b7e1e442be562d82de045c0f781c12c59212e425813e800b231c998800508c51cd639a852cae4f071c997c22f265e04fa455c11111555c9601f848b26615c8624e857108a95c763cc879504d5046e375876302361faab8dc301060e5ac608480baabf303b4afc565780a201a41a18366ac5315ac7705627898e03dc05b55fd82de045c0aa4e8da662210c09f4e3f9d1a06ec71f5343808a01041835315811202c27fec62f0c6a57f272bc0fd01de395a770c183023e0522497c237125d399673281b91d193b5676a881c9dbf208440e882b1dbb20fcb144ed5907e050a733c03b007e399a755c103065a0d9a741ce3f038a3992734c02100d202ea71dd7350291346604880e29257213c0ab411b9256046c1f487630dd61fa49a386151ffa5c1c317863308b618c42e985c30f8611e473886b70d7e14043178eb11dc63c3c7778f0b1df2))) (q (ReplayFast.packedGroup 6 0x627acb2c49f08b924ee49d9800b2c71e543738652a53f0adc1fc929eb2c30d2ccb056958a665a52cb0c6f70e51657e02380450ca5097612e864cb2bb1ecc2d1595b8ce65612987c533261d6566c808c76ae1706e4b8558e18dba4b0c1a382b331c225aacabc62b0df612d449059558e16106aca9c84111c5654615983473199653e04a80bcaa87258c9de98b30a6625a4476896b11a2550cc7a594da6763a62ca5c19b044a073aca4d2df3281651e24997c4b28b0b241f958cfb19e0f1aca1c1a30bc165063538759078164fe2c3895287bb0f841ee837507e564f62f49568b2771244bde561d8baa5872c42c5e9310964e63c7986eb26f1134c004a4582762912c9ac48b2f8964ce1ba986a864301340248320b2631d9c3b787cab25f12b4490592d8e062482a9ed5f102fa54f2c95c1a33071615615b834d25966154c3b592980aa015c33859278d8e0c0a43fc27310fe213aaf2c34b0dee641caf281d90851649630394a2b07314ccc1c59238962134ac90c79d100d5a46112819d03994ed696193b52d214a8e04480f303764a8ac8fc11902795716ae28154ae1704640bb970ab23b00ec01f855ab237184c45e88deb2330d348e9553d892254f2c8bc1d1071e226c42e5915883e0732c89c0792e696446995814cb21f0694c5994012b65227e478889eb21b143cc0054bfa97e190a48dc7870da2246c4b9590b889a1e1c31484b10bce1b4454188d1124225cc38e84ceb213068cc83c3f7057a0f12c82d61505c9640e9fb895eb2030adcc6680af259610840e756a9ad5263d2c7fc26f0cb563f61fb82bd31f163ee31586fb124163e60d198eb31ef50041e258f58bce56a2c79d3bd316563c69c492bf31df1784c76c6a90789637637a98dcb1d7068cc595163a2c6071483a572ba77a4b7cb9558e980520522c73c2050469639638b8500b1c704bc0da58e191160b92c6fd8b32b460742c6ec50f0e4960bec1798b2b1b321844465695b1b262caaa1c1bf0ab524fe37b8895123224fc9bf826f2a8521e615e834b2d2a0f02407c879101d0b1e1bb82c6b1b71c343d8866cb1b3242c488895327f21a9c1e458d7893e1152c59c5e7316523e623088f912bd614e0bd97c4b07312d42f042c7858e614a17fc04500820bfa94fc533034a179c2589839253d634625e87288c9b1424c68864c836f00b40db58d588726342c69d4dd1cba63462508454a6df4dbc39441b7806206dac67c7591241629e2f398a6b19b02bc36f82e4b19701fc03c835e83ff0894063860703fd632683c8f89038a459ac63c6df12416316154835eb187072c8b358c1886e12eac5fcfdd216e07e48c258bdb17a433c0f38fbeb17b078c0ef9002b1770634b0f58b985920dd41f183de97f70f8c5fd534d8dea4d32c5bc607259962d68359109037e3ddac53c787089a629cc59c533315d62c63d785a6a07b0674112903ca7c32a0c46893e0b15f12c42f058ad812a02eac55d71b01260c1a48dc91b0e4d62a6412891cb14f5ab432158a58a8a17f2c51c109017d628621b845a88b3127c22c57e7afce0f7ac4fc6f70e4d627633f989b8f5a19b212ec25d006961e6c37987908a94e160169384b13310dc22a58978816617ac4ac06511d2145ac49c78f0cfe53ecbd48650b11301f4a22c08104693e467c89445038e0724794587db11261f46555891853e09f2c47c2a330e505960c48164b11b4a54c45c10d046962261a6834719f5621e09781aeb0ff61fc3be58858a661782c41c05300a20872c40c11106d161fe21f8542ab07560c698587d8696316ac3dc37b30920f82c3cd86f01061284133864cb0ef1b4c1725875805a150ac39c10306d161c606e821ab0df194cb7a8266b0db100430793c4a6f71c5c9bd586b859e102c1f05869880218243fd46ab89621aac49093f9121a25929c5d4170a6a18049c55867902e177ac32c093017957ee9bf939912810eb61ba986502424b54afd83acb0cb0dd4b43826900fe0a940a483acb0c71b943a1568d8ebe5a3269ccd3907f635a2c30c6730e4d617e167931ab0bb034c281585b823e0592c2bc673048e615ac2cc3c50eaa1a943fb58578daa1e0431f5855837610a2bb1c6f72ec5614e12c8244accb6124b3258519b46068c5c9584f868e0acca40583792c61a94c1b584d858a1b94364584b8c1206943fd87f90d4a1a8c3a9857ea7bb0d2c9ee5849805600bc0d758478e020d2c45c87faa5df1c0415e8405124222b448692ef079161161a482b32d660b927b0c0af1ec1610e37582c927cd6106447896eb07f1f3430d8744aa0b54143fb4b0b8a522c2ac1ec609185d4adeb1e93ed256d549e1b69526ad1f0db4b47567d8d2659f2b93c1772e4d230624588c0a65f05dc997579f82e65e7a0a5c18d0295595e0369656800b013c00256a38abe5a8ac0ac49708a959de3189676ad3f1e4cb4f48f98c0e23e2a4cc7d52931527602b949ca68b12c49a2580f890a6052bffc0eb301d53163c194c4aff71b3cbff57638d9e5fea967c1eb259d503608e940caec30234bb049138376244ab37c0f12cdd5a663c9969882bb01cc0ae554b823e552ab03c6a12c0d4c3e3c3930e9b1b1abc6c649618dee25822ddc4930b752ade0298ab6ae2b03c4bb156ff81e25bfa39ac4a50e69599e3729714ac2b03acb0a5659855a5962b0bc1752ccd539e25096168c5b) (q (ReplayFast.packedGroup 6 0x6a86c59933b334d6a7e39b86c8b53b2434a18955e8cbb013c026865cb537117c137865cb5331bfc30287f4b05b1804c169338b4db12d4d3641ff87fa07fad4bc40f10056a564b589192ec56a4e2e69a918f221f22d47c08100fe1a5c3e65a8d8f5e520ad43c78f350d6a2e3448744b513093cd4242db85b61352d43c7070f564fead42d2cd2d5a558ad41c6f30c1e1e943fa5a818a0269fe24c8478b4fb0d2c9a65a7b8f5e1f2a9fdc6e10d125e54a41864b0e7a4fec3e3562f821a0da2adad5b52c5d5a2e379834d2d1569e60ce90f8b4ef1b6c2fc87deaf431294bd05a75836269ce304819d228169c681581df21d169a62f79a68b4df17bc9c55a6d8dfe4e2ad35c6f3271553462fa94d0b4d31b7c0579344b4cf0d349a65a658f4a4f4ac23c3ff308d698e2f898e8b4c303749bd92e10a3e11e2d2fc13b089a4222d2ec6732b01696e2e18624b4b34d64ccd5a5788d2140a497c96b280521f62008b6c909b0a1c4974013909a21f40095a55810e0322c10c2f724f5600e081980330420392d29c16902c61ebcb395a518f1a1fa2d27d1f120de15348f15a4d89621b7c05784d3091256a2d25c18b2541692621091feaa3b05ec08c951cb48f16642815a45805a00acc3c5a4392e61134b5452e3815e1b7c9715a41817a619416a83deb47f00a403c81468b6f12142db5a3d901a21640d354d5859e5352c74c5350bfe527ab7ed8e92df968ee245848f291d56a62f795a880072a2c001959eb47317fca59453b8af214ec22b5a3789622482336d35f053619b2d1ac8d1291d612e203984a86030d6c18053c18faa4f02cc7c783331d630e0e298c2b0f70b4cc3d576181de5d82b37c4832cdd0576035815c8cfb1b8433e59fb8f4a67eac90c62f3241558e3c395628cbb1e8c32e59a78f06669a4b9c78712e5560636c9580b0870f9cc21565980a25962ab3c7912acd662e988808500a2140abf2c0572fc93b2e36c9581049e3b2aa26d98b020608728c2d44d230a41740e58f5c96530af4594466b8f6219aa353c90b1222254c9fc86a7078d68ce3ff93191005689e0409a26b46353d426a5a2f8dce657ad16c0af1f1968ae2a49088b4530374970493b895a24ead13c0790a596896221867325e1584608b9610b4474afcd10c2bd07814d36368934cb43f2cf4abb8b4cb43b10d422b557fa57e4e24abf55ab8dca1c2cad55a1b8de61c9233ec7050cf964be36d86d516e955663849558951705d454545158a2a13a2407c03d101e5d22abfd57f0bc51fb636d992e8f331e643f65a19856e1b4c490556f8fa255bad0bc5230c4552bea5787fcad7b67f430296bcb42b014c0af8b0ab42716f430e55778dd655dad02c7173409612e48492c1309568469fc897d115e205c29a86010ffa1a8c2f15a0f815e1b7c2695a0d8b4e1ed43305a0b8e160cf2d04c6610af9681e363833caa3b54740a05a0581ba0cf2d01c35534031b8ca1c59ff834662be2f798aeb25717acc9559fd8dfe18143fe59fb8dfe182c3fe59f78e0267dacfcc2c506795466a8c88ae85eb1ed4388866c85d70bac17a86c8b3ef1bfc6704c0b9806561460559f58d8a0cfacf9c0c70c22402acf8c2b306926332cf7c0c72abd67b6164835eb3d70674c5959e98dc209763ce825cb3cf1db43ff59e5b0565412c54c9730a6262a29f6c2bd27d955be38b956ead731c44b5c59e388866002cf0c12902d54fb61e093ed0fc1677e36787e0b3bb0aa4991568786ea0ec40909686accf11b4220466fa5a25ea43374301854a0c04b3359dbace605aa166c33905420b32cecc18702cd675e15e99b8ae53068cb9483c8b3ab0f9498d86b52db9674e15b98c7895a631ace8c701339f4ce496ed2dd282d55863cc83e52ac167363799416b397027c0da58cf856e1b4cc6759c98d9a0d24ac099c79ce65202ce2c0932f5558162028701057a5812ce1c9531216176aa46c557291a176ace0c0dd0e2e4dec363833e904f18ac37c8826b37f03041a159bda5be2472cddc50d0e8966e638184ad273164b625a992cb36f037410e59b58d7a0c12cd9c50d09d966c637092d0b35f1b9418159ad9a32086a32ec6f90cb9274615b86dd13a166ae4b6953eaadb4b7cab659a982020382cd3c5f3296d4af61fd92bcb34b105c1129170b3475d4444259a18dc61fa212ed95f04b90e661cc877cb33f1274280585ba53222120c1c18330b5667623987b50e1e24f2ccdc3ff33254e1e380950490e34e1c966437381ba0ce21b8c37306e220244388250a577069430492bb0bb9643e1fc990eb3335a9c22e849d0e79665e84a92890a9a497accac605294529b63008a6cb3271c043fb5991834617ac487598f8bee1f72b5ed2dd293d1d76b03875d12a64fe44bb96bcac0f1a9cb03598d82764252cc5c21d043202640715989a00a079c8b555cd8e020ffcae687f6a7831c2c9e05987a45648642a6907cb09b1c2cc26598589361692cc1c5a70b4a14fc23b5981853a0d7acbfc7d30e2a4f02b20c07d2c8165f6112819d21f565ee8c39095038a3ea2cbcc1a30afd65de919900503f24342ca2d94507c11d061e986c88cfb19f43a0597587f20f128b6d00921a6077c8b65973896a06941fc86070afd65c624e845cb2df0694c5955c5822e05bcae2596d903210aacb5c09f31c565a644789108cd71c34335556f8dd6046cab759678696) (ReplayFast.packedGroup 6 0x2b14b83839d1da139d62828f0e9ccf0aa4c404ca5873e5c4a575cf0f1dc618ec7584ac5958a18c431a82a904fe14143b587790ee218bc3b1948b0ba6170ca4e8f0f1dc63ac475c8eef0cae18ec7164ac58a0a1dac35b86c10c5e1abc31886331e1e3b8c7588ec50c762bdc7178e2d0e460d341a5948b1df2329467881952ca23d3498e8eb9067a195cb998eee934706a40d593788a0b3b4415685052a220ef43178631125a1294b879b3b27b21f0c3bb839f0f9e268c48f8e7493471414b879b3b055a54449ec83bd073e0e741c0862f0c6224b4252847f0f8618d413f8eb113463be47628e6701fa3bfc75c8e7102f60d3442649a38a0a5c3cd9d82ad2a224f643e187770f9e5c8c70b45058f8666f44d197b10ed61adc35f87770c62014c0288057160214142d48ac527d22baada5c7eb0bf95ec6cde89a30f865ec40868624af631a4c15687770c5e18cc99197b11ad2115c3e757b18f8618bc31985452f625c8acdec6930f860ab435b87770c5e1abc31987430a56115c53d93230f9e66f24d1c62f0c6212944d15b4986223b12da2c2ad0ed618bc3188763125a3accda259bdae4635a2b47d581337a5a3a505ca0714165e6aa2cd4591cc307140dd8e60b68f18bc31a9b2cb68b1adc35787429ceb3be47228ee31cea5c8eb918e709ceb131c6e54e4b9cea392c0ef8e88a8b35164731435f80ea01c41af5b438412622ada0c8c508c5652625a9948b67f061411a5397a72e24d2c20d2c33082613ad9ec17b2b3d6cee3178631367301f403d8696b66f1bc4b695b35853a0da2bf1c49f2fc56cce3918ec4b66338342ff8deab65f18bc31a82f1365b0a8c134489d86da1e2415b824f290222741c55b2b8f92129ca525b29894e1a5abc4c70b2f11291652289b4ab07560c70b59c985666722a74c79729d16c9e2e1959cb64b6c9487d81c31ebd6c960de81c91ea16c76d8e905f03923cd2d8ec1c736396c8e08698c4b64346ac8fb82dd1f556c7e367938eb63b072c7af5b1b87fe6c663d196bcb62f0ffc1a591dcb62b4a0494891f52352497c7d49029251e138c39182dd01696516ca283dab03b1ab4c0e51498086010402290631ece07148a45b13849e04ec8315b118dd219fcb115b0f868e0d345105b0d8b7e1f12d85c39f07795e6e3498695010949fe356979aa4e749fc81384df24e56c2681084e724d96c1e941927709be40aad82c67f1a7d6c0e7d19137037e423a3d8c70d0f6264a2d80c4b527154eae9bd93aab3671a0cbe153ef8dba4fbabc4c6e506aa4ee43a180c133653df6022978888eb12643cf859b006211d27b5cf6b1efa0a7c13d5aff85661b741ff87010bda12c4a01896b12c6248494c875133254fd615993f48b572b4c3c18aa70b562beaae6c7832b996bf6d7e860f0c163092d7ecc370c2237c2c4ed89d0dd219fcb159622b5f716142c590e8b5f302ec05f86e501296bde264961589c65852992c421242113ce24b93250a5a13cc3645af5872e5b82be4c0572f9154660579519259566fe13799bea42b485483c854d244d6bce2f5813b2d214c262589308b2e70af4cb95af1880a6bbe38088a6b4231e94d0852a78df20adc36f92a6b5db1e2c1c655d58dd60f9c16495d50fe16bae2f694b6b0b361641e15307896a63a498384f0aaff07147c1500b83b2402a1e4c6010a6a6844abf83c912ea06cad74c963277a62bad73c7490fed6b963d2860f0ff94d4e3d393528ebb14c43d2875cb5c712e406c850ab1db0fec30087a50a6a068c2f19a1131d9535e0d194d6b293181c2ef585381ee614aafdc6d32bf54e563ed896b12c66524d55469b8c521b549ca893489af1d5c3a587510eb21a6a268c4d70d3a1342c91c6db0bda648ab01d9a71d0a558a453c8a735c61d3cb015ae38fee1d24453552787f2549ad70c6cf0fb50f1e36e82b7115e25b42f881a30fc21d3c1e35adf8dae1e042f687e0b5bb205c4bd891127f21a961fd86a4b5b71e4cb15827b053e0eaad6bc2a704d10dee1bd82d307c13d060578f40b0df12c4d6b551baa36555221bc6e12df24f04a7084370ece61bad6cd3bd2532177c2ee86a30ea61ff2d6bc5ef0bbe568c94b53538df64d4a957c5350c021e949575833896a60cad6ac78b02760e3aae7c14d2e76573acf2c5f90db6553ac1bc09300694bce97985dea8171c041ff87fc91631d6c3a984051162502ac15c75b0ea61d341fd982b33ca60dc3ed5ad38f26011402183ae87631e4c1d583a507612ede1a68bb6b5a30adcc7c5213a0ee1544909484d809a2132d67c75b0bc56a7606399250c0e6a72ab9c6e52ae56b363568500b59720240558810afc3478c31d91928653040c1949980a2c7080cbf04223844602ac0e74f85a2c63e12d64c1850b4d6b1e2f48e98a9fb1134cd394fd29896b160579a42b58718243008c2ab5831c242805abf81fa03dc172550fa77a543ad5ec7f9357710045895ab98dfe1c046665ab78de61c04672557b87fe55ead5ad3590ff56ace0d8961905920c1216dc6a905b56ac60849618a7df0acc49b46a58ff61fe435293eeb55f1b1c27e8342b55b113449d5aab857a64b2d54c533089a179c2ad53bb8c0a4eeab54c44d2d52558a9bac6cd0be611349ba99a694db1e945365aa78de61feab6ac5330bd25b5247cc7a711f16a96088852cb547180c46c5375a6ea643249ec46f1279))))) (q (q (q (ReplayFast.packedGroup 6 0x6c00e80450de629c451487d10f1a046c3759b5d131e0c0c1bf8a4902760fec1b6908327421fdc3ae832f064e298c3d08a590ce21df42ca87c8a10b42142f28efb36f228fc3c39b6d00e601c403a80770daa3a644b5896327ee246494c920137120b1453486f314526e2c53192ff0f466d54a2b93e30cea0fd44e09a1b0cb260ec26e8a50b717293c74c896911da6de43c3862936da1134b018a5d26ea19cc528958514b21e94298855b0706254a900c93913d942165279b793716010c0238a3f089a17cc842960300e601d41de8a29070a4802393c6f30e4d6e2e5389b8737133bec4f65b878dd66942dafc6e334a13bee51f8a29131e6de40218045362528fedbc9b6d008a011c77d8a37345e0fb43c7865136d6290451f867313d21e0c37996d29df73bec52f9b6b13d93bee77d9b5f36f22a844d48043008204ec0578f34b70b478c2638f7a9df7011402392c512d64fdc48c8efb14be1e3c2d5c6530fae0b5cdbc9b6d008a011c37685ab0f1e19442f9867337062a9a77dc04707da297a2d5c6b50d5a1f5c16b9b790a8a6db40388045008e01d41b486ed0f1e194433f8673370616ac57d83f51df6256adc1c6f326fd6dae022804736d53a16aaa8e8525694f6e36f93dab7031e04a595b79b6f26e0452b49cf8bf6273adc0c04700865cdcdb68a5f36c229641f68a4f14d21bccdb84af3808e2bcc1f68b02b6fb1f7c2f289ceb6f36de4dbe49a18bf22682dbfc7ad0d061f12dbeca57139e17942fd8e9914e16deebfc87ceb6f3295c02380432e6e258c94c9b6d14b2673453494170df2298cdbbc7ad0d0655963c895648c9f1b8432756c78de61b3cb635b75b5ba4b32db9c043008e14e42de857cb6e312c42f6938aa4c701040238fad24c6131c9425b6f808a011c3cd93518dc2194a87ac62926a13d6e82c8f5b037e43d27efc1f303d642e27ddcfdf03de3eeadb6d48914ed3f967f285dc95272a4c4da8043003600640d181b520996dae3c794dab6d311340578f70b6cf02bc2268f9aa8a30f94a285b659e4e414c0dd9040b6c711849a44a91950e68bc5485b6194be6d7ed178a70b6bb0f9c9a15b5b87c65142dacc08701d6584cd2a54c38f0e530ace3d9c72b016d5e22692b4b6ab1b3c9d25a2f8f2a68ba9a1c2c50dd64d0ada9c05500a21b1c35d8342b69f0414da746658542126c3328696b43b1254d0e5b5183520df4c355b4f892e13e429656e98fa21f541f7456f8ac215bc3be52558dae5ba2927db4f24aa137c9275b4f89ce138c9264f0786623c1ada6c11b0bf93afe77184432e45395e17b98a29ca3395c72880f11d7d6d26b0c8216b68f18c431997f4a94b1294a52487f8862118a0aac87f02a96cce24193309c93040c72457a5903a371475ac1bb2f492c065808eb4b65f3a440dc8e6ca847123c28b94230b693ad6027804d1d696cae1569322b61713e4330575da8261f1a776ceed2eb958460b79610b58b20b405859bd821e08d2a52c62f0c621ceca5258378ae253e22adc5310ab53b8e77198372ebb5d74a4558379dda3b8abf1c1072fe15ec6083819304693c3e7879b331df15da60ba858b2b3d3bf624f84569def0ab4bc297689ddb1734bf14ee99e0a3bac2c68e809dcf3b9c77b84df1dd939fe77e8e7d9cfe16142c48e7c9cff3ba42c68e7eab2b0614aca4ed180a6049c7684e639cc63a7c0e58e38aebb18bc31996a09dcf138c2738ee6ac27584c058573982ea5efab55c48f0b7159f63b58777283f014c02b85a8a7d332943f54eef839205c41174ed99b8a4c52768c6350c660104c1b4ec9811203d40584e4f8dae5aaa724c32d2eb932a60c898e6958b04049894a7b81f608ba53ac1171951220672781d703b23922360c05100aa0d0a282ca7511020fd435b86c1158a507c7648cc9068629ec3178d7b0a0a1de43b197b106aa31dcda38eb11da2093c68283f1075e5ce41f04ac591020fd431886351db20a0c5628cc89db3141444083f50ed61adc360876306763bbc3e34ec994ee29ec44083f50d821de446183fd07c2268c5ff488194ea22049f48ec51db23bbc282962514f61dac35b86c10ec61f240c9967d1b066cec1a58cc9067a3ae6105823491033b444408d8514eb1abc3b187e927d219cc3178d7b023631dc36c85fb1aa635a4d628b60910314143b587630f8e5ec439d86730c5e35ec3c086d5365e507c1a28a7514f2141476c8ec91d623ae449a8ef9052208dc4b5896f1506206431e8429091205f407d881f110209cc1858415079e2d8474b81bb31c2391417b8c76acfb1adc3578743021e59f2bd8c5050ed618bc318876336561f1aa0fc6310c6a0a7413f4f4d9e9a015435b86c10816507c7a6c7791e9939e608097f09c9f39e40f58e4eae73010c31a86330132048401a5733879e0fbab87c6cf0daa38bab83c1a503462c9a9f4c5052e714f6635787630fd13bbe3188635054209fa562ceb936923b62282c505158a3bbc2e6948aa6f3020404183bc9ddf5f8ca454e75831a6c2a580c6310c6a5c12575c58b2f892b1658085050d5e2b1435b873f365e1cf408882a90ed65944317948b032a2baca0c4b0196021414a454b01958a141435b86af1602128c39e4b01832a39d456285050d6e1abc31886350c661d8c39e873f0fd60aa4088827f2f0a5e0c40080352f922c0475c86571ddd3d364d1986a958b) (ReplayFast.packedGroup 6 0xdc19380710032007c023807701c62b0423b89d1a49e404480984dd201d26a6b758872934321cc4e780372dd62b6a439c98b139e68bc01b8071003e01d403b887315b62a6c56987ab266e5434557852d159e11dc34b850f0cea6c9c9358461159121ce4c58037064e01c403a89a9144e2ab458389b51342281c1b1834910e5268601b89a913425b945228a929353273cd17801b003e01d403b87ab2a1a1a5cd9385430f56529c3c687d10ffe1ab435b87eb0efa0e4ca30498b8fae6d82439c041008e6da239fc0370e7e2aec3838a06895f00dc556844d15b50dc620282bd32f1019e2f59994806f0c9c0388075006e0d9c2579a2f13de1c041ff88730696262c15e80671342582c214842513520dc451b49a993de262c15e83ff0e020c9c0388075006e0d9c9f88941008a21cc1a580470d9a5f84cb3406793160efc4f7887306960ffc193807100ea00dc1b380670fe601140238415231a475c4d4894136c21b3431d99669353262c4f787012ea227b24c5c4af13165144524498b864e01c403a803706ce12bc022898b26b629224c5c9ed10e627bc1a5832700e201d401b836723aa27bc439834b064e01c403a803706ce12bcd178067008601044c589d1152227cc4d4498b93de21cc1a5832700e201d401b836700860104516898b13e741bc7bd9b17037e0f3c88649d190e627bc1a5832700e201d401b8367008a011cbf08e8690e700dc534444b837e443216fc045008e657c32886cb30c109c675d822e828713248ef403793de21cc1ff827105661c041a389d1333625e444a831d06424fd44be881905ae0c9c1af8043008200dc0228047232641bc8f18f7b1d864a74214829105be03ac0438179038a4aa426080b31056210443a88210286112cba449d180ce29c43d1827105ae0c9c37196bf14c521ce13889ef068e0ffc380806713a21e8c43986e3345e0b5c193835f008a5afc8c9824f15d921ce38d8afd15e6241cc27826f110a224443949d193de09c416b832706be0d1c1ff871b00ce4a74ccd897912fa222c40c984f08522bccd17837186e226a2138c27100ce12cc502897f8dca2002259c6e32b3109c613884af80ce29c21b8c0430442108c8a4838520dd09c64f983e714921b8c4f9878d34a227e44e89a2f13de1c0420282bd13f609c4b04867315760d144ff960506da12c4518427193de101438082bd27e2247400e8075064e09f4021804713f609c43d287a3147e2a8c57089732e6e2b3a138c9ef080a1c0415e960927e2247401b99932c0a25e43a7836d27ee28c44bf8a37147612cc257863f0cb609c41b849ff93de101438082bd2c161e84b8c94a693f7007403a832704fa27bc4fd836d2c0a1e8c51f86d7154527ee51886d7146d27e634187ad2dc618543e249f38dc627bc193835f07fe69442f296bf14024e844ba9389139e68044fc999513e927461f489ec93430c9c038807507d20d9c17f48a786ce0c0a033c9ef07fe274445389a136b60dd4d6983b500ce1e0c52b406780ce4ed44f649a1949e229c4f985f3134127ce5278a290f0a229c03386cf008a677c9d2896314c6295c94c989326c6297c3a9844d2a02263a4f7c327141d27461938a0f1492019c367898d880a48024c2c81335c1229e45380670d9e6df2453c96325321e44db98a59339a019e193806714421c047428ad313e6010c023973736e22b8a033c04707da019c97d89f3064e229c50689e3143a093c19389e30fae0104022898507e63d82453d2fb13da019c52f82b30e0227cc039807100ea01dc49a869b12d62a0c45380af09824ad44c648a7926a25ac44589f305661b6c173824f1451019e1938a0f25f627cc03389fb0db61c044e889ff150e0acc45349d1a5f627cc03389fb0db61e044e88ef113dd27463c089d11491019e033801b0032007cdb799e893f70c9c507837535a60ed44f989fb13fe26a494e80af0e9263824fdc3ff0e020dd4d6983b50faa27cc36d8e850f02514c9cb9505068e1e944fc8a012dc227ea97dc6e525f5421638299b293e7421455389f325f71f5c4005201857a6bba842ce85210a2a9c54d9b6f064e48041ba9ad3076a2854550834707fe4e5a900ca7f0dba0adcd789200914f10144535201864e2852842ce85154e295c5188327141e1e14db7984115413bee3c186052da93a1653487830a8a0c9c50783ff00ea007413d804707da241c52f8a630daa4bec9d249f38dca27ca51fc04707da241c57649ab8bd21e0c36d94b1259924e622685f31d0919e63c786508b57197433c4327947e29c42d5893914d216ac1939b6d36b626acdbc854514a2258c9de929925be4d8c52487530eaa4becb94898e94a31e0cd704a3f8b560c9c1f493428b576de42d587870f066d822d5c9ed0b566de4db0898f149e01040239b668b574b0c4b593f7123216ac51f8a5e8b570c9c3c98045008e0fb42d54a3fb6f217a49618963277a6db4cca8a6d12d624644688a5914a228fc53496c53706656c5314a3fb6f217a49de9b6d332a29445368a590c521b749f98a4f14c61134b0184b10df20b6c9cc45958daa1e0c22685f32a850c9e77d89ed058a4214dbc8a3f0f0e6db403980430082011403a83bd0b2a0c9c4ba897d257e20645388a290dd66d744c78303149204ec1a283fb2b6610a40dd8f348b2b24e45344327858a6de4db680430082)) (q (ReplayFast.packedGroup 6 0x283c00c80370f560c644f64019803200741fb8a48803b0104193830d006e006400e8075003e2a1c3c0827b00862a3c37b96d30ce6636c17f4043add600da00fc04105660d1c186801f126a297a00fc01f12c625bc96f8819078210941b583b535a5010602183f70081010e0228047003e1e4c32886730a121b841598347061a1b7400c8a8f14fe1bdc16f96d312861d2c409888727de130c3ef4041808a011c00f85090dc229a40228047003e1e4c3288673068e0c3437b82df2da6250c3a79a22806f00dc53b4019806e0064556801f0f26010c02292d5006e00644da830d0be20f8c5038327144e6544445896b2b2d006e4b587de8033007c3c98043008a4b541f1835f0032103c9d98327361e2684501401986be007c3c98043008a4b541f1832700e601c403a80770032261c1a389828033007c3c98043008a4b541f1835f09d601cc00d816300e208d400c832701be0104112864f13c66c3c9d983cf2936510c50a81eb1e81193e1af801f0f26010c02292d507c60d1c4f644eb864e26f41a389b886bf130400f807100e61e4c021804525aa08d419383e306be006c00c898f09d608944e044eb835e1cfa260c7ab352d12be3d593ac861b12bc538401f861a19cc00f8045008e130433c8aa08983007c2608aa7064e28541a5830d00e201d41b3864e861b130400f8aa7061a007c51484af15520e26d4a963e861b0c9c00f8a1485ff2a2433a8a8684fb1e149f6401f89820c9c0388041008e01d417f801f06ce6e1200fc801003e130455c82ff064e285c03880770a5a1a6c03a83490e4627d4931950d04f90bfe400801f09822ae41938a17069601c4260832700ea0d9c40084c100e201dc29691ee803f0bfc19384c114421bd451484af14461e14287801f2ff6278a13edb6b0d2d007e34d801f064e130417f8a210a1e1bd42578a230db628a400e807504fa25ac48c87250ce624ea13ec6db2c79007e19384c105fe288428786f5095e288c36d8a290f0a01c403b88010a5a00640718041003a007c023807504fa11dc50f89d1061a13ac2738fa1238a13341c444eb864e130417f8a210a1e1bd42578a230db628a43c2807100ee2004296801901c613ac7f483898fc2195cb66430d895e0c9c51186db0f0a01040228f9d234613343f0896b12326dac392863b14390bfe18686df056612b434d8a29098212bc17f850f16064b144b598fb2a1a2bea17fc07109820c9c03a82ff06c601dc400852d0032038c514804107120d2449c82dd0cd63c721c4c6df056601c4260832700ea0bfc1b18703095a01dc400852d145212bc021804520d2463c75e8389126e631c4a1896b0e521f6c581430d85fe13042578a03061a2812335c3270086010400e80451e5a3d8c7ba838506263daa18cc7ff0d5a229a17fc31905fe0fd4335807100ee1304400852d0d36006419380e30082007c02393ff08ee27442638f2109ba3c6a335c3f50d362004193801d003e01d403b84e309be0c6c9ff827d08ee470217fc66b09820c642578b030db61a6c5148041008e4adc54782ff018e138c4eb840f1f26131c91b42ff803201c4193880101c6130403a89a906ce130434d840f13ae006403883271002038c039804300820bfc4d883cf046a0894a2149a98082011c80384c71e310c66260866b145201c403b88010a5a006419380e300e6010c03a893906323ecc1c283bd1ff50c6633584c1095e2c0c36d8a290f0a01c403b88010a5a031c4eb89a9062a0c644e799b912c66baa4e7c4c1064e01c403a83671d7926a626084af16061b6c0388077100214b434d8a29256e2a3c207923e927313042578b030db628a43c2870300e201dc400852d0d36006419380e3008201140238ead233e3f8c7b180c7099a275ca5b896b12c61fb4ceb8319151e103c8cd466b80e201dc26088010a5a143c260832700e201d41b3834b23dd0c363688a290f0a0c343ed44eb8082011c80884cd1e390c3628786d10e0612b4038807709822004296869b00320c9c071801d00ea25ac4b1943112321ca43928673127213ac72a845f337219ac186827d1fd124e628786d1064e007403a830f062666e413d8eb69003519434dc03709822c1c2578b09064e289c514963f12d62464bb1867300e201d41b38045008e1a6c33c8af68d3700dc1938a27095e2c24b1f896b12325d8c1a5864f808a011cbf044c18c9e12bc49c8a41064e283402383ed0d0628dc4008a3b0f021b9439b86fd146227a4159834731c21a6c26091e28c9f12bc49c864f064e283440086e506be27a41a391f88c9f24e41938a0d095e011402386730c9e28dc40086e506be27a41a397e092ff14d42f0464f808a011c3274939895e29c401b89a92dd62b6c556803700ea01cc0388077008e0fb4a0c84af127225fc50349a98f2200dc4f78a7700ea12bc3d5880128be1b94339804707da27b47438a5e93430c9cd87834b13c5262e0e281b91e8524ee13d98da914f0c9c0388041008a01d435e8707114d21ce3f486eb07d51cfe021804128951ce63c4956a895f1f4401b83270032007c4e7898b0c5221cc3719a510bca26a42828a27155a12bc36b89a111fe2b0425d870313e6143449d82b105661ce439f49f3adc627ca4d0c98b006e26a455686d710e626d44d0878700e601c43399a4312e602bc4928a0b11e255dc5229aa893e7) (q (ReplayFast.packedGroup 6 0x267cb7584b10a6a56a456c88cd0c024ef42ed455995321b7c01c803d007e0d344cf82e1272656a216fc5af007a00fc01d82df0f0e1b64321892511e214cc2ac42df8b9a403ccb285af007a00fc01d8a9f20226d7c2f282df134e404e47692e2a02300fc578834d23c600e401e803f2342609c7cd500f8b5e00e401e803f007653c42f2861505be23bc468888b05c20d14d45834d135f00e401f8aa5135e401e36f95a89ff714ac1ae87449fd71b949e68eb711fd3fa61a68039007a0b8278ec6cd1e393f8e2fa8039007e56a4a7a8ef09f670d341704f9d8f0e5a0a7b8c7cd318a1d127b5c231046602127b1c95f26fa4c7a7b0da07303113fe34484fe9e9b0ed43e64f41807200fc25885ed09a9227e1b6889e9e3b00f401f86750c81227e299878b323a227c1c74f1b807a00fc3c486429e33217429988ed32393bde3a7874d007200ec0d181d12e56216a778c53332393bbe2f887df267663a2772c6e905920f8cc5c82653155006e468801a9d971e0c2f48533323a23bc4688039007e1b6cc7a4319830e082418c4aef81ea0a245778ec89d7b1e9c23086fb0bfe12d429a942909d1006600c8f4c934700644d14ebb80326d1275bc0192f353ad600c97c89d6700649fd4ead8032662a753c0192ab13a1e00c9a149d0b0064ab04b0b80322c2a55bc019156d395600c980486f300641bc4dc98032504a6c6c0192fc922ae00c88aa897f006425f4b0980324832583c0192bcd2c0e00c949695ff0064a4c4afd8032363257dc01929292bde00c938294ab006452a4af380323aca56bc01915ad252600c894892cf00644b34aed80324e9a573c01926392b8e00c9310806b006401a408580320212570c70115110f5e10283d72fe2062cc45807b0202043c3a287070d061d0c35a984904fe0cf4b75841a82872b840a191eb098e47820a1c4cd02852b867bb8f75098a3dc256dcb3f068e2cba33ecb31166e23e458643d7840a548456d8107021a043c08082050e0e2b8420d84172ae60f5ca27833d262e19f49804ae1803208143838adb021a043c0349a870e8a5c7c0d8984935ae513a56dd6eb040a2b6c20b8ca914892b6e3c9820526260f3c11a85d51dca1f22569c76f0f912b3e5738abd11f22bfa426c2dd10992b2618282cb059206b2560cf8d05ba4662383c70732a92aee140953105421f3255cc5c30c392abe3bb876d0ee61d94ced4aad84625172554dab535c12a9eb8e87ea954752b40fb81e521752a8627181f90a2e4ab4bcb4a2d8dee28b2500c04f1401273e4e7962a9537063cb21427d86da09f254bc0f31ddd2a4e0c68ef6952317fc98343c98f4a0f22426c03d10992a3e36b993685b71a7c16d4a898f4a60b2543c7832da9203e026880e94ff17a492e4a238d9a288a2b0c7730ac11cfe287873e94ef1f54a6a48b18e0222c2538c787355129a638b9aae91f31bec47c4a638dae690a52fc6d72d5129662f79a4c871b1e2c1c64a578dae629a50bca171b91007e0b7801e81c30414070487f890221fa275c37509d5036e25c80da808312640204a4f8a7e599a524c0eb34a929163c99524900f1e4c40343ab8f260eaa520c04b21d128fe10196f0947706340c787cc946f05dcbc74a31880657921d6c793075928b63699844901f08dc40748278f46209a514c5e72a85289e2f798de94471bc49ee45158dea1452510c7932d0d287e20499f2871b0db41c6479d8da65aea0ffc19d03fd19363ce864c943b0154b2b4a178eca5a8a50ac4353029283e2fb9500941b1b44c864a0b8032129c1558ad6940f5bfca0889a0940b0804aa5401f822e04f2003c4c7001620ac05980070022007a501c2f324f5280607d9b329003131c400492b83f205bc08b858d136224aa4ffc9ff22e246240fe8fe093ff27fc92481e5205527fe0f481e7201927ee8b5841f23f927d63d7958893e7439c0f5902893df07647e149ed83ae439a2d4c5390b5127a629c85bf114d16a602b80530b7e1ebc2d449e3a1ba137c86f49d7a59a5ab44b949cf80321c2c98087ad0d0656ac14d93170f264fea1d7c793075d15ce3c985731d4d237646e894a93830244bd549bd80325e824dcc58d281915be0c7856f2c8526d601c97a4936320e446380cb0022118a40fc03901ee207a4d4c2a507425b9cb2a49a183ce08ba070c4f901c1263e2178454930f05d4acf49838a721ebc54b47618cb21d84274493b80321db43e297f9055a4da249cc01911561cec94a493781ba1c5c20594748b5b006438b87b508e619c4d149ae304f24e9ca4b81610b59229e3c8857a900303cc75a479f891212449284561831e1584b21473f895a1bd4274469b821e5fc233cc315062646f2335cff51fd60c4480446518f5e1e44d86464f8f120adcce38ecb083a5a3a2aed07d038a3e322aac02d006206d2275c79307c60eaa261c43b22e210748af443b884669221e0c1052c710d7eaf1941b2ec10c9e0c38319928e1e4cd29430d841e53b2168c17502ad036e16880db01450bfe3c686730cea1f143d68d3e85bf15743a6855481bf22bc9fc881712de4f0c2f04077a77a4b7c9f5407580320214a0982ab0f8d01ce00c811111565d72038c6e10d12588a023d401315d011621d97ae8087006402994348083166c3cf803108f100de3c185e92962621200fc03f098e1224a79401d8d5a1af41834019864e) (ReplayFast.packedGroup 6 0x2a62470c0eb12550006262848901ee145c47188e1117e3714000977ea6d3120cbc55361847e099a98bc11d091e5ce276fc03b1dbd0cae088873b094a14b2175c23d0656128432393172ef60baa9a5c1172ed94d0eb3996d8949b543c4b18a4ca66f6b74c764fdf83b23f7a98ec6fd0c5668645a884ad16a519f633e8b34a623143cd3453079c3e4bac6e94e73849e52047399562a403576c9004b478f0e1e2c5a352ffa08643c40e28f46a5f719ccc8152e78c024b3294ec02b2539090e121827e9fa3054487b81d703be3f42971c4b103654b560d18c0ca5835c1c6085111a222412c1c290fea253377466b8c871a2667246ec4d6d8f461e946b65125a24a44a42638f46a5731e342fd85cd2d494adec2e8eaca0ab06fc0dd9054a3d7040c0424f7f825e47aa7b2cf331efe0e147b252ada55a3e9c79981c11e9d4ab6956913d0396412a956c1bf0386424a954c78d0fa21abc3f397770af54a76014837e8e3f02bc36982b7096263ac0d184d3921a2444468888b27f2134cc66871f319d498e2f5838ca4bb01541508084a4a3425c0dc9188871b0db429981a32e560e32927c7ad0f9148ded0e999f08b948360c39a52a347468ca3441b38346619c0d95201b2225c4c0a787ad351d47aea8381b499bb1bdc37a86f119b9478629a85331929477e292851f0109475e35986ad00a2015c28551bd8f0e1e2c69651a38f5e169486f87c508e624b28d0c6092ea94586300860517013bc67789160a0f73e2c83d81c522d1248e40b95688e731ce449192b49d5f423c92c926d24fa4a0c810854d1d5d467e3d793bea3371624b9c518f977a06745965143a21a44dc3919142a31b1184548514983f642a286fc7af330a1f12360c6b50d5a1b02657ccaf08122f5a808c4031a8a10245f64403880a100c5ff466d8f5a19b2807c1a3306519b633f866c8ad315a4cb24fe3af065e140da4fb3b3f60f146b646ab856e1b7c3554f9d8c761234af54333866625c43644f4189623c7637c938a9e331e4c1ba83e52fcd3bde84a95db25113bc6abf90729ddb17ec9734cf38a461892669c77d1dda15da628c5eb0c121004d79819d35b2216a57ac0790779193e1b6864e87b70df40d483da853f09ec14f82a10f8d2bc622694c12ac52b4637982b7069a0fecba889f92c122504c68475d8f160db43ae4ac78dbe4d8206ac0d506a667e255ac36d21e92ac61fd87f7258256ca552c6f90de633ca54fc45508ae1e6c2bd4a998b1616e2350c6a30d42670a418d7a7098e20c2546cc511902031c5df4a85869a0d1c6694a818c12177253ec62f0f1e1df2537c2b30962654436f888f2fd9299638d96c094c36bb409d9914949b1f7c3ee86990e924f5251ec9d72a124c3a0aac6e92c45004e1448013106e0324006800f02a928ce27180cc9463103ca974a2f843257d410b4a2b896217bc2ed4a2585460eaa50cc7ad0cfe1e3c3e341b3834606ca039c78d0d0650dcb719929294e1f14251819500e51d6e0d192ca8b9f1eb434285ce836725ec45783c30eb606ca4fec75b078526563d68683286e2654a2f43c58df251ea0d9cfe5078a1d540d9438d91d622643c5813b071a5a5c2ab49f9856e1bcc1a699a330ed27dec7b983893e34d9c9a349eb87ee4e524e4c4b135d617b4b6b49af8346265e2f88996934f1d3cd70499f8dc61e344fc9b5e932f641c9fc80df12de4d2a293c5272e592656155829d14c90c7626b82bd0d9e1bdc1a587df12d6258c4b788951232248496f88192fde0c74cb09967320e28c4214842501e2136c146953c93131b7c44588d1015e4ae2467c349313d22a605e80bf0052561a0e8c4b12715006e00d81d0913f1ebc2e19482911b17fc9ea48898be21f7a00dc01b149921e63c885cd0db31eac3e4464187724c8a2acc10b0a59134624e852c88430a941de42e787f622a43fb42df87ee21e200dc6db0bda006c7a041d194c2074453741d3807200fc2f384b10da268c477841d183a60b7c01c803d03a21bac37389f114be27f20e8c9eb0f1a1facd2885e52aee5b9401e803b03a2265444f898883a300e401e803f03a229f45158a5f0f162a147f18ef10da223bc54688d100e21a2426882f13375074601c803b03463bdc78c81d085bf074c01c803d00760b7c4fb86eb2aee5b94d288a33150217941b6899f03463bdcc8b42dfa68e1bac4f541d388420b9c2ac86df05be1e340e986d915a22bc42fd975b0c82249446989ae8c8300f401f92b50c8228f433987c50f9a0e7cb2546d9807200f41a682e11112223448b88d31e3a1b620e9c2e70dce53c49a385e503a51b6636f8039007e56a44d34559807200f454c8aa50bf60d3417094f111122a7c48b8f1c85cf10841738aa5069a00e401e803f05c2222448b88ed1f3a2a7c37394f10bca3bc44cb878b1dee28bcb6e8a7c85cf00e401e803f0dbe179c52f98f5119e2354476888f1de21e2c2ac82e105ce0d3415b8a8d07ca28f22acc039007a4ba47d98af088430b7cbaf9b5f0bca074c52686df36be179401c803d007e63d452f88cd11aa4ef444792cd05c20d141a396eb340210843009995156a6a34558442195ea2894385979483a700e401e803f00762a644cf86df2b52233446a929910c6223c0e9969105c2654421089c914324e84b248ad885bf00e401f85cd0b860b7c5638a990dbe15645689b5f0bca)))) (q (q (ReplayFast.packedGroup 6 0x47d43919290a96f47d4837855123c53ec6a5b8c310bda30520eccfb103b23f540ef90a8a96f179c2f48c18a96354dc4f74fc98e3618c43179b291e1d07660ec8fc8a7f7040c03a49ed93da461a967db1d12ad3f468288fd0a35f41bc3919098a3171bb48f750f7a7f644324f6c9ed227d41268c1908f037244da7e8c98b1d5e42ac96790ec93df41247e889ef21ed255e4ab91868cf3450c82081b9211d19ae33c866b235e4762882c3dd07e141a68829069037245528a8d06f03724432820d18b22b53ce60e381bd20813c9679c8f2488236124a2081af15da1042833d0b703ee3f727b6d1511eda419a0b9c675166d004e0b980129edb07147b654ad841e5d5a120d06b2b8a430a0dbc49f32ca635ca89962314fa06dcc908240a93700cc2a14f8986ea69027a2cf451f1206ec88e54598be230627dad30104860eba4c5d459131606ec7924f499632143c58b4f1f837207147a44cb99e3e3ed21edd6f907b632e2a4cc7d32ce946be18d91aea92f0de48bd54958e2a0d9ca2850ad831e587a852c04b215912363cf848d2f7941267e890a49eeb127ca894f319eea071483442ed85f20bb24abc957209206ec79854818d9e3bbaa2cc98b207d3986a408b0e9c6b516471c8e611c6a06e471b4f45839206f47a25039855647aa79ecf3d038a40e2a40cb2516422c4458f8675071119e633c866aa8f70a741215475a54265141f7456f8ade5ddaa30c12f079e672aa2fc093024206d2a28c6ad33693c9ea2898c9038e072479354519eaa630c8295367881e0872828d36720a1510e3e981892ce950a624c847a85fb0bbc17e4f59837e3d6278fc1c5038e3c7a9d1d791043949ae314862b1c59495e1559872a49b2fb41fd8bfea39f1accc93448d891a121c926430f85b20c3cdac514d83125e427f3c04f009a01247f34ffd9ffa0a8c17882410ef93cae01d803f00723caa7ded14d1f791206935848124ad42b602791cea0a342b4817817320a1002e266800aa29b03e49d14fbda74603f407a8f589e4700ec01e80391e45104604c850681ff0a54144914c812303fc04884112c192ede0258fbc94030d2c5db486b8a0e11e628184b708f11e7e07d822f10d621b44108a010f3d42fe02590be9fe703e47f94fdb9fb63fcaa0dc1d703c2078c896536782ee4d9a7edc0fd1fb52a5e0f18a968017002ca0d9428a86b5eb4019823d2c6150a601f882110561334bbf801129e5506e415965ea17f013c02690be9f7b01340248fbca833015414e8084a8274b441319a1ca7ff456c7fc81df21894fee8ad81d721894a161c9877c95472a8c806917103be435a76ac03b1da942b60bc817702de42b28f5c05123d520068868f7b1002478a93cc055010949b693c9285090e49b293cc491090649e29a5c2a305520ea27b9c79307721f2a79ccf391ef23dcc2c6934aa7474e8c07980fb1ee94e8e7a980f722a94b8657692e0959f2b3c7eb80eb1ea5408681081df21c14d9e0be81712061418602880ff01093fceaf990611fe54c2e15182a9075d2b3e07980ed1e2d1cb656789da8e571cb434c872aa5db35b43fe4477894210d4d0e867f08ed314e1a6834b18a5480e89b918303ae4382376d2030846460a322c6450dd942d60bb90b49fb703bc7ed52d180ae12540425271823a07bcb9e525384864c0498551cf80923f028e1c0ef01ea3c528dad6132f2d46c608b81588823104407151ad80965da28d2c1872f2140b687581df205942d60bd816f216940de0b8817f206d279e1a6834b13cd438e37490d98f1e4b42860c4892f7515be1cd856e9077137cb8a883b10fd42f6104930d0631409681290bd052e0a248da50bda04a46b414691cea04b0a2c14c8295236132e6aa2803488132fbc2048cb8a02b25d40ce938915013f7e9d19b6480270c4c0094fcb837606e479a4fc983ae07747e2492b89ce24aa7ddc3e526313ec67d88fdf1f753ec67e4909b03f243e27cfc315002520c610595c6801b4bb42a6800d002a20c2757cf171f6206fc7e54a998906137449548e1ab6a02c2426c7370dd60da2386c77d0ac66352228c7ab0f1a1f44a32936708221ffc9cd823304621ab435b870d100627c43f487eb2e8a59e410582090c2e1f243e28abb2c9e24c4156954915c60e04abb83930b4a572c3be98d51d5e4074329869708fe21342289253202a3e6c84490d911c24982426cfa5204a4244871927111c24a2a228c451218a40ec85e8f3f218203f40bd884c88a305d47cf858b1532114443f4f9fa3d23e7c8d291c301fa21329b3c7ab0f1a1f4492c85fb0c2e4e6ca50950d0f921f1435686b703224c4c3f5807d2efa6ce43be95131262194a92cc7ab0f1a4d9c3f444c5a4b24fec7d484c51f354fee26384c924bd496692c8fa3099a4a029facff909be47a280edb0709c6137480e53f185220a548c940078912001a560cac123a9112e2258f7aa7db2e8c5bb897317214f761ba8b4f27ba1dbc9f6841107ee2cfa9f7c76f0ece1f1c3478691010908560b38214a7db0fec5b053eb8f4a2d5a9eed3d507f22c4a9eac375169d4f0e8c381c120bd4ed629a94e531d13ace3c78eb298ab0d3462a53ad8da2246446884cf344a1c929d3c78b2b4901ce3d68072a72f188430e93958322043c4de45dd8a6a180c2ee5393858a4e0e31786e90d910e663c98398a6fb0484ae14a9982ea) (q (ReplayFast.packedGroup 6 0x1e4c2e694a10d6e1eac3e99513250a02da073c4512a1a006ca449051069e2cfc3c994652a1a522466e955307ea104c07380c116560acc1a4831f11264afc443879d048e0ebc1b59a2127a90d3e78f8fd106960d34a37834f13ca417c87d8f5f218245e205bc7ab01461e4c3e3871b28ca528435684412a1a1af42e9825f07e2694422885d50702173435b948919ba554c1fa87d31f76635ccb280b70e1a57dc073842f0c6e1a441b58281018211649ea8b3f16562ca4d1083491c1d116622c834b069a313a22cc98b101d097e3c98303073a097c13286970f8d110605185cd2a1a5194a4495530b5e0f3c1f2840f07c654dc22c8440891b1f0c90193c288b31734aa9840f2a6e5434a3294890b5e186c418861706624a447968673167e3af433e83491fe90dfe25a8dfe836f1b3cbfe9ae0832b0844a5e4143a3862b3a05bc7ab0fa606240b38031025604a422c40a38286028c05b85cd2a1a554c38d94892b5a23cc1b094a10d6e1ab43d587d30bfa1e343f594a720023dfc3864143aaa6028c05b948928ca1c6c0a180e50326622a0a1c20501cb5904d528622816f554c05185cd29421adc35e86ad2a1a1eac3e9871b01ca129c3de812f016e1fac1e783eb06060a9c34b825b06fe04bc53e987531c502de07287c3016e028caa99733292504c68ac91531fae413c49590aa81cb028ca5086bd0d5a554c3d580e50f1a1faca5383cf032a591c1f540e5816e554c05194a10d7a1ab4b99830502621854820902d01c904c6aa980a32e6602dca32871b0ba61754311852d00f60ef4a4940b78b9a02dc30b87ab0146528435b87d30f7a04bca3284512aa652b435694890ce6458c30d82052e662b249c298d732ee28040a18c1917b60e245e740b7a8ca186c051916308a2064caa982050b9a528435e86ad29121eac3e982352e66185c03d8305036e4364136848c81471734a32871b016e1e3405181310ba66a944abc5fd0c4511062fe833112ae188c75e935513dd04c609894650b9a02dc3c680a30f1e5434a4485fd0662255c3118e6126aa52c2098c5cd016e1e34a5080a30d7a1ab426085fd06620fbc4ab90448147528435d950d28ca50a405b87650b9a1e3ccb284410f1a1ef43b386bd2aa6522438d81931062028c4f9810d06ce01b4151829d048a00d4da181309c97139c80f49f38c36185c489c331252102de2e694a10d5a27cc05b9b4a81cb522453240b793e6185c2ea948928ca1eaca8685af0e36039405b90570206039ca9b81d91d7903fe85481e3228102dea4480e5167e27cc30b950d28ca16bc05b953721e63af205bc9f30c2e18547de948901ca2cfca86801b0baa1734a5086b70d7a1ab4a3294290f561f4c0ea84c12cea0fac16b830312624ccc3e395f7231642fc82880ff045e219c43488c51092371472589130162589c05b801122624284899850f26d1392e1a58f2481cb45544f986170baa5224aa987ab0e3603941b090572bba040c20980e7a9421adc3d587d32cea085a072c9f30c2a185c8aa950d003617542e694a10d6e1af4356946528525224aa986790f8603941f583032bee528435b950d28ca50a43d587d32cea3d62072c6790f561f4c38d83cb081e5774b3a870d01ce03940ec8a011c95039e0899b3901ce00acc9c515593e643de2e685fca1e70d2c87b50018baa23cc17890570f8e194cd9c4f599e3e1af4356867906061f0c99990bf20a251bc07fc0ff20bd27ce2e985cd29421af4356950d28ca50a4a44871b34a20cc47ac89f30c4614b40888105060a4004916921d23a6139c62949f3a8ca5224aa9883129421ab4d2885cd066254342d790f32a6e27ca879cf5929421ab4d2885cd06621af4a4487ab0e3608cc796904520af17542e99458a08b0c14c8c8b2a9eb352843569a510b9a0cc42ea85d30d6e5194aa987ab2a1a16bc38d8f5912ae188c296810507de1f4c207967513de3af27acd4a10d5a69442e683310baa1adca8694652912554c3d587d30b5e20c41f7840f2cea27ce79689f31d793cb689f9095037e3ea278fcf2d208a3c7c8794f2d9eb23c7c0dd8f2c9eb33d6482b4f7f87aa1f4c7bf4f319e6245529ffd8bd22d515be0c7856ea05b3eb40e28f48951b410481693ff0e462a32a79c7bd310d116653e8458a3071d8ca8887c6883f107c8ee4f1781ee03f40788f16a04307147bd4a8da042460a3cfd1831f460714847448d898a2b04546900489031e7cbde848d0901512e79c81c121dd4f0e8a190412e163d228d7d4f3278642540de904ca0d306e48914fd19316512a32bc65723f119e682091430cf206e48d74eafa2b6107c8e840ffa2f23d7c8ad90fb01fe4302725cfbd20d23abc7e8898b09be454a440c8811c95470e07c91c2a9e74f0c0dc81c7227d4f0e9e190faa9db06fc7c650eb838a3d42870d0eb218a1c8c8704657a366195c8f44ff38e46492a7edcff31fb529965328b2aa9cb4a0484781c1226d53563c6958aa8b301d40368366a18717bca2c4ff59fea430c0f5910893e727cc89f5427865a509aa60cf4522cd52ee0848074a40741048a181d7240643dc39190eaa133426487d90bb03da45c27d6cf7b1f5a1c8c7d15099a132452e89781e1215142660ed94ba9e9341bc84c8723211d3af658c8f49163a3af45905145b4a20cc2407d0ab21da3d4c8a2914b023a02244075291a502) (ReplayFast.packedGroup 6 0x3e027bfd02120dd3bde57698e4883f107c8e84ea3837e450a74ec94f1362213a745cf9b038a42220abc86710d221246e2977902ad277ea07850293a73bdc7518e8b03ea3a7222cc9df0cba274a1d4c3a908b269c27bad24721ce07dc81449a181da2682003c0f7000d281e07d8a0695531bcc5544f598bea4f6a130d53104c13ce63b591828abf157c7ba484d85562132568c60733dd028605081b48a4f1c2429340738dc601ca519c0f11465233e36988ce939f1b44568405580aa273a17bc10705ed3cde0b791b09e6305dc81b4f25893a11522b0c76d0ac13c7e3d79b2682ab1a440aa4a4f896e293a4c3c04b130d000e0ba8002886f18bc21b4f15807654723b0c6fb0ec126d607989b49b1b1f546c64ef79dee07740f48e8e9def3b5c0ed8e949dbb078c0f38fc29d7b3fcc91f4eaf837a06ec7204e6b965206c2730c3f717d9392ea0092ca90fb0fe443e4e0f843a620c09380349a3347341c2919099bb1af42834acfa12e2b3c90444c389863abc8ee4c578a063c045e7c6bf0d6e141a594c7d52ab92c6679b81cb205d2c3e78a81cb1f5d2b3e1c291aa95934a0c94991f693cb27948e79acc948b29149484a8da9e26592532d249241210748fb4a459e92072c7d64a37a12e072c7d549f3a2c22e842ff8b8a93df4d8c9b5872693cb473c18186bd0a01262ed0e8681279d244e02d821890e718cc31886bf0d6e6a0219dc6ad0d6a0cea401c34b069a315a34bc69720a63ce483c4697a896459c0dc911c850739ac7504261ac560a0c1bb83aa82ab09840aa4679ad021ca22aec6cd0da631ba0b9c17318dd03fe07f90fb217607bc8c44481820a4bf207fc0ff03ae0774874435fb64a461c7d481bb227d0bdeb9a96628147392c9334091a942024435b87ab0fa6173454d4091a8ca0244a9b80a3012206240b380292d6202442ae80a31a325434a1481890d2e0d7c0b3802f05063f9c0ea87ab29421adca2187c10fa659ec17b80312ee652b430a8f491fb6410433c9025007605dc24046978c2e0bda2aed6492a6d0d7ea639537229a66b217bc0a305ee042404881892e6a059a17bc0910312028c3e9871b0f565194a5081670d5a1adcd28967b2ce61e442e98559122502461af80910e36028c084961905ed11660f381e31f8d0bdea44810906c20bdc2ae4091a8ca028c3d5809129421adc34b835f0fa6116430a880313162a34439498b812653ca439c0a306be1eacaa994a10d6e1164a3286151006024c2f280912a1a50a485283f52912006c4c58873184e2f4418e834b18060f3c8ea498b8f561f4c3c6988690e7028ca3284590c2a5434a1487ab012219f2401d46501461eac048869703b25434a14948906be200c5908b1d16322c3c230834b1fe2479c27191e49007519405187ab01221a5ca86942929120d7c0ec880317a20d2c407d15122b5200e80e90488ddb17ac2f88c3088b3028c34b86230e36174ca3284590a591a5e051810703260d7c11a467da03a6c24d83455d8f565224a5090570d7a1d9c1ef9a32891b48bc83e81c722d5096e12d8652888303c407e8ff886bf028cb38844106be173405187d326ce085c0499619302201ec08487ab1f9217f43c698e28883028cb3880a306be1164da4435f8c2e5284aa982050d6e103c22880a30882041c2e696492a1a1f4c73480bb2b960cc4016802b0052295416b82830a8612341559621054e4a741c0835f23e91236a8680a3020e1734734844114aa114419894650c3650a42d792911cae4d2c77b92812052439c947927524da03c449544598216188a220d64904161c4c68c435fa39244fc81490e706be46a2209db1d32f50ea685d918903f23f821a7c3cf29250abe07a80f723dd02de05b880284d315748b5425fa05a4102120d43b1f9643ac826419582261e5c1f741318062115a089c87307dd03962079a97016f20143b7959081471eac051879329421adc3e980b701ca044cd1986bd06ea0f7c097944f100e0ee43e186ad0b9a0904098949b2aad044e05b94890262097c08986151e4e2992089c7d30f56528435686b70b9a028c072824104be1f0c86c871b291204c41b081d52aa6519405b83b907023ef48208fad1e9240b40bb970b228606540898a55045e0094434826915823b7212fd4a10d5a173405180e50e36522409883610f861e4c05b87eb13e509063e1849f2a2665941ca962282635284051879328ca02dca4480e507721ab43f585cd0d7a1c6c18294952c826a94086895681cb173405b94a10d5a028c3c987eb07521c6c3d587c72a1a129c15386972aa62914a44841304ca0e0435b944301ca1c6c1b0949281cb075438d8361040a08cc30b8a550662279c7968240816f028c3c985cd28ca5224aa987ab0e3602dc1b0957707c6104c82b82330bfa0392073c6cf0da22dea05bc0a30f261734a5086b70d7a1ab4aa983f5291251943d5950d0fa61c6c22085d30baa097c1f8845134a21854a4c80b72a4215540cc8195025e0754c6b81130a8606d43be839900560084bc1839327de0a0c157867301ce2cfc59593d5259622b4541931d27d9039ea8694652852522407386ed203a314a073cfbd1e62039c8f18f7b20de28dc8fb40e7a2e604c205bc7ab29421adc05187930baa5264220871b2a1a1ab435e85d304be0fc42289a510c2a3ef41c080b7091a039a05bc5d30146))) (q (ReplayFast.packedGroup 6 0x1c8626b9ab925ea333430083ff10364f1226bc721111a33bc6fa82bd0e0617c4c8483f7115a135c3f68dd2911b357c2f881a30bfe4bdcc848cc88e434a6c6ab81a30c0a4af2316c70b0dca0d54ad587430ce6143472740d1920e09dc3169b7f0baa29544b3835701a23d222fbc3ff2491164e6c587a5199617dc6c4458f94ba387a28ac8ad1fe9144e52e8dfc86ff223428a8d431b0259240ea950d2aa6006c1fa8d7106fe144c6ae437f9bfe0dfc67a8535034617fcac74515911a145469d96492a1a006c2c789af19d5163e65f8a5b24cd145628a8d410d9e3bbc69b4515911a592428a858f198a17c40d185ff25ee64222c7c9af19bd1456a86801b2902294c9338cba8a27118437d87a70c5614d42ff84b525262434485943127ee4ff427884e90a2a257c2c785930e42144c33b98253556655c41b82c30191486e30e823309a1432690f921b0b12432297ac5f1360122364468d731ae24b766ab92ab8be21f726cdc7a105cd22364468d9b1b094a9e96f83f73282675a6cdcd5f2902360a446c88d254e36466cd86ff096a4e2c2f78d90a54f3c449538e0335ba4a4a953cf110f4a1bcc3fa8975271263b2446d29b111a3666379941712ea204cb44488d911a366294dc3fb25354a761329b10a5371e942f881a30c024bd2949c5ff23614a166af8d7b0be26534d31488d8f4a1bfc446526d8f5a1e3ca7d867f3126286431686b1054a50d24fec9fd31dd48b62f885350bfe48b4a4f52678be20c761fb831ca4af0d54bca52518e1e626a916c8173355485689883ed0d1200cc22a9213a6f21f32901da672d264dca8f2c4b5269e63a2898c68900e244c43e651cf81e2604caf851cd87fe18042f792aaa39348ac8688589246525364a1894d257e221c40c9854a38711843b051bf8bb606f42f150ab834642aa8dac5ef2aa146c60d1933ca35714d4cff519182265fa23bcc76b0ef1462e1379352a3071eb43c7969aa3030b3ccf649c98a6a27228b9c41526b93f2e7e5943e91cf0fdc2bf467ba7f2641a28ec4910cf6239c28e516db65e3a7a732ce651d35459e385835530c541a683e906922d545660d18a88a2ab56f4aed5153a8da456a537ca6f228d45461f395d8a29717bc0e84a6186da2984ad947fb87f65c443fd5147a816616cca850abb4221d6a82ac817078d3d5e40b896d2d093ca67c690ab245d39be7508e6f038a390a4a3d2ff20aa3d5c0dc8f2886ef251c10b427d87ee09f212cc3ef07e20ddc12c83aea11b49448a04fa19f4242340e2918090471f0c411510b9efe456a859d12322d641a40de907d0ad648ba3bdd3a3043512fe3bd84bea0db3e548ee80f52165004e07780129ef3442c7bc81bf20d91aee35986bb0e7943be35c86c30a0d434e3b2876d0f8d42ce8ee90d7201a47fc00991be9e9319a49e84ebd9d7a4772751cf491d463eb2857d0ef03de42ba83cd07921a645ba84dc5890b0a42ca7f0cfe121e207ec84d5133add65224b2750599e6242d482c505bad0a55e46174e619cc22f2a25fc4bf07c1334e8ae905b070a451a29dc53b27611de63b187790eee334a898c2a504cd1f2ec408e6705561f2a346c73724ad1a2e346868b0109447624e9898a1834474860981ea23b1c24283981f0d0611e283cd0d320f143e62bc849d2a5943ce250925ca06305d40bd81812061402e070802d2f8d3f4e7e981db20153f4e89681e51fa5434e869914aa1d71efcbdc413d82f604f27f0c1ef03ea42c20f8d0fb1fc207c48b850d9a64a4752869c1db03ae43520f0d24903c243a2043c0872369430624d8502a173045c5455075a0ea4852833d4112be126064c0906722d942de34287ad08d6540a7aacf55038643ba12dc6e904b542ae0e4916aa0eb484c2a4854b20e915462a89090887310e4b8b50a1a512439c2c59274a0f343e40f690b88e8f12d43a34e9d8b163a7282fc29b26c260ea82ec76d0aed415e38b93928ff335b43fc4d218f061e043c28d208dab1b7436a50538d6a0cf2827c6f310e1412e25885ef34d5412637992dd0bc541166028c09089a30022add4f50ab53fce1dd8ff2a0831d943b687c4a06f3adc3e246418c82538a7cec2931f390ec612c83b0a05b06a4c5582591d4d409637293a8a0131acc35d87429fbb44b484081bf1f25025eadf80bd0aea025c2834fc3a12e3eac0e291889e7b3cf485b4f5da2823eac0df9096997332e47ee4f3387fe4a6cccd4e359c6a41747ae81bf21f138d671a904b03763cca71ac1c503723d3a62bda4718ad26064c081e103be40224c0d0d303ca3f0a440c0230042014402981af1c6a22044c05021836a085a80fc05100ae140a80ec533291927de93a967f23910d760d189f686b312c4953435786ae0d64042435b86b60d740425001881e5b422fbc5f72b99087610e83cf042d25463d1895127c53fd61fb9a209fe70ee404247dda71a1f744b193bd253225727f8c3fb07fe333a7f7c5f72b6e3a6463746d58daa31ba7f3d5cb1f51209e15b88269f5f3ebc8384237846e50727edc05127f50cbe36792f886470c8c19786c89dbb62fc76e90e503be409a7ecc6cf2ffa5a127ebc1f31fb10c46a388311062a3fba7dec1fb03fa3f1a7ddd0831f2a06fc897444b889641ba503ca071f7607b40f88fc69f773f540fb90a8940f403486b81eb225d10ee0468a06883f10ec20f4faf838a) (q (ReplayFast.packedGroup 6 0x24449fc88631216226c53041b38dfe1c82039c78d11ce17940d98cf503661a9c6928d311a3a1c2c259807332560fac697890d25f656aa353c1b30a6a1e341b686a70a6a6cc46f58e172362068c25a870b096601cc4868fe507d63854a1883f50df65e220d9c1b315222bdc6948d170e1601cc1fd85333632349a57bc78d15ee1e2c1b68db90346498c1fd87a12d2906ce5488de10c0a12d41fd81b294e729cc3c688e70bca333467acdf51c1a34ac57bc53315ed33366668d050f1a14d4353caf70d4d156e226855b151d2bde3c5836d03462bdcc9546a79a3a37040d1926306da1e2c35391aa999b14d46929b3106da068c69c8fe494e71bcc47385e50e4229ca57bd2630d4f1e84353466f8f5a19fc3374a7387f62a446f08d171b72397ca0098ea92a318ac4a848e78f1a46422b3cdf1191e0fec85544d18142239cbad85fb27b252d4baf87970fa21734b4f8a170af60e6c1cf85670f9a1eb4d9c84d10c391c860d184b50c0a1c82473c0a1116317ec3acc79702265d6a26bc50f2759101626b84050eb2338c673992b034617ac486890b1222222c44d886327f2298465a957718b6640466b4759997a17ac3ac80670c0a6b723acc3fb14e5101626b84050eb263f447347599bd63834949891127f264221aec5eb06b9101626b87590bca53c457b8405057a068c25a88b095ef17ac6f18db70dae2bda3acc4d7080a0af43ac835d0eb2101415e955119991d6620282bd0eb233d46e184ad034622c630288b10afd33d62029550999b63e46dc4759880a1d646f04af7834612c42f783c725dd2a461fd955094e7554466d4a5b992665446e04a538c526ab2473c2bd1b82374c0d18535096a17fc47344d7aebe17ec3cb87d103aa4d1c2e694f123225fa435786eb2d3e0d8420a8a170af65c0c1cd8145073e159c3e687ad09426ce492e96a1305200b42aa80e309ae61f46a981a30bde442226bc3fb20d90f1e3a584d681430f1c0508d4294371804438490f8de603163d28601295d02860629465014122b60e19114903745ac7c681bb224502861e380c501420cc4a12881b1b091b0e38b87ad32521b0a40dc1a3121e35c23fdc79310351b0e38b90b704ee3daa342cf95248e072c841457d9aa23604cf88c7488d7140c0208216887b1c3c23586852f8509663d6868704ea5daa050c7fb0b9a1e4452980a1046608c412c861907921acc25b8a730c32147c3c885cd23be24ec2bb97170d225d1c3e643c9b4525014d304259814208c411987fb14a6006c52687910b9a1c5c06e937b179e607428186c30d8e12e423c8045279e62b404182590792020c3c885cd034655943b6857d0f9a4de473a83a12e3658bc88b8fcd213a448488c90fd22363c5c8a1804902ea3e721e4d7032cea1db42be4259acb6081413f8a6881431fec52987910b9a1c5c06e80a10a3e286c12c80530046408212cc7fb0b9a1e44529843d0142149406e87170a3e286c05d82590792361212cc4b70d7e1acc28f85250f22173406e821704b25c0c3b7876d0afa3f7cb8b83f107de09947f983ae8793368425b86bf0d8e1b0c35987910e2e596c57b996b33961dbc090857d2e2e4ddcd0283c91fe6525c1d782f107e10f260d183c8887b0374d149a61279e155421e82172e0615f2050c0dd203e4dec5e78503115a4f3c3b6857d2e06085c09080a094a71e443fd87170c6242dc3d6992904ee3dac4568d851b421eb4c9491df03466a4c1dd83c9a8420f246b848ad8e2e03749bd981d0d8665ac12c427784ee1a1cc4d42598d861c5c06e82172e0659ccb3a8aed33b201e412c98ad1fbd1fee4d787fb19fa33b466a83fb23691fee15e83f7321222b45298e2b1c4e374438096070ff5294e4578817034668448d58dde8ff71b44d1b475983462b821e3c0c528ca0f1a2c9c2210c490f1e06283c70a46407c2c987590ff6369427f8aad1fd636c47f785951b251fee06289af078d1d662c980c5078e35cc291901f155a3fac3ac4593818a0f1c3fd8a4d135e148c80f870909fe2ab47f5859307e2025c20a851d2416628491b49af949a26ba3fdc0c5078e1fec526c52301ba607480f8aad218214841ab49af8a46407c55685cd1fd653ac75b8f708ff70fec20a8523203e2ab47f592da878f0f1c6c183c70ff63512446d4fd299e29723fdc3c70ff5206e7f987c88ff735cc3678d53034614d4d7488888fdb061cb3a47599aa631dc29a905533fd0f1e1e383711a811d5e09381b48a3b0ffc65b43c786e2366469d437f8f4a17c43008535149903161bf96eb06fe03141e38d850a3a36446d542b188c218ac29a949f1522479448680c105624fdc8c583428a3b068c788851d1be61bfc25a8721b5ba6b3c3fd451d9e224cda1e3c70b078e14746d68d9d0be2698c486881711a225b474c8db10dc21a241f6873d0886364c286948e8a3b206c2f89a6d1a6d0f1e1b88d730e16357cd318817078e4a1492b8c7686e317c406fc1a330560fec06f92b1267627f2062c0c51a8603146c281a31e2214746f98ced096a22c41b8451d8f4a1474949881712f60feccfd451da5b2338226bc7570ea21d6435385e0818b0dfc38d84d70e4233446d68d9d0e0617c42ff84b534c6243440b943127ee25b474c8db107da1ac48428d3f0c5611844af93532abe13a41468317018a1fb428e472189ae1c8440dd2ab1b2d) (ReplayFast.packedGroup 6 0x5e24ad586990df61a0caa78d2e8eaf698c40b896d0be21d5ccf2954f0d9e3772359d40318c50e3617f88710e7e243c3598ca30be224bc1c68cee8d6722c4d31881712da17c4359940318b51ace4589a63102e25b42ff86b318ed243e17f88b107c635cc2ff9232916317c46fa88b11926500c6fa88b112d6338c4458a5a916314d42f88ee5317237f40cc8e9912c64ef4442d8af1b811ace25a85f10dba537c359874d121a527a438c73f1ae634149168d5e8eaf5204698473f86fe4b72359d4df0e964f7a355d8c1278119ee63b8cc932a2354a278c46128624fdc27899bf26a515a64b5888b1a96654463644d787da35ea1f4c5ff0df60ac21e4c67b14550e3644599511ba5085605e80bf2b7e00a403c821486471c4419f42ff80e6519405040c58c4215dc1059a1d24fd02861c6807301420bfc1c680c51a750bfe1e48da50bd60fa463f8d93015e194c6c984b109ae1c5c04b8da505fe53c4d288db10d66113491b8f9685ff1e346c984b109ae1c5c04b80dd18fe36cc1a68da5152a14147c68f7b07d61f9c94a82ff064612dc3268263073a477c1b48a1900fa11e2191c71701ba1f4428383232e8a1dea17fcd931b6211345318f9b0ad20bfa26bcc7f1b660d346688361145a18ac71e8d3f0e1e025a1e4c3e918fe17ec9a38d930d5a02bc2f780971f5103160508073071a0fa41e480c5149a01cc050838d07d20f240628717012e037418584d903aa1aac26b8da318fa14c4057860125ce69a4790890d01e223440668a592f69135e1e480c501ba1c5c35580970de6135c05786011f551aae3d28d891b1e31e429a86010bd61bcc1a686d32a1e24c44a084ab26dd031632983610e7e1aac6678da31fe21c0406246ab8de6135c1a686aa87935d7c1e487a50e7e412c66791cd18f91cfe1b08c79150a1aae30091f68beb04ec79a44d78f4a286c63d44d181ee62521f4cd3b0dd669449a395770bca135c1f4956f095612e42688d350bea1aac1fa8d45121e3502355d9b70eae61c22facda534d6368a1f4c3e91a6a35146a087a50c021bcc28e94ae87d3362425883e88aff1e94300904e87d336946d18601356e15fa1c6c07328ca01cc0508653071a02841f48e290bea328c6e9868d869a134a2fac1a30dd655dc9a38d2b1c1a14cc2f586a733fe374a269c2b7319a22149de92df12c90fa61c680a103460fa42f584d31aa663ac48689111116218c9fc995889a755dc6a985eb03462bdcc7543e9871a0284039868d07d2385c6ee8cab0bf63bb41e485ef015e572c1b0987d1eed0fa634683e90792326c2698dca87931e342fd93470b9a3bb435986c307910fa60d1836130fa17d46e58cd70bf652d4bad85cd11623bb41fb861d2d3e572c20a971723b215541f4468d8dd64d1cabb8d250346372c8d5891127f234e4ad9467bb2d265422fad1ab09a6244433d8c5a89a71b4c15b81a3235617bc25880af09a50e3605080730ca617d4050838d0d1a0fec3558dcf35a2327a355c1a30a6617ac1fd98f112ea4d8c3aa83c3115e205ccff8d4a871b1a34abb81a30a6617ac1fd98f112ea4e843c686ab26c61d543d083c3071a22bc686881731d51aae6948e210f5a498a346c3fb332117d605080730bea194e37184d789ae68021e3c4b1078e1aaa2fac0a100e617d40d181d50ca61cfc2fd9347296a5d6c2e688b11dda475ca75861d2d3e08c4ae5851f343a5c5c8ef8ff30a7649fc2aa82850f9a5c0c105868d07f6449c84f82a1217e3d1c8959101090a03d4001473f94e6382a329c601266d17d637593472aee068c3298e0b1b86347c37985f48ca71bacd2885e5152117d61fd8047956256cc3a980468a434dc463144d791fe0aac291901f0a42135c556835a8a4f2ab475b44d791fe148c52685212d7e2ab475b92b7008a149a268c0dd0c2e186436184790a06126c90943e99ede070c8804073814201cc1f486532dd635021f4c0730142134426b85f51b3a36cc6d68da50a6212d42ff85eb2946243448588ed11a212cc6c983e91b620fb40388443048e4e9c4c48d092aee31fa1f4c44d1eb24e9c63f83e91a1117d626880730be91c863ca958d26a117d669d85f51a6e1bfc49844d789a201cc26b80a08beb12d42588d8689af135c6ce8d931b5a369428785f50bfe528c48688d128622834547873f088621c46d844d789ae1c82438c461360a4bc226bc6f30f1a12d430289311b3e362c2f5806710e224343d084d7147a369a498da6f271617ac6c447218de636546cb8d870bea07422bfc535282e4e2c4ba85ef2712332c8df9846880b285c2024073814201ccb24857f0ca61c8449896eb2aa60fd41ae82bd19893336b59995092635bac6b247218ca659246aa96eb19be63f46de46538e360244a8687d10f1a1eac22894a10db21f1431086250d5a1adcb28852d2b3224b403c977d12621c34329457f8f5627c2202c57724361882039c0a109a2101403995771abe15fc2f581a332562434488888b10c64fe463b99011aa515fed988e0d1936068c25a8535056e34e42bf471fb662383464d8dcb0a6a4c422b3c5eb0e3d10160398405036655dc2b39b5f0bca2a446ab440580e655dc66685eb0de61c842024ccd8de60fec39086f322b236e44e78c8a94e732544e78dc2880b32244e78db680e71014539807295ef242c488889b10c64fe45308d048d4f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49ac3778436853f0d8428293792a920ef4ba3847924d61b243778d5309620a7c62d8cfb015e3eb214fc38918ed082e3f3981d0c362aec6a985ef0cd63322062c78d0462082c2fd9347296a4ae42e68a1725520314adc420badca08ac1b0987d2e82082cc5a85eb0bde372a105c78d04621f9c30c861704160f843b787c92a921f12105c22b04b20d8411882330a0a1f541058503279e0a7c3e6867309363ab402296f50d9249ac89486ef096210de63b8cc907131b7c1598ccc853f55247518d8284b31c3c21e87ad32523dac3438259053e494215fc2ff01a25b941c4822b84560afa1c4c0d10ca60bfc06896e530fa0d841c48eed2e76442a1c6c70f0f5a61fc36443898a0a3f4402d821d06cf016c10c87d50f1a3bb48aa920128e61b9c27a43538c0232fa176d73b1e4d0b9696783cf1f210b1eae595bf0aea6194235862484c355bcb7c8aec81a302a4a3280d0845b1b7c31582b30dfa3332054c2ff01a20a040548523203e1c241ba8793135e08b2054c2ff01a20a040548261057e0b1c1728cc707fe2a946b687f712f2222c2be42e584c20afc62c836105ca331c1ff91db0c0235c2172c7ad04c20afc1728ced19f2412c66a42e587ea1c3c6c0870105ca24fc4bc94171ae10b96650914b19090b1e0548d8484c32fec1a9840b1b0a2a946b68bfb07ea1fdc4ba93891ae2180429a82ec8457148c06e893726f6512495286ba81530bfc14083750f260344054822b0a461c244d7901f045b17f4d0b861d0466174c52a85271fe61d1435d87c726161404bb880312cc508ae06882ff06ce034417f838d04560dfc65f422b8be20dfc21b40a98502034417f80a90a4629344d784ff203e0e24116822b12d508b67f78dcb1c2217e474c422b911619ea054c2ff06ce08b42f8875719920d84c3e896b18ee360c36e888b05660b94054803932a2246476191f70be213640ea86f71fb2233c490850d092217645568517221a237cbc888bd218a184c025822a845b0bfc5fd83e31dca62e41a983f5033206a40d5820f0422098400d82c7176e3324b87822d1b050e26c5c89a307110afe20580dd26520afc49b44379ade15a4b42438d97f63b94c5c83f5081606641a98d6d154a1fdc2f88975339e204c74c96851c390d4e5fd840b06a50e263ea82c907c662e4372902c86cf102c06e9329126e2fec15fd295053a58bc3bd422d8be21bdc93584d92d0a25ac4b1896f12324ef440c834b32c25d8c21284290a1a12440be8299045a407cc4a8811006a62bcd1b842f0a6e0afa1a9c70f0f5a64a45fd98b9035206ac10883530ce20b1c237435387c60b2438787ad32520dd4b159adb09d65c6c12c83bb23be6072140c28101a20d4c3518d8086a70a046c28d710a6a1804ce6897527120bb65158d50850303443518281086e0e242f880d105fe1f54379836700320b3c20580dd265224dc38b8345143a0a748ba94e107e60bb47ec83530a1a2954556850311e601143e6436786fe17c41b38cb31a4e1e8cd2c968486cf0dfcb1f896325320d9a1c4c0d105fe0e341c4843786fe35ba1c6c70f0f5a64a41c6438986fe33fc36787ad2c7e25ac4b78919103232fc1a583ff3016658421483b50a1a0884d49895686cf35b4ccd8cbe8503164c28280d105fe1f54351828108164ca449b8717053a45d4a70986b07e60bb40cc84ab086e34c47148ddd0f0a2722140c0d10b261a8c2ca8d831a0a17c4b42896b12321b3c6bf8cc914460e241a599611af619cc28690e302aa4f3c140985d06ce195a351c5230e1226bc80f8aad1fd6053c1f980971f1a41f40e585fd245d164e06882ff0e1e1eb4c94838d0b2511be23780348b2703442c985232dc6241c34186e5303a0ca43a2459381a216546828d830b2633222cac3f306c261f48ea45938d9e17c4a9f896b12321eb4387989d07120d2ccb086730a1a5f0cc4d8aad2c5668746a98d7b0b2a5f846b488f3352510de2f8968512c64ef41f4c97f1ae50e36da8840b01ba24dc3618279043606ac707846f25c1034617f84c101a236140688d71071a0bfc06883e906ea61ac0cc8f110a6a1d1c6ae43e981a23c4417f838d0b2635c41f487a50a6a102c16780191aba12d437f98e9121a242ca18978907e60f74a7081ab06d610dc6bc90f51a0510de370843709764f022c9c0d11ae203441f480d134da380c379938b096236fa1c6c0d11b0a03446b880d1071a0fa62f78d50871b0344cfb8f1136021e9429a8ce1281625d49c48a2b1b7d034617f85f1071a006420586b306ea2fecc3581ab0e7e03446fa8ca307d238a42c98e990d56387a2c9c37530d637d42058bfb1946066425a86dd006e38344b5896d11a221842f885cd1ba602bcc9192970a1a164a1f4c6f5069a3f642878dd281a30dd4c3581ab0332102c5fd8793003217c43519a63102e25b474c88710e16102c00c86ab18de2be436e80d107d238b2438c5f108162fec3abd685280632aa351c5f1157e2b0c649822b1c0a1a8c40b896d1d3237f4355c6e10d560fb2351c535110908ae36e85350be20d34a01896b12c625b44b7888b12324ef4430881912fe62bc35486a30f3a0b949bf8729052602a42489895045607340bc842c8d671cfc3ab8d730be2357cd31881712da1acc4b6955518ed1d5e17f838d0e7e35cc2058d5f34c6205c4b6890d286217fc25a85f10eae) (ReplayFast.packedGroup 6 0x16c3d782808d5717c466346a382be0ef2343d4c11e8a3d52338c6eb30c9195e2cc8f008147028c26e84e32031194e85a905902ea40ba2fac5f51e5e06ec82345f5838a06e47a545d9aae24ccc19c4281a77e0a022d9c4e3202d16562ca91648027004c8fd4049809601247df45b19c7e3a6a009cfff218e004c8db451d87f614722cad077038a3e1a2c9c5bf0a721ebc2d181ab1b19160e29c9a0932b915f6247959e8503053c0a695db02b9006614080188ad348a42c590ce8ab71d7cd4b453781ca0bfa293d071222606fc7c0428d851a448a288d21123fa10748ea438983164f1a1b3c07b15e90d4e0c29674857f062cbbb428da9da41f2140c4c105fd08562c1993e812f20e4bcb401985020064bad80a1012e5b94974821509660a3210ac0190142025cb7282152eb64ba43e8878d09665664bf486af24020d4c1b38d00842b0064bad92e9012e0284b7287d10f1a12ccacc82150d5e1794900835306ce0afc1c48d4f25d635da278d8d9252d13ae20a924884c30f9c13044d78f4e6d8a257c1bf227511be9a08f5888d70d143954437895e0bfa202c6e130610b1e11591ae853f5d0479640c58b0a1634865401981a2031400c82c7053d0e3629a9048858f5d7c3cb94f12572173420242bf857e31b437f914b18cd0afe6478c8b2096320214fc0d100320bfc0628215a7b253c4b7287d50f1a6d7c900828d06a608542f585ef1a91085625a94f1053e0854033890d11a269b415f998d1a190afe9b98f591c39085637f84b52716085214fc60523c2527c40b897b053e425498f813b18bd0a7e64c99cd19290a3614682bf0bd60a7a146cdfd1a3a370464992eb1bd5085670592031b85006606887e50fce17ec2f282ff018a5b9410a899500360a3400c86ff096a1814163838d00ce243440b88d112f610dcd3693e31b9910de05786df1eb2135422183ed27164f8c70d438d85fe03442f285fb003269b46b042c78c0a12d48f085db121a242c40b88ed12f631ac1c682c718cd0e366308c5f0dfe1e94cfd940b07ea3134167870b09e10b1e09d82b1a74e29c422183ed18dd006615880191a8e12c41638d171bde4bac1168ded19b618bc1c642c78dbe02bc25892e7121a23447ac84d508860fb478e8df6803334546f08db70f4a14d4300914734d228ac66c850d121a00649e086bb150619cc34495811bc50ac66408c8b1e823232146c71b086e0a3423585331aa612d436f82c71a5634bc2ff86fb045a0ac465a42c7a5d611bc1638e1e88df4bac36f80af096a63a448688d109aa110c26b446b896a6cc46e58e0d1c2a1b7c37d822d19ce0ac6205870b05610a3625a8c631946282464d8c87194e1e2c09d98e90bfe118437d890d12164074a1893f711da16c42d984e912be4d4c5388511051a57aa21bc5051a3a37046498deb1c024bac258822d1bfa338c1c6c3ed0d124f0488e86ba858f0fb40388443048e404c9d342158fca1f9c2fd85e52dca1f5412f8215058e1bfc25a8367271635ba1c4c4b50dfe4e2c70543678c0a12d437f85e527160d9c9018d4a86cf317c1c68c94858f0d9c6ad86f307120b1c6dc8d0b0c020e3609d9096858f0d342bf80af1a2e04ec163435386ce0d4c6f38d1b1b7a4bac6fc43538de60d341c4838d1a160d4c6dd438d8afe37b49758d16871337848a58db686cf323c6408c890afe322a1a9db13027652ac83742c7a0de628c79a42158faa097c10a8c77057e14cc6a98d83262217fc6b942bf8e3e385a14fd5d70e3e14cc14f82bf0bfe4c446a942bfa60e34aa14fd1bd18c6328c6438c6f0276143c2ad42158a0a1f5468e8dc1192637ac09d92eb015e289c6fe81990bea572c10a994f081649b438c425f829e0534b898f39006200bcc3c920084b318143008df0845702f4d1f80be8417082c11581c9037a3d0a115d10903763dda105d0ed22ae070c7a940c581a20bfc04b83e506ea5b7cc4b80c534820d84cea95bd2eb608145109493126609a2069c533315d03163c9959a812f034417f96e5018a194c10586532eb608ac04b80d304b2097a069c3612926034cb8997e91fbe41ec2f2819906a60d2c15f420badca5d6c115809730fa0d84069820b04b3080c0d4820525ae5be430c901f303a2bb466e93e684175d6c04b829f01a7524cb898f6c818b0bfc06896e5012e031432980d30462097c0cc83cf254208ac3298361012e1e3412c820b154a477416383ff06a5082e552820b058f28dc92483ff058d097e118809704be5d040a385fb296a4ae42e680312e2e187212fc22b0ca60d842258f5d04170d4c1a583470c02327a069c2ff012e034c1e983cd12260902069c2ff01a2034c1e7822b06c2025c776973b09860f3c885820b0ef6061c10e420b8faa0f3cc4189a303520f443c68eed08261f9c1c68aa50bca066410584f50f86097c15f82c7b39e32fa15fd9d1068e327a069c0970482016c069821c8417189431087e709e9034e776814f2e263ce41b34097812e1c3c16340c585fe0344b72822b01a608cc105987d06c2031435a83d3268e0a7eba0844a81a70bfc06896e504560afc1e983cd04360864069805b041661f41b08fd08417148c371870934020d9439e40c5adca08ac1b087d50f1a096406283cf0406082c3c68259046208cc2829a512e8a185c28193cf053e1f3424d8ead008a354cb7a86c90962)) (q (ReplayFast.packedGroup 6 0x1dac3b887630a161de451687c5272e1f22285c50b00921dac35b862f0d5e18c43b194a10f8a1f2456f85050ce65294156818d0e8e24b4a1c852b16165fdcda38043015239fc3968a9d27222aca285c61d00921dac3b186250f9218cc28587478d5e1d8c2fd93e88c671d8c3b587c90f8a1ddcb3e88970b45142e31287630ed61f2435b94a1110107167508e930376390a08dc6330c622f3c23e8a110a16307c3048ea080930a0c77184430eee1abc31886330f9e01243a3811b0b86186cd3f9a5110e60cc452d91631c8239b47828ef51dd6565472c80f71529046e14180490e8e3b8c22186af0eee1f3c3b1861d2e8a3c1a024c2830ed61adc35780490b86185c30a87ff127e21cc2828e6f038a1cf408d8258838b01241418617127e1f0c0e296248237071478740498eee3b8c22187cf0ed61abc3b180490c321f143e482ad032217f408d801904665b7457185a305fd225ea778eba91031f14054811b83221adc3578a73262501263128283127e1ddc77184430f9e1dac35b862f0d5e18c43b194a10f8a1f2456f94a5055a24b4a1c852b2fee6d1c0218e7f112e046c44080492dbe0282440c76b0ec61f1431a862f35ae1f244408ff31d7e3ac464a8e09049e347a44bc76b0ec61f143e482ad112e3fcc75f8aca912f2bf41f946ed880249322d3c39d0605142e1128c1e8507169c2e685d5112e052401497ab151e169c2e685d5112e052401490ad0c6218cc2e19a7f05063b8435b86bf2ce222a405d850b042e076408d810b0dda028c7748c1e951f169c2e68897369a22a244bc8970b4e2ac45478abfb022188a558c8970c6218cc2d385c334fe174c2ea85cd1dc61dac35b86af0ec6041c30d94a134a202ec0548e692ce20cc401494bb1cb23bd47368f051dd605947288a95891224ac7404a8fa2da17343579144912f169c2e188970ed61adc3ff85050c2a21ccb0c9ab130ca01ecb8f811b1f9202a4d7e8f0a94233b9c3028e5a912f169c30b8e650ed61adc3ff85050b86185443985cd0d5e17f472b8a95112e01ec7e482591e15169e3bb876b14223b442d386b70ec62ac408394a10f922a545474ab1942260443124a118ed61adc3bb876329421f143e482ad1422041c0c88a9515c6168c547c0a9262528463b1876b0f921f143bb8ee308861894547810b15be2a547349b2b14212a96d288f06952b046c05f4a91851e0a247544a8f8d5e69443b587710ec61de43e286270f921294156810b1cd20cc4991916c9447288c71c8e9f03863a22542c3311d9929cec4587433675296e1988e911c8206fc7364a59803208d2526c7171ec10bce17996c2945b008c0358148838b3a9473881b9038a3a5cc108e4494473abc74881c91c6d12be7d284af21212876aa58240846f1cc4d4f41f18dc2594cb8b874483cb18ec11b41db83e207940ed8fd494373cfc85489c9837e40ea4d7d0b11e7606ec84f493f9d063a6a426c36909851d1eb868e628e6b1cd47c881e503ee2c644c0473599721d1c58742cb8056008401482cb1d4d1cae00c81b08a2345c484181b9225d0dde9af92f104ce00cc22a428d9ffe431c0f5911482c31e5ca788d7c80330064288837703220584aa48f1e82c300643d7851106ee064439585c304661994029816104120804103954915f61f643b3994505191cae00c851113920a043d783770322041c2e186650412080447995492da21f643b287670f1e168cca28a3907de1cac83a8d39127d1cae30c874523aa489491a9123330e1c8cc2846658f5e169436485a700ae437c49d465395fe0f822cad19f0ca2260c24d804287b70f6c0d5803486ef01242e18018828759c4da440498a22006402482a90d461b242d280570c4a0444b978497010a286c3e887af0f8a213439d976f09e5012628880190c4a0124028810514363c7c15684a5137a1a8ca2a84f915aa14b439a94368093188431280190a22272414087af135e160450d878d1e3e0ab425286a306ee5abc2d285a72e5e14fc27b8049043a0d9c97487eb0966468c39a40499e56194c3e8814332d61b8c3f386e71eda19942ca80490e563e1414499349437188400c85110bfa27268cf89c90ca12866b9b84771305282684081c522dd26be28889af06ce58624d7c51100321884b388377055a26ba4e4c15f2a9126be78f86510bf9164e0d485932e6d268e0778f9e851b0fbc76982bf0519265610e92e893131c2c1ab889692ff3a2c8bc45118a22245400c4965879e0faa01fc03b007e422248ac7af0b8655d2288c0190a222454029815f0b8625643e682ab1156126c7b59a5a925f1d9c569491591620062487c90f125e60848fe4511803224543d785c311621f2410082090ece65141f7851092af481c83881cb1f0124fe83991150382483a499d22f1f1a072c83e4931a24641f40e0922e925f3ebc8af49158032170ca3385fd0c41244e34a8e86921f51ac8af48cfb02209a204bc613012e24522ecc6690bb117d62fa8f5a838f41bc8ad81c723e922f618891dd23660c6c7fc48b18b8651a2442d1e91ff2478c41d910c90e31ad47234757a06a06e485147478392071c7894741821662b239fc4c728451cae7b49065038a453a38fc7d50e811c667cc81c5210d194e79886528dbf169402b8b068d931d7c3b285a68d8703c4359c4e32be1176616285d90605000e02580028503) (q (ReplayFast.packedGroup 6 0x342fe87d507d2173a508c40b126e4ca45fd9b348ee310041e245cf8ee22a4c2fe80df0bca1e4465985cf36fe2ff47118f111596205c200897b33fa0f146ff45cf8ee2037c54986250bfa32cc2f28a1119663c44565881712f62bb42e787ad0a5a6a4c08296cf07511dc63128523152617f406f8cb31422182431285fd0a3e14943c885230bca2b2c40b897b15da1eb4d4987c536561dc4c088fc295db321420092ec87d300641f480a89527037c6c24a1d8d9e686a4ccc7af0ff51dde0ce994881bf18942fe80df0a2300640548059801a260ca33919f0ca20ee41dd91df143201641cf8ed287d30dd44fa40df8c4a0fa43bb81b10bfa179420b899906fe493406f8aed2422144428f852528ce2a4c3284999833a1824200912c8eef06c420b8bff03b659c450e899887d31ddc1f485fd194232d41bf92ab183d32d62fe8ca10bca182464f8aa08eef0fa42fe8ca12fe632d48c486db044a30ec7778c2887d317f431285e50a460fa465980c3191a1dda1f4c5fd0bca0fa265acdd31836180c112918887d30fa4659c00d0faa1e44a33920d233d0fa66a986db09621f7c4b193bd07d206745ff4ca78dba1b6c6434ca1a33e1944aa58a18971f5fd42d24b458f4a14d430092af2a1e1e143c08963168a2e3ca018ee516652bbe0ce8aee95a3118456840dfa556037c6014c9f902e3752329c79306ea194a540c19d150132561ba93af2cca0eb2649c0771b49323eb8390fa9913180c6444c8d833a0cba644c19d327a17747064c858de61be47194c81833a2faa63dc3ff167d31e63968b5c98bf646c28d4b7398be2dccd368b6e98bf4e445a94c59950a2be45934c4d8d6a1af439e4bcfa61661ca1e3c1a3078d2c3e0579006960f634c22d4a119422311a3bbc777160318045fa4afb95f65a6422d96a7006228ec0a4491f923e31223bbc0c30eee284257dc14d029e00c457d4aff836265f256fc60915bd2bf63018e2895f7020422a4af98c12180458e4af79f660f145c24af596fa2ea4dc08ba087b75be41ed4af18c120674a914aefb29254cc0ff4aed81be301a56fc6031c552b2e0ce8aca95a7180461c4acb8bbe4ce42588dd09587171cb9b4ab3844a0674c374197983a30845e092eb17b905160a281969563068c4fe4aa58de66ad4b424aa1833a1774ca485df096236e2197c609065d284662586f314212a763c29a38952b06749604a91a6762222511c6010c1230da0e8ca8f0de6288c0e845c7801a06342e390ea951f18045ab4a858c12180c5d041d196f607445cf4a73a73a2cfa52dcbb516fa2e84a5988d90f0a1e0440b8b4d175225b4a6e94031679288eb428963253269943968d4a8eef5a143bb8963253269945fa4a119872452c60c4a0987f62d3a4d7dae516ad1dc63b88e348eef5a144b192990eed26b68348e570481267685781dd03c642724ccd0791fc2506c0f489ae930f00343dc83a4927f0a847da493ba6da637248fcc1b0a1e30a20edc1db123e24ec7eb90f0927707740f38fce923f3f4c8b7489790fa22061fd8b1490e74e845ad47ef8c22183c5c0477994123e4a3bbc401354d1dae60d876b18651dc6b3881d902d2644c0b5476b9882297462545958b2a519a1c6c60107191d8e80f8ef68c5f132431746f783aa4042043c0eb010d141637b850484ef1c4413b472d8bda4d949e9874909621d4caa685da8d7f1b248d146b780722bba138c17f04e11abe2c489868c6b383c10d4633807a3e72318c765127518be07b8aa08b6312148d6450b8bfe4ed2000c1cb000114161fb933e85071e1c57841df822e077c99741c58222128c6e44049840e552a006c00d0a16186c0248283001901260e2800d801a59f402b8053009239fc4d2400d8a1614142d8800c8a0b186c28245b18a161864282c5050b620a0e2e182828b630714282c7630ed616c43e4400d8ee21de400686af0a0916c6285876b0ec61f1431986b729421afc2858ebb29de14042d8400d8a1618bc30d800c8c5f18bc00642838d5e694402486b70b9a528439641c58c2e142a006d48b0a1600343b58763272a1f22006d48b0ed61d8c3e4850b038a04343b58763032240dc3bb891f073e00320e2d48b0ed61d8c3e482830a16012431886351d7653bc58087ef07020e7c1ce970503891fbe285877783225522396c873066227cc782450b8a16173439686af15491d865c98ba5089a2de23a3c11502cd16c602485b08e5b142c30a850b0c5f1adc024876b0b861ffc43985b193e63c2a285c76b0ec61f2431285b10c4a1ddc77184430f9e0124771876b0c5e1abc31887630f8a2b7c28594a5125a061ca1c972f368e39fc5b98b99089a2e322d8c18d0a171434024876b0c5e1abc31887630f8a2b7c33994a5055a24b4a1c852b16166d1c02189ad2cfa26944ce89990f4e39f423084ad0ec114163f78a8485073b8c244848b1de500367718eff091601247718eff1df239c40068e44838b3b8c2218eff2e463be47628e7102f603f45488ed48237042c73489bc80933b8c35b86af0506012428585c30b9a17548568ee1029200a408d86170c365284d2888730a0a0cc405499a91c823c1477a8e811d22181472c8489098e07bc8e7411b8ec61dac024850b0b9a42b4aed85d30baa170c14186b70d5e288c2d881c50c2a1ffc65285050bfa5b7417f96251fb6180408d450b8092) (ReplayFast.packedGroup 6 0x160e02c85210bf617942c18bf28ce3181431285231839160e2588609033a177c40b897b1222218c4cf950b0ee2325a18ec5fb0bca0c745b04511a70a6124c3c431d8a425b7c18e8c3318362fac5e3813b25d631044cf84ff113e0fb46228c2918765fccbd48afb08c2422a18ec31d0a12344cd79885b277a649431285231b8114260ce82253166244443192970a210c766e5831d0c0e18942918dea8237016408d85090b06225c02c8b130bf606c43388b9316f22dacc87929f169655dc59c46718c126a9c4ba93890c9606948a0464b96c64b345b345f58c1269e22c1c0c30a12160c2fa81b10c96197e1fd81a31a29192e0d885fb0fa230042bf8c070f5e3c7c48a8673074a2dcc83489ad014a1f9c4078a63069a30245de864b05f65abccb145f5836217ec3e885e5185e301437983fb03462a240d9912f224630ac60e84190fce2454d2d87170e822dca2c1c401334914262fd850916da2df45938b97321e4a7cd0f45098bf606c42848d9318f2306a284c5e50a1230cc6248c11152a159cc758bc70abb1a9cabb8bea8ab30db409d973e8a1306c42f28a950a1255dc2ac98b31222218cd798d048ab308946d283f92b5d1426112850931662444431929718ed14261128da519360fe4a8c411b823601642848b510bf62c4c20086090f1a156440b897b078a6a9c5c98bab0f5a28f4ad387c48ab34b345aa450996c2046e02c811b0a4214246a9452187ce1562284c5090aba2fba284c5fb090256642fd850889030f94b3283ac8237120402c852100b20f9c3f283e50aba160c06185fb0fa21bcc2fa8ce10c4a143408d99711f9625fcc59844d121a31bc48c8ac68beb15fc379853309621794312850d02364eb448685e11f960a045fa45838bf62fca2aec19d08020894aad4559acca1bac16495dd31562a9c03d82a335650eb697483ac8a434ba42fd96e52b323254284c6b52b9e41a43388268890301642fd85e50c4a046c286878d2dca12045ff96e509620674c59890d12222344431850907ca683c288daf318c514260ce98b31222218c48688d12dca12c49748c952bae1574d798520890330cc70b831d1936180c112834d015e38347a987af0f950eb61d695bc863b30cc5598c9a830f067496a414d903641a42ba95ff2aee00a40a6411bb02257742ba40e5919e41a206fc19d0346301202cc0df2dd6286431280df00b2046c0729465344e061c2fe87ab0fa61e44ab3887919f626f40828216830f554ca869649157651941078211176e543400d85090bca1554bfa8b3f16be061c5ce831d16d1061e5ae834b23e26bec8f4411b8c4a037c02c80e505fe00643c996d10f665434a3287d30bfa14e42c18cb5277e65741cd820f092e156440d40e5ac92103c80080e50e264ecc0d5980d26ce1dec0c395ad0985016602c856301bd031689a90a70b1644e202cc0df2dd6179431280df00b20314286950d28b62cfc24080ff0fa61eac50c811a89032c945908b230de2296a062c1b100b2189406f950d28b61204a3285110a524e049d9932108f60f3c1d480c5163915a69c2865e8a23189406f805928b66044aa994a10a120f3ca288511164628048ea45118c4a037ca329a270a210cae2fa832b1c69031686480c50ad1158e3d59a328a130444899405981be554ca50805926310cae2c485850eae426a08dcaaf2d9e05a4cf087cd14fa533202cc62501be5224a868d1d26aa528435696eb0f561f4c2fe9a272ace21e402c8169094a5524195811b125a0dd44038ee50ac61594284839d1eda4ffc50080c29a3b519406f4d0d8f4e470a647c999003131e61128c8e96e70904652881a866f4d5419b83328a231444a3c83a88e336a0c5ab4511820a53620e8c71922ed037e06f8b5f01be189428685e503a214ac29185fd0b2a2dcc4f9851083a3074450cc62500b217f22cac65128ce0ab42ca405998f2467c3288a1900b2016a63cc5250f221ebc8cf865128ce518c4de41d181be17945b08b5118f218040e88b9c94b70d2c7ec4511974214d45be84b114b6176c2219a35121906ee8c48fc31f5648240dd98bb22810fa630482cb8c0a309a06fc6250bfa14441f480df03620b2c68682cb1b42345620b912e9a1b36d462583f92b61303e20b912c859706740d18c0e801b0034165472f801a1cba11bc00d046d1d0600687408e3f003438f4657801a195a15fc00d057d0e26006838886a700341a947ed801a1fb2685c00d278d340e00690ea876300341d84d01801a40922b7c00d0add33fe0068e6a965300345944cfd801a653a67dc00d2ce933e6006946085fb003417e4cf5801a65aa1ccc00d07311c36006870c99db003485e4333801a0cca673c00d26853386006920085d700341754cdf801a672a18cc00d06310c9e006832694ef003453b4561801a15824fac00d13e92a6e0068a9a99bb0034d7c42e9801a0ba2279c00d09e533660069a5299ab0034c014cd1801a3a9a667c00d2781027e006809e999b0034cbf4ccb801a61321d2c00d0749201e0068806812b003404a44f5801a13d2662c00d2eed04be006812e874700341d14325801a0c921cac00d0729052e006814a99730034bba45a1801a168265ac00d2b1132860069672990b0034b3c4aed801a59ea565c00d2c412a4e00695ec813b003404e4563801a158a3bec00d2655173e006877c87d3)))) (q (q (ReplayFast.packedGroup 6 0x9e43b143bba2ce332c4b893b8863b2aac24b97f528fa660a0aec6030c0e37820a6c36d104d046e3a992f28193182402c92cc806f06943c1836d0fc200dc4b186a92ad9016640b897b354d010e3d78b03100d005e02c80172dd61894a8687d10f1a1eaca3286d929421f14b289a270d5a24b4aa49599073a046ccb140178bca016400b80c9029a010c2fd8b6119e6267c22c83bb02ba2d3c2998d6d07f65af45b78b850df252ba0aecb6716fe2e445c683fb0f4614d4b5e4043888a0534064801700b217ec3e88b55063a696c48a87af1e3e261cb2896af0086689cd5295492aee2d740a99a4f0c0a0d345984043922a696c3d796511e3e0ab43e894eb23be293c021945502ba1afc51784f70dce337a18ec31d16a111160648b60829b01640a680c9002e17ec5b096df2dca067c5aa8459088a2d4222cc99f34b63c7c2948523122650f2222cb2b07764b344868a8316821016dab8b58877733cc8b041bb8a661a84a57414d8192005c02c8b510bca17ec0a68b610c4a06ec5aa831d96ba09262bf8b568377245478f937906ce5524296815f28aa1afcda78994829b5b941f296dd33aa56f41d692e9312e1b2c1fa8199144200cc22d8b3f06c21894123850d029a2dc456d94933176693a0a6c4b1029a1ebc403852f0bc2243448c996116b905365b08ae1171a295c5cc40c9802e01642fd87d100321e4c06495770c4a54342ba814d05fe4e043d996d111b6689c1d182410aaa083c5c7414d87ca28c2064c01700320164abb80170192028400c8625029a14ac2948998829b01642fd80170492032405086250a1a0c74222857500321f4448a87af1e3e0ed41dc83bb1cce59441d289bd23be5abc0a69a4f16e606ec3f38605080a314c6de4445814218946438ddd069a15d43e889150f5e399c1d2910a863b372c6c48dc719061bcc36983fb069a25343944249802e032405082490c4a14ac2948c8e8493005c02c82492aee0062124c31d002e032405080190f2601642fd87d134b61ebc78f89150aea1f2c25289871fe65abc0828249082a086c0cc98b3121a222c33d851d26b90926124840516e509263f3866907ea0922202c7930fa21fac67a839d0e22658cd9c43c3869631520a6c0e5029a62ecb0f929529250c7600b80c9014200643c980590bf61f44d2d87af1e3e2454abb85751272129415683bb130e3fccb578b0b020a34e412487e707260e742e799630a8224b41208d3919be1c448b942498142696c78f84a5122a00643c9959925d23f7c77886ad0d6a24b4107841530365c0419e422d997632fccce8cc28193005c00c805907ca625cb6f85fb2dca56f497483611f122884a4989a904d1005e00b80c90ac5046e3d587c50db20e4c38640c980b2005cb7585210bf612043c687ab28ca1b643e2836726f25524296945c802f016408d8017019217ec2f2831d05ae08b45938b1b162e220412492cd102e25ec4cf83c5164108b611681a50786182420294b92ad1101630481a516e212c4a9d890887872df45cb990f343d0c7618e8b2716362c5c58a824936e90c7611681a5056224243048407115e248c5b88b33096254ec96542b196fa2e5c12bd29f167908b65b68b6316ce21f430492cd102e25ec0d0c3c5045903262fd85e515fe095c0649577063a0ac40d183c303422f6c35395688787068cabb98eb1216244440b889b10c64fe44bd83fb31fa29841e18bc90eaa680ccfe8bdc85630c742998bd9080a242c158440591da4e9c22183ed208903260d8831d019230045df81a1034655a41fd8e4a81931b8c18e87d1019263ac488881727f225ec22281a3015e0f1c51386ef02661012222c7570d49032618e80c9088a2434158d9950561111637187930fd62ef43e888d111162c3cca88443208a2f34cb1870b074e101667e8240863b301460a8671034612c4d6e85de81932ef45ec92eb1812032430282b18c4a148c60140c98f1604ec057853314562434485891111a2222c44d8863161e574422180c884af17946088a951866306cc59855d18662a5460d98b312224fe4431890d11163044c808bc6845b267c69f401780b2046c2fd85e5063a005c12485212dbe2d541168b1716222c34966890d15066d5c0cf8b1e849333cc8d0422d8a422d5429996df045a2cbc5a186090dc6267c0cf8b7716ea10043d183c52d7a25e45b78a8334ba23fa116c6090a425b7c966890d102e2a0c4bd899f033e08b41249b570ee22e8a124c771166d08b63b88b48833f1a2403891310f9a095c9bc8376802f046c02c831d0b06179400b819f17dd068630286250a46304a0cfc5332dbe2a0440b897b0c12267c62887711a1d005e18e85212dbe17ec2f28713002d0326cb18721048e108c17040178562267c00d822d002e180430286250a46065c44f8c1e802f02bc09d8a270342067c975878b096214cc38d92cd34d24074486890b1222123c46893f71136218c5878459049257442218445002e05fc07d83ed101623a44828c3d106e146c2dc83c90df203248c6422d89622f941168bc90e16101430286250a462f72202c4b10a664b34d34890d0a1a23442028f5917c50ac62998bb902761d5c966890b11da0ac23abc6050c4a148c5e047138a661484b6f819d15022444431950b0a662a0440b897b0c12267c628877118c1160e02c85fb0b063054200822515e1) (q (ReplayFast.packedGroup 6 0x443424999c523f23decb1a84f70396027c3bd81d503f203847fc43ab95f610d430d91f123ee1864087815103164b441d58ae936165f1c886841f0f6a49c49df849314721a048fc43aba3ee18648fa8ff915e22bec087818b25a20a1421a80570c32186c8f891f71d8e53e40909a4b0a8a67147bd803901d61abc24991f9272e58d47be90f309ee027c01a8379048a0eac1e981b495f747dc30d91f10b1205d430c91f5021e47a424281c720de072457d94f915d215147fc8a8b0b6a139c00a9b4111f52bee8fb861923ea2bc62eb910c95d3048410195c083930754bf841c78b12152c08b81c72df607e40e581c89493456c0ad8a48950f10d4be34a49a21a25968fa85cb8bae47da251d6711ff1107e2a291f523e215248f18ee12f5216920e3c54b2171056e0ad85cb038e41bc2e698ba838f08842e5862323ee071c20f90c5024e58720e3c1770b96128c0ad8965038e079c52491a5218a584400f858d107e47a44348057045e03a47f94a498f263b1c2c09611218a0c342cb859d23ba4f742e74271a3e2071c0f3820d1ff203b413849658702056c20f90c5024e172c2e199d88b970884310441f82b64b9483781e72bfa41bc0bb81c723ea079c424886714f647bc8fb89a1152e3fe47bd80992bfd07265438ff882b7056c20f82210702524c4b29b872e65056e20f82212926548420f822129260f3c8e8817d038e079c108820f1ff243148fb80ed1342219c4348849107e007c83781c92a1a0d040ad862109b2139c2c090ad0b9611ec8f441c9906610541858a4928be3dea0e3c221038e47d40de910d23aa5d9c0e48f7b083e0f3ca2f41e783ce43140f191f6869f00e454341e783aa47dc0f381dd03d23fe488691dd024e45f404c8221069e06b2570d54b2ce23dfa56dc17102ee4314aa5906e801b1b940064ad5820e4c4c3598019073e4752566c121158f024cbef8bfb03691ace0c8810720de67148868119038247d48fb86190c2e08d48f791f103aa00640bd848f07022b1c0a09271107a431441982071ff211043594ac78a8a693c05d802d160e02fa561c58928452aae1568ae2950f59c47bd49e393c63f124d5d48f268223624a6c03102c1241e3718cce8fc71b7454346f78e162c2c1ab8742842b14acb8f4027842a009c18e96eb1a2634ac37b8bea842b009c00c96eb1699009e2a28907042a0fb43f1806f004d1f8e2a28907042a52143d083ed2f52421427f96eb003217a418e87e3242a16bc33447e3842a1a240aa8ffb14aa1f349bc8f6b13690856b75801916fa5bac00c85e90f060c744d587e312d625a45418ba911da14cc314844d2ac629c42a98383042a2e82483d6eb0bd2151418e89071a96306c335894d07da1a2427f97a91b8242145438ddb194e1184ad59a9d19ad25366a585e90a8a376474c8963277a32245be49078bd20c7448389ab0fc611644b5896912c613fc54188ed277a2534ab1838314e1253670f9aa31881241e76585e9063a26ac3f1845912d213fc483860315d2253470f490791da1e0c6208c3b0c52113410a94c48cd7352c3018c1a8ca3324c619431d863a058e2e181630fb22aac3e681910f26194478f80190d925e744798209040e1d1419c8619167e0cc4335431d8b86058c3e68aab03222b0c2e181630f9a2aac0c887af0a52148c2958ae7120e0c72561d88b0e892aae2e187af02c61f643b2941f13692a562e198b0913f18445174163952a1a4c53086950d06170c12a889f36be245400b894902c52a9e36d8d210fc1227e44f85fd0b862a9c34986950d062ae43108ab728792a9e291861c82c768040b14a9594c21a4c34a86830b863dac679862515aa2c2a44fc89f0f5e0954d498a95343a260a54ac5390f221ebc5614a678bca6d7c1984a618b86269a52dc41b14c9058ea1e8327030a058c5338958949f38d4a90907a947b406c86e81eb226928be4e88fb70a9a49ba515cb97168a2e32179c10905e5288ecb6897c9443170cd3d4a198a9616d229bc0190c2e169417f8537140356f405440a18a6e02824fcce0b11b6379a4f5cca1265926f62e18090936b005c31049a98906131c566887e934f014ca3f4995a2fa64c24a6c96911da25ac4688a830a6617cc36d8783089a558c4b98a71291e63d42a982930922614a496cca102d5248e1a39aff32091e763d788068e97273c3ce4515857a27ac3a5874f325a1452489c3e50031028605080a8919f0d34633479d8de61b4c15b89f9069a4b2c3ce84250e5210a4148849102fa26d214dd05f05360a8c1b948c3adca5b741f286e72eb6625c64a461f802e187a440c205317121ae95f8813134e3fd2425c7af0f2214e42e7482786721472326c0310c991476461851c8e1b288c3868c488143006478c80a09047592cd49480ba5860d349db47cb8be2323228ec51d19911dee0ba8117129e152c425476397aa0d2c6244757ae0e2a545b6433d90e20cf23aac8230e89141e38485068e4306c484647138c022f82386c60915f917fe3868c370bfe3092386c6031b5233ac6f8953932e51bde30189aa8d4b2ecc5ce8a6d17251a86924917103c6435a201ccc908061bdc608467b8e1221aa338d51314f919a65c58baf1742142e230850a8b07568467f4575802e17343eb85fc8abb2f8c09d8b1e88b35fcc30286010c12307a0aec15d183a17fc61544458a82) (ReplayFast.packedGroup 6 0x211c482805f14321604aca80e1a21a032e00a8964817f00548fa8847120a20fc4348011218a024c05f805f01e603ac50c915b1ff21604103900b23ee16148f440bf802a47d40e58011218a02fc8ad81c701c102fe0f3822e812716bc30e80158022431400a91f10c2e1854b14915b23de41bc05f880f01963fe42e180928197083457040bf819600548f8861722b60044862962920de05dc30a91ef01f6079c8fb822f10ce231405f85bd0b82166c8f484dd2fa25f3c4c791e28197160405fc01523e2185c30a91ef00224314b14906f01263fe4b388011218a00548f886170c2a47bcb14906f01263fe4bc6880f22b603ec0f3910d02324cbc2a28177045e21a46e281891002127c33384548127456c8fb8011218a062404997912219025e17f80a933aa0062049c177037210ea00ac011218a014c2d780170c3247dc00a85810b0a47a4b818011218a565488691ef091e47dc0c285af20de00ec0bd811901263dec083967100123fe422084e303e657c441b8841104202fc142834125a2693c09f4093807600448629595221a47dc8f78185055e06fc04981d50466081c0048ff909c657c4bcc883723c6208414292d081270044ae490c4802b004486280530b5e005c0c28015010f0804a3c40158126004486280530b5e005c30c80cb1ef6021caa58015040e3fe2043d10d1ef647bc24791f7002243140c285af20de05ec08c96fb0a8a153cd278547010e3fe408082070469021e08c808909c607ccb0a80872f2e025c25e84cb106e20d4bd488bb1082215c8f4991f034e053423340cba21a004486280530b5e005c30c91ef23ee59c47fc844109c602340f980cb106e50540f8906f02f65aaa0f8c011218a014c2d780170c3247bc76396711ff244348fb81f32f5600a404981850ae6552c02d8ee1041215c48ee888527ba16840b340938022431402985af002e18648f7848f23ee07c4083967100123fe422084e30126443404681f3019620dcbd580bf282a00a41a096630a8a2b542da818123a10d0683786b3007605ec8e891d505f64fc44104093824e024c10081ae83e3004486280530b5e005c0c281f1040e552ca3c844a83e3004486280530b5e005c7bd8ff9002a112c0e3c1270402547a00ac011218a014c2d7801723ee18648f784e3091e552c7708a0503aa15c488691e3098e473a008c1510022456c52481e7002a47bc30a91f723e216240e3801700a2269c4e682ff043a47520e3c011149200548f7861523e247dc2c48017134e269200ac1f123e2123c0e38ff9002a00448ad81e71492005c02b8a2d23d215142c5966f151507c60e38ff9002a00448ad8a491d8e5e1c2b591f7221a138cafc858d23d2583c54d849900625dc20e3d67100a200540088a491ef607c40e3915283e3014400a801122b603ec286817103ce292411788691b8a07c4bd391e30ae25ea48f491f70c4a26e4bc3910c83e300445248089221a071ebc38016802b00448ad80fb02e2079c83780151efe04b61178867109257f200ad06f0022456c07d801523e204b40dc974e825b59c400891f7221a456c07d817103ce3fe4271812d045e0d04433412d802229248fb812d0b1a47a402b858122b6079c0a891d5038e08742ba986505f60f8c9ad8be90276173461841c785fe06c2096c01123ee456c07d817103ce3b1c4a7884f10a6212441c88b310ce08bc8ea81c723d259c47fc84e31466184c1ff91dd025a54841e7801905fe1e4c32b41c79532128a00ad06f0022456c07d81e7149216bc2479671002e3fe402b91e927ea3a72008c1c70c2e47c4008910d023a47dc2c4801523de123c0f79738838f071c8fa41c98a8a5ea20e3c01101c3172c886401183e2005400891e301c241bc422861c81c307c48fa801523de071c7fc80e102de045c0e483aa83e3071c7fc80e10022478c00a91ef0c2e60dc8fb91f120de07e42c4848f2171071e070801523de0404101967122c63dec26c97f1055e41bc0b78117038e47a4241834f03e247d21a7c4c90396145cca9813e83e300548f781c723d2120c10181012fe241bc08b80e10c2e06c48fb91f10b1a2a2c0fd91d5079e47720e3c203147e0404bf8906f022e05bc00a8ec72ce23dec15791630e2e0d3c070801123c647bc025843509fa47dc0e39a1d296a4e4c1e98617036247c453b85890afa07c4322864923f20a4c8c943d3855e47bc8fa861d3426072c0c98eb5027e0a144c58843266212448fc41c780225ea48f140e18022478c00a854529f241bc07091f50a9647c424f81c7147e458c38b97d8838f1514a7c906f23ee00448f1801523de3fe42208a99038d0386a7c906f0022478c00a91ef0c2e47dc8f8848f01c23fe4220892b038f5ea48f440e18202080c51f91630e2e5114bec40118886071c0089a4f0c2e52da008c1c720de05bc00a91ef01c20f4c00896711ef60abc00091f50c2e47dc56191f0802300548f783d301c212247fc84410a2e238c46f88bf1066113c00880cb03f247da1e9c4d922c63fe427191f68393072cb0d97d4838f47dca7c8545002a47bc070848915d23fe422081f909c62782070c4c707550056087861b0c3247dc8f891f502ea162407091e30a92122c0e3927120de44340e48a8b002a230426683abb38a3dea070d1f70c3647c42c4861923ea3b1c57d8435075641bc2a5962d038e))) (q (ReplayFast.packedGroup 6 0x844cc46538042194a345c0210ff51a06010939484c30084130467980423daa25fc021097d195e010868a8c830084cee4631804219022e5c021206d16fe0108ff286af00841ab435b80420d6a2ddc0211d6516ce01093968b5b00848ef45a980423faa2bec0210c61153e01085ac8a330084bdb440d8042282a03ac02100e90de6010893886c7008475b432b8042334212ec02104b90c260108e84842f0084585420b804239520d6c02106f1058e0108dc88173008428c408580420c22039c021115501be0108b0880db0084581406b80422952034c02115e5015e0108ad680a700844a440518042259a01ac02126450096010803480470214010c05100ae0084281854f0046271c4c9801900a655dc02880570042140c530802500e60f94bad83ac80a7014402b80210a0629842a7899300d601a4036806f0172014c05489c713b627742dd9b1e80a7264c530854f02c6014c06889cc82c7264c530854f00a2015c010850301a2271a029c0b914c202443d8854f0042015c02989d508c2058c934850f1389058e010805700a215f42c485b280a7014c4c940b982c6264c2a789d900a7298406840238042015c028867c8043008410585cb0c2a269a010c06b00d206b411a8053035a082c0358023004206bc10b80b9028d085e0d680211326008c0d780531cd24b3a029c54f035a2734105899300ae008c01080530c3257fc30a85fb035e28b419541ad841606b44c9801933aa0bfa105c54f1386082c0d68163132601ac034805700a601b4037801931065bbc30d85a51fc602a45fd840d06c6279c008420b82c6153c4ec8993160a06b402b80533106186c30c85a515ca17c42df41ad8416510410b820b02c601ac034806d00de3f8c0d683cf0a5a264c00c879300ae014c8eb85a90c2a1fac32b45a98042264c03480bb23ae00643c9806b00461fc479380a90b52052210bc20b00d601a4c73420b932601ac034805700a6085c30d86190b4a028411a40b98a9e058c4ec899300d20084036963b01720da44dd834d0415199e9678f27079e1cd22a7c6670042008c0ea81af0a9d199e03580692f81192651b928e82c701a4324899300d65bac0b187d7063a02a411a46578b4a02a2324d6eb02c61f5c4c986492882085e10b854f138516ee2f88992842f014c02882168a6f103c03941ad80d601a4011802100a2014c036806f035e4d9c7f141638cae16ec29b8023004201440298163035a07644ed41638b76264c0b182fe8caf16ec29b899300d601a402b8051046a0bfca2493810cae2af22ddc53700d601a402b80510b7608d4a248abd2db6195e034899300d608d402b805100a602a42d2861b0cf916ee2dd94410a6e264c028805326ce19260b180a88b7714dc02880530a9e085c4ed4537804600843248537035a6d7cbaf8a4b132601a42f2806b046a153c4e589c5034614ccc5798fd121a24444df888b10c64fe42dd9901137514dedaf805100d201ac036864900de3f8c02982171326015c02985368c93264c32496df00311926b6f94410cae01ac0118993028e01a411a802122a2192232bc06b0046264c0a38069046a008425996e5079e192605c82408c8b1bcc33c4613a5166bec93b45bb858a0d5438594868b1748ec86a858b2481103620685ba8b9701a40379b5f34a2475c29644418dae11022dfc05700a642822dddb530d8233322d9c5b324c9168e4bc99fa867b1c2c19e4597aea22504dc1457d80ae014402990db09c63f0226fcfed09be47122a7c05300a207622a4d64b2a5215e42d1879b3439151e3d595748a2f1eacace40a3814649ca227cff709be47b2063c0c7089d13f61b0987d002113de0d1951889a30d1c59c44cb86962cfa25ec67314410b7e16f84250e9e261445b44a38f260de42e7443db33a4e7c239843d04ea49e40af945488db11cca7d444fb4fa237437a84ad0a1e13b2225d4292c9a1f12220c533096253da21dc4c709a1107e2d286c90a726834a6543db8ae20bda12fc40107f2364a00ac6e70f2a1f44a789347002a097c28883d3a52a622c4d643c78f6627c206dc4011a89025604a80da87570d84008434f81ba102cda896f907b611b497041d7a19e075c8b4434193d61674a9b42af8b7e0242138c5ef078d08f6271900483e31bcc1fd874b26fd079e0fb89a2837306f4a06414b823e052c0b3415b8ebe41720a6c48f2cb903868d097550c0e2e2a065c019167d024e2c49316810f08f4bd940618f5e1f2447b895880230384049816d00224314030808722b50186065858100224314093809300c20054763817d02ee2b6c13891d120de16f40a5c59d0b2e052a065c011218a0054aca815b22b5024e00a8093149102fe07690671341024e00a91f5002243148fb809304022bc2049c09323e2004486280cb2c8a4432049c011218a024c8379703017e00542d7861d021e0044862809320de165477040938b5e00543108093002a47d42d78011218a014c8fb939723f2124c0a685812e9a4434093820122f9053600a91f500224314aca8af0812700548fa80932bde443405f8011038e431205fc0150b5e1882049c5af002a18848e880bf1ef600548fa854b108e24142dd91f9108621dc00890c5030a041c0a68093094a2adc92e8285054e46cc8c9804d070a5d24b9295e30c6e478c16b9828829b0044862801523ea) (q (ReplayFast.packedGroup 6 0x1c742708c5e814f354c0538d69006e08e40e992eb026e26dc0564137852e0a6444e8b6c815b6d5c49288f114e204dc3c488ab0dae12c42f3844d11a6133c299824f0506124c52f80ad14ae022401c891d350a4bac314965d00ca2154474880d0a361c8cca38e730c060adc0d341d3847235a40e98b3c85b3179c22686d709621e243f09aa112d625a454188d111da558c26a948f11560934044849101ee50aa053cb61003200dc3398239014e17bc0e98c9b078630cc0578e19033a0894a8d41d38bde00649758509178d029e3c48dcb190e306c29985eb0276093cd79885d11da226c2ab83910b5e3d3201bc23903a6372c5be8019183600dc643958105b2249201bc1d316fa006460d8dcb0bd6029c36682390c6e00dc2908ddf2a9e25b416cc86135e500de5be8019183606746e5813b0bd6364c0d880371bbe1f4438d878d19c241320e9c0a704721e2431484b11ad214cc0e9844d0bce298c4eb89732986247449293bd11e262cc53893a7011204dc16c86030b0a161c219882506da0dbc4db9a3c85b335a411c80a70a66298c2f394c30f1212c492a80f7091e25cc48e93bd316624944788a71115611349d381370112143c0e986290b7223ec47e88c51b8a02c416d882506de0b64233843314f2202216cc973123a1b3416c42db92e616e4481891d0d9a1ea416cc6f12fd60b6448d424b8b865b2a053c2390f120b6c70b8d490dae029c70c85ed0fc2258c9de8b97003230cc1d6883e814f0b6c6a4823909e22e5c00c8c331b4a068c2f7836d0dae2b6456e8789192608941fc891d10b65cfc31e863f039e04e409a8449088e092c12680a735950b6e11c82db1bba2df42f580191836009c6ef9af310be216c03b8a831b2656042908c8685b708e44b9892511e229c409b8a63123a4ef4c598089089a179c29993a725be275ca6184b10f12495424786d70c5226dcac182db10b220ac0d3864f2ea62cf43168b3e90570c74542480da77a62cc258882a85b703dc01c88c9105a146c05884e109ba4e6421982b5101908e66898d25047225cc48e93bd05b520aec5b84e1034e0adc9cc42399a26349411c890d05b762cc5a68019190108e633986371a4a46f436b85e7089a12c45218a4715062344ab184cf31ea0a4c07b8491110a022c16d8239260621d440e882b115602c44758019277a67ac5f548859a4a113436b88d131ea12c42f384cf01ee14344428637237a290c5238629346e642c37784e11a621da41288d3329fe22ae29985e7089a29c40bd8552910b1b5c69285e7089a12c45218a470c524b344eb930f350a243448588170ce60a4c24988d111da25b426798f514e2143407b817b103a4c0c11c9a3732161bbc6988251358e34ca128c6e30e7908e611c82db04a111062f386210c4616bc2868440897f151425f98891e321e5c2e687d1110a0e240c581470eda2532442c545097e21dec4485cd29e214ea25fc4f12ebe12fa401c53d06fa173a380d5bd003112fe27895bd00321c041f38b2b2b7a200c43b9b51081612fc1f3834d00224a540a387b090ef200c1f395bd003220e61d58b2a900756f400c8b5c8e035d6c278c0151aca5b7c0ae43c382ba5b7c0ae8015185e0f0c3808e16878723d4b6e415d802a05741e18e1709e230bc380d83d2dca32645c98ab31a9113c600c8b9287931c0453743c387860f24300831d358600645c643c9b6be1794b72899f07860c741e48b551a9213c42a3c83f09de14d461544f19222205c431897b27c6325c61680af044a06740e743c980322d521e1c15d172e00646198225033a5b9464d83ad30de372a1d6c603063a38320aec01528b65b94a328691098235240ae96eb1726326467295390791046ec65988a802b5b9400a945b078500562788d631ad20eb438d8d4916aa006408d8014875b1cd427883ad1c2113c64018547193613c41f28dcb19362e5c7c49a2c89e30d34692824f1a922e5c2f78019015e30cc1708225033a13c22a3c8470a2d0f0e38d83c28a2f1c6ca328451137a005c2a3851726f220e2423d9d5081e1202401c6370e361f443c68d49075a3384401811b89621bcc1a68b330bde00645e1860908021fec0ce811a90071c6c008929531462d5400c988b0826005c7e185c335850eb637987f30e360f944618481075a67543cc95bd1f120d8401783f5040a17940cc80171512170cb0788031eda2e32389c6090e2521163f89741002d20fe0ce9308818b180c062483986ce552429681910c4d15ee2bd8a170af1060e34580810b9505ae0c1953702d605a4557857b0af200c4040952a901f06742f885dc87571c6c1a683aa900314d430089508ff74054c3447f18b9a576a3ebc13b2099035638b80d48f631734a74477bb21623bc538470f8e1e24f23afc787297e154a2efd5690bbe12c46a4430f9db223f215dc6d1268a4d341879a36811f023c15e82bb34790f0e1e183aa8e9f08940cd997507f224a2348c7b30ffe1ab42e18451002e69422cbc6f30b2d098e34882632c451d2e2e1850d0c3d1ad61a583aa820b0efc0ea8407033606c4897409d8d7a1ad4082809c832f2c4c0cb8c128e6b0f9497446f786960042251c451137a1b02010c02109450d3e010834e8c3f008430f46c980421bda360c0211369010e01080428d6700844c440178042005a2bac0210ae9071601081c48d5f) (ReplayFast.packedGroup 6 0x1244141842d076e228445188a526064cc440f9abf05c20ad4129422781ae2d5a0dbc0d716ae0b5c1d581b716be05a45899b5104ee19cc1a682d70e361fcc461801116a24a54479814721a61ec42bf8b54836f06dc0f8897912ea222c48c92bf0581088e16b83aa83e3035c16c41b781ae22d494c82d882d3035c379840102d222d494c89ae82d3035c0b481b7173e1c644ba88130446500a0dbc16904ee2d7c20086f335ca25d4409897927ee222c369834d0f4a183c32284912c7e24d421484251fd2089c1148299076e228c47285ab266105a620081d501ae1fcc0db81690e6a2d5c20b860f249105a613b8673036e4d7c06b86e70f1a07541a682d70e364d1c00892953116623c288816903b106de20081d501ae09dc339834d05ae1bcc38d87f30852109411083b5294e0eac00887cd0ede1e842e695370fee25e454181b716822d442028b54836f17340ea88c3082e2a8c84c90ad179d035e1a682770ce6035c5898401036e19d49d0897d10321bcc4bc891927ca14340f88f1f174e1e3c51083b508560884d2d41f181ae2c4c20081b7274225f440c82770ce61b4c1a69457084a1dfc1da8a20836f035c589840104f209dc339834d0de606dc16d81f10852109411083b534b62884286877f2ff507c637988b7116a204c94c9ae7258506de09b827681af09e413b86730da60d3416b86f30e3607540db897912ea25f4445889512324afc40c82f505860c24ac2899b03e22d9406b8b3f05660c7c4918f1f05b50c265ad82c3836e25f440c8979123225d495f888b27ee19740f88277102619cc16142f5836e25d440982770ce60fec161c2c3169d06de13c827705ae1c6c1848b3f036e0fec5a980dd0a9e2d3c5ad87d5126e4ca41a787af0cea0a74a3d83692c5e620410e8b5914fa167cc2e41b784f209dc339834d0de64e843fb87491e3e0b6c0db82f510150c2613b867304f20ffc439958516a50bd6110874a85b72e24ac28bac84f309e459f83ff05ae1c6c1b082770ce61bcc78f82db12d625e4ccd874925862d7a16dc2b30da60d3444a8919063e4f9426d84e31d824f7a13cc279162654544bc888b123225d495f897d10320b0440982770ce60b0e3ea8f1f16be4b14af48b4116aa0dd44fa42c1932207c45a742798da609e45a782b7096a5a7213cc40b05ae09dc33982791e3e0fcca7082c10b8664c2160c40b04f20b5c13b86731e3e0b3c1ee9b5129c6164c5af8b550c0a1f8a13cc7af0faa1b4c1ba89f506122d5477d8b5e81af102cda882cf0f6a540c17a847104f200940d580d70ca661ac1918767252a23cc51042778da60d3416b87270b2e25144a18941122e4e244099299058209dc5a79a9912ba181425a87530e921e8c2f285e325862d6c0cc8b5f0e223c643368b412b022d6213bc2c10da60d343938941253225149ab85970de609dc2008b1305860b66ce68b5685872d4c2a78b4f16b624dc3d198fe84ef0b04369834d0e4e250494c894310261c6c4f793a10e921e949618b570b862d7c5ad8b5308da1f4448a82770a9e0c9c35f42c18da60d3439382c312824a6459f83ff3336258413788910de60acc18f957b0ea257ec27282c110e50b0e4a09299167e4facccd42c1a73e2d4a002c0fb09ba0012141c0fb3275007e08e919a801f012c14883851dbe007c4178843001e6b12127c08b17510936acd855b0a4108e600b81110c4d088e2f68d4a83a70f94c4b41358a72107c02d85488163186400b40ad86aa0b14cd740a796da00643ab408b9ad200de05685e7089a14cc0458239006e2db400c93a70eae63cc4754037815a179c22684b1014e08e41648037121a242c40b88ed12da02c4d6f81d3176900de05380ad0bce12c429982d7006e08e496698b3026a088c00c89b713660b64b728bb484470b2422686d716264e9c50788ef1896074e1f386eb27c104d633981d5033a03845429585175e19d418e8bb2815b14cc04580a7006e19cc11c8d930faa0b240568b7d0032306c0ce81d3324a17842ee8dc10956374c68095850269074e488886335e504d66ed86751bb902b62f58b7c811700dc11c80ad0c7604d4475808b1b962df4058c5330bd64e9a045c13512c623ac4668037015a18ec11c824d0c7200f41b680a705ae1e2431b84b1049e074c29985e731ea4e9c4558553099e03dc24989b7103a371498a80b1011660ba0e9c673172e386400c8c332a4e22bc40b91ab1e3e383209acd69047204d49de98eb16c104de3398f1e826b4b7c9de8dcb16fa535c3548138815b02b43548135277a04dc6e58b7d027314cc2f59942826f04d405686a90d3e08e41b680a705ae1e246b493bd0c5214cc22685e714ae558c52f9a8531d620943af89250b0e234c47884cf115603dc18796aa826b02b416082c30d3e08e41b680370f12247442d8899026e190c78d95630892111c5cb8add003217bc0d18c33071e0e2c09c8135053220241118810815b08e41b687890c6e02b429985351a9238340e9889912c6093c70c838b076a24520e9c0ad0a6608e496f94d7172d02b611c836d0f1218a40e980ad1049074e11c891d026e558c0e98b96849f17b455341d3b3fe5004a6b413791320db46e59ad516f902b611c92df29ae2df411c92df29ae4ef401b862909621b5c9cc8b97089a179cab18a5f350a65bc14189250926161c46984cf01ee))))) (q (q (q (ReplayFast.packedGroup 6 0x50603080f309b248cc0a0820d200a138c27392252442039424b847b2a1a27ca0a0c061027a0b841c8413d80c2136491992250c4a137418740f39dc2047c2de970281db03cc07682991f19047e3608061a4660e3c9128061023e138c0249004823f0184aa58ed300c22814891811f069e48ac1c79225091e48cc09e858103aa081c80280f12be220dc45d94150bae48bcb3185732dee15c42a292190b6a5f440c0922123fa0e5c2d04061869e48ac1c79225246641f40bd806105de401407884e305ea0754100801922460e441c0811929da57c441b95cb108255dcc52814085df018483e967105dd0bd6030907d030a08d408382efa9da0bd2030c34f027a1604915838f244a123c919907d038e448c08c96fb330e1514bd4839b162607d490882ef00c10e6e919838f244a488426e82070a062d4a1c8c38b22450e3e17a8619071748bc1b7c5d7246504f6ae49595069e48cc10382092e060dbc30c813c86df448c2eb922e827b448c83e8119245605ec80281d5244a03c427195f1106e210409e8019027e2d4c2a297db330d04f61c0954705fe04f21a7d2330c2e48bc2e195950647175c89143198b8654da187c47524410c262a297a9330d0bd60e3912285df33b403d9312851747f4148828b23310bae14891fc85c742cc770906885c3185400b42dba0fa186491789332e950a66b389004851747f4769828b052a0a648dd91d505d648d20dec1bd2c3e448a16cc4850916488421a9218847f08fc1779ad6809b013416e86b685870a9c32398072c650b06b1b8f24857714e42a442b98ada53e215ac1dd16250a7614e8056856750bcb0b4293a6160da2141c16f0076012c2428aea84f31dbc1cd8d0a837f40cc0df8f3a826b07bc81981bf2ce23cea073c08b1c21031e0638135052605cc0738b530dea1b445da8b970f064dd4cd382830be65fec5d4896b0ce62cf446899e321c504d606380e7026a09e407082b284f3173400b82330b2a27cc159413582e6031c1498bb50b9a1e445a984ad0dea039c13c81d5026a532c2bb8ba113e614bc2f688d91e060ad209acbb5088604d45d089f3135504d65da85cd0f5e27a44c181350cc211dcd0e8f73230639d4d7a85ed1d9d09e638d85cd04f10ad6486943112320aec27642b384de4a0a157c2330b290a4e5a9817327222d7a063c0c7055e2d4c3c887ab0fa621e4ab385b3002e0ab4a44950d2aa620c430c83190cfa467c22540c782e617f406342838da224eccd342798c3a1884d1399bc818f05cc06387ab172a1f4c5a980e7137a0cc437a86d10e364a04d138cb9332e110ccb898010f1e234c3e2894b2d91031e5a986f501ce1b4406385f3334e25ac4688919141a1c9422186730fa61eac4de87cd074a665a063cb530da209e45898607018e07c213cc4c12c922d9c28a8b3e84ef0174599417384ee05ccd28427796a6039c130826f250627cc07085c31e3e2454d2d96b5055a08cc5718665040e19f2130c451044d05ce35694a104c22d4c07385e50dce1bac35684ad0da217ec13b8b3d0c0a05ca13bc6e70dea1b4402e8ba9172e022c52982b705662db44618b3e84df185405842618dce1bac356878d16a612b407386d10e36098447a82770c36043c29684a50fb227cc0b9805d04de2ea213bc8f50dce1bac3568b53095a039c36886210b86173413b8b3d02e6182c59a427780ba2ea45cb8787088109be3ec87c517421e843d68baf0cea470a0b9c6f5167a035c4bc9431123213a4d0d845f0ce65f0c0b942618dd61b9c31195cb0c3a1734cb284c484a72ea49878b96845323d43f44227937a005a0f8c7ab167e1c543ff41698bca173430e40b3816658fa073c50f16a502ce4b18813253202ca06bc0b3257e017459580e7169e035c59f886b2ea62d7cabb8b4081af1bcc0738b4f07f61fdc9f5887302d2035c5a9416981ce2d3c1fd93ba81cf017459580b310264e240738b3f02d22d4ca8a8b1308162fecd4c84b50c0a25745a087530bc61794b1f81992baa2d7a0b4c0e7167e017459580b3102605a443983f535762fecda88b4104c258fc5af416981ce2cfc16c86f301af153c06b40e785b21bcc1ff834b10e6039c5a9846d2b0a11cc5ac867313062d4448d8b5481cf1814abd40b380ba250c05981691656039c59f99610d9e5b945af40e782d20b6402e8b2b059202cc4a188d70de6039c3d18b5b01ae1bcc205854f16a612d430284e909da117c06096b9064619cc23540e78de61fdc3fa83f535766d443028b53265209841a280e70e5105a60b482d911261bcc5049869162621cc5a7939f0a9e09bc2828b3e816702cc16c850d02d2282443981b7aa2e170c23984b92d961694281806d2cda696a0b4c1690c0a2d4a0b4ca09354d02ce05986f301af61a458940b38de6505c5ab850d124e02ccccd9a99167e2d4c2a780dd126e2d6cd4d8502816714343d18b5b01662d4c2878b50816711cc2a7985d0879017602e897503e1017606b82d9036e204c961874d110e3fa449a94032c7e09dc0b482270f4a1b4c1a686f312f225dc4be891927fa20649f2899100ba02cc2168601280d02ce1a686d304ee05a40db82270f4a221c409963f280624d47f4897d10321bcc4bc891927ca264402e897727fa4b0c3a6817f02e218042c8405d84520174149829905c60b8421682b9099202cc4148a7a8453) (ReplayFast.packedGroup 6 0x48b580ed000a434400f907d02de00ec0258061200a02c4072826920d2489404992331042138c41b8769019a0d2cd5891d481630184802800f000245ac076800521a2007c83e811702de00ec02581df045e5ef42a2886701262124912894f0c2a48cc917858d2e4e488450a921880c3003c000916b01da0014868801f20fa045c0b780610126489430a80e5246648bc117972710ce4864424894f0b02163454392208127003c000916b01da0014868801f20fa05bc24184892442486421a812d0002007cbb9848c80c3003c000916b01da0014868801f20fa05bc01d804b009e5ef2007c00122d6001486881e32465000600290d1003e41f40b7803b0096064c30d8617244a48cc917806132ee07bc0fd81012246484451f967122c6392419a8f8d1266136400891bb01ee13240008289312a48642418491244248d4b2c8f7d23fa4664560800e80c3185c00f806112626714499406180c2185c91792330c3648940498203200a6bdcce28f8c80c32c4c30b8193003e4c14499404f827a007e079804f003e489405f912329f20184002861b01625d6c8e4922f01f208145ab82ff1462025a07ccb130be230e2079c04f017e448c0028ae932ed03ae30c922e817f0e2c00f92250c32013a00fc01f009e185c9179233017e0c8a00fd22b091e001486880bf224648cc0f7801e817f02fc286861d009e03ac9be8f8d246602fc91794f9000a43442b69219091218bc574900481d702fc91792330242013ca7c9a4b0a1a0014868820504061874802856d243212243178ac71f1902fe00290d1009e0484b34922b02ea53e42b892190a8a2ba491991c9200a67140758f8c80c3013c00290d10b02018490c80bf245605d40799a4b29f21e4c2a294cb01f23e3430c922501ee2ba439f823d246503ae07584e30e7d03e60909a4b2b86081456640f380c2486405f922b0916001486881750b02448c08e923303de5efa05fc5bd009e185c91794f906de448a030c04f00c20ae4049d1230c2e0e2a032c1ef0125018600285a5092a10d40278ed300c23e3408383db0c3a3c94aff95cb2c02115c20f802b00521ba419584f280c300142d281c9000a169491980612e4248bc191804f031600142d28061021e4b44142922b0b024344d2594f915d24efc802997701d6000ca0984932d1a1a0491a4061a46648ac027800521a2489430e848f306e49c4891404f8d82063c00290d122d648cc0f18ed301da013c2c085bd029242b454d8031022a448c2cc973103724884427922f118e1854bb9922524321374be8404fa2d603b4360800521a248cc0f18171009e15ac311806100ca00c409097c72f26448c859900509b202fa032d2330d8245ac076804f00c215ac311856d2432063c00290d103c6051c03297c72f26401426c852501e62afc0a190b3162503ce9178f8d1e525ffa032c623245e0014868916b2466078c0b8802d00ca3e347948a97099a2c4c43492a31b8a448cbe981b5200a625c1e04065805a57fc31140618d8215ac311922f0ada48648b580ed2466001486892210b1a06e48919811245e0014868916b03c605c47c68f29152e13340ab404f831e0014868916b03c63b4c0a490ad153600c401481152246010491089b90b1a06f440d9731245e57fc4279773244a231cbee921880831eb4d3f4005823e001403280f300c245ac9198189029605f4a9b9703229a059c83e9123022a05dc05f932f200a03ec07c8213244a475490881c513f50016002922b00c245ac076804f02fa0624032806122d63b4cb81914d02ce11d4020907d224600c4014812902562bb43d692512e1629f4b3b80210766511a027c06122d603b4002922b02fa052c0c4854500ca03cc9199221009e059491284832e0645340b3814120fa448c018822f0eea00ec05f886710da5ef480288c51192635c142851b243210c426384651f1a19dc83084a724690596002922b0c2a05920bec06500c245ac91981d503ba5d5c8914165800a48ac032914d0721052e0328061229a0b8a002c06122d605fc2d7854500ca03cc9199703330e052c91084850b0a603c47d8901118a23242338463085e3c9491280fb0a36001433b8455094248d20a5c6b1279e23dca73970124a104f6b38826880cb1604079806122d604f4912862501f6166c2de9221009e120c0a5907d007605dc0be8065119605920bec06122d6052c83e8177027a18942cd92210b8216f40c492250b0248cc1428023041a083c0be998903d207748f5921122460044186829523f9083e030813d0c4a5914171420d80c245ac0a5907d02ee04f4312859b244216f4912858103aa05f41718269041e042486c417d81e601848b58a7b10ce23140b2d7d12f46486421798d6829704f403086250b7a16747698a9a827b0184360806122d603b42de8615245e04f4b228390827b01840c4814b0b3648842c081410279052e8b581bd01c905060c4806122d63b4c0be817723fa052c83e413d83aa03cc030916b246608bc433886d1066175c891820f041a484480289b1019a121c18a923500e64752079d233028204f408f859b0c2a03cc91084e7200a08341c840f381e6018409e80e502821364919859b2442139c8029355299203820a0c4d900c248cc0a086c102ca0ad401892252f26137491042b581e60184072814122d648ccbab82b52245)) (q (ReplayFast.packedGroup 6 0x229a0adc14514ce17342f285b3028a299c2e685e504aa1d142958529006b04c43c886e129065d1c01a964a826316fc3c8857b031a3314318813102b505165339a930b9a1794b2594d30d2a05a410b818b063a5c0c0a286930d12056cbbd82550e5e06d42f2949309860f340ca416982d2299a0dac5e514ce1734d49964b29a61cec0e2810d03160d8a0b1c54b345505465b088b915ed05363a2873d0dca6c8a0a5d8d708aa127430e411f811e175418e811f2dd6052cc45814d0c45052e08f96eb063a052c0a6c52308b1052eb75808f0baa0c743a2862306c604048608458823f17340479b5f06624a3a08bc70b2b5608541b1408f8ba617542e6831d0bca185c30a96eb21ee1b8c259899f0d66045c081811f011e052c04f875506b6352c0a6897527124b342a3414d829a0ffc1e483c5193905365e9877119d1052e5c68b9b167e2e042999b1a822f43dc0ef9a00820711644f9809f92260bfa047c6150c2e1d5408f90f7133e006c2ea85d30dc61acc259878d2dd6185430b85cd063a0d6c0ef809f189a1cf4377808f2fae0a8c0e4814c811f628c2f2808f2c3e040c0d8914d082a5132081d96531461e341e783e52956040c0e88fa1012e1de42c187bb081232bc2638f64820717dc59f408f8f4a1e342d781b509e20f9429895db295638d459f8b41168e076c1fa87fd12f225dc44a88ed27fa154c2ab93490b22045c2188151011e08740a5408f868a0fd419080c1284e040c18f81d502c6023c88841db87c2076c3b78fda813f0d6cc5196eb04aa1edc39890391972078c04f81db082a0f2c1e68acb292208da0edc1db04362c4a04fc09f19ea1c7c594843f0975077e87b899f0dc618542e985d5063a083a08fd6eb0c2a185c2e685af023e1d540ef820c841f19ec81c88fe841b094c5be41e39c6a160c67c809683bf43dc2ea85d306b6628c2e686e30d66185cb7581c92bb63f0a0e4d6dd036b1474275411f8baa174c87b86e30d66267c259878d2dd6185430b85e50b9a16bc12a831d07da1a240389a8b09fe1154a8982a305e6047c1ad802d00620ddc3d0960f2dba19a40da8e34838b173431241bd81fa03d47d141b9837218243018ca283732f1c3008bc4835b1e9429a950f12c61f7c34c869d27150626239981a8307574c06b417faa6a5bb20b3cd4902c36e1c03081610442059c0b0822108260584110817f06bd06063cb80610fa2342c031849d02b505fe030973b0f2e1fa437192a100f201fc9728161044205fc00c9521109905fe030975902fe0bb4343417f80c26194115869682cf619416341618bde0584052918702ce018414f817d80c25d6425f819482cf461c0b0817d00c20064057816729e2622422e8c6f29a205720bec0610e55059e0309a4b003221da0b2d8890b9a14ea0b0cfe7230d018e0308147029e00c429e816080c3018c3c987e90dc601840614105882e0412031c16700c205943cc83e52c7606c4031913f02fa17bc0b2416780c205943c987e90dc61e641f2963b069a059a0bec0612c76233c0b287930fd21b8c3cc83e502cd05de15b874e80c305943cc83e50f260bfc2e18f1f0b6601820b3c1b100224a5472b988b06bd05960b3963b02ca05c602e8b2a82cf1e4c3f486e316b905965b08793045105661b0801102af2cfc26584d0829b099ca55803308aa0fb20a5c1d9162503b60c880ec82871e4c0c140378a8a00da0a0c34b05bd03de07b89a8827f1fcc44b412d85ca3c9a08fc3991ff903963cd80e4809f1d94027400582220012020c599008104763b38278822b10dc29b4095813e0252084c0330e1d0276362809c81f71f5440140f985560d8c1b440f3900e68ca078c08b188103b60c99a8e81d720ec93a40e588a6195ccd84073881a01cc30e40cda3fe420c9219239247a48fc0c0854d086216dc92440bf8c1e184a036c5a518b2162c5ab4021835a008465a83b100d90126b388048816316f420f4049a27e01241af409389f60ccc04e84f480930124796810103163ae2043c84902990126024924680c7068c8c740499e5a0d7c05f806307020e9c1cf91a90092439c9038291023a07b4bcf40638316040452c40618f5e51da02fc5c30cc9013e3b685390745007e0808207367d003e1b382348003003c00080ed22d500163998cdc8003003c027900501e2489402f800124560014868801f20fa045c0b791c932ee0b444298905143203aa027d671001e017c000922b000a434400f907d022e3e3407b922523920b6a007c005001e00048e4400f80c2003c031800124560014868801f20fa045cb9c8005010e013c9ff4087800a4344919997703de07ec080912319524842030c00f00c60004915800521a2007c83e816f0076012cbe2800124560014868801f20fa05bc14599870b6a018447d4063800248ac00290d1003e41f408b816f00c6123c245849305b2489490c923501ca1a048fe815910a22294bb29447076d003e0008087001e00142d28b56810f000400f800f06120014868801f20fa045c0b7813f107a01864248f36801f000400291c880030014868801f20fa05bc000916b01da003c096808700c24882043c001003e48cc072922504d245ac076800521a241f454c829880c3007c000906904d2018424c8087140604240b182eb2331021e030801105120a5c14791bb246a021c8cc4061801e) (q (ReplayFast.packedGroup 6 0x4ab43868ea30f6e03020bac617126602d400c85c30b9a185cb7483ef023e29940ba99450ede03020bac3d12b421c345658a44816b173430b8a8d11ce5b9405a41698ce21172060d2ad0c3a6a4c2e184592fb603020b1c6ad20a5056e81f91070a9a440a0a8c41900220d2c65b8a071f760fec3b1414d86623cb209ac019001d04c60c88420822f22f459f40e980fa19aa072cadf15a6312a062d7710f91030679684c51a96180c86140b582c23524030974100da064c05a406d817e01b203fc06106be104cb9d92a10f2e01fc03c87e90dc60da205ad5cb098a0184a7880192f9a622c11a826d00220404060813b212e423c8448f3520c63ee416e84e3119e02d2060cc5d068e233c6588d110dc64f4205fc163332d01b69449091039607047d297df227501160458dd8806f13146a44035863a00143e686930d2a19e4ae4822107021a24b5386830ce624bc0a28255021a622c398873702da062c66e893f075e45ec123823f05e208dcc659b2d008a00dc03683f507ae105c54983e50cf602fc3b580351c3238c465688151bbd02fe06080bf018a03946f28de928a6378a072c61113a249bc7db89e3056650b2062c89f018a1e0c36a8a5d274a37da062cdfb102a324205fc0bf1a95030607280c11a96031460940e598563074062c60b0c250306060867d184103062268a5d13a2309a036c343309261ec03686ed1fba6b0c0dc807d224a205405781bf026a30d42c48f8e80fb18046a5406d98ee35ec6a988151ad100de589803730f621f4036403796260d141fa8a930cf62d843f78150803b28ac5ca4007806e3102002c6c1063a00142918007021a040486040078e12148c0c88363046a1aec9bd814c800b1b04002801d03220d8c00386190e8a014c060807d046a01341da82210bfa0d8c0a2831d2aca1e84b758745068a27cc0628b3f0e165c24365938f16bd03161ff8a23281501f60c88235009a18641b1874500a65bac18e8b6f00fa17f2060c3630e8a1b8c39e98232aee4de203ecb812ebe03945c489f337022e0a003c6c10322007411a804d2dd62e2c36080052dd60c740c8801d046a01345d08b7d0c320d8c3a28053000e03044f9807d2ebe03945da9b81175101f618e8ba1028a17f44cf8251175e1bbc8c640078d820014b758191003a08d4026861906c61d1402982a92082001c03e92d107da1f3c5d485fd01160944abb982280fb1b0400286190cf9013618e80d1013e12ca00ec6c1000a04341198101003a0c7436086192dd61d14341964d08b21efc12a87b9125a19f418e8613183d007602686c1021a04040028619003a0cf43a287bf04660c7412a87b9125a1a0c00d964d01d25bac003814500fa1164852867324de278c7db8175018a045c098844f05060a2426f4131a3ce49a48e08289091e5f1208bc6fb08c2257c80d935703ee25dcd7240c58ce623e45d088f915de33ba03ec04d0c561b040868101000a186400e833d0e8a19ccd4582332dd608840a2831d00fa338c5c58df51b8237f437e87a70dae0ff422c8aa1033a12c4486817f12424fdc18b865a80fb1b0411996eb063a116402687a30d82043408080050c32007419e87450f7e08cc18e82550f7224b4341964d0ce66a2c43881070c26352c5c08cdb1bda451cabe86d7191625e43728305335e2a0c123839d0c7e1e2468b404d8d82043408080050c32007419e87450f7e08cc18e82550f7224b4341964d2dd6013403e8e01017e37ba03ec07d19ee408c712407d8836287c661401d8d82001430c810d0e8a1efc119831d04aa1ee449686832c9a6a2c4388101020e01ec03e96eb0322001c0a282431a0614bcaa493011576494ccd78f490d920fd41eb87e70039013633e8c22806b013406280350c1a28bc70a40c59bd6144c6e0404d9a96163c706403588c2183451e401d88b2007401a8d6d2d7a3d745a94035806a2ed457a80359ef206740628f4f21fe0b74651401d88b23d745894005800a14ac30e4005b6be1b040c88255063a08d406896eb003a337405d870b0e0a00ac59f989113e659c40a282550c3a471c8138005062647ca00ec01d0d82064411a96eb36be0c740688363000e051430e8529042e27cc0298ae7054a424c94391f3251a3e9c89e91c7234e05ec249804c803b1b040c882352dd66d7c18e80d1000e0514102861d2b2a458c29489f300a62b9c84990e5250e409c92291f3238e05ec0f3400784aa0634003861f0a5614a410b82a5002e01c42df81312e25001e0c68255063a001c17b9713130e4c9c0a48ca507725a641d09b7f0062085c00e845b0e8a1aec0299b23311612a4d30847c803b045c180801d042e0532003c00736ee006c3c88545031a051412a831d006a55942e5877d0712171c34980e904665b641d0839f072e1594a4e919523a6487491390cd051e16c201ac2550f721d14295852904de00d2003db770f225d7c2a2818d063a0aa40868053042e0d8c2e595670d7631343b78e7511e65c0c1c083a13112034430e8571095205a40ad89c1032a4eac4f98329000d06563728306800f46e48cb92172452433c7c59223050e05d4003415b8a0e27cc23e802d006602ec13f815a82d34c6c65483de82b707542aa821f082a0c2c8dc9197242e48c48018f8b050e07920a2c5e514ce173430e815b028a299c2e685e50a5614a439d86412082) (ReplayFast.packedGroup 6 0x5de09794f0828f4ba41f3819f16ba046e00c80c282074ba4a7894b5028e05dc0cb811b07ce067c0818caa833f53c4a5a808f033d065e0978e1682ef04bc6984147976604be344808f029d046e3ca94f104864ba4a5a86e70032047c09d8757023607046ee8db3321e312208dc4190806410a081cddd1766560c0578019144e067462440f79836364c066c34d02ed03162f78ab080ff10045dd406d844a084a00dc0113606286c7ae8527095e06f402582950b12123c3e497c50f5a006a003c3e500320f9c3e8807f2f9a62240868135311a046c02b97f10dc6241c9a3989900da1f9430c945b09e2054c003831d133e24bc081895508f1001e00c810d2fe25f34c4480573132054cc468619002606148c08135270a54842888569018a0c942d280cd000e0834200808a800f2c0400340c5818a5122036c06d02cd01fe07b83e731460f9409798a3048601fa097c283082503de1f398a307ca00643e88361252a0b3c14587e70fca0a1c13782430bf6005ca2d8fc304821e7c27899652a4225fc9ae812f13fe07a4303860327920c947af80f722fd04bec51879f32ca25fc244801904824e14a558f231f860d840038605032e1c5c208812f024e0104281987306520a1415490bf121e41445eb843b028d0a2e20992a106bd0a1e37394f1296a4ba43ca96dd0486047c1f3801907a50a0e047801684f709ec30383e91c0d09ee1658c4a84f309bc047861f0e8a1a543498679063a00142fe8c590dc61d0c3838a6484db16bc5c38bab173a1e9c285426787c60002129c5210901078612981e12311094e0fd81e9217509460e396450d81008e252810f004509161ce9531048907768ae910f03ba48120b5d54b057605aa123c7f104861874310818b03025d02121c5fb108908fe35e86ad0b4e0c120d4c01905fe04540d48a00847b1e4c1c985ce845f6124d6b422ba49a1c547304229a5d630d210ecc11178e159c619421b8d7267d210bd20f115a3e0a109c19b0ab1083e6d88e111bb2068cc7e853333fe33c4486891122ce222c43193f9320231ba106cb591a9a07fe1078d77063a01346b58bf70c06083441f8d7b122251944328d5903fe5224660420f841e084c6bc420f841e05841308d7a842717bc258968512c64ef41098d7b06fe32341b88d6b17ee34f43d7801906ea201c29785e1033261acc5c8cc135fe31ba109c5ef2d0a258c9de896b123251946ac9a6334fa35aca648cc0841f35341098bf7042e083a109c20d042635da10bcd4d0bca2d642fd8d63042e243448c804d003235dcabb857f18de35ac09b9b82842f14ccc5798eb1502066469e870117ed084e6a68401041e17ec0648d62841f05845ac420d863a05146b58d4d0c1e14d4277881712f608346bc899f0ee235d2106c31d1ad6183c6a681450a6a327c27742038be21dda0f3c4730b86667428185a52cda187a0cac16f032907963dd85ce83c70b5401241df855228920edc0d7174906d60df81b507ea2fec59581b507ea2fec9ee81b930be0e7c0ed810d26160a4c035800483b706440da83f50372617c1f28bfb059e4414b35940916c2074602e8b5c83930fc400041c387de00020e0d9a10dc609bc3f5916707d506d60dc81b5037f28245b041b998f62d820dac191001e0fd4bce88f306ce55241b9833906760b3c103820327960f843b3876f0f8a017cab286170c3627ccd288ac90d4a2ec20cac04b007629d208bc339022d05fe1b1874482eb53343d685d08017122c0054037b32e15e401b41638d4e62ca0a8c00510f104d60c88134829f00143e6414d80322d02060c1851e7e064c7d28fab018218640328fa2828f3cd41c28f66818308c47d48147031603045894147830a3cfc0f78faa824b21bcaf08eab065a1b9466a411f803254840d898430a2103560e180c183823cd205ac1f303de3f1a031cc2f0c06181c4fc405b97ce180c3038d2911b6346a009c019046a6224be680b9026a004c43c8451029e016c30b9553029a5ccc499405b8db21f343c796eb2a1a6ce2009c019046a043c08098892f9a02e409a988b016a0304d25805b028e053c0918125264e00c401780132dd20afc42587ad2ee209fc03183ef07e651d4164841b02c6293418184590f9a605c9308fab250619f430980f724ed018e2fd8062802700bc00c93af082e4754009827b266a09fc19f87ad0d8a173a009c827051a004a060c0010032622c09a98892f9a08d405c8101021e02d406080d5023e00641f997f9114e04040a885d92e6605320a8c41b0022255c20e8684823f04d405a801931166224be682350172040408780c101aa047c3c885fc823f0fbc1f987c90592047cd459167335e09ac20d987a823f1eb43e69b390dd20c0c3239b7b0bf90356bfc87b10f1a1f243d687cd003218743f380d50d926ce47ae95210bb2144206ac01914b50306b7480b5003208d4087810131125f3405c8135311603043e680d50f1a24542fd87e7020633643e497db2866140c3d697710e1a6ce423c8033270a64e482b96e502a1035609a80b500321f3449785e5046a043c080988b07de0fcc0ba845901ca4f34281870d254a0354008841b0622651408f8199065e33220bad4670bf9047e45e8bca818302d400c8235021e187205ac019046a043c08098892f9a02e409a988b0c2e17342e1814f016a05d4499811f2e66)))) (q (q (ReplayFast.packedGroup 6 0xa4c2d794ea806b0054030808f0069011e00a804d00ee011c00a80610bf655dc00380a505fe31fc6d28db1014f02bc09b8a62814b005403085fb2aee67541f295bd1f12102c102801706c261f48568f6c80ef011c6c983e50001011e00a806104de17ecabb8793000e1f441df81a305fe5ad40238d4900ee37744679a5b0f5e170c78f8233190a017c96480f90402056a03bc04d0029011e00a804d00c217ecabb800718ee12c43468e171c5e11bcc75401580c217ec2f2957704a60054023875700ee029c0528bc718361a3462440a798fe36cc6d280d31b250296abb80610bf6094c0238077044a1d5c2f283f9014e54640528c9a814f0184abb85fb04a6011c03b8015190e03346ee40a5a53e31da023c01500c217ec12985e52aee011c58980a70a664aec0528b6a808f005403085fb04a606c42f29577000e69d432f8bbd181230346008c05069a1bcc2bf92031236301c33986751815005603085fb04a606c413785e52aee001c371801501ee011cd398bbd181241146008c05015e2c3c53188cd11aa19cc9de888f0e7a23fc03399510e162f42023c0610bca17ec12995770dc6005407b826f0fa20fec0d18103020a403c0238d490192304a023c04731d62f0a082c1a31222205c9fc897b30b1040e30489092802177a07bcb13027e1824076864b034a177a076c6091222205c9fc897b1212068200ac0610bf6094cabb801500ef2c4c1588b6c802b55dc03085fb04a61b8c13785e5000e083c00a8c9b190e2f1c63f98fd00ee316c48e870b27ae25ca00ac0610bf6094c3ab86e304de17943e880151b26352460d82b707f21d6c1ae88af1b82205c064da010e1204e425582e90a0d005602380151b4902f603082470b9a059436040738c46187480486bb032601ca00dc0c70035029e13b8b9280db064492780ec806b018400b826f0bf6013401a8278800f53c40978006802b14ccc57804712223044431950a800f01b400a80070dce5b74abb94f10bca52d405380c9020602f43ab80f701a708740578225039e216c9de80d28207360c064c0a7002a001c37396dd2aee53c413780c9017a06c40c381032282572cd2d870c817b53c41378007017a0052081c1b1030e3d440578c173096363a064c34d25d21b9cb6e94b500224a5405e81b1311a26b40a483a70c9902f637396dd04c6065c17f40a7800e55dc63b80072aee31cc00386e72dba55dc63280072aee319c00a81a300da14cccff8095902e25ec48893f90de64b1a036c0072aee52d463586e729e252d413792e9000e5b7400a8d49025e179405780951b4636941a68223240600446ca8e571f5618240368c04812b1b9ca7894b5002a3524097879509a609c404a834d1c2d025637c86f30cde384a023c4d304e20d143778742802b001c37396dd2aee53c413794b5002a2e5c6a48b6716660fec4e78b932d6e0d645c84015a9e200545898047025e2d72036c6e72dba1e54a5a87d101ba1c5c9bd80950a061b1c25b97a904ba4bc4b7a802f09365ecc33c9a050c3e198c67a8ca125a5011e97480072aee53c41378795296a1b9c3e8871b1072006c0b980dd0e2e4dec04a85030d8e082c25b97a904ba4bc4b7a802f093619e4bd986c10c6a681462b866319f24a5467d92d2802b001c37396dd2aee00545b6825716f90056a5a94f1000e55dc37396dd002a09bc023984b16c5011e0ea813f0c124b34488881727f225ec48483c516d65adc69f40158036029412b84070191001e3ca92e9296a1b9c081804703aa01b41f58511002a001c41c801b02e629dc25b987906f60fd40648b60800f001c036c04703aa040ca7885e525d252d41f381b100da029405e8d931a12029c6d29af32b4662ca05ec1d5017a037c3049140817b1bcc29987fa814b07545b38b6d16c604fc064406d808e52d40368b4130962df4c878b9680db4ba41f3804729e21794a5a80a51a92097cc25806d1a25029602381d525d20f9c082804729e2075497483e70362090c2f294b507f202f469286511cbe216c457994b102e02948d58e0d082e251c08fc135122902f602383f9044a066ca7885e50ab23412023d4f1048617943ca92e9296a1b9c05e83e7028e006408f8177008e30446198beb0eae058a023d4b529e2090c08180bd25d20f9c0a387950dce047c00c817717da006437983fb033e2f7c06f8046833f00645eb801907f604ec20b908282ef00646a48c0117b6068c3eb4147a5d202f41f394f104de52d45a08b13028e35245be8b6307f61d745ab8155032d051e081871b29e209bc3ca92e9296a05cc0a3819f2f52140cb3881772cc2279425095ad207105de08194f1296a4ba43ca826f02e6051c0bb8b3e833f040ca7894b525d21e541378173028e2cfca6d817785e21bda0a3c2c501ba140cbd48a3529b6096c17897b3340902f608194f104de4ba4a5a83eb000e2c4c41c840b003605cc14d80dd2fb6658a00dcb7d00ba2cba003d4f10dce52d43ca9a45017a4ba41f5824304de047c00382410c2e04d4009816d030a006a081d4f104de040c0a3817729e21794a5a819f037606f46888d071a4652e4c7541bd8376100462886091a924b8c6d141bb8032061c6178c17181a058c5f3419fa9e24ba41f585e5296a2dac5c98b4116f20fec1b6990f0f162c4c0aa8197173a1e9430081ba832f696c78f868f0cf1) (q (ReplayFast.packedGroup 6 0x31d203fc00718ea022c63b80a518e61bcc03f809f18d2149428f8c67011e1cb430480931776153c63887a305ce31949948937252a5062047c007011e022c63b80a518e631b4d4180bd1775027e0038c75011631dc0529b1f18e5023e003808f18e901fe0528c730126001c63a808b18ee029463986cf00fe31b49c78c69014e31c43d19a5b013e258c94c93d3274218241fa8bbb01ba67049bd8233046201b4281941914d1027e003809f18e901fe003808b18ee16040528c7318ea02fc5dd807f0c1e2a9205fc007017b02a459540a784964e7c2398444814b001c0458c77063a31b405292af18e902960038c750f021e0c6378c6b0d1217340a7408f92ea204c04f408b9656018c045808f1775022eb6d808a811f06740528c4f2a1a31c40478c6d0bba2434a188ad128ca31a2047d381011d0296a2d8062813f500cacb8c66812b17c459540938e36023a045c00718ea31cc367801906ea023cc35840b033217c44448963277a022c63b86f3339e60cc6368c692652037450894eb022204344ef408f98e61ad4627408b800e31d4a32900118d2698c636407d80261714d64407796de031c5c3406d8b8211a4d2b82070b49018e00381c880c3001c0e1404381260cda019d849035e049c36f402bb17206ac0214021806600ac010405ba49a0fe406d404786f6078c1f04045837264cc0df401b87e6001e00d8007008a1794a86845128ca1a4402396eb04da005a02ccb93018e3522022d259000d006e00d96eb000d006e00d84a3000d006e00d80070fa21e3422887ab28ca1a44aa080450bca17ec00b87ff2a725434aa985af15361ab42ed81152a6e293cacc890b0b0659c49fe81d9188630bc61b84d718490116030811a8037006c030804700b20114003948928ca1a4417f85fe8037016400d85eb008a001c00c82470362018c0dd805b0276001c228903c80c7016402388e680b30114003824d108e01640228007049a211c08d40598a2e001a00dc04509e2006a022c0070bf65d6ca5a83c7013e02f200dc01b0bf601843ac401b8036001c6a48da3008a3264abb801900c5011600384d3068e3394b2480c28037006c023806080370064022801b02ce011e1308006808b001c13094f0803717ec05e4015817e665c2a8925a800f0054003878d003617ec2e6975f0af601143138181031a05d451d40458bf6692c0be403586f2399ca69401b806a006c5a8403580360054003824f008a00d400d84010c124b3440b897b354e0f14023881712f62434541801b002a001c5a08059133e2d6a02cc76116724ad40ed404788021824966881712f66a9c0ea80150a422d04c8780ed16d5011601a801b172e612c00a801b02ba2d9a01ac01b002a001c01a804500b209bc1278b13155a0924023806d173a023c13c814f0d82043407c406d802a2d0400392e7121a2a0c1069b571655011e1248015168214cc00396e516ae1e9430092e71216205c4bd940b167e459c0238ba480b300d4022801b002a001c1279a510dd6006c02c857f00ba2cd202cda510dd66d7c00d8015000e2d045d28b9d16721804d444047956a2daa022c01b002a170c78f89150b663c7c48a82ad0b86005c58982330d46017a01acb5500370054003801900366d7c0a2808f063a267c00b814f044219cc01a805901e2011c0ae80df0089011e00a8019000e01b40d1804725ce30d45f08c0725d614845e2406d803262cc48689111506218c4b9855d0399016600a8019000e067402298b3008f2434541897303fd01160ae8d3901ce6b0c0d88c0e806b01146a48d4b00322fbc0ce840118a22a2437c8d0e80371e3400a80070fa2338401a80451a9217ac299801b080218246288a8100b2344200dc5eb002a00645ed813b212a09bc84b801b00f900d600a80070fa21e34670801902c212c42f7826f006a006c30f85af32ca01b403b80470e261804d619a5f1869011e00a8019000e1f443c68ce102c200d4137801b096217bc30f85af00da01dc023808b0a421c82045cc6f261e2f0a03bc401044a18248b785f52a42293ca6a986480db006404580e701e234b470f813b237a180c80e40478032011c38986010c1208a4d61404785ae3f0cc32908c806b004c30b806c8037047cd2d4015806a018413780770c2e696c023809500c201dc30b801b002a09bcabb82ff013e025c0d496dd2b7a3e24108960f303a096483d409580360054abb8095014a056402e81d31659029603080770c2e17ecabb80a507ca56f47c490ad04d1029603080770c2e0054041c26f0105025600d806100ee185c00a826f2aee05c41df8083b4b60bfa03bc01b00c21794abb80170442011c041807707f6068c04a89fd27f24b7c4be88b526c610a43a998af119d01de0419577002a011c0308017019208cc63282ff069a01dc0084083810600540238061002e032417f8221003617ec2f29577014a368c6c780a718f9029663980a51a9d020e00a8061002e0324023822100361794abb800718de020c6eb80a51b5d0326cea82052b7902961fd84f68107011cabb800718de0054030801704660d340008011013e01deb1780830d5d011e00d957703a205c459c401b802a018413785fb0bca55dc003804717522cf45be8b970f0e1134299803502b22ecc00d834d01ba4dec008981d04165b745b682b732161dec47781330aa6) (ReplayFast.packedGroup 6 0x18c5ba929d29ba39745bb86610ce63d8c4c18b5680eb2d3c04b83fb010a018c03b8b5d0d9e060c06b80b3131a25e44ba8b41167e24644098717126a2944d70820d16aa1d242e682c50fe60554374929d1cba099434780750ce627bc50e83450a1a0c0c30f96710cf2105c166409796c251945a94085969e00c40a2803f0f421eb45b082e70df22d6a038c5e92af10146aa985c3005d00fe3d58031863a2d5c0a28b4f00e200c401f810301a6014431486d7168202f41b68789010a519407b87a5012e173430b99652566046a04bc629020600143e69a910ce662a408d40858206041425680a0807f00c4038831d16ae028c01f8b8316ea014454e8b4080a31e4c0528084807f028c038992f00620c745ab81451d3225ac9fb809716821e4c05280850f921f1c5b7861b0ce61a0c02896eb007d029600287c30772174c30d80570e89025e0a28b4f1d32258c9de80a300e264bc18e8b5704fa2cfcc748096810b6a4c03892c90f921f1c30b861b0d2a021426240a38a465194038992f16c201465a7898d00c6459c59f40318062148c30f85d50b52018a018c071063a2d5c0a2805116ea040c0188b6e80a301c418e8b57169e014408284ad01a618a436b80a181422cfc05196eb01ed028e25686ff0c160feccfd897933a6049c8b395ab0a1a19cc3418d0d0221028615e870307ee5bac49085a301ed01c63c7807080a305145a786db00a2025c59f898d2dd62e2a04bc2550e1616ec5c18e9912d62a0c031804130ae56aa028c6db028a09545a7800100c61f7c05e8963254e2cfc3859167008256ac10a82a700a2050a038c25507da01c43449483093e55943e394852a260e52046c7ab14e501ce09385ed165d0196119808d00ca02dc04b8045027e64cc16a8b3f02b201cc29189f301c64924815831b14ca66048e540978462023403280b706f61f54164801d2bb20f840a6876706d61dbc1be811d06a6087c04b89f301b2037401281b9021247fc841838716c22d5c4008b5a812f2b3c1788a64811b02dc04b4065816e025c0c880b7077e07540da9249225e028430c8065247e081c806808d0d8620d442b8747034d02860da912f0bae491a032c1b50c32185c86b912f247e0194921407d8f260d0203dc5ed182d01d607c85ed16f101ce43883651899011600d800080831c2c37291670e8202b201fc95f175d00863ea83e3004100c6ca698e8805f029c360402d821a593a014c019002601f4c4480790af900764408bfa802b173400e8101021a041c087807b29f208cc30b85612cc65d04017801500521eac3d695df04fe016c20b8217022d00a6ba080f30051005600a8029827600a200ec5cd05ee0072014d28f08b25f6c26280e8803b1734a7c806b0ba6185c30d80290b5e062c99396632e8200c409185bf0276052c016807307da0d8c0bf96eb2f9a1f1c022835b03be0d5c3d087ad008204e459f9ac1003a047c3348783325e4e1a016c5cd0c2e598c018861b0ba6062c99381230296158409d8029005a103414e80750f5a01044fb84c516ed00b601692911e122b2a01dd14121d207ac815402d898a2de2014c0d12fe100563e987ab0add00260498015012646bc08380bb005200b449895cb05f6395c0089671007e04ec2a1913f212a029481491a901de0a3c050928901d6002423f848b153e497a004d095251205ec01d9671205200244088f151066665caf882c12f52028a075c381070a04d490340a1812624c472b8011235e572c17d8107017600fc09d91a9051e59c481480ef212a00ec052913f251e00a401680090c36635ca72925f09121b0c41b882102de05e487399d9240d00fe04991af020e02ec01695cb142600fc24f8efd02aa146201fc093235e041c50980bb005a187487c849d0af9005605089e90b0202848d78107017600b449895cb05f6395c00896710012052c09d803f24be42540529029235203bc147810b21ce03ac944801509166cf2075d13f0b0246bc30d859b01d65392085c94f02de213cbe597252502186c94440a181420bdc3108623031e042c71d40a182c202842e697e30c41058e85481f91fa905862de861d0c42043c2ca409381263cb204dc2cf0135057e3e486810f89017e119805e82bb26740eb911e800f001c13d40e5800e039200ec0070039034600380d082b7001c35540a9800e02a20a3c00714fd04fe00383dc8277001c1984139800e0fc209bc0071a8504ce0038d70825f001c5fe4127800e2cea08fc00716bd046e0038b948223001c5d64105800e2e22081c00716f503e60038bb081ef001c5da40f1800e331a076c0071ab9039e0038d8481bf001c62340db800e360206ac0071831034e0038ba6819b001c6b340c9800e17f205fc0f5285502f600383ee814f029c2e1950d11b61eccc4480bd330601e4535951e817b6224ba19982814f170c10482330cc9029689f928f03e640a204fc1890b864e7cac2815f0c3e0a842d64095800e3ec2049c0d5209a072c7a8408b800e01fc045853900c600043ce83f28117001c3f9808b011e02a4547408f8c122c02045c0070fe6022c5ab80a917ea10040478d6f028a6ddca0193590ff1023e2008aa90e925a2a045c08f0de6022c0d6408f800e1e943f987f512ea204ca01808b00ba5a2c2fc80a917dd022e04585f9028a2d72045c1451a9d01fe003807f012a))) (q (ReplayFast.packedGroup 6 0xeec01040a5a2ce0082050c2370041027e4388020811b6a2c01040818b52008202ac055004101ee9c0802080f360fc0104077add6008203ac255004101be9cd802080db1b9401040658e360d8202fc71b252901461aa8020808f148c010403f8e8a0082011c03f167e011c01193b3015100fe023803f167d011e18e80238046011c03f82230041011e5fd80ca8047032c000802d07c613f4078802107ea2cfc1ba87d52d12258c94c936327426a9c3d28cc3197e5b8465e80210d9e1e0c3ed8963253225a42c087d50c0a14cc65d80230c561e8c9d0895307ea0dac028805f0cea08343d785c314fa01bc29f85410356011a02fc78312d214cc3d1862b12a617a4302896b12324fdc46886cf0de62874393865912b603f4144823b04e621ec4418dc511d2232cbc0887f354212c451484d5366e3b22028c3f50caa008416980cb0f262fec122807f097a6cda011ccbb0b02330c116939f2b0a027c0f382750462008a016d45b00be5194016802100ca13045e58f57005a2cfc3bb880f00a2336a032c02d01e1017e016945b02b60232016c30b004226f41a58011005a08e4b27404f8ee6013a01fc115015100be2f69593102e13ba010c05f018600fc6b280db00da01940178b5d0116006401080a880db00bc6c140659a8201940368027018501b601f802f1c2e01b406d837100e901960178081018500be061806d007e51942608de7005e0192036c0771626036c03b803f185e17c49558c49005e30dcd31890d102e4fdc4b68e992ace30fc339867f00d901de03b9553098201ec03b84c10fe600fc06d8b9300f2368cc28899680ef00fc06d807717264aac70b407781b6009c05480771765009e157802680f700bc0504079807e30bc67296491c2d01b64af8c4280cb0284aa9405f83aa030a01fc0c301b6151401f805f01521a9202fd553081e01e201fcb5d01b6006401f998f12de20643c985c30f5e1b043e4822100be0ed40e38209084e194c1fd8d40807f1e4c2e187af00ca1b043e28051007e1f24702823300be057c555801f0cf901962e187af0f26014c119815f00da1a2a014c5c30f5e00a202dc147172d014e2e186c0808b10d4c04403d82a60b0c567402ba49240ac0fb90e8802b029caa9400f800200ac0c985c30ba6014c00a83e3026a003c1198ae7007a0194b358116807b00ac00a83e3026a174c00785c3007a19e40aa85cd049e4fac1da822108163ccc59f400f805600541f18193001d00562e180150f8200f430b811300620ee403d804500f2016c3424045808a19e203dd7b10a3201162e080a8807b000401e9553008a01ec018840f2f9901ee015819300620f8c1de4045aaa6029c3e9802b0326004c08a879307264c140f2823f33cd00ae0158131073a0002015c5c30c361f0c2e987bb0056005430b819300f201ec05280450772201c05c855f098a2d42052c0530e8a004c06883b9289e02e41e78a450e1a4ab203dc0790c361f0c2e980530e8a26f426080c280f300c417f8563082d00ae015803d821a0aa4035402b8c3600ac03d8744805701e418580150c360294015919d21060044147803d247e03f476d83b50f821eec3e187ed1d7a492c86b8491009605bc0ca95eb0c660d441c18738814b01e4aa980150c2e186c0c980a900266224be68ac500c602e410d83750f761f0c2e68a4502d21c3451b9b1480f3554c00a86170c36064cd9180790152004cc4497cd01721f0c0528a45018501e6d91861700560044923814502ad00aeaa981b4804f16f4360400d80562c4c12a80790dca03240699a7712c64a6401380af17e213fc3848523001a4f34ccc80bb0989009e069807900560c7405880272dd630ea058d6eb1865009e01380b1306a5bac62040d396260c746a5837f2dd6306a058d4fd111a16bc00240af863a02c203cc02b028a0c7403f8b132806258c9de80d7015e01e2015c02b01a501e60648fa930ca01e206bcd4b06fe698c60d80d5a8ca2fc2069cbff063a2c4c1bf8bf481634c7c5fa40ab8e7601ec34a86930d1209542e681c52ff204348c097f1046e5dec3e7407b8f860012001c02f00f61e4401780d30d9e1bd426c85bd0b02151406a891f183602c42f6826f162649f4b42896b11a22464a47992334761c943948443015619cc1a2829720fe000caa590e081ab034c26c9b1f0bca02c62de95292a9602c2069c0bd17e200bc06a80070a1e034a03dc0df00f61f7462440bda8ce16f429c87af233e02f4d2d8b13158a04d400090ef0479034e2de919f250602f6137816a812b212c038c071012a02f460e409580e217a43ee8bf080e302545fc8bf30f4618ac3f987830a6601c44b4896312a64a641b593a133360fd49268bcb059e0f840cc9aa117dd02569f99585036e19cc04a850d20b625ac541891908da28746178c3f12e6305a05ed2ab162502de0f086a0815b040433240a38402017a050c1150061025e873928f03de44fa017d5530b7a00ba042c3cf000100ae2e68150804300ac3d78020810302a401840799152002202cc601035900fe04080790b921aba018c11f00622d8401f955307ea1eac0308793169e2d744de87c9076a05040f84031806201645a080b316b900c603a86ff169e00c40a28d9a80b301d402c8077a7222de202cc07509b2035c4ba881314a2016406b8975102624d403a84d9018e) (q (ReplayFast.packedGroup 6 0x8c01980028047064c0ea801500165f34c44966b0a32008a017c26f006200bc30d810f26261a6c4118035006200bc00180150d36002c0e3826f027624cc32490e7079e07ec9234023804624ca01ac02f00626714005402f8d8200c41378015001600b41288035005e5bca01ac003006a00ae015812c806b002c0019671154652a49ff402f806200543ea800b010a00ba018c0310d8200ce2e180d0806300643c9861b02be1ebc068402f80061b0403e80b6805746140f481fb006900a608f8029018600cc02c8031005600cc57c80031a96100401793650ea66af2018c029007201fc01d8031005600cc6a59391170100ee0238aad010100c60148031007201fc1338b410f0a030c957803280730b5c015803316ae022c5368b54806700a403b8b60805702bc014c11f006200b45b080290001008e1e7801f80563ef480681f921ad001e003801f00ea008200fc007003e030c057807f0dba012400187df12c625b494c8861004608940058199252e354cc368d4a804701240018b6130da2d5a010c06d058a010402880a5014e010c02a8020803f000c024801e800f01240018007003f039c30480030092039c2008001003e002a003c001000e008c014c03100ba02cc5a083e300fd001e0248b610002001c38b803900a600a42e187af00160944be698890cca1e4c03494a9019e00ca01cc04916c217c4b428963277a000c4078d72800f012400180070d9e00e45b08d5f1522080a01cc0070046031c5a840238f96000a00fd4a92491001e024800301ce001c08f80ed08026a9c0d9819d096a25d409b800b24923c341c6938907aa04cc033884b019900560d8800a8023013c54a400b8096000c00581ef0046005401c9671003e39e408082350182272430b8063015a004201cc0030096002c0f781f300be3f1a00ac0232f9a6224001804b0016005401c80b5156e2ae201cc0150072002c02580232f9a622400181ef03e60044048861d156e3f1a00ac015001500e6025800b00ee02bc008c003033a2a12005c02300160614aa598892f9a02e47ae802300b6002c0c2988b00c6004401c803b015e572201dc34d2b92547c094812b00fe62e45a087af109629f412780b3023d00e601880230016552cc4481852f9a02e47ae400b8016000c02590e903da4922005c00b0076000a005c0232ce239e47ae80232f9a049401e804b0046016cb388101046a0304044803900ae2b1473c90312f9a04942d780030c3a4824008909721d2025c021829501ea152c470800b0b626c84930804524ed00f602580232ce2040411a80c10112015c5628e79206229042d7826f00221f3484b90e90232482414a80f5007216bc9419097091e3a3405f81950a8a0b5c01e405780465f34c44805b00064a2c30d800f00d6170c02b810100c21edc3de8ce700750186564807880974504025800302c6017e01197cd3112016c55b95c9064e170ca3380c90c39012e01197cd2ce2040400f8e79158a08d40b68193002a09bc0018061024a012a024c05f0ac500560118e792ce20054024809300c500560118101046a064c30e8e79003e59c400a85a509f2024c070404980062a140328048809744ec00890a91ea2444c89b904d0b12012c79b8295010d01962f880e480c7017c0184061a29244ba02dd30d0faa1f4c001805b1dae3a54200875680b7008c001805b03ea07cc0f78e7b003e394a02dc02300063a3c0fd81fd1cee007c72640238006008c3ea87d3082e274a011c6c10006008c18c81d88047008caa5805a8047008c2e1806104de1882030da5b0047008c02dc0ff0005008e01195370c3d008e02d80612ce2000c137900b12e24b3c5a0806500c6010c356806f07be01ccb67801b05fa0be4038802319a6108c0ee407380861ab41378971000627b400d807184de4e0c09d85cd0af210e4453406f80c2402c0328063000667841e5815c80c756ec031405b80de18840379671259e00c4c5c80030b9a54dc4f680c300e6017c02e805a80df000c07f807d002d019635e86c701360b3c04e850080c7426410c800280bf1eac016806e806b2c6479e40138326004a011cd1920d50036001800d006a1054011806500220d2403f40358006102c031400d805a018a001c0d3006a00b45ff812f001a000c038805f00f66b8202fc12f0f0a1e0c5ef4003800600d4006812f17ae1e14b638cb3011d000e02f812f0d9e1d243d287a335c225ac48c9a1b0a1a2fd45fc81b700062fc202fc0350ce60254058805e812b1f5409780710b861ebc04a919f0f2203ec4ca40b1825e58fc03dc963253267345fa405f97ae00360068035818a2fb2006c001025e00341f1807f00be02c403f834d002200d40e2405f962601ec00083e300fe0d34058801100be02f41af96fd235d02f693d961f082501ee06a85e5018a04bc06b807b18221f7405e8bf080f701ec00a822681ab2c4c2f280c5025e035c6038059182234d436d8eef01a9035e097857500020f8c03f800d01630d340588010817b04bc05e8070818b2c4c1df812f17de69dc4b193bd25be0dc40628bff07ea08ac40240d3801a04ba010da0b004100b638d802c80071c6c00140ab81560082006c00d0041032e14180208083010401040358e3600d2061c145004101360268020800b001401040bb829e0082058c71b311902be18e8020814f) (ReplayFast.packedGroup 4 0xa4000800300ee0032001c00b00120214002810d00060044004800b0faa000402680c331165f34c4499c50326460405d80a1015662640648036800b0014001801100160024000803f000e0234007837517f608bc1d7400f80120004ce28003011a001cbe6809f000a002c009892f07b2006c036830330f609aa001c009038e0004137804722c6000402680c31eea000a002c00f00020012008c0090242062c0a4800b34960dd43ea884b01a200240c581c7000659ac00f400d801a0004065400d80020134004800d02425704006954b000600040618edc801b0024000800b0faa013406180af00064c84006866713026194010841a801b0024000804d015e4c8400196710055002e0048007036100260058007809a000600080072a963b8401397028003001c0178001001a0044068800300164e14c2483cf02420024012401185020e7c458400d802a0bfc55680108013026400f4007800e005417f800d046600242ca80c8801b002400380830029001e003800d0006002c1288017079e04f41d44017801a002c1288003000e02da006c009000e00cc00b4007805a001c0ea8019003a02a400680230f5e194a011c02d000e028c05440078016008c0038a3e8047002c0e380030002548400f4009805e188c01181c70011008e01786230c3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38605 : (runProg 6 (evenMask 217) (s38605,get4 s38605 0) p38605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h32 h45 h64 h78 h91 h96 h102 h109 h111 h112 h124 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s38605 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3259 u128 128),(R Z6997 u30 30),(R u1 Z4 1)⟩,⟨Z732,Z4170,Z7708,Z732⟩,⟨(R u32 Z1563 32),(R Z4967 u102 102),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u45 Z2413 45),Z5746,(R u45 Z2413 45),(R u45 Z2413 45)⟩⟩,⟨⟨(R u68 Z172 68),Z3505,(R Z7142 u111 111),(R u68 Z172 68)⟩,⟨(R Z968 u91 91),Z4381,(R (R Z7839 u64 64) u128 128),(R Z968 u91 91)⟩,⟨(R u4 Z1822 4),(R Z5127 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2696,Z6218,Z2696,Z2696⟩⟩,⟨⟨(R u68 Z365 68),Z3729,Z7334,(R u68 Z365 68)⟩,⟨Z1124,Z4708,Z1124,Z1124⟩,⟨(R Z2024 u111 111),(R (R Z5323 u27 27) u91 91),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2821 53),(R (R Z6688 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z3976 u78 78),(R Z7476 u111 111),(R u4 Z566 4)⟩,⟨Z1288,(R Z4850 u78 78),Z1288,Z1288⟩,⟨Z2189,(R (R Z5504 u27 27) u91 91),Z2189,Z2189⟩,⟨(R u57 Z2951 57),(R (R Z6838 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3353,(R (R Z7026 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z758,Z4238,(R (R (R Z7753 u30 30) u64 64) u128 128),Z758⟩,⟨(R u32 Z1614 32),Z5006,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z5807,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩⟩,⟨⟨(R u65 Z219 65),Z3582,Z7180,(R u65 Z219 65)⟩,⟨(R u68 Z1006 68),(R Z4490 u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1860 68),Z5163,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),(R Z6338 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3778,(R Z7360 u30 30),(R u65 Z418 65)⟩,⟨Z1154,(R Z4746 u78 78),Z1154,Z1154⟩,⟨Z2062,Z5376,Z2062,Z2062⟩,⟨Z2871,(R Z6728 u111 111),Z2871,Z2871⟩⟩,⟨⟨(R u45 Z608 45),(R Z4010 u78 78),(R (R Z7545 u64 64) u128 128),(R u45 Z608 45)⟩,⟨Z1328,(R Z4875 u78 78),Z1328,Z1328⟩,⟨Z2235,Z5545,Z2235,Z2235⟩,⟨Z2999,(R Z6871 u111 111),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3415,(R Z7058 u30 30),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z845 65),Z4306,(R Z7788 u111 111),(R u65 Z845 65)⟩,⟨Z1706,Z5046,Z1706,Z1706⟩,⟨Z2583,Z6014,Z2583,Z2583⟩⟩,⟨⟨Z281,Z3637,(R (R Z7226 u64 64) u128 128),Z281⟩,⟨(R u53 Z1041 53),Z4550,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1931,(R (R Z5216 u27 27) u91 91),Z1931,Z1931⟩,⟨(R u117 Z2748 117),(R Z6481 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z464,Z3826,(R (R (R Z7396 u64 64) u111 111) u128 128),Z464⟩,⟨Z1180,(R (R (R Z4784 u27 27) u78 78) u91 91),Z1180,Z1180⟩,⟨(R u121 Z2125 121),(R (R Z5427 u27 27) u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2908,Z6764,Z2908,Z2908⟩⟩,⟨⟨Z659,(R (R Z4062 u27 27) u91 91),(R Z7615 u111 111),Z659⟩,⟨(R (R Z1469 u30 30) u61 61),Z4910,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u112 Z2273 112),(R Z5662 u102 102),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u124 Z3094 124),Z6910,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3456,Z7087,(R u4 Z156 4)⟩,⟨Z903,(R (R Z4349 u27 27) u91 91),(R (R (R Z7816 u64 64) u111 111) u128 128),Z903⟩,⟨Z1782,Z5083,Z1782,Z1782⟩,⟨Z2646,Z6106,Z2646,Z2646⟩⟩,⟨⟨Z329,Z3690,(R (R Z7282 u64 64) u128 128),Z329⟩,⟨(R Z1097 u30 30),Z4602,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1985,Z5266,Z1985,Z1985⟩,⟨(R u117 Z2780 117),(R Z6618 u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z532,Z3868,(R Z7444 u30 30),Z532⟩,⟨(R Z1230 u96 96),(R (R (R Z4812 u27 27) u78 78) u91 91),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2166,(R (R Z5464 u27 27) u91 91),Z2166,Z2166⟩,⟨(R u121 Z2931 121),(R Z6796 u30 30),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z711,Z4120,Z7663,Z711⟩,⟨Z1499,Z4943,Z1499,Z1499⟩,⟨(R (R u45 Z2320 45) u61 61),Z5708,(R (R u45 Z2320 45) u61 61),(R (R u45 Z2320 45) u61 61)⟩,⟨(R (R Z3183 u30 30) u61 61),(R (R Z6945 u64 64) u128 128),(R (R Z3183 u30 30) u61 61),(R (R Z3183 u30 30) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3317,Z7005,(R u1 Z9 1)⟩,⟨Z737,Z4187,(R (R (R Z7731 u64 64) u111 111) u128 128),Z737⟩,⟨Z1573,Z4973,Z1573,Z1573⟩,⟨(R u45 Z2417 45),Z5755,(R u45 Z2417 45),(R u45 Z2417 45)⟩⟩,⟨⟨(R u1 Z180 1),Z3530,(R (R Z7151 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u4 Z976 4),Z4402,(R (R Z7845 u64 64) u128 128),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),Z5138,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2703 124),Z6234,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u68 Z372 68),Z3735,Z7339,(R u68 Z372 68)⟩,⟨Z1128,Z4730,Z1128,Z1128⟩,⟨(R Z2028 u111 111),Z5339,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2835 117),(R (R Z6700 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z3985 u78 78),(R (R (R Z7487 u64 64) u111 111) u128 128),(R u68 Z581 68)⟩,⟨Z1308,(R Z4857 u78 78),Z1308,Z1308⟩,⟨Z2196,(R Z5522 u102 102),Z2196,Z2196⟩,⟨(R u57 Z2955 57),(R Z6844 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3373,(R (R Z7033 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u32 Z766 32),(R (R Z4254 u27 27) u91 91),(R (R Z7760 u30 30) u111 111),(R u32 Z766 32)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5011,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5813,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z242,Z3591,(R (R Z7187 u64 64) u128 128),Z242⟩,⟨(R u68 Z1013 68),(R Z4506 u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1865,Z5188,Z1865,Z1865⟩,⟨(R u53 Z2735 53),Z6350,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3787,Z7364,(R u65 Z427 65)⟩,⟨Z1161,(R Z4751 u78 78),Z1161,Z1161⟩,⟨(R u112 Z2073 112),Z5386,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2883 u64 64),Z6739,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z637,(R Z4026 u78 78),(R (R Z7563 u64 64) u128 128),Z637⟩,⟨Z1335,(R Z4893 u78 78),Z1335,Z1335⟩,⟨Z2239,Z5555,Z2239,Z2239⟩,⟨(R (R Z3024 u27 27) u60 60),(R (R Z6880 u64 64) u128 128),(R (R Z3024 u27 27) u60 60),(R (R Z3024 u27 27) u60 60)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3422,Z7064,(R u4 (R u1 Z89 1) 4)⟩,⟨Z869,(R (R Z4314 u27 27) u91 91),(R (R (R Z7795 u64 64) u111 111) u128 128),Z869⟩,⟨Z1724,Z5053,Z1724,Z1724⟩,⟨Z2605,Z6034,Z2605,Z2605⟩⟩,⟨⟨Z302,Z3647,(R Z7250 u30 30),Z302⟩,⟨(R u117 Z1058 117),Z4554,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1939,(R (R Z5221 u27 27) u91 91),Z1939,Z1939⟩,⟨(R u117 Z2752 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z488 u78 78),Z3830,(R (R Z7410 u64 64) u128 128),(R Z488 u78 78)⟩,⟨Z1186,(R Z4794 u78 78),Z1186,Z1186⟩,⟨Z2147,(R (R (R Z5444 u27 27) u91 91) u102 102),Z2147,Z2147⟩,⟨(R u57 Z2914 57),Z6773,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z667,Z4081,(R (R Z7629 u64 64) u128 128),Z667⟩,⟨(R Z1473 u61 61),Z4921,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u124 Z2278 124),(R Z5670 u102 102),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6917,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3470,Z7112,(R u68 Z160 68)⟩,⟨Z913,(R (R Z4354 u27 27) u91 91),(R Z7820 u111 111),Z913⟩,⟨Z1796,(R (R Z5091 u27 27) u91 91),Z1796,Z1796⟩,⟨Z2659,Z6142,Z2659,Z2659⟩⟩,⟨⟨Z334,Z3696,(R (R (R Z7291 u64 64) u111 111) u128 128),Z334⟩,⟨(R Z1102 u30 30),Z4619,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1998,Z5280,Z1998,Z1998⟩,⟨(R u117 Z2786 117),Z6634,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z544 u91 91),Z3876,(R (R Z7450 u30 30) u111 111),(R Z544 u91 91)⟩,⟨(R Z1234 u96 96),(R Z4817 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2173,(R (R Z5472 u27 27) u91 91),Z2173,Z2173⟩,⟨(R u121 Z2935 121),(R Z6808 u30 30),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z715,Z4126,(R (R Z7672 u64 64) u128 128),Z715⟩,⟨Z1544,Z4950,Z1544,Z1544⟩,⟨(R u45 Z2354 45),Z5715,(R u45 Z2354 45),(R u45 Z2354 45)⟩,⟨(R Z3205 u128 128),Z6965,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3327,Z7010,(R u1 Z14 1)⟩,⟨Z745,(R (R Z4196 u27 27) u91 91),(R (R (R Z7740 u30 30) u64 64) u128 128),Z745⟩,⟨Z1599,Z4978,Z1599,Z1599⟩,⟨Z2421,Z5778,Z2421,Z2421⟩⟩,⟨⟨(R u65 Z202 65),Z3536,(R (R Z7166 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u4 Z984 4),Z4414,(R (R Z7851 u64 64) u128 128),(R u4 Z984 4)⟩,⟨(R u4 Z1837 4),Z5146,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u124 Z2707 124),Z6278,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u68 Z379 68),Z3741,(R Z7350 u111 111),(R u68 Z379 68)⟩,⟨Z1134,(R Z4735 u78 78),Z1134,Z1134⟩,⟨Z2034,(R Z5359 u102 102),Z2034,Z2034⟩,⟨(R u117 Z2845 117),(R (R Z6712 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z3991 u27 27) u78 78) u91 91),Z7508,(R u68 Z589 68)⟩,⟨(R Z1314 u30 30),(R Z4863 u78 78),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2212,(R Z5530 u102 102),Z2212,Z2212⟩,⟨(R u124 (R u121 Z2975 121) 124),Z6852,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3380,Z7042,(R u65 Z32 65)⟩,⟨(R u112 Z791 112),(R Z4266 u102 102),(R (R Z7766 u30 30) u111 111),(R u112 Z791 112)⟩,⟨(R u1 Z1663 1),Z5019,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5862,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z249,Z3596,Z7193,Z249⟩,⟨Z1023,Z4517,Z1023,Z1023⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z5196 u102 102),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u117 Z2739 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z436,Z3797,Z7370,Z436⟩,⟨Z1165,(R Z4757 u78 78),Z1165,Z1165⟩,⟨(R u57 Z2086 57),Z5414,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2892,Z6744,Z2892,Z2892⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4034 u78 78),Z7576,(R (R Z648 u78 78) u109 109)⟩,⟨Z1339,(R Z4899 u78 78),Z1339,Z1339⟩,⟨Z2244,Z5576,Z2244,Z2244⟩,⟨(R u121 Z3036 121),Z6889,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3428,Z7071,(R u68 (R u65 Z115 65) 68)⟩,⟨Z885,(R (R Z4326 u27 27) u91 91),Z7801,Z885⟩,⟨Z1736,(R Z5061 u102 102),Z1736,Z1736⟩,⟨Z2610,Z6054,Z2610,Z2610⟩⟩,⟨⟨Z315,Z3675,(R (R (R Z7256 u30 30) u64 64) u128 128),Z315⟩,⟨(R u117 Z1065 117),Z4573,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1946,Z5234,Z1946,Z1946⟩,⟨(R u53 Z2756 53),(R (R (R Z6566 u30 30) u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z493,Z3835,(R Z7424 u30 30),Z493⟩,⟨Z1205,(R (R (R (R Z4801 u27 27) u78 78) u91 91) u102 102),Z1205,Z1205⟩,⟨Z2154,(R (R (R Z5452 u27 27) u91 91) u102 102),Z2154,Z2154⟩,⟨(R u57 Z2920 57),(R (R Z6778 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z677 u30 30),Z4102,(R (R Z7642 u64 64) u128 128),(R Z677 u30 30)⟩,⟨Z1479,Z4926,Z1479,Z1479⟩,⟨(R u124 Z2284 124),(R Z5678 u102 102),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6928,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3488,(R (R Z7127 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z924,(R (R Z4362 u27 27) u91 91),(R (R Z7826 u64 64) u128 128),Z924⟩,⟨Z1805,(R (R Z5097 u27 27) u91 91),Z1805,Z1805⟩,⟨Z2665,(R (R Z6166 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u4 Z341 4),Z3713,Z7298,(R u4 Z341 4)⟩,⟨Z1113,Z4677,Z1113,Z1113⟩,⟨Z2003,Z5302,Z2003,Z2003⟩,⟨(R u53 Z2807 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3880,(R (R Z7460 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R u57 Z1253 57),(R (R Z4839 u78 78) u102 102),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2180,(R (R Z5479 u27 27) u91 91),Z2180,Z2180⟩,⟨(R u121 Z2939 121),Z6821,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z719,(R Z4141 u102 102),(R (R Z7681 u64 64) u128 128),Z719⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z4955 u27 27) u91 91),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u45 Z2358 45),Z5721,(R u45 Z2358 45),(R u45 Z2358 45)⟩,⟨Z3209,Z6975,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,Z7018,(R u65 Z20 65)⟩,⟨(R Z754 u111 111),Z4213,(R (R (R Z7747 u30 30) u64 64) u128 128),(R Z754 u111 111)⟩,⟨(R Z1603 u96 96),(R Z5000 u102 102),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u112 Z2495 112),Z5788,(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨(R u65 Z212 65),Z3563,(R (R Z7172 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u4 Z990 4),(R Z4473 u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1853 68),Z5153,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2721 53),(R (R Z6292 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3757,(R Z7356 u30 30),(R u1 Z392 1)⟩,⟨Z1143,(R Z4740 u78 78),Z1143,Z1143⟩,⟨Z2053,Z5367,Z2053,Z2053⟩,⟨Z2857,Z6722,Z2857,Z2857⟩⟩,⟨⟨Z599,(R (R Z4004 u78 78) u102 102),(R (R (R Z7530 u30 30) u64 64) u128 128),Z599⟩,⟨Z1319,(R Z4870 u78 78),Z1319,Z1319⟩,⟨Z2223,Z5538,Z2223,Z2223⟩,⟨(R u121 Z2979 121),(R Z6860 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3386,Z7049,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u1 Z817 1),Z4291,(R (R Z7775 u64 64) u128 128),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),Z5027,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2573,Z5970,Z2573,Z2573⟩⟩,⟨⟨(R Z275 u78 78),Z3619,(R Z7199 u111 111),(R Z275 u78 78)⟩,⟨(R u53 Z1033 53),Z4538,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1913 117),(R (R (R Z5210 u27 27) u91 91) u102 102),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2743 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z452,Z3806,(R Z7389 u111 111),Z452⟩,⟨Z1176,(R Z4764 u78 78),Z1176,Z1176⟩,⟨(R u121 Z2112 121),(R (R Z5421 u27 27) u91 91),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2901,Z6752,Z2901,Z2901⟩⟩,⟨⟨Z653,Z4050,(R (R Z7594 u30 30) u111 111),Z653⟩,⟨(R u124 Z1435 124),Z4905,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z5654 u102 102),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R u124 Z3087 124),(R (R Z6900 u64 64) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3446,Z7077,(R u4 Z145 4)⟩,⟨Z895,(R (R Z4334 u27 27) u91 91),(R (R Z7807 u64 64) u128 128),Z895⟩,⟨Z1762,Z5071,Z1762,Z1762⟩,⟨Z2634,Z6086,Z2634,Z2634⟩⟩,⟨⟨Z322,Z3683,(R (R Z7271 u64 64) u128 128),Z322⟩,⟨Z1079,Z4585,Z1079,Z1079⟩,⟨Z1977,Z5258,Z1977,Z1977⟩,⟨(R u53 Z2760 53),(R (R Z6598 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z517 u27 27),Z3854,(R Z7431 u111 111),(R Z517 u27 27)⟩,⟨Z1218,(R (R (R Z4807 u27 27) u78 78) u91 91),Z1218,Z1218⟩,⟨Z2160,(R (R Z5458 u27 27) u91 91),Z2160,Z2160⟩,⟨(R u57 Z2927 57),Z6787,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z707,Z4108,Z7656,Z707⟩,⟨Z1495,Z4938,Z1495,Z1495⟩,⟨(R u45 Z2310 45),(R Z5697 u102 102),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3179 u61 61) u64 64),Z6937,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3495,(R Z7133 u30 30),(R u68 Z168 68)⟩,⟨Z956,(R (R Z4367 u27 27) u91 91),(R (R Z7832 u64 64) u128 128),Z956⟩,⟨Z1815,(R Z5103 u102 102),Z1815,Z1815⟩,⟨(R Z2690 u60 60),Z6174,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u4 Z351 4),Z3722,(R Z7304 u111 111),(R u4 Z351 4)⟩,⟨Z1117,Z4692,Z1117,Z1117⟩,⟨Z2010,Z5308,Z2010,Z2010⟩,⟨(R u53 Z2817 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3884,(R (R Z7467 u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R u121 Z1271 121),(R (R Z4845 u78 78) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2184,(R (R Z5497 u27 27) u91 91),Z2184,Z2184⟩,⟨(R u121 Z2943 121),(R Z6826 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z723,Z4150,(R (R Z7687 u64 64) u128 128),Z723⟩,⟨(R u32 Z1556 32),(R (R Z4961 u27 27) u91 91),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2368,Z5739,Z2368,Z2368⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6981 u64 64) u128 128),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3260 u111 111) u128 128),(R (R Z6998 u30 30) u111 111),(R u1 Z5 1)⟩,⟨Z733,Z4174,(R (R Z7722 u64 64) u128 128),Z733⟩,⟨Z1567,Z4968,Z1567,Z1567⟩,⟨(R u45 Z2414 45),Z5748,(R u45 Z2414 45),(R u45 Z2414 45)⟩⟩,⟨⟨(R u68 Z173 68),Z3506,(R (R Z7144 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R Z969 u91 91),Z4382,(R (R (R Z7841 u64 64) u111 111) u128 128),(R Z969 u91 91)⟩,⟨(R u4 Z1825 4),(R Z5128 u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2697 124),(R Z6222 u111 111),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u68 Z366 68),Z3730,Z7335,(R u68 Z366 68)⟩,⟨Z1125,Z4714,Z1125,Z1125⟩,⟨(R Z2025 u111 111),(R (R Z5325 u27 27) u91 91),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2822 53),(R Z6689 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z574 68),(R Z3978 u78 78),(R (R Z7478 u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1296,(R Z4853 u78 78),Z1296,Z1296⟩,⟨Z2190,(R (R Z5505 u27 27) u91 91),Z2190,Z2190⟩,⟨(R u57 Z2952 57),(R Z6839 u30 30),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3355,(R Z7028 u111 111),(R u65 Z25 65)⟩,⟨Z760,Z4246,(R (R Z7756 u30 30) u111 111),Z760⟩,⟨(R u32 Z1623 32),Z5007,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R u112 (R Z2504 u111 111) 112) u128 128),Z5809,(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128)⟩⟩,⟨⟨Z225,Z3585,Z7181,Z225⟩,⟨(R u68 Z1008 68),(R Z4494 u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1862 68),Z5164,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2728 53),(R Z6340 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3780,(R (R (R Z7361 u30 30) u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1157,(R Z4747 u78 78),Z1157,Z1157⟩,⟨(R u112 Z2064 112),Z5378,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2878,Z6734,Z2878,Z2878⟩⟩,⟨⟨(R u45 Z609 45),(R Z4011 u78 78),Z7546,(R u45 Z609 45)⟩,⟨Z1329,(R Z4889 u78 78),Z1329,Z1329⟩,⟨(R Z2236 u111 111),Z5547,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3010 57),(R (R Z6873 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3417,Z7059,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u65 Z851 65),Z4309,(R (R Z7790 u64 64) u128 128),(R u65 Z851 65)⟩,⟨Z1712,Z5047,Z1712,Z1712⟩,⟨Z2585,(R Z6018 u111 111),Z2585,Z2585⟩⟩,⟨⟨Z290,Z3641,Z7234,Z290⟩,⟨(R u53 Z1043 53),Z4551,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1933,(R (R Z5217 u27 27) u91 91),Z1933,Z1933⟩,⟨(R u117 Z2749 117),(R (R Z6489 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z466,Z3827,(R (R Z7397 u64 64) u128 128),Z466⟩,⟨Z1181,(R (R Z4787 u78 78) u102 102),Z1181,Z1181⟩,⟨(R Z2131 u109 109),(R (R Z5429 u27 27) u91 91),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R Z2909 u128 128),Z6767,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z661,(R (R Z4064 u27 27) u91 91),(R (R Z7617 u64 64) u128 128),Z661⟩,⟨(R (R Z1470 u30 30) u61 61),Z4911,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u124 (R u112 Z2274 112) 124),(R Z5663 u102 102),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R u124 Z3098 124),Z6913,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3458,(R (R Z7094 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z905,(R (R Z4350 u27 27) u91 91),(R (R Z7817 u64 64) u128 128),Z905⟩,⟨Z1787,Z5087,Z1787,Z1787⟩,⟨Z2647,Z6110,Z2647,Z2647⟩⟩,⟨⟨Z330,Z3691,(R (R Z7286 u64 64) u128 128),Z330⟩,⟨(R Z1098 u30 30),Z4606,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1986,Z5267,Z1986,Z1986⟩,⟨(R u117 Z2781 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z540 u91 91),Z3873,(R Z7445 u30 30),(R Z540 u91 91)⟩,⟨Z1231,(R (R Z4814 u78 78) u102 102),Z1231,Z1231⟩,⟨Z2167,(R (R Z5467 u27 27) u91 91),Z2167,Z2167⟩,⟨(R u121 Z2932 121),Z6800,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z712,Z4122,(R (R Z7666 u64 64) u128 128),Z712⟩,⟨Z1531,Z4946,Z1531,Z1531⟩,⟨(R (R u45 Z2321 45) u61 61),Z5711,(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,⟨(R (R Z3184 u30 30) u64 64),Z6953,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3321,(R Z7006 u111 111),(R u1 Z11 1)⟩,⟨Z739,Z4188,(R Z7733 u30 30),Z739⟩,⟨Z1593,Z4974,Z1593,Z1593⟩,⟨Z2418,Z5757,Z2418,Z2418⟩⟩,⟨⟨(R u1 Z181 1),Z3531,(R Z7155 u111 111),(R u1 Z181 1)⟩,⟨(R u4 Z978 4),Z4404,(R (R (R Z7847 u64 64) u111 111) u128 128),(R u4 Z978 4)⟩,⟨(R u4 Z1833 4),Z5139,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2704,Z6236,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z373 68),Z3737,(R Z7340 u111 111),(R u68 Z373 68)⟩,⟨Z1129,Z4732,Z1129,Z1129⟩,⟨(R Z2029 u111 111),(R Z5352 u102 102),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2836 117),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z3986 u78 78),(R (R Z7488 u64 64) u128 128),(R u68 Z583 68)⟩,⟨(R Z1310 u30 30),(R Z4858 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2198,(R Z5523 u102 102),Z2198,Z2198⟩,⟨(R u57 Z2956 57),(R (R Z6845 u30 30) u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3375,(R (R (R Z7035 u64 64) u111 111) u128 128),(R u65 Z29 65)⟩,⟨(R u32 Z770 32),Z4257,(R (R (R Z7762 u30 30) u64 64) u128 128),(R u32 Z770 32)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5012,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5816,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z243,Z3593,Z7190,Z243⟩,⟨(R u68 Z1015 68),(R Z4508 u102 102),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1871,Z5189,Z1871,Z1871⟩,⟨(R (R u53 Z2736 53) u61 61),Z6370,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z3789,Z7365,(R u65 Z428 65)⟩,⟨Z1162,(R (R (R Z4753 u27 27) u78 78) u91 91),Z1162,Z1162⟩,⟨(R u112 Z2076 112),Z5389,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2884 u64 64),Z6740,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z639,(R Z4030 u78 78),(R (R (R Z7565 u64 64) u111 111) u128 128),Z639⟩,⟨Z1336,(R Z4894 u78 78),Z1336,Z1336⟩,⟨(R Z2240 u111 111),Z5557,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3424,(R Z7065 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨Z873,(R (R Z4316 u27 27) u91 91),(R (R Z7796 u64 64) u128 128),Z873⟩,⟨Z1726,Z5056,Z1726,Z1726⟩,⟨Z2607,Z6038,Z2607,Z2607⟩⟩,⟨⟨Z303,Z3651,(R Z7252 u30 30),Z303⟩,⟨(R u117 Z1059 117),Z4556,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1940,(R Z5223 u102 102),Z1940,Z1940⟩,⟨Z2753,(R (R Z6532 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨Z490,Z3831,Z7411,Z490⟩,⟨(R u32 Z1191 32),(R Z4795 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2149,(R (R (R Z5445 u27 27) u91 91) u102 102),Z2149,Z2149⟩,⟨(R u57 Z2916 57),Z6774,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z670,Z4084,(R (R (R Z7631 u64 64) u111 111) u128 128),Z670⟩,⟨Z1474,(R (R Z4922 u27 27) u91 91),Z1474,Z1474⟩,⟨(R u112 Z2279 112),(R Z5671 u102 102),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u124 Z3102 124),Z6920,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3471,Z7114,(R u68 Z161 68)⟩,⟨Z914,(R (R Z4355 u27 27) u91 91),Z7821,Z914⟩,⟨Z1797,(R (R Z5092 u27 27) u91 91),Z1797,Z1797⟩,⟨Z2660,Z6146,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z335 4),Z3707,(R (R Z7292 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1103,Z4620,Z1103,Z1103⟩,⟨Z2000,Z5281,Z2000,Z2000⟩,⟨(R u117 Z2788 117),Z6638,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z545 u91 91),Z3877,(R (R (R Z7452 u30 30) u64 64) u128 128),(R Z545 u91 91)⟩,⟨Z1235,(R Z4822 u78 78),Z1235,Z1235⟩,⟨Z2175,(R (R Z5475 u27 27) u91 91),Z2175,Z2175⟩,⟨(R u121 Z2936 121),Z6812,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z716,(R (R Z4129 u27 27) u91 91),Z7674,Z716⟩,⟨(R (R Z1547 u78 78) u96 96),Z4951,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u45 Z2355 45),Z5716,(R u45 Z2355 45),(R u45 Z2355 45)⟩,⟨(R Z3206 u128 128),Z6967,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3331,(R Z7013 u111 111),(R u1 Z15 1)⟩,⟨Z748,Z4198,(R Z7743 u30 30),Z748⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z4991 u102 102),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R Z2426 u48 48),Z5779,(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨(R u65 Z206 65),Z3538,(R Z7167 u111 111),(R u65 Z206 65)⟩,⟨(R u4 Z986 4),Z4418,(R (R (R Z7852 u64 64) u111 111) u128 128),(R u4 Z986 4)⟩,⟨(R u4 Z1838 4),Z5147,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u124 Z2709 124),(R Z6282 u111 111),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z384,Z3750,(R (R Z7352 u64 64) u128 128),Z384⟩,⟨Z1135,(R (R (R Z4736 u27 27) u78 78) u91 91),Z1135,Z1135⟩,⟨Z2036,(R Z5362 u102 102),Z2036,Z2036⟩,⟨(R u117 Z2846 117),Z6713,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z3992 u27 27) u78 78) u91 91),(R (R Z7511 u64 64) u128 128),(R u68 Z590 68)⟩,⟨Z1315,(R Z4864 u78 78),Z1315,Z1315⟩,⟨Z2215,(R Z5531 u102 102),Z2215,Z2215⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z6853 u111 111),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3382,Z7044,(R u65 Z33 65)⟩,⟨(R u112 Z793 112),Z4273,(R (R (R (R Z7767 u30 30) u64 64) u111 111) u128 128),(R u112 Z793 112)⟩,⟨Z1680,Z5020,Z1680,Z1680⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5864,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z250,Z3613,Z7195,Z250⟩,⟨(R u53 Z1027 53),Z4520,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1881 53),Z5199,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2740 117),(R (R Z6400 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z440,Z3799,(R Z7374 u111 111),Z440⟩,⟨Z1169,(R Z4758 u78 78),Z1169,Z1169⟩,⟨(R u57 (R u45 Z2089 45) 57),Z5417,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨Z2895,(R Z6745 u111 111),Z2895,Z2895⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4045 u78 78),(R (R Z7577 u64 64) u128 128),(R (R Z649 u78 78) u109 109)⟩,⟨Z1340,(R Z4900 u78 78),Z1340,Z1340⟩,⟨Z2246,Z5583,Z2246,Z2246⟩,⟨(R u121 Z3037 121),Z6895,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3430,(R Z7072 u30 30),(R u68 (R u65 Z116 65) 68)⟩,⟨Z888,(R (R Z4327 u27 27) u91 91),(R (R Z7802 u64 64) u128 128),Z888⟩,⟨Z1752,Z5062,Z1752,Z1752⟩,⟨Z2611,Z6068,Z2611,Z2611⟩⟩,⟨⟨Z316,Z3677,Z7261,Z316⟩,⟨(R u117 Z1067 117),Z4574,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1948,(R Z5254 u102 102),Z1948,Z1948⟩,⟨(R u53 Z2757 53),(R (R (R Z6568 u30 30) u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z500,Z3837,Z7427,Z500⟩,⟨Z1211,(R (R (R Z4802 u27 27) u78 78) u91 91),Z1211,Z1211⟩,⟨Z2157,(R (R (R Z5453 u27 27) u91 91) u102 102),Z2157,Z2157⟩,⟨(R u57 Z2921 57),Z6781,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z678 u30 30),Z4103,(R Z7648 u30 30),(R Z678 u30 30)⟩,⟨Z1481,Z4928,Z1481,Z1481⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z5679 u102 102),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6929 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3489,(R Z7128 u30 30),(R u68 Z165 68)⟩,⟨(R Z938 u27 27),(R (R Z4364 u27 27) u91 91),(R Z7827 u111 111),(R Z938 u27 27)⟩,⟨Z1808,(R (R Z5098 u27 27) u91 91),Z1808,Z1808⟩,⟨Z2666,(R (R Z6168 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z345 4),Z3718,Z7301,(R u4 Z345 4)⟩,⟨Z1114,Z4686,Z1114,Z1114⟩,⟨Z2004,Z5303,Z2004,Z2004⟩,⟨(R u53 Z2808 53),Z6654,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3881,Z7461,(R u4 Z554 4)⟩,⟨(R u57 Z1254 57),(R (R Z4840 u78 78) u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2181,(R (R Z5480 u27 27) u91 91),Z2181,Z2181⟩,⟨(R u121 Z2940 121),Z6822,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z720,(R Z4142 u102 102),(R Z7682 u111 111),Z720⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z4956 u27 27) u91 91),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2365,Z5723,Z2365,Z2365⟩,⟨Z3211,Z6976,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,(R Z7019 u111 111),(R u65 Z21 65)⟩,⟨(R Z755 u111 111),Z4220,(R Z7749 u30 30),(R Z755 u111 111)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5001 u102 102),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u112 Z2498 112),Z5802,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u65 Z213 65),Z3566,Z7173,(R u65 Z213 65)⟩,⟨(R u68 Z999 68),(R Z4474 u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1854 68),Z5156,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2722 53),(R Z6310 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3763,(R Z7357 u30 30),(R u1 Z396 1)⟩,⟨Z1146,(R Z4741 u78 78),Z1146,Z1146⟩,⟨(R Z2055 u48 48),Z5369,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2859,Z6724,Z2859,Z2859⟩⟩,⟨⟨Z602,(R Z4007 u78 78),Z7533,Z602⟩,⟨Z1320,(R Z4871 u78 78),Z1320,Z1320⟩,⟨Z2224,Z5540,Z2224,Z2224⟩,⟨(R u121 Z2980 121),(R (R Z6862 u64 64) u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3390,(R (R Z7052 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u1 Z825 1),Z4294,(R Z7779 u111 111),(R u1 Z825 1)⟩,⟨(R u65 Z1698 65),Z5028,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z5974,Z2576,Z2576⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3620,(R (R Z7201 u64 64) u128 128),(R (R Z276 u78 78) u102 102)⟩,⟨(R u53 Z1036 53),Z4546,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5211 u27 27) u91 91),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u117 Z2744 117),(R (R Z6448 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z459,Z3808,(R (R Z7391 u64 64) u128 128),Z459⟩,⟨Z1177,(R Z4766 u78 78),Z1177,Z1177⟩,⟨(R u121 Z2117 121),(R (R Z5422 u27 27) u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2904,Z6755,Z2904,Z2904⟩⟩,⟨⟨Z654,Z4052,(R (R (R Z7596 u30 30) u64 64) u128 128),Z654⟩,⟨(R u124 Z1436 124),(R (R Z4906 u27 27) u91 91),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z5657 u102 102),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R u124 Z3088 124),Z6902,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3451,Z7078,(R u4 Z147 4)⟩,⟨Z897,(R (R Z4335 u27 27) u91 91),(R (R Z7811 u64 64) u128 128),Z897⟩,⟨(R Z1763 u102 102),Z5072,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2635,(R Z6090 u111 111),Z2635,Z2635⟩⟩,⟨⟨Z323,Z3684,Z7272,Z323⟩,⟨Z1082,Z4586,Z1082,Z1082⟩,⟨Z1981,Z5259,Z1981,Z1981⟩,⟨(R u53 Z2761 53),(R (R Z6600 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z518 u27 27),Z3856,(R (R Z7433 u64 64) u128 128),(R Z518 u27 27)⟩,⟨Z1221,(R (R (R Z4808 u27 27) u78 78) u91 91),Z1221,Z1221⟩,⟨Z2161,(R (R Z5460 u27 27) u91 91),Z2161,Z2161⟩,⟨(R u57 Z2928 57),Z6788,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z708,Z4116,(R Z7657 u111 111),Z708⟩,⟨Z1496,(R Z4940 u102 102),Z1496,Z1496⟩,⟨(R (R u45 Z2316 45) u61 61),(R Z5701 u102 102),(R (R u45 Z2316 45) u61 61),(R (R u45 Z2316 45) u61 61)⟩,⟨(R (R (R Z3180 u30 30) u61 61) u64 64),Z6940,(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z3180 u30 30) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3500,(R (R Z7134 u30 30) u111 111),(R u68 Z169 68)⟩,⟨(R Z964 u91 91),(R (R Z4368 u27 27) u91 91),(R Z7834 u111 111),(R Z964 u91 91)⟩,⟨Z1816,Z5105,Z1816,Z1816⟩,⟨(R Z2692 u60 60),Z6200,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u4 Z352 4),Z3725,(R (R Z7306 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1119,Z4694,Z1119,Z1119⟩,⟨Z2013,Z5309,Z2013,Z2013⟩,⟨(R u53 Z2818 53),(R (R Z6672 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3885,Z7468,(R u4 Z561 4)⟩,⟨(R u121 Z1279 121),(R (R Z4847 u78 78) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2185,(R (R Z5498 u27 27) u91 91),Z2185,Z2185⟩,⟨(R u121 Z2944 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z724,Z4154,(R Z7688 u30 30),Z724⟩,⟨(R u32 Z1557 32),(R (R Z4962 u27 27) u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 Z2386 112),Z5741,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6986,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3261 u111 111) u128 128),(R (R (R Z7000 u30 30) u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z734,Z4182,(R Z7727 u111 111),Z734⟩,⟨Z1568,Z4969,Z1568,Z1568⟩,⟨(R u45 Z2415 45),Z5749,(R u45 Z2415 45),(R u45 Z2415 45)⟩⟩,⟨⟨(R u68 Z174 68),Z3527,Z7148,(R u68 Z174 68)⟩,⟨Z970,Z4397,(R (R Z7842 u64 64) u128 128),Z970⟩,⟨(R u4 Z1827 4),(R Z5136 u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2700 124),(R Z6224 u111 111),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u68 Z367 68),Z3732,Z7337,(R u68 Z367 68)⟩,⟨Z1126,Z4716,Z1126,Z1126⟩,⟨Z2026,(R (R Z5326 u27 27) u91 91),Z2026,Z2026⟩,⟨(R u117 Z2833 117),(R Z6690 u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z3982 u78 78),(R Z7483 u111 111),(R u68 Z577 68)⟩,⟨Z1302,(R Z4854 u78 78),Z1302,Z1302⟩,⟨Z2194,(R (R Z5508 u27 27) u91 91),Z2194,Z2194⟩,⟨(R u57 Z2953 57),(R Z6840 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3357,(R (R Z7030 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u32 Z761 32),Z4249,(R (R (R Z7758 u30 30) u64 64) u128 128),(R u32 Z761 32)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5008,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R (R u112 (R Z2505 u111 111) 112) u128 128),Z5810,(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128)⟩⟩,⟨⟨Z228,Z3586,Z7184,Z228⟩,⟨(R u68 Z1010 68),(R Z4497 u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1863 68),Z5182,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2729 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3782,Z7362,(R u65 Z422 65)⟩,⟨Z1158,(R Z4749 u78 78),Z1158,Z1158⟩,⟨(R u112 Z2065 112),Z5381,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2880 u64 64),Z6736,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u45 Z615 45),(R Z4016 u78 78),(R (R Z7551 u64 64) u128 128),(R u45 Z615 45)⟩,⟨Z1330,(R Z4890 u78 78),Z1330,Z1330⟩,⟨(R Z2237 u111 111),Z5550,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3011 57),(R (R Z6877 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3418,Z7062,(R u68 (R u65 Z64 65) 68)⟩,⟨Z859,Z4310,(R Z7791 u111 111),Z859⟩,⟨Z1717,Z5050,Z1717,Z1717⟩,⟨Z2598,(R (R Z6026 u64 64) u128 128),Z2598,Z2598⟩⟩,⟨⟨Z291,Z3642,(R (R Z7237 u64 64) u128 128),Z291⟩,⟨(R u117 Z1053 117),Z4552,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1935,(R (R Z5218 u27 27) u91 91),Z1935,Z1935⟩,⟨(R u117 Z2750 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z482,Z3828,Z7399,Z482⟩,⟨Z1182,(R Z4789 u78 78),Z1182,Z1182⟩,⟨Z2136,(R (R Z5430 u27 27) u91 91),Z2136,Z2136⟩,⟨(R Z2910 u128 128),(R Z6769 u30 30),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z663,(R Z4076 u102 102),(R Z7620 u111 111),Z663⟩,⟨(R (R Z1471 u30 30) u61 61),Z4912,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u112 Z2275 112),(R Z5666 u102 102),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z6914 u111 111),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3467,(R Z7097 u30 30),(R u4 Z158 4)⟩,⟨Z908,(R (R Z4352 u27 27) u91 91),Z7818,Z908⟩,⟨Z1788,(R (R Z5088 u27 27) u91 91),Z1788,Z1788⟩,⟨Z2649,(R Z6130 u30 30),Z2649,Z2649⟩⟩,⟨⟨Z332,Z3692,(R Z7287 u111 111),Z332⟩,⟨(R Z1100 u30 30),Z4608,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1992,Z5273,Z1992,Z1992⟩,⟨(R u117 Z2783 117),(R (R Z6628 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z541,Z3874,(R Z7448 u30 30),Z541⟩,⟨(R Z1232 u96 96),(R Z4815 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2169,(R (R Z5469 u27 27) u91 91),Z2169,Z2169⟩,⟨(R u121 Z2933 121),(R Z6803 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z713,Z4123,Z7667,Z713⟩,⟨Z1533,Z4947,Z1533,Z1533⟩,⟨Z2348,Z5712,Z2348,Z2348⟩,⟨Z3203,(R (R Z6958 u64 64) u128 128),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3323,(R (R Z7008 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z742,Z4190,(R Z7735 u30 30),Z742⟩,⟨Z1594,Z4975,Z1594,Z1594⟩,⟨Z2419,Z5760,Z2419,Z2419⟩⟩,⟨⟨(R u1 Z186 1),Z3533,(R Z7160 u111 111),(R u1 Z186 1)⟩,⟨(R u4 Z980 4),Z4405,(R Z7849 u111 111),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),Z5143,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2705,(R Z6254 u30 30),Z2705,Z2705⟩⟩,⟨⟨(R u68 Z377 68),Z3738,(R (R Z7342 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1130,(R Z4733 u78 78),Z1130,Z1130⟩,⟨Z2030,(R Z5354 u102 102),Z2030,Z2030⟩,⟨(R u117 Z2843 117),(R (R (R Z6708 u64 64) u111 111) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z3988 u78 78),Z7503,(R u68 Z586 68)⟩,⟨(R Z1311 u30 30),(R Z4859 u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2207,(R Z5526 u102 102),Z2207,Z2207⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3376,(R (R Z7036 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u32 Z772 32),Z4258,(R (R Z7763 u30 30) u111 111),(R u32 Z772 32)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5016,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5856,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z244,Z3594,Z7191,Z244⟩,⟨(R u68 Z1016 68),(R Z4510 u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1874 53),Z5192,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2737 117),Z6377,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3791,(R Z7367 u111 111),(R u65 Z430 65)⟩,⟨Z1163,(R Z4754 u78 78),Z1163,Z1163⟩,⟨(R Z2079 u102 102),Z5407,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R Z2885 u64 64),Z6742,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4032 u78 78),Z7567,(R Z646 u78 78)⟩,⟨Z1337,(R Z4896 u78 78),Z1337,Z1337⟩,⟨(R Z2241 u111 111),Z5558,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z6883 u64 64) u128 128),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3425,(R (R Z7067 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z879,(R (R (R Z4321 u27 27) u91 91) u102 102),Z7797,Z879⟩,⟨Z1729,Z5057,Z1729,Z1729⟩,⟨Z2608,Z6040,Z2608,Z2608⟩⟩,⟨⟨Z306,Z3671,(R Z7253 u30 30),Z306⟩,⟨(R u117 Z1062 117),Z4567,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1942,Z5224,Z1942,Z1942⟩,⟨(R u53 Z2754 53),(R Z6554 u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z491 u78 78),Z3832,Z7412,(R Z491 u78 78)⟩,⟨(R u32 Z1197 32),(R Z4798 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2151,(R (R (R Z5448 u27 27) u91 91) u102 102),Z2151,Z2151⟩,⟨(R u57 Z2917 57),Z6775,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z675 u30 30),Z4088,Z7639,(R Z675 u30 30)⟩,⟨Z1475,Z4923,Z1475,Z1475⟩,⟨(R u124 (R u112 Z2280 112) 124),(R Z5675 u102 102),(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z6922 u30 30),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3472,(R Z7115 u111 111),(R u68 Z162 68)⟩,⟨Z916,(R (R Z4356 u27 27) u91 91),(R (R Z7822 u64 64) u128 128),Z916⟩,⟨Z1802,(R (R Z5093 u27 27) u91 91),Z1802,Z1802⟩,⟨Z2661,Z6154,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z339 4),Z3710,Z7295,(R u4 Z339 4)⟩,⟨Z1104,Z4674,Z1104,Z1104⟩,⟨Z2001,Z5283,Z2001,Z2001⟩,⟨(R Z2805 u102 102),(R Z6642 u111 111),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z546,Z3878,Z7457,Z546⟩,⟨(R u57 Z1242 57),(R Z4825 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2177,(R (R Z5476 u27 27) u91 91),Z2177,Z2177⟩,⟨(R u121 Z2937 121),(R Z6819 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z717,(R (R Z4130 u27 27) u91 91),(R Z7675 u111 111),Z717⟩,⟨(R Z1548 u96 96),(R (R Z4952 u27 27) u91 91),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u45 Z2356 45),Z5719,(R u45 Z2356 45),(R u45 Z2356 45)⟩,⟨(R Z3207 u128 128),(R Z6968 u111 111),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3333,(R (R Z7015 u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z752,(R Z4206 u102 102),(R Z7744 u30 30),Z752⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z4992 u102 102),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u112 Z2491 112),Z5782,(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3540,(R (R Z7169 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u4 Z987 4),Z4420,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),Z5148,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2710 124),(R Z6284 u111 111),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z387,Z3754,(R Z7353 u30 30),Z387⟩,⟨Z1137,(R Z4737 u78 78),Z1137,Z1137⟩,⟨Z2040,Z5363,Z2040,Z2040⟩,⟨(R u117 Z2847 117),Z6716,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z3993 u78 78),(R Z7527 u30 30),(R u68 Z592 68)⟩,⟨Z1316,(R Z4866 u78 78),Z1316,Z1316⟩,⟨Z2217,Z5532,Z2217,Z2217⟩,⟨(R u121 Z2977 121),(R (R Z6855 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3384,Z7046,(R u65 Z34 65)⟩,⟨(R (R Z805 u78 78) u96 96),Z4275,(R (R (R Z7768 u30 30) u64 64) u128 128),(R (R Z805 u78 78) u96 96)⟩,⟨(R u65 Z1689 65),Z5023,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5958,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z251,Z3614,Z7197,Z251⟩,⟨(R u53 Z1030 53),Z4529,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z5207,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u117 Z2741 117),Z6422,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z446,Z3801,(R Z7380 u111 111),Z446⟩,⟨Z1172,(R Z4759 u78 78),Z1172,Z1172⟩,⟨(R u57 (R u45 Z2095 45) 57),(R (R (R Z5419 u27 27) u91 91) u102 102),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨Z2897,(R (R Z6747 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4046 u78 78),Z7586,(R (R Z650 u78 78) u109 109)⟩,⟨Z1394,(R Z4903 u78 78),Z1394,Z1394⟩,⟨(R Z2264 u48 48),Z5586,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u121 Z3039 121),Z6897,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3441,Z7073,(R u68 (R u65 Z117 65) 68)⟩,⟨Z890,(R (R Z4328 u27 27) u91 91),(R Z7805 u111 111),Z890⟩,⟨(R Z1760 u102 102),Z5063,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2613,Z6077,Z2613,Z2613⟩⟩,⟨⟨Z317,Z3679,(R Z7262 u111 111),Z317⟩,⟨(R u117 Z1069 117),Z4582,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1949,(R Z5256 u102 102),Z1949,Z1949⟩,⟨(R u53 Z2758 53),(R Z6590 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z514 u27 27),Z3839,Z7428,(R Z514 u27 27)⟩,⟨Z1212,(R (R (R Z4803 u27 27) u78 78) u91 91),Z1212,Z1212⟩,⟨Z2158,(R (R Z5454 u27 27) u91 91),Z2158,Z2158⟩,⟨(R u57 Z2922 57),(R Z6783 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z705,Z4104,(R (R (R Z7651 u30 30) u64 64) u128 128),Z705⟩,⟨Z1485,Z4936,Z1485,Z1485⟩,⟨(R u124 (R u112 Z2287 112) 124),(R Z5693 u102 102),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6931 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3491,(R Z7129 u30 30),(R u68 Z166 68)⟩,⟨Z947,(R (R Z4365 u27 27) u91 91),(R (R Z7829 u64 64) u128 128),Z947⟩,⟨Z1813,(R (R Z5100 u27 27) u91 91),Z1813,Z1813⟩,⟨Z2667,Z6170,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z346 4),Z3719,Z7302,(R u4 Z346 4)⟩,⟨Z1115,Z4689,Z1115,Z1115⟩,⟨Z2007,Z5305,Z2007,Z2007⟩,⟨(R u53 Z2809 53),Z6658,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3882,Z7462,(R u4 Z555 4)⟩,⟨(R u121 Z1268 121),(R (R Z4843 u78 78) u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2182,(R (R Z5494 u27 27) u91 91),Z2182,Z2182⟩,⟨(R u121 Z2941 121),Z6823,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z721,Z4146,(R (R Z7684 u64 64) u128 128),Z721⟩,⟨Z1553,(R (R Z4957 u27 27) u91 91),Z1553,Z1553⟩,⟨Z2366,Z5724,Z2366,Z2366⟩,⟨(R (R Z3232 u61 61) u64 64),Z6978,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R (R Z7021 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R Z756 u111 111),Z4230,(R Z7750 u30 30),(R Z756 u111 111)⟩,⟨(R u32 Z1611 32),Z5002,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R u112 (R Z2501 u111 111) 112) u128 128),Z5803,(R (R u112 (R Z2501 u111 111) 112) u128 128),(R (R u112 (R Z2501 u111 111) 112) u128 128)⟩⟩,⟨⟨(R u65 Z214 65),Z3568,(R Z7178 u30 30),(R u65 Z214 65)⟩,⟨(R u68 Z1002 68),(R Z4480 u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1857 68),Z5160,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2724 53),Z6316,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3775,(R Z7358 u30 30),(R u1 Z398 1)⟩,⟨Z1151,(R Z4742 u78 78),Z1151,Z1151⟩,⟨(R Z2056 u48 48),Z5372,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2865,Z6725,Z2865,Z2865⟩⟩,⟨⟨(R u45 Z603 45),(R Z4008 u78 78),(R (R Z7538 u64 64) u128 128),(R u45 Z603 45)⟩,⟨Z1325,(R Z4872 u78 78),Z1325,Z1325⟩,⟨Z2225,Z5541,Z2225,Z2225⟩,⟨(R u121 Z2981 121),Z6863,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3412,Z7053,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z840 65),Z4297,(R (R Z7781 u64 64) u128 128),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z5042,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,Z5981,Z2581,Z2581⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3629,(R (R Z7214 u64 64) u128 128),(R (R Z279 u78 78) u102 102)⟩,⟨(R u53 Z1038 53),Z4548,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1928,(R (R Z5212 u27 27) u91 91),Z1928,Z1928⟩,⟨(R u117 Z2745 117),Z6469,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z461,Z3809,(R Z7392 u111 111),Z461⟩,⟨Z1178,(R Z4767 u78 78),Z1178,Z1178⟩,⟨(R u121 Z2119 121),(R (R Z5425 u27 27) u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2906 u128 128),Z6760,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z656,Z4054,Z7601,Z656⟩,⟨(R (R Z1441 u91 91) u96 96),Z4907,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2269 112),(R Z5659 u102 102),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u124 Z3092 124),Z6904,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3454,(R Z7079 u111 111),(R u4 Z153 4)⟩,⟨Z899,(R (R Z4336 u27 27) u91 91),(R Z7812 u111 111),Z899⟩,⟨(R Z1764 u102 102),(R Z5076 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2639,(R (R Z6098 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨Z327,Z3686,(R Z7275 u111 111),Z327⟩,⟨Z1088,Z4587,Z1088,Z1088⟩,⟨Z1982,Z5263,Z1982,Z1982⟩,⟨(R u53 Z2762 53),Z6602,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z523,Z3861,Z7440,Z523⟩,⟨Z1224,(R (R (R Z4809 u27 27) u78 78) u91 91),Z1224,Z1224⟩,⟨Z2162,(R (R Z5462 u27 27) u91 91),Z2162,Z2162⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z6790 u111 111),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z709,Z4118,(R (R Z7659 u64 64) u128 128),Z709⟩,⟨Z1497,Z4941,Z1497,Z1497⟩,⟨(R (R u45 Z2318 45) u61 61),(R Z5704 u102 102),(R (R u45 Z2318 45) u61 61),(R (R u45 Z2318 45) u61 61)⟩,⟨(R (R (R Z3181 u30 30) u61 61) u64 64),Z6942,(R (R (R Z3181 u30 30) u61 61) u64 64),(R (R (R Z3181 u30 30) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3501,(R (R (R Z7136 u30 30) u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z966,(R Z4373 u102 102),(R (R Z7836 u64 64) u128 128),Z966⟩,⟨Z1817,Z5111,Z1817,Z1817⟩,⟨Z2693,Z6206,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z353 4),Z3726,(R Z7310 u30 30),(R u4 Z353 4)⟩,⟨Z1120,Z4702,Z1120,Z1120⟩,⟨Z2016,Z5312,Z2016,Z2016⟩,⟨(R u53 Z2819 53),(R Z6678 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3886,(R Z7471 u111 111),(R u4 Z563 4)⟩,⟨(R u121 Z1280 121),(R (R Z4848 u78 78) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2186,(R (R Z5499 u27 27) u91 91),Z2186,Z2186⟩,⟨(R u121 Z2945 121),Z6833,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z725,Z4165,(R (R (R Z7696 u30 30) u64 64) u128 128),Z725⟩,⟨(R u32 Z1561 32),(R (R Z4964 u27 27) u91 91),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u109 109),Z5742,(R (R (R Z2399 u78 78) u102 102) u109 109),(R (R (R Z2399 u78 78) u102 102) u109 109)⟩,⟨(R Z3237 u61 61),(R (R Z6991 u64 64) u128 128),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3263 u111 111),Z7001,(R u1 Z8 1)⟩,⟨Z736,Z4186,(R (R Z7729 u64 64) u128 128),Z736⟩,⟨Z1569,Z4970,Z1569,Z1569⟩,⟨(R u45 Z2416 45),Z5752,(R u45 Z2416 45),(R u45 Z2416 45)⟩⟩,⟨⟨(R u1 Z176 1),Z3528,(R Z7149 u111 111),(R u1 Z176 1)⟩,⟨(R u4 Z973 4),Z4398,(R Z7843 u111 111),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),(R Z5137 u102 102),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2701 124),(R (R Z6232 u64 64) u128 128),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u68 Z371 68),Z3733,Z7338,(R u68 Z371 68)⟩,⟨Z1127,Z4718,Z1127,Z1127⟩,⟨(R Z2027 u111 111),Z5336,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2834 117),(R (R Z6698 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z3984 u78 78),(R (R Z7485 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1304,(R Z4855 u78 78),Z1304,Z1304⟩,⟨Z2195,(R Z5521 u102 102),Z2195,Z2195⟩,⟨(R u57 Z2954 57),(R Z6843 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3359,(R Z7031 u111 111),(R u65 Z27 65)⟩,⟨(R u32 Z764 32),Z4250,(R Z7759 u30 30),(R u32 Z764 32)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5010,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R (R u112 Z2506 112) u128 128),Z5812,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩⟩,⟨⟨Z237,Z3589,(R Z7185 u111 111),Z237⟩,⟨(R u68 Z1012 68),(R Z4498 u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1864 68),Z5186,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2732 53),(R (R Z6348 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3786,Z7363,(R u65 Z424 65)⟩,⟨Z1160,(R Z4750 u78 78),Z1160,Z1160⟩,⟨Z2066,Z5385,Z2066,Z2066⟩,⟨(R Z2881 u64 64),(R Z6738 u30 30),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z620,(R Z4025 u78 78),(R Z7561 u111 111),Z620⟩,⟨Z1331,(R Z4892 u78 78),Z1331,Z1331⟩,⟨(R Z2238 u111 111),Z5553,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3013 57),(R Z6878 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3420,Z7063,(R u68 (R u65 Z65 65) 68)⟩,⟨Z864,Z4311,(R (R Z7793 u64 64) u128 128),Z864⟩,⟨Z1718,Z5052,Z1718,Z1718⟩,⟨Z2602,(R (R Z6028 u64 64) u128 128),Z2602,Z2602⟩⟩,⟨⟨Z301,Z3645,(R Z7248 u30 30),Z301⟩,⟨(R u117 Z1056 117),Z4553,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1937,(R (R Z5220 u27 27) u91 91),Z1937,Z1937⟩,⟨(R u117 Z2751 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z487 u78 78),Z3829,Z7407,(R Z487 u78 78)⟩,⟨(R u32 Z1184 32),(R Z4793 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2140,(R (R (R Z5443 u27 27) u91 91) u102 102),Z2140,Z2140⟩,⟨(R Z2911 u128 128),Z6770,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z665,Z4080,(R Z7627 u111 111),Z665⟩,⟨(R (R Z1472 u30 30) u61 61),Z4920,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u124 Z2276 124),(R Z5668 u102 102),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z6916 u64 64) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3469,(R Z7108 u30 30),(R u68 Z159 68)⟩,⟨Z911,(R (R Z4353 u27 27) u91 91),Z7819,Z911⟩,⟨Z1790,(R (R (R Z5090 u27 27) u91 91) u102 102),Z1790,Z1790⟩,⟨Z2658,Z6138,Z2658,Z2658⟩⟩,⟨⟨Z333,Z3694,(R (R Z7289 u64 64) u128 128),Z333⟩,⟨(R Z1101 u30 30),Z4616,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1995,Z5276,Z1995,Z1995⟩,⟨(R u117 Z2784 117),Z6630,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z543 u91 91),Z3875,(R Z7449 u30 30),(R Z543 u91 91)⟩,⟨(R Z1233 u96 96),(R Z4816 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2171,(R (R Z5471 u27 27) u91 91),Z2171,Z2171⟩,⟨(R u121 Z2934 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z714,Z4124,(R Z7670 u111 111),Z714⟩,⟨Z1535,Z4948,Z1535,Z1535⟩,⟨(R u45 Z2353 45),Z5713,(R u45 Z2353 45),(R u45 Z2353 45)⟩,⟨Z3204,Z6964,Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3325,Z7009,(R u1 Z13 1)⟩,⟨Z743,(R (R Z4194 u27 27) u91 91),(R Z7737 u30 30),Z743⟩,⟨Z1595,Z4977,Z1595,Z1595⟩,⟨Z2420,Z5774,Z2420,Z2420⟩⟩,⟨⟨(R u1 Z192 1),Z3534,(R (R Z7162 u64 64) u128 128),(R u1 Z192 1)⟩,⟨(R u4 Z982 4),Z4406,(R (R (R Z7850 u64 64) u111 111) u128 128),(R u4 Z982 4)⟩,⟨(R u4 Z1836 4),Z5144,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 Z2706 124),Z6260,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u68 Z378 68),Z3739,Z7349,(R u68 Z378 68)⟩,⟨Z1132,(R Z4734 u78 78),Z1132,Z1132⟩,⟨Z2033,(R Z5358 u102 102),Z2033,Z2033⟩,⟨(R u117 Z2844 117),(R (R Z6710 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z3990 u27 27) u78 78) u91 91),Z7506,(R u68 Z587 68)⟩,⟨(R Z1313 u30 30),(R Z4862 u78 78),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2210,(R Z5528 u102 102),Z2210,Z2210⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6851,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,Z7038,(R u65 Z31 65)⟩,⟨(R Z780 u48 48),(R Z4265 u102 102),(R (R (R Z7765 u30 30) u64 64) u128 128),(R Z780 u48 48)⟩,⟨Z1659,Z5017,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5859,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z248,Z3595,(R Z7192 u30 30),Z248⟩,⟨Z1018,Z4514,Z1018,Z1018⟩,⟨(R u53 Z1877 53),(R (R Z5193 u27 27) u91 91),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2738 117),(R Z6390 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3794,(R (R Z7369 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1164,(R (R Z4756 u78 78) u102 102),Z1164,Z1164⟩,⟨Z2083,Z5411,Z2083,Z2083⟩,⟨Z2891,Z6743,Z2891,Z2891⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4033 u78 78),Z7574,(R (R Z647 u78 78) u109 109)⟩,⟨Z1338,(R Z4897 u78 78),Z1338,Z1338⟩,⟨Z2242,Z5573,Z2242,Z2242⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6886,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3427,Z7070,(R u4 (R u1 Z92 1) 4)⟩,⟨Z882,(R (R (R Z4322 u27 27) u91 91) u102 102),(R Z7800 u111 111),Z882⟩,⟨Z1734,(R (R Z5058 u27 27) u91 91),Z1734,Z1734⟩,⟨Z2609,Z6042,Z2609,Z2609⟩⟩,⟨⟨Z310,Z3674,(R (R Z7254 u30 30) u111 111),Z310⟩,⟨(R u117 Z1064 117),Z4570,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1945,Z5231,Z1945,Z1945⟩,⟨(R u53 Z2755 53),(R Z6556 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z492 u78 78),Z3833,(R Z7413 u30 30),(R Z492 u78 78)⟩,⟨(R u32 Z1200 32),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2152,(R (R (R Z5450 u27 27) u91 91) u102 102),Z2152,Z2152⟩,⟨(R u57 Z2918 57),(R Z6776 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z676 u30 30),Z4098,Z7641,(R Z676 u30 30)⟩,⟨Z1476,(R Z4925 u102 102),Z1476,Z1476⟩,⟨(R u124 Z2282 124),(R Z5676 u102 102),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6923,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3475,(R (R Z7117 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z917,(R (R Z4361 u27 27) u91 91),(R Z7824 u111 111),Z917⟩,⟨Z1803,(R (R Z5096 u27 27) u91 91),Z1803,Z1803⟩,⟨Z2663,(R Z6158 u111 111),Z2663,Z2663⟩⟩,⟨⟨(R u4 Z340 4),Z3712,(R Z7297 u30 30),(R u4 Z340 4)⟩,⟨Z1107,Z4676,Z1107,Z1107⟩,⟨Z2002,Z5284,Z2002,Z2002⟩,⟨Z2806,(R (R Z6650 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z548 4),Z3879,(R Z7458 u111 111),(R u4 Z548 4)⟩,⟨(R u57 Z1244 57),(R (R Z4838 u78 78) u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2178,(R (R Z5477 u27 27) u91 91),Z2178,Z2178⟩,⟨(R u121 Z2938 121),Z6820,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z718,Z4134,(R (R Z7677 u64 64) u128 128),Z718⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z4954 u27 27) u91 91) u102 102),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u45 Z2357 45),Z5720,(R u45 Z2357 45),(R u45 Z2357 45)⟩,⟨(R Z3208 u128 128),(R (R Z6970 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3337,Z7017,(R u1 Z18 1)⟩,⟨(R Z753 u111 111),Z4210,(R (R Z7745 u30 30) u111 111),(R Z753 u111 111)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z4998 u102 102),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u112 Z2493 112),Z5785,(R u112 Z2493 112),(R u112 Z2493 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3550,(R (R (R Z7171 u64 64) u111 111) u128 128),(R u65 Z208 65)⟩,⟨(R u4 Z989 4),(R Z4470 u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1851 68),Z5152,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2715,(R (R Z6290 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u1 Z389 1),Z3756,(R Z7354 u30 30),(R u1 Z389 1)⟩,⟨Z1141,(R (R Z4739 u78 78) u102 102),Z1141,Z1141⟩,⟨(R Z2052 u48 48),Z5364,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2848 117),Z6719,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z595,(R (R Z4001 u78 78) u102 102),(R (R Z7528 u30 30) u111 111),Z595⟩,⟨Z1317,(R Z4867 u78 78),Z1317,Z1317⟩,⟨Z2219,Z5533,Z2219,Z2219⟩,⟨(R u121 Z2978 121),Z6859,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨Z35,Z3385,Z7048,Z35⟩,⟨(R u1 Z814 1),Z4290,(R Z7773 u111 111),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z5025,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z5966,Z2560,Z2560⟩⟩,⟨⟨Z254,Z3615,Z7198,Z254⟩,⟨(R u53 Z1032 53),Z4532,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1909 117),(R (R Z5208 u27 27) u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2742 117),Z6425,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z450,Z3803,(R (R Z7387 u64 64) u128 128),Z450⟩,⟨Z1175,(R Z4763 u78 78),Z1175,Z1175⟩,⟨(R u57 (R u45 Z2102 45) 57),(R (R Z5420 u27 27) u91 91),(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨Z2898,Z6749,Z2898,Z2898⟩⟩,⟨⟨(R Z651 u109 109),(R Z4047 u78 78),(R Z7588 u30 30),(R Z651 u109 109)⟩,⟨(R (R Z1418 u27 27) u60 60),Z4904,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R Z2266 u60 60),(R Z5653 u102 102),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3086 124),(R Z6898 u111 111),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3443,Z7076,(R u68 (R u65 Z118 65) 68)⟩,⟨Z894,(R (R Z4330 u27 27) u91 91),Z7806,Z894⟩,⟨(R Z1761 u102 102),Z5064,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2623,Z6078,Z2623,Z2623⟩⟩,⟨⟨Z321,Z3682,(R (R Z7264 u64 64) u128 128),Z321⟩,⟨Z1076,Z4584,Z1076,Z1076⟩,⟨Z1950,(R Z5257 u102 102),Z1950,Z1950⟩,⟨(R u53 Z2759 53),(R Z6592 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z515,Z3841,Z7430,Z515⟩,⟨Z1215,(R (R (R Z4804 u27 27) u78 78) u91 91),Z1215,Z1215⟩,⟨Z2159,(R (R Z5455 u27 27) u91 91),Z2159,Z2159⟩,⟨(R u57 Z2926 57),Z6784,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z706,Z4106,Z7652,Z706⟩,⟨Z1487,(R (R Z4937 u27 27) u91 91),Z1487,Z1487⟩,⟨(R u45 Z2299 45),(R Z5694 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3158,Z6934,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3493,(R Z7132 u30 30),(R u68 Z167 68)⟩,⟨Z950,(R (R Z4366 u27 27) u91 91),(R (R (R Z7831 u64 64) u111 111) u128 128),Z950⟩,⟨Z1814,(R (R Z5101 u27 27) u91 91),Z1814,Z1814⟩,⟨Z2673,Z6172,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z347 4),Z3721,Z7303,(R u4 Z347 4)⟩,⟨Z1116,Z4690,Z1116,Z1116⟩,⟨Z2009,Z5306,Z2009,Z2009⟩,⟨(R u53 Z2810 53),(R Z6662 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3883,(R Z7465 u111 111),(R u4 Z557 4)⟩,⟨(R u121 Z1270 121),(R (R Z4844 u78 78) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2183,(R (R Z5495 u27 27) u91 91),Z2183,Z2183⟩,⟨(R u121 Z2942 121),Z6825,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z722,Z4149,(R (R (R Z7686 u64 64) u111 111) u128 128),Z722⟩,⟨(R u32 Z1555 32),(R (R Z4960 u27 27) u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2367,Z5738,Z2367,Z2367⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6979 u111 111),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,Z7023,(R u65 Z23 65)⟩,⟨(R Z757 u111 111),Z4234,(R (R Z7751 u30 30) u111 111),(R Z757 u111 111)⟩,⟨(R u32 Z1612 32),Z5003,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u112 (R Z2502 u111 111) 112),Z5806,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩⟩,⟨⟨(R u65 Z218 65),Z3569,Z7179,(R u65 Z218 65)⟩,⟨(R u68 Z1004 68),(R Z4489 u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1859 68),Z5161,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),Z6334,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3776,(R (R Z7359 u30 30) u111 111),(R u65 Z415 65)⟩,⟨Z1153,(R Z4745 u78 78),Z1153,Z1153⟩,⟨(R u112 Z2061 112),Z5373,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2869,Z6727,Z2869,Z2869⟩⟩,⟨⟨(R u45 Z606 45),(R Z4009 u78 78),Z7540,(R u45 Z606 45)⟩,⟨Z1326,(R Z4874 u78 78),Z1326,Z1326⟩,⟨Z2230,Z5542,Z2230,Z2230⟩,⟨(R u121 Z2982 121),(R (R Z6868 u64 64) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3413,Z7056,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z843 65),Z4298,(R (R Z7786 u64 64) u128 128),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z5043,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2582,(R Z5990 u30 30),Z2582,Z2582⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3635,Z7220,(R (R Z280 u78 78) u102 102)⟩,⟨(R u53 Z1039 53),Z4549,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1929,(R (R Z5213 u27 27) u91 91),Z1929,Z1929⟩,⟨(R u117 Z2747 117),Z6470,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z462,Z3823,(R (R Z7394 u64 64) u128 128),Z462⟩,⟨Z1179,(R (R (R Z4769 u27 27) u78 78) u91 91),Z1179,Z1179⟩,⟨(R u121 Z2123 121),(R (R Z5426 u27 27) u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2907 u128 128),(R (R Z6763 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z657,Z4056,(R (R Z7604 u64 64) u128 128),Z657⟩,⟨Z1447,(R Z4909 u102 102),Z1447,Z1447⟩,⟨(R u124 Z2271 124),(R Z5661 u102 102),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3093 124),(R Z6907 u30 30),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3455,(R (R Z7081 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z901,(R (R Z4346 u27 27) u91 91),(R (R Z7814 u64 64) u128 128),Z901⟩,⟨Z1765,Z5079,Z1765,Z1765⟩,⟨Z2645,(R (R Z6100 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨Z328,Z3689,(R Z7280 u111 111),Z328⟩,⟨Z1095,Z4600,Z1095,Z1095⟩,⟨Z1984,Z5264,Z1984,Z1984⟩,⟨(R u53 Z2763 53),Z6606,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z526,Z3866,(R (R Z7443 u64 64) u128 128),Z526⟩,⟨(R Z1229 u96 96),(R (R (R Z4811 u27 27) u78 78) u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2164,(R (R Z5463 u27 27) u91 91),Z2164,Z2164⟩,⟨(R u121 Z2930 121),(R (R Z6792 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z710,Z4119,Z7661,Z710⟩,⟨Z1498,Z4942,Z1498,Z1498⟩,⟨(R (R u45 Z2319 45) u61 61),(R Z5707 u102 102),(R (R u45 Z2319 45) u61 61),(R (R u45 Z2319 45) u61 61)⟩,⟨(R (R (R Z3182 u30 30) u61 61) u64 64),(R Z6943 u111 111),(R (R (R Z3182 u30 30) u61 61) u64 64),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3503,Z7141,(R u68 Z171 68)⟩,⟨(R Z967 u91 91),(R Z4374 u102 102),(R Z7837 u111 111),(R Z967 u91 91)⟩,⟨Z1818,Z5114,Z1818,Z1818⟩,⟨(R u124 Z2694 124),Z6214,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u68 Z361 68),Z3727,(R Z7317 u111 111),(R u68 Z361 68)⟩,⟨Z1123,Z4704,Z1123,Z1123⟩,⟨Z2022,(R (R Z5318 u27 27) u91 91),Z2022,Z2022⟩,⟨(R u53 Z2820 53),(R (R Z6686 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3911,(R (R Z7473 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R Z1282 u91 91),(R Z4849 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2188,(R (R Z5502 u27 27) u91 91),Z2188,Z2188⟩,⟨Z2946,(R Z6836 u111 111),Z2946,Z2946⟩⟩,⟨⟨Z729,Z4166,(R (R Z7704 u64 64) u128 128),Z729⟩,⟨(R u32 Z1562 32),(R (R Z4965 u27 27) u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u45 Z2412 45),Z5745,(R u45 Z2412 45),(R u45 Z2412 45)⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z6992 u30 30),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38605 ok38605)
