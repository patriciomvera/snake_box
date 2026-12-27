import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s32530 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506533) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 963864884029325356) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 1022407285701640218) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980484325) (lf 7674692292762348781588) (lf 16980484325) (lf 16980484325))) (node (node (lf 1253521) (lf 1035922479140667399) (lf 1253521) (lf 1253521)) (node (lf 11611234443) (lf 9371909858729212428340) (lf 11611234443) (lf 11611234443)) (node (lf 13758980237) (lf 1022420481854636088) (lf 13758980237) (lf 13758980237)) (node (lf 8389566517) (lf 6936768489915630878746) (lf 8389566517) (lf 8389566517))) (node (node (lf 11879456909) (lf 112156629106695) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 14630518874) (lf 1450033) (lf 1450033)) (node (lf 53332287332377) (lf 1152999579327774732) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195139) (lf 6789194543922755797030) (lf 3195139) (lf 3195139))) (node (node (lf 102815008776331) (lf 8043591150937750011934) (lf 102815008776331) (lf 102815008776331)) (node (lf 1515689) (lf 1022398488668962828) (lf 1515689) (lf 1515689)) (node (lf 108203214782563847118798886) (lf 7231817309306648477710) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375413) (lf 7969930293024530235454) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1138823) (lf 3359091) (lf 1138823) (lf 1138823)) (node (lf 125906229436579) (lf 119858445107246) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023060679) (lf 1022424878290599968) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911023) (lf 882790193923571734) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403045515) (lf 12080021509) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292645) (lf 8412634134196832010298) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 138003608993852) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443580633) (lf 1044957169676255258) (lf 16443580633) (lf 16443580633))) (node (node (lf 1220629) (lf 139647037456462) (lf 1220629) (lf 1220629)) (node (lf 3959840787) (lf 981896875395989580) (lf 3959840787) (lf 3959840787)) (node (lf 14698569931) (lf 7010501415318493364236) (lf 14698569931) (lf 14698569931)) (node (lf 3260685) (lf 999917875672842278) (lf 3260685) (lf 3260685))) (node (node (lf 1319061) (lf 125354929586206) (lf 1319061) (lf 1319061)) (node (lf 105015911276715) (lf 1044959917515800588) (lf 105015911276715) (lf 105015911276715)) (node (lf 15638257893) (lf 1153011674090078222) (lf 15638257893) (lf 15638257893)) (node (lf 3227973) (lf 999913479773749318) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1220741) (lf 3539325) (lf 1220741) (lf 1220741)) (node (lf 15503515811) (lf 1135002771931168814) (lf 15503515811) (lf 15503515811)) (node (lf 7047094345) (lf 1022425978070679588) (lf 7047094345) (lf 7047094345)) (node (lf 17248690353) (lf 846767993437601814) (lf 17248690353) (lf 17248690353))) (node (node (lf 13758734477) (lf 13691297868) (lf 13758734477) (lf 13758734477)) (node (lf 8707709974640019669132) (lf 9298185936127558189114) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569923) (lf 1044959921273897028) (lf 14698569923) (lf 14698569923)) (node (lf 1007675) (lf 999903581618815008) (lf 1007675) (lf 1007675))) (node (node (lf 3825410071) (lf 119855827910746) (lf 3825410071) (lf 3825410071)) (node (lf 93089501971846011145191444) (lf 139646433230926) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122610177982622) (lf 7674692288364302270476) (lf 122610177982622) (lf 122610177982622)) (node (lf 3227927) (lf 999917876343930928) (lf 3227927) (lf 3227927))) (node (node (lf 17044242358287) (lf 86867861733406) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685058221) (lf 1044959917650018318) (lf 12685058221) (lf 12685058221)) (node (lf 909411) (lf 1153025967741452302) (lf 909411) (lf 909411)) (lf 3211601))) (node (node (node (lf 204817) (lf 981871589245796382) (lf 204817) (lf 204817)) (node (lf 12416524455) (lf 12080382004) (lf 12416524455) (lf 12416524455)) (node (lf 6107553867) (lf 138003608813606) (lf 6107553867) (lf 6107553867)) (node (lf 679987) (lf 122059078811670) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 15301927012) (lf 1187857) (lf 1187857)) (node (lf 131403519221927) (lf 15435874382) (lf 131403519221927) (lf 131403519221927)) (node (lf 12618104419557713788950) (lf 140754334384208) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1720444884832141422) (lf 1153012775078117412) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10404224882845061103626) (lf 1144039658604183652) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9002857885867424645268) (lf 9298194958719975735382) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1859747) (lf 5903624714399380570126) (lf 1859747) (lf 1859747)) (node (lf 3227941) (lf 7969849227131725791292) (lf 3227941) (lf 3227941))) (node (node (lf 999887088878043278) (lf 102266124582956) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 17114325167) (lf 140754333892628) (lf 17114325167) (lf 17114325167)) (node (lf 1859787) (lf 972858889278242836) (lf 1859787) (lf 1859787)) (lf 3359067)))) (node (node (node (node (lf 548871) (lf 3457383) (lf 548871) (lf 548871)) (node (lf 11476983971) (lf 1144008871808598060) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 1022431474957811738) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906480301) (lf 999906879348441108) (lf 15906480301) (lf 15906480301))) (node (node (lf 1646745) (lf 1144008872412823596) (lf 1646745) (lf 1646745)) (node (lf 12550758563) (lf 12482887738) (lf 12550758563) (lf 12550758563)) (node (lf 15906480325) (lf 1022435875017654328) (lf 15906480325) (lf 15906480325)) (node (lf 2072821) (lf 7010609509406131847194) (lf 2072821) (lf 2072821))) (node (node (lf 14027202705) (lf 1026932874287022156) (lf 14027202705) (lf 14027202705)) (node (lf 1369121227708629008) (lf 139652607492186) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14564384969) (lf 999880490532110348) (lf 14564384969) (lf 14564384969)) (node (lf 3514795) (lf 1153018272770555942) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539877081226) (lf 7527109338470707314718) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1531963) (lf 1022407284762116108) (lf 1531963) (lf 1531963)) (node (lf 128108608413863) (lf 6125039686479826386958) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227961) (lf 1044957172092174398) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1204363) (lf 3506547) (lf 1204363) (lf 1204363)) (node (lf 8412490009117514285188) (lf 138550143057966) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 124809469231136) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17248936145) (lf 747685501624123414) (lf 17248936145) (lf 17248936145))) (node (node (lf 13624369291) (lf 98965106835508) (lf 13624369291) (lf 13624369291)) (node (lf 97318390243469) (lf 963872580610670650) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632368042000) (lf 140754334220348) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17248886969) (lf 999890387479085088) (lf 17248886969) (lf 17248886969))) (node (node (lf 10182981059645284720644) (lf 6443139079) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12148170899) (lf 1026932871938179148) (lf 12148170899) (lf 12148170899)) (node (lf 122610245066907) (lf 1153011673955860492) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 1153022671488221232) (lf 3211535) (lf 3211535))) (node (node (lf 12684796045) (lf 918821190637289502) (lf 12684796045) (lf 12684796045)) (node (lf 9224227824150620029082) (lf 124804099391502) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638257833) (lf 1153012773601722382) (lf 15638257833) (lf 15638257833)) (node (lf 3260743) (lf 1153040265150922822) (lf 3260743) (lf 3260743)))) (node (node (node (lf 188423) (lf 3441023) (lf 188423) (lf 188423)) (node (lf 2751782949) (lf 9371909855430677545006) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 1044959919126413348) (lf 14564270279) (lf 14564270279)) (node (lf 1153052362329948336) (lf 846773490995822614) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 81604190059559036492267526) (lf 1105998) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941189316623) (lf 117661435084876) (lf 26941189316623) (lf 26941189316623)) (node (lf 46734814781461) (lf 1022435875957178438) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056379) (lf 8560172043696106668064) (lf 2056379) (lf 2056379))) (node (node (lf 5972893717) (lf 1135026961791287386) (lf 5972893717) (lf 5972893717)) (node (lf 101716973740197) (lf 1135033558256894030) (lf 101716973740197) (lf 101716973740197)) (node (lf 1144036915530088606) (lf 999903580276637708) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3162395) (lf 140752387964976) (lf 3162395) (lf 3162395))) (node (node (lf 10551816850933027127310) (lf 9298140884738121613342) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1564735) (lf 1022407285298987028) (lf 1564735) (lf 1564735)) (node (lf 811051) (lf 999913476015652878) (lf 811051) (lf 811051)) (lf 3375445))) (node (node (node (lf 598041) (lf 1144001175697211422) (lf 598041) (lf 598041)) (node (lf 15637749925) (lf 139650057355316) (lf 15637749925) (lf 15637749925)) (node (lf 14698504387) (lf 1022418282294476848) (lf 14698504387) (lf 14698504387)) (node (lf 2007251) (lf 122060286918678) (lf 2007251) (lf 2007251))) (node (node (lf 5435957263) (lf 16912449541) (lf 5435957263) (lf 5435957263)) (node (lf 105015105904807) (lf 14630469716) (lf 105015105904807) (lf 105015105904807)) (node (lf 122610110881991) (lf 140752723837016) (lf 122610110881991) (lf 122610110881991)) (node (lf 14093884496544902529086) (lf 7969786163542802956324) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10404369013426299748362) (lf 1144052852743716988) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 104465954128038) (lf 1144034160576036954) (lf 104465954128038) (lf 104465954128038)) (node (lf 107598678076773038304280644) (lf 693632409685639182) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211559) (lf 999906882032795708) (lf 3211559) (lf 3211559))) (node (node (lf 999903581552459918) (lf 11543363628) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1597507) (lf 124805710135318) (lf 1597507) (lf 1597507)) (node (lf 1663147) (lf 999883789603913748) (lf 1663147) (lf 1663147)) (lf 3490139)))) (node (node (node (node (lf 286739) (lf 3260777) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 7896017207143898185774) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878448541828) (lf 1044959918455324698) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927727) (lf 1153035863748902932) (lf 7449927727) (lf 7449927727))) (node (node (lf 1006739467) (lf 95666571952174) (lf 1006739467) (lf 1006739467)) (node (lf 24741897609229) (lf 12483035194) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523106831) (lf 140752723574840) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980549813) (lf 999903581216161818) (lf 16980549813) (lf 16980549813))) (node (node (lf 1812111379) (lf 9060384846) (lf 1812111379) (lf 1812111379)) (node (lf 11879702697) (lf 17046683744) (lf 11879702697) (lf 11879702697)) (node (lf 1558312547387064394) (lf 140746883776524) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3211529) (lf 7674692302657953431590) (lf 3211529) (lf 3211529))) (node (node (lf 10403094669) (lf 837756398552432670) (lf 10403094669) (lf 10403094669)) (node (lf 94905178124558541550600218) (lf 1022420478901846028) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1044962122311188646) (lf 7674566188674247294990) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3391803) (lf 7969930296323065118788) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 95663149400110) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 140754333990944) (lf 4899528773) (lf 4899528773)) (node (lf 15906709713) (lf 855771894291628054) (lf 15906709713) (lf 15906709713))) (node (node (lf 9887652990688889487364) (lf 1144013269854748679) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460010125) (lf 102261024522298) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 138003609010238) (lf 1728595) (lf 1728595)) (node (lf 140753864818872) (lf 7674638256163890004000) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 10256524826167014998022) (lf 138547525812308) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550824099) (lf 117653516222542) (lf 12550824099) (lf 12550824099)) (node (lf 2072795) (lf 7010555458514021908492) (lf 2072795) (lf 2072795)) (node (lf 3178773) (lf 999902483180912688) (lf 3178773) (lf 3178773))) (node (node (lf 846764701211852940) (lf 8412634118803669221406) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1548349) (lf 1022408384407977998) (lf 1548349) (lf 1548349)) (node (lf 15638241481) (lf 999900281875922958) (lf 15638241481) (lf 15638241481)) (node (lf 3457357) (lf 140752388227152) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1368199) (lf 1105925) (lf 1368199) (lf 1368199)) (node (lf 3288670245) (lf 102266661453876) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 1022418281623388198) (lf 15638012101) (lf 15638012101)) (node (lf 958563) (lf 855787287454646294) (lf 958563) (lf 958563))) (node (node (lf 87420906365067) (lf 1106004) (lf 87420906365067) (lf 87420906365067)) (node (lf 91277957943850287122169894) (lf 126457528238156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12544182333624451366932) (lf 140752723689542) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1711436586065756220) (lf 8560226086891635212320) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10805780629) (lf 125353386082400) (lf 10805780629) (lf 10805780629)) (node (lf 101716973625493) (lf 1135026961187029076) (lf 101716973625493) (lf 101716973625493)) (node (lf 193520556703776) (lf 1153035863212032012) (lf 193520556703776) (lf 193520556703776)) (node (lf 3408159) (lf 999902483717783608) (lf 3408159) (lf 3408159))) (node (node (lf 105014166282383) (lf 1144001175227203614) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216607263) (lf 1022420479438716948) (lf 69823216607263) (lf 69823216607263)) (node (lf 1941731) (lf 1044957168870948878) (lf 1941731) (lf 1941731)) (lf 3359063))) (node (node (node (lf 1187975) (lf 11543830572) (lf 1187975) (lf 1187975)) (node (lf 8560118009301034123428) (lf 98961684283444) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535388872717) (lf 1022431476434206768) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056371) (lf 7010483408616565243930) (lf 2056371) (lf 2056371))) (node (node (lf 3288604689) (lf 17046683653) (lf 3288604689) (lf 3288604689)) (node (lf 131403384938639) (lf 16912449620) (lf 131403384938639) (lf 131403384938639)) (node (lf 118761685926086) (lf 17181728990) (lf 118761685926086) (lf 118761685926086)) (node (lf 1153061709118554334) (lf 7674692301558441803812) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 14698143899) (lf 94568603549726) (lf 14698143899) (lf 14698143899)) (node (lf 12752142502) (lf 9372081016405773746266) (lf 12752142502) (lf 12752142502)) (node (lf 128108474179749) (lf 855761998686896142) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375405) (lf 1153035866433257532) (lf 3375405) (lf 3375405))) (node (node (lf 1297054836638023696) (lf 11543511084) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 14161584323) (lf 124807857881110) (lf 14161584323) (lf 14161584323)) (node (lf 7315693613) (lf 999887088138846228) (lf 7315693613) (lf 7315693613)) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3457387) (lf 1138821) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 112161863598126) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630687948871) (lf 1022408385615937568) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958119) (lf 140752387735572) (lf 1958119) (lf 1958119))) (node (node (lf 9597722763) (lf 1035923580867362862) (lf 9597722763) (lf 9597722763)) (node (lf 33538124849165) (lf 139650460008506) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712209) (lf 1130512370738184252) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 7969930273233320935450) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 125353386082382) (lf 14161191059) (lf 14161191059)) (node (lf 797232803100295312) (lf 138553901154406) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12765696388194831515674) (lf 6493974566855176880140) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326217) (lf 1153025969352065062) (lf 3326217) (lf 3326217))) (node (node (lf 1269901) (lf 10603888670) (lf 1269901) (lf 1269901)) (node (lf 105016045559979) (lf 1022431474018287628) (lf 105016045559979) (lf 105016045559979)) (node (lf 57731273498665) (lf 6936714440123032567822) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522875) (lf 1153040265016705092) (lf 3522875) (lf 3522875)))) (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 1035923578652573742) (lf 96218610196643) (lf 96218610196643)) (node (lf 5436416069) (lf 1022420480512458788) (lf 5436416069) (lf 5436416069)) (node (lf 15906513073) (lf 122056528363542) (lf 15906513073) (lf 15906513073))) (node (node (lf 11610988683) (lf 102263641767994) (lf 11610988683) (lf 11610988683)) (node (lf 6936768500368374268044) (lf 8412697184591615311930) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107586579) (lf 1022431477776384068) (lf 6107586579) (lf 6107586579)) (node (lf 2056315) (lf 999900283083882528) (lf 2056315) (lf 2056315))) (node (node (lf 10256777031044682629126) (lf 1026938371845161046) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 33538930286629) (lf 1026940568519524430) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610245099679) (lf 1153018271025725452) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293461) (lf 1153029268558086192) (lf 3293461) (lf 3293461))) (node (node (lf 34636831121435) (lf 1035914782559551518) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570810925) (lf 1022425976594284558) (lf 68723570810925) (lf 68723570810925)) (node (lf 909421) (lf 999902480899211278) (lf 909421) (lf 909421)) (lf 3440975))) (node (node (node (lf 204807) (lf 10604306462) (lf 204807) (lf 204807)) (node (lf 7046832169) (lf 12080234548) (lf 7046832169) (lf 7046832169)) (node (lf 8560262142083443769540) (lf 1022424878693253158) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 974931) (lf 140750105313302) (lf 974931) (lf 974931))) (node (node (lf 711647915559436422) (lf 14630838362) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105015240155307) (lf 14362001486) (lf 105015240155307) (lf 105015240155307)) (node (lf 1761367) (lf 124809469624400) (lf 1761367) (lf 1761367)) (node (lf 17249050813) (lf 1044957170078908448) (lf 17249050813) (lf 17249050813))) (node (node (lf 14563942553) (lf 139647037456480) (lf 14563942553) (lf 14563942553)) (node (lf 9002857885867424759972) (lf 1035945568885276758) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 843875) (lf 140752387670028) (lf 843875) (lf 843875)) (node (lf 3244321) (lf 140752388030520) (lf 3244321) (lf 3244321))) (node (node (lf 122606218076303) (lf 9372080983420424912926) (lf 122606218076303) (lf 122606218076303)) (node (lf 105015911243935) (lf 124809469132820) (lf 105015911243935) (lf 105015911243935)) (node (lf 1958115) (lf 720657306387398676) (lf 1958115) (lf 1958115)) (lf 3211609))) (node (node (node (lf 1187973) (lf 981879285692973100) (lf 1187973) (lf 1187973)) (node (lf 3959808043) (lf 1144013269854961716) (lf 3959808043) (lf 3959808043)) (node (lf 12249124496039062568972) (lf 140749300326448) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1126034062429536434) (lf 1153009475872096282) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 10805715087) (lf 112159246368844) (lf 10805715087) (lf 10805715087)) (node (lf 8781442908838841073806) (lf 125358687682646) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53332287348821) (lf 5903597691702104670220) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249067261) (lf 1153024869706203172) (lf 17249067261) (lf 17249067261))) (node (node (lf 14698111115) (lf 8486276979910565527582) (lf 14698111115) (lf 14698111115)) (node (lf 171527639466008) (lf 9298194966416557129828) (lf 171527639466008) (lf 171527639466008)) (node (lf 9003074083391570215076) (lf 140747017994254) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522863) (lf 1044957171957956668) (lf 3522863) (lf 3522863))) (node (node (lf 10805829785) (lf 139649520484396) (lf 10805829785) (lf 10805829785)) (node (lf 8338874188302428700867) (lf 16846143510) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941733) (lf 999889287162134548) (lf 1941733) (lf 1941733)) (lf 3514795))))) (node (node (node (node (node (lf 90119) (lf 3359079) (lf 90119) (lf 90119)) (node (lf 11208532131) (lf 1144008871808499756) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115941660810297348) (lf 1022408385213284378) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676941) (lf 7969840197942238478356) (lf 15906676941) (lf 15906676941))) (node (node (lf 1384593) (lf 1135001673023848492) (lf 1384593) (lf 1384593)) (node (lf 11745452195) (lf 1144013269855109172) (lf 11745452195) (lf 11745452195)) (node (lf 14027432133) (lf 1022424879901212728) (lf 14027432133) (lf 14027432133)) (node (lf 7852564565) (lf 999895884634652698) (lf 7852564565) (lf 7852564565))) (node (node (lf 14026940557) (lf 112159246516300) (lf 14026940557) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 125358956118106) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691760790363645214744) (lf 6936642381429482881036) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260675) (lf 6936768496512700645414) (lf 3260675) (lf 3260675))) (node (node (lf 120407194820747) (lf 810734800788160542) (lf 120407194820747) (lf 120407194820747)) (node (lf 1515673) (lf 124803965173772) (lf 1515673) (lf 1515673)) (node (lf 108203214782563297027211302) (lf 7674539167076483022862) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424565) (lf 999913479236878398) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 11677728814) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023044291) (lf 1022425977802244128) (lf 127008023044291) (lf 127008023044291)) (node (lf 17114718383) (lf 936833390257324054) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476787339) (lf 12080685108) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511147) (lf 9298077849736501100602) (lf 103915728511147) (lf 103915728511147)) (node (lf 101553310987325458780586000) (lf 1044959920737026108) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16443580601) (lf 140752387784730) (lf 16443580601) (lf 16443580601))) (node (node (lf 10182836929063844724740) (lf 117653516222471) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1482931) (lf 8412697194487219961932) (lf 1482931) (lf 1482931)) (node (lf 14698569883) (lf 7231862344203410636812) (lf 14698569883) (lf 14698569883)) (node (lf 3293453) (lf 8560262118987189125158) (lf 3293453) (lf 3293453))) (node (node (lf 12684894349) (lf 126454441230366) (lf 12684894349) (lf 12684894349)) (node (lf 105015911276699) (lf 140752723214348) (lf 105015911276699) (lf 105015911276699)) (node (lf 15638257893) (lf 6936723447322287325198) (lf 15638257893) (lf 15638257893)) (node (lf 3260741) (lf 8560226107782356140102) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1351813) (lf 3359103) (lf 1351813) (lf 1351813)) (node (lf 15503581351) (lf 1144009971320127534) (lf 15503581351) (lf 15503581351)) (node (lf 7047159881) (lf 1022431475628900388) (lf 7047159881) (lf 7047159881)) (node (lf 1153052362330144976) (lf 891803990382395414) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 7527046280383705464964) (lf 13691314252) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 9371972912422530613306) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569875) (lf 140752723673156) (lf 14698569875) (lf 14698569875)) (node (lf 2072827) (lf 1153025968949411872) (lf 2072827) (lf 2072827))) (node (node (lf 5972893719) (lf 1026940570734198874) (lf 5972893719) (lf 5972893719)) (node (lf 93091568025198314593337380) (lf 1035953265466703950) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1144036915530088606) (lf 7969840193544191967244) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3277079) (lf 8560262124484747264048) (lf 3277079) (lf 3277079))) (node (node (lf 34636696870935) (lf 1134993975838146590) (lf 34636696870935) (lf 34636696870935)) (node (lf 16980091061) (lf 140752723230734) (lf 16980091061) (lf 16980091061)) (node (lf 1007727) (lf 999906878945787918) (lf 1007727) (lf 1007727)) (lf 3244369))) (node (node (node (lf 335889) (lf 86870479077406) (lf 335889) (lf 335889)) (node (lf 15637749927) (lf 125356405981236) (lf 15637749927) (lf 15637749927)) (node (lf 13758980291) (lf 1044959919260631078) (lf 13758980291) (lf 13758980291)) (node (lf 111830139851395718072385586) (lf 140750776483862) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1140973581) (lf 15435874309) (lf 1140973581) (lf 1140973581)) (node (lf 105015240155279) (lf 16912449614) (lf 105015240155279) (lf 105015240155279)) (node (lf 12618104419007622332438) (lf 124809469689944) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 14093884496544902529086) (lf 6789194542823244169252) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10404368998033136959498) (lf 1144039658738401380) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819308723) (lf 9372081014206750490710) (lf 12819308723) (lf 12819308723)) (node (lf 1876069) (lf 6936642382528994508814) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 999903583497863228) (lf 3260709) (lf 3260709))) (node (node (lf 999903581619609754) (lf 7527109346167288709164) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 17114325151) (lf 124804904730646) (lf 17114325151) (lf 17114325151)) (node (lf 1859755) (lf 122055722975252) (lf 1859755) (lf 1859755)) (lf 3391835)))) (node (node (node (node (lf 155659) (lf 3506535) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 9371981911925203976236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 918844288368394372) (lf 1022435873004388378) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1957999) (lf 1153029266679037972) (lf 1957999) (lf 1957999))) (node (node (lf 1646761) (lf 810743599498428462) (lf 1646761) (lf 1646761)) (node (lf 12550758539) (lf 12482936890) (lf 12550758539) (lf 12550758539)) (node (lf 13758931085) (lf 124809469427768) (lf 13758931085) (lf 13758931085)) (node (lf 2007269) (lf 7674692296060883664922) (lf 2007269) (lf 2007269))) (node (node (lf 7674638256168252850316) (lf 1035940073541779532) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 97318524526761) (lf 15301640288) (lf 97318524526761) (lf 97318524526761)) (node (lf 14564384921) (lf 1153002877862707212) (lf 14564384921) (lf 14564384921)) (node (lf 3547567) (lf 8560118003799113007142) (lf 3547567) (lf 3547567))) (node (node (lf 10805797013) (lf 837756397344473118) (lf 10805797013) (lf 10805797013)) (node (lf 34638710399003) (lf 1022408384273760268) (lf 34638710399003) (lf 34638710399003)) (node (lf 131407143297191) (lf 6936696425724523053070) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277113) (lf 140752388079678) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335435) (lf 3539315) (lf 1335435) (lf 1335435)) (node (lf 8412526037914533249156) (lf 139649654702126) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575462789254) (lf 138003608764448) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 17248936113) (lf 792721498568917014) (lf 17248936113) (lf 17248936113))) (node (node (lf 7453250302387237781643) (lf 98961684070407) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577765) (lf 1026922976333381690) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027432137) (lf 1022424880303865918) (lf 14027432137) (lf 14027432137)) (node (lf 17248755897) (lf 8560036935707285307424) (lf 17248755897) (lf 17248755897))) (node (node (lf 12147925139) (lf 9060483156) (lf 12147925139) (lf 12147925139)) (node (lf 1532083) (lf 1035940071327137868) (lf 1532083) (lf 1532083)) (node (lf 122610245001371) (lf 6936723446222775697420) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 7010609521500759752752) (lf 3244303) (lf 3244303))) (node (node (lf 1220749) (lf 918821191039942686) (lf 1220749) (lf 1220749)) (node (lf 9224227824150619963546) (lf 1022401787338113038) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1908965) (lf 6936768483318561112078) (lf 1908965) (lf 1908965)) (node (lf 3293511) (lf 140752388145222) (lf 3293511) (lf 3293511)))) (node (node (node (lf 319495) (lf 3473791) (lf 319495) (lf 319495)) (node (lf 3288670247) (lf 1144009971320225838) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 140752723410980) (lf 15638012103) (lf 15638012103)) (node (lf 1153052362061512880) (lf 122057602236438) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 81605370651179753903570950) (lf 688133) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34637904994319) (lf 119860458373196) (lf 34637904994319) (lf 34637904994319)) (node (lf 48933972254741) (lf 124809469542470) (lf 48933972254741) (lf 48933972254741)) (node (lf 2072701) (lf 1153029267484344352) (lf 2072701) (lf 2072701))) (node (node (lf 3825475609) (lf 1135026961925505114) (lf 3825475609) (lf 3825475609)) (node (lf 101716973740181) (lf 1026938369496236116) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287299617) (lf 999906878811570188) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195163) (lf 1153049059767681072) (lf 3195163) (lf 3195163))) (node (node (lf 10551816850382935736334) (lf 9371927861033094037534) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 34638576082975) (lf 1022408384810631188) (lf 34638576082975) (lf 34638576082975)) (node (lf 614443) (lf 1153035863346249742) (lf 614443) (lf 614443)) (lf 3424597))) (node (node (node (lf 598057) (lf 1144001175831429150) (lf 598057) (lf 598057)) (node (lf 12416589993) (lf 8043699249423435006004) (lf 12416589993) (lf 12416589993)) (node (lf 14698504331) (lf 1022420481317765168) (lf 14698504331) (lf 14698504331)) (node (lf 2007219) (lf 127558247841814) (lf 2007219) (lf 2007219))) (node (node (lf 2214731789) (lf 16912523388) (lf 2214731789) (lf 2214731789)) (node (lf 96218744414351) (lf 786516) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609976631495) (lf 140754334449752) (lf 122609976631495) (lf 122609976631495)) (node (lf 141304358887615) (lf 999895885305741348) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10671579283) (lf 1144052852273938439) (lf 10671579283) (lf 10671579283)) (node (lf 12752191666) (lf 9298185953719744233562) (lf 12752191666) (lf 12752191666)) (node (lf 107598678076773038304280612) (lf 720654007852515342) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227943) (lf 1153029269363392572) (lf 3227943) (lf 3227943))) (node (node (lf 1318945) (lf 11543412780) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 124806381305878) (lf 4765294659) (lf 4765294659)) (node (lf 9224444023323630321834) (lf 6493974571253223391252) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3539291)))) (node (node (node (node (lf 548883) (lf 3309929) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 102266258800686) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026932878649892996) (lf 140752723329050) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8523735119) (lf 999917874464882708) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812045835) (lf 963865986829303854) (lf 1812045835) (lf 1812045835)) (node (lf 33538393350181) (lf 125356808634426) (lf 33538393350181) (lf 33538393350181)) (node (lf 12322920481182758551622) (lf 140754334187576) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16443547829) (lf 1153025968546758682) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812127763) (lf 117656804573262) (lf 1812127763) (lf 1812127763)) (node (lf 11879702673) (lf 126459138850916) (lf 11879702673) (lf 11879702673)) (node (lf 1558312547387064346) (lf 6936669403027247153164) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3227913) (lf 7969840207837843128358) (lf 3227913) (lf 3227913))) (node (node (lf 12684845205) (lf 8412553054010376405022) (lf 12684845205) (lf 12684845205)) (node (lf 94905178115550791936065562) (lf 1022421578413490188) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1071983720075411622) (lf 999887087736193038) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440955) (lf 999913479639531588) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 10846892702916925472774) (lf 963865983540903982) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5436416071) (lf 1022408385884373028) (lf 5436416071) (lf 5436416071)) (node (lf 15906709681) (lf 882793492458504214) (lf 15906709681) (lf 15906709681))) (node (node (lf 9887797105876965343236) (lf 1144013270459334708) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130304812884133) (lf 1135009369000935482) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839167571) (lf 1044959920871243838) (lf 5839167571) (lf 5839167571)) (node (lf 140753864687800) (lf 7969786161343779700768) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 84023517438318590189256710) (lf 139647037456468) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824083) (lf 126450682986574) (lf 12550824083) (lf 12550824083)) (node (lf 2072781) (lf 7674638245168773726220) (lf 2072781) (lf 2072781)) (node (lf 3195157) (lf 1153024870511509552) (lf 3195157) (lf 3195157))) (node (node (lf 1302559) (lf 8486421095098641645598) (lf 1302559) (lf 1302559)) (node (lf 33539064504365) (lf 1022413881966198798) (lf 33539064504365) (lf 33539064504365)) (node (lf 15638241449) (lf 1153022669206519822) (lf 15638241449) (lf 15638241449)) (node (lf 3490125) (lf 1153049061915164752) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1630343) (lf 138547525812229) (lf 1630343) (lf 1630343)) (node (lf 3825541157) (lf 837768492375031860) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 1022420480646676518) (lf 14564335817) (lf 14564335817)) (node (lf 958547) (lf 936852081955274774) (lf 958547) (lf 958547))) (node (node (lf 96217938927759) (lf 14362402902) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943850287122169870) (lf 138552156323916) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308436063486623764) (lf 140754334302278) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1711436586065690684) (lf 1153035864554209312) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12416393365) (lf 126452897726560) (lf 12416393365) (lf 12416393365)) (node (lf 134702591025301) (lf 1144039658134208596) (lf 134702591025301) (lf 134702591025301)) (node (lf 1585320401054597152) (lf 999917873928011788) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522847) (lf 1153024871048380472) (lf 3522847) (lf 3522847))) (node (node (lf 122606352326799) (lf 8486529181489698734110) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325103) (lf 1022424877485293588) (lf 12819325103) (lf 12819325103)) (node (lf 2056429) (lf 140752387686414) (lf 2056429) (lf 2056429)) (lf 3424599))) (node (node (node (lf 1253511) (lf 918828887084204039) (lf 1253511) (lf 1253511)) (node (lf 1400875) (lf 963869282075787316) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 1022435874480783408) (lf 59928551661581) (lf 59928551661581)) (node (lf 1859795) (lf 7231844337501482516506) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 17046741118) (lf 5436088337) (lf 5436088337)) (node (lf 131404458745999) (lf 17046683732) (lf 131404458745999) (lf 131404458745999)) (node (lf 122060287959238) (lf 17181925598) (lf 122060287959238) (lf 122060287959238)) (node (lf 1153061709118554302) (lf 7969840206738331500580) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 12550627475) (lf 774706002963824670) (lf 12550627475) (lf 12550627475)) (node (lf 1515577) (lf 1144039658134208608) (lf 1515577) (lf 1515577)) (node (lf 134705543946405) (lf 882783596853772302) (lf 134705543946405) (lf 134705543946405)) (node (lf 3440941) (lf 999917877149237308) (lf 3440941) (lf 3440941))) (node (node (lf 10625756950164884619280) (lf 125355869110316) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13624729795) (lf 124808529051670) (lf 13624729795) (lf 13624729795)) (node (lf 8389501005) (lf 1153009475469443092) (lf 8389501005) (lf 8389501005)) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3506539) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044227608580) (lf 11677581358) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98530627489893313900199942) (lf 1022413883174158368) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2089199) (lf 720660604922314774) (lf 2089199) (lf 2089199))) (node (node (lf 10403029131) (lf 1135002772535476270) (lf 10403029131) (lf 10403029131)) (node (lf 90673421238059478307651620) (lf 918836583800078394) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523156041) (lf 1022431477239513148) (lf 44535523156041) (lf 44535523156041)) (node (lf 17248985321) (lf 1153035864151556122) (lf 17248985321) (lf 17248985321))) (node (node (lf 12013756563) (lf 126452897726542) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 139653412798566) (lf 1466419) (lf 1466419)) (node (lf 14967070931) (lf 7674566187574735667212) (lf 14967070931) (lf 14967070931)) (node (lf 3178765) (lf 1153030367398641702) (lf 3178765) (lf 3178765))) (node (node (lf 1548443) (lf 117658348077086) (lf 1548443) (lf 1548443)) (node (lf 105016045559963) (lf 1022435872064864268) (lf 105016045559963) (lf 105016045559963)) (node (lf 13282128667113555558440) (lf 7305649321597894688782) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3350935) (lf 140752388128836) (lf 3350935) (lf 3350935)))) (node (node (node (lf 303109) (lf 3441021) (lf 303109) (lf 303109)) (node (lf 11745435815) (lf 1135002771931119662) (lf 11745435815) (lf 11745435815)) (node (lf 5973286981) (lf 1130506871569350692) (lf 5973286981) (lf 5973286981)) (node (lf 17248886993) (lf 140748226035734) (lf 17248886993) (lf 17248886993))) (node (node (lf 13758472331) (lf 1135009369605242938) (lf 13758472331) (lf 13758472331)) (node (lf 8707709976289488486564) (lf 9298140900131284402234) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698602707) (lf 1022435875822960708) (lf 14698602707) (lf 14698602707)) (node (lf 1024123) (lf 7010609512704666730528) (lf 1024123) (lf 1024123))) (node (node (lf 1253401) (lf 1035945571099918422) (lf 1253401) (lf 1253401)) (node (lf 33538930286613) (lf 1135026961187029070) (lf 33538930286613) (lf 33538930286613)) (node (lf 140202699612319) (lf 999900281741705228) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326229) (lf 1153030368069730352) (lf 3326229) (lf 3326229))) (node (node (lf 18144022421519) (lf 1134993975838097438) (lf 18144022421519) (lf 18144022421519)) (node (lf 12685107381) (lf 1022431474152505358) (lf 12685107381) (lf 12685107381)) (node (lf 893027) (lf 1153024868229808142) (lf 893027) (lf 893027)) (lf 3457359))) (node (node (node (lf 335879) (lf 86870478929950) (lf 335879) (lf 335879)) (node (lf 7046897705) (lf 12080283700) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 1022425978204897318) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 122058541875222) (lf 974899) (lf 974899))) (node (node (lf 783705509597364358) (lf 1106016) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318524510351) (lf 14630469710) (lf 97318524510351) (lf 97318524510351)) (node (lf 65426915254343) (lf 138003609157712) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980484285) (lf 140752387833888) (lf 16980484285) (lf 16980484285))) (node (node (lf 14564139161) (lf 1035953267547095140) (lf 14564139161) (lf 14564139161)) (node (lf 9002857885867424759956) (lf 1144031961552781398) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1876195) (lf 1153049057351761932) (lf 1876195) (lf 1876195)) (node (lf 3277089) (lf 7231979464182001549372) (lf 3277089) (lf 3277089))) (node (node (lf 122608365592731) (lf 95669054717996) (lf 122608365592731) (lf 122608365592731)) (node (lf 140200551866543) (lf 138003608666132) (lf 140200551866543) (lf 140200551866543)) (node (lf 2056431) (lf 828743699054903316) (lf 2056431) (lf 2056431)) (lf 3227993))) (node (node (node (lf 1253509) (lf 981879285827190828) (lf 1253509) (lf 1253509)) (node (lf 11745468587) (lf 963869282075836468) (lf 11745468587) (lf 11745468587)) (node (lf 14027432139) (lf 140752723509296) (lf 14027432139) (lf 14027432139)) (node (lf 2007157) (lf 999889287564787738) (lf 2007157) (lf 2007157))) (node (node (lf 11879456911) (lf 112159246417996) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715651726) (lf 126458199326806) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48934106603545) (lf 6936615359831718608908) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249067261) (lf 1153025969217847332) (lf 17249067261) (lf 17249067261))) (node (node (lf 14698373275) (lf 9371720695450234617886) (lf 14698373275) (lf 14698373275)) (node (lf 1405154423310975000) (lf 9371981942711529554020) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1892455) (lf 5903651735997144842254) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 140752388063292) (lf 3211569) (lf 3211569))) (node (node (lf 10805829777) (lf 8043699245025388494892) (lf 10805829777) (lf 10805829777)) (node (lf 1613893) (lf 127558583386134) (lf 1613893) (lf 1613893)) (node (lf 2072813) (lf 6936723450620822208532) (lf 2072813) (lf 2072813)) (lf 3375461))))) (node (node (node (node (node (lf 155655) (lf 3408231) (lf 155655) (lf 155655)) (node (lf 11476967587) (lf 9371909854331165917228) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115943860034904068) (lf 1022420479841370138) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15906676909) (lf 999902481301864468) (lf 15906676909) (lf 15906676909))) (node (node (lf 1646737) (lf 1144008872278605868) (lf 1646737) (lf 1646737)) (node (lf 12550791339) (lf 9372080995515052818484) (lf 12550791339) (lf 12550791339)) (node (lf 114912724033677) (lf 1022425979412856888) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852564533) (lf 1153018271965249562) (lf 7852564533) (lf 7852564533))) (node (node (lf 11879587985) (lf 1026932874152804428) (lf 11879587985) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 126458467762266) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691792317210438467608) (lf 7231790286609372577804) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3293443) (lf 7969786164642314584102) (lf 3293443) (lf 3293443))) (node (node (lf 120409073901723) (lf 8486313008707584557086) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622761) (lf 1022401787203895308) (lf 12416622761) (lf 12416622761)) (node (lf 131407277777095) (lf 999883789201260558) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473717) (lf 1153035866567475262) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 125356003328046) (lf 125906229502117) (lf 125906229502117)) (node (lf 963880284776317062) (lf 1022431475360464928) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 17248936169) (lf 122056125661206) (lf 17248936169) (lf 17248936169))) (node (node (lf 13624270987) (lf 12080021511) (lf 13624270987) (lf 13624270987)) (node (lf 103915460059301) (lf 9371864826031473524794) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396576851988690042896) (lf 1130531062436134972) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16443449529) (lf 6493992592248802672672) (lf 16443449529) (lf 16443449529))) (node (node (lf 10182981044251920580612) (lf 117656804573268) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12550840499) (lf 9298140910026889052236) (lf 12550840499) (lf 12550840499)) (node (lf 14698504347) (lf 7969732107153134878732) (lf 14698504347) (lf 14698504347)) (node (lf 3326221) (lf 140752387883046) (lf 3326221) (lf 3326221))) (node (node (lf 1319053) (lf 138549069316126) (lf 1319053) (lf 1319053)) (node (lf 105015911211163) (lf 140754333827084) (lf 105015911211163) (lf 105015911211163)) (node (lf 1908967) (lf 7305658328797149446158) (lf 1908967) (lf 1908967)) (node (lf 3342661) (lf 999917877820325958) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1613957) (lf 3383707) (lf 1613957) (lf 1613957)) (node (lf 8486285992611741450374) (lf 963865984212058158) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 1022435873675477028) (lf 13490512069) (lf 13490512069)) (node (lf 1153052362330144944) (lf 122056931065878) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1171471) (lf 638981) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 13690847308) (lf 1433647) (lf 1433647)) (node (lf 981902380672499858) (lf 140754334285892) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2089211) (lf 7674728328156437577760) (lf 2089211) (lf 2089211))) (node (node (lf 2214797333) (lf 1026940570868416602) (lf 2214797333) (lf 2214797333)) (node (lf 93091568025196665124454420) (lf 1135032458745249870) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 139652943790238) (lf 999902480764993548) (lf 139652943790238) (lf 139652943790238)) (node (lf 3293463) (lf 1153040263674527792) (lf 3293463) (lf 3293463))) (node (node (lf 34636696870927) (lf 981871586628550686) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091053) (lf 140754333843470) (lf 16980091053) (lf 16980091053)) (node (lf 909387) (lf 1153029266276384782) (lf 909387) (lf 909387)) (lf 3260753))) (node (node (node (lf 598033) (lf 1026907585519583262) (lf 598033) (lf 598033)) (node (lf 11879653541) (lf 126455917625396) (lf 11879653541) (lf 11879653541)) (node (lf 14698520779) (lf 140752723427366) (lf 14698520779) (lf 14698520779)) (node (lf 2056437) (lf 122059749982230) (lf 2056437) (lf 2056437))) (node (node (lf 2214731791) (lf 15436128358) (lf 2214731791) (lf 2214731791)) (node (lf 131404458762415) (lf 17046683726) (lf 131404458762415) (lf 131404458762415)) (node (lf 122610110882003) (lf 138003609223256) (lf 122610110882003) (lf 122610110882003)) (node (lf 1720444884832141374) (lf 7010555471708161441828) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10404369013426501148690) (lf 1135033558861054054) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12416606375) (lf 1026940568519573594) (lf 12416606375) (lf 12416606375)) (node (lf 59930430971941) (lf 999880490666328078) (lf 59930430971941) (lf 59930430971941)) (node (lf 3309861) (lf 8560145037491505184828) (lf 3309861) (lf 3309861))) (node (node (lf 8191210140627843104910) (lf 9371783753541599313964) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200551768223) (lf 124805307432982) (lf 140200551768223) (lf 140200551768223)) (node (lf 2056395) (lf 140747420647444) (lf 2056395) (lf 2056395)) (lf 3440987)))) (node (node (node (node (lf 286731) (lf 3178857) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 98967723868206) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 124809469181978) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523735143) (lf 999907978860085268) (lf 8523735143) (lf 8523735143))) (node (node (lf 7379454317793767374980) (lf 11678031918) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 6862972516324592599178) (lf 117660227125306) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15906480269) (lf 138003608961080) (lf 15906480269) (lf 15906480269)) (node (lf 2007221) (lf 999902481704517658) (lf 2007221) (lf 2007221))) (node (node (lf 1204243) (lf 1135019265344110668) (lf 1204243) (lf 1204243)) (node (lf 97318524526737) (lf 15435874400) (lf 97318524526737) (lf 97318524526737)) (node (lf 119311374549144) (lf 846753699786309644) (lf 119311374549144) (lf 119311374549144)) (node (lf 3383707) (lf 1153022670817132582) (lf 3383707) (lf 3383707))) (node (node (lf 10805797005) (lf 837756397747126302) (lf 10805797005) (lf 10805797005)) (node (lf 94905178124558541550665770) (lf 1022413881831981068) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1071984270166999238) (lf 7010483402019495477262) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3309881) (lf 999907982081310788) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 9298077843139431333934) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 1044959918857977888) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040730801) (lf 828750296124751894) (lf 16040730801) (lf 16040730801))) (node (node (lf 1155085) (lf 98962489376775) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 1144016568389845050) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027432081) (lf 1022431477373730878) (lf 14027432081) (lf 14027432081)) (node (lf 15638143161) (lf 1153012774809681952) (lf 15638143161) (lf 15638143161))) (node (node (lf 12147957909) (lf 125353386082388) (lf 12147957909) (lf 12147957909)) (node (lf 1466531) (lf 1144026463994642508) (lf 1466531) (lf 1466531)) (node (lf 9224371956382669815962) (lf 999890386136907788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260687) (lf 7674692308155511570480) (lf 3260687) (lf 3260687))) (node (node (lf 1548437) (lf 8043699237328807100446) (lf 1548437) (lf 1548437)) (node (lf 9224218816401005428890) (lf 1022405085873045518) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15638241481) (lf 999895883829346318) (lf 15638241481) (lf 15638241481)) (node (lf 3342663) (lf 999917878491414608) (lf 3342663) (lf 3342663)))) (node (node (node (lf 581639) (lf 3506559) (lf 581639) (lf 581639)) (node (lf 3825541159) (lf 9371972905825460846638) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 140754334023716) (lf 14027399365) (lf 14027399365)) (node (lf 1153051262549885104) (lf 140749299908630) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 81605370723245044590043142) (lf 1089620) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 34637770743823) (lf 13690994764) (lf 34637770743823) (lf 34637770743823)) (node (lf 64327403610133) (lf 138003609075782) (lf 64327403610133) (lf 64327403610133)) (node (lf 1711436586065756268) (lf 1153030366995988512) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5972959257) (lf 1144034161180262490) (lf 5972959257) (lf 5972959257)) (node (lf 103915996995749) (lf 1135024762163740756) (lf 103915996995749) (lf 103915996995749)) (node (lf 193520556769360) (lf 1153029266142167052) (lf 193520556769360) (lf 193520556769360)) (node (lf 3244315) (lf 7010609525898806263864) (lf 3244315) (lf 3244315))) (node (node (lf 105014166282395) (lf 1026907583170740254) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216705583) (lf 1022413882368851988) (lf 69823216705583) (lf 69823216705583)) (node (lf 109412288176133264657432618) (lf 999917874062229518) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473749))) (node (node (node (lf 79791760605869320014184452) (lf 810742494416699399) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15637815465) (lf 9298077846437966217268) (lf 15637815465) (lf 15637815465)) (node (lf 981896882577490058) (lf 1022424879364341808) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056419) (lf 17181687830) (lf 2056419) (lf 2056419))) (node (node (lf 3288473613) (lf 16912449543) (lf 3288473613) (lf 3288473613)) (node (lf 105015105904783) (lf 15301640276) (lf 105015105904783) (lf 105015105904783)) (node (lf 999917878962176198) (lf 127558584352872) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 141304358756543) (lf 1153018272636338212) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10671579275) (lf 1144052852877934716) (lf 10671579275) (lf 10671579275)) (node (lf 12349489318) (lf 9371972930014716657754) (lf 12349489318) (lf 12349489318)) (node (lf 107598678076771388835266596) (lf 747675606019391502) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260711) (lf 1153030368875036732) (lf 3260711) (lf 3260711))) (node (node (lf 53328528793625) (lf 117659287601196) (lf 53328528793625) (lf 53328528793625)) (node (lf 13356277955) (lf 124807186710550) (lf 13356277955) (lf 13356277955)) (node (lf 8389501029) (lf 6789122476433113088020) (lf 8389501029) (lf 8389501029)) (lf 3318163)))) (node (node (node (node (lf 548899) (lf 3359083) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 7527109347266800336942) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 140754333941786) (lf 1630279) (lf 1630279)) (node (lf 8523735087) (lf 1153040261795479572) (lf 8523735087) (lf 8523735087))) (node (node (lf 2885787659) (lf 981880385338818606) (lf 2885787659) (lf 2885787659)) (node (lf 26941055082509) (lf 126456320278586) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920481182758551566) (lf 1130507972691607612) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523800679) (lf 7969876230037792391194) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 119855827861582) (lf 10403094675) (lf 10403094675)) (node (lf 11879686313) (lf 138553766936676) (lf 11879686313) (lf 11879686313)) (node (lf 1558312547386998810) (lf 999883789067042828) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3260681) (lf 8560136018197622521894) (lf 3260681) (lf 3260681))) (node (node (lf 1269909) (lf 112160789856286) (lf 1269909) (lf 1269909)) (node (lf 94905178124557991190806554) (lf 1022424876948422668) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1908841) (lf 1153009475066789902) (lf 1908841) (lf 1908841)) (node (lf 3473723) (lf 8560226106682844512324) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144904496058220550) (lf 95663954706478) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973286983) (lf 1022413883442593828) (lf 5973286983) (lf 5973286983)) (node (lf 17248919761) (lf 936836688792256534) (lf 17248919761) (lf 17248919761))) (node (node (lf 81000834017446539126980612) (lf 12483338298) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 1144016568389894202) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 140754334236734) (lf 6107603027) (lf 6107603027)) (node (lf 134155989614776) (lf 999895885037305888) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 10256777027746147745798) (lf 981902375571374166) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1482805) (lf 139646433132622) (lf 1482805) (lf 1482805)) (node (lf 16913219788) (lf 7969786150348663422988) (lf 16913219788) (lf 16913219788)) (node (lf 3227925) (lf 999903582692556848) (lf 3227925) (lf 3227925))) (node (node (lf 18144022454295) (lf 9298077834343338311710) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570860085) (lf 1022420479036063758) (lf 68723570860085) (lf 68723570860085)) (node (lf 1908937) (lf 7010609502809062080526) (lf 1908937) (lf 1908937)) (node (lf 3359055) (lf 140752388292696) (lf 3359055) (lf 3359055)))) (node (node (node (lf 57349) (lf 783713205641134110) (lf 57349) (lf 57349)) (node (lf 7046766629) (lf 9371783757939645825076) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 1130506871703568422) (lf 15638077641) (lf 15638077641)) (node (lf 958515) (lf 972880879511109654) (lf 958515) (lf 958515))) (node (node (lf 96217938911371) (lf 14630469637) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943849737030778894) (lf 139651667968076) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544308434414017740820) (lf 972891875365814352) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14020088513050675347516) (lf 999917875270189088) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14563877013) (lf 138546787385351) (lf 14563877013) (lf 14563877013)) (node (lf 103915996881045) (lf 1144040757645852756) (lf 103915996881045) (lf 103915996881045)) (node (lf 1585320401054597152) (lf 1153040261258608652) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178785) (lf 999917876880801848) (lf 3178785) (lf 3178785))) (node (node (lf 122608365609119) (lf 9298185920734395400222) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819325087) (lf 1022431474555158548) (lf 12819325087) (lf 12819325087)) (node (lf 1941707) (lf 1153049057485979662) (lf 1941707) (lf 1941707)) (lf 3490135))) (node (node (node (lf 1384583) (lf 94566926106668) (lf 1384583) (lf 1384583)) (node (lf 3154485291) (lf 1026919677798498356) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531386436) (lf 138003608895536) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859763) (lf 7674566195271317061658) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 17046683655) (lf 5436219409) (lf 5436219409)) (node (lf 7010555477762724118670) (lf 119861129461846) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122060220809414) (lf 140753059471464) (lf 122060220809414) (lf 122060220809414)) (node (lf 1153061709118423230) (lf 999902482375606308) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 14698111123) (lf 8043555122140730982430) (lf 14698111123) (lf 14698111123)) (node (lf 1405154423310975000) (lf 1144040757645852768) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9003074085041039229124) (lf 936826793187524622) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457325) (lf 8560262131081817030716) (lf 3457325) (lf 3457325))) (node (node (lf 10625756950164884619280) (lf 126455380754476) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14161600707) (lf 124809065988118) (lf 14161600707) (lf 14161600707)) (node (lf 8389500973) (lf 6493992585651732906004) (lf 8389500973) (lf 8389500973)) (lf 3473761)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 11677630510) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 1022418281220735008) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958063) (lf 846761396367736854) (lf 1958063) (lf 1958063))) (node (node (lf 11476770955) (lf 1135002772669693998) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238059478307651596) (lf 918836584202731578) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750412365) (lf 1022435875286089788) (lf 53331750412365) (lf 53331750412365)) (node (lf 17248985305) (lf 999917874867535898) (lf 17248985305) (lf 17248985305))) (node (node (lf 14161240211) (lf 138547391594574) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 139654889193596) (lf 3959857203) (lf 3959857203)) (node (lf 14967070923) (lf 999887087601975308) (lf 14967070923) (lf 14967070923)) (node (lf 3195149) (lf 999913477626265638) (lf 3195149) (lf 3195149))) (node (node (lf 10805747853) (lf 119857371365406) (lf 10805747853) (lf 10805747853)) (node (lf 103916399648939) (lf 124809469067276) (lf 103916399648939) (lf 103916399648939)) (node (lf 1621353597059530792) (lf 999889286759481358) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3547567) (lf 1153049061109858372) (lf 3547567) (lf 3547567)))) (node (node (node (lf 565253) (lf 3473789) (lf 565253) (lf 565253)) (node (lf 15503532199) (lf 1144009971320078382) (lf 15503532199) (lf 15503532199)) (node (lf 7047028805) (lf 1022421580024102948) (lf 7047028805) (lf 7047028805)) (node (lf 17248886961) (lf 846766893925957654) (lf 17248886961) (lf 17248886961))) (node (node (lf 11611021453) (lf 1144016568994218042) (lf 11611021453) (lf 11611021453)) (node (lf 8707655931444491223180) (lf 9371927876426256826426) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134467) (lf 124809469526084) (lf 14430134467) (lf 14430134467)) (node (lf 1040507) (lf 999902482107170848) (lf 1040507) (lf 1040507))) (node (node (lf 1677910037) (lf 1135024762902249558) (lf 1677910037) (lf 1677910037)) (node (lf 31339638464533) (lf 1144034160575987790) (lf 31339638464533) (lf 31339638464533)) (node (lf 140202699579551) (lf 1153022669072302092) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162391) (lf 999913478297354288) (lf 3162391) (lf 3162391))) (node (node (lf 34636831121431) (lf 1144001175227056158) (lf 34636831121431) (lf 34636831121431)) (node (lf 12685107373) (lf 1022435872199081998) (lf 12685107373) (lf 12685107373)) (node (lf 893003) (lf 7674701296663068655630) (lf 893003) (lf 893003)) (lf 3490127))) (node (node (node (lf 598023) (lf 86870478979102) (lf 598023) (lf 598023)) (node (lf 11342766245) (lf 117659824472116) (lf 11342766245) (lf 11342766245)) (node (lf 5302231115) (lf 1022431475763118118) (lf 5302231115) (lf 5302231115)) (node (lf 811091) (lf 140750239547414) (lf 811091) (lf 811091))) (node (node (lf 783713206245908614) (lf 15301640197) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 105015240155303) (lf 786510) (lf 105015240155303) (lf 105015240155303)) (node (lf 48934106488855) (lf 1044959922079203408) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445872513900345131196) (lf 6936723459416915230756) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269787) (lf 1035953267681312868) (lf 1269787) (lf 1269787)) (node (lf 9002839869819446395028) (lf 9298185951520720978006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1892579) (lf 666610811652964366) (lf 1892579) (lf 1892579)) (node (lf 3293473) (lf 7305766440476973973564) (lf 3293473) (lf 3293473))) (node (node (lf 122608365592719) (lf 98967589650476) (lf 122608365592719) (lf 122608365592719)) (node (lf 140200551866527) (lf 1044959918052671508) (lf 140200551866527) (lf 140200551866527)) (node (lf 1958091) (lf 846758097832820756) (lf 1958091) (lf 1958091)) (lf 3277145))) (node (node (node (lf 1384581) (lf 94564442800135) (lf 1384581) (lf 1384581)) (node (lf 11611234467) (lf 1026919677798547508) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082829) (lf 140749300523056) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389566565) (lf 1153011674895384602) (lf 8389566565) (lf 8389566565))) (node (node (lf 14026940559) (lf 963882479503720524) (lf 14026940559) (lf 14026940559)) (node (lf 8781505959783715618958) (lf 138552827412566) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53332287348809) (lf 7674485122781442850828) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105599) (lf 1153029267752779812) (lf 2105599) (lf 2105599))) (node (node (lf 102815008776339) (lf 95668115193886) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622745) (lf 9372081021903331885156) (lf 12416622745) (lf 12416622745)) (node (lf 57731273252903) (lf 6936669404126758780942) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244337) (lf 1153049060572987452) (lf 3244337) (lf 3244337))) (node (node (lf 88521290481808) (lf 9371864818334892130348) (lf 88521290481808) (lf 88521290481808)) (node (lf 55531042086981) (lf 17181925398) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941709) (lf 1153018271562596372) (lf 1941709) (lf 1941709)) (lf 3424613))))) (node (node (node (node (node (lf 286727) (lf 3424615) (lf 286727) (lf 286727)) (node (lf 12013838499) (lf 9371927868729675431980) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 1022424877887946778) (lf 125907840311491) (lf 125907840311491)) (node (lf 16980484269) (lf 1153024868632461332) (lf 16980484269) (lf 16980484269))) (node (node (lf 1384601) (lf 1144008871808172039) (lf 1384601) (lf 1384601)) (node (lf 11745452171) (lf 112162668904506) (lf 11745452171) (lf 11745452171)) (node (lf 14027432077) (lf 1022431476971077688) (lf 14027432077) (lf 14027432077)) (node (lf 7852433461) (lf 999900282681229338) (lf 7852433461) (lf 7852433461))) (node (node (lf 14027071633) (lf 1026932871938015239) (lf 14027071633) (lf 14027071633)) (node (lf 1369121227842846736) (lf 138553095848026) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12691792317210304249880) (lf 7674512144379207122956) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3416479) (lf 8560081975002093977638) (lf 3416479) (lf 3416479))) (node (node (lf 120409073868947) (lf 102265185058846) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416622745) (lf 1022405085738827788) (lf 12416622745) (lf 12416622745)) (node (lf 131407277777063) (lf 1153006176531857422) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211577) (lf 999917877283455038) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597575) (lf 3473779) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 126455514972206) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035937878814244998) (lf 1022435873407041568) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927441) (lf 140747823333398) (lf 16040927441) (lf 16040927441))) (node (node (lf 11476885643) (lf 12080701492) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511141) (lf 102260219166778) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396644407632502259728) (lf 140752723607612) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17248887001) (lf 999889287967440928) (lf 17248887001) (lf 17248887001))) (node (node (lf 83418980840614172431630340) (lf 119855827861588) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12148170915) (lf 9371927886321861476428) (lf 12148170915) (lf 12148170915)) (node (lf 122610245066955) (lf 999889286625263628) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 8560118009296671146032) (lf 3162383) (lf 3162383))) (node (node (lf 1548449) (lf 139648580960286) (lf 1548449) (lf 1548449)) (node (lf 9224227824150620029098) (lf 1022398488803180558) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638257865) (lf 999890386271125518) (lf 15638257865) (lf 15638257865)) (node (lf 3162439) (lf 8560262136579375169606) (lf 3162439) (lf 3162439)))) (node (node (node (lf 122887) (lf 3408255) (lf 122887) (lf 122887)) (node (lf 1384489) (lf 9298122879135705120814) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 124809469263908) (lf 14027399367) (lf 14027399367)) (node (lf 1071986469257216176) (lf 140748628738070) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 43433863667727) (lf 1089614) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637904994343) (lf 13690896460) (lf 34637904994343) (lf 34637904994343)) (node (lf 48933972369429) (lf 1022431477910601798) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056411) (lf 999906880153747488) (lf 2056411) (lf 2056411))) (node (node (lf 3825410069) (lf 1035947770123173978) (lf 3825410069) (lf 3825410069)) (node (lf 93091568025198314593222676) (lf 1144039658134208590) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 139652943757470) (lf 1153024868095590412) (lf 139652943757470) (lf 139652943757470)) (node (lf 3326231) (lf 1044957171152650288) (lf 3326231) (lf 3326231))) (node (node (lf 34636696838159) (lf 8412697169198452523038) (lf 34636696838159) (lf 34636696838159)) (node (lf 1135011022429913260) (lf 1022405086275698708) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 909355) (lf 1153030365788028942) (lf 909355) (lf 909355)) (lf 3342673))) (node (node (node (lf 335897) (lf 1134993976576671774) (lf 335897) (lf 335897)) (node (lf 12416524453) (lf 138550545711156) (lf 12416524453) (lf 12416524453)) (node (lf 13758980235) (lf 140754334040102) (lf 13758980235) (lf 13758980235)) (node (lf 2007267) (lf 140751447654422) (lf 2007267) (lf 2007267))) (node (node (lf 3288473615) (lf 15436144742) (lf 3288473615) (lf 3288473615)) (node (lf 131403519221903) (lf 14362001492) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311441748167) (lf 1044959922616074328) (lf 119311441748167) (lf 119311441748167)) (node (lf 1720444884832075838) (lf 7231916400593078714404) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10404369013426501148682) (lf 1135033558995271782) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819308711) (lf 1135026961187078234) (lf 12819308711) (lf 12819308711)) (node (lf 57731139018789) (lf 1153002877996924942) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162407) (lf 1153025970828460092) (lf 3162407) (lf 3162407))) (node (node (lf 999903581619609742) (lf 112161729380396) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1144019321196232862) (lf 124805575901206) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 2056363) (lf 5903651739295679725588) (lf 2056363) (lf 2056363)) (lf 3473755)))) (node (node (node (node (lf 548875) (lf 3211625) (lf 548875) (lf 548875)) (node (lf 55528894308389) (lf 810743595673223214) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026930679425286276) (lf 138003608715290) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927759) (lf 999913476418306068) (lf 7449927759) (lf 7449927759))) (node (node (lf 1138699) (lf 11678048302) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 119859250413626) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 1044959920468590648) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980549861) (lf 1153024869035114522) (lf 16980549861) (lf 16980549861))) (node (node (lf 1543675923) (lf 1144026464598868044) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 16912449632) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 122055186104332) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 7010609516003201613862) (lf 3178761) (lf 3178761))) (node (node (lf 1319067) (lf 8043618172535514284062) (lf 1319067) (lf 1319067)) (node (lf 94905178124558541550665754) (lf 1022418279878557708) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1071984270166999206) (lf 7231844330904412749838) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3359035) (lf 1153030369411907652) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855876) (lf 9371864819434403758126) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1646665) (lf 140752723378208) (lf 1646665) (lf 1646665)) (node (lf 17248919785) (lf 846764694902669334) (lf 17248919785) (lf 17248919785))) (node (node (lf 42334217707533) (lf 1035926877187244039) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304812916909) (lf 963872580610719802) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912656949392) (lf 124809469476926) (lf 114912656949392) (lf 114912656949392)) (node (lf 140753864818904) (lf 7231916398394055458848) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 810731505810817156) (lf 126452897726548) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466515) (lf 9372081008709192351820) (lf 1466515) (lf 1466515)) (node (lf 1794253) (lf 6936768482219049484300) (lf 1794253) (lf 1794253)) (node (lf 3326223) (lf 7969840213335401267248) (lf 3326223) (lf 3326223))) (node (node (lf 1548429) (lf 918821191845249054) (lf 1548429) (lf 1548429)) (node (lf 9224227823600260169882) (lf 1022407284896333838) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241449) (lf 1153018271159943182) (lf 15638241449) (lf 15638241449)) (node (lf 3375437) (lf 8560262142076933308496) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1171591) (lf 3539327) (lf 1171591) (lf 1171591)) (node (lf 7046766631) (lf 9372080992216517935150) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 1022413883576811558) (lf 14564270277) (lf 14564270277)) (node (lf 974965) (lf 122058139172886) (lf 974965) (lf 974965))) (node (node (lf 81605370723245044522893318) (lf 688135) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 34637770711055) (lf 125358016593996) (lf 34637770711055) (lf 34637770711055)) (node (lf 12544308436063486623812) (lf 1044959921408114758) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 14020088513050675347516) (lf 999913477223612448) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5973155865) (lf 125351037239303) (lf 5973155865) (lf 5973155865)) (node (lf 103916265447589) (lf 1144031961552699476) (lf 103916265447589) (lf 103916265447589)) (node (lf 193520556769312) (lf 999913475881435148) (lf 193520556769312) (lf 193520556769312)) (node (lf 3277083) (lf 7674692312553558081592) (lf 3277083) (lf 3277083))) (node (node (lf 122606352326811) (lf 1134993975838244894) (lf 122606352326811) (lf 122606352326811)) (node (lf 69823216705567) (lf 1022418280415428628) (lf 69823216705567) (lf 69823216705567)) (node (lf 1958125) (lf 1153040261392826382) (lf 1958125) (lf 1958125)) (lf 3490133))) (node (node (node (lf 1106053) (lf 11543814188) (lf 1106053) (lf 1106053)) (node (lf 15637881001) (lf 9371864822732938641460) (lf 15637881001) (lf 15637881001)) (node (lf 1679437) (lf 1022425978875985968) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 6936696432321592819738) (lf 2056403) (lf 2056403))) (node (node (lf 5435957261) (lf 16912539772) (lf 5435957261) (lf 5435957261)) (node (lf 105015105872015) (lf 15435874388) (lf 105015105872015) (lf 105015105872015)) (node (lf 122060287959250) (lf 138004280361064) (lf 122060287959250) (lf 122060287959250)) (node (lf 140203773386943) (lf 7010609514903689986084) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12550660251) (lf 6420241643651337650206) (lf 12550660251) (lf 12550660251)) (node (lf 12752191654) (lf 9371981937213971415130) (lf 12752191654) (lf 12752191654)) (node (lf 130307766132901) (lf 846754799297937422) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309863) (lf 999913479102660668) (lf 3309863) (lf 3309863))) (node (node (lf 53328528793617) (lf 119858310889516) (lf 53328528793617) (lf 53328528793617)) (node (lf 13624713411) (lf 124807723646998) (lf 13624713411) (lf 13624713411)) (node (lf 7315693645) (lf 7969714097152671875092) (lf 7315693645) (lf 7315693645)) (lf 3375457)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391851) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 9371783754641110941742) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687899719) (lf 1022407286104293408) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449731119) (lf 1044957169273602068) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812062219) (lf 95666572099630) (lf 1812062219) (lf 1812062219)) (node (lf 33538393350157) (lf 138550948364346) (lf 33538393350157) (lf 33538393350157)) (node (lf 12322920480632667160590) (lf 1022424880169648188) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523800663) (lf 1153029267081691162) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 9060483150) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 139653278580836) (lf 11879686289) (lf 11879686289)) (node (lf 12765696388194831515674) (lf 6051252709085342334988) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293449) (lf 1153024869840420902) (lf 3293449) (lf 3293449))) (node (node (lf 12684845197) (lf 10603839518) (lf 12684845197) (lf 12684845197)) (node (lf 105016045559987) (lf 1022425976460066828) (lf 105016045559987) (lf 105016045559987)) (node (lf 57731273498697) (lf 6125057700878335901710) (lf 57731273498697) (lf 57731273498697)) (node (lf 3506491) (lf 8560262135479863541828) (lf 3506491) (lf 3506491)))) (node (node (node (lf 106501) (lf 3391869) (lf 106501) (lf 106501)) (node (lf 10847144907794660253702) (lf 1026916379263615022) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7047028807) (lf 1022418281489170468) (lf 7047028807) (lf 7047028807)) (node (lf 17248919729) (lf 972865486348091414) (lf 17248919729) (lf 17248919729))) (node (node (lf 9887797121270329483268) (lf 12483354682) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 130304812884109) (lf 9371909862027747311674) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107619411) (lf 1022425980218163268) (lf 6107619411) (lf 6107619411)) (node (lf 140753059381432) (lf 1153018272367902752) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 10256777031044749778950) (lf 117656804655190) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 33538661834773) (lf 1135024762163740750) (lf 33538661834773) (lf 33538661834773)) (node (lf 140202699612375) (lf 999895883695128588) (lf 140202699612375) (lf 140202699612375)) (node (lf 3277077) (lf 1153025970023153712) (lf 3277077) (lf 3277077))) (node (node (lf 18144022454287) (lf 86867056377886) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860077) (lf 1022424877082640398) (lf 68723570860077) (lf 68723570860077)) (node (lf 1908905) (lf 7674692289463813898254) (lf 1908905) (lf 1908905)) (node (lf 3408207) (lf 140753059430504) (lf 3408207) (lf 3408207)))) (node (node (node (lf 139271) (lf 10604290078) (lf 139271) (lf 139271)) (node (lf 3825606697) (lf 112162266251316) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 1022421580158320678) (lf 15638143177) (lf 15638143177)) (node (lf 974947) (lf 122058407641110) (lf 974947) (lf 974947))) (node (node (lf 6420178585566483398790) (lf 14630469639) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524510375) (lf 688206) (lf 97318524510375) (lf 97318524510375)) (node (lf 12544308436063486509076) (lf 1022435876628267088) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1711436585663037500) (lf 1153040262600785952) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12416458905) (lf 138547525812320) (lf 12416458905) (lf 12416458905)) (node (lf 6936804533563976614036) (lf 1144052852273938516) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 827491) (lf 1044957168736731148) (lf 827491) (lf 827491)) (node (lf 3211553) (lf 1044957171689521208) (lf 3211553) (lf 3211553))) (node (node (lf 105014032031887) (lf 9298194927933650157598) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 1022435872601735188) (lf 17114325179) (lf 17114325179)) (node (lf 1941675) (lf 693635708220522516) (lf 1941675) (lf 1941675)) (lf 3178841))) (node (node (node (lf 1646727) (lf 94567060373548) (lf 1646727) (lf 1646727)) (node (lf 3959791659) (lf 1035926877187457076) (lf 3959791659) (lf 3959791659)) (node (lf 12249124497688531386380) (lf 1044959919931719728) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1728691) (lf 999887088541499418) (lf 1728691) (lf 1728691))) (node (node (lf 9731956877) (lf 17046757502) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959783715651750) (lf 14362083414) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777753) (lf 140754334580840) (lf 1777753) (lf 1777753)) (node (lf 1148555359906676926) (lf 8560136017098110894116) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12550627467) (lf 774706003769131038) (lf 12550627467) (lf 12550627467)) (node (lf 1405154423310975000) (lf 1144052852273938528) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9003074085041039229092) (lf 122055320322062) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457327) (lf 1153040264479834172) (lf 3457327) (lf 3457327))) (node (node (lf 1297089471455625232) (lf 138550008840236) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14161633475) (lf 15235530774) (lf 14161633475) (lf 14161633475)) (node (lf 7315497005) (lf 7231862348601457147924) (lf 7315497005) (lf 7315497005)) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 117659421818926) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821732469624815622) (lf 1022420480244023328) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114718439) (lf 855768595756695574) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624254603) (lf 1144009971924451374) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238057828838834188) (lf 8043699252721969889338) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750412361) (lf 124809469460540) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248985273) (lf 1153040262198132762) (lf 17248985273) (lf 17248985273))) (node (node (lf 945853788618653843) (lf 138547525812302) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 3557187603) (lf 1144026463994495052) (lf 3557187603) (lf 3557187603)) (node (lf 14967070875) (lf 1153009474932572172) (lf 14967070875) (lf 14967070875)) (node (lf 3244301) (lf 1153035864956862502) (lf 3244301) (lf 3244301))) (node (node (lf 12684894357) (lf 10603986974) (lf 12684894357) (lf 12684894357)) (node (lf 103916399583387) (lf 138003608600588) (lf 103916399583387) (lf 103916399583387)) (node (lf 1621353596925313064) (lf 8560027918612425900046) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3195205) (lf 7969930297422576746566) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1155205) (lf 3506557) (lf 1155205) (lf 1155205)) (node (lf 11745419427) (lf 963865983540953134) (lf 11745419427) (lf 11745419427)) (node (lf 5973352521) (lf 1022424878559035428) (lf 5973352521) (lf 5973352521)) (node (lf 15638077617) (lf 122056796831766) (lf 15638077617) (lf 15638077617))) (node (node (lf 13758505101) (lf 13690830853) (lf 13758505101) (lf 13758505101)) (node (lf 8707709976289488486540) (lf 1144016568389992506) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134419) (lf 138003609059396) (lf 14430134419) (lf 14430134419)) (node (lf 1007707) (lf 1153024869437767712) (lf 1007707) (lf 1007707))) (node (node (lf 2214797335) (lf 1144031962157006934) (lf 2214797335) (lf 2214797335)) (node (lf 33538661720085) (lf 126450683084878) (lf 33538661720085) (lf 33538661720085)) (node (lf 139652943790294) (lf 7010609501709550452748) (lf 139652943790294) (lf 139652943790294)) (node (lf 3211543) (lf 1153035865627951152) (lf 3211543) (lf 3211543))) (node (node (lf 34636831121423) (lf 981871586225848350) (lf 34636831121423) (lf 34636831121423)) (node (lf 16980091067) (lf 138003608616974) (lf 16980091067) (lf 16980091067)) (node (lf 892971) (lf 999903580410855438) (lf 892971) (lf 892971)) (lf 3539279))) (node (node (node (lf 335877) (lf 963857190736281630) (lf 335877) (lf 335877)) (node (lf 11879653543) (lf 119858847760436) (lf 11879653543) (lf 11879653543)) (node (lf 6107537483) (lf 124809469280294) (lf 6107537483) (lf 6107537483)) (node (lf 811059) (lf 122058944577558) (lf 811059) (lf 811059))) (node (node (lf 783713206178758790) (lf 15301910628) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318524477583) (lf 15301640270) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104419557713788998) (lf 140752723771472) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2089087) (lf 8560036937906308562980) (lf 2089087) (lf 2089087))) (node (node (lf 50031738740763) (lf 1135032459483644004) (lf 50031738740763) (lf 50031738740763)) (node (lf 9002857884217955877012) (lf 9371972927815693402198) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1859779) (lf 5682263785514463297550) (lf 1859779) (lf 1859779)) (node (lf 3195173) (lf 7674701321951836094524) (lf 3195173) (lf 3195173))) (node (node (lf 855771900802187406) (lf 7527082324569524437036) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12819226783) (lf 140752723279892) (lf 12819226783) (lf 12819226783)) (node (lf 1958059) (lf 855765297221779476) (lf 1958059) (lf 1958059)) (lf 3342681))) (node (node (node (lf 1646725) (lf 1026915279751708679) (lf 1646725) (lf 1646725)) (node (lf 12550774955) (lf 1144013269855010868) (lf 12550774955) (lf 12550774955)) (node (lf 13758980293) (lf 140754334122032) (lf 13758980293) (lf 13758980293)) (node (lf 8389566549) (lf 6936723453919357091866) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805715085) (lf 981896878013235276) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959233624260750) (lf 139652339056726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332287332425) (lf 999877191997177868) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105597) (lf 140752387866660) (lf 2105597) (lf 2105597))) (node (node (lf 120407194820755) (lf 98966650126366) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515701) (lf 1022395190134030348) (lf 1515701) (lf 1515701)) (node (lf 108203214782563847118798918) (lf 7010456380421731205134) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309873) (lf 1153030369009254462) (lf 3309873) (lf 3309873))) (node (node (lf 1335331) (lf 1144008871808450604) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 1022405086678351898) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941677) (lf 7010609506107596963860) (lf 1941677) (lf 1941677)) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p32530 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6b40cd84d9174a2f8460a8bfd006e024c0888049036a02cc09990e18e3a20cc39f50df829616d436386c50c7e31fc07885350a1a11bc24381ad033613645d28be1182a00dc049811119e602cc2a2871d03662ff441980490e7e04ca86ec665042a1acc28590cd8d8e1b144a1c53f19e5203e4a2894301191d7e8098710842b085435685b5219a1d7c40750db834e30c2407c5db0c9233ac57681ad17c2132c66280450906104a38ac715024a207439b475fa19a085431f875f162a0ec44074905920a1c4a867c4a90fb6241641687c2901f16942da826f0d722384589880f108a20d436886d30d02433c80883170119203e3628b17108642923afcce10bca011401f848f198a2e942388904842b43342ed86650c8a190c357826b0212114c0ad8cf721b60a3c15682a7174a313401b825521ba167c40788330ebe08541008c6711be407a86ec437087a334c6628053008a023286dc6c921b30dfc1e350d7809e0bfa3b0c82d0ec125864b089630119433633685db0d9219942d590cd0c8a15dc15383c6a1ab03f404650d3835e0af2868c15b0119433e58a85f513e54336336868d0b561ac41a78576a1970c3c864c61d05f5431e7e3867f0b7a1b3228cc391217e1462862c4bb07ea1092861c16f1f9b0ef47e650c186660cc483343db8d8a188c1ed50bf8f321e743f550bd8d8a187c37950bb820a07f23e9c82f0fa53fbe7f788168f7b1fe43de50b982b609ac85bc109011942d63ce87989013207c40450b390861e3c371c6bd0dc6196c1c650b18fe2153a857cff5106942b625b8510a1571b040af8514a15320e43f850a7906a1ed642287b4a14b1a5430686e0a14703ec06c457f883215fa831c78b20c541de228808c902f1f8c40b90768e9320c43a450a18eb640fe81f806ca13f1d643c4c82d0f11427640b88390f6d1e363f6878c903320642e6509b8c361bc284cc61d05ed41a6364867706620ccc834852c8e0f1c1c41b509786560daa82dc6bf08be17cc82d5095850a17aa849d0670bd51c3635f878b0e1a418a848c16f210d4236304908ca11f09fc1de908d81820afa386c7e10dc21c3432788350d99422e42287e0a0c71afc28a85130b8a418a373c6bd0dcd3fc630986e68fef3fc43da478b8d76210c423870d0e0e20d43f1908a8e131c243fb437b80da1e2c1bd508b8a2a144c2de86530d99413e364832b209d422627c84e0a10f1b2419583d5075141fe2fa907f0dc14216364818520bd08e611c82fea1071af4366877921031af434a860d0dc5160e2ac85828daf17cc33f86d6a0ff1de436943db87b61bca83ec3e10de541ee131825d0aed41e62ae8561048941de288865d0b99205638688150b9941d62e68835108a20523f4c7090fd141ce2f990718d7a41b4366906f906a1c343f088431fc541b623086130d7a193c32986e120ca1442835c8390fc541a62348034a0cf119c2318034a0cb3fbc3f14807900e2122831c6590dc141862af85610069417e25d85390a59417634b86e08f63207c3d8505b908e1c1c3f188430e1a20d436686530a21416635e86e2a0af156c34786010aed41562ad860520411de682188428e171c2c3bc4807905e201a829c3bd074d41462e687e7103e2062827c3d5074d413606082c0a09712ec29c84f48dc31af437050498fc221143d7504782de0eba822c7e12087211441a4777903e1dda820c37900da1e2e3c5903f903a1c5281ec32f06d5161e1f6842685c301442c382e1048940ee021825d040608aa1b0c03d0292132c094435786ae19ac1b050398e66059e419875682cb059c0058164a06f03ac0f850358232045c33c405f80c6017c04980b0a0670c941d3503186460daa817c4e50cf140b60208153011940ae2ae858b0bd540a61018228a04f1a341ad502580a209ec13e82449da340842f586c703113b2612f825d05753b167628ec908723b42811c3f308490826104828c9d8b110421e8ec4a0431b2413f85ea8003003c00084cb07fd3aae12582591d553a9612c82551d49407e02882610119407612b8374a03709ec304901988ca17aa80bc8330ef54056029844b0119404e419875ea0230e1c2d58a62a01f055c0fe500d801e000c000806d08361c3c3d3c8310f4d402e35d90070a2a0e3c3f0865520131c3436ac8350da9401e35d878f0f2e1c3438488350fd2144c28a86530b7a1b520e4c3cb018e0722802c6c30c021a3c36e500388aa0232800d0010daa20d4386878f10420e342e48662a00316ec2df8663071a209441787929fff02042864ffd8f661734384881a9ff714242764ff982fe060c01a4ff789761b1c2968469084d3fd6422878e9fe73f742a64ff1908a1fba7f7c707108d3fb624e845d08ed3efe7df852c9fd712742a84fd38aae1a142f88fd29fd313e42a64fe78ab615d27f2c741105a1caa7f1c6bd0c26118437086590a213f8622786ae9fbf057c1ca4fdd9f821fba7edc6810bea0ee43674fd98d7a1b94373864f0b721b3a7ebc8470f2320e43c84fd5863a0e327e9c2110ad93f4624e854c9f9f1af43f087e30e1a1c1c41a88470d9a16e43704fcd84fe0eaa7e5c15f04f2144c33083949f9317344238839102d3f1e35f84b50a213f161f684450d16103a7e1c6bf02be0e427e0c84510853efe26084c300693ef62ae86210486164a7ddc3f308593ee622e84190925) (ReplayFast.packedGroup 6 0x25a61e38ef892cb00fc021830f04f60af24a4c29b12871ff44178772923b177c32449138eee1e52482c04100860c8c1bf835c9177084461c489b8492318a442d0f500d9220e16d82e3075d21e66cb8d9f0afa366a43ac06d21ea02da40bc61d050a0f4c17f436184fe0d823ffc07900fa0c623f0c61b0de51f1630c858e8f8714f484d475b89ee1532393c7e1108a1fbc2a646b98ab61a2c2d5857486c30ef4160421586c200fc0218c150b4a165410a86c70d8a1ae42f385db0d921c9c24c863f057a1f0c3e2875b11091f162f686c70eb621d483888788f87155c4a4896911762594441891d04ee1a5430685f108c2205c41c87b7100a211c24a85810dd20314167823105f2226a3adc03f00861d6a3e0c81f0ffd1d6e63f8c4d052a2e92393c361007e01142f2848f007e01144608ce1198a11c45d2471d8f8a20743ad4713905a1c4c0364665920a01b2253c97d079a261a1b0c3610cca439460a85b70bb6250c32482151876244c67b85a50b2a158c35c867119c230c425386ad0e3a0234285815517c21f0c6698433178a00e45fe80491926052c67080f30bb619243e0828f061e1c9c0ff8cb5189a094c19e875f80da1d7c1094cb58ce2319e81d836c978b19f42f6855706ba0d6c10683b10ad61b3c3edc7fd105e20ea3e0c6c90f811f0e5f0803901e619c43648665085200cc1f68cc508721c9c187822906ba1f061e3910119511c9e5fe80491926052c1228c67049a410238ecc9302963384079810101f60c4c5d28bc50122011c38e80cb0e4e20c4399c755206d1c7636286c9036606fc1f38cb4894f33843328cf7186203cc3598ceb087e05342a584a70f861f0441688330fb61c74283850509b21ccc21483ed198a00f41fe84cb17c240b40d580fb174a2f1404880b28e67334c26e8bfc86c319948728c150b6e176c4a18649122633dc2d28ce1186203cc86686b319d605342a58361085643e407d910486c33384675843f0cde136428287db0fb220b441987c30e6612a4278846f084e161c0168cc508e22e9408080c3035e0aa40d58ca9189a2f8419f8360a19b4334285808d01f643e42748cf2a20f0b741224cf7994a326435947d78fae1cf6418873c9933055c64c4913809e014c67b86ad17fa43e448948239072208c33150f999c2334c2488bc4922719bc02984f1122633ac26e8cd29287305487290f91285440688089e1076a2772880c3b7077229424a1c66512861acc31f85b7220244161c1808c8e2b1c54036510383e640468088740a20333ac63f866f0bce176c027805100a62ff45e28c6705f2334c27882c909ba224a87fd0fb024a1f6487ec8330e6543e68728215182a30ec4a1863f0b2a0384081810701fa43e280bc71d202e0c2287dc43b0a0d43e633e85ed0aae1ae463f8ceb18622e945e2814d006e024402386cd107a207c3ff856b0ad2094414a843b21ef01b405890f5a1ba1c427f7c75903ed250e36390f50d5a16dc4a18cf780a233da62ac10f0265250e36386c5128530ee60a85b721ca1b1c36286710bb6199461d86491fde1acc62a90f7128702342858942a1ef12b43638534a1eb12b429a50f18f121df20b3c1670e393fbe2ed8c3b0c9230542db90e50bce3fbc1e490f10706023407e82fb0d8a1b2454b90f3963a0f3451450f1879219c4874c05106e13fbe8748c150b4a085436386c50d721b2458e8b07152e27dc58c8ae30c1a1a5413b85f108c23fbc37450e9982a1ab42ed8c3b0c9216942db82150ac643942f3838321d2040c15f90f10579209641788250cc543c636386c50cde0d3c1158033004a109c2788942a1df20b43ed50ed90621c9a875c1f30fb6404641687589877305410a90e50cca404435983830b6e1994359837f187643a6477808c9877158c3648317045e2a5c36483c713ee299c1d982111875437e3e090dd90661c72808cc150ce21ab462a8c150d5a19c41b590e5042a158c60a863f0b6e33cc80885a50d8e1b142f282dd048a00cc29f850b011a103c080848f0a6940463568cf78ce20db2652c159193304140464c5580a20db260ac21521ca19b42ed86650c8a190c358901104d6042460a8c99011a407c029858f18aa259a60acc151933010c0228cf7189a159c6624c158212199435890111829315667b8c670afa334a60ac5db0cda407c2c7826b011a014c36488b711ce30541878871076e436462a4c158d8a23dc34a860d0d9222dc35c888f079a09e41bf88a7076a0c741c687990f3a213c3744215a1ca19b42ed86c90cca085460a90dd0b56191432185750d6215dc1358109008a023480f80530b1e23bc45b88e718aa0edc1da8871044a229a62acca518aa15f464c50dda1ca176c86e90df04d6439e2db8644a1cb176c33285b50c86438e22986aea1bf305410a90e5162a1b2465490df062e438a872cc15042a179c2ed86c90c922c5465490df02060afc871ca93076e27ca86fc8df11c2023286ecc15042a199435885b70b6a32a486f90dd076a2c5286fc6c915254376338866514c60d6c58a80410bce0edc47089f3011a0c5c86dc0bd057d305610a86710d92199480885ab195230543598c9302aa0d6c5f0833b14c530562d58b150b563052808c6650d5e056c3584c15a0220ed45494215a1b6199410a86b10b6a1acc649814b21ba437c67080f30d8e14d4286846f035e)) (q (ReplayFast.packedGroup 6 0x144264cc45f1f8d1e06342878090eb00dc43a45198d82146262ac3cb1f952f1635d90009107013c87a48458ab63832419c6bb20fd20c635d90c6905f1b1c7df45758ab615d22bfc6990afd20b60298ff690571b047ef48298c1e3ee22c0c5590b01209e3628bc490431b1483e481f8d92220a1b0c6c106c120760248c548f871b143e1481980a2441a409c26b1931204635f90ac8ff318248264239850608e2000c43b00010e4636083908ad3155c2b441238072048a10cc03b0431085e01d8216842700ec1094401807a10021ffc03d07fd100e01e8402816b00dc05a40b1806e02c2059c037016502de01b80b6826b012409a4133809204ca09cc049027104de02481368263012409841278072049a064c0470191032e02380ca819f011c06740cd808e033211ac04b046908ce0258232825300e40944405807a101210dc03b043508de0258236824b00e4092441d809a107220fc04d083d106e026841a8dcb1af43724717908a1c5a3e8c8450fa1005e40e80168f4720743d1476d903a1db23b1c81d0ec51c8640e87208f532074408472d903a1cb23d0c81d0f511e7641687a08ed720b43b54741905a1d0239ac82d0e691d4e3ce87528fab1fe43ea47cf8ff21f3a3d9c7f90f651ff640f88188f0720bc3c147cb905e1f2a3d2c82f0ff91e6e3cd87a48fbf1e6c3ef47c78f361f1a3d6c79b0f591fb63f688128eff1fb43bf476f8fda1dba3b2c7ed0ec91c0641987008f3f20cc3cf474b90661d2a3b3c8310ecd198e4158662903720a43314719904e198a38bc8210cc5173640d85cc80db1c6403647118e2e01b2387c71100d91c0e387806c802f1c0c00b47058e0a005a380c701002d44161fe85ef0d0611e405682c1041a15b23ccc7990f3a20e642790588fc70f3c0af838f0cc21af41c885cb0cb6171c82c884710721f8c28b4ff18d7a3fc21c6c6c107190e563608394871f1b041c743938d820e4a366c6bb0d991b4e35d86d28a2b1afc28a45118d7e1442289c6bf0a25145e35f85168ad7155c2b5456d8aae15b27eac0531fa93d6e0278f5a8fc31b143f050a3809e428a3e2c55d0f89423e304908e842b1b0c10a50c580a643127e6c6c91f99430e36490c2a19709ec865509b8d8a426a170c25f05c141ee2ad907a8b0f014c2c350ff8c26417282fc6c720bd40ce3649032a047014c811502984ba40a2122c051048910a60298428885b014c216442780a6109a212c053084910ae029842a9f77014c7dd46f58d8a1bd2379c6c50de51bc636286f08def1b1437b4229808608a21d7c6c9075d14b6363852c8417158410543f98abe0fe206dc04f01b5037e02780de8b2715742c940dd809e037206bc04f01ad036602780d8818700fc061412f808204ba2bbc55b0aed16462ae85908b1f15742c7458d8aba1632113c043044d08be021822e8457010c115422d808608b2206c0450819102e022840a88230114208440f808a103a209c04508250e9e36483a687531b241d443ab8d920eaa1d6c6c907593f6e35d8fda8af3156c2bc46dd8d861b727f0c04f1fc133860218ce08d7317e435c49658bfe259283cc05120f13f160228fc4a13b42742e650f9852e0a4c69450f581ae028c872c0a50bd54336214855f07ea19e2859c679023e410a854c5e305160a2433c9053897a12fc01a50479d7e3dc42a58f76a087178c8214ba5829200f45d250438bc202ac8305009805213122c0c60d0b013f8607e8f5a9fab0fcc2134f5b814a0362168c55d04860b4278cc68b0b561aba77dc5f104220a6a739c32b07aa0dc26cdcd9b1c67014c2794e0d8ac2178c11582bc96f3155c2ac8b789b83117424e849496c31a5434b8b609b3f37041648f189b2f0e0c6cb45758d163f842ba4d9b89e613bc1fa84269b2f0e040464d8f9632106457e4ceb8b6e0e043584ce180ea00941154cd39c1e35942488e0c998b363c71981c11ce532d61c1836a8f1f1aec3c74c938bda19f413c83cd192520de85488369927185461dc6bb187531360a390408f03155c3fd87810ad60d0c2ca83730d611b5633e85ed0d761b524b4c67d0bda1b3e35d86ce918f1574168401d8ee600744b288eb008a1ae4021833511be21bc1dc821112d2007410a828506560f4c1d3819b075d21e63c28775903e1dd2421cef91c0e0cf47a9480388c23f1a00ec01d0ee7241445146e98e920582368c6bb0da10d8613c8fd485a316943e2406f854617aa00ec0450d72007446f401f982a08c418082d0803b23ac19a807900fa08541b08319182a00741e3804310de0ee41088ef8803b01e403e83190bda155c340832b178a23cc43783b904222234472861504ea1a5400e83c907a2215c82385df0c8a16542b587fb0ffa211441788030ee61604163829a803b17b435d80431df6239434a888d0c2a01f4037801d048a155c03c801907aa035c42b801f0b2a15ac3fd884510861ba200fc8e500de007c021807f118e109c0638878982b169430c8644978b0f5c3f0436191d617b434086bb042a0d843f088f3111a305445a83b504f20c741e68bc498771b3c82190b2986330c47b247bb903e1eea618c5671eb53056195827f20a52ff6020803f003600640d88be18a3e06221b0c8eb079217b434086bb111a0d8445a83b504f20c745e2c38d0f1f40243c74ba5899643fa482c68d12090d8601f804306c1) (ReplayFast.packedGroup 6 0x4ade82c85c707194ad619583a6a56711d424c86428e331ff438c52b18f821f9a957c7b310014ab6134822ea557114420952a988a21032953c5a30d694a9682687e9107e1b4a951c6c524994a8613b838ca53f056494ec10703f94a6e194812b06b54a661bf9030a52f3f0437052958d024a4e1da86cea523055428642258c0a08928d1c6c923454a3e33f86cca51b16dc00e808ca5171a8433c52898026002c24880cb08361cbe3d6872ea50f49f4381448d8b9e17742474481891a12042f5528586620a241d6528382460dd4940c78d0e7149fe21883eb024a498c1ff527d8e7a1d9c098823303660b1406b527b806e03bc381527981d600dc024810f0e2949de31886270bd549d61a8812ea4e71a4c2bc47478f5a1d1a938c4cb07d60ffa937c04d00923982182c7110efe0c12936c54b1f6949ae1ff92698f361c92933c131002208ca932c44b0855498e3cd873aa4c30444918525f886e1c4a92ec32306d1496e31082430b1d49662ea85e90575495e129803b0092050481f52558292043c26e8134a4a713a4286521381ee484a928c571081d046e08d8678a49f043c092524d864619e2391c207045501a6034806500d6084c3b287390e46492e091800b0161492626c850ca48f044409252458906102a921d0fd024949063b28738a47f1cf409a5233812248ca91ed0dd0e5148ee09191f1026548e604084aea46f0cbc01a5209a4121caa919c0cb24661ca291ac11302c604cc3a0874ca46743740595231812602c40b1922f8e921c6a916c09901ee0362371cfc11fea1b8a915c67506d948a63609225244f1ff43ca884b0dc5489632b865f24474164910cfd70719487e132822aa43b099c114521b83aa4866082900ea42f06ec09f920b02261cac3a08132a0ef011483b52158d921b0c880d10114ce27dc1d98a96a42702640615211898a19e232dc65b0719483e1b387c4a41b044c098520b812e032a904c741026137de01c803d007637da903c24b046d481621f8cdc8b3f1c443f6859ea407047c01a52018402084a8ffc2a9045147f617180fb063147ee33e9082a3f31b9c7ee8550a3ef17d436951cd8d9247328f4c32b23d147d607c80dca3e7048c8f8d0fd0e7d36360e08d8ca3df12747f447b58f6a1eba8d3c285234d47b612a903ea23f19fc88f51a98bde46a28f5c7210e6d47a61e98285075d479e22f8478a3cb40fc3ee8502a3c742a41d351e186560f4c8cf51df84860dc28eec5f30da5476e32c91d98b8a14428cfc285233e44ca8ebc37f237d4756426883f0dce1b942dc91d38c9e1b328e8c3d70de5473e13c8fc2a39b0cac33c515389ee454a8dcc68d2371471e3f587e9216a21348e351cb84221a142b551c98b960e528e3c3cf0dce1b942e3865b072947161e891c0a3870ed41b051c18c2a1b9a8dfc323204d46f633f86d09043188c41051bb865a0912415c3cb04f220aa8dcc37f0d6546de191837f06b146d613d82bea36709ec17d51b181d602da8d7c15f072546b61088342a35712d428951a987fa15b28d3c3bb206546961dd9192a3470c948549032892f118430b8496a343194c885519f83360eba891c6932245467636687790dc9466e3498fe6a333026401a51978bea1b32112c2250aed46560ca83aca3270c941d451918f161b927dcc6171f71463e0af83950b9642aa8c6c3012311462e34086d0a313031c30b82d2a30f16ec36650a1a14207c28c2c0c70c2e3702844c4b32111460e2f482bea30311840638617092945fe2e086e0a2fb411428a517b864a0d6a405c3bd101539a673481bb1b990ace15985eaa2e3184c7f8849d22e237028bcd0fd0e1d45de11286050af145d633f910b208a32628b9c277063a0e4a8b8c1bf0aa145be1928678a2db19fc27c86d122d720dc2a746658cca12928b4c5ed0cfa1b328b3c0a301bd455625a9154a2cb19fc34b84f922ba153a8b1c67922c30fc42054fcf9f9e14442de85c50d9a1de4370515f8d0e20928aac67f10623f3c288884722a945763f887ef0e0e3f048adc6cd22b316e437051579f8214448aac5c50dc1454e2ca86aea2a31fa4289514f8ef21b3a8a6c207044d452e07e82faa2930fb42125147a2161274863d0c7107d1f362f784f90d0612cc1fe84cf08ea1ec43e64e5d836a3972766ced31d9a12446ca5145907e1b328a1c4cb1c3145068358510a27f19fc885513d87fe1e6c03645758b6215d289dc60308123f9a89cc823108d44563009114a24b0ff489250b18142035a405c27f0759201641890b08fab0eec1d644e388c212dc402880b20d61ef43ea8517092e070427151378e221dbc11951358efe1c42899c285074d44c68908514a25f0f3c3cc87e2a25b0c741c7512b84221e02894c0a101bd449e388877f060d3f7e2f78fdea24b400464c5123844a0d62890d0450d9d447e2fa86ce906341ac3838830a23b0ff427c84b30d06133a380c7010e51446e0879119826a445e39e8702a22b1a3c7f351138142428a888c0a101b1443e24e8fa08ad315a4886c4cf0f9e2002885c5f30d9920a624e8828a2134114366510781fa037287ac1b70aa1431e384854ca15b117c288507f84ca08ba83ec6890d6141362308510a003133c3e587e486131c443bf83089fef17cc8414fdf87fa15a27e5c27907291ee63dc87d309bd3efe07d80dc9f7309d43fe4e0d8fd2))) (q (q (ReplayFast.packedGroup 6 0x109a17ed20b0226482217ac2fd0bbe0bd2a1ec3d5234950ee2d1925aa873213c3735437a0c23f141f68679066200d2899c32b226550d6335836aa5a719dc28d92d29b9b37347d684911f4950ce30c8646a8631d243985369821e4da2927c13d249d50be86e93d4a85b17e42bb542b890a030aa14c087010607f2a13d03f284b1d0c098542181225082a11c0e31a5d508607180b2a83f11bc9da541d865e047aa0dc6030aed4f4e1f593d2a83308041195417807a10e481f5415890612ba999d3330165504e224808ca753025c9d45411806e503e07993b7827e4edaa06c6a52069502e0e293a8a81311342429308a80f074c916523f824a48fc3985405a07e1f74282540388de02caa00d3f503614ffe07e80d8a7fb1bb42a253fb81264f5a9fcc44902b2494a9fbc71f01660dde237840a8587024c077888527ad047619e83768237047408d42b98572175c16153f5890e4c229f9c13527e31d1c20f53ef806249420fac54b03e94fb69049380a74b05649d253eb8332047a921c50324861f629f4c1f724961d5a974c54b25d207da9f3c44708494f963518678a7c7114420753e181f203629efc22725e208aa9eec44b08494cc699881f0a77f4efc09153db87da111420553d9889e14329ebc0ef08e202ca9eac09301654f4e219841aa20704fc0da910302654f46137808ca79f056407c81fca79b05640fe53cb8282096c098837986f24f263c68744a6d304f409287310e7a4da29e3c1cf03f94f1604880e301954f0e2d585f90c89427e0f8909f06f14f0609293bfa1fa4ef63ab81f0a7771bf43f053b988921092435c3630cf121a643588690119497e026925e8037006c011808ca6330064010808ca4974374925478786f24a0c3c3800b26314ede02481b521414ed62298107095d4ece1f7840ca76301341f5913c86a70d24115434b825e0d2c1a98678a75f0514923409f813a027c2f553ad8ae21032928c45124a14eae16780c8a5cb097497253a98922032a905c1c124151c5601c8714a74f075c85853a5807e03fc04653a38e9e1c8405953a187e21042173c5350336401216dc2db05ce17aa9cfc4dd026511f6081847d013e030a9cec111067a048a9cdc29501694e6604080890bfa12ba9cbc44b0b123f529cac76f04694e4e019822aa72300ec0a18049088647b29c7c13f022606d488181309fff02147ff538d8492080410b538b84de099c2bb538981460b6c06d538783e640e40925149888a4522801c10920054e1616f82450056036a9c1c03d087640fa922c44d24894e0604b80c8a6ff13745fd537d9732152c5cd521781ca485a9bdcc0b0a9630229bac5e326e94de61bf9302a6b3014491552c3896a4b0a1bbc25306ed2f3e9ac8c3719020cfc5e7537781ca2eea9bac2c126ba0afa9b9cbc70292309a303c3c50c0e199c9b8c6ff0db94dbe23880ef016d4db619d814702454dae09e9369821e04c29aac67503a20dc29a8d351198210e466e489ba6aa226c6245367867e48029b2c14d028a2f5a06bc0f70132035a9b1c043007e0b029b0c0eb26bf024c058535d8ab6158490f535b81ea039c5dd5359a6b22f4419c8bc8a6b30cec19e8c38a6af326c2a58c9ca6ab09541278c32a6a700f401d8c3ea6a3110421e8cb88ebf08043af412982521c3a9a7c0eb01e62e629a6c7130e1e1c7c925d0fd249504a687e8128a697122c208534986a24c0a9a3ccdd0a96339a631c09901b5313e6278c770496318a627c259049e313a98dc44926354d16614934399b2152c671534197ae152c5ea533581d6024c99a533f82222e9299ec7fd0f2a0e4a99dc0e3207d4ce652d8a6307fa295a99bc0eb012606d499ac0b12667059c0f953318eaa1cf409853038ab61584981532f990e320c2388b8ea65b159c610532b827e04ca5f8c04d00922fc2994c0f106114c9e339855d0abe109c27853258ab61584134822a8ad317bc1fe8568a647330c2658ce8a64330842658c26a63f156c2af840e908b01e404181030212211298ec7ed0e214c6e2ae855f09d210a298cd0dd01614c5e6748cdf0a9630ba98ac483089a103204dc04101354c4e09e8304a62319d42ae8561261f0dac1b683df04894c3661b856719054b9e38992e6a61740ec17b5309820612ba983c6750aba1584043815b048a0db2982c5b50c85438e333845521c5060e3b3870282ff060c0bf9060a607099c11553019996338c26e8bf6a5ff0c3c322409b822a026c83052fd8fd642d41c752fb895e192297cc6fb21354bde0bc8175006908963498224a5eb01246bc52f38a061e843ee52f18c0a3f9a977c3ed081d4bb63d187dca5d707d4974c75721fa048a973c75903e94b9610182269e070b3c78143a786620a241d352e38af209a47f352e18c120b0296fcd451dea0a5479852dd8202042424752db8d3e19e296cc6390c5a17aa96bc04f03d14b560c2906925a7061496883aea0d319dc83452d18bd20a24145882ea59f099c11752cd805e08aa95cc8c7182a4b2c12f92b8a59718642d2864283b7076c2a252c98e5a1d3a963c697096e3f3a326d14f0dc1192e32685cf0c9515fe2ac857ea58b1b34822904ca5871c9c82652c18c161bca834c52d08d641a27f7c7131fdd4afe22e8492a57b42140c285e9075d450e7cd91431f694aee7e090a48ef703b418180b121ba1dea95cc1090631) (ReplayFast.packedGroup 6 0x48a2a40c6190b4252047f351c782be471c289549d87be5272959c5ef07fa117c30d85fb19321f9c3e087b11fbe165495955618fd23262331c6bd0cc54ade1df9090a44b05ec8f44a358c2a28d280dc6c70c3a406a331c5c90cc6209485a8849256d17262e49224aabf079c0f180a101b528d63098a34a91352241b0555d8c3a4252aadcf771ed6132c703543d82de50f2a4cc61d2931556622584f2aaaf19a427a555598c60782aa9c25f063155462ac846129e554fe29d953eaa9f4424401554d8a6e1bc2aa5c3e30fc155261e09544aa8f42fc8d55545861e550e13d908caa830f04192827f288a1fe410e948aaa7f0f8c37b553d889a104a594c5f3165154ee1f1853d0ded53fe087813d29fd445e88b8132a8a309fca28437d864604b41be835aaa73113c2094ffd9ffa5102a9bc49d0e4e3262a64c045008615e22bbd4c90aed549e1ee9526a24b12d48924ab987fa2ae2a9ac071006954ce3e584ceaa63054c097552f82f60a143ea552d8ab2183c23087fcaa5712fc08f552986560f54a53818121d205f4830552782de4692a92c5e10cf1548e2219404aa431a3419290a90fa9448e1e09122aa3f0ca433c54e98cfe1aec25994e8aa3b1654a8dc68d06fe1ad2200c5670801546634592e2aa2f19a435a47d5864a1f52a8ac4410e25544e1fe9440aa230614a5354f987fa53e2a87c66b0d69543622e87fcaa17185c3fe550980a2014c2c955078bd20af23b6c2330eda1d0aa82c08b0489437e0bd94a08947437c251550386560ebaa80c20304894cce04980eb266553fe8f98130a5d704440a292eaa9fb00e401e84d4a95f0cac1eb94aea9630f5ca5854fb82be5352a74c55929d11c163b78704a9f313548f38121015a06c28dbc68d236d477e1ef91dea9ef0f7c1b5481b899e1f3c40d54f5897619e2a79c60f102953c61ef922ca9df172c1c854ed81e6440aa75d47f299d53a634c8824a9cf113c20544e38832138c2bf527387e253a2311c62307c21bda2bbd27329ce15daa74d177044a539e228840aa9cb00c40c454e38236062280cc5fd2031538604380810631537e22e8478a9bb040406154db8bee1ff2a6cc26b0631535e72b81bb1b7136c675c8db11c9d535625a84610a2d534e14283aaa9a34b4483483aca95f52bc1d754cd8d060ff4a6694cf896a533a882c7c10f624412a67c45f0a2d5336958856c87df0fbc20854cb889e103aa64c221006944ce1e99132a9674b8ca59840aa98f0fbc20554c580da1f1c25154c382aa04baa60c053084600d2a5fc2610489414682885169f4b10647d254bd896a145aa5dc04f03cd52e61fb84c4a96f0bdc85182fea96b00b406c54b3a5c6022c22894b2a0f741ec12254b3844e15daa58d2b5295f177c37b48238d7e12d441154ad82de529aa55d2d120d20eba971c57925c6089aa54c16f23d1529e19583d5075d529614283d9075d450682e84b72282211aa51c5ff0c9115ae2f6867d0ad545f622f917d22d15286192880aa93f17fc13f82baa67b1b0499e51d1a3a2177ca28549d8c3a09ec18785ff05ee40ec15d5485906a171ca42549b84fe4ad200fc01f118d526613d85ff0bd514660af86e70dca171c2e286590a314f767de93dd24b5525e7ed8779238952560bd92e186560eb290fc60925c2487c15f513188be44c2a49c1710a59453e8a79058a9234a5485791c2a5430c741d992a0a8ef0caca3b528d8b6a4a328f1c6c923c53f2635e8fc8a487052492153b188624ec21a5c15306954e1e0a29386a507051c94150a98d9242a2866c053219931563608c54a5db10d497642fd83820bf2881c1132205502e074940aa51303a49445279827e49e2912c5c1244944963419124a8e7050ca394485889a12129cec14727394ea607493a8a73703b49cd539f82864e7a9b3c24926cd4cde09f9336a70b03ec9c2523381c648ca938c43524e1519e2259466a8c309a4a30435384ce0d4a9d6c451275948061249200908b174442253758ba24dd293ac15324e949761bf925c8aff183c2bf51ff84ca47fa2c0c6950b01207609e881c9033097c40c538981f64e2297ac04725e94bbe22292ee98c703dc631548f889e4c7a8bbc69322ed52362238fd4842b174c10a4587888a161a814c04320513f262ac8fc9210136c60dd8db0a8a30f5c95a432986525142a45d067218205cc1d651b5861e46d2a44d0b510821b42a43c1fb03f20232a42cff50719520e2d586b90c3252069ed858ca8ff42fc1c9547d8b7216fc91150d184d64342a3dc265044d4bb60a183eb09ba100c9768502a837102ca0d840ea8f310fc07a8702a8ef0f4c4058318a8eb111c215547389ba044c09a54718092050c389519b844e466c114546f8116021430e8318a8db1a2c2bb546b81f6036c9c490e4a4d301ac03180b724d21002a34c28705e24392a33c589084d519607e946383b24442a30c5710455517e2ff8646a8bb00f43ce871300120ffaa2dc167206d5166013840ea8af06dc9c04485808a040c242808d004e1032a2ac0fd01b550ae081942aa00709b480154538152029c2f55451864e00d2a27c4e90a81513607e84aea89717f42f55449905e061e0c38034a88f17cc22f8474a1371bf484d516f8d9245ba1f2c62307ca1bcaa22c80b2042510e0bb817320c1220e16d80fb1105510622e8474a87f19a43595209888e)) (q (ReplayFast.packedGroup 6 0x17ec34855b1863a470c1da86812b6159be134822886630cc414483aeacdb118cb1155b99cb206ec6dd4659a1163f0428a85130b8a196482c470d8c1a1c32326c6970c9953d62308514a3f717b48fd54858d8e53d23ccc6610cb20f343cc8fcaa8fb51f4adc94850d9d59ae346804300820d72b34c4d90a8158fe4018ae28efb155cb1f400784a20c0c3be87610e26001c109475f80961d7ab18c5ed04f258c284ec52f15a51d460af91af0cc2144a24fc5570bde42746e041ed8796057c23081c903da1e543f3966883db07b4063861708c20f2c13c86c10eee1eecb29918905aa4604125849f265107260af846103921d4483587912cd3145c3308fcaaccf0edc4fc56658896109ab29c5572ca5592e2f7964b1fbd46d62ff91b4acc711ec3215661835e123ab2bd6571fbd597e3218645021212bab2ec8352116200c572555381f60b7caa955c58bde5712b2dd569209611244165659879a287ab2bc7db227d0a7e14f80ed05351c7638e84a4a2af422c8ab558190064194ac05297906a185494b56558f823f7ab29c5f11f7159461e483d1234e28728eac61523a9593e3bc86e6ac9b17b4947564ba55e57828eac3cd0dcd0a462e582909f8f3f1c3f491d48cb71b9c37285c70cb5592613c950aac8f4484401563f87fa17bcb1f5645811207f2b20c4b32c81590e42591c489ab12d41fe84d4986330c477751f3821e04f48f9564189f2133a913c6bd0c261174913563f893a3ff2b1ec45f096a17bc1fe86bd0aae586c64c91250fce1f943e087b10ffa1f2c7ef847908ea183426a8255088203bc0a4931cac771a5c8aa56398a5e1502271c69909c558de1d883acac6b3f7c3ed86ceac6713e47a256318d76155ca85883d22d158be25a85ed258958b6088962b828a4efaa7cc4b529f131568458ff518a958a630e9018ac4f20dc3685625809a012c2c15575aaea4a3a374c6e90e61588e2fe955cac431de48de561188c25842560cac1224a2a8ab0ec68b2c39587e2d5864a85230a4423c47cd893a11743e6561d8c3642e298ed31d0b39586e64c92b1235158662248428a21317cc32c864f221242b2b0bd05b23aa1b943f48659215942e62fc85ab27863c642ba864321721ac286dc5ff21b5538ea2994e2a32347ac92751458f16418c8c886e70fd2193c2dc9144ac2b124473353d188aa4f42b09cdd3037639b2b08c6132281583e29d909aac1b3ffcaf146f587c61bd2b05c6e71062211a933c7070da51d7e124875e8ed71d043b59266ac1302440645607a81a04bab02c46f27b5580e0f99011a0224daab00c44f008a013c07d90d0abff3d146fe84cb1e713b5e7658ed7099637ca8bcc149022245e2afec737024d57ee7ed89f8abf304bc0d855f78bfa529433a90c12ab957d62978b088ad715ac3ed9168abe71fd42a655f1910a4d82af7c10f0e2957b622f87fcabd70ed45344519879e1462ab7c6752add554635f9550aabb1b24aae55e9887a100280cc6c72031502e04b940aa51310cc94455c38d2e570aadbc6c72b6d46a634191a88b071a542c155298bc654a27efc6831fbd472e2f891ca86a7081c1a9528780964a1aa1bc053286d579e2fe8644abcb17bcaf055e388a612ba2ddc5bb25290b7616e9552a9931804a6455e187fa5102aefc83d0f6251027fec45d1ff9510624e9440abbb1fc42a6509d88ba4272ae6c0972b99576e0b881e0a477043c91d55d984f20e32aebd24f1c0d5756187945eaba745a458155d194be573e2978a56881b0fb420651c98f2241ac8e452ff8bfe187497f55cd838248d2a6dc61329b54afe24e92bea393472428b550d8be65432ae5c6c10c2a09e43fe55b1ab621e4aae3d06b0a293f5eae38a668a331f8c7eb8518ab9309ec30e830f05ed213e85a884f0f2e1fa425b90590b8a145aae3c3c113ed45e68bc8126ab8b0ff424c9440ab87184c82c45a78c2a169aae0c27b05f156fe2ea85dd0c8928ee15082ab0bd5169e3098a3a8843169c30c84210b19206e2ab83fd1035561682990672b0a00d2adec5e705f5125e0638496ab7709fc18c46938bf215de3498576ab7351f48a755b78aba53d2ad7c0232b5d56d62ff86448f1f1e3c1c655998c325662ad9c5dd05f156c63c18342ab5f01cc09755ad809e077aad5d10b0ef243faaccc5f92b3156a622a84aeab4f1b0413b94db88ba536a95ec1850a7241a495e55a5a0520db2ad1c3cf2541488e1e6861504f2488aad0c4bb2399567e41287e50a21567635e85590c1a1c62acdcff50ff51a4634883c30db956662d08644ab2f185c22e8814ab2b057c7e18797216a1fa44209594aa171184a8555958d9e16f4a5e5593a02204daac8c4b5238d563e2ef82beab1b126424a558b8bf23f9aac4c5ff0579561e33b923708d214b2ac2d4c1080e0fe20bcc17908d614b2ac1c23f296d560630986e0aaff17fc15f54f38ab253ca2c1c60d0b0555f689983a7048955ee2fa9108aaf30edc88f5489876a5222abbc15f200e473aabad045235555ce2088458aae353a441d538584be4e12ab7c6670ab640a41ac556d906a422c4018adca39f0f2c8e7556b82f6202aab4c4bb0a7213ba91bc32d246d0fbe1f793a10a590f862ff862307c209ec18790cb0a7648b415f53638bd211a423593630069559e29b92f88aef53242bb5565833614b2ab1c04300820d7a914c61308ba) (q (ReplayFast.packedGroup 6 0x57ac651809b0336304204dc193153257ac651809b034e30b204dc19301362f740888ca3063e4c0c2ad8b170cfa17b447988f7051e05146248bfb03524da409893292c6a1cfc5d090dd236131260da8bfa813706b40c985e30cea328c04d8c4903220eb4b4ecb1d2cd757ac54c4c4983260c7c9818c491946178c2e8966a8137064c651831f0bc617441a88b1d1892026cb35cba105820a644fc409b91ee01042f186750ac2157c04d83ad15320edc4fc812b017200d2a9ac5d90ba2191c3548648a65304041568197078e47a4a6c4c9b9722325c2388c9aa64717b4b1a5311a6462f7a983cb8718360a5460b50d38ac2157c03c953497c708a41a782be863f0c7cb5c93070cea199c86981ad06b92eae5f18bab03762ffa986c263048906a633985e30cea17442b0855f057a06a405c81972405434e18f96b9260e178c2e890d314d22c742ad8b17032627e43d2d1cb0f4a20ec7ed53078cea156c3338359162e4c1c58e504181720b02642cc17183a0ce460f4c5198d230dc14a8b8e8eb7094c12b8c34863f08340c9855b162e15ac58e42238cce1ad431d86b283272c7418f96a12d7e064c33a855b18ce165433386b50d62190424c867504460d6c1d88969107e1c243ad48f598a215f4642475b8eb62c42111c45326b219d42ad815506aa569402185e30ba20afc11181030119064e2ca831f0cce1ad4b5f84530d621904b5093590cea1574820966b236e0d740aa819f03264c440468247291e4d4c98688f526594c4633a808320f20db20c9c6750cce0d740aa966b08a64d64138808d1ce6040c0958193208541063338595063e1ac4b5f86410d6a41041389329020e056498853298b2a0c7c33386b12d7e190482082710d6a114cb5093590cea19b42ae969d051e2594422808d0276142c866948f17e24d4c986932d2d82096c9948597163509c611d8270ad3b2c74b5086670b2a0c7c35896bf0c824c1c82091e1078d4c1e2f185d105764c1a820c595063e199cb5f86b10c825a8458e85e30ba24104b4e81ad260f29a445dc8bb13f141068208595063e199c35a93070cce165418f86b12d7e041c0fe86b508a619049ac88f314d20234a948bcf04e20f1c0d196b4a083199c2ca831f0d625afc32096a10d6a1574a479353261a4cb412d88f582965b040788b1b11ea4102b60cc350ace31b2b5fc595063e17642e896b90c8d5af6619856718b15a5e28f854491770ee445d431fad4216542e885d9063e19143238b1d0bc64de41bf86ab14d20d844b48fdb07620aec4fc436191ee23cc588837f14d24de42f683730bc6174441e87b1068e27e442282bd1b2e02b42558ae51fda2b521a3c83b0f0620f43e0867d0bda0ee41088c450ada0d1c2658af2863f23dc479855b162e09ac58e859526f20dfc1c196bb0d56190418f830f20f217b41bf8a6914565a5c54c95eb252a20d47fa867506c20f241b8431f86020dccb5085ed0cfa29a44fc83b904223f6c43c831f1532305ca9490baa33f467c1e3431f90761e0c41e87c104223114621856d06860d1c2a5831f1749510ea2183acad7717642e8864321c604246cb56b98cea15742b0836b103248aa996d32d182d5ade9ab8c1ead6b178c2e882bd061e0c5483c56b3863a0ed41a156adad5a29a2b58cbcd099631b2b57c07f00ee19cc33a866d0cce06840c790b2ad5b084462456ab834a123ab54cc4b18f60a545d156a784c641e20e6c6730cea19b433381cd21655a961e18a68accb15742af9664ad47063c1d65311a62207f2b50c55b162d5a7e1df8a94ad3b0aec0d482bcad37156c2b082a72d33099411456978bb2178433a85d1288921e618e868504ee084477d8879068557c66108b95180e03ac0a295f0a083165c820558d8c3a5632ab1c5d70bbe19128d1c68d2ac6468ab4ac0eb23c705140f850d585160604a53509788be1184562504f820a5362739c45321a9160e85288070b050e7e1cf801907aa425c1958e7304c243a40b78331075e5a54854828b0cd21a9427894c1035a54aa1cfc01906560f548749097210e413c8f1839f0cd21a942785695a94a0cc4122557d80660904213439f82fa060400c8e7307aa425c130839f05125304abe56938d4a40bab48c78b214900660b783d5065652941d481a700f2006406d81dead1f48dc33c568d8b6a16dc046568b9f623eac2488dd2abbb12ecb4151a1a3425772b44d0a5152946868358707234242b2b43c6951529187e30f9508ad0b16942c6558d8bfe0c3c8658649018a5632b41c05309e95a060b8905eacff137473648cd919a2344046541380a6504ab3ec17b1f99542e13b877c90371a0c40d54ef90921e0c42587750f8217c413b831d07661a1410891cb05360d0c14f83450ada10f412c8c4ca54b1afc952865d2a15402ea77900aacf70edc13b83cd2cf3185461d484f8d2e213a7e4c60d04ee17dc7e45677a116197482651c9a57620d21cac4b7109e47241ca88470b8e4162adbd65b2b6e417c2359586acab59544255525888e10a23c7c31d0d021e3aa8fc69720b1457e34686c70bc211aca8f4fc38d8e5494296466389661a5c33145298a521bc25e2c4b522bd244e13c918912263f0a32fc65d0ca2195c32f8bc4aceb44fc3ed91a8a4431f048e54c3b987659d432a9220aceb41643278c3aace742f412245cd8aae17bc22e85ccace3) (ReplayFast.packedGroup 6 0x51c08e40cd998603340eb8c21028a040401c86a9198231b412c80f12d96178c2ad85d10aba06640cd8b95057e0ab42cb89f4a02702440584cbb857a0f1a0ebc18f020103360eb80cc9957043c5f7441785c64e9a080d0131956308420b90dd180e04045ca8111019a43f4091806102924f54a0f8cbaa02732ac6108335260630fc19f81a7192d32ae6038101172a033420b90dd26c20ab463681d78c82330a080cc0702225b2c066841721fa075c610814502460cd49818c3f240e04041288255108b31b431f8cc083af5b54b638111082e43f40918335067e4c0c61f4101819a301c088841721fa30840a28123066a4c0c61f833f192e04046368641108a4ca2080cc21028a301c01c80f10e261cac0808bb728ae0b241658c5906ce32aa080c03f024219cc33a85610abe013c89b40cd824200e433986750ac2157c0668c59009632f40808c6d0496404c6108145243a0b245db804f03ae433401f91378132480a866c1d72026033462c810118da092c02590cd00722e5415695f083af040463680cd18b200e40258cbd0496404c6108145219a44dc655921d05922edc16281d7225148768669126a26f092c02582c7224d404e0808c6d082e32f486e96c5055a4d7cb5d42ad8ab615841478295243a30fa080c4172026033462c8cbd21ba44dc5db8101172a02441568c2101620a3c1b096c9187d0ab689b8bb702022e540488417019a316465e804b219a32e486e8039028a5afc61f942104921c4c3ac872b2d8206fc1568caaad83032c24e81f2855b5b445f74101a26e2edc13580cd18b232f402590cd0072156c2b091ff020230fc12496c1055a065c18c8c07058a025c0d18c21028a06dc389872b01915b062b0855b23fe30fc20b90fd192e0cfc0cc81a5180e308408896c0a26f105c65e90fd009e5b5c61f96cf1842051489b803f0132418408681af192e599619f8122a26f00e40668c59082e404c65e96d7187e0924866804b2d9e30840a28b952cca325c89b828f033657c289bcc3f049203ec1358319058a44dab6bc26b082e156c2b09303045247fc19a828f172a492cb6ac13d17dd5b3e20b9013019a316461f81a5172a5b260d38c972ccb0a649b34cbd997203bc0798b95034a3082066d0cd1972098483c80cd01ea03a463682df176d03360668bef027a098483c836719565b2c01c85d90bc640fc3a18cbc819b098483c82c506ce32ac5f7855b0ac25b243a1872d2d9e31b416f8bb7038e58240668b95092247fc65b8c3f2cca095466056cf84a24de461f4cbdad9e4dac17d81bd038632f46108c072da703e4a3144178e7e105cb64c36717de32ac9b581bd03863084b5dc18f180d481e2ae855f085e481c3568cc1086e109c65b5207885e19d4336855d0cce32ec21a93272d75433665c843f26a21ab465d476981de1c3a20bcc5900961da439f80390cea19b42ae866717de0dc409e810f26d604d426c96d118da092c65e96d52da6021407096c9219a1c3c5db8cb70592105c90356d383665b4c0fe8bb703763082b6ac13d021e04d426c86750cda1574333808902b6433465d9255196d5b2633a866d0aba199c04280e101fa4334b64870eada706cc0fe8c21036a518c60356d183665b445db80fb05c64e9c60381b5201e3082b68c1b30376486461056cf84d60d9c83c82df19562fbc5db81c726d55b36025824f0e1d5b2e0248beea6a700340585137809630fc9a98201226d5b2665c8433196d0d6e33a86672d360d6c9ae56c78346325ab62c1a517295b0e1b9823124555b060a28122ad7f0d8414780b0ad77433465b520185324802b58c16d20c15ab6581821113dd165e4f9859706115a9e07280f1176541062f185d120815a9646f91cb10dd045608a81b5036e2ea286bc04f00a20bfa0bec17d00a217642f183d921ae05f633a817cad43517438f411597ca07045d64041808215842af80a1022a00d2b1ad0ed2bf71d540f8559ba94a331aa22d4451845481690284430882335a902d20519cd4c562ad855f2629529666e857d18b9511660c857d1859510e2ae855f084d501626e9404a65b32dc2b38c40a6472e545cd84cb170105f60be94a4a6434c845e351b199ea330c2b38c4a83034cb4616417d82fa06048304cf78d064c8a624d6b118e525262f18675288522ee0e8900e83271aa4137866719ee54d204dc09b0bb2174437f88f711e6064c32296bb20f9064e04d860713f223cc47b855b0ac2199c37f8ceb045217642e885b50326192445d8d9702065aa245dc5d10136199c37f85950c0e27e42ad8b170dba19d41b5922b07925a9c1e98a992d4a0d1e8e5959b2541064e2da85950ab62c5c04d860713f217c447988f70cce1bfc2e886dd0762064c53483471b2e5ae2422c5d10cce06bc36e43618ab61584b4c431f98862e242388c3e8353306c1498c1e83271744348409b83520ec458e855b162e17b447988f701360c7c0c985d90ba20dfc1c1968d0d5a1aa453483470c9221141b095fa868f0c0418b831313f228ac10891cb04ea25220d4c8f3163a23dc2ad8b1701360c7c9bc837f07065a3453481a9062e22ea0d4c31f06fe29a404d86ad26f22c742ad8b1706e6178c2e882bb13f20d1c7ed409b963a026c18f81930ab62c5c4fc81a926065ab20d4c37f063d026e2ec85e10cea174447b88f3288a0c7c1bf8a990326))))) (q (q (q (ReplayFast.packedGroup 6 0x10444d836719662fec0de9602894b12a488d80cd262a01042ad934925de065440c8b2b268e1292595d34900c609546438c4117ce30042a591029033339c12a8c448953033498a92050082156c2af84a919ae20649a58b9b032a2caa40cc4a91842332440c8041019a4c5466b80f319ce4d945eb803924be44da40cc0cd0ab64bbc63684a917360104066931519ae481498f88191657302ca088bf49033033498a9205095231b45cd911b06e633645f8881908de010466b80f30ab61584045819526ca1c3c86e80b7051e08a4622829903364d5a40cccc7019912a606693150082156c2af84a926964d3a254c0410952033498a920518422fc4893814d0ab6157c59580390e1e437420880cd262a3084020854b26860534339846f09162e6440c94210a3e2eec0ec84f10a812cae02084a90a96446c0669315240a30845f8814d06e6156c2af934b08222f5466c8b9908de1f1ea17870e895303342ad855f1982033498a8c210082157425480f301e2165c9a78c7109161e24acd8b2a8953033498a9205223630845f88041029a0dcc8cc8c6d19b2452c387806d21ba1f1c9ea931509522f528a5cbf1008205341b98cd900da1f1c8a55199819a4c549028c2117e201040a680390e2644de3ac9136a297033498a84a9173144de0fb804099b300e401d803719b22e02893c0cd0ab64bbc02080cd262a33740799347029a48142ad855f199e01346368ba1006e1c3c38990dd0eb207cc0d9931f0822021423780b32842023c06c8bc098db31b4066471582221c525eacbd5032a302288dc6670d69308661080cc90330104066931501d64dec40c8093006e156c2af925f0e3e44da83bc00d0465407e137907699db17642f1855d0ac20984122901f06ce04248a54c41a692310426e8be699b32e249a48b8e990f096c12a8c872692310a661c1b72751317e07880eb1719316e0a6813f17e93166026804b18b51c960a58c888b2f03cc9bb44a5982233745fd94ed19ce4dfc66740418082033498a948f0b2e12940d281a1263e02240458445240a03e402780450ac2157c39281fd006a074c06a8bf1260241e462f8b9d19b2338c5fb8ced17b2093c01b80ef0292446a2cbc041019a069462c44a5992e0332020c0cd094a2eb42ad855f27c64c546168597182e095401d8c250882330ca478c27224e306c07a804128e22f92020c04117fe1c7c2ad855f269610445c3846f01264e6a893cc250ab6157c89380ef26962e1a893c597182e1e2460c820101f6330ca478c27008230b4612844104aa00ec02780450ac2157c8938b87013200d40868be502864a1a893cc1900962ffc6168c250882305c12a803b0ab6157c04991270e1e437489bd4030821449ea4790cd984e050c5f24cc78ab6157c2084cc3985a30942208bc718da2e1c0778a771986051c0a48c1d2c02309a661c597182e1e2460c8201009630b412a803b008a156c2af870f21ba330c5ff8cc127a9330e3c48c1901f6013c2b0855f014200d45f2810d250d33062378410995b305c3c48c190402043404c80f7178e19cc33a8be5023e065c93e8c1f0e625992636c55f0ab64d2a2cbc5970cce523c35a4597985a4c54612855b0ac2157c1339303269208a419a834f178e523c6138149269600e414784410bc617445c382bf01de492cb66859718311c9602786730cea32b408f44a5819a12946368724997b0f041144cb9827a48ea656ccad03f91c962ae85871846124439244a5819a12946368c21184532b60b596b091531c8405848198ab64bbc66344a5819a129439281a1192e4c5466e8437082a176406285e30aba2f5440c8cad1152055c53b81051972566c62e82ff059e28e265cc045203e113c66b8bf324aa1cfc86e8cb894ef17642e88646915332b45ea803919ba10dc0628047190e096c0a388a918e24d6c16591269153321c5ea80450cea1574333835b18860d7419e8a771152529412f86b5089e329240ccbd5018a19d42ae85610cce32f440c959b1982321c1ad8c4306ba0cf453b4cc18aba246c0828045034a07348074cbd8072337402380c518e24d6c12c948f19ae0524389871f1973156c2af841108de122ca108b98996f04f4af74cab83822e0a392d31518491296066843318da03a42ad855f082211bc2458b87012202cc39287c70949325e2ad855f27c531b663680cc99070edc3674c6d834a031462cd6af263d30862ad92ee980f48f40584bef964a2a8c0af89b497a703ac88148458ce6075e02984f0819b2fbc0668bd3032a06846038c21108a075a61fc04f23312e5639e95fa83af04fc0668bd3035a06ac64b8b9501d6075c9b090dd27792ede229850c908b03345e981b50376301c5db8041809e01021b0c55d0abe54920ebc28f05320a5c61f836118d903360eb80cd1906048412b825318da0d6c61f41d783ae0334641814717de043c62c8b951956048c65e884499570334641855b0ac20cd419e833b187e325c158822c98b32fbc08781d71972033464181470ab603bc4228123066a0cf461f903b245521160878049197203346418147007215742af87310e6e1cf481f842f086632dc21484d902691e2612f859785be41e2156c09301da02c20ebc0cd1906165c2ad81d7066a0cf461f903b0559165e12d825710890ab6b618c5883af03346418cab250504763ac87890203) (ReplayFast.packedGroup 6 0x1c0238c631aed001e00380571a1d001e02a828f000e011c6bb804b1c8a0b7c725800500b60a5471f92e5066a0d3c1aa8e4f2506378a02bc1af000d015600382f1008e35dc5c08d0f01ee026415b85830185001e0258e45008e35dc16f8e4b058a000c02d8e570eba001c3bd8d0e800f0c0c71c804b1c8a011c6bb82df1c961d7416282f100aa015c02c805d0b06484c15a819d1c7e378c19f80068b07012c72282430c460bc40268609110e160c4404303809639140238d7705be392c181875d85e2011c6bb804b1c8a0a3c14982971c7e343c814860324250c0e0238d77009639141778e5b05be392c162800300ae016402d83030efe1d743bd81f11a1e06e40cc8e249703011c6bb804b1c8a0b7c72582c50006016c3bd458b9cbe109e222840c85e3011c6bb804b1c8a49bc5fc8bf7084e02142c582eb05e22e042f5458b808e35dc21380fd01f6020c042804b1c8a49bcabe82450b1616243234427808e35dc0258e4524de2fe45c480db005a00ac05180a5205654142134b89808e35dc0258e4524de2fe45fb82eb05be0bc42f593970c8e496ca464b81a72e496c7ea4b7f806e011c99d495b85920c0a3d5c1c527011d1e5158361879e284a0cbc1b5027e4cc201fcf9309223e32008c597002200fc0d28be4815f01041fd9310807f00440d580110332065c008803f0b2e0184070804107f619cc33a855b0ac2047c0578747178e2eb408780e901ce309460d845323fe18fc6018c17030230640d78c1f067e048c920938c832f00443d5895b032e06942cb80610082309c5e38bad17fe132c08780e9022a0494612873117060d8439e939f1845065e2b0855b23fe01041fd86670b2e19d40c68197184e2f1c60b8bad183e0d7c265833f01d229f4612863f0301256e2b080110ab647fc2cb806100c619cc33a80af023e063465647ab8ce600442cb86750e8e306c0738bad27d602ba3a3c1a5002102be01f85610abe30fa008c59700c201041fd85e30ba21d1c076895b16fe2e0c1b0801118de306c5f58c7309ba06840d38bcd18920afc087927f015e2802008d6b912b61d1c071859701c201040088789175a2ea45de900f036601940d08ba680cb132c9b44011ad722dfc31f895b17060d843a380e30b2e0184032806301c201045c08b89184e3064a228c2307d6137420f93f30f5600449ca4b89a01e19049aa8bc297035ae43a380e30b2e038433a8be517022ea25c1c673171213c24adc95b16ff1d1c07780ed18e2038c5dd87890b2e3094070867516fe2e0645d837096ff1d1c07780ed2d7231c24adc74701da038c070845316fe256c5d98bd702b219cc0fe81d31715256e3a380e301c22dfc4ad84532885256e0ac845312b65ae413581fd03662e040288789180640b45d48043174e2ebca7f833f034e2ed25c0c63f17022f045dc857d1761256e31f845312b62e0a5c5c4f50a19256e020855b0aba1e246018bc10086256a5c1c64117022f0a4adc95b0ace2eba5c0c15926aa07f25bfc74701da165c60d8641185d1d1e3a38b970b2e2e1c5c08b832636074c5bf80e917320d845c4c447264d2e0e3a38b970ce615742af8b8309de2e162248426970715742af842c9703165c5c381a10e8e2e5c2ae855f085a01041fd8747172e2e7498d932317022e0c26c810f0b2e2e1c030924f0e621cf40998b89031e2e125c4c0e1038607045c98b7f17ae2e6406e80f505c62e323a3c597170e2e745c48b7f03a61d1c5cc80f5171a2e2c0ab96b89717165c5c380e103f91d1e5ce8597170e2e245bf81d30e8e018403280e1171611bc9e68b831702043c02083fb264649fa5c5cb831702043c02083fb276a4c8c5cd84dd24852e263a38b831716165c5c380e7171a2e04030818f034e2e145c88cab24760cd419f935d17112e2e0748b990b2e2e1c26c84dd17362cae0ac8bb68e8f165c0d08b868b2f019402080eb01ca2f242cb934f16fe18fc3c48ba117162f5c5cb83eb0afa2e0c6108b85022606d45958be3083e1d1c9954be397ae2e5c26c84dd1736114c9484b2b8b2e03ac5c18065269e03945bf8bc90f122e2c31f8ba117ae2e5c2be8c21170a06d4595804107d6013c0708b8117c613745cd845317cd3086a328b9c97c74fc440e4b2b8082156c2ae804312b6159c5c4459783322f8c5958596981718fc33386410d5d300e0288be7a1a25ae25f1cbc901ca2f8c3208bc297c706645954bdd80820fec996857d2d792cae027803f01322cac8304bd78aba157c9044b2b8ce619d45954bd587d6106a3b6c76d02612f2633986752d4e317c0278099007e41840cc8b2b8356047a066c24704b2096c12a8bd518d10106066948f0081206607593af095347ac9ea44a5886640fa033c437207d01060668c97223612a4020937910310106066855b0abe4d2c2548b2b049e129488d80cd262a01045e48c5d0a96019a5e4c4a509522cac12a911b048e09645ea806317912f562f1855b0ba2158461a8be326052f262ae8561048a0b141b380410f124de45e48b89187a2f9c5d781bd2c122f2e7f2936a80cf019c03182470ab615845e58c4f1716226c5f4930304520cd4147924b266e1d5c60181f3037606f45d8841718ad2cae25284a900ce018c123911b019a4c54020855b0ac24d1c5ee8b2b260608a419a828f18da4fa45d0441781f6105a595c06700c6)) (q (ReplayFast.packedGroup 6 0x640be41cd803207324a4c0191291064e00c8192a4970064b46515f8032457a920c019290d48ee00c9412a46f0064b47522b803252aa911c0192b6d487600c961ca173006485c5207803257da902c0192b09480e00c92d4a3db0064a6851bb803248da7fcc0191ff146b600c92bca3470064ac35199803254828bdc0192a8145be00c9528a2970064a6051378032522a194c019065144d600c9448a1a300648685131803250da893c01925a5448600c92d0a1d7006497b50038032400a0bfc01902fd41a600c9068a0a7006482950a9803242a2859c0192165410e00c90429b2f00646cb4ca580323292409c0191025430600c90c0a0cf0064833506180324182417c019105d405600c9014806b006401a408d8032023285ecd47052a3be2054c0a908d9171e2df85c72c9e1b3285bc4c1097610b27eec6130d2e1b847ee91eea12b2084b3950938032114c85b5049828204c2660c6831981129602684a4978b1afc5e241978226065a81ec32523451e3e1da878e872b1a5c1ca49138796244a0e4c3cb03911d7e01d875ea05b17bca89502b8d0658ba148c5bf05213f9635f96489f6719fcb2341878cfe553a053c0a7030d2f260268bc8974f523c5d3436187a20d8243cc3b310f13e7634096b2990717d464148bb81f222ea3ccc6150f313e4e29c965a89ab1a0c26a44e38c1e138a7c6c5ef2999003e09e800e9dfb04449b64bd588622f52775c2492831010e37d80429c63157cb364e0f81c658226c6c32f2a550df6346837c9ab71a348bd4ce78d1a45ba66cc68d2535331e34692a286b31a341ac435f8d1a0d7a003c049000d330637d92b2996f1a54ace4cb38cfe5652656c6bb2a1932ae35e94da992f1a04a444c878baa4d8a639c5f92901048e01e93b080fb006422b826d1949003e0878122800711c4a2e871f0166000c007807c98df0fc49f144a581e6129223ed4dd08fa027496c4c6d88e20a7a62fc9a5130e0edc4b84c5d8e0e1e4418e92950b7e0e3262bc01902f6146ca554c49a442212a4adc24b226a256a620c66909e130fe0298c3a987b009403a85ab1182192c1538226987712ec2784c239cc212447324c21837e06f46bb4c1980e601c40fe428999324ac47ef418780320a240c3435d8d1a0d72603d0eb0a09300e07c900e97fb006491b837097d7006481e909297cf0a5c1564be39fc2037406c84af01461874a254bcd80324f425e4c43711e51f1e01b87c6978306d4099411d828e047481b441b8e5a1e84065800f08352ece12882c72831100e1f5843108052ec601b80ef0e212ebe1338351259a49d25d4c439007a03cc0a5870e974f0554227850d0d4a1ab4a06834b24ea12f4a0d4b9b81d603cc6a84b9986de46ec1b5429f81d64f5214dc3b304ee0c7410886850be220f441d88350f821dd43c18ff51fa60a6c14f96b3068a0e4c21e8257028e1c525cbc0190ce2430484a490588760ffa479c03b23d923ae0a480f325d1135e0a1813289a3135c32984d08a2f1e5c85a87e91082145c2de86d291cb006404690d104da1ac246fc0190212400c86886b0918317e42d5946c916b19fc89094bc90df00dc07593b680fb00f4238843922790066482801880f717a42474079879242f200ed2a104223fd43c0401980fa01ec03c80190dfa426caa5801d104e17fc1e381fd17f91ffe46385a50dfa4eec1b386b080fb01f45c447739e6634e414c8eec80ff185c063849e80fb0f1403e87ff0db614cc00c86f900f201fc30d92fa86071a148d64019803223ca02ed5e52092200a01fc03f1b85010e2fd861b0c89007e2f8830280330064475801f07622e2200fc6ff0ee6017446f886f0086084477c801f077e22d200fc5fb118221bc13a8615079a4a845c987950d2a1ddc00f88e497270c749114b8b877e2e22437c86f003223ac5c4c5fb0d124dc2437c01911d60f144374b81acc6597a4b2c6190b4a3054463968525960a8c815847b2cbd228e1da8857879a215a446c6192d09215e13c9678808b0edc61d401980fa00644828045106a3fd444688b5120e228a00cc07d008a20d47e080191119011602286b922d2237a00cc019238a215a483c3cd2385230603e888c910f19fc2f9912119311f6e1fe87da910346f441a887f9fea3f041e7865a90e737c4707854b1c2501f6482807c8ea31bfcb384569a5761e0203ec0451146259403e86b911bd01f643782110ad223ac299807d0086011446083fd0dfe3bf22b4c86f0ac615a41dc8969107a20d43e08fc12d4a16543a847db9fb61f6c7e947ad8d0658f23bfc049196d1dee2d286ae8ee3012488c475d9ab63e742388fb28ea3429492d88e48d1f0a5c77546338be6499a2e5d0ab0b961d42311c5f32261162e0e08e388b0739c46c68e308ad323cc251c6fd1041103697e851280fb01fc03d807d00f223321a7c09101c6301cb0443038aae20543b88efa85e31a0c2b442b7a4b6090c356836e856b1a34191948480db0ff47e9405d8d1e532202dc0510cee0dc202cc051009e17a42ee82fe80af508424884a280ab0fac03687ad2492106a003c2f10bfa0bc493785f90b16015c732804b1c8a015417885f9205238fc0038d0f08e221cc48382950ace392c3198e6a80af012c722805505e217e48148e3f000e343c93784470c7218c42068e4b1cd6397c14a856710fd01562ff82f0800f) (ReplayFast.packedGroup 6 0x140d7819b173e303c39c871f0d4e33bc00392e28e7331b462e9605197d001607981450072328419d873903e24efc3ac800525c61a9c677473997f2328419d8145257a06f40dd81b50e7232c45df8c0f0f1a105c80e8c74816702cc6154c61903a47c49274665a27a176c0598cf30d8e1b0c6158cdb199a03cc9c686ab191a052c353858d19de096c29a846f0cca1c4601c803717b606ac5cf46658866013438886650fda12442ce8bbf0afa4e14630513d816630ac66d854b19c91cd601e913c816733cc9358cdb0bb6174c9cd9397272a3394237818f034206940d38c0f17b62e7c6508111029203bc04980b30e3e1cd43a0936d248e323427c86a90c8e48640d9813917f14e6e36385e50ba61b0cb558534a72f05649ec53958d8e1b0c29a526ba4d633ca90ad027242949ae93583b10cde13d427784492d0619c42f385d3034206949ca8813194a099481382c124294e5633784ef271b176c2e9937f8d4e191a935c1a71941446602480f522310b0e21c82c29e4f10e41f5926a9e1717442f0848e8e5f12449d4872f17a90b8e1718fbe9e0f0aa4a6e4f019e0e3c0412c824b1e153c067838f01049e3c9a783c24d04b6095c7834f0d9e1a092c7945263a4c6100a971c25b2a294b1609e936b1ce34f241ba4e1f865642a26c5c4b522a135fe01992e29ae3362c73781c11c5d35ae70f8e71037635fa5d2cba5038a06e40e18d6a974b160c0db81b51ae11dae164876a8b17004c2c581b51aed004e73b858b1b25002e5d284cb0016004c9355191a32202c287cc1a7171142f66d784911e75000e21c80028ee71dcc87c90bc8cbb17d413a86bb08c2185c32e87fd0fce20f48268653232d197632e865125894dde30985f3076e09dc41986d30cae32ac41e521d85a24ae285cc68b2171476637e921ca23f09ec2ad86050bd52e5e33a8b968eeb1dd425a8831237a211c41a86e7211647623bac3cf07a246f441a908b20c6200c0ae8a1b23d22a22169d1ab208a447a022c27700890a763ba8777118a0a7491982d2a6a717d4b3d4e738d2e1b9210dc04f1ce5086600787370e421d8c10d821900c64d4a9b8c205044d4d36089843f0fad484629a84c5297206ac1f8848e883b1244a05872f08393bee01c934c88a303e40e994b508490b7e16f946a85c3080c170805108a215c48148a3b20ce4eca4c8c1590a19162e0db858a8af3156c2bc9519005e081c908494384223bec4a191a89307147c0ef4977930626444bb834713994d9e2fb801c9d37152c74d4e1581f60232708ce111be6152c70a53638ae24ab2897c695225d4d6e028836ea35f057caa391ae84c70144131808ca6af3daca9e8f70a6ab13dca9952df842241427e9c2070459007618e83b30039385e9a58e169a4f57941fe8fd28d1f4b7c3478293053234da347c68f1a4d49b69368fb0a69f3da470284cb1ee54d2e14c93438ace27ca6a1c2951a8544aeaac86aea1af175c2e790d69a4700f401d80371a4522c62f8912a915f22bcb1288b0a67738940dd8d84a66f022c043850ca663159c21e859e85db0bb47f085eaa65b16f43298510a65321343848feaa64f0f3c0af9144a6470c9c114531b978a1f9298ac68d06fe1ac28afc46922bd20de2a888370da54c461eb93baa5fb0c8c1bf835ca21b381419e8ef4a0a30ff488691a8901b1afc82846638d0e0c7433142358c420a141e9824323d252dc05082fe802b15f42ce880d0f4e1d9c20e80150469344673384711a214bee68584711c213b2e68f8ecb08e23b4a97bc6b9162d4ba658282d114414b5614a9360a5a7024c0b052d181d6065a966c26b04ce0ae237dc5fb0c361bec32152bd821e4db295dc0e326bd4ace01b80ed207d1f5e0a185050fae135a62ec0ef27a917161da8c5c8b8317142e0959ea4d74f5c238926aa563044c0e08162a45705ec91552af8ab61a2c33c52a38d2a4a8c1cf89a2a5471a5c34a8afaa2a3454436d529baac21b6a8edc6db0dca1b9c3f491daa2a70a248a991248edb0c8c1ac476b84961dac39580c9001600343b6529582aa4f62943c1d5217549be1328358a3a71a2c3584b49888e51324b2c4e90a7d1b6e4b28b490db61b641d8884d21021e5c373865b0c165a7c5d9c6890b4a3054965950920fa1abc229815b11bd2d265c48965909a20fc5a486e50dce193c2dc86cd12c92d2642686e7109a20fc2dc8b4923a61b925a4c84d2102184c5a4496585a2169a478c3bf0a6922d623088b529aa16fca3f48e9829e0dea471c25d2a01232e2fd86c30dfe232c5c448dd825a0d722d4c09f018508f611e85a90f89232e4b292b884db09b412f87c48e0b012c3828eea918b1afcaf648bf88c60fe22b6c8e30ada214647486ff171200dc01c81af24dd15b62b688510a5e22fa428c5f3118a1ec441e8850918b2ecc46248518be64a3c465456d91aa15b4478869522aa232a2b6c8510dfa487446e856d0ff6422c462880311951ed6a2087b5105115b601d803d0bda15b2941c5ab0449499e33f9266900f15d48b0457f8afe201c87f527da06a530a937c1ad1a153f4e9578fd2a4cf12d4a7e4bb3806e00f4a6f456d8cfa15b20c1c03b0096060c5d9525b950e0ed452b48858226070c0b042ad81da092c44282ac99db4d9c19f87630e6e003a030c1c1022643b439e938100c204c200cc01919d939ce00c8e7282fb))) (q (q (ReplayFast.packedGroup 6 0x17aaa76c50b11bd5396b308534a9ab06d4a6a54df867a3bb26cfcd9f058e0b2c6d452c59e5239349628dfca2d745ac369441d886610722f2c5d30bca123aa6ec3eb0862107aa6dcacb15aa2b1c543933b82be362a009c58b2676004aa6bd029078240eaa25c15f28953c0640e841b0e853b8e12a825b1e0240ec771500da5ea1c4c80687030e561e9c0658bd51b89535609f939582264e525dfc113177d53462738053299b05e48d153d187824f42a64d111298f584c76d4eff9dfe0cf470c54c1a3760daa001c0ef0005015e2198056839b07440e652238a72488a75ed4d71d79162e0ae858a97831afca964bb38bf62eca5dfc13f178108260518208826b04f409a4145828a2efa5f5d35b17d552f62f794f892b7012c4ad48df88a6237aa5bc0892c0d45e601c9178a96b0f7c0f147c781d61f1a02bc0ef00ad44c63649130a2f718248bd51378bd244da73dc2951cf53ab634a91549c8f3ab472381bb1b511d1e3a3836107962a62a55c53d0de1529634585b30d61523ea6592ef097a13d21cec39d0bd5523621b90a0a9173984735857d1c894ac604b92b09c5b095c71644a981de12a2175cd0928423592104c2eb0411393e0a5813f1c9d0c36972914d06d10c2e186830b0119522607980e51b91345e14982971a2d313601c8c4ca90f4c8c11754819db63a8c0da8e6ca8ff115c286546d83323e9aa2ec6890db93b6607480f51b5d32fe65f8ed8986b30d476c545781da03bc79f544b896a1032a24c253049a3b829f9cf2906764fca6f2c145027e3792157c2af1d691bbe36286ef286d510eadc8ebea86f19e41d194e2a6e34dc42f5542b90420912a0cc0e501d63402733ce671da5504e344819b0db9500e1f884c4a7e753fc72653f188ca15020b3c1f102ce0a7a6c1cd831e954fa65878add16023ecc5754bab8cce19d433990b2822b04545d54d918c120afa6c1cf090afa3cea382c2010e091dae073876a9aeb039c9f44ce59b2235d40db8ce49aeb360c0da8d74a1cb1ac481a834a9d871d2c0b14e93867e3bb272ec9f10772298271dc86b0d61389e7138e791c76070c7614e279cba3a4c0de8e269cbb06e472e4d7b84ae42826b9c689078649f2662ccc51af606dc0da8d729f4f3e9c8728d870376389a9f5cfff279943960db81b51af139d607d88e49c6b0dfc9e84d919c6a36440e08e749ba34394742434d869a453265fccbf1ba14fa60a0876a80f7175c03d53d1a5fa0c8cad253c9834a12329e3c51f0a694efe0d58f0aa77b119c0555323a04e4c8c1ab4e1b8cea19cc70d53b78652409a9d9cbcf26714ec603b80730a194e9e0ac93c6a60f113ca634e83889e0fc4a0d4e4b821e48c2157ce4b036a3a0a037c2af00dd4b8e0a5837aa30717442f182c098cf475c3918c669bdb17548c14ddb8b9e563a215cddb1bd90ace224842a854b0a94159509f865a2faa5bdc5570ab22dea83cc205045909c61b792e526b609c4046401b80364c640c450618772279a81cc5d52a0d3a860a290a09b1f363c5714e6fa3c640e49d74e2d8296427a6d2c04d0096011c6d24d05807200f401b8d049a374f7c39192e28b070d9433c85e30b0533f667e8d1a9bdb38b46ec81411bd9390e29e8537031133f60788cfc9a3733f407a80ed1a35388601694e498ef0e8c33c4c359d4206d4735418183024c1c4f94b8d80820ae45c68c6b18ee4d2c61a4dad9b5a3ad22c1c2fb20f106fe0df858297b7025c5ed4e1b823e41826c0c1c31cdd35b60248d6c9af736040dd8e20974b012472145838b062e946bd81c71c354e6e0da81bd1d214e565ca932a9bb705146ed538d827e564c0f84dad9b5a392a66dc0bd01191e7621e85670f3a336a917d22f02c13f4e7e9822d25c7158433c526ba1c204c2721c04d0096390a6b6c04b008e35b28f8c05104be02328c8cdaf1d0a0704726479d8f3a1c7a89eceb71b5e06ec72650e59d6e06d47264d5f8a963d023cec79d080934ce6998d5ea03b03bc0718dca825300e4094501383864daa7f3c0ef01e6347a711c0f31c4538b60a38145027a38b2758cd512026372a70ad36f016202446e24de79b2a347c0488de69ad7013c70a4d699d0a34e46368f389ac34c640614d5d80a20232699cd33036e06d46ae4d339bb207046b041bf974a35ac0df81bd1ad1346634683850d6933f667e80eb01e634ca67ecd1901de3ac267cccfd1fce03bc0748cf89fcf346c0718d9099fb03ac07980e519f93e9e73c8d95038238ea6d6c1bb1b59399e6e581bb1ccd376e0a5813f1bb538de02780f70119388e0728dca973f11345cf4df388de50826f3cd1f1be6464471d4b9f82062e7a5fcc14517f1375e191835c9abf357c6f381bb1bad378614390e505f133ce2198fa699df014c222808c99cb06ec7114cdb852a02da09ac10f02693336165834e8eff110c3bf4cbf837639aa650c1bb1bc5303e0dd8d0e97f3052409e8e3697b758d40654bbf827e05346f04b9fa63250aa3c6c5670e730a544f94067809a019a38ad0fd1751181630287118d163f9a059c145275e1c5439b80090f460ffa002c005016633cc36386c319b62f6c079854b19ca065438881ab181e14d45cf86a70d5611bc6778c8d053e001c0a592e30e3d00160598cf3000a336c2a586ab19c900160028c8c8ccb325c5b140058166051401c866519e6336c079854b19ca) (ReplayFast.packedGroup 6 0x10369bf85ef0d8a142c1d884f70c361bf43f0909b079213944ea8649081a1264a4849d5a13613942ff89bb998e0f1a206cabb27861914324859525160c6c2068b3b12962dac925964b095a2c92206c4b52896103443389bb13aa492c02e84ad17dd2aee9e184f7116e541c55d537f8bde20b629e909a8cbf457c17245ef8bde14c432f85ef09ee20b457592f78976339c2978af115ae296ca898ac6905b197c575882d0bde197c57984f707622664545887f0fde14bc56b8fd1158d275e2f9849d106d197e2f7853125ee17bc25d86c7105a0ec45888b0f133e19fca798acd0be62b74367845d107a20d43d88fc10cbe2a4419595a1255e4a2c34e8b0b2b8a192a32fc3cf0cbe572c8408a23136b0b4458647f5936a26ec7e887f50fde1ec47e095e5214a2754a4189d6a5ef4dfc2f784bb105a0ec427b94d729e65454a8c91bd292220d424c8fc125ee4714852817b05ca13a444691e9144d54666738a6715a62b8c1de89f71a4e2c5434591ccaa2b54548de883d106a20fc3dd8fc110fe1c245449171150d545654b8ae315a612742a6887f0fdd53ce29785eea9af0ec427b89a5237a20fc38494d7132a3f444cb54d7a37a20d47e084f70bfa5244852849929ae268a9bfd1cf0bdd4bde2ea85dd26fd473e1d88b1d0cfe14bc56a8ae50be61274367883d0f6240b48e794408bdf17bc97b94f3077e2fee1d88bfaa9e717bc1df882d0bde4bdca79950b8762267458391bd106a3f048e290a5144208d458254f3905a17bc97b83b127d353cc3ba93e910061fa442686db07a228a411a90a5163153ce4d2888727d14bde57983b1077e2c2427b8b1d15ca19fc7d990010bda473e1fd92f68bdf20b42f791cf2a0a53cc2fd86ff182a0ec4897c999151644bc577550595d22664545932715e1473e2f7882d076222042fd86ff239e2c0460a94fb933e2a44586912f8c1a44ba8e7c82d0bde22048e794f38bf61bfc60a899d151e2c141e79081108e1e441e183c514be4a844f751cf905a17bc440850b0a121bfc1d884f7239e265c29983c5196e5644974ca87224a2a4a8e7c6ff0bf6118440187e70fd61fa485a86db239e1f8c3a388b70c3a2824b2f93c30b2a4ba28e7c3c90f76184c2fd86ff182a261c42c89a3079a15644be861d2b1a28244b895a7132922061d891cf133a2a3c4408b06a39f0ec48e793e995c61dd44cb51cf90061fa441f86db237a2dbe4d288b5879e2a5a2f7caf3105a142c28488b515ca1bfc2fd8c150762269c54c8b1111ee2c2458d94fb0fd642d48e78a2b0c3a28249e185ef162d22d64168ae50762269c54c8b1d16122dbc1e0815f14d20c7445a532d8da64cb4368482d873e20b28d9d3e913e217d45875139963a54545844b6f963a2c2460889f896db1af434a913921492cb630e80d32365282637f85fb2a0922c623086c10dfe1a241d883c3078a14cc5418a09196e2cb418e827716e617dca7988b0964f11ec3244a078d822dbc5038b2716da183ca85537fa6fe1922a6bc6190b4a191a7f2c48d0c9125a64b485ed1fca20f21c2c3850119400625a900110054ba6543964b15254b7e1ef92989ffb492c32245ef95e62b541fe85ef0ab21b04307849d2c963ff496f859504f24bfc51552df95aa1b0457989f9196e09dc3be8b16905b14241d892df105a17ec1e183c50d121bfc2988c150a6632dc8378ad715d22a2c52d89eb15de2b1c576831d04ee22c42fb9550a0df1af427b92e920de12d484b85110fd2422c42687ef214a1534568849d15c14ba65808acd224a2c2a837ca8f13de2c145658b0315b609dc306877c905b4b7c1d8882d0e3b1c745fdcaf115d22b5c443d06d20de1b42416c509097614e429781712bba55940d7930722be1ae41e3903929ae231c41684f48e3b0ec438e8b0f160255b48de471d83660ec427b95190d4e1c745838a8f237a20d47e0880595b63fc485283cd25d11c7625a95290cfe46f45fd8887100a20ec41a80f30f96422c26984cf1006478c21c871caa532b8ca9b958125862b4c34a84990bfa50cc58c5519876213dca8c8b07237a20d441f8fc10e1254a45658fd115b554a62fe8c152a4b42945825519876213dca8c9155292246f434a8499106a192c84585a510062b82a8cd5192a421b6c3f4963eaa430f2494c5519952e0f1c53385ff063a305458c85590d2a2f143f2963ea5bf142427b8af32a320f0c1e286ff0a6229a44fc853316121a1c56a8cb7096a4b7c58b551996222bcc1d88b1d237a20f43d89515161212ec29c852f2aca2b549838ae52bca4bdaa8ac3b12cba46f2a89c681228d54362a787090db526c644389a9136217b47d955078bfa5416af38649095a492aa52c60d0d2a20caa48d0c7237948862f688a2996f085434585f922c64e2ca524ab98bda27ca00ec5f1003927f64ff89fd2c9627ca54fcab9153d0a6e41e829b24412b0625a8cb69073184c2fb82772542489c85a865710712aee5608abaa2c7230434586b9069a458aa2cc5ab28b2492a5fdc54d17f61fbc329864f22ad4d46a77908099bb17b4a484c118bea3eca5fdd6270a992e8602083fb26a230b466e8ba1182250445fd550184ca0d3291ecf5b05b539d6a10923d1c1d207e0278e748617013c8898fbf06160f1c195881ea9f3056485d519f8a161424472830b0cd61a348cf42e58976559216cc2d905ca)) (q (ReplayFast.packedGroup 6 0x1b24021851d068e1a743158637073a40ba1a3c2d3053a14bc0bd8347077a010c2848cb7071e11b402780fb1f7e0b8c8cf446da9f23e9a1c7c4f7053a0b4c0bd852f068e0c2c29b92f709d222341de84bb19ce0ec44d387f5237a20d47e090a5130a25e44e989b91a4e26ca185c29d02f612ec36485092bba0c2c172434789761b242848539210a5774185d0690baa1774a42928b0d3a2e02169c29d0d921424169861b0dfa1f8484d83970732139494586c911e217f45c085ea85a70a74169838f008618dc32094f907760ef428585090762066c2a2830b00260d1c288846d136e270c44389be8a2306bc0cd88f107760ef4198947b1182523ca72807b075e19dcb4190c088db18dc315869d0d920ec41e48397073219e42f584b109ce116c44692a30dca211c83587070a2246f44e4434795e60ec42a283470616004a1c7c29d11e211bc0d7819b035a010c1dd85090a160b4c2a2830b29f20e247518dd31db6356470c81b7012e5084088922e868f272c4ec897b182226f2136c50b04da1864a84909325950b4e1cf829d8086142c14e86fd0fc2426c94382d3078a1b1484d8689205e1bf430d94ab0bf655343f084e50a1614241a3831106260b640469319004e14cc2364347aa02230418d85fb0c361b1434494e31ae61bf43f082e307920ec427b8e3519d60c6471d853302121654a9c8347071e2a74553898d0993127467243478d121bf43f083c90a32197c6728d33198a512c264834705e2127459c434793f629ac1a38b228cbf232c25a865f0f2e1fa440190ad1351197eaec838d04ee25ba28cc51919ca331454f865f15363304555465f8d7e200c24e84610fce2a844f1965314290b4e14e86fd0fc2010c285909b250e186ca5582e32a9a14241698315061e0c5c15385ef0036230445b8fa710ce2154432885b2c622182169c29d213613944dd429d853a0f1414e853105a514664c4898b2c96264a169c519053a0b4c02185090dfe17ec1d883c30a6606bc90e8cb72a7241fc691865f225e2ba232fc4f7100a197a465c9ad138e25d49b38980900b20144f7899d11ae2c145818a5f11130f3c9a84805900a0f3c94d94da900b265489289a08cbf2a2c9748a8e8a330a74169850909ee1bfc1d883c315e614cc65b8519134e27e45348b0915aa09dc18e815f29d5146655e8aa5224a2b0a169c2d3078a0a72169c29d0a62010c14e82d30a322a2c0d3850b0a121a2437f881f0bf60f0c299819b035e487465b953903be41fc69183c90cbd1c9e22f8fc88cbf27ac4678a5b15de4d445764519853a142437f8533196e17ec90e906f05a70a741e2829d0a622bcc021829d05a617ec180850b0a1214641888313011a222413b808d11120094013868907620f0c29988b32966243c4a189608a33010c14e82d3034e142c28486890dfe207c36183b1119614cc0cd8cb703be0784272902f1c760c6c2ca89fd04ee197c1e4838d217e146232fca071679146664c8803163d0b4e37f86890602142c28488b713ca23941898a1704ea0f0c4f28ab50dfe0ec452a8533196e2a944a18ac2853b010c285850907620b4c14e830f131d103640288ee853b0a741698043078e0ad4a8285090a1610341d891bd106a146443f85c912e24d4c4be451987621c9a206c3b1081a270c5a885191565103654b8b07134a2dbc99d42d3853a010c285850905a6473c57942d395e60ec44d388f716122c7454c85ef02be0b4c4fc429d8086142c284840d0cbe0a744d549af86220c4c04647798ef2476a4d5c5090a1610345fd429d8a12142c021840d0cbe0ec42e4829d131f0a9c2f788c111de22dc402c88f192623822e4c311062648ec046888d11de236475688e6853b0ec4284850b0086103432f8727078e0c0414e91bd106a3f04402888723b60f3450d429d866a06cc1d88b071fae548451484b504ee17248ed86db0c2a212c3f488030a2216f414e4727952e2a3c377c8871511103629c95dd0bde103232fd13915e517be18a83170119103625d865f078d010e2f786c50086186c37e87e1213655341cb84e5205e4a2c3448726808710342f7850b0c361bf43f0909b0f865534272898f0d1243e42fd80430dde19242db821b13561bf430d85fb0c92010c2db821b21f226bc7d389c4935f43e437e8fa70dfa186c9e18863139a282466089ae931f17bc84d84e50dfa1f8430d954d27861f0c206850b0762275432286490d4216dc94f86ef0436263c4d5cfa71381263e2ca898f16ca25045b38cf7251a12b4590498f9f4e273c43189b1095a4a32206c40d077e10342f786c50c361bf43f0909b2a9a0e5c272928b0e4f579c29a440d8bde1b141d8840d0df21a2439387e125f21f0cab383c9205e0c6c545838f93322ba456b815f071e42fca7a4727881a14c42f7840d0d121be4362850b09ee186c3f092f90f8617ec02193c309ca40bca1b85950636263c3938adb16062364b258a0915951c9e37c861b0bf6192424c87e107920ec4a258727096a200c856885b141226a24c7c0430b6e1be430d85fb0c92086c9e190f909ee22dc504953925d2263c54f8cc4881b17bc362850b09ee4dfc55d840d0c361bf43f0909b13aa139432286490d4216dc24c929f043650dc5928fa7137e21748d0924b095a26aa592cfa713852aee2f784bb0a6e0b942ee954d0d3a52140cd94d109e9) (q (ReplayFast.packedGroup 6 0x2db223cc68d08f113ee7fc882e88f30e14359423184624972109c67f0be61b3c41d87cb107a1ec43e084b308ba0ff467b902d2352133c23c849b04aa084c27d8765176125a633f868114b50f662ab896882fb05f41ec962300b2481a5f7c9610d72101c01a46238d02188a5f3c5ab11822af435b4185830a4b5c9014395863a0e525f1d5a925fd2f6e64b8a8297871a2c9534b6f850a56ea5b5c47b0a312da630e830f29452d6634b8b5896cf44347a8417f8ce619d40bf8fc296cb2a4458883cd14452d462ea85dd0c852d0634686b0967f19a435847398e723caa4e6c9d1219126b64d689cd1d812cf660681b517ed2cee9ad94c09673038c17e4b29828a2fe46f74b25849a095c7844b23a832038c6ca4a9b806e095c14b8a9a802b093c00a49c9812e03a44e492b1093a4e8a590c04107f63c2a58fc26706dd2b0e01c80371a052af6133822695772bf454683b514b925be4b78af0957325c44d283b912fd2a966ad8e21276d07160e289e5038635da2bccd7f0af12a8674d8e78953f347c2a58d50953b447c13d930a953703d41844a7da4da3b6a39ccc311dde1ce469f45ad8b5e16b40464a55840a5a62504ca091d45285650a8e9c946b3f8431c862d110528265048f48838b07144f24a099ab238647bd8a091eb1285e14b901717cd28567a08d531c263dcc7aa8a099dfa47ac5f3439d873a3b8c7a34a078baa177432349fd820e403a4fdc287277926b64e689ac93cb36fc74881c11cb5278e2d2930c93bf0cb41b549d986de0dac131950e93ab050c0a48dde85b30b641f349cd939a4e6c71249d39bb6517a4e8c5d70bbe191a4e7c6c70a3a4e242f541178696045c96d49cd837206d472d4881836e22024e5c1b7036a35ba4e4c0e325624b2490549c792fe26941da8986938b32846b249c39a3a27066078cfe937f36fc72d81bb1d8126f62f68b289377104c208808b272526de12582511dc126ce12d925e930326047798d431e5d26c619d962c935b39dc0e18e38935719c41b549a99b3a38fc0dd8ea68457181411549938d3619e24c7c70923dd263619692ae931710dc7cf49898d1a49324c2c32d06d926064c08d3505323ba24c0c297052634924bec67f0cfa1a0453e497b8bea2ae24bccb0b15d60ff4566497793d627cc1fe89e692eb0c8c1bf95a5236d25be4f583b71515258610f88c0870b0e1c1c249438cd21aba495d24b0d5d244e25684ab011923c6044923891cb050c12c859e8b5318a42d448cf808e233612a9330919709f401a48b184b240fa440c0e517b516a631a81030b51218e83692c690ab297c1dc89ee903f13e46e648058b6a51623facb0f15220ed453047979b26071c71c45198c52146238ec5d50bba192237dc25904a2092c76f46c3867a0a544ef465f87be0dba2e4c0fd17c514de30d94a28a3318d42f545119f563edc2be8f2488db18343098a351f7a2cfa215c45708a6191a206c0f101d634da1cec25904ae3d5a1c7c45328990c4e22b84530c950b4e020843d0862333a14ec23b06dd06262fe8fe48087010c2ad829d031214cc0cd804f034e045436c83c32b5e00442b0860700ea08a4038805300a2142498f85d90ba21364b2f95e30d5a10ac020803d192233445e18cdf289210c4248900c853b06bc0cd81890db206b402185d90ba2199c2858509053a207c87382d2853b19cc33a866d0cce42ca0c4c50900861784285829d031206bc0cd852f034e06b42ec86730cea19b42e88667071e1a9c189944d0c8e3efc1888d6a871f176433986750cda174433381ad034e14bc0cd81af2cbe16dc1698313822a216485942d3903e086c324429d85a60c4c14e86fd071d0a76189829c871f010c04d83b117f64fa4a854313808645bc169c2d3071e1bf4189438f85a60a76021855b034e066c14e804f022a218442d885d10ca40ac43343138086026c440950485a720b416980430136142498f85e10ba20ec4a7286410e390b4e021809b0a124c7c2f0855b0ba2142c1d8853529ca0a742568075116e0b4c46685c908190b4e2ec85d10c8a1ab49ac429d8a12010c98f85d90bc21744333850b0a6a539425694ed1ff9062629c82e480870624298818906160b4c1de829d15d60a740c4830b09760b4c6738509008614bc3638313161e0d1e4f88a61159a1f6c5854313918209948b1430b8a6e426a169c5090a16010c14e82d307620c3c15385ef112e23044ab88b712b2324c4a842d383120ad41e3418983120efc1694189853a0ec40c484e506260c2c36186890dfe19e40cd831b0a8a1f841e4838f116e218c1a38940871f1bfc3f083c90086142c2848689103e53e43618d73053a17bc8ec94ed0df638d42ca8fa712ed0d1ea25892a86170c4c0c484e5053a010c285850907620c2c37e87e107920d1c4ab88b710c625044958917196616fc7d943478bde26ea185c29d03120c4c274888d07620c2c5884313853a2bac16986ff03120f1429e85090a6632dc274888d053a41bc55f8b69168222c45ba426da16a50e20c4c29d2136010c180850b0a120b4c34486ff0bf609b40d383470312239418983b10616274455f8b691682244c525434785a6066c02181a70a16142434486ff103e07820c4c04f0042008c431818900250c2ea7d8b0085a7010c14e85090a160ec446d85ef23650a7616983bf05390b4e169829d0616) (ReplayFast.packedGroup 6 0x334354810d0fba06b4b5b918302ca4d1c9a580ae82cb460c020855b1d350436008804107f617842e8848f02c903360089317019a174433386dd021a002a066c1ad001502be622854b188500460d5800b80220334320800a8023033435480af0022066402083fb0bc6156c2e8819b057e3b8c0c040af819a1bfc057411f8082156c5c88c390f1a328a057c0cd001619040058011019a066c35481990bc6174415f8ee30332156c5c685e30ba20afc2cb855d025211bc08f8bd718b6252405788e111ce01445ee41298ac2157c29a812921d5047e0208c9d17a22e4461c8ca309961e72066c0110ba2504c2ad86670d5e002c31f8595002206642f185d10ac2066c15f966f194e02be33a835f0aba316c0bd816f1292236455c884511a6232427188e6802300445c480110a66002c33386d90d5e18fc08f4011801602bc0d884871816002c08180cd0d5200442f18675075a4de46748041007a178c2e882bb18b6484c61c8bb5119e328a066c667001656a435740af8016302c0d7800b19d2010405786a917060f74237852f1032309c5ff8e9d185a2e1c21d93d5019a5a8240cc46f177601045ec8ce3181a20645ce43dd835e19cc33a86670a6a0f747e14b838b2e306c0768b8687bb3bcc5d0812980ee01c425740af835e002c67486670d5e2f7c63d8ea7177a14bc0088b8317ae33245f886670d5e09bc2ec855d0ac233c42a0853f0de650ac1ee8c3319760cd4057812897d315041ee853e977b002c08fd0e3035e17842f1944d015619d4339811f21a637ba40cc4cb10312eee2f186751dea1bb45c1853e9743178c33a83af0dda19b45c1889b975607742a341658ab625e2005c00b00820fec2f085d102ca4d1498b8199091e1bfc9e34165801601041fd85e10ab617440cc848f12f1002ea9a855b0ac2002c98b8165036247fc37f867506be5adc2f183ad2202410433a835f0bc60eb461b8e1a82cb002c98b953500820fec2f085d10db2539428781af0fba5a6c3548e9f1136335c6748041007a00445f48ba10e1e43743a5816517760a3c86c4bbb80824d7c9b78c088fbb4df45c3416580225a6c1358041007a178c33a8389077a0ebc8fe8115119a0594600400baa6a178c33a855b0ac2002c77083ad0fba06c48ff835f0dfe1fd25d6cbad1776152c5de4ef5875e3bce1bf8cba9dc701041fd85d10ac2099c8cd4ee180820fec2f0855b0ba259844bc4edf8b2e309407a8c1a8017178c33a85d100160eb43ee945d06fe1fd2005d317001532ee2f185d1260632ea47ec0410ab623f449283fd1271332666480409d7706645f2c48f267104361bf86670d5e4d240a98cd7025e2ee40868be49cef010401e870f1fde43746128bff27f62e1a5f2c26f0bc619d41d6918317ca0d9c8808d811d752f9633a83711cee2f9275dc04107f6307c64d8b91266630125f2cbe9230617642e88be5022a47f43244be5808200f4008903f0e864b9c0988be49cef312c1248c649cb7307c0a68c9c98b719d41af85e30ba20aec8804c37916e229c1da88ee8fbb010464e8bd1267e30123adcce9008200f481f8fef0fba309c74e90fa8b070d9c2c142519cb61d6c1288c369773316c86647259cee1c946134047809a011c5dc4ea78ab6158499283c12cdd335e02084390876335a74fc66d00a21e245d54ce9a6ca4dca005c1af008233a421d804119d2337c5ef800b17453a7602083fb26413a6e60b8c1f170e4d2c6164e77829e053460e4e5b8eb631a25f4c04b00922fa2619c251049630ca717d1b12d5227ca6f7c5d90ba21914ad4864888cb11946f74b278e86135a1bac5fd164e17aa183c257060e43c41ba4b25964a3c326c0ce5b1cee36047174aa195423a7a73cc62b00dd1e3e2f9878e86a719ac97883529c3b38740dd8d7c9cef06f40dc8e1c9cb73aec72881b51d113326218843b199138fe82b9115044e00cc2054e3b9b6a39440e08e8899e7110421f8cf299a309a4ac5822c85970b2c6684e35aac6562267bc43f219e33da710c24f00cd35be12c8d6e9c2700e401e8e0a9b3f03cca0b472f8e5e3cfa6aacd9f1e6e3c241678dae953f2a7c6aa472f9e7636bc79c872f1d0924762eb891c9bdf1c74ad495be98634b146188dfc9bbf10d421d8f8e9bb316249864dbf8e82135a6cec5fd090650cc2c34cef9ef23bd47b4868f26850b2e16382ca85933c3c79582c91b692ca62fe8a07091d05160a28b2897874bbc7e28cef0b0e4e2c5e14d7f8cd213ba6bacad7158e2bcc574907315e135be220911896532fe459481431bb1350e6b78d431f5e10f47c84d73821e1dc26b7c43f087211047cb4d659aa23d0c1258f229aa3093c12c8f049a8710ec2218f949a6f142c284808c8e23168c3884d35880e1232699c049008e35ba692c3df2aa933fe7a78e531e5a33fc6db42cb8596368a691c54b2699347e11f89fb20a533fe6ba8f1099ef10fc282495b81ce256a672c3dd277533467818daa999f05246ee4603a55a09a430193708307092c0c14cc582b614323fbd1ef0fee20a265bd32921fd2ece37f8619176532ce98d880299430f3413695d8992f429487f8ae09927325c510418587aa06122d8c68b0b6244ea618d4df1e51304634585b10c0a113c35a4c0f896e12d457346118ab218444624bfb806610a22bcc68b0af12fde2fa8fb896db17cc4f347658ab2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x63c0d081a51642011c00181a5164206842f186750ab617442b082bf0166409c11680af023a4402059c5e30ba20afc35586ad1dc6040200cc00b0cea006400181a1204e0694590804122364c9406640af8cea409c9ba8b2100820fec6358bd118722e4464d86c31901006600181570016199c0c781a1034a2c8400c8047a17600440bf8b890a69006600c86a914ed006633386af0006064c042800b0ba21b743398675031e06840d28b210a6a3f0c80780118cda074c5d5400b834e000e02396b90016000c00886ab0d5a4d240d591830201002e1bf804704d6000c0ad86ab00820fec2f0855b0ba2199c05792dd022a002c229801911be086c0594115808e02bc9ae80110182460a080c0410ab6329c67a8ba32696312a059c26b06e60c0418c88e1114e21c440b8879116d02be023800326ba004435580410ab64ce46538bdf067e312a023c0b30022000c2f185d10202121c5c182bf015e04543538047066a55bc6278bd705a631640948c5905a6313c5c18041007a15740c092e318d2323c5c788f502a506062ae8c1b170e51140a9c29713e904a6020803d183e4b8c64040478006045435380110bc617440598101090e0afc33a855b0ac208b45c6811f025206541d68046825302cc29980b30202121c00880af0006045435385610bc6174415f855b045a2f3c5c6811f2202229c4a44115802202bc2f185d10166040424382bf0cea156c2b086670dba1ac4b3783590252065408a41298cea0d642e885e3057e2f3c3b989dc815f00442f185d10166040424382bf00061aac35680ae820302cc008804107f619d40808129277e409a094c10101662c8400186ad025203047714129802201041fd8675277e0d7a080c00302a6004409480b3164201041fd86670d624c949df8bcf114a066408041298bc6174400893030576000c35586670dba02cc5908675033204561d6810da202329a059c0111712178c0088675000602cc0c0810d032a0eb422981550a1a126427b80410bc2156c2e885350356417c15f838f12f2153408a87f118be26943198994821b000c3558011008219d42ad8561204e04a4303810c8253004433a80030d56409c020855b0ac204a499c81b1179e08b467080b91c35060600180b302a71a9c53b411d8c0e010433a855b0ac2409c086c22d276503362ad93b281670334333810d0d624d240d580b2821b033400885d10cce1b7400186ad0082178c33a855b0ba215840ca83ad03560afcb378359220230e46358b91052a25da066c0cd0ba2176432240cd8022000c02086750ab61ab48139325276502be77180b2802306b408686fd0006010c08686a700224cdc02083fb0ce619b42ad85610cce32f468d40118006004402180af0199043600180110086176408e86f10de6066c0d7810d071e0774b1c411d8cce02bc35880030022010c75380cd835e066c08680cd188e30a46458bd9173a2cf408e40cd871e14bc29f40118022199c05786b10dfa02bc066866700221ac400180430db201041fd85e10ce617440cd81af0352054c0d7819b030106a633a835b06ba178c1d783c72d6a0da20c0d3b10cda226a0a9c52d29c903362e885d90c8e004605780030d4e03340cd8010819b17642e8835b0c91004605780030d4e03342ae855f008658640088100821b19b49d88baa820301046178cdf18962f7c6098c9104a61c549ce40cd80061a9c2ec85d10c9102ce2f185d1057a01041fd855b1c5d02be001800b08a6012e0218cc48017000c35686ab0bb21744321400380160654001400b8016088c005804b223619d48139325179e000c02083fb0bc2156c2e88eba8097066c001c00b0446000a023c5332201000e005911b0cce1acc31e80028023011c3c48c588007335c2f186750096002c392911b0ab617442b080af2d6e000c15f87dd2cde0d641288011184a30746428c170352306c4368a9a8023335c9bd886f0021000e0d58002815f002c0258edf19ae000c392911b00820fec2f186750ab617442b093bf03560afcb37835904a239dc43e8901115a314418f83391935012e0d6800280232fcc2a58bf48007002c88d86670d66000c31d800b223619d48139325179e01041fd85e10ab61744025801117c9012e333800b0d6618f488d401199ae002c88d8675204e4c945e785e30ba23b7c15d825100960044456875a8097309c5e38bff1d3a012a008cedf001600449a0937b08de0444b159213036e2eb2001c00b0446000a025c8ab22f1000e333800b0d661b6488d81af1d4e18f4005867506ba1c9402085e30ba23b7c15e825100961f740578c251d3a000a057c04107f600449a0937b015e4cbc238939d18e21cdc39092d480973b7c02083fb0bc217442478cd70ab61d6c494887d12aa253c48087db115900461288cd700824d049bd80af0166132c644939d25020402005c00b032a002c0d68b8906fe002c00881ab269206b48c1804b0d52156c3208b8d023e178c33a83ad2201012e005801103564d240d691830bc619d41d681530ba2199c35790e30dba18fc00c8b8318f603346328c330096043409591008097012c020803d009e014c5dc8115199242845ff8b871a2e0ab20b2ca9113e20edc587410d979a03f482140cd808200f464e8c051cb62e4461c8c6b18a610ec14a804b0559004600581950022002c9a480410ab6) (ReplayFast.packedGroup 6 0x14444dc4ba1877a2db40f5928502de14bc4e08b9da8a215124e0d08f077a2db4942816f0056428ca634137a11e030468281eb19f235b42378333051e1b249fe86ab028a04dc31e886d057a32fc6a184c509b22704a918cf7173927060f58cf91ada270443a854b173b093c78e4137a11e0304682846f06660a3c364863d10da350c26284d9026e02dc1758d0f1a9601946a941378e3e43743a081371c8a5b347354b91934226944cb899d205626625c7c3bd16da09fc5c3908f0ff2087c5c6c26518cd2e1e1de819525092e0e07580e31b25015e1de8b6d250a05bc015908f214609fc3fc8203043e00cc29780c108de2e0c2468195031e4944977840f299610bc30d8da519f20a3c2a2862b14fa051402b899f197e270c43a824f1646369a5c1c62d211d0cce199817310152db659080c1077a09fc90f913720aa423c0b98177006a18b469a4b6b94d22dac5b68a51170309fca884b6d8c2a0f3413c86e71096211c383852f14ae442c3288cac96d72984534897f238a212c3dd91852b9d251e2f9818714b51b3e2f9897d0d9d25164a28947124e5954840403f807e334c2658dcc80af35dc6878e6100ae399259ec0430d690326876876720ee0322442c38b11092cce3108586965b071c5e593aa964706ec75446f58bba147437845798d762fda1e1c99f0df21b1429986f50a7a14ec59190050c0215d41e183c50af2102c01391d896471bd457586f90d1214cc29d8b01159a454c58546f58df21bd2590c32b1015125624a87bb2c852ac698a91d7237216d49484aa782aa238c97e47c5878a2e221aec1ad06b916862d087c525ca50b215bd569056e3e4a54dc4bb22be417a53bc3cf076a21fc2e28835108e3f62470d16711c2037a52ac32323724c5465a947e91eb087447a494f84ee0c741d991ae864f0c9c4a74a3b8c56165a51cc5ef0bfe09fc1de949f057e09a466d4a35916e23bc1db887091970a04465441b81d2124420d4a178bea2db24e7d66715312716a7f8e1891bf237ca404993a2c24aba4c4d0a51665170e2ff85c292f32da44bbc6751fc2432a4aac1950fa9253e10e835890730ecc41c4807900e4aba4a4c3cd144124a6a58819b295d24061dd8d5a91fb0f4451048f5a0a6199a470c0a50b2d237e85894c6919f441c17982ec919b03f48884003800649da1bac00306e922b60018b6a9157000c73c46038006180a452c00327c90b6600182d89137000c51a48838006273a43ec0032c5121e600189928a33000c28c486f80062622436c00325b5045e00181168b53000c2d4406f800601ba435c00321c90a9600182a4908b000c84f481980063782176c00305d90b7e00182de85c3000c1704817800649f223ec00308f91f760018bea8f3b000cb11478d800628ea2e4c0030b910ad600182b48f13000cb49475b8006220a392c003246d1c5600194848e0b000ca5b46f78006538a36ec0032ab91b66001901a8d87000ca2946798006406233ac003293119ce00194688cdb000ca3546678006339a04fc003013d0b6e00182da8237000c08d4633800621aa1a5c0030695181e001940c8bd7000c96c45e38006331a240c00309011786001928a8bb3000c81a45d1800640ba2e1c003204117060018ed08b2f000c2f54583800619e22c0c80320ca3fc22b0d63f15e108c641a8fc1107a2024a8e90810b020f24118455f8bfa4b2a20fc3eb083d157600191cc8ab7175c2ef864289c71874aea43dd805a00cc234882e855b06cc15643afa99a3f0a1d6c0030d8a31da1c7c5f90c8d0da6191836c86bf184c3068a3886b7211c22f95c6863f2b548be8b1685a727146f842c39f7e000c07d923c857b39a476a42ad9f4e0b8c713429d85e60f9a128c66b0d65088e22590c483bb0f3c54541cd99a2089a0e2c615194106a60ae81c4832719dca664181815a2c8a0bfc3df0539054e1878b2c8083142402041298cd23a0a08fc2a114a9015601e8054823b1a0ca5e411584c2160a086c119242104060a68c06819b17545c040b380720b0a057c03b1199026e2e185c0808f03c471640458bea0112020cd7f225500663419050802b00ec3824011886e0052005c0ed142d000e00c801100061aac9ac400380224d6400586750006069400c801100e601dc33986ad00822644b41928721d101062e8801100ea178c2ad8561057e08a40804019808e178c00181a70cea063c1d681a5034200642e886410dfe0102023c01100a6000c42281a5164223f498086751832075487440198cce1abc00185e30cea17440d3818f0342069436e83ad003218fc020c2bf0cea004403a85610ab608a41af80030082306488081b3193a2f440328bec8033000c0c78675034e174433386dd034a19cc00886b30bb217843248b210a6a14b490d90e88023000c00c8667008e0564008864111bd004600880030342002c2b08675204e156c0d29375045a2524023809b0d4e2e3408f8b892201026e00880030342002c33a9027034a4dd44a485d10cce1b7408640478022088c00c401180060064083800b0bc6174433381570022114c355808d070a204c36e82671292011a008c0030032002c0f580410bb227f44a4818f034206940e6801117ae1bdc664809b19c6327c6578bd9199630341c58149099604449218ab1154e32dc93f40478576043200cc00b1292000c00c81590cce)) (q (ReplayFast.packedGroup 6 0x360c0ff8245058a383c47541399e92041c0d98e4d039e3a1408981231e8a135c39f84af08de10e2091ce4d1e92073c742811303aa3cdc0e98daf03d601540d98c7f09ee05640a781230932041c0468d5d1e120bd416788971126018409c85530a721394398935b06e20e7c43787450fe622544488373063622dc445876f0f064b0c1c5924f1dd60d02091c1b31e92073c0e9814f00aa048c029924082473d240e98f3f1db239340e78e85022636bc0d98c7f1e761cbc5d4843302463c043a18dfd20922e9c794414f88a6113c224872e82471cb43d093c527522f545d08d3880ab01546fe8bad06e6091c0d98e4d1862043c13493cb1e9501565918bad0366048c02a8eb71c9a068424d405580aa11bc5d681b3029616b40a78d388b5b048c5d681b31c9a06ac24dcdfd266e13640218b6d1971048e0918e4c829f516c14f4123975a3d140a7805508de091c02485af1d6e126c86e829f1a7216b409187428b5b2eb408985ac89372eb408981b3093516be08981b30872126e39f9048887343743a581a51a7250846d781d10935048e243848b1e7e367c79c40559e92048c2d78d3908723adc02a824716923cfc72687f92821048e21c8eb70b5e34e40758037175a052c12381b325ea42846d78eb70106022c81b88810eae43742578123053d16be5d68373048e06cc0d581af1bfa3ccc19d92c488732eb40d9818b1c9a10e46d781d120921cfc87e874b093634e40d1819d1e663bf46fe449b9e6e3934049879e88732eb472681410316091c041808b0366069469c904916721cfc3a190dd16fe12bca10812389363cfa02ac4391d6e23ac0918e85012600dc5d68f3b08723adc72681130ece1d0c39f874b028201542d780e31b5e074479b879f910a237a2d7c04d048e019c81f8f4b086a10c47a28f390b5e54e23b3ce4d0b5b06cc8244439836601d40418087048e2eb479d8055087234e40758037009a1d9c7a585ad0f3e10d42188f452a723ce23cfc0eb006e052c8504767975a052c02682470366523221cce4d1e762eb40d981af03563ccc6fe833b0ece32e2091cf3b0332048c21c8eb6824734e472680eb02461d9e26c84dd266e3d12091ce4d03664e3202acf3b009a2eb412381b300aa34e401b81231d6e39340a087671e7e515c219903f08721d0c742811320911d9e5d681231d6e39340a080551a7200dc2378f3b06e606cc2418f3908620fac21c8e8502261d9c0718daf03a6412439f879f07fe1f1c0d095fe8f8f4cdcaab85b70d611d9e218804d048e40fc3a1939f02663d1426c93368873073c7a4412380aa34e401b846f1e7601345d682470366052c07581231e7e120c79c84310f8e3a140ca8ea11bf9048e79d804d036610cc3e3927b1d0a43b409193c504c72e346d74123971a42f202ac46f1e7601345d68247090e122c79f8f39087200f41318eb7029603cc09180550e063bb485e876704d209746318f091b060b1411b42639e762eb47268141175201541318ed8975342f4131c1d31e91048e79d83eb007a10e40268bad048e021c041808b029603cc5d487030f3e1d9caf48f4b04c63c241008055217a318c1628bb480ab013421c803d048e1c0c3d38123010e022c9e994c500aa58ca5dac24704652eb6794808300ea022c6cb4bab83223a125d1cf4b088210f45d0cf3f28123ce25cec2470106022ca0887c71e7e11bc2574b8f9d0a2e360ec8f48970f038c596418b9c9a044c087818b1d092db619d8f32953b0ae46ed8ded15392c9612d8066964706547424aa58e7a4daa4e0c4f71bfa043c07981f722064e1c26c84dd2bfe26e68a48f3a91d7069469c48df834e3cca2c7c08b048e10941f487348317062c6fe41f783d6374489e8f4928ca192c72681eb1ba244f47a481951bfa043c0cd8f330b1e519479f81f70d5a3d14aff88eb066a0cfc7769251006651820fbc58f03d644f46e88e4d1e92519479f81b3014218242e0924f21fa1d5c0fb854b0d5a3d122c7cf29036607ac6e8913d11be39347a494651e7e1fe40508609009e01242e0858f1a72065428f819b1bfa2a9479992bd0e6e1c8492b903f1dda2c9412d820325ca3d2ca30828f26de3ce246fc039006e37f40c88d388ff310fc21984391e8a3cec79c84e92291182607080d88b8304fc726458f836648b2273c1991d09035e06b8fe10cea484a1ebc10f24ae0cf4afe43a784de405210fd01d1d62407470a4137984635da02bc3bd0a5e2db413f87f904060e9c942816f0c1200ac84790a300ae0ccc2e0858f08f603040c78cf908fe04dc6b6846f051e087c09d83d727fa18f468e8ec513710f5e1de908f16da4a140b786090056428c02b858f018209fc19985c1170e11ec0c7821f2a8a020467c847f026e0a3c1eb93f10a163b5c6f343d7877a2db4942816f11bd087e84785ef077a14bc5b6827f0ff2087c10183a7250a05bc304802b211e428c02b83330b822e1c2c7847b0182063c67c81371ada11bc147842f09ce0f5c2a28d1d138237c431e86ab17f226e665f8875049e38a45918d888b1f0ef45b6928502de09fc3fc852f043e14cc5c844e7877a09fc3fc8b8d211d04de1de852f16da015c015827f250a05bc19986090b822e1c84790a3074e1fe41018207006607ac23d847f171e04dc5d0899f09ce2e7453e44e78d921ab4352858f0b06131427284e72d16) (ReplayFast.packedGroup 6 0x1cc439e813509b2015475b8e4d0136035c7428f49232203e400b93cf03fa3d14044947308a23cea06bc055031e3ada04dc0551d6e069469c818f1d0a024c726809b1e8a042c26e8f3b09b23d2406b8dfd0316050c00b85412292143caff816328620492085c0d71bfa015475b818b1c9a207465c873f031e437487e874b034e06947428f331a72024c77e888525a63ca479b83b311764aec6d740d780aa068475b409b80aa3adc0d08dfd034e3ccc9f980551d6e005c0ac86ad253a192a02ace4d00aa3a140ca8dfd013634e407581f7019f40448f1409b89ce015606b81231c9a044c02480551e8a056c08580cf0b8207dc3568f4b174604c466284d9220604cc3a1872d11e63bb41338e371b5e573490b850f2586026c7a441318216005c098922d1b5d04c602a8f4508923cec2298f3f1c9a033c2e0849105f9048e08581ab1bfa06bc79480cf03ee26c4799410b9c9a044c69c85c103ee04e409840d7802e31fc08580f301d6039479f8d3901ae36ba085c1230356393408985c103ee34e409c816700aa3d14091815503ee042c9958f3f09b22eda09cc73d0e65042e69c81f7002e2174575813925ea01547a2812302aa17040f584990942042c5ce8313011904e609180551e8a17040fb81391e7e06ac69c816708de11c479c864b0b5654e209cc0551e8a005c63f84530b91048e0fb8e6f1bf9035e24380d6813701547a280171986513c79d4055824637f409c8e8500aa07ac04d933f03623ce4a048f3f1382393204dc139024601540f5854b1e7e026ca0481b0813704e474281231bfa044427b80171e7257fc21d924309b2026c047809727fe36ba09ccf490a3e048c6fe80551e66067c79f8139032e3a4c0a7419f83ee005c2a5899e832f3d2428f81231bfa13dc0fb8139029e0cd47268c612bfe120c17389ba829f048c6fe81f71972393209cc0172cd1048e591801703ee267c27b81ab02461a343598d3900aa07dc00b83511c9a0ae43b9811326c225cc38f84f91b7d048e0d58d39019e015479980170b8207dc0ae81f10eae43749b08773051e25fc55c83b3200a261c942822c819f03ac69c801701ca36bc04c860880ab06bc02a409b9e9207dc00b8111275e1cc43a481630a1e150202acd3903363a140498f4903ee005c0d68dfd022201542a58f3f01364ebc398873d0e92058c28796690b8207dc0998e4c813713dcaff84831e3254f202acdfd0222024c07584f70b8207dc63e8c79270e4bac0f99333266a015426684c70eaa1d642fb8f3b0e9243bc21a816102c6141413b831d08be136c04d87188197161493240559bfa04442e081f701d64ccc9c3846f27b657fa00bc0cf1b5e2e3c0678daf02723cfc00b8eb7024634e407580cb21ba01547a28e4d027e06cc089829f08de2d2479d8b95273d04e609180cb21ba01547a28e4d002e3adc0d9814f1d0a35a469184d909ba26e2091c0551e8a005c75b81231e7e152c09c4123819e36bc09180551e8a393426e8f3b090e2d2209cc0cf1b5e01547a28e4d1e92076474280171d6e06ac4e0412380aa3d1400b8eb71c9a04fc0d981390e7a1d5409180cf1b5e065c90980f717c6318a0cbc0551e8a005c75b8e4d0366053c7428d23090e3cfa0a7c0cf04c504e672680171d6e06cc40e8bbf175637f2065c73f0195048e79f80f303e9032e00b8eb71c9a033c6d781b301962e3a02ac0171d6e033c6d780551e7e3d240ec8e8501e6065c7264055802e3adc72680cf1b5e01540d9821b02aa056c6fe8f29021e4dac39f873d21fa1d549b696951e6606bc69c40cf9c9a005c75b81b3027e03940f887550e7a033c742819526d637f2067c0171d6e033c726815d018a078409181b307c6053c0654123802e393475b813f01ca06cc26c9394819f005c0ae80c503bd032e09f920c802f06cc7268f49039e074c0ea8e851b5e3cdc04b80170e561ca43a0874b26d637f4442819f1e65005e0d98e4d1e92074c0e78e8503aa3cdc00b80cb1e12048c7a281591b5e0b3c17a809700aa4e0470780cf01c23b6469c923b1e7e3cec2298419274a231c44c41239b5e0b3c26c814309ba483479d87450e861dbc396938100c63b6411b8f3f0af651d2065c05100aa490406582c5002e39347a481cf1d0a044c0e98daf0366048c7a2814309ba3cec2238f3f1db24fb2091cf4903a6032c410801709b2073c7428daf012e393408981b308a6112479f8f3b275214fc394850f1d85032e0288f4903aa3cdc0e98daf039e3a1402a80cb1e8a0904122857b0272114c2278449024509060658f4500a2005c26c8e4d1e92073c742811303a636bc0248055036600cc0ff82031dda00ec12096191e76490404b8453089e3cfc79c93a907d61c02091cf3b1e7e3ce41f5841c81973d240e78e851c9a044c0d98143284a005c26c8e4d09ba3cec0658f4b02863d240e78e85022607540e98daf00aa06cc09184471e7e3b649c88eed04060d02091c11303aa06cc0918341a12a04c40a7c73f0e9614fc28792b0824700cc12084288197112c6ec858917f5005e7a481cf1d0a06cc726811302463d1426b873f002e3cfc9a681d31b5e1d0c39680971db2032c24e8438827301549204017836639347a481cf1d0a044c0918f4509ae1d0c3d0872d03a636bc04b804900aa04e42178455089a111c79c8f3b007a0fac20f80170af6))) (q (q (ReplayFast.packedGroup 6 0x14bca738ae315a62aec57887cd0d722c520ecc4bb096201fc0e781712d3a2b8c55d8af103b213e41c58e9883b31b045338abb15e20c7434b95c309f21a1c4248cd51049053e03f852f15c607c4b4e89c7116a07640a784c10976151c7c183e727ba42dc6c78fa083b3271c03f969d0a5e2b8c0eb84f7116a3fc442687091fa1053e4e3807f2d3a22d4880852f15c607c40ec814e83e312740eb414f9f5a3e040a7854683b3271c03f969d15c6440429781d703b22aec27c8af083b322d424e845d0d8e053c7c1851d0cea072c51441d780fe2b4a0a7c6c707ce2da433a830f08d611a4503869b029d073e54b807f80fe0ed45458c3700fe0ed40e7966b0fea2a24297925b23b20c2c54987cd1575073e03f83b522020a3c3408a890a5e496c0e487f48397184c0638494839317cc30986bb221620f441a883f0f621eec7e087091fda37047f891710dc20d3c16686572b2d02b613e91b50c3a48b42ff830f2b82080c15d407f8fea062c52f95cf14b202b4534818b14be299c35d8a51114e476484d8a630a76271c2518a0d04f201fa056ca590316297c3638a6722020ec436f86130fea2dac50686d90cea46d492d845b015a17cc24e84770f5e1ec47e0883d0dc2193c885419f8c661aca0c5ca59039229644e38a5114ce44041d88461033e251c52b9545215628343f387eb0eee1eec3a990b5031507265288a6722020ec40e495eb20e6184c52b9545141a0f34b058a5a8393299c0cf882d14b9067e453846110c6204453487e9107e45a48ec8a62832f5794531418b82be09e41e581c90c2e46040639189092e20ac078843305aa072c190824b027e22843b841818f2a212c32d41679d8e370c0dd8e5e823352841dd897506fe0eec8eb86c910de04648db832b0faa175c145857706da0fc438888e2829f075c392413981fe07f2098c8e110320362091c7e710963f8a025c6ff171217ec2d58f190aea012c83e410b8d1a1b1484d837f06464c548dc85b50ba20db4553850c817702ec4fd40d784562af204dc44924a500960128dbb033600946dd81a71b0e026c6808d7925a2365204dc025035e36ea012c0d71b2a069406b8d95034234040298dc700a236a46bc80251ace042c6d0809b024651846ea857d0b22239a091c02700ee103c6b38d79066a003c39b87a900a236a40858da100a6371c2b185711baa093c2be84370b35026e6bc80511b5234040858da101ae3654012807501360cd4091828f0d7208a204dcd7900a236a40858da101363382091c0531b8e37142188d79027a340400787310e6e1cec3d387210fbe087c0918dcf09ba132c281412380a6371c6bc813d021e048ca0f927e8247014c6e38431027236cc0288da902464ec46ea84d90afa107a085c29919d9026e6e28d79027a043c09c8db300a6371c01280750ac6026c6d082270302498c09240d780a6371c0288da91af2009403a813f0262042c6d0822719c20a3c2b181671a025064ad78d67029e37141f5818b049e092c9348dd5002e11c406b418b80a6371c6e284311af204e46d992790303048c302414f80a6371c0288da925ea15c46ea824f086e21d4237814e82cf04c40858da100ea009411380511b5203041548017049603c40b38d79027e07ac0298dc725ea00e40a78dc5086251b4850414f804e01dc205410b9af204fc0298dc700a236a40398075007609240a78dc5030206ac6b38ced02160a3c39b8b9f094a372a0c0c0511b5204c46bc8d01053233b40cb414f80a236a4124803b1af204fc0298dc725ea10c40a78d0128320a643878ced21ba359c9b081951b0d053e0a781678356359a0a7c0511b52092401d8d79027e014c6e3807300e201d403b8ced02160a3c39b8d61094a121c6e5413180a236a46bc807300e201d403b814f1ace04c4a0c80f11c46005c0b38da119da0a3c2438d6082cf00842438f0682630cd46bc814f1ace003c39b87a30e4243f401c813f027236cc0298dc700a236a401392f51c4237540b38da103021c3c9288dc50262158c0918402826301446d4824b002e009403a822923fe0a3c6808131043d06060298dc7004e10c49288dc482cf0cd46bc814f1ace003c39b8763007204fc0298dc700a236a4039807525ea09241009201042e129481f8d010ac6372c21884851b89053e19a8d79027e04e46d980531b8e01446d4802700ee0d446d0814f0356340414c92010ebe1d84218871f1b8a0ddc05b414f8356506209ccd79029e059c0c081391acd06060b3814f00a236a41268d79028206040ce81911b2a361c7388bbe8303340401b80531b8e009c0d08181031610dc2188dd51b8a494446093e28317059c0288da9049a35e40a092f506f5059e0128075066a059c6d0822703160ac46dd833b032f56bc6b3418b80ea0cd401281671b42089c0a780511b5209346bc814100a6371c97a8d01006e062c6b3813506761d0c6dd82a7002e03b4959806708623754a308dc483170cd4ad74167867a0ce46b381ad1b75058e0ea8c18829f014c6e38d7909ba373c03b8073249104e68f981348263092c31f80168247132c3568dce82170cfc00740d78c7e372a04dc299067e086202ac0431ffd013602680ae802f035c00b80551d6e042c04d919101f205440fe410b80aa3adc0d38dfd00aa3adc04d80d72322393474281c31e6e22ec7948f33257a) (ReplayFast.packedGroup 6 0x1cc038804f00ee009447b86c5095e186c2fe852f08f614cc241859704e61bc40dd87c300b2245443080c7112a0f6c0fe802103e9016630f86b9030e1afc02c8931125e244449691690c1e11842f6907480b31ae430d86f100b612640dd87c30c3e013c01281db00b2246448f81630bda1fc487a957483b71ae402780250932014c028880325861f9c3f287e9211613dc6ef85010f9620fc3f78c410aa21abc0f5863f002e076c429896710ce257c5e08e470be2256a0edc1eb009e0094028964d0cfe499c432919712b6391a02dc95700b6245a0ddc61b0de2552c2a0405b928225448158aea80b314f442d40238046232201fc3d1111d008e02c8023007e014c02780250376016c0e3885911de2e240d3819b2b59016e027802500a6016a02cc023007e014c0278025037601640e3805bac2a398a02cc05910b2552c02d804f004a014c0dd82cf111e187486b86430b2a23dc469857f03ee239a02cc8590fc2016c027802500a606ec167968b0a72223c5b4805921ae1b7447b88d90d9628d444341bb9f0a12447bf41878aae15644ae402780a2085a011c023007e2324039807110b207f40134023807e552c01188f680b7013c012805300a23c6c2488f1e804f013c0298ecd004a399c0dd84911cc5008e1e4803f00a60144027888d00465a2c7d58f250562246c2be884b108e14443e087070b5624640139169123d009e29988f91fbe2442011c6df004e14cc02d86df0045058e48a891f10622442013c053111a1b7c1e4803f0562211c835802700b617ec5c48b8b0d121a441e28c3d0a62086c29f804309e21abc258859502c623e440188fe82c742b44a2402780a622341e482b1109a1c2442387070dbe1b2c29a83c922d2009c2a381d5046d009e029888d0dbe009c03b8c3f081613dc35c822d12123f4448c403f807e086436586fd043e058c11b85350047058c11b83c900a622342fe853f03b6098c06080230d72123c22d82cd0bda45a441a8fc105622534490818712650b36039807100ea01dc4b1880f1f8e24b2011c07300e2008c0138077100a103c460868b044a083409781b107620a9c1de8b3d0c8e0dcc305861d059a1b9c423906b0e0e4cb48de8926859b22cc45e95b1113d098e47b8263108e0ac68528ff11235098e46887070cfe20c48cb887a846f14bc1e48053111a01cc0388027009e01d403b840b0d7208b411b851f0a8e30fc27b826310d22484264890e84c7234433f88c31fee451c48d42378a72098c11b891b127624bc48587cd12b9098e490893f1266243c3e68962846f42948fd884d125a242448c898f127108b64ac895315d626f433f9082843f01cc038803f04321bf410f81fd03d608b429c823684830cac874423791b623dc469916511a108b6029888d11ce236447b8ead11a1087e027821f10b25a5c0df421f80a62234ad6817111ce057446c969111ed0086011802117c1086e49988fb125e22e443b8727124d086637f86fd00b724c44b68053111a259c34a895700b6247cac0852f1295016e029888d12ce429442587b1004e01dc486840b0d72257caf2891e807f1bf437f88c9007e016c10c886312b213640398053009e01dc286881f1265086637f803f00b6232410c893f1c6613dc499867f205640044b183fb0d71086637f803f00b6086c0298925111a455434a893a80b72324498896d0432200c49e87e92d06016c36d4219ac2225b201fc6ff0432252c4648931007e255a10cc219043e5774493421f8432087c575422b879e3fc210fc8c900e6014c0278077124e2494286852f1b9a04dc47d84dd221d0866464807300a6013c03b8219007e086c49a850d103d086e0288e330d565a0c33b836c807f009c03b852f0816577403b80730a1a014c0278dcd007e13e40d0819503c2004c42f4219919225644a095dd126e43fc4238707227e14bc481405b8792016a10bc37f06d107de02980510c32164a0fac04f0dfa3e9a0f8d0c70da507662f995df251d075e25d86c7255d073e939917682eb1a341948582829f0d741ac40b980a60f74216407f80fe1fd2056c6152a3d01fe05c807f015a427205cc0b9029e44042ff83b10d8e05d413d89770c3a46d418782bb05da5024ae086b9207505d60a780b900fe23bc0e7852f11e24a7456989c715c61b04514910704f2185c063849f162a47644e383e7037d02b605c89c7039e01fc533831d22020ec40568ae2817301fcb07969d017214e455d8ae30a5e07d456940b9829e44041d881750d8e02e4140846b0bd655fa0bac07f039e583cb4e910115c62bc430983b102e214bc56988ef07ba1b040c98175293a2c5451482790ef905d63638961255e130c01a414f829e186ca9f807f2202073c2978ad315c612740a7861b0bfe0ec436389c707c228a44708279018e46141e58dc91b7a1efc376870b231a14da056c8ef0d8e05740ba81d7145219d40568c8683af46141e587b70f223f2a0a7d10100fe073c2978ae303e207641d886c703ee075c879814e83af17742f485ff16d20c3c15d864704d216ac3918878829f01fc47781cf0a5e075c0a7817115c65a7430986c1145209e410b8af10efa488c3458b14842f5a7457186131576570c42587bb257e10544468d8e83ef01fc29781d715c6053c0b8969d20be2aec0facfdd15e107660fa81d9029d07d625d84c100fe)) (q (ReplayFast.packedGroup 6 0x10bc22b8f6b1ee23df401e804d1df20fb47a9825b01c9024e75f8e59032a3a3c0da81131ef6055404d8f6d09ee04fc26c8bbf0e7e1d0c0d590dd0e961e846a38093053e4d8491a816108de17dc28782770a6a4014a9c8f6b17aa53746368bc12be50fb6303927487d73afc03ec0eb00fa351a080c0f3087e04021d3d55b06ef1134a0a40b381664e5c7b54351a292556a170c1a51a8d094e7b5955b1e4d019e7a9825300ce3be216dc5c91b7503c621d8443086a0fb47b58f7d1eda120c21392090c7e5662072c113009206d40799426816b3dac97680491efa3dac26e8143086e4bcc05a8f33086e00dca6e857b0afa166478b91e5270a038c6dd40b5886e00dc076825923c901f607880e51e6636ec03e9213061e318a03ec0f3090e3dc2033cf531952093412b825b1e2e3ccc7be93ef05c1017e30e82db0c8900067b88d4702ae04143d180011efa0e9c1bb807d1eda3dac7bb847124e2068470340018f463dc46a380ef00e600041f58ef8800316546a38f7100e609ac02f844500020d4406b802f24e9017e3908f711a8e03bc039805f089e3dac23880b480bf3db42ca8ca900e6116402f8e07128621ac2b98bae80bf3ddc7b88d4701de00dc0a480671c423c5c1b38f6700121c843968d4700be502c14795531b7502d69ea8009831e3a3a000c7a30e4203bc703842f089211147bb8f6b2ab605242388001080a241405a856300120a3c9c19029049e3c5a1f5c3eb1eee4e4472c43eb885e11242278f6d1ed60fac238840085570aac2b7966e87db10d421d8f6d07da3daa233c149007210fc3b442658952491a03ac26500e9117e6f993b4884706cc2e44329889e01f4a30936304d200cc10283291b224eb217fc13d0072012421a940484872c441e883cf144647a4548407b80f64ef2010c0210c9e451a034c62104863ef48ef82ff08460354131400d8092094c19e8efb001e01a439b800d11510f4e2618034867f0f3c02242898182572481d820e812b02542998af32cba45a458e417d82de05f2107c30f04f6562208ec30f04f60f7cac4903b2b9102c63ce8e31050a47a430e83d308ce05ccac18034812b2bcc08e8ad508be025413f83bd0162533c0ae8b2081631f9c2ff9104812b2a6408e82890b261a142d785650bde20d404a87c525262cba04ac5ef106a1f243d782890b5e159c2c9820f0aca00ec18e811d051e1a142b1845f0bb22bcc25a91e709aa166c267847501de0cfc22186050e1e43749af80b1012a53aa302c7c512d517be5798ad5211632622ecc3b50d9d17061da86d48b5f2b54b0d8af2823b16bc56a406d842201b47c6880102ba1ecc3e7811c8b5f2bcc2c989f90b5b0844b0d423384661dbc5d8428995e60a2456a459b896a0ff426a8149099d164e5378a7f1506017453c458583d2078c07c80da84db568c1e7826c871f16ac1c7457f89f22a2a2bbc3c906d515d61b3876c8a2b46ac28a845f158d15c62ec811b0361154e70686da8a9714cc54340c7818e21ba253c747094e269a29bc8f12539144612e8b1e8a074b3415c825d06dd0b0681288e3058113ee2988b0889cf2a2c1e68a1c89b7176409744c98ef245a2252c1711f25128644685a50d1a1dec35884e9266e3ffc1c3923a8937471c33083cf231d125e37c83e4881b103475a80ed1a39125621f84431f4505d62ec95308037006c0ba41198036046202bc01b00ad124600d8a9a890b006c4654479803628e223bc01b11e90ebe00d83ae87bb006c1ee4439803611e2214c01b1a3d107e00d8d36883b006c27d440b80362fba201c01b12550e1600d838487e3006c48943e1803626ba1edc01b0bdd064e00d81928797006c9db43c5803621121c5c01b21710dee00d922a86ef006c80f435d80362ff2053c01b014d0d0600d8b968673006c62b432980364e9203ec01b00f90c8600d924a8627006c8af42fd80364902176c01b0e490b9e00d922285ab006c8ec42cd80364812158c01b0d2509ce00d91ec84c7006c8dd42418036321a11bc01b235908b600d91a2843f006c70f421b8036466210cc01b22f507de00d913483eb006c86841db8036449a0e3c01b224106ee00d90ea830f006c8014163803641a2063c01b20a5023600d90a880ef006c6cb407580363292039c01b102501c600d906680b7006c4174035803600d202cc01b0119014e41389290dda199c28d80512a4e1502028c01b077640f2027cd5f1e7900fe7c3854b1f05009e0e38e24804b186c2cb40239f6a59fc7d540219fe61b8200dc01b004601c403b8533095d006e4778027114e0094010801b116e0cac8f4803f1016223c42c949710e100fe1ea8240804b07dc4738021004e229c18e8681071230dc028804f0c1a1a545c9947d111e0f2417a830f106621c200dc15d0042006c0b8816f116e236401f87e9109a009201fd4f51191009602990a523b6239c1e68fbd111d006e42c80250a3e06cc0ae807300e201d403b801b007e008446c8d8b11a100fe01091e1007d00960ae802100e601c403a807700b206cc0cd80250036016c899803e80b70084029805b09ee0084011849911b615343f7865911b101660c7885902de22dca5d817102ba066c5c4805880b713cc46c8d8b22a212dc4924059804223641e49145079245441ef87991139008647b86fd00410096011807100ee14bc25740218046) (q (ReplayFast.packedGroup 6 0x86402b40cb857233ba05ac2b90e71028603b89d8813717740664093aca2077203ecb7d012a2dc203aca6d15462e4c516406b84f20f34913404da5ca304481d403d80861aca004c1c10ed5000600083eb001e3ddc72c80091ef613747b6803d00d636ea01ec00101c60b82004c0011cb2002401e8dbb01c607040498d46807b00240d981a5000232a46a380ef01da3dc444d8f3280130004070800f1cb200f47038c612ab606946a380ef06ee3dc2000c00f1eee396401e8e07021e00240268dbb00ea3dc4823800109f2063c0d28e8f1a8e070426b873f0e8643743968c5d093a4f12000ce59007a381c087813d024a003c7bb8e5900fa13747b684d900ea3dc421f803d1c0e04f401c804919521cdc81f80011ea60f5c126825704b63be478b8f331efa080c2c48dd901960aac7dd82d70b2d000672c8049007a381c01c813d001e3ddc03a8f71087e1cdc81f87310e7a01f426e8f6d09b200247bd90470002005c12c8f7d01e24daa03ec00f1eee002403a9047009a36ec72c803d1c0e043c03e87310e7a03ac26b407d9cb200f4aeb40759ef6013472c803d1c0e043c09e807d013601d475f409b801201f40508f6d088e003c7bb8e59007a381c087813d009232a408384af0bfa11bc04d84d909fa4524212947520463dac1f486190b1e1cd41ff859700b21e6c0ab873b1ea6049c12b825b066a210c7998f7d0542180a04dc0a11eda111c08384af08de01f40268dbb1cb200f4703810f027a318409281c10e6e3a3c3909421013502867bd807d001e3ddc72c84dd086a00f4703810f248501f624c800f1eee00f4703955b09961134a048483095e4d5c083900500cf4f1c0d8404d9ef600240078f77007a381c72c8ca9009a10bc21f84fd09fe3dc42118c60809b0024007804d1eda01f47b8904703a603e40078f771cb200f470393e1245a00b40478d4704a6028405a824700ce055c02c40b5807251c49fb40a181f2591203ec00f1eee396426e803d1952519407e8e8f00fa074c91685c91a8e113422a955b016901f6007803d1c0e396475f81b5074e3182026c009001e00f47038e59009a01ac75f904728ca03f422384af1d1e120c0da955b18c101ae65480f9280e074cb6993e11eb6351c8fa8e8f014601ac22385c880d732a47b8806b1666165c24493da80d7003c72c803d1c0e04f47b5955b08e20992026c00f1eee396401e8e07021e04f426c84f922923dac09287370e421e8c0268f71208e501c0e993e11a8e023c9eb404d81fa111c9f384af07d211bc4824009801e3ddc72c803d1c0e02847b680090e824952004c00f1eee02847b68435007a381c0268e59027a00e43ac80091d7e440c0f98e8f288606f47b38417002e01f46b94009801e3ddc0508f6d086a00f4703804d00d6556c72c810f00123dc4226818f0fae03947474009801202847b6800f1eee00f4703804d00d6556c72c934d05fe07040e180671b7622ec7b340b3a1c2135a050c04d1cb200f4703800f1eee0284035955b27b6120c7b8843f0916351c237813d0a0a063c3ec942f1d1d028601e800f00d6556c7bb93db09063dc42458ca91d7e14bc0d8810122923f140d994431ef615c42a280a109d644c4721406b9cb200f4703810f027a48fa026c00f1eee396401e8e07021e04f402484d909ba3db405981250e6e01ac9c1804c80d7396401e8e07021e04f405981250e761f7c0078f7700d6141a078ce59089611446dd80eb83820022059c00f1eee396426e8f6d09b200f41a8409b831a351a03ec24b04ae3c5c1b38f5280eb510c9e0400f80fa3dc472c800f00ea3afca2181b5037a3a3c7b38417002e02cc7ff809b01d63dea04dc25904ae026c7be40eb89d23db421984d91d7e03cc72c803d1c0e04f401c8d728167396475f9443036a3a3ca318f7a81371ab47a9407582b2003c03e8f711cb200f4703813d007201240c781a51d1e351c0e081c301de3dec6dd8f6727f24a1c45d8f6d002e3d4c2198257207e02cc3a184d90269003e03e8e59007a381c03a808b089e112422b8f6d26d63df47b88e59007a381c09e80390e7e1d0c87e809b1c422f245928f171df23d4c101800f066a035a000c1a50001026e07980ef05c23afa03ac07d1ee2396401e8e07021e04f404d899109b204cc3a180eb00ea32e2075ce59007a381c09e8039009201cc35680171efa03d422088b080eb0cd472c803d1c0e04f401c80491ea6210c03a801701ea095c81f941708823dac1948f7c813701f47b88ebf01e6026a067c433083501f601e845300fa033c0f59400819f114c03e8e8f01ca396401e8e07021e04f475f81a51a8e2cac26c81330e7e437407580cf1ece074422f8dba81d74a7c75f40e58366396465481c105b5033e229810702b2016403b82471cb200f4703813d1ea60de4809407d9ef601f408393a680fb3afc03e94652886026e72c803d019e381a01ec1a10079024e0c68e8e809b45247b5403d9d7e00f40ca8e8f0356351c0268f77208e03c407580371cb206d409f80491952024c26c84dd1eda111c212803107ea0d2c7a986b71af618fc799409381d6535472c404d81d64e3c72c403d82aa396475f813f007a06540d58e8f1a8e06d40758bd303e613643ab9295176e43747b58c6d1ee100f675f807d02aa3dec72c813f1952065404d8e8f1eda024c2869295176e) (ReplayFast.packedGroup 6 0xa4e2308fdb107a20d4b3b8578852300744b7423f8c3a0c841f08644842300744e78b1c837b00740de417d803a2bf2058c17d0161072e17c94f105ed058e22e81ca828f08fc4c24125824a051c69882931a41051e14c82971dc904967778f2b052a34fa035c1771015012e410801e803b012c3e2801d0ea22772025c04b003a1d4452d404b8a66012c2fd86ff0d2214c400e8a5e80972e2c0928751009612d485687e70bee1f1400e8a5102c609dc5318465028e2992025c75100d604943a8804b198200745314163896a42b43f287cb0fce20243d886df0d060ff4b0d94fd05221eb45d988ae824b00743a88a56822304443748124821728ec15f40e7940627fc50287f7141501e604580870b660e0435a8b3d0a1901b6290831280431274309802080bb55ac0bd851d02c5007e34687ff021500760368489003a039c29987c50a6227bc5658ae91a4e2b6a00ec3030912007c37c85330f8a00744f98aed159e09dc4a785f700a6125c56f8a2510061f9c3f58611216a2c4c03c92a0803b0c0c18e86c100da1a2400f86f90a661f142ab909700ba09dc1d985f1042200743c083c925822052181c48900da14cc3e28345060627cc02ec9e713d601744f443458a622e2c5474303803e1be42998303068a2a1a181c489003e1be41818345877e4742181ca930b5a2a2a036c01f066a0f0c575806d08ea2c2a036c531160214cc56687c513e243e4108806d1f1a0efc0af8a90803f14c429983030912112c00f8053068a235c46a8b0317162ecc547888916090d1600f805308960c0c2448b8b17120ec42198a8b092a2a4a181c4890f8a27cc29889ef0dfe14cc21a41478c0211e49ed871080d714c41a28b08803f007c27d801f0f8a1114181801f0a6214cc56585f707660c7434487c5066a2ecc37f847500d62c14b568568803f117c181831d17661bfc29981470d0a10d413b85f1212e007c5638ac115a1007e2d68aeb003e2b5a21ac7c513ce10d44f541478a660cd423a8146893701dc59e445f866a0d16025809486070cd41a2847506050d161a292b708bd0d161a292b715161256108961b0a950d163e28b8b13c10c0e95b8a92828f01ac56740e78a622c0a035cbb30a622c4c5768b030ab21a545e287e51931007e10885f10d0a155c1d98277063a1af430985cd093e1274ad3845d107201ac3de8785003e4cf440a849306060d1407387ab0ff600e40a3872b1366472a244c33508eb14cc23a44798b461644972905688eb1f145c486ff0b561ae478c8043266e113c71f444b8096112a232c5590c1a231222fc531151d115635e8fc122fe1c5a228c949151d112e2988b09066a0252222c53113dd10d63449152812b025458b443382be1f8c85f8514817705b406a80ba8237012447940659d6638ac6f580651d5d00be01780290236016a1cac3cf02be0e52218c6bb08ba41d436b42cb8da21b4c32986550b7e145c1c942c985960b220d4d14925521632013c1a913ca009c6c2442da9123b3c0748d92809f013c75a4427820e56a2211cbc11096429220dc5db2b7910662358034882f11942964413a6ee0722202ca2b1fe2286a200c7910b8a4a8451487c513b50fd624c887284d718943178596825b09ac8dc808d0c9616d4b0f86ad1ab604b423c897484d7475c1358195294109ae8eb8325232a0fd413583a507aa0ffe7d3805287eb475c0ca919284d70c9413580fb23fa2dbc81943879fc203f436e80dc811b023417fc387025a356a0c3c68d237218ec35a408d811a0bfc0c3951a85ff0fd408182ff011a25d42d5951a87eb0234190951a87db14fc5f493ba811b02348eb4359a98e014a130c26104ba0d62046c955064a0554346808d176d09ae135926e865f17cc3da406980d2477c7de8283050e0cbc8a543d782ba0f248a2430b87b6528a075c6951f9d014e4cf8053132a26644cb80eb05aa268402e87cd133a0c2c4cd40eb87ae268c07589a500a626544cc89a707d7472489f43d7933e03ac4d28053132a266444693db0d7226841fe81d9132d03ae02580eb0ea225fa075c9a10f8a25c4029899513320844b0d85311339014e2978997133203ac1eb899d10061fa441f8533134a186c029897f1fb603344b843d7933a269c4cb83d710061fa436d83c9107e19fc44391970762526c4b840eb8a6614bc07582d5172103ae4cc89a70a662694297899d22aa20c434a88471346476c16880ea87af14cc4d243b7896620a420c84f90f710e9e41d884922b50de63e487cb1f8220ec8ad433d9a160cf469442fb850e206433982fa86ef264c20943518cee13ba1a5c27b057e174c54e432982f609ca17fc27f2afd0b862fe848e804b1b1401242db893200fe01f8ec085af093c1008232855710b4ab9429f84d651da144cccd1b71096e32185ff209d094e59f852c849b09dc1db815f200e172c1c987e90caa20fc641424ba00e20d484585ca8433476c42387910db61fa424d42038d2e12dc8ab88350da616e42de914083e723041c782050f1a51ea0dec3c7220200020c6c68d0c6646fa0b0ca7f150a1b5c53741579bbe3e642188fa8827f185442b9687229d04d62ab8681063a1b0425987170b8104ce812828104c60db2093c12701ce508a093cdab01da33ea080c4c107f103d633586b081e35524144406987be01a2075c6df094d039621a8494819b))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1c0128009006a0e5c436839b0d3e014c04e80130a4214bc1de921301321aa461a81750e2a0e6435582e3055e0d9c00388c7017214640768259006e05141ee83890a1e05a4081859f2916158c96783ef041607dc0478097022239ea04ec1a7001100d61bd802580a6002401a8025034e066c4d64025803a00d436386ab00120f1c02986a9034e066c29781af0a3606fc012886d06ca572406e80fb0dfa27442a3958918764f6c1a940358d3e1b1c319851b0d3e1b1c3198523003a0d9c1c080090d3e0d8c38a86a90d8e18cc2608053078e1aac0ba809d010a10945d280bd098612141c1828f0a5e458468281a70a4205140098c35013235ac07e82af1a86096404b808f006a082c15286eb0539027634f86c70c6601dc21781a70a361aac0a286a9051e066c0d78013186a0b8c15782590132001c01b8097011e036204ccd1d1a1e06d468a409781da43da030d56502f21494116405b91565622017c4f91f4900a65648a8114f629cc33f81c8802b2b2455b81c915510026363869f0d561aa437e805b070600243158637005e026401484c108d221b4319859706ca07cc08f855d003a1b1c234859709820fa4019802d00fe00549c480499306079a00ac6c70b2e0124217850f02e20694a4981a111062b0c6b68061051a0b1404e8015013e344c6868cfb1a0634ac04b80e9165900567458e531c023bc47888db7012e043c00a409f818635b404f8e7f1c823c5476e8f131b4637ec95882550e96119a04fc0a7013d030e0618e55027a380a061c143199d029e12782491ded027e0778703046603241008d98813b3d7c7b28f611a7e3bbc78789d505ad0186147830f00c22d9469f8e891b6a39446ff80e31c950186030809d1d1635047298e011e2236dc04b8b86813b027467d8d631afa03bc930409d81d202746898d0d1a0634ac04b8b2c813b0d3c1678e7f13923902030cf5f1a7e3a246da89c91ca100a604c80090c6e18ac363869f0052098c43680610a42165a030c69f0012026401486c704c621b42618035090a0a0c82794d900c203ec28d81e0805318dc31586c7005211ac14a8597090a0a1c051904f03c2146c31981de813300bc029404987b60f84146402f803a002431b862b0dfa1a7c0d99219005e012403f8d810c5618dc0d986c7052a0184131809908d21d6a04cc1b32432147c75e40618d8e148c43640498656157495a83a90982029a017c6c70c661484291851b0b2e071c16c4009803a0e0c02d86fd0d8e1a7c35489d1140e525403f809f001200bc02483670c660f9c30e887d0cea0be490988bb0139012637e94950092300c6c04049a192129c71d402f80a6002604c86ab013e1a7c02d86a90d8e00bc0e98009118e186428d81148013007434f86c70706027c26d805b0d52274404c81fb0d5600bc06b81d32192525403f8d3307020bf421781b30a1e01240198245059206944e98127157a01840048a2280c32b0c7ba8e031e5e39544c08d51262500260938ac31a66033c0a1806101863a2c79680091e21033e7288ddd1c7a392472081490305018609382c90286030c0308d2f13923a02030c1430df651e43b580611cfd030e6cc8db51b56060c6d140498d52274450381a5009102ae26e80ce80931b1c055851b065100be1c082fd2ad20f74017861d05a20c4a017c01d140e0e0c363802f025e0e0417e89d1292a01fc0d28ac30a5e0f740c9842f2ad2395c061920f03a20aac093856300923cc47bc88e51ee5030e4e9858506e200aca5f92e50c3231cc0d480ca8133027c34f805b0d5227445038383022e0ebc0f0809d013203dc06180da822f1b1c34f851b10da18cc08b836503be06c484c8c62813f05c400e805b0d522744a4a807f0d3e1bf435489d1292a1b1c291851f10da18cc1b29099013d05a62208443131504460248df7022605a43a6874f0e2623cc75282591bea3b9c0da8ee909960442081c2592639035e0ea900e81871b1c43e86750185016e00e805b00ee041c07e810307060e041f886290c821b1c34f809d0aba18cc08a807f05ea007437e86c7022e06c40338171013f129c7b1409d8986148cafc405b843a0074354869f0116113435c86fd0d56111c61d805b013e1b1c2a38171212201fc31a86290c8212642cb81010a36045c4368633283a0d941318485050e028c04e81df059202d40f58a1316ca43cc4bd8836813f1b1c96780d71a3609f4293851880b71a7c363844d0d72022c354805b259e035c68d827d0a42146202dc44d013e12ac35486b900b50ca6131886c843b1b1c234846b04c61484436409f803a1b1c22684470c821a7c0d7809f078e0dec0bd832b0aba071c1b385190416087204fc6c72072562401781010909016e36386350c52190419485a9013e0aec13e92590332016a194c01d0572032c19491008627191c1c785fd055509064e28e6c83570dfc0d583c1237d08761fb84c3083106ae1898355043a0dfc191868d035646d412086b5068b278c1b6424183560dfc189835519b20df4558821d0bfe4a543538bb713a618ac1a286c704821e321a2c01d021a14d42f2886e86270dfc1e0876c8607007458742f7803a2c1a012d1071fc24ffc01282870d8e1462012d1071fc24ffc2a282870c6a009215fd12913590a6618e86bb1092211c41287070b75033e0679289164d0a5631586370d85) (ReplayFast.packedGroup 6 0xcec16941e5a8aa07920e1c4851b21025604a8b0882b3381472b8b67197105164bd86cc8273016cb0882f681db014c0b882f681c717d432640d78c861134b2f40618cee0182039cea3038639b2008c1451961003e007810708a601da007c00f00e64faa007c37f00e6056409c86ab21760044352804301ae06f40078ddb0de5035e10f92b4801f003c0de807f022a038c1a583610a8a3e2a039c0730a120e0417e40738d5a1aac32580730b9e096ca5485ff06fe06f204bc0ed00c901ce039803700221ab4355864b020a07d4982946f2186069c048c00114aa01fa039c6ab0d5a192c2fe810503ea4c1422793c880231aac00881a7001d00461bf86ab00e6004408280168023035c35586ad11760d9c03b845308925a2c7928fb700223eaa039c3010d5a22ec0ac8091010a03fc352836306ce07ec04b86c927d61e2426d8072812f0ec406c807f1bb657041f386c50de217442a040919176056406b81fd036606841b38e191ba639b4792813d0ed501ce03988bb25ea005c70c8fb71ba601dc12c8039020e03fc7d88d591cda11040488297027a025a094c587025213d2143d2cd01b10a0e814857484cf17a4ad9407d85060a1c03e426393ea29941dc8074849335c44e58e1c83e73ffc0f94233a48a120c1ee803682eb1a2c2d58174845b21bc0de421d8be645aa109d045100503267b181a705b5012e37e804a811b17f404686c910de475c0ca821b0191082e18b90da84031b44369864f22b1068e0bd80368223044452f419d833a068c8df41ff805a40220fbc3d123d202620f9d3370631077e33f837909a5076e328918681130224040850b0871071e42091f68383138ca0491b4837f171442383b50cb642bc7ec41b582f62c820b4d06b0e0e4cb2072ccf302d203947d741a99cba0c0a096c3bb0259064615a85e30a8d062e15a81aa83071a7417341758d6a0024357406b8bfe0c94035833304fe52841dd86c90d1a475c2ae91b7031e064423b812d2972042a0b2c68b0b561ad20b0c5b10d1616ac24d4145879226aa09fcea31cda07046e94135a4b6029a097c45702b6016208fc6a302e9045e4d681e300a501f636383d3003500261bf8008804b36d47288f611eba02ac7af40098012009403e83d503b501f634f855d0011007600e807c80cf00740334115803a5a7203fc01d00fd044600e818a821b007445a4103803a158207dc01d02c903de00e8d7481db007487940e9803a2aea071c01d138d036600e9100819f00743fa40c9803a0432062c01d0b4d030e00e8b78817b007458a40b9803a27da053c01d15a5027600e88ec81330074514408f803a2cda03ac01d1631019600e8a9680b70074571404f803a2c72024c01d078d00fe00e8a66806f007429a402f803a2d12014c01d16b9005600e8af08013007400480250d8e1a7c35483c7005e069c00a828104f60a8c4e894550c66012200ac01d00120f1c3548025005e1b1c43685ff0dfa0c6c297828f07620dcc0d381af007e14e428e809f00b6165c10683530c1618641fd8037005203140278075002a007404780652bb21e4c85a878310820584343834280cb00740328a4e811f0714053407587920122027c01d158e01d40278a41038a2d5a03ac01d14262ad455984e7017900a601b8029011e2ad42738074811f00745638037009e43cc03a8b56809f47742f9883d10761ec43c194411f3a29c2014c037051e013c04791bd0cfe20ec3e587832c823e74014408f803a00dc87980751639013e00e8037051e005654a8a97237a19fc41d94e9002900fe0b88192805f1bf401740358ab210c2017c01d001200941e38521013e06bc0d3851b0a5e13042618485097619dc355869f02e20ec436386a906e614642ff88ab00b6191c106860b0c3242dc4718035006e00fc027802f09ce023c50d8a1f1fba2862047c3cd058e02e4790402f95e6007401790f3237a20ec3c18f9d14d100de5758b65006e02645254037860646f441a8fc1013900d613381e1018a17fc323861911c6182c106852f0d8e05d40d983c9028a2e9401a841d27be023c1fd8377085e00dc03a8aeb0606593c8de4075803a029c05e8b6100ea416442587bb1b822b8a05ec0bd158e17cc42b813f0d02294a05ed1bd0cfe20ec09f87cb0be6590456440a7803a284c05e8ac9147e28cc0ec8a46806f007401b8a4b149e290c032ca3d03b228ba01bc09900ca00e401b83f51a0d026600e8abf17b62dda032c01d051e019459a8ac7169e2d5c1978b5480cb007401780650cca2a02032c04f09f2359404b8d52805f2a5455f802f156d00d65d281450bfe191c30c860b19fa0a3c0ff896107de34146a18065014e00d40618099152a2afc55a802f805e2ab204cc28f0d8209e404c8b35158e2bac24f8b528133026427c804f1aca0c22061c01d149e290c5269675145d029e00e80a7142602f45648a45147e28cc5088a470d0e072205ec69720b2211c2008a0c814f00746a18ba5028a42846b280b904f21b8c05386971726295c52c8a6714b6084c53140b9951a15fc54840a7803a20d43fd8ac923ba2d348d48b5c80cb05140328eab0611027e3638674813b42045ac9058813300745ba8abf16ee2d6c5b98a830d3204d201ac01d15022adc5af8b6319ba2922012c69f004a00d419c855c806b1b1c0048025006a0e5c28d886c806b)) (q (ReplayFast.packedGroup 6 0x92e423905b02d2029c1d8954501b1080654c824d13f20c3c0af820107620454aa19283063d08060af824b0595077e9939688826b04d41e481df23d2057483187e9107e08041d8913283bf211c3c5816902ba0ec4a694135850a1874b0b91db014e211c3c585fd068205a40ae96368127024c14291a707ae1f52049d327012627841688135152a1a548aa829081270f041879543014e45d40499616819b1bf458482f70516014c0668a8f03be0b9a066c6fd16120a2c02982d7108e1c1c18c8a5f05ee0a143ea80cd13de17d49478ae886330bdc3408a77151e3f6c88589ef014e0ef4aa242e785a22c12145c2f7161252a41458a8f0222297c1688b05214a0bdc423870723150a2e17b8a8f051655244f782e7108e1c1cabc8ae885cf2c2416bc2d12a490a2e5808a8f1612029c1458b03250627bc9bb8ada85172a3c584867d08262b6a0efc60d079e0cfc53b908113de297c42392830e0e574a076c2d101da489405891e903720bdc053815d06b503b61688075060601940ef90a50a1e0274168856d1096211ca7787bb0f2202f4ad1868b00a603b4173852f05f5077e032831d05a201d434a855903720bdc4248bc50029073e8528b128373429403a4135952a52940324121837245ca053c0a7158a048400f8acb03be073c0298ce505aa1bf41f28a87026a2b3c1ec8a1883bf012c090c12115a9073e0908ad503be2a1c00f8acb049a279c1458a192aee315409a88350bc645a40e78ace851704842518ad483bf04849888ad48243029c145805303be048450b8a19238a211c383928f158d048609091e905a205740bd81df014e285c565870d15a1077e09083bd2266048414581b500a6029c590815d1596077c50c428b82420f54053812102de3f348d2831929520a7430a8a57142e0e7c340864d1591048609083c9253204d45638a8702420f3c02983cd014e295c50c831d03b62b2403484a50515076e33f86970966076a145c0a71596221c562412185162b241978329014e2b1c191837f22461a2c35c85ab02ca0fec59e84f723ae048450b82d6865f0a2c56480a706520ad456784c915950ca60538a87037e295a145c0a7158e58ec34b86e5108e1c1c54381bf05160ca4535807f23790ca626c81aa8517029c56386970dca211c3838a17251d05de0bb828b25c10c6652b9061014d0c4e50680990772276a16ec5fd08f6165a140c9f513f247ec05c426b84d61aca13ec3db13a509ae13586b4818f179c140827d018d0ade8db837f0d1a1ad40b2966f05670dfc191832729ee0d12129cb5104a50a1e572805b15ae588464b4249873e014a0b1c05b014e058c04c42238c322a5210fd3b90446545a088c3b5022104be5b480d880df0c3cae0401fa136147c37e88270dfa186c379852f213601bc29d8053003e186c36282d50d661adc346812f043e0ab4575805304920adc7d34249a946096a10fc06f003e1acc346807f049104be037801f0a5e1adc359868d00fe04bc10f8249834e000210fc07f213614ec00f861b0d8a087c14382b2825f426c29d86c50a6e0adc10f411fa30a429c885406fa13614ec00f861b0d8a1bf4379882710420d8c8dc82dd00de0b8c88394a30c96047c097406f8dfa209c00f91b90d8a186c84d853b0de60d8c16e807f00a601bc0d6824885bb27f490c82dd0c950bfe27c89ec85bb146c452406f8dfa1bd484d851b277614ec029801f0c361b148dc931106c604bc03f88a52b6a01bc12442b3a08e012403794a2843f426c37e853b07fd028e17f9455014614620ddce8726be34ea00fc6fd0a5e186caa693bb1ffe578c0808821003d04be029807f0092087c0d841018b4a231c965864b0bfe0b7200fc61b2a9a3ffcb0780dd2bc60b54a9c8053279a4eec36282b3020204bca51864b0d420c4c2f08319003e01fc19680490376092218cc3ad1f4d0c4e2948fa6825f186caa68fff21364cdc36283190bfe190c09781330a3a165a17dc17d00ea016c41480a6850f17541618312804f014c008802681f33674594407380b20e141434011822e03e4039900f065218f4312862f01f2004406e82fb27c10ca607c900f279a543c1b5407380a601cc7c543258292099210bc0530026045c1f382ef042d0c4e7f0871c8613012406c8f6284ff014c2a1814a819b0ef4066414b85ea26fa066c27f029605ec31580cd006d0c06187820f2b920e3c81d42ff814a5152133c675061e099c7f084e285f305047278eb885b706cc2a382db05eb30843cb42db8366151c4df42d7a51e20ec3e584d0859f01fc00042c983c20b1e0b8803682970664abf41418296050471c42b78c62233a157cb690db2109c97f401f8dfa007a08cc17b0a5e0462155c0d900010a76a1e809919ca2834340829d079210144238707232e442c4ed805714310a7604c90c313b63f6c41a8fc1053a339451590ff14350a761cf8a1e852b057c14a406ba1be01aa03cc68b00f108661e78218823347a408c429987be0ada088c07f022102a629580a8830f0dfc0c3426f87760bfa056c3d1015904be137812e820311a40804295a00e0e442df900a851b0f241b7425b868e0c0a006c141001904c6161813083bf1e2c8e241db874e1aec22a8825106a076a079c4f909661a5c0ef867f074e1f4c270810f22ca45747f480f321fe0a64b15421fa45a09220facebd1b62) (q (ReplayFast.packedGroup 6 0x87c5868add04ee11b401a405d803e2bac025952f15222c4402983cf0d8e0c0c30e886f03160b4426080fb161a01f48408679108e080c053404b803e01745308a2316220c0c0258119031607b4548405d803e288c588805d00a6061457b80ad108e1c1c3c883d10606012c8e18a91036a3f6c4f8418580960ad400f8b111446017402983d10606012c5308185152209e4297878f014d061600f8a6100962c44511805d00a60c0c0da949713e1017614a805d00961b1c0c2832b1702146c2978aeb255e096a14ad43d00bb007c1818b1114462a440f6801f14462a4413c8b1100ba2c342ac86150606012c56e829514c2241c3ca8cad04990a560c5804a80bb007c0258a2316220c0c02e8b65152209e414a852f014e2b742f99229031601fa14ac01f00ba2a445118b11060607b69a989f080bb1864181804b00ba27c40f68b0b0aae19f400f83030bea288c13a804b02e22c4430a86bb052a20f441a87fd1f82116c370905f0d2e2bda14ad197060507b6a1e81ec84071c1c36b41ed8d1616820e3c5ab0d163c640eb815f83fa1ac202ec05d0b85012e00f804b07122d94511801f16220c0c9a989f1020e211c7f88adc820f0c0c38385c514c24a0c8b48b0a807b1a341bf9315007a16ac15989748097012c04e839f1521012e04e804b02be2a4403589f08097012c00f838916ca0c0c57b8a230d2e185482c88470f22241c53081070e0e1e4413c8303071a19540d58c8313e1057e1478a9102be50f40d4415f96022bdc1818203009503fe85a81c6813b02740af80ff01b9057e025805316022a441e7815f15ee0e544278a610fc6041e0d580fa813b2bac025830300a602740f6806b0352041a0f6c053019e041e3ba8b00813b014c04e8b01096a471c548409d80d6199c10d84b102ba2c0433f89f12af6144a025cb11003f007c26c8106803f012c14f8295003e0bfc029806b013a0bdc428806505aa128c05e805b03da026217fc2950c3654ec0be404b85fe0a5405c931100a60a5400f82f7002a01944a7804b007d0bfe84d853d020d0a7e181829580960b5498886fd020e1f0c02993bb0792128c14f8295052e2a2214ac11105290a7e00f8105053d0a4e56b8ae914b627ac1498a1c855b04b40c7821a853f007c5474297951640ac54942578296014a0facdb11b5a095c75e80130332065420689c303ea0b4c14b8786850317cc137c97d233907fe1f38049028e08a46eb41fd8d56019a08dc303076e05f2033c0670d5a08540ff855b0c963ffc662811b04de0304a3784808237003c03386ad03fe156c3258fff053e33142178b5103fa0b8405380370eba046c140429f853e540a08dc1ad0a1e0dfc0de828f054e3b2c5cd8de5055a0bd497d8d1126d6043c3a1811b1a5248c473e42f59d2e382c9308d4c8503331410a800f03620dfc382426f806e06bc137829f075509be000837f00fd07fe0ad8bb680cf056c5db81fd001e1ab45a881950332066c17080670652029a083c107277507f60ad93d882a3169444692cb088e597a083c01f07c6150484d410585ee324c52f40ffa85201ac1f680e502a2403c07f81a7031e009c942837f0792426c113836711821a3c463828113e5039608280e48197041c065415187da426c0d09429120201ac0d3818f034a4a14113868f13f227a44f6961113dd039605780dd201e50a45b780e50c7a543c06f40e584a2037e0d396a2819702bc06e900f0196190431f86b6819701ac05780dd0a6e07f49cc81fd02a209bc80786c9034e063c0d2848308f60af450a9285004e1ae436e83a120f21a3c1b689e301960bd40d440dd85fe039401b85fd070e48b4364832b0162037c06e88e1005a07fc042848d255e103a17fd3110a850bd617f89ea857b0b7445686270d6d039684d8053015e0bd400982bd0b16065416980e502ce10ec2658ae905f2454457942f9897212dc92140e580a6004c057814b073606644e18b830d920e9401b85fd032a0b4c01c8ebd074605cc15e800700d64524a01848308fe165c2ae91d7255e06a453e869f10f218ac6d881f5073a039447442f383f6003c192427f90aa0bda0f9ce051c12342470b8df8815f07cc05793bb0a923ffc9f5827e815f07cc02983ed27d602bc7ff86c9299204c60298037002617f406e82f305de04c2057c1f300a601ac34e86a70d560fb499b8fff27d60be4057803700263d6c3ce80dc815f1bf41f6827f000e014c364817307460e948888583197e52e4a0184c50a321ae40b38033085a02bc11489a884ff045c888827e86533e6c6ac84711f610c9619080f483e752a403581f307aa52b419593371ffe32d42eb85df08560162035c06b0656015c0d1880a863f201c35c4319896a154a173c29d1425048609092a080d301a41cf809683ef07dc08642d780b601d434a958100290b2e36d87e902050a16032803f00fe44b2126c52f014d092e24c8fb514fa13e40d281a1031e356470c83251d45089611282d511822a6453489f925ca17d413b8fdb118e20f458d8bc115c9089628784a30129084637e80cd0126014c0ef8201107a1ec404a830f0c3a1ae41c783fb0932511c24180a6840345a458b85ab0402089408a918b14d1080610891f713f1077e0ef884720b6092c0b48831014e552414841dfa14a0b4454a92df0222221c57040938402024c12582d103bd) (ReplayFast.packedGroup 6 0x1dc2418bb7266e1ae40aa804700c2036411780491cae3814041cb6729fd01869e891be808f011c7ac4055815e008c0098055010e056c0aa8f59006e01841ef8083008e16ac8e940478046004c0d98edb0482011c77f8017054e319a041c21529c2192cb0f818918de08b2030c5fd042a079caaf836f13be18745b482090fb901561908b510105008e00981f9004601540304083806e14342fe844f091d01860118061006a063c0d3801303f207ec190855b075603c45a894930342475c277803708de3ec4000824b01d10186011801303f207ec19080f1031e069c03080fb0d6e0ea402684af006e111c7fd809080c3008c00981f900ab003c179836a8047004c0fc81fb064206940d380232ac655fc02a800f05e62d0406f82aa80ab008c00981f903f60c84078818f082e192c35b8037009b12ac03b4023802607e40fd832101e20134a4985d50a5e177404d8b5101ae111caf181a10366008c0498e6c809b004c0fc81fb064200dc02683f10702097c07a836c809b004c0fc81fb064200dc2fe81d101e206940d98b510202123c2c384f5272e39b47da8fab1f6202ac6e940138026063c029813f0026069c0d0818f034a009c17188bb1411004e0848053006a29f402a80130296009c1bd911303360654888864b123a587c7bd808304161ab4991807e802701542978053042a018402680131ef606540d18523031a01fa030c0550a5e00d40848a7d00a60b8c32586ad00c2068ca404061803e0f9c177836d00c20c8c0904055806e042402985fd00aa052c0139113225218743244055806a042453e8215020e3dec0cd80550261041e01a810914fa04ac35685ab0b6e157c029813b020e01f4097413b803e0f2403580dd055a09fc13180950db61a543f4810312f609ba095c5fd00a6085432582c3298d048603f8f7a8213085408484530b924fd4090850b00864a7c02980131d7a270c0ca82d3025612b424183f10642059c1238381000e2e0c65f8db1087a3132095c037034612ec437807e808301040954109827604840a3866909da111c25781090281051e1a88715006d0506334868d09da05042ea8c151fa9050601b82e50a5a068c167413b824212ac095cd7f0ef6366a090c01f042a04ac09d818f0a6e27f4090802704a20af406583e705d20db209dc215027612ac2e48358827700dc09d866902f24ffc1ac413b803e00dc478812b00a6085409d801305b6148c0cf413b81fa100a095c01f253e085422985c904ae014c026850d03fa583409d93990a5e11ec0fa80dd05b104862978536820f007c1f38b99286a169435840ff81b2056207dc66b080503c659f800f1285024e70c914318c101f603e83bb0a5e023203ec52f2532007c0d9854506fe0cd401a83e7058a01f40028215191a061c320929f18ea30ac0a081ef060d01f600f81b307ce552430e854506fe0c8c2fe868d10de1bdc0a3836d042e0ba4177823b033a165c214807127d604ac66c816503fd011600f80928023007c00883b9006a01140538fdb106a3f047fa91e100fa033c4eb81211531033e00f8ae4816308d4570409f803e00d40538ae528820fec35c8b172bc22bca022c0111fb620d47e080b1008a01f653b90a505a22a52022c01f00220cd414780b1044a57d2008c681006a004403e809d0162029a008c335002257240228057013e03c410a409f866a015c13d887d061e187410883748023007c187827b066a06cc00890cb008a423443e8545009b069c0cd80128023007c0d98035245a0bbc02686c70a8a00144668010809b18744bb8300808b0cd401a80a70d02033c026827b061e55fc2ff861d013e011407d86492b6a03f4ad440fb84f60c3c026957f0366083c04f80450bfe18740788675119e099c1c782690d361c8c2c18521006d03c63638210813f0bbc0cd801f0366069c00985450a3a027a026c30f0c3a06cc13d922d0396432c1b381af0bfe0c3c30e827b057640ec1c7804d2611033e035809d803e27a40e489f880fb007c4f08a7713f101be0db8dc080bb007c515404b8962595c89f859510764d54a8b40458c3a01ba01ac01f009600d404e94a915220174588804513e20b445869081020e211a022c01f009600d404e94a9152201745888303008a184c56e405d803e00d45808b110606012c02e8a9105a22c3403e89f10bea09dc2118adc80fb007c03e8b1100ba2a441e78053079200d4580830300962b740679073014d033e00f95c90476054caa280f102c216c429f80ad85fa52d203ec01f1622017454883cf00a60f2401a8b010606012c0ae816d02d601f494c8a61019e188c053840b01e101f602e8a9113e209dc07d815d060601f407f839280fb007c01a8b0100ba2a440258b1105a22c342ac860d02ba0c0c4f885f504ee1984406846115b9017600f83c9006a2c04181804b00d652a48d381a900a62984121815d0162188c0534035803e2c4402e8053006a0f3c121817b152100d600f8303006a29843408b1100962bac056807d036a14bc50b825b2876420c58640ad803e2c440258695136901f600f803514c22a4418e80cf06061a04a3e8b1080bb00d4530804b29522a4418e81710a5e029c067830305a22bac14c8b0d0dae55c457b4035803e1b1c5888303009654bc548805d02e214bc24880a70be621bc0c5837f05a22bac26089f101f6)))) (q (q (ReplayFast.packedGroup 6 0x18742fe803109564c12007c0d3002500362fe800d06460dfc1b692df12ea1db41be8cd904c21ae40b284090442238c02c82cd05fa22340b680d101d20782006c32306fe0db406383c1064e082c764841f056d001e53d8a3f11462aba002c00503aa074401b803503d606cc0fc81fb034a069c0c781a1008e0034237800f0036001c1e491d72a1a03ea00dc3c91b92353c9198e750c2e47e48eb80fa800f11bc00785fd079210fc0038ae901021b6c3f4801b02920be49b4851304ca343a00dcde91bc60bac089814324d5001e27c8501000e37a46f182eb022602ca003c4f7000e0c8426384cd0996006c6bb8d0f1cbe48cc5e18136803700e421f810f09ae32e43a2873f066a0cec19b87ed21ba03ec06c8765051e006c03180ef0b3a355a00dc1bb222e02dc1b38d57049e34b2007cd451d1a38147b78e5718ba2a9438d400d800a07540e8803708de07e40fd83210792011c0d0818f034e069401a81eb036612641f884ab04661ae4006800f09ee15543f887ef20d61c1c7e083df23ae08f4034810101f64cb400e400f89de366c9079516801b091c009864109320c8401a81eb165615443f78fc1001a3de47028f731cae049c9a7877e801b0c841e480732a1e409c07d800f047a01a2002c0370036003400985fd0342063c0d381a5006a07ec0fc91d71b1a07a40128641271218ac002859705be0294231835c804b0c84012808b047a0e0428885031b36277c4d58271025201c405182e0804b0c841f8841f01f213ca00dc1fb03f2006c59584ab0141006e2fe800d008e06840d381a5006a07ec0fc81eb03660c8400d80250c8e274c30e91d700aa0c2406c80971ef2395c5618e051e623dbc8b6810f027a35ba012c321006a00142fe8013271218ac2cb82df0cda029423f8463118e46d41f083110d723eec22c86ab290e0f2c0f980d90106395a00dc00d031e07a2007c2c5236a03646a28e751b710036069803703f607e4190800d09ca545c007838107e1003e00684eb111a07e40fd83210cee00dc2fe81d3008e063c0d381a5001e006c275888d09ca19dc258929901420dc42d88429012e01ec41a908b012e25f41498041012a200c0758ae08037138c4e9831505820dc2007c00d09d612fc25e81f903f60c8407884e52a2e19bc01b85fd03a6011c0d381a503660094039845908fe003c242810a801f069c00684e5008e06cc27581d3004a4a6406c400d806e00340fc81fb06420694007804d0035003e2af8b5105c2161c278800f003750d4358400d806e07ec0fc800d095602840f58035001a12642a887ef1f821fc4383803709061ae40fc83f10c5219040fd832103a6011c0d081a7034a003c074869d111a22fc024801b00d2017c0e18cd90129017e818805e80d31b9c8e0835e80bf036464a8fd30169006e35c91b5017608e420d801b039a036405a4049851a09741ab82b900f605fc04b400d83f207ec190803703a6011c0d081a7034a00d40f5805f09ee003c284841f0d3a153c13e87f10e0e01240348407001a40c403b809700f725f40a2407787c22732006c27d001a19c490a8c94801b09f4437836f0a2203648f88eef1bfe34fc7288f4d024e049400640698a22506a024c05f01d2069401b81d3031e22fc03d85e50091017e0fc81fb006e17f40e9818f034a13c45e182e100f617941f9804985da1a7c59d4047834e4242020c451020100ae08080cf009e19740484023819e020404280931a4e0242009c02b008200d4011802b14fa004c023816f295243541ea81e4808f00d4011802b14fa011c0c3821508f612b424184ab00ee50fc35b82bd0b6e169493283f9026606f2023c02b006a008c0248a7d0026017c02395a901fa0b22023d5bf008d017e01a8023005629f400982150c7218b433682c8809300d4011802b14fa004c0d98215058a0124187805f1ba6045c6ac8e7508de0f7c0344117890e11f202fc02b006a008c53e8215009218fc188830f0c72004c02f91fd08f601a616381e2803f007c0344115803e0802084c01f0515041e00f8286812f007c04b4095803e0252080c01f1611039e00f80e681ff007c253401d803e007207dc01f022903de00f80f681eb007c5bd40e9803e259206fc01f0a8d035e00f83e681a7007c29f40bf803e1512056c01f153102ae00f8afe809f007c027409b803e29e2049c01f14d1024600f89f8810f007c5a34085803e2c5a040c01f15e5018600f8b34809318741628035004600ac53e80130366085403085b527ea3564024846f08f612b416e8e750cea374c10480770cbd012601a8023005629f403085b527ea16dc00995a901a6356430e93c314fa06cc0c383df023a012406c822f1f161a3c1448f3080c3187401580132b7e579c023c943292600da018c5fd0c3a0f8411f84ad0c9100ae0118013006214bc0b883dd03260184af18047266e07f412985b5015a576c1b680db0056278a023d68120961294284804680c302147ff968120961294023c09b28ce231a018c0130062011c7ff405581b2012472b93691c09011e0408085073e00f40218037095a02fc7bd80d9062e376c1854031802606cc02384d9073e00f428480430a16107c03b8321047a33ac07a836d2aae097412f8b850c96558c01893f52afe530c07f40478046004c02381991a4a045a023c0af002606cc02a84532bc6) (ReplayFast.packedGroup 6 0x73a011c52f0002002401180172741008e00093db111a029c0048013004600443638003006a0094335832d065601fc01485ab118205d499b8fff102e539c22780df229a00b417e850d036607040d888f11732091406d82a9079233fc034849d108e016c38391bc805354e4955950e804b4f6c44680010012008c3638377255e022c2088033261e037a011c6c703260f7429784110043005c95740138022000c01a817b00fe008429780a727b622340098fdd020d00860cd851f0d7200d4008817b00fe14bc7b480a707fa06540cc934f1a8a13dc238847303e202f200ec69d0b050046363886f0002007433b84b1006a003c29780a70d1a002436380030356053c036820d205208a410288c724ba09ac1e484f7003200440108fdd005100460178011168500762db93371a31005e2d586b90982539ca8b401382fa0fac57d40118cfe3fda007c0010d720024363886f02ca130429794e6801b55a40b88182800b00340294003800a029c001804f0102033c297810104260452002c04f006a020489f883d0f62033c0ec95e507f6003a001c0350006029c008883d000a033a008c003014e013c89f8080800b013c2f98010800700e4001943d000652a414e806b012209d402785f501260ee47ed883d254a033a001c00302020014027801300d6024402491968027000c0808053009e0114056811500ba315441a400380a6033c0018093000a004c03e80a68027013c01a85f3221620f4008c7b1288202041fd83fd001f1ae40424005809e19fc0404003819e00d4029804f0d02004402e811f049900060008013001e007429c91b906fe3ffc02a4001801e0934009800f003a14e40008003037a015c1ef85ff00fe001401a846f009a477441a8fc1079201a4012400380020f5400e4001801e00740b880010762421c03f40018026003c00e853902e2001401a80012cfa52a414e83310a5e029c8ee88350046000c95c85d7294d000e7e08003002e039a011c013001e007429c88c117ce4cdc113401784ea17cc35d80f52b2e021c04d87db00c1000e8528c9715f500060008013001e007429c86c7000a00d40de828f0a3a14bc0d381ad035e19d405385f3004616ac2db85a50b6a49949558e1300561264ad486270c7e000cb06944d106e07c407082a5002e40940ab92f51aaa05344db83048057003c2d592ab014e00740b881b30a1e00d47658b9b05ea4bec0158aa124c22a7a015c5a50b6e004c007801d0a72019c5cc4023837a0014007852f014e477441e87b10be600040d781ad051e004c00e853902e206cc2878035004613dc033960d043a07c43258b9b054e2304a9c82f508e234f419e802a804700040de81af035a069c147800f003a05c40d9850f006a008c5508a9f1c2249845cd8fe71da5008e0de800f0d8e004c28e8675000206bc2ff86af0cd6008c60a8e3511c60dc2011c2a30bd5007600980df001e12ec0c8801301be00d4002800f0a5e007400080431e32029c8ee883d0f62014c01180110055008e0538035000a477441f8709106a3f0441e87bb0f6217cc04f9171238a286a00ec0a700fe008c035801c805729640cb8a5a804725f4885883f0e1220d47e0883d0f76014c03f806b013a008c1dc917114b1006e029807b106a3f048e28a0d144a28743ed89da801f001400780a7003600c4080401b801e029c02c8005007a03dc8ba8108801f01640078215005600f4a54801b011206f433a847b16d100f60028059007a28841738a1d053a286c2c0888707924a64088403d800a003c02c839f007a25a402f804109ce0f3425a8a89052e03ac111838a80bf25a48e088470e0e1b4436681110b7a2a3c18c8a8a807b003c01e80588057003c00281010102033c40187e9107e017c02e802b00d6045202fc61d00360e2c044809480ab1284191931514aa0db419083df11c62372002c05500b2017c002805500e3013c16582f6800b0154002804f05ee05f401f839f003e019403a805b063a156434a8cb30029017e02a84d9001d001602a8005007a003a002c005025a013c029805f00c70864032405f80aa0bda002c055000a016605f8012800b015400240578d1616ac0af8f1880ab005429780a700aa00fc027801300b6128403a8695056a046a02ac055051e0cd40de8055006a14bc1958015014e071c05e8d2700b5015619a804f017217fc02a801300b614e4309817d20ba212c3dd805900be015c00a807f00ca025c331405f806a013417d40598bfe00d430e86d902a20bea02ac5ff066a1b1c02781b500fe019418e81c501322da415789790cea1b64467846907fe02a4009404d8c320542023c0470202013c2d5808522d2012641a908b0102200c06740478b4a16ac353804700920b5c19186a90b4a16ac0268b131d5a2bb2026c5950ad608340a7404985ee2c0c582823122d1011e2d285ab0b2a0124023806b009a030c05e803f00ea06e403286850d2a211c18e8823002901360358211009a4294423870702d245a40888a92809b2c4c5328a952442289a023c04712f625f436688351f8242945898a650f4a27d2024c0cd05ee2c0c52f8a210bda228c547806b0f4a27ba023c0bd017200fc62481b8807314bc0804031a2ea0202012c081009e17cc947883b0f9602ac88e8084803b08542d5868b118217e418f86b1040e0d249c582268037)) (q (ReplayFast.packedGroup 5 0x240538011000e303c82d917522123f3c852867b0cfa2bbc6398aec800f001c0088009014e000c0008ae915ea0334510913f0d2e4a5a004c0070006003c0058009000e00560018001019a01140ef80528017002400380030016139c04b867f00824b1cb2c8a8c8017001c0058009000600540d98007000600d400b801915d22b6c0798af48033000c36d91db181e1fa4423904d10622b5a00bca8f151216045454015818a1b9c009c84720d6040c17b400b800e034c004800101ae03fc658800b0146004a005c00901ae014c00380d300160afc12b400b800e002407f80010bfa011c00a864701a6035c7c48f3504b23e0c01a93eb2792122c0c78d490192002c7484015800e034c00480ff01ae32c42fe80010c5619b4009c257031e009a004c5fd0002001c02380d300121874a5480dd01ca032c3234009800e000405780472a3601ac0048011000e000c0098adb2c762b62009c67f000e000c309801315ea27bc13f80e2802758ec83885f513d900460038003001f04e40be4009800e01ac1498014800f093400b80130022000c003805303ba002403f81ab052100268ee88351f8221fc7398aae800f005c0098011000200240018007001e06ac1918291029e4774814883524ba3f041e48e731fe22cc2003c001002e004c2f9801100121b1c03f91dd106a3f0400383df0032432c33a80d508d22cea00cc0010022004c2f9801700fe477441a8fc1000e0b440048003003223040b293370619006641a8fc112fa00644918b4b14f6280414d8aae803356ac4c440078006001c2738e72802f004c2f9846f00220004004800302f60464912832b1016005c4be8019210e0a741d886150c9a2b9a00cc01b0005005e363802080270054008c001001214bc05380110026000c01a8fdd00b5004e00186970cfe17cc0ed919d063615da008c001001211bc008801702fa19fc0148af8802300d42378011000200243638003002617e435c88c10d164abc0ba8c7300f226341a684f7260e19d4152907b0c160a343738847109a1c1c384913f1fa2023a009c02b15f100460008013004614bc053801107fa009401a86c700061af4016869709f212cc88e881b05e200643e487cb0636095401d87d10fe6007426f90890a9e153474a8437281d00b629780a7002200ae1fe803502fa076456c4011806a000c00980230d7214bc05380110056037c84380bd15f23f740ed8aab063a29d2015c0350026000401186b9004a0044363819304e6007403f8f7309f22be2012c01300461ae429780a70022146c139807f004a0ff47b4402987fa012a012c4c100020024001821f017a22348de88351f82) (q (ReplayFast.packedGroup 4 0x286a004c007000a14bc912839f00a6002c01a8003000a001c1cf80530976157433d832b03ae0ad4912852f014e01ac03d809d0502171c41e88350cae32ac7e091c5146e283c3ed8a30800b002400382b5000a00da005c0a7000600d402d849d02c500160008007008e546c021807d0009002600380030016014c004800d001e007c00981b8801f00340048070801b002c0298007001a0002004c00b00a60004003800d001e0444000801500220c7400b80090209005e0018887038a286a008c00314be28340b4884723a9003e007800b00a6001c0008011001a2a3a008c6ef0005003e001807f151e003c54a869522aa2a2a007c00300fe00545098615151e03642ff8001008e0ec40038619111a108420a8a8920e641c42308123014e17b43dd80c11526124c460849900be191c13e83c905420e0c65a89ab0789002e0058011001e01fc547400f8022003c0018a8b237a20d47e090a5238a2a541688a128023003c0058003079e04440df887f106a4774ae8400f8016003c03f82f6801f002c17b80350006019408681810f76003c01f805b063a184c11581c504da211c04c80b90f221b64142806f014d003e032852f00b6029c01a800310fe1fbc7f5400b8a1e000c0d9800b008a4c9c07f805f1425002e03180028013033402040078006) (ReplayFast.packedGroup 3 0x12001c002806b00020eec028821b0cce05dc0b984bd06fe0da404682b1050500060018009001e00040668a21001a001403589ef0016297c7ed88351f824702007c00d0016001c002806b0006476c423878b106205a40ae89eb0772086c52d400d80160024038400b800a001c1248003000a001c035800b01720f24028803f07a203b404c400b8002001c00283c900a2000c004806b001a014c1e8800b026a0c4c3ba8a1c801b001c1cf80048017033447e4009800a001c0018035056a14bc0bd80a700120f2411b805303ee0f444b4910b107a20d441f87bb1f821c2485291710162)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32530 : (runProg 6 (evenMask 217) (s32530,get4 s32530 0) p32530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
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
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h75 h78 h91 h96 h103 h106 h110 h112 h120 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32530 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3782,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R Z5148 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,Z6238,Z1735,Z1735⟩,⟨(R u117 Z2784 117),Z7131,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z168 68),Z4171,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1059 117),Z5389,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u110 Z1959 110),Z6494,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u57 Z2953 57),Z7333,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4487 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1182,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1182,Z1182⟩,⟨Z2255,(R Z6730 u64 64),Z2255,Z2255⟩,⟨Z3319,Z7567,Z3319,Z3319⟩⟩,⟨⟨Z639,Z4944,Z639,Z639⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5958,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨Z2635,Z6924,Z2635,Z2635⟩,⟨Z3563,Z7782,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3833,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z899,(R (R Z5239 u32 32) u96 96),Z899,Z899⟩,⟨Z1799,Z6318,Z1799,Z1799⟩,⟨(R u117 Z2845 117),(R Z7180 u75 75),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4261 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1103,Z5526,Z1103,Z1103⟩,⟨Z2041,(R Z6560 u47 47),Z2041,Z2041⟩,⟨(R u124 Z3092 124),(R Z7395 u47 47),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z440,(R Z4552 u103 103),Z440,Z440⟩,⟨(R u57 Z1254 57),(R Z5680 u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u110 Z2326 110),Z6797,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3376,(R Z7624 u47 47),Z3376,Z3376⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z4985 u32 32) u96 96),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1484,Z6022,Z1484,Z1484⟩,⟨(R u120 Z2693 120),(R Z6958 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3635,(R Z7820 u47 47),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3879,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z958 91),(R Z5275 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1837 4),Z6374,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2905 120),(R Z7217 u75 75),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4422 u32 32) u96 96),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1127,Z5575,Z1127,Z1127⟩,⟨(R u121 Z2126 121),Z6622,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7458 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4624 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1309,(R (R Z5737 u103 103) u112 112),Z1309,Z1309⟩,⟨(R (R Z2449 u103 103) u112 112),Z6842,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3425,(R Z7679 u47 47),Z3425,Z3425⟩⟩,⟨⟨Z716,(R (R Z5014 u106 106) u112 112),Z716,Z716⟩,⟨(R u78 Z1543 78),Z6094,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u53 Z2726 53),(R Z7008 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4092,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1004 68),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1885 53),(R Z6440 u47 47),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2928 57),(R (R Z7275 u47 47) u75 75),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z334,(R (R Z4448 u32 32) u96 96),Z334,Z334⟩,⟨Z1162,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1162,Z1162⟩,⟨(R Z2212 u47 47),(R Z6672 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7500 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z620 u14 14),Z4690,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1340,Z5809,Z1340,Z1340⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6886,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3491,Z7736,Z3491,Z3491⟩⟩,⟨⟨(R Z753 u75 75),(R (R Z5102 u32 32) u96 96),(R Z753 u75 75),(R Z753 u75 75)⟩,⟨(R u91 Z1597 91),(R Z6168 u64 64),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u117 Z2747 117),(R Z7048 u75 75),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3789,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z849 65),(R Z5177 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,Z6270,Z1750,Z1750⟩,⟨(R u117 Z2789 117),(R Z7149 u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z172 68),Z4188,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5510 u32 32) u96 96) u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u110 Z1967 110),Z6514,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7353,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z379 68),Z4492,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5631 u32 32) u96 96),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u124 Z2276 124),(R Z6745 u47 47),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3337,(R Z7577 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z651,Z4967,Z651,Z651⟩,⟨Z1447,Z5974,Z1447,Z1447⟩,⟨Z2649,Z6933,Z2649,Z2649⟩,⟨Z3583,(R Z7794 u47 47),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3840,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z913,(R (R Z5245 u32 32) u96 96),Z913,Z913⟩,⟨Z1815,(R Z6338 u47 47),Z1815,Z1815⟩,⟨(R u120 Z2893 120),(R Z7189 u75 75),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4272 u103 103),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1114,(R Z5533 u103 103),Z1114,Z1114⟩,⟨(R Z2056 u56 56),(R Z6568 u64 64),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u124 Z3096 124),(R Z7420 u47 47),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4563 u106 106) u112 112),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u121 Z1271 121),(R Z5687 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2334,(R Z6805 u64 64),Z2334,Z2334⟩,⟨Z3384,(R Z7642 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z695 78),(R Z4991 u103 103),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1496,(R Z6034 u75 75),Z1496,Z1496⟩,⟨(R u120 Z2699 120),(R Z6970 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3647,(R Z7826 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3883,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z973 4),Z5284,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),Z6394,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2909 120),(R Z7228 u75 75),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z302,(R (R (R Z4428 u32 32) u96 96) u103 103),Z302,Z302⟩,⟨Z1135,(R (R Z5589 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2145,Z6634,Z2145,Z2145⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7466,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4642,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1316,(R Z5745 u103 103),Z1316,Z1316⟩,⟨(R Z2453 u103 103),(R Z6853 u47 47),(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3441,(R (R Z7686 u47 47) u64 64),Z3441,Z3441⟩⟩,⟨⟨(R Z729 u47 47),Z5034,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1553,Z6114,Z1553,Z1553⟩,⟨(R u53 Z2732 53),(R Z7024 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4118,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1012 68),(R (R Z5351 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1914 117),Z6450,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2933 121),(R (R Z7284 u47 47) u75 75),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4461 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1166,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1166,Z1166⟩,⟨Z2220,(R Z6686 u64 64),Z2220,Z2220⟩,⟨(R Z3237 u47 47),Z7507,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z624 u14 14),Z4730,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5822 u112 112),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2581,(R Z6901 u75 75),Z2581,Z2581⟩,⟨Z3500,(R Z7745 u47 47),Z3500,Z3500⟩⟩,⟨⟨(R Z757 u75 75),(R (R (R Z5116 u32 32) u96 96) u103 103),(R Z757 u75 75),(R Z757 u75 75)⟩,⟨Z1659,(R Z6182 u75 75),Z1659,Z1659⟩,⟨(R u117 Z2751 117),(R Z7065 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3797,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z5199,Z882,Z882⟩,⟨(R Z1763 u106 106),Z6286,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2819 53),(R Z7162 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4212 u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1082,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1082,Z1082⟩,⟨Z1984,(R Z6530 u64 64),Z1984,Z1984⟩,⟨(R u121 Z2979 121),(R Z7367 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4516 u103 103) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1215 120),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z6763 u64 64) u75 75),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3352,Z7591,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z683 78),(R Z4972 u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1471,Z5990,Z1471,Z1471⟩,⟨(R Z2663 u123 123),Z6940,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3591,Z7803,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R (R Z5258 u103 103) u106 106),Z917,Z917⟩,⟨(R u4 Z1822 4),(R Z6348 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2897 120),(R Z7193 u75 75),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R Z249 u14 14),Z4311,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1119,(R (R Z5544 u106 106) u112 112),Z1119,Z1119⟩,⟨Z2083,(R Z6592 u47 47),Z2083,Z2083⟩,⟨(R u124 (R Z3100 u123 123) 124),Z7428,(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4584 u106 106),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 Z1279 121),(R (R Z5708 u103 103) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6820,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨Z3412,(R Z7649 u47 47),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z699 78),Z4996,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1500,Z6050,Z1500,Z1500⟩,⟨(R u124 Z2706 124),(R Z6989 u47 47),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3675,(R (R Z7841 u47 47) u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z3922 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z5327 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),Z6406,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2916 57),(R Z7248 u75 75),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z309,(R (R (R Z4432 u32 32) u96 96) u106 106),Z309,Z309⟩,⟨Z1151,(R (R Z5593 u32 32) u96 96),Z1151,Z1151⟩,⟨(R Z2158 u46 46),(R Z6650 u64 64),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7477,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4652 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1328,(R Z5766 u106 106),Z1328,Z1328⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6873 u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3462,(R Z7694 u47 47),Z3462,Z3462⟩⟩,⟨⟨Z739,(R Z5041 u112 112),Z739,Z739⟩,⟨Z1573,Z6130,Z1573,Z1573⟩,⟨(R u117 Z2738 117),(R Z7034 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4140 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1018,(R (R Z5363 u103 103) u106 106),Z1018,Z1018⟩,⟨Z1937,Z6470,Z1937,Z1937⟩,⟨(R u121 Z2941 121),Z7298,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4465 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1174,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1174,Z1174⟩,⟨(R (R Z2239 u75 75) u123 123),(R (R Z6706 u47 47) u64 64),(R (R Z2239 u75 75) u123 123),(R (R Z2239 u75 75) u123 123)⟩,⟨(R Z3258 u123 123),Z7525,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4908 u32 32) u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),Z5837,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨Z2602,(R Z6908 u75 75),Z2602,Z2602⟩,⟨Z3527,(R Z7758 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R (R Z5120 u32 32) u96 96) u112 112),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u65 Z1694 65),(R Z6206 u75 75),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2760 53),(R Z7079 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3806,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z889,(R (R Z5235 u32 32) u96 96),Z889,Z889⟩,⟨Z1782,Z6298,Z1782,Z1782⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z7171 u47 47) u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z202 65),Z4236,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1093,(R (R Z5520 u32 32) u96 96),Z1093,Z1093⟩,⟨Z2030,Z6544,Z2030,Z2030⟩,⟨(R u57 Z3013 57),Z7383,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4532 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1229 u96 96),(R (R Z5645 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2321 u47 47),Z6781,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3359,(R Z7604 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R (R Z4981 u32 32) u96 96) u106 106),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1475,Z6006,Z1475,Z1475⟩,⟨Z2670,Z6949,Z2670,Z2670⟩,⟨Z3596,(R Z7811 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3875,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z944,(R Z5263 u103 103),Z944,Z944⟩,⟨(R u4 Z1831 4),Z6362,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2901 120),(R (R Z7199 u47 47) u75 75),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4384 u106 106),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1123,Z5560,Z1123,Z1123⟩,⟨(R u57 Z2102 57),Z6606,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3105,(R Z7441 u47 47),Z3105,Z3105⟩⟩,⟨⟨(R Z519 u27 27),Z4600,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1299,(R Z5726 u103 103),Z1299,Z1299⟩,⟨Z2440,(R Z6828 u64 64),Z2440,Z2440⟩,⟨Z3418,(R Z7666 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z708,(R Z5007 u103 103),Z708,Z708⟩,⟨Z1518,Z6074,Z1518,Z1518⟩,⟨(R u53 Z2721 53),(R Z6998 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3683⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4072 u32 32) u96 96),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z989 4),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1865,Z6418,Z1865,Z1865⟩,⟨(R u57 Z2921 57),(R (R Z7256 u64 64) u75 75),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z329 u103 103),(R (R Z4440 u32 32) u96 96),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1157,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1157,Z1157⟩,⟨Z2189,(R Z6662 u47 47),Z2189,Z2189⟩,⟨(R u110 Z3200 110),(R Z7486 u47 47),(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4672 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1336,(R Z5797 u112 112),Z1336,Z1336⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6882 u47 47) u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3471,(R (R Z7731 u47 47) u64 64),Z3471,Z3471⟩⟩,⟨⟨Z746,Z5056,Z746,Z746⟩,⟨Z1593,(R Z6158 u47 47),Z1593,Z1593⟩,⟨(R u117 Z2742 117),(R Z7038 u75 75),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4158,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1038 53),(R Z5372 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1949 u46 46),(R Z6489 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7306 u64 64),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4472 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1178,(R (R Z5619 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2243,Z6716,Z2243,Z2243⟩,⟨(R u124 Z3291 124),(R Z7530 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u78 Z634 78),Z4916,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),Z5855,(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨Z2611,(R (R Z6916 u64 64) u75 75),Z2611,Z2611⟩,⟨Z3543,(R Z7766 u47 47),Z3543,Z3543⟩⟩,⟨⟨(R u78 Z785 78),(R (R Z5126 u32 32) u96 96),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1706,(R (R Z6224 u47 47) u75 75),Z1706,Z1706⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7092 u47 47),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3784,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z840 65),(R Z5156 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1736,Z6242,Z1736,Z1736⟩,⟨(R u117 Z2785 117),Z7132,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z169 68),Z4182,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1062 117),(R Z5402 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u110 Z1961 110),Z6502,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u57 Z2954 57),(R Z7340 u47 47),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4488 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1203 u32 32),(R (R Z5626 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2266 u60 60),Z6738,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3323,Z7568,Z3323,Z3323⟩⟩,⟨⟨Z640,(R Z4945 u112 112),Z640,Z640⟩,⟨(R u124 (R u91 Z1430 91) 124),(R Z5962 u75 75),(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨Z2639,Z6926,Z2639,Z2639⟩,⟨Z3566,(R Z7784 u47 47),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z901,(R (R (R Z5240 u32 32) u96 96) u112 112),Z901,Z901⟩,⟨Z1805,Z6322,Z1805,Z1805⟩,⟨(R u117 Z2847 117),(R Z7182 u75 75),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4262 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1104,Z5530,Z1104,Z1104⟩,⟨Z2052,Z6562,Z2052,Z2052⟩,⟨(R u124 Z3093 124),(R (R Z7396 u47 47) u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4555 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5681,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u110 Z2328 110),Z6798,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3378,Z7625,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4986 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1485,(R Z6026 u64 64),Z1485,Z1485⟩,⟨(R u124 Z2694 124),Z6961,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3637,Z7821,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3880,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z961 91),(R Z5276 u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1838 4),Z6378,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2906 120),(R Z7220 u75 75),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z277,(R (R Z4424 u32 32) u96 96),Z277,Z277⟩,⟨Z1128,Z5576,Z1128,Z1128⟩,⟨(R u121 Z2128 121),(R Z6626 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7460 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4626,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1310,(R Z5738 u103 103),Z1310,Z1310⟩,⟨(R Z2450 u112 112),Z6843,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3427,Z7680,Z3427,Z3427⟩⟩,⟨⟨Z717,(R Z5019 u106 106),Z717,Z717⟩,⟨(R u78 Z1545 78),(R Z6098 u64 64),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u53 Z2727 53),(R Z7013 u47 47),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4096 u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1006 68),(R (R Z5346 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1903 117),Z6442,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2929 57),(R (R Z7277 u64 64) u75 75),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4449 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1163,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1163,Z1163⟩,⟨(R Z2215 u47 47),(R Z6678 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3233 u64 64),Z7501,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z621 u14 14),Z4692,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u91 Z1368 91),Z5816,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2560,Z6891,Z2560,Z2560⟩,⟨Z3493,(R Z7738 u47 47),Z3493,Z3493⟩⟩,⟨⟨(R Z754 u75 75),Z5103,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u91 Z1598 91),(R Z6170 u75 75),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u117 Z2748 117),(R (R Z7050 u47 47) u75 75),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3791,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,Z5186,Z859,Z859⟩,⟨(R Z1760 u106 106),Z6274,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2806,(R Z7151 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z173 68),Z4192,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u110 Z1968 110),(R Z6522 u47 47),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7356,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z384,Z4496,Z384,Z384⟩,⟨Z1209,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1209,Z1209⟩,⟨(R u124 Z2278 124),(R Z6747 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3339,Z7586,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z679 78),(R Z4968 u103 103),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1450,Z5978,Z1450,Z1450⟩,⟨Z2658,Z6936,Z2658,Z2658⟩,⟨Z3585,(R (R Z7795 u47 47) u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3841,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z914,(R (R Z5246 u32 32) u96 96),Z914,Z914⟩,⟨(R Z1816 u103 103),(R Z6340 u47 47),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u120 Z2894 120),(R Z7190 u75 75),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z225,(R Z4275 u106 106),Z225,Z225⟩,⟨Z1115,(R Z5536 u103 103),Z1115,Z1115⟩,⟨(R u120 Z2068 120),Z6570,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u124 Z3097 124),Z7421,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4564 u106 106) u112 112),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5688 u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2336,Z6808,Z2336,Z2336⟩,⟨Z3385,Z7643,Z3385,Z3385⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4992 u106 106),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1497,Z6038,Z1497,Z1497⟩,⟨(R u124 (R u120 Z2703 120) 124),Z6972,(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,⟨Z3649,(R (R Z7831 u47 47) u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3884,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z976 4),(R Z5297 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),(R Z6398 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2910 120),(R (R Z7235 u47 47) u75 75),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z303,(R (R (R Z4429 u32 32) u96 96) u106 106),Z303,Z303⟩,⟨Z1137,(R (R Z5590 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2151,(R Z6642 u47 47),Z2151,Z2151⟩,⟨Z3158,(R Z7467 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z563 4),Z4644,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1317,(R Z5755 u106 106),Z1317,Z1317⟩,⟨Z2472,(R Z6860 u47 47),Z2472,Z2472⟩,⟨Z3443,(R Z7687 u64 64),Z3443,Z3443⟩⟩,⟨⟨(R Z731 u47 47),Z5035,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1567,Z6118,Z1567,Z1567⟩,⟨(R u53 Z2735 53),(R Z7026 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4120,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1013 68),Z5355,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1917 117),Z6454,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2934 121),(R (R Z7290 u47 47) u75 75),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4462 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1167,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z1167,Z1167⟩,⟨Z2226,(R Z6688 u64 64),Z2226,Z2226⟩,⟨Z3246,(R Z7509 u47 47),Z3246,Z3246⟩⟩,⟨⟨(R u78 Z626 78),Z4731,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),Z5826,(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨Z2582,(R Z6902 u75 75),Z2582,Z2582⟩,⟨Z3501,(R Z7747 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z758,(R (R (R Z5117 u32 32) u96 96) u106 106),Z758,Z758⟩,⟨(R u1 Z1663 1),(R Z6186 u75 75),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2752 117),Z7070,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3799,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z885,(R (R Z5222 u32 32) u96 96),Z885,Z885⟩,⟨(R Z1764 u106 106),(R Z6290 u64 64),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2820 53),(R Z7164 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4220,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1087,(R (R Z5515 u32 32) u96 96),Z1087,Z1087⟩,⟨(R Z1998 u47 47),(R Z6532 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2981 121),(R Z7369 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4520 u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1218 120),(R (R Z5638 u32 32) u96 96),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6769,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3353,Z7592,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z684 78),Z4973,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1472,Z5994,Z1472,Z1472⟩,⟨(R Z2665 u123 123),(R Z6943 u47 47),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3593,(R Z7805 u47 47),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u27 27),(R Z5259 u103 103),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1825 4),Z6350,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2898 120),(R Z7194 u75 75),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R Z250 u14 14),Z4312,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1120,(R Z5549 u106 106),Z1120,Z1120⟩,⟨(R u57 Z2086 57),Z6594,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 (R Z3101 u123 123) 124),Z7429,(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨Z515,(R Z4588 u106 106),Z515,Z515⟩,⟨(R u121 Z1280 121),(R (R Z5712 u103 103) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u110 (R u78 Z2394 78) 110),Z6823,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨Z3413,(R Z7651 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z705,Z4997,Z705,Z705⟩,⟨Z1505,Z6054,Z1505,Z1505⟩,⟨(R u124 Z2707 124),(R Z6991 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3677,(R Z7842 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3966,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z984 4),(R Z5330 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),Z6410,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2917 57),(R Z7251 u75 75),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z315,(R (R Z4436 u32 32) u96 96),Z315,Z315⟩,⟨Z1153,(R (R Z5596 u32 32) u96 96),Z1153,Z1153⟩,⟨(R Z2159 u46 46),(R Z6652 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7478 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4656 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1330,(R Z5778 u106 106),Z1330,Z1330⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6875 u47 47),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3467,(R Z7696 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z740,Z5042,Z740,Z740⟩,⟨(R u91 Z1590 91),Z6138,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u117 Z2739 117),(R (R Z7035 u47 47) u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4143,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1023,(R Z5364 u103 103),Z1023,Z1023⟩,⟨Z1943,Z6474,Z1943,Z1943⟩,⟨(R u121 Z2942 121),Z7299,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4466 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1175,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1175,Z1175⟩,⟨(R (R Z2240 u75 75) u123 123),(R (R Z6708 u47 47) u64 64),(R (R Z2240 u75 75) u123 123),(R (R Z2240 u75 75) u123 123)⟩,⟨(R Z3259 u123 123),Z7526,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4911 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1394,(R Z5842 u112 112),Z1394,Z1394⟩,⟨Z2606,(R Z6909 u75 75),Z2606,Z2606⟩,⟨Z3530,(R Z7760 u47 47),Z3530,Z3530⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z5121 u32 32) u96 96),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1698 65),(R Z6210 u75 75),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2761 53),(R Z7081 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3808,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z890,(R (R (R Z5236 u32 32) u96 96) u103 103),Z890,Z890⟩,⟨Z1787,Z6302,Z1787,Z1787⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7173 u75 75),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z206 65),Z4246,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1098,(R Z5521 u103 103),Z1098,Z1098⟩,⟨Z2031,Z6546,Z2031,Z2031⟩,⟨(R u124 Z3089 124),(R Z7387 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4536 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R (R Z5646 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u110 Z2322 110),Z6787,(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨Z3372,(R Z7617 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R Z4982 u32 32) u96 96),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1476,Z6010,Z1476,Z1476⟩,⟨(R Z2689 u56 56),Z6952,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3613,(R (R Z7816 u47 47) u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3876,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z948 91),(R Z5266 u103 103),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1833 4),Z6364,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2902 120),(R (R Z7201 u64 64) u75 75),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u78 Z263 78),Z4414,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1124,Z5564,Z1124,Z1124⟩,⟨(R u121 Z2121 121),Z6610,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7444,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z546,Z4604,Z546,Z546⟩,⟨Z1300,(R Z5730 u103 103),Z1300,Z1300⟩,⟨Z2443,(R Z6836 u47 47),Z2443,Z2443⟩,⟨Z3420,(R Z7672 u64 64),Z3420,Z3420⟩⟩,⟨⟨Z710,(R Z5010 u103 103),Z710,Z710⟩,⟨(R u78 Z1532 78),Z6078,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u53 Z2722 53),(R Z7000 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4080 u103 103),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u4 Z990 4),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1871,Z6422,Z1871,Z1871⟩,⟨(R u57 Z2922 57),(R (R Z7262 u47 47) u75 75),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z330 u103 103),(R (R (R Z4444 u32 32) u96 96) u112 112),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1158,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1158,Z1158⟩,⟨Z2197,(R Z6664 u47 47),Z2197,Z2197⟩,⟨(R u110 Z3204 110),(R (R Z7487 u47 47) u64 64),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u68 Z592 68),Z4674,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1337,(R Z5801 u112 112),Z1337,Z1337⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6883 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3472,Z7733,Z3472,Z3472⟩⟩,⟨⟨Z747,(R (R Z5060 u32 32) u96 96),Z747,Z747⟩,⟨Z1594,(R Z6160 u47 47),Z1594,Z1594⟩,⟨(R u117 Z2743 117),(R Z7042 u75 75),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4160,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1053 117),(R Z5373 u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u110 Z1952 110),(R Z6490 u64 64),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2946,(R Z7317 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z366 68),(R Z4476 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1179,(R (R Z5620 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2246,Z6721,Z2246,Z2246⟩,⟨(R u120 Z3292 120),(R Z7538 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u78 Z635 78),Z4920,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5856,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2613,Z6917,Z2613,Z2613⟩,⟨Z3546,(R (R Z7767 u47 47) u64 64),Z3546,Z3546⟩⟩,⟨⟨(R u78 Z786 78),Z5130,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1712,(R Z6226 u75 75),Z1712,Z1712⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7097,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3786,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z843 65),Z5164,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1738,Z6254,Z1738,Z1738⟩,⟨(R u117 Z2786 117),(R Z7134 u47 47),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z170 68),Z4186,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1064 117),Z5417,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1963,Z6506,Z1963,Z1963⟩,⟨(R u57 Z2955 57),(R Z7342 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4490,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1205 u56 56),(R (R Z5627 u32 32) u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2267 u60 60),Z6740,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3325,Z7573,Z3325,Z3325⟩⟩,⟨⟨Z641,Z4947,Z641,Z641⟩,⟨(R u124 Z1435 124),Z5966,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2645,(R Z6929 u47 47),Z2645,Z2645⟩,⟨Z3568,(R Z7786 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,(R (R Z5241 u32 32) u96 96),Z908,Z908⟩,⟨(R Z1813 u103 103),Z6326,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2890 120),(R (R Z7185 u47 47) u75 75),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4263 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1107,Z5531,Z1107,Z1107⟩,⟨(R Z2053 u56 56),Z6564,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u124 Z3094 124),Z7399,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4556 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1268 121),Z5685,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u110 Z2330 110),Z6801,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3380,(R (R Z7631 u47 47) u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z4989 u32 32) u96 96),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1487,(R Z6028 u64 64),Z1487,Z1487⟩,⟨(R u124 (R u120 Z2697 120) 124),Z6964,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,⟨Z3641,(R Z7824 u47 47),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3881,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z966,(R Z5278 u112 112),Z966,Z966⟩,⟨(R u68 Z1848 68),Z6382,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2907 120),(R (R Z7224 u47 47) u75 75),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z281,(R (R (R Z4425 u32 32) u96 96) u103 103),Z281,Z281⟩,⟨Z1129,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1129,Z1129⟩,⟨(R Z2131 u106 106),(R Z6628 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7462,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4628,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1313,(R Z5741 u103 103),Z1313,Z1313⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z6845 u47 47),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3428,(R Z7681 u64 64),Z3428,Z3428⟩⟩,⟨⟨Z719,(R Z5029 u112 112),Z719,Z719⟩,⟨(R u78 Z1546 78),(R Z6100 u64 64),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u53 Z2728 53),(R Z7015 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4100,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1008 68),(R (R Z5347 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1905 117),(R Z6446 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2931 121),(R (R Z7280 u47 47) u75 75),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4450 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1164,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1164,Z1164⟩,⟨Z2216,(R Z6680 u47 47),Z2216,Z2216⟩,⟨(R (R Z3234 u47 47) u64 64),Z7503,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z622 u14 14),Z4702,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R u91 Z1369 91),(R Z5817 u112 112),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2573,(R Z6898 u47 47),Z2573,Z2573⟩,⟨Z3495,Z7739,Z3495,Z3495⟩⟩,⟨⟨Z755,Z5114,Z755,Z755⟩,⟨Z1599,(R Z6174 u75 75),Z1599,Z1599⟩,⟨(R u117 Z2749 117),(R (R Z7052 u64 64) u75 75),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3793,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R (R Z5195 u32 32) u96 96),Z864,Z864⟩,⟨Z1761,(R Z6282 u47 47),Z1761,Z1761⟩,⟨(R u53 Z2817 53),(R Z7155 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4202 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1070,(R (R Z5512 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u110 Z1970 110),(R Z6524 u47 47),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7359 u47 47),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z387,Z4508,Z387,Z387⟩,⟨Z1211,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1211,Z1211⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6754 u75 75),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3341,(R Z7587 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z680 78),(R Z4969 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1469,Z5982,Z1469,Z1469⟩,⟨(R Z2660 u123 123),Z6937,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3586,(R Z7800 u47 47),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z915,Z5256,Z915,Z915⟩,⟨(R Z1817 u103 103),Z6342,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2895 120),(R Z7191 u75 75),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z228,(R Z4287 u112 112),Z228,Z228⟩,⟨Z1116,(R Z5541 u103 103),Z1116,Z1116⟩,⟨(R u120 Z2072 120),Z6578,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u124 Z3098 124),(R Z7422 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4568 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5692 u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2347,(R Z6815 u47 47),Z2347,Z2347⟩,⟨Z3386,Z7646,Z3386,Z3386⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z4994,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1498,Z6042,Z1498,Z1498⟩,⟨(R u120 Z2704 120),(R Z6979 u47 47),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3651,(R Z7834 u47 47),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3885,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),Z5302,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),(R Z6400 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2911 120),(R (R Z7237 u64 64) u75 75),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z306,(R (R (R Z4430 u32 32) u96 96) u106 106),Z306,Z306⟩,⟨Z1143,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1143,Z1143⟩,⟨Z2152,(R Z6644 u47 47),Z2152,Z2152⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7473 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4648,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1319,(R Z5759 u106 106),Z1319,Z1319⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6862 u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3445,Z7688,Z3445,Z3445⟩⟩,⟨⟨Z734,(R Z5036 u112 112),Z734,Z734⟩,⟨Z1568,Z6122,Z1568,Z1568⟩,⟨(R u53 Z2736 53),(R Z7028 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3712⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4127,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1015 68),Z5361,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1919 u103 103),Z6462,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2939 121),(R (R (R Z7291 u47 47) u64 64) u75 75),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4463 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1169,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1169,Z1169⟩,⟨(R Z2236 u123 123),(R Z6702 u47 47),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3247,(R Z7511 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u78 Z627 78),Z4732,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),Z5827,(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨Z2585,(R Z6904 u75 75),Z2585,Z2585⟩,⟨Z3503,(R Z7753 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z765,(R (R Z5118 u32 32) u96 96),Z765,Z765⟩,⟨(R u65 Z1689 65),(R Z6194 u75 75),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2758 53),Z7071,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3801,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z887,Z5223,Z887,Z887⟩,⟨Z1765,(R Z6292 u64 64),Z1765,Z1765⟩,⟨(R u53 Z2821 53),(R Z7166 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z181 1),Z4224,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1088,(R (R Z5516 u32 32) u96 96),Z1088,Z1088⟩,⟨(R Z2001 u47 47),Z6536,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z3010 57),Z7372,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4524 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 Z1221 120),(R (R Z5641 u32 32) u96 96),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6776 u47 47),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3355,Z7595,Z3355,Z3355⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R Z4979 u32 32) u96 96),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1473,Z5998,Z1473,Z1473⟩,⟨Z2666,(R Z6945 u64 64),Z2666,Z2666⟩,⟨Z3594,Z7806,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z941 u27 27),(R (R Z5261 u103 103) u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1827 4),Z6354,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2899 120),(R Z7196 u75 75),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z251,(R (R Z4370 u32 32) u96 96),Z251,Z251⟩,⟨Z1121,(R Z5550 u106 106),Z1121,Z1121⟩,⟨(R u57 Z2089 57),(R Z6600 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R Z7431 u47 47),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R Z517 u27 27),Z4592,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1288,(R (R Z5716 u103 103) u106 106),Z1288,Z1288⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),Z6824,(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,⟨Z3415,(R Z7657 u47 47),Z3415,Z3415⟩⟩,⟨⟨Z706,Z5000,Z706,Z706⟩,⟨Z1507,Z6062,Z1507,Z1507⟩,⟨(R u124 (R u120 Z2709 120) 124),Z6992,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,⟨Z3680,(R (R Z7847 u47 47) u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4056,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u4 Z986 4),Z5339,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),Z6412,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2918 57),(R Z7252 u75 75),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z321,(R (R Z4437 u32 32) u96 96),Z321,Z321⟩,⟨Z1155,(R (R Z5597 u32 32) u96 96),Z1155,Z1155⟩,⟨(R Z2161 u46 46),Z6653,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3183 u46 46),(R Z7480 u47 47),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4667 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1331,(R Z5782 u106 106),Z1331,Z1331⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6877 u64 64),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3469,(R Z7724 u47 47),Z3469,Z3469⟩⟩,⟨⟨Z741,Z5045,Z741,Z741⟩,⟨(R u91 Z1591 91),Z6146,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u117 Z2740 117),(R Z7036 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4146 u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1027 53),(R Z5367 u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1945 u46 46),(R Z6484 u47 47),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2943 121),Z7301,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4467 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1176,(R (R Z5617 u32 32) u96 96),Z1176,Z1176⟩,⟨(R (R Z2241 u75 75) u123 123),(R Z6710 u64 64),(R (R Z2241 u75 75) u123 123),(R (R Z2241 u75 75) u123 123)⟩,⟨(R Z3260 u123 123),(R Z7528 u47 47),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u78 Z632 78),Z4913,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5846 u112 112),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2607,(R Z6911 u75 75),Z2607,Z2607⟩,⟨Z3531,Z7761,Z3531,Z3531⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z5122 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1700 65),(R Z6214 u75 75),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2762 53),Z7083,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,(R (R (R Z5237 u32 32) u96 96) u106 106),Z895,Z895⟩,⟨Z1788,Z6306,Z1788,Z1788⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7178 u75 75),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z207 65),Z4248,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1100,(R Z5522 u106 106),Z1100,Z1100⟩,⟨Z2032,Z6550,Z2032,Z2032⟩,⟨(R u124 Z3090 124),(R Z7389 u47 47),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4546 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R (R Z5652 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u110 Z2323 110),(R Z6790 u47 47),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3373,(R Z7620 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4983 u32 32) u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1478,(R Z6018 u47 47),Z1478,Z1478⟩,⟨(R (R Z2691 u56 56) u60 60),(R Z6956 u47 47),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,⟨Z3620,(R Z7817 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3877,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z952 91),(R Z5267 u103 103),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1834 4),Z6366,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2903 120),(R Z7205 u75 75),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u78 Z268 78),Z4420,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1125,Z5565,Z1125,Z1125⟩,⟨(R u121 Z2123 121),(R Z6618 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7450 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4616,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1302,(R Z5731 u103 103),Z1302,Z1302⟩,⟨Z2446,(R Z6838 u64 64),Z2446,Z2446⟩,⟨Z3422,(R Z7675 u47 47),Z3422,Z3422⟩⟩,⟨⟨Z711,(R Z5011 u103 103),Z711,Z711⟩,⟨(R u78 Z1534 78),Z6082,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u53 Z2724 53),Z7003,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3686⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4084 u106 106),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z999 68),(R (R Z5343 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1874 53),Z6426,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2926 57),(R (R Z7264 u64 64) u75 75),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z332 u103 103),(R (R Z4445 u32 32) u96 96),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1160,(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),Z1160,Z1160⟩,⟨Z2198,Z6666,Z2198,Z2198⟩,⟨Z3206,Z7491,Z3206,Z3206⟩⟩,⟨⟨Z599,Z4676,Z599,Z599⟩,⟨Z1338,Z5805,Z1338,Z1338⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6884 u75 75),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3473,Z7734,Z3473,Z3473⟩⟩,⟨⟨Z751,(R (R Z5075 u32 32) u96 96),Z751,Z751⟩,⟨Z1595,Z6162,Z1595,Z1595⟩,⟨(R u117 Z2744 117),(R Z7043 u75 75),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4163 u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1056 117),(R Z5376 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1954,(R Z6491 u64 64),Z1954,Z1954⟩,⟨(R u57 Z2951 57),(R Z7319 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4480,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1180,(R (R Z5623 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2247,Z6725,Z2247,Z2247⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z7545 u64 64),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨Z637,(R (R Z4924 u32 32) u96 96),Z637,Z637⟩,⟨(R u91 Z1423 91),Z5862,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2623,Z6922,Z2623,Z2623⟩,⟨Z3547,(R Z7768 u64 64),Z3547,Z3547⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z5137,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1729,(R (R Z6232 u64 64) u75 75),Z1729,Z1729⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7117 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3787,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z845 65),Z5171,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,Z6262,Z1744,Z1744⟩,⟨(R u117 Z2788 117),(R Z7136 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z171 68),Z4187,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1065 117),(R (R Z5509 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u110 Z1965 110),Z6510,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z2956 57),(R Z7350 u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4491,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5630 u32 32) u96 96),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2268 u60 60),Z6742,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3331,Z7576,Z3331,Z3331⟩⟩,⟨⟨Z644,(R (R Z4966 u32 32) u96 96),Z644,Z644⟩,⟨(R u124 Z1436 124),Z5970,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2646,(R Z6931 u64 64),Z2646,Z2646⟩,⟨Z3582,(R Z7788 u47 47),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3839,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,(R (R Z5242 u32 32) u96 96),Z911,Z911⟩,⟨(R Z1814 u103 103),Z6330,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 Z2891 120),(R (R Z7187 u64 64) u75 75),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4264 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1113,(R (R Z5532 u103 103) u106 106),Z1113,Z1113⟩,⟨(R Z2055 u56 56),(R Z6566 u64 64),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u124 Z3095 124),(R Z7408 u47 47),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z464,(R Z4560 u106 106),Z464,Z464⟩,⟨(R u121 Z1270 121),Z5686,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2332,(R Z6803 u47 47),Z2332,Z2332⟩,⟨Z3382,Z7641,Z3382,Z3382⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R Z4990 u32 32) u96 96),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1495,Z6030,Z1495,Z1495⟩,⟨(R u120 Z2698 120),(R Z6968 u47 47),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3642,Z7825,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3882,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z970,Z5283,Z970,Z970⟩,⟨(R u68 Z1851 68),(R Z6390 u47 47),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2908 120),(R (R Z7226 u64 64) u75 75),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z301,(R (R (R Z4426 u32 32) u96 96) u103 103),Z301,Z301⟩,⟨Z1134,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1134,Z1134⟩,⟨Z2140,Z6630,Z2140,Z2140⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7465 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4632,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1314,(R Z5742 u103 103),Z1314,Z1314⟩,⟨(R (R Z2452 u103 103) u112 112),(R Z6847 u64 64),(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3430,(R Z7685 u47 47),Z3430,Z3430⟩⟩,⟨⟨Z722,Z5030,Z722,Z722⟩,⟨(R Z1548 u96 96),Z6110,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u53 Z2729 53),(R Z7021 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4116,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1010 68),(R (R Z5350 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1907 117),(R Z6448 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2932 121),(R (R Z7282 u64 64) u75 75),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4452 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1165,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1165,Z1165⟩,⟨Z2217,Z6682,Z2217,Z2217⟩,⟨(R (R Z3235 u47 47) u64 64),Z7504,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z623 u14 14),Z4704,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u91 Z1372 91),(R Z5821 u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2576,(R Z6900 u64 64),Z2576,Z2576⟩,⟨Z3498,(R Z7740 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R Z756 u75 75),(R (R Z5115 u32 32) u96 96),(R Z756 u75 75),(R Z756 u75 75)⟩,⟨(R Z1603 u96 96),(R Z6178 u75 75),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u117 Z2750 117),Z7053,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3794,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z879,(R Z5197 u103 103),Z879,Z879⟩,⟨(R Z1762 u106 106),(R Z6284 u47 47),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2818 53),(R Z7160 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z175,(R (R Z4204 u32 32) u96 96),Z175,Z175⟩,⟨Z1076,(R (R Z5513 u32 32) u96 96),Z1076,Z1076⟩,⟨Z1973,Z6526,Z1973,Z1973⟩,⟨(R u121 Z2977 121),(R Z7361 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4512,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1212 120),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2295,(R (R Z6761 u47 47) u75 75),Z2295,Z2295⟩,⟨Z3351,Z7588,Z3351,Z3351⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z4971,(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1470,Z5986,Z1470,Z1470⟩,⟨(R Z2661 u123 123),Z6938,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3589,(R Z7802 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z5257,Z916,Z916⟩,⟨Z1818,(R Z6346 u64 64),Z1818,Z1818⟩,⟨(R u120 Z2896 120),(R Z7192 u75 75),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z244,Z4295,Z244,Z244⟩,⟨Z1117,(R Z5542 u106 106),Z1117,Z1117⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6590 u47 47),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u124 (R Z3099 u123 123) 124),Z7426,(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4572 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5707,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u110 (R u78 Z2383 78) 110),Z6819,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨Z3390,Z7647,Z3390,Z3390⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z4995 u112 112),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1499,Z6046,Z1499,Z1499⟩,⟨(R u120 Z2705 120),(R Z6981 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3671,Z7835,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3886,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z980 4),Z5312,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),Z6402,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2914 57),(R (R Z7245 u47 47) u75 75),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z307,(R (R (R Z4431 u32 32) u96 96) u106 106),Z307,Z307⟩,⟨Z1146,(R (R Z5592 u32 32) u96 96),Z1146,Z1146⟩,⟨(R Z2157 u46 46),Z6646,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3180 u64 64),(R Z7476 u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4651 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1325,(R Z5760 u106 106),Z1325,Z1325⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6871 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3446,Z7691,Z3446,Z3446⟩⟩,⟨⟨Z735,(R Z5040 u112 112),Z735,Z735⟩,⟨Z1569,Z6126,Z1569,Z1569⟩,⟨(R u117 Z2737 117),(R Z7030 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4138 u32 32) u96 96),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z1016 68),Z5362,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1924,Z6466,Z1924,Z1924⟩,⟨(R u121 Z2940 121),Z7297,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4464 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1172,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1172,Z1172⟩,⟨(R (R Z2238 u75 75) u123 123),(R Z6704 u47 47),(R (R Z2238 u75 75) u123 123),(R (R Z2238 u75 75) u123 123)⟩,⟨Z3257,Z7522,Z3257,Z3257⟩⟩,⟨⟨(R u78 Z628 78),Z4904,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),Z5831,(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨Z2599,(R Z6907 u75 75),Z2599,Z2599⟩,⟨Z3505,(R Z7756 u47 47),Z3505,Z3505⟩⟩,⟨⟨Z767,(R (R Z5119 u32 32) u96 96),Z767,Z767⟩,⟨(R u65 Z1692 65),(R Z6202 u75 75),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2759 53),Z7077,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3803,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z888,Z5234,Z888,Z888⟩,⟨Z1773,Z6294,Z1773,Z1773⟩,⟨(R u53 Z2822 53),(R Z7170 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4228 u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1090,(R (R Z5519 u32 32) u96 96),Z1090,Z1090⟩,⟨(R Z2003 u47 47),Z6538,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z3011 57),(R Z7376 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4528 u103 103) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 Z1224 120),(R (R Z5642 u32 32) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2320 u46 46),Z6779,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3357,(R Z7596 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z4980 u32 32) u96 96) u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1474,Z6002,Z1474,Z1474⟩,⟨Z2669,Z6946,Z2669,Z2669⟩,⟨Z3595,Z7810,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3874,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z942 u27 27),(R Z5262 u103 103),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1828 4),Z6358,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2900 120),(R Z7197 u75 75),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4372 u32 32) u96 96),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1122,Z5558,Z1122,Z1122⟩,⟨(R u57 Z2095 57),Z6602,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R Z3103 u123 123) 124),(R Z7433 u64 64),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4596 u112 112),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1294,(R Z5723 u103 103),Z1294,Z1294⟩,⟨Z2439,(R Z6826 u47 47),Z2439,Z2439⟩,⟨Z3417,(R Z7659 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z707,(R (R Z5002 u103 103) u106 106),Z707,Z707⟩,⟨Z1509,Z6070,Z1509,Z1509⟩,⟨(R u124 (R u120 Z2710 120) 124),Z6995,(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,⟨Z3682,(R (R Z7852 u47 47) u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4070 u32 32) u96 96),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z987 4),(R (R Z5340 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),Z6414,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2920 57),(R (R Z7254 u47 47) u75 75),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z328,(R (R Z4439 u32 32) u96 96),Z328,Z328⟩,⟨Z1156,(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),Z1156,Z1156⟩,⟨(R Z2162 u46 46),Z6654,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7482 u64 64),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4668 u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1335,(R Z5788 u106 106),Z1335,Z1335⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6881 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3470,(R Z7730 u47 47),Z3470,Z3470⟩⟩,⟨⟨Z745,Z5049,Z745,Z745⟩,⟨(R u91 Z1592 91),Z6150,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u117 Z2741 117),(R Z7037 u75 75),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4152 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),(R Z5368 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1948 u46 46),Z6486,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2944 121),(R Z7304 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4468 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1177,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1177,Z1177⟩,⟨Z2242,(R Z6712 u64 64),Z2242,Z2242⟩,⟨(R Z3263 u123 123),Z7529,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4914 u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z5852 u112 112),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2608,(R (R Z6914 u47 47) u75 75),Z2608,Z2608⟩,⟨Z3540,(R Z7762 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5125 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u65 Z1703 65),(R (R Z6222 u47 47) u75 75),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2763 53),Z7087,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R (R Z5238 u32 32) u96 96),Z897,Z897⟩,⟨Z1789,Z6310,Z1789,Z1789⟩,⟨(R u117 Z2843 117),(R Z7179 u75 75),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4252,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1101,Z5524,Z1101,Z1101⟩,⟨Z2035,(R Z6558 u47 47),Z2035,Z2035⟩,⟨(R u124 Z3091 124),(R Z7391 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4548 u103 103),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u57 Z1245 57),(R Z5662 u103 103),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u110 Z2325 110),(R Z6792 u64 64),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3375,(R Z7622 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z690 78),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1481,(R Z6020 u47 47),Z1481,Z1481⟩,⟨(R (R Z2692 u56 56) u60 60),Z6957,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,⟨Z3633,Z7818,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3878,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z954 91),(R Z5268 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1836 4),Z6370,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2904 120),(R (R Z7212 u47 47) u75 75),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4421 u32 32) u96 96),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1126,(R Z5571 u112 112),Z1126,Z1126⟩,⟨(R u121 Z2125 121),(R Z6620 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7452 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4620,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1305,(R (R Z5733 u103 103) u112 112),Z1305,Z1305⟩,⟨(R (R Z2448 u103 103) u112 112),Z6839,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3424,(R Z7677 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z713,(R Z5013 u106 106),Z713,Z713⟩,⟨(R u78 Z1536 78),(R Z6092 u47 47),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u53 Z2725 53),(R Z7006 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3688⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4088,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u68 Z1002 68),(R (R Z5344 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1879 53),(R Z6438 u47 47),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2927 57),(R (R Z7269 u47 47) u75 75),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z333 u103 103),(R (R Z4446 u32 32) u96 96),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1161,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1161,Z1161⟩,⟨(R Z2210 u47 47),(R Z6670 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3211,Z7499,Z3211,Z3211⟩⟩,⟨⟨Z615,Z4688,Z615,Z615⟩,⟨Z1339,Z5806,Z1339,Z1339⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6885,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3489,Z7735,Z3489,Z3489⟩⟩,⟨⟨(R Z752 u75 75),Z5076,(R Z752 u75 75),(R Z752 u75 75)⟩,⟨(R u91 Z1596 91),(R Z6166 u64 64),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u117 Z2745 117),(R Z7044 u75 75),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4167,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1058 117),(R Z5381 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u110 Z1955 110),(R Z6492 u64 64),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u57 Z2952 57),Z7322,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4484,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1181,(R (R Z5624 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2253,(R Z6728 u47 47),Z2253,Z2253⟩,⟨(R u124 (R u120 Z3301 120) 124),(R (R Z7565 u47 47) u64 64),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨Z638,(R (R Z4939 u32 32) u96 96),Z638,Z638⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5954,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨Z2634,Z6923,Z2634,Z2634⟩,⟨Z3550,(R Z7781 u64 64),Z3550,Z3550⟩⟩,⟨⟨Z811,(R Z5147 u103 103),Z811,Z811⟩,⟨Z1734,Z6234,Z1734,Z1734⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7128,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32530 ok32530)
