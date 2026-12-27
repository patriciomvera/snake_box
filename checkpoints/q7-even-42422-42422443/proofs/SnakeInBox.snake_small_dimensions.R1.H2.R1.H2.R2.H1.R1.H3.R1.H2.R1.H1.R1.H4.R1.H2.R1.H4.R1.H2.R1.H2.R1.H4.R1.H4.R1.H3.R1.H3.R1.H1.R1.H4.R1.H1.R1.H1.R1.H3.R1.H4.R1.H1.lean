import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s30874 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211529) (lf 114362497499206) (lf 90117)) (node (lf 56628003282983) (lf 918829986595848220) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926090784102505085681668) (lf 1144046261378089050) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843875) (lf 7231799294908138962958) (lf 843875) (lf 843875))) (node (node (lf 1812045835) (lf 3195205) (lf 1812045835) (lf 1812045835)) (node (lf 1062946280492531852) (lf 9297969756748374245422) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 121510062301387) (lf 1044959917650018318) (lf 121510062301387) (lf 121510062301387)) (node (lf 136905372803241) (lf 6494001592850987663380) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12013723795) (lf 3252619) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 9298239976024551850036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107603027) (lf 1022408385884373028) (lf 6107603027) (lf 6107603027)) (node (lf 62129722499121) (lf 7231844337501482516506) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 119857170497674) (lf 139650460065850) (lf 119857170497674) (lf 119857170497674)) (node (lf 105016045559963) (lf 1144046260438564940) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117012018962432152) (lf 15235530972) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2040055) (lf 104464611000356) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1204363) (lf 3326229) (lf 15571075176) (lf 1204363)) (node (lf 3288670245) (lf 102260219002908) (lf 3288670245) (lf 3288670245)) (node (lf 12027736550504451858438) (lf 9150621013826612281444) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 134706081079461) (lf 999887087736193038) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 81000833945388945089052676) (lf 3424597) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403519221903) (lf 1144034163797213230) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 124809469132820) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 109412288176133264657432618) (lf 990896381558767636) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 83572884127876) (lf 3383707) (lf 83572884127876) (lf 83572884127876)) (node (lf 9002857884217955877012) (lf 8265105217603160948794) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 1022435873809694758) (lf 48934106488855) (lf 48934106488855)) (node (lf 958547) (lf 103364428267546) (lf 958547) (lf 958547))) (node (node (lf 10478020867438799962132) (lf 17046741076) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1548475) (lf 1135030259721961556) (lf 1548475) (lf 1548475)) (node (lf 9224371956933029675210) (lf 6789068428839538032652) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775456473) (lf 107763951239216) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 122887) (lf 3178789) (lf 122887) (lf 122887)) (node (lf 8560118009301034123428) (lf 136347495596060) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047159881) (lf 1144052860461219960) (lf 7047159881) (lf 7047159881)) (node (lf 131407143297191) (lf 107761669537806) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1140973581) (lf 3490139) (lf 1140973581) (lf 1140973581)) (node (lf 16174686383) (lf 7896044232040197341236) (lf 16174686383) (lf 16174686383)) (node (lf 999913480043151502) (lf 1044959918186889238) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7584194661) (lf 7231817313704694988822) (lf 7584194661) (lf 7584194661))) (node (node (lf 3825410071) (lf 131950455947292) (lf 3825410071) (lf 3825410071)) (node (lf 16577454231) (lf 1144037463137452090) (lf 16577454231) (lf 16577454231)) (node (lf 135804116066455) (lf 1022435875017654328) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023603) (lf 91270202834976) (lf 2023603) (lf 2023603))) (node (node (lf 1288063580436086798) (lf 1026943869403299936) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 140200551866543) (lf 8265123247394833252438) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862875) (lf 6936696424625011425292) (lf 140202833862875) (lf 140202833862875)) (node (lf 2056411) (lf 122060556140600) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1253511) (lf 3424565) (lf 1253511) (lf 1253511)) (node (lf 11879669901) (lf 139653009899548) (lf 11879669901) (lf 11879669901)) (node (lf 1679563) (lf 138003608600588) (lf 1679563) (lf 1679563)) (node (lf 66527500738601) (lf 7010456383720266088468) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14026940557) (lf 3424615) (lf 14026940557) (lf 14026940557)) (node (lf 1482931) (lf 1144031965176578100) (lf 1482931) (lf 1482931)) (node (lf 16174948557) (lf 15234973722) (lf 16174948557) (lf 16174948557)) (node (lf 1957999) (lf 96767089967126) (lf 1957999) (lf 1957999))) (node (node (lf 14563942553) (lf 139649654775854) (lf 14563942553) (lf 14563942553)) (node (lf 16711622837) (lf 1008918473160163404) (lf 16711622837) (lf 16711622837)) (node (lf 66526426865689) (lf 1022435875957178438) (lf 66526426865689) (lf 66526426865689)) (node (lf 7852564565) (lf 107762877497376) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013838499) (lf 139653412601861) (lf 12013838499) (lf 12013838499)) (node (lf 104465954111648) (lf 1144046261109653590) (lf 104465954111648) (lf 104465954111648)) (node (lf 123710025212113) (lf 8560172032700990390284) (lf 123710025212113) (lf 123710025212113)) (node (lf 9335178535360133824700) (lf 114361960628286) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 155659) (lf 3326217) (lf 127556637229126) (lf 155659)) (node (lf 10847144907794660253702) (lf 1008901980485435420) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 125907840344261) (lf 8855464099248444571744) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859747) (lf 82472901722126) (lf 1859747) (lf 1859747))) (node (node (lf 11476770955) (lf 3211591) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 918829987132964910) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 1022401787740766228) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150634525732254580904) (lf 96766955749396) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 7896125300132025040954) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134467) (lf 1022421580024102948) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510795824) (lf 8560009910810986151962) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 981886983751221386) (lf 1080976069681348684) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911211163) (lf 1026938369496236116) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558312547387064394) (lf 127558584352872) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 16577781975) (lf 96768163708966) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597587) (lf 3293463) (lf 1597587) (lf 1597587)) (node (lf 7046832169) (lf 1080966172666970140) (lf 7046832169) (lf 7046832169)) (node (lf 15503909063) (lf 9298240002412830916708) (lf 15503909063) (lf 15503909063)) (node (lf 8707908163813707907236) (lf 990883187016384526) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13758472331) (lf 3359063) (lf 13758472331) (lf 13758472331)) (node (lf 131404458745999) (lf 1144037462332145710) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966988999) (lf 1022401787874983958) (lf 14966988999) (lf 14966988999)) (node (lf 1941707) (lf 107762072190996) (lf 1941707) (lf 1941707))) (node (node (lf 1237015) (lf 98965106622492) (lf 1237015) (lf 1237015)) (node (lf 12416606359) (lf 1144031965579231290) (lf 12416606359) (lf 12416606359)) (node (lf 122610110882003) (lf 1022418282294476848) (lf 122610110882003) (lf 122610110882003)) (node (lf 974899) (lf 107762474844186) (lf 974899) (lf 974899))) (node (node (lf 2214813719) (lf 1008923973335646294) (lf 2214813719) (lf 2214813719)) (node (lf 1548469) (lf 1117018059967332436) (lf 1548469) (lf 1548469)) (node (lf 9224371956382669815962) (lf 999880490532110348) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136904835801273) (lf 122060556075056) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1171591) (lf 3162407) (lf 1171591) (lf 1171591)) (node (lf 3959775243) (lf 1117010363385823260) (lf 3959775243) (lf 3959775243)) (node (lf 15638012103) (lf 1022401787203895308) (lf 15638012103) (lf 15638012103)) (node (lf 8781695141208057757862) (lf 118756785979406) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 2214731789) (lf 3408225) (lf 2214731789) (lf 2214731789)) (node (lf 1450153) (lf 8855274923874838855732) (lf 1450153) (lf 1450153)) (node (lf 1071978770662473870) (lf 1130491477735243802) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7315693645) (lf 84672461881366) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972893717) (lf 138547525812252) (lf 5972893717) (lf 5972893717)) (node (lf 1107989974287270038) (lf 9298185936127558189114) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9076770979996205891734) (lf 16845832248) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859795) (lf 990893083829141536) (lf 1859795) (lf 1859795))) (node (node (lf 6509830173) (lf 139653009899527) (lf 6509830173) (lf 6509830173)) (node (lf 12819341473) (lf 1144034166481567830) (lf 12819341473) (lf 12819341473)) (node (lf 14967070935) (lf 8560009903114404757516) (lf 14967070935) (lf 14967070935)) (node (lf 14020088513050675347516) (lf 990896384243122236) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1253509) (lf 3211577) (lf 1253509) (lf 1253509)) (node (lf 12685025445) (lf 139653278367772) (lf 12685025445) (lf 12685025445)) (node (lf 1663171) (lf 1130485979371716622) (lf 1663171) (lf 1663171)) (node (lf 132506789404901) (lf 84672327663636) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7674638256168252850316) (lf 3457387) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1532083) (lf 8855446060660679245876) (lf 1532083) (lf 1532083)) (node (lf 16175079633) (lf 1022413883174158368) (lf 16175079633) (lf 16175079633)) (node (lf 16175194343) (lf 990896381692985366) (lf 16175194343) (lf 16175194343))) (node (node (lf 3959660571) (lf 963869285229969460) (lf 3959660571) (lf 3959660571)) (node (lf 16711622809) (lf 8043744298613848326220) (lf 16711622809) (lf 16711622809)) (node (lf 103972048137830297584074776) (lf 15235334214) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712114405) (lf 118757993938976) (lf 16712114405) (lf 16712114405))) (node (node (lf 55528894275619) (lf 139654083772421) (lf 55528894275619) (lf 55528894275619)) (node (lf 13356277955) (lf 8486511200076538052698) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 14765096972) (lf 123710025113761) (lf 123710025113761)) (node (lf 1148555360443678910) (lf 14765506622) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 548883) (lf 3260685) (lf 127557308317776) (lf 548883)) (node (lf 15503515811) (lf 1116988373152940060) (lf 15503515811) (lf 15503515811)) (node (lf 1026932878448541828) (lf 1144040764222521440) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076773038304280644) (lf 990876589946519566) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 13624270987) (lf 3375437) (lf 13624270987) (lf 13624270987)) (node (lf 25841409253391) (lf 1008901980485746734) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323533) (lf 1022413882368851988) (lf 130306155323533) (lf 130306155323533)) (node (lf 893027) (lf 990893083023835156) (lf 893027) (lf 893027))) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025301) (lf 981886979388637242) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972369477) (lf 1044959919126413348) (lf 48933972369477) (lf 48933972369477)) (node (lf 132506789224625) (lf 6936804518712649908250) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15944730714125) (lf 117656804573268) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 1135024762163740756) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696388194831515674) (lf 5903597691702104670220) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 66528440295513) (lf 104464745218086) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 172037) (lf 3490077) (lf 172037) (lf 172037)) (node (lf 12416524455) (lf 963882476215304220) (lf 12416524455) (lf 12416524455)) (node (lf 5436416071) (lf 1144052859119042660) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798918) (lf 96766553096206) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3154255887) (lf 3211609) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959783715651726) (lf 1144039661355434030) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14966988943) (lf 1022407285433204758) (lf 14966988943) (lf 14966988943)) (node (lf 1958091) (lf 118757188632596) (lf 1958091) (lf 1958091))) (node (node (lf 10268893331) (lf 8926167068) (lf 10268893331) (lf 10268893331)) (node (lf 12416508055) (lf 9150566947541339553850) (lf 12416508055) (lf 12416508055)) (node (lf 122610110881943) (lf 1022435874480783408) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023669) (lf 990910675612794906) (lf 2023669) (lf 2023669))) (node (node (lf 4228128791) (lf 1080981565829988359) (lf 4228128791) (lf 4228128791)) (node (lf 4228341807) (lf 1117019159478976596) (lf 4228341807) (lf 4228341807)) (node (lf 139103322218701) (lf 82472767504396) (lf 139103322218701) (lf 139103322218701)) (node (lf 9187586568371679461560) (lf 7010609525898806263864) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 204817) (lf 3457327) (lf 204817) (lf 204817)) (node (lf 1400971) (lf 1026940568519524380) (lf 1400971) (lf 1400971)) (node (lf 14564335817) (lf 1022418279878557708) (lf 14564335817) (lf 14564335817)) (node (lf 66527500755045) (lf 127552879132686) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5436088337) (lf 3375461) (lf 5436088337) (lf 5436088337)) (node (lf 16174686353) (lf 1144026467618357300) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192777) (lf 1022420479841370138) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177933) (lf 7305631311597431685142) (lf 16175177933) (lf 16175177933))) (node (node (lf 10268893333) (lf 17046757404) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 9298194943326812946490) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 15235252284) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007157) (lf 8560136014899087638560) (lf 2007157) (lf 2007157))) (node (node (lf 15100813465) (lf 1080989262411497479) (lf 15100813465) (lf 15100813465)) (node (lf 12685090993) (lf 9298167937122211463254) (lf 12685090993) (lf 12685090993)) (node (lf 1144037465621479638) (lf 6936804511016068513804) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1711436585663037500) (lf 8560172059089269456956) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1384593) (lf 3359035) (lf 1384593) (lf 1384593)) (node (lf 15906349233) (lf 1117024657037197340) (lf 15906349233) (lf 15906349233)) (node (lf 14698504331) (lf 1130491476929937422) (lf 14698504331) (lf 14698504331)) (node (lf 132506789404841) (lf 7969714097152671875092) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3422724115) (lf 3441009) (lf 3422724115) (lf 3422724115)) (node (lf 12550824083) (lf 8486529193584326639668) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353741) (lf 1022431475360464928) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718439) (lf 114359276273686) (lf 17114718439) (lf 17114718439))) (node (node (lf 6107127827) (lf 1080962875541815348) (lf 6107127827) (lf 6107127827)) (node (lf 16711622809) (lf 9298122895628379537484) (lf 16711622809) (lf 16711622809)) (node (lf 123709622509721) (lf 1044959922079203408) (lf 123709622509721) (lf 123709622509721)) (node (lf 16443547829) (lf 127554087092256) (lf 16443547829) (lf 16443547829))) (node (node (lf 10773348927599102173188) (lf 139654620815480) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8338874188302428700867) (lf 1144037465284935770) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709622460577) (lf 6493920524759159963662) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195139) (lf 108864805060676) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 14899937368) (lf 1335429)) (node (lf 2751782949) (lf 1008905279020367900) (lf 2751782949) (lf 2751782949)) (node (lf 56630687883331) (lf 9298276029010826690656) (lf 56630687883331) (lf 56630687883331)) (node (lf 130307766132901) (lf 7010483402019495477262) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1155085) (lf 3244369) (lf 1155085) (lf 1155085)) (node (lf 105015240155303) (lf 139649654358062) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132676) (lf 1022431474555158548) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909355) (lf 990895282047123476) (lf 909355) (lf 909355))) (node (node (lf 83418980732527781374738436) (lf 3441021) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 6936804533563976614036) (lf 1080966172667183162) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308436063486623764) (lf 1022421580158320678) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1085498367919390896) (lf 7969840201240773361690) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 33537319477269) (lf 131948912214023) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860061) (lf 1135026961187029076) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733439131) (lf 78074720927756) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872496543863466164280) (lf 101166881374256) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1220741) (lf 3178785) (lf 1220741) (lf 1220741)) (node (lf 15637749925) (lf 119852807913500) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 1144052859253260390) (lf 5973286981) (lf 5973286981)) (node (lf 131407277777095) (lf 103363622961166) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11745239183) (lf 3359067) (lf 11745239183) (lf 11745239183)) (node (lf 1369121227842846736) (lf 1144050656471875630) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 16040845511) (lf 1022431474689376278) (lf 16040845511) (lf 16040845511)) (node (lf 2056395) (lf 14899380244) (lf 2056395) (lf 2056395))) (node (node (lf 963853893275631750) (lf 119855693643804) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819259543) (lf 8486511182484352008250) (lf 12819259543) (lf 12819259543)) (node (lf 122609976631447) (lf 16845766704) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007219) (lf 14765211674) (lf 2007219) (lf 2007219))) (node (node (lf 4228079631) (lf 139652338728967) (lf 4228079631) (lf 4228079631)) (node (lf 1564847) (lf 139654083772500) (lf 1564847) (lf 1564847)) (node (lf 138553297944780) (lf 990876589812301836) (lf 138553297944780) (lf 138553297944780)) (node (lf 1007707) (lf 104465953177656) (lf 1007707) (lf 1007707)))) (node (node (node (lf 598057) (lf 3309873) (lf 598057) (lf 598057)) (node (lf 12550758563) (lf 1035951066443415580) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 1022431474018287628) (lf 1663051) (lf 1663051)) (node (lf 66527500754985) (lf 82473304375316) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11879456911) (lf 3506533) (lf 11879456911) (lf 11879456911)) (node (lf 3959857203) (lf 1116991671688134708) (lf 3959857203) (lf 3959857203)) (node (lf 12396716473473078722576) (lf 124809334964250) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1941733) (lf 87970996813846) (lf 1941733) (lf 1941733))) (node (node (lf 10805780629) (lf 1008901982968873006) (lf 10805780629) (lf 10805780629)) (node (lf 1405189058262794264) (lf 1144046259230605370) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 66526426882073) (lf 124809469476926) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121131061) (lf 999903581618815008) (lf 8121131061) (lf 8121131061))) (node (node (lf 2885984291) (lf 139653278638180) (lf 2885984291) (lf 2885984291)) (node (lf 855787295642878112) (lf 9150621006130030886998) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 193520556769312) (lf 8560136003903971360780) (lf 193520556769312) (lf 193520556769312)) (node (lf 1139548161054703836) (lf 118759872987196) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1646761) (lf 3522875) (lf 1646761) (lf 1646761)) (node (lf 15906152589) (lf 139654889177116) (lf 15906152589) (lf 15906152589)) (node (lf 12249124497688531386436) (lf 1022431474152505358) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132506789388489) (lf 87970862596116) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403094675) (lf 3391859) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286613) (lf 8855473082258443518004) (lf 33538930286613) (lf 33538930286613)) (node (lf 132506252353681) (lf 138003608764448) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718383) (lf 14899396630) (lf 17114718383) (lf 17114718383))) (node (node (lf 50031738707979) (lf 139650057412660) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178124558541550665754) (lf 8855464088253328293964) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136904298930329) (lf 124809469689944) (lf 136904298930329) (lf 136904298930329)) (node (lf 7986798679) (lf 7010609514903689986084) (lf 7986798679) (lf 7986798679))) (node (node (lf 15369314469) (lf 139654889250940) (lf 15369314469) (lf 15369314469)) (node (lf 46734412161093) (lf 9298194960918998990938) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714698912) (lf 81373390077966) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3416479) (lf 1044957172494827588) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 90119) (lf 3227913) (lf 118760544075846) (lf 90119)) (node (lf 56628003266595) (lf 95663149137948) (lf 56628003266595) (lf 56628003266595)) (node (lf 97926681079912863791333380) (lf 1144050659424665690) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876195) (lf 7305586271203111387150) (lf 1876195) (lf 1876195))) (node (node (lf 2885787659) (lf 3227973) (lf 2885787659) (lf 2885787659)) (node (lf 1062952877965000844) (lf 1144013273075974190) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 114912724082829) (lf 15234875406) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063176) (lf 7010510426915794632724) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14161207443) (lf 3375481) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 1144046258827952180) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6107619411) (lf 1022413883442593828) (lf 6107619411) (lf 6107619411)) (node (lf 62129454063665) (lf 7969714100451206758426) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 119859250946194) (lf 112159112200268) (lf 119859250946194) (lf 119859250946194)) (node (lf 103916399648923) (lf 1144050658485141580) (lf 103916399648923) (lf 103916399648923)) (node (lf 9150593986187843141784) (lf 127558584336488) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 17114783975) (lf 14765293604) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335435) (lf 3162391) (lf 1335435) (lf 1335435)) (node (lf 3825541157) (lf 981886979388424220) (lf 3825541157) (lf 3825541157)) (node (lf 14430052551) (lf 9298194966416557129828) (lf 14430052551) (lf 14430052551)) (node (lf 134705543946405) (lf 87970459942926) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 9887797105876965343236) (lf 3473749) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 96218744414351) (lf 8412724199592309817390) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898083468) (lf 1044959918052671508) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958125) (lf 104463537258516) (lf 1958125) (lf 1958125))) (node (node (lf 810731505810817156) (lf 17046757381) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424645268) (lf 8412679170193105797178) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104419557713788998) (lf 1044959919260631078) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 958515) (lf 7969849208440028119066) (lf 958515) (lf 958515))) (node (node (lf 10478020867438799962124) (lf 17046339591) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 16980091067) (lf 139653009899604) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675162) (lf 6936642381429482881036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238745) (lf 108863462883376) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 188423) (lf 3195173) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 17046339612) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 1022395190134030348) (lf 13490512069) (lf 13490512069)) (node (lf 135805189808295) (lf 108861181181966) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2214731791) (lf 3539291) (lf 2214731791) (lf 2214731791)) (node (lf 11879702697) (lf 8043618184630142189620) (lf 11879702697) (lf 11879702697)) (node (lf 1071971074081079438) (lf 15234940950) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8389533805) (lf 7969687076654419230742) (lf 8389533805) (lf 8389533805))) (node (node (lf 5972893719) (lf 136348368306204) (lf 5972893719) (lf 5972893719)) (node (lf 16577257623) (lf 8486529196882861523002) (lf 16577257623) (lf 16577257623)) (node (lf 9076798002144061571270) (lf 124809469427768) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056419) (lf 7674638256163890004000) (lf 2056419) (lf 2056419))) (node (node (lf 1318945) (lf 1035951068658057312) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 8412697199984778100822) (lf 17114325167) (lf 17114325167)) (node (lf 15101321431) (lf 7674566187574735667212) (lf 15101321431) (lf 15101321431)) (node (lf 2056379) (lf 14765457464) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1384583) (lf 3506485) (lf 1384583) (lf 1384583)) (node (lf 12684976293) (lf 1035953265466703900) (lf 12684976293) (lf 12684976293)) (node (lf 13758980291) (lf 1044959917515800588) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642313) (lf 990876590349172756) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11879587985) (lf 3457383) (lf 11879587985) (lf 11879587985)) (node (lf 12550840499) (lf 8265123228703135580212) (lf 12550840499) (lf 12550840499)) (node (lf 14027432081) (lf 16845586458) (lf 14027432081) (lf 14027432081)) (node (lf 7584211047) (lf 101165136543766) (lf 7584211047) (lf 7584211047))) (node (node (lf 14564139161) (lf 918833288956182580) (lf 14564139161) (lf 14564139161)) (node (lf 1515689) (lf 1035940071327039564) (lf 1515689) (lf 1515689)) (node (lf 66526963769417) (lf 124809335324742) (lf 66526963769417) (lf 66526963769417)) (node (lf 7852564533) (lf 108862389141536) (lf 7852564533) (lf 7852564533))) (node (node (lf 11476983971) (lf 139653412855910) (lf 11476983971) (lf 11476983971)) (node (lf 103366442483872) (lf 1144050659156230230) (lf 103366442483872) (lf 103366442483872)) (node (lf 123710025212065) (lf 114358605185036) (lf 123710025212065) (lf 123710025212065)) (node (lf 140204310388959) (lf 8560262132181328658494) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 286731) (lf 3178765) (lf 118761215164496) (lf 286731)) (node (lf 11342766243) (lf 1026916379263352860) (lf 11342766243) (lf 11342766243)) (node (lf 918844288368394372) (lf 9150612004428334268512) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876069) (lf 5903651735997144842254) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3227975) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994343) (lf 7896125293534955274286) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724033677) (lf 1022405086275698708) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579047833768) (lf 6936804515414115024916) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1220629) (lf 3473785) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 9150503897146556252218) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 1022431475628900388) (lf 14430134419) (lf 14430134419)) (node (lf 13577312604388730732592) (lf 87971265249306) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 18143888236565) (lf 1117004866700378188) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224227824150620029098) (lf 1035945568885194836) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1558312547387064346) (lf 1859806) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 2023655) (lf 101166210285606) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597603) (lf 3326231) (lf 1597603) (lf 1597603)) (node (lf 7046897705) (lf 1116994970222805020) (lf 7046897705) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 1144046262049177700) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074083391570215076) (lf 91268994875406) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13758505101) (lf 3424599) (lf 13758505101) (lf 13758505101)) (node (lf 7010555477762724118670) (lf 8486529190285791756334) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040730823) (lf 1130488178931875862) (lf 16040730823) (lf 16040730823)) (node (lf 1941675) (lf 114359142055956) (lf 1941675) (lf 1941675))) (node (node (lf 5838675991) (lf 102258473926661) (lf 5838675991) (lf 5838675991)) (node (lf 12819308711) (lf 8265123232001670463546) (lf 12819308711) (lf 12819308711)) (node (lf 119311441748119) (lf 1022424879364341808) (lf 119311441748119) (lf 119311441748119)) (node (lf 811059) (lf 108861986488346) (lf 811059) (lf 811059))) (node (node (lf 2214813711) (lf 1026938371845161046) (lf 2214813711) (lf 2214813711)) (node (lf 16980091061) (lf 1135032458745249876) (lf 16980091061) (lf 16980091061)) (node (lf 123709890977997) (lf 8559955859918876213260) (lf 123709890977997) (lf 123709890977997)) (node (lf 1121531563521933528) (lf 14765391920) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1237127) (lf 3211559) (lf 1237127) (lf 1237127)) (node (lf 1433771) (lf 1135024762163740700) (lf 1433771) (lf 1433771)) (node (lf 14027399365) (lf 1022405085738827788) (lf 14027399365) (lf 14027399365)) (node (lf 9076870067985174806694) (lf 122060555796494) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473613) (lf 3440993) (lf 3288473613) (lf 3288473613)) (node (lf 16174686377) (lf 9150422829054728552500) (lf 16174686377) (lf 16174686377)) (node (lf 1712209) (lf 1022407285701640218) (lf 1712209) (lf 1712209)) (node (lf 8389501005) (lf 6789122477532624715798) (lf 8389501005) (lf 8389501005))) (node (node (lf 3825475609) (lf 17045880837) (lf 3825475609) (lf 3825475609)) (node (lf 1107986675349635222) (lf 1144039662160740410) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076798002144061472918) (lf 1022431477239513148) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1859763) (lf 101165807632416) (lf 1859763) (lf 1859763))) (node (node (lf 53328528777241) (lf 139653010219104) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819308721) (lf 8412724221582542372950) (lf 12819308721) (lf 12819308721)) (node (lf 140202699612375) (lf 87970325725196) (lf 140202699612375) (lf 140202699612375)) (node (lf 1711436586065756220) (lf 999903583497863228) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1384581) (lf 3227961) (lf 1384581) (lf 1384581)) (node (lf 11879620749) (lf 1080990361923141660) (lf 11879620749) (lf 11879620749)) (node (lf 1794251) (lf 1022401787338113038) (lf 1794251) (lf 1794251)) (node (lf 136904835916005) (lf 6051252713483388846100) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 9150593965840568942644) (lf 1466531) (lf 1466531)) (node (lf 15101206673) (lf 1022418281220735008) (lf 15101206673) (lf 15101206673)) (node (lf 17114734831) (lf 104463671476246) (lf 17114734831) (lf 17114734831))) (node (node (lf 6107144219) (lf 981883683739484212) (lf 6107144219) (lf 6107144219)) (node (lf 12416622745) (lf 8265105227498765598796) (lf 12416622745) (lf 12416622745)) (node (lf 103972048137830297449857048) (lf 1022435876628267088) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712114357) (lf 122060555943968) (lf 16712114357) (lf 16712114357))) (node (node (lf 55528894308389) (lf 139654083944560) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624713411) (lf 8855446081551400173658) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961617) (lf 14899314700) (lf 123709890961617) (lf 123709890961617)) (node (lf 1148555360443547838) (lf 14899724350) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 122060556402776) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 1135002771930857500) (lf 15503581351) (lf 15503581351)) (node (lf 1026932878649892996) (lf 9150666047623862812768) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076773038304280612) (lf 999883789201260558) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11476885643) (lf 3457357) (lf 11476885643) (lf 11476885643)) (node (lf 34637770711055) (lf 1026916379263664174) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960629957) (lf 1022418280415428628) (lf 130306960629957) (lf 130306960629957)) (node (lf 893003) (lf 101165002326036) (lf 893003) (lf 893003))) (node (node (lf 46731190542357) (lf 3375485) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996881045) (lf 1008908577555513402) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972254741) (lf 15235055652) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919587536) (lf 999900282681229338) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 33537051025429) (lf 119855693643860) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548349) (lf 139652338729044) (lf 1548349) (lf 1548349)) (node (lf 122610379350227) (lf 6493893502061884063756) (lf 122610379350227) (lf 122610379350227)) (node (lf 66528440164409) (lf 990906278371524646) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 303109) (lf 3522845) (lf 303109) (lf 303109)) (node (lf 15637749927) (lf 1080976068271767580) (lf 15637749927) (lf 15637749927)) (node (lf 5973286983) (lf 9298240003512342544486) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798886) (lf 101164599672846) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3154239499) (lf 3227993) (lf 3154239499) (lf 3154239499)) (node (lf 8781505959783715618958) (lf 1144040760867078190) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730767) (lf 1022408384944848918) (lf 16040730767) (lf 16040730767)) (node (lf 1958059) (lf 122060555845652) (lf 1958059) (lf 1958059))) (node (node (lf 118207768879251) (lf 9060384796) (lf 118207768879251) (lf 118207768879251)) (node (lf 16577405095) (lf 9298140900131284402234) (lf 16577405095) (lf 16577405095)) (node (lf 135804250415303) (lf 124809335144496) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056437) (lf 999917874867535898) (lf 2056437) (lf 2056437))) (node (node (lf 4228128783) (lf 1080981567373705302) (lf 4228128783) (lf 4228128783)) (node (lf 1564859) (lf 139653412601940) (lf 1564859) (lf 1564859)) (node (lf 123160135155916) (lf 5903651734897633214476) (lf 123160135155916) (lf 123160135155916)) (node (lf 1121531562716496056) (lf 103366441533496) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 335889) (lf 3211569) (lf 335889) (lf 335889)) (node (lf 11745452195) (lf 1135026961187029020) (lf 11745452195) (lf 11745452195)) (node (lf 15638077641) (lf 1022420478901846028) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642343) (lf 5903633724897170210836) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5436219409) (lf 3391845) (lf 5436219409) (lf 5436219409)) (node (lf 16174686377) (lf 963869282075836468) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192721) (lf 1022431474957811738) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974509) (lf 7969714098252183502870) (lf 1974509) (lf 1974509))) (node (node (lf 10805780631) (lf 918829990421299246) (lf 10805780631) (lf 10805780631)) (node (lf 66524279119913) (lf 1144040761672384570) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426882133) (lf 16845865020) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389599349) (lf 103364830920736) (lf 8389599349) (lf 8389599349))) (node (node (lf 15100813457) (lf 1080989263955099748) (lf 15100813457) (lf 15100813457)) (node (lf 12685090977) (lf 1144037465016500310) (lf 12685090977) (lf 12685090977)) (node (lf 1843297) (lf 101164465455116) (lf 1843297) (lf 1843297)) (node (lf 139104664527069) (lf 107764756545596) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1646737) (lf 3440955) (lf 1646737) (lf 1646737)) (node (lf 15906250893) (lf 1135039055815114780) (lf 15906250893) (lf 15906250893)) (node (lf 1679437) (lf 1022408384407977998) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 990879888884105236) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5570207763) (lf 3457393) (lf 5570207763) (lf 5570207763)) (node (lf 1482805) (lf 8855464075059188760628) (lf 1482805) (lf 1482805)) (node (lf 123709085556881) (lf 1022435873407041568) (lf 123709085556881) (lf 123709085556881)) (node (lf 1958119) (lf 118757322850326) (lf 1958119) (lf 1958119))) (node (node (lf 6107127819) (lf 1116991672560844852) (lf 6107127819) (lf 6107127819)) (node (lf 1531963) (lf 1144031966787190860) (lf 1531963) (lf 1531963)) (node (lf 136903762043081) (lf 15235416144) (lf 136903762043081) (lf 136903762043081)) (node (lf 1135043461982748852) (lf 8560036937906308562980) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12148056227) (lf 139654620708871) (lf 12148056227) (lf 12148056227)) (node (lf 1613893) (lf 8855464095949909688410) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 7010429358823966933006) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227907) (lf 118760409858116) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138823) (lf 3227925) (lf 127557845188696) (lf 1138823)) (node (lf 3288670247) (lf 1080962874132037660) (lf 3288670247) (lf 3288670247)) (node (lf 12027664485213765386246) (lf 1144050659827318880) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 134705812644037) (lf 7231844330904412749838) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 15944059559947) (lf 3260753) (lf 15944059559947) (lf 15944059559947)) (node (lf 97318524477583) (lf 8855401021365870575662) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 1022435872601735188) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811083) (lf 999902481301864468) (lf 811083) (lf 811083))) (node (node (lf 83418980840614172431630340) (lf 3473789) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759972) (lf 1116994970223018042) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308434414017740820) (lf 1022424878693253158) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1085498367650955440) (lf 990895282449776666) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 33537319477261) (lf 136348368306260) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570810909) (lf 139652607197268) (lf 68723570810909) (lf 68723570810909)) (node (lf 121510733373595) (lf 5682263784414951669772) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872496543863466033208) (lf 103365904662576) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1351813) (lf 3211553) (lf 1351813) (lf 1351813)) (node (lf 12416589993) (lf 123151745450012) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 9298276037806919712880) (lf 7047028805) (lf 7047028805)) (node (lf 131407277777063) (lf 990896381156114446) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11745222795) (lf 3391835) (lf 11745222795) (lf 11745222795)) (node (lf 11216124826914795094032) (lf 1144052855495163950) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14966907023) (lf 1022435872735952918) (lf 14966907023) (lf 14966907023)) (node (lf 2056363) (lf 127553281785876) (lf 2056363) (lf 2056363))) (node (node (lf 1253401) (lf 125353386082332) (lf 1253401) (lf 1253401)) (node (lf 12013854871) (lf 8855446063959214129210) (lf 12013854871) (lf 12013854871)) (node (lf 118211661586583) (lf 1022420481854636088) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056439) (lf 14899429402) (lf 2056439) (lf 2056439))) (node (node (lf 4228046863) (lf 139652339130454) (lf 4228046863) (lf 4228046863)) (node (lf 2089151) (lf 1135043453861691476) (lf 2089151) (lf 2089151)) (node (lf 138553499295948) (lf 999883789067042828) (lf 138553499295948) (lf 138553499295948)) (node (lf 1007675) (lf 108863999754296) (lf 1007675) (lf 1007675)))) (node (node (node (lf 79791760605869320014184452) (lf 3195187) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 1080987063388209180) (lf 12550758539) (lf 12550758539)) (node (lf 6107537483) (lf 1022435872064864268) (lf 6107537483) (lf 6107537483)) (node (lf 66528037642341) (lf 5903651739295679725588) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14026940559) (lf 3539301) (lf 14026940559) (lf 14026940559)) (node (lf 3959840803) (lf 139650057011252) (lf 3959840803) (lf 3959840803)) (node (lf 101553901350691461164236816) (lf 124809469181978) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16980484301) (lf 6789149499130388987926) (lf 16980484301) (lf 16980484301))) (node (node (lf 12416393365) (lf 1080959577006932014) (lf 12416393365) (lf 12416393365)) (node (lf 11511308765289616048152) (lf 1144050657277182010) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769429) (lf 1044959920871243838) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389566565) (lf 104464342564896) (lf 8389566565) (lf 8389566565))) (node (node (lf 3422855203) (lf 139653278367751) (lf 3422855203) (lf 3422855203)) (node (lf 104466222612656) (lf 1144040763551432790) (lf 104466222612656) (lf 104466222612656)) (node (lf 193520556703776) (lf 103363488743436) (lf 193520556703776) (lf 193520556703776)) (node (lf 1139548161054703804) (lf 14765490236) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 7379454317793767374980) (lf 3244349) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 15906349197) (lf 6862999539014284247086) (lf 15906349197) (lf 15906349197)) (node (lf 12249124497688531386380) (lf 1022435872199081998) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132506789388457) (lf 7010501419716539875348) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12013707411) (lf 3424627) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 9150620987438333214772) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855446076609772716176) (lf 1044959918857977888) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1958063) (lf 127553416003606) (lf 1958063) (lf 1958063))) (node (node (lf 120409073868947) (lf 139650056749063) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550600218) (lf 1144039663368699980) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117015867454570696) (lf 1044959922616074328) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17114800375) (lf 990895283120865316) (lf 17114800375) (lf 17114800375))) (node (node (lf 15369412773) (lf 139654889177095) (lf 15369412773) (lf 15369412773)) (node (lf 55530505183301) (lf 1144040763819868250) (lf 55530505183301) (lf 55530505183301)) (node (lf 1013431976446263456) (lf 5682272792713718054926) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3514795) (lf 14899773508) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155655) (lf 3260681) (lf 14765572166) (lf 155655)) (node (lf 10846892702916925472774) (lf 963865983540641820) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 97926681115943860034904068) (lf 1144052858447954010) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892579) (lf 990874390923231246) (lf 1892579) (lf 1892579))) (node (node (lf 9597722763) (lf 3342661) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877562298508) (lf 9297996778346138517550) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 121509793849541) (lf 16845488142) (lf 121509793849541) (lf 121509793849541)) (node (lf 9150666052579048063144) (lf 91269397528596) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12013756563) (lf 3408249) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740197) (lf 1144050656874528820) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107586627) (lf 1022418281489170468) (lf 6107586627) (lf 6107586627)) (node (lf 13577312605488510992464) (lf 990879889286758426) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 119859250946186) (lf 963882479369502796) (lf 119859250946186) (lf 119859250946186)) (node (lf 103916399583387) (lf 1144052857508429900) (lf 103916399583387) (lf 103916399583387)) (node (lf 1117015867454455960) (lf 1859804) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 17114783959) (lf 14899511332) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597579) (lf 3211543) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 1008908577555300380) (lf 7046766629) (lf 7046766629)) (node (lf 14430036163) (lf 1144040764490956900) (lf 14430036163) (lf 14430036163)) (node (lf 9003074085041039229124) (lf 90169483231246) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9887797112474236461060) (lf 3490133) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 105015105904783) (lf 8855446057362144362542) (lf 105015105904783) (lf 105015105904783)) (node (lf 14966989003) (lf 15234924564) (lf 14966989003) (lf 14966989003)) (node (lf 1941731) (lf 7969876226739257507860) (lf 1941731) (lf 1941731))) (node (node (lf 98966046916740) (lf 95666437472284) (lf 98966046916740) (lf 98966046916740)) (node (lf 12819308723) (lf 8486466146488078221370) (lf 12819308723) (lf 12819308723)) (node (lf 12618104419557713788950) (lf 15235072038) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 974947) (lf 999903581216161818) (lf 974947) (lf 974947))) (node (node (lf 10478020865789331144716) (lf 17046757460) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12685107381) (lf 1035953265466703956) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029609626) (lf 7231790286609372577804) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641238713) (lf 114361021104176) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 319495) (lf 3227941) (lf 319495) (lf 319495)) (node (lf 3959808043) (lf 1008923970718318620) (lf 3959808043) (lf 3959808043)) (node (lf 14027399367) (lf 1022398488668962828) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266394310) (lf 990906276760911886) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3288473615) (lf 3318163) (lf 3288473615) (lf 3288473615)) (node (lf 11879702673) (lf 8264979113515059462196) (lf 11879702673) (lf 11879702673)) (node (lf 1071978771065159822) (lf 16845553686) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7584194637) (lf 990876590483390486) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214797333) (lf 136347495137287) (lf 2214797333) (lf 2214797333)) (node (lf 855785096216887446) (lf 8855464078357723643962) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 8191327264458147414166) (lf 1044959920468590648) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056403) (lf 96767761055776) (lf 2056403) (lf 2056403))) (node (node (lf 2214830105) (lf 139653009899525) (lf 2214830105) (lf 2214830105)) (node (lf 12819341497) (lf 8486484176279750525014) (lf 12819341497) (lf 12819341497)) (node (lf 140202833862871) (lf 990879888347234316) (lf 140202833862871) (lf 140202833862871)) (node (lf 2072701) (lf 14899675192) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1646727) (lf 3522869) (lf 1646727) (lf 1646727)) (node (lf 11476967565) (lf 1080989262411497500) (lf 11476967565) (lf 11476967565)) (node (lf 14698520779) (lf 15234859020) (lf 14698520779) (lf 14698520779)) (node (lf 66528037642281) (lf 999883789603913748) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14027071633) (lf 3309929) (lf 14027071633) (lf 14027071633)) (node (lf 12148170915) (lf 1144034164199866420) (lf 12148170915) (lf 12148170915)) (node (lf 15101206729) (lf 1022407286104293408) (lf 15101206729) (lf 15101206729)) (node (lf 7584210991) (lf 103364159832086) (lf 7584210991) (lf 7584210991))) (node (node (lf 7969822190145161576596) (lf 98964972666932) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515673) (lf 1080976068271833164) (lf 1515673) (lf 1515673)) (node (lf 103971162662587912732344344) (lf 124809469542470) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7852433461) (lf 7969930276531855818784) (lf 7852433461) (lf 7852433461))) (node (node (lf 8338730055520019054755) (lf 139653412601863) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 1144052858179518550) (lf 1597507) (lf 1597507)) (node (lf 123710025179345) (lf 118756651761676) (lf 123710025179345) (lf 123710025179345)) (node (lf 140203773386943) (lf 118760007204926) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 548875) (lf 3195149) (lf 14765654096) (lf 548875)) (node (lf 11745435815) (lf 1035923578652311580) (lf 11745435815) (lf 11745435815)) (node (lf 8412634141899923931268) (lf 1144039664710877280) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930430971941) (lf 7010456380421731205134) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 10403045515) (lf 3293511) (lf 10403045515) (lf 10403045515)) (node (lf 26941189316623) (lf 1144026467215704110) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960662733) (lf 1022407285298987028) (lf 130306960662733) (lf 130306960662733)) (node (lf 9150666052578913616040) (lf 7010591491709087449108) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 29139004465171) (lf 3506553) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702859493557) (lf 1144026468021010490) (lf 134702859493557) (lf 134702859493557)) (node (lf 14698569923) (lf 1022435873675477028) (lf 14698569923) (lf 14698569923)) (node (lf 132507192074449) (lf 999895884634652698) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 18143888236557) (lf 139651668025420) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224227824150619963546) (lf 1080981565829988436) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1558312547386998810) (lf 2056414) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 2023639) (lf 103365233573926) (lf 2023639) (lf 2023639)))) (node (node (node (lf 7158066364012550996100) (lf 3375389) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 1135009369000722460) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 9298276031209849946212) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 7674638246268285353998) (lf 1892455) (lf 1892455))) (node (node (lf 918813498284261508) (lf 3490135) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715651750) (lf 8855464071760653877294) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027382927) (lf 1022405086409916438) (lf 14027382927) (lf 14027382927)) (node (lf 1958115) (lf 999917874464882708) (lf 1958115) (lf 1958115))) (node (node (lf 5838659603) (lf 112159112134684) (lf 5838659603) (lf 5838659603)) (node (lf 12819308695) (lf 8412697184591615311930) (lf 12819308695) (lf 12819308695)) (node (lf 122610110881991) (lf 1022425978875985968) (lf 122610110881991) (lf 122610110881991)) (node (lf 679987) (lf 999913476820959258) (lf 679987) (lf 679987))) (node (node (lf 4228128795) (lf 1035945571099918422) (lf 4228128795) (lf 4228128795)) (node (lf 2072765) (lf 139653278367828) (lf 2072765) (lf 2072765)) (node (lf 139103322218715) (lf 81373255860236) (lf 139103322218715) (lf 139103322218715)) (node (lf 1121531563521933496) (lf 14899609648) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1368199) (lf 3309863) (lf 1368199) (lf 1368199)) (node (lf 1400995) (lf 139652338728988) (lf 1400995) (lf 1400995)) (node (lf 14564270277) (lf 1022407284762116108) (lf 14564270277) (lf 14564270277)) (node (lf 1908841) (lf 14765113358) (lf 1908841) (lf 1908841))) (node (node (lf 5435957261) (lf 3490145) (lf 5435957261) (lf 5435957261)) (node (lf 1450129) (lf 1144016572013559860) (lf 1450129) (lf 1450129)) (node (lf 62128917192781) (lf 1022408385213284378) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177957) (lf 7010483406417541988374) (lf 16175177957) (lf 16175177957))) (node (node (lf 5972959257) (lf 17046741020) (lf 5972959257) (lf 5972959257)) (node (lf 1107989974287171734) (lf 8855473085556978401338) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9076798001593970114710) (lf 124809335242812) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 990895282852429856) (lf 1728691) (lf 1728691))) (node (node (lf 53328528777233) (lf 1035953267681312868) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819308705) (lf 8486511197877514797142) (lf 12819308705) (lf 12819308705)) (node (lf 17114587355) (lf 7674638245168773726220) (lf 17114587355) (lf 17114587355)) (node (lf 1711436586065690684) (lf 104466221613116) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1646725) (lf 3277113) (lf 1646725) (lf 1646725)) (node (lf 15906250917) (lf 1117019159478976540) (lf 15906250917) (lf 15906250917)) (node (lf 1663115) (lf 1130488178395004942) (lf 1663115) (lf 1663115)) (node (lf 136905372803303) (lf 6789122476433113088020) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1543675923) (lf 3375473) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 9298167918430513791028) (lf 1466515) (lf 1466515)) (node (lf 16174948497) (lf 1022420480244023328) (lf 16174948497) (lf 16174948497)) (node (lf 1974511) (lf 107762206408726) (lf 1974511) (lf 1974511))) (node (node (lf 32437539397643) (lf 1026919680013271092) (lf 32437539397643) (lf 32437539397643)) (node (lf 16711622837) (lf 8486466156383682871372) (lf 16711622837) (lf 16711622837)) (node (lf 123709622509769) (lf 124809335406672) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980549861) (lf 14765260832) (lf 16980549861) (lf 16980549861))) (node (node (lf 10773132748219717271556) (lf 139654083772423) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13624729795) (lf 9150593986731289870426) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961569) (lf 127552744914956) (lf 123709890961569) (lf 123709890961569)) (node (lf 9408965512754617893054) (lf 127556100358206) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 1044956074325377112) (lf 1138821)) (node (lf 8486285992611741450374) (lf 139649654046748) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 9298240000213807661152) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 84671925010446) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 13624369291) (lf 3490125) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 1080959575597416494) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793800333) (lf 1022420479438716948) (lf 121509793800333) (lf 121509793800333)) (node (lf 892971) (lf 7010609506107596963860) (lf 892971) (lf 892971))) (node (node (lf 46732801187861) (lf 3391869) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460773) (lf 1026922976333430842) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308436063486623812) (lf 1022413883576811558) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1085498367919587504) (lf 101165404979226) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 33537051025421) (lf 131948912214021) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504349) (lf 1008926169741606996) (lf 33539064504349) (lf 33539064504349)) (node (lf 122610379350219) (lf 990869992742436876) (lf 122610379350219) (lf 122610379350219)) (node (lf 66527500640313) (lf 14765309990) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 565253) (lf 3359007) (lf 565253) (lf 565253)) (node (lf 11879653541) (lf 139651667558428) (lf 11879653541) (lf 11879653541)) (node (lf 7047028807) (lf 1144046262183395430) (lf 7047028807) (lf 7047028807)) (node (lf 108202919607636519910162470) (lf 990895281644470286) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 9961448974183116652550) (lf 3277145) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1450033) (lf 9150666020136072118318) (lf 1450033) (lf 1450033)) (node (lf 14966939847) (lf 1022413882503069718) (lf 14966939847) (lf 14966939847)) (node (lf 1859787) (lf 1044956069761974292) (lf 1859787) (lf 1859787))) (node (node (lf 14429659287) (lf 117656670355484) (lf 14429659287) (lf 14429659287)) (node (lf 16577405079) (lf 1144034164602519610) (lf 16577405079) (lf 16577405079)) (node (lf 119311441649815) (lf 1044959919931719728) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007267) (lf 118757591285786) (lf 2007267) (lf 2007267))) (node (node (lf 1812127759) (lf 1117010363385823237) (lf 1812127759) (lf 1812127759)) (node (lf 12819325103) (lf 1117024657037197396) (lf 12819325103) (lf 12819325103)) (node (lf 138553499295962) (lf 6789095450437302304780) (lf 138553499295962) (lf 138553499295962)) (node (lf 1121530463204868280) (lf 7969849224932702535736) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 598033) (lf 3244337) (lf 598033) (lf 598033)) (node (lf 12550791339) (lf 139652607197212) (lf 12550791339) (lf 12550791339)) (node (lf 15638143177) (lf 1022424876948422668) (lf 15638143177) (lf 15638143177)) (node (lf 62129454243913) (lf 6789077440436839301140) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9731956877) (lf 3424613) (lf 9731956877) (lf 9731956877)) (node (lf 16174686353) (lf 1026919677798547508) (lf 16174686353) (lf 16174686353)) (node (lf 12396644407632368042000) (lf 972862188551864346) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16980484325) (lf 990879889018322966) (lf 16980484325) (lf 16980484325))) (node (node (lf 12416393367) (lf 95666437783598) (lf 12416393367) (lf 12416393367)) (node (lf 1405154423310975000) (lf 9150666026733141884986) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 66526963769431) (lf 1022431477373730878) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121131109) (lf 7969849211738563002400) (lf 8121131109) (lf 8121131109))) (node (node (lf 123156108083344) (lf 1117018059967332359) (lf 123156108083344) (lf 123156108083344)) (node (lf 12685025441) (lf 8486529212276024311894) (lf 12685025441) (lf 12685025441)) (node (lf 53332287299617) (lf 990895281510252556) (lf 53332287299617) (lf 53332287299617)) (node (lf 139104664395965) (lf 108864268189756) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1384601) (lf 3473723) (lf 1384601) (lf 1384601)) (node (lf 12684927117) (lf 139654083772444) (lf 12684927117) (lf 12684927117)) (node (lf 44535388921925) (lf 1022413881966198798) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835915945) (lf 999887088138846228) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3422773267) (lf 3482023) (lf 3422773267) (lf 3422773267)) (node (lf 31339638579221) (lf 9150611980239078457396) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178579089) (lf 124809335013408) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040911023) (lf 122060555862038) (lf 16040911023) (lf 16040911023))) (node (node (lf 6107389979) (lf 1116991671687872519) (lf 6107389979) (lf 6107389979)) (node (lf 34638710399003) (lf 1144034165810479180) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762043033) (lf 16846028880) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121147495) (lf 96768029491236) (lf 8121147495) (lf 8121147495))) (node (node (lf 15369281699) (lf 139654620831864) (lf 15369281699) (lf 15369281699)) (node (lf 55530505150531) (lf 9150612001129799385178) (lf 55530505150531) (lf 55530505150531)) (node (lf 8302034753247350751392) (lf 990873291411587086) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3260675) (lf 122060556238916) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 1818844) (lf 1204359)) (node (lf 3825541159) (lf 139650056749084) (lf 3825541159) (lf 3825541159)) (node (lf 12027736542807803314182) (lf 1144052858850607200) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 134705812644005) (lf 7674566188674247294990) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 42333143965709) (lf 3342673) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403519221927) (lf 1144031964773924910) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707800064226900869260) (lf 120956211978260) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811051) (lf 8560136008302017871892) (lf 811051) (lf 811051))) (node (node (lf 83418980840616371656237060) (lf 3506557) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002857885867424759956) (lf 1135009369000935482) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308436063486509076) (lf 1022425978204897318) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1085497268139327664) (lf 999902481704517658) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 33537050976269) (lf 136347495596039) (lf 33537050976269) (lf 33537050976269)) (node (lf 1423171021246464028) (lf 1080987063388209236) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 122610245066907) (lf 5903624713299868942348) (lf 122610245066907) (lf 122610245066907)) (node (lf 113643491687329514818043960) (lf 990896383437815856) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1613957) (lf 3244321) (lf 1613957) (lf 1613957)) (node (lf 15637815465) (lf 125351037141020) (lf 15637815465) (lf 15637815465)) (node (lf 5973352521) (lf 1144050660901060720) (lf 5973352521) (lf 5973352521)) (node (lf 135805324288199) (lf 999903580410855438) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 783705509597364358) (lf 3440987) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1369155862660448272) (lf 7527109350565335220276) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 16040845455) (lf 124809334931478) (lf 16040845455) (lf 16040845455)) (node (lf 1663147) (lf 5903651740395191353366) (lf 1663147) (lf 1663147))) (node (node (lf 1677910037) (lf 126452897726492) (lf 1677910037) (lf 1677910037)) (node (lf 12819161239) (lf 9150593969139103825978) (lf 12819161239) (lf 12819161239)) (node (lf 122609976533143) (lf 1022425979412856888) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023651) (lf 127553684439066) (lf 2023651) (lf 2023651))) (node (node (lf 1288063580436119574) (lf 139652607549530) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 17114325167) (lf 139654620708948) (lf 17114325167) (lf 17114325167)) (node (lf 123710025195735) (lf 84671790792716) (lf 123710025195735) (lf 123710025195735)) (node (lf 2072827) (lf 114361557975096) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1106053) (lf 3309875) (lf 1106053) (lf 1106053)) (node (lf 11879669925) (lf 1117015860944044060) (lf 11879669925) (lf 11879669925)) (node (lf 6107521091) (lf 124809334849548) (lf 6107521091) (lf 6107521091)) (node (lf 62129454227529) (lf 6789095454835348815892) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10805715085) (lf 3359079) (lf 10805715085) (lf 10805715085)) (node (lf 3959840787) (lf 8265105214304626065460) (lf 3959840787) (lf 3959840787)) (node (lf 14027432137) (lf 138003608715290) (lf 14027432137) (lf 14027432137)) (node (lf 2072813) (lf 7305658333195195957270) (lf 2072813) (lf 2072813))) (node (node (lf 14563877013) (lf 1116988374025961518) (lf 14563877013) (lf 14563877013)) (node (lf 1515701) (lf 1144052856300470330) (lf 1515701) (lf 1515701)) (node (lf 53332287332377) (lf 15235317828) (lf 53332287332377) (lf 53332287332377)) (node (lf 8389566549) (lf 7674728328156437577760) (lf 8389566549) (lf 8389566549))) (node (node (lf 11208532131) (lf 139653278654564) (lf 11208532131) (lf 11208532131)) (node (lf 104466222612640) (lf 9150666042126304673878) (lf 104466222612640) (lf 104466222612640)) (node (lf 1585320401054597152) (lf 990896381021896716) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1139548161054572732) (lf 14899707964) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1138699) (lf 3350935) (lf 1138699) (lf 1138699)) (node (lf 846773498378748044) (lf 810743596075876398) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 12249124496039062568972) (lf 124809334865934) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136904835899561) (lf 7231862348601457147924) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161191059) (lf 3473779) (lf 14161191059) (lf 14161191059)) (node (lf 33538661720085) (lf 1144040761269731380) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 15235022880) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 6936696432321592819738) (lf 1974385) (lf 1974385))) (node (node (lf 120409073868939) (lf 918836587491065914) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178115550791936065562) (lf 9298194953222417596492) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1008925627905540248) (lf 15235481688) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16712130791) (lf 103365099356196) (lf 16712130791) (lf 16712130791))) (node (node (lf 8412526037914533249156) (lf 810743593928343580) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042054213) (lf 9150666044325327929434) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013430876934635680) (lf 5903633721598635327502) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3383707) (lf 127556503011396) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286727) (lf 3293449) (lf 14899789894) (lf 286727)) (node (lf 10847144904496058220550) (lf 981880382318559260) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125907840311491) (lf 8486529217773582450784) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859779) (lf 999881590177972238) (lf 1859779) (lf 1859779))) (node (node (lf 10403029131) (lf 3162439) (lf 10403029131) (lf 10403029131)) (node (lf 1062952877964951692) (lf 1144016571610906670) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 121509793849485) (lf 1022399588717477908) (lf 121509793849485) (lf 121509793849485)) (node (lf 8855486620552901755048) (lf 7010555462912068419604) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14161240211) (lf 3424633) (lf 14161240211) (lf 14161240211)) (node (lf 101716973740181) (lf 1144052855897817140) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698602707) (lf 1022420480512458788) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510992432) (lf 999887088541499418) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 981886983751221386) (lf 981896877879017548) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911276699) (lf 981902372551442516) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 2056412) (lf 1794139) (lf 1794139)) (node (lf 2089207) (lf 990888686185218086) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1335443) (lf 3227927) (lf 1335443) (lf 1335443)) (node (lf 3825606697) (lf 1035930175722176540) (lf 3825606697) (lf 3825606697)) (node (lf 15503777987) (lf 9150666049822886068324) (lf 15503777987) (lf 15503777987)) (node (lf 9003074085041039229092) (lf 7305658328797149446158) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 9731940491) (lf 3539285) (lf 9731940491) (lf 9731940491)) (node (lf 105015105872015) (lf 9150593962542034059310) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027415695) (lf 16845537300) (lf 14027415695) (lf 14027415695)) (node (lf 2056429) (lf 8560172037099036901396) (lf 2056429) (lf 2056429))) (node (node (lf 98966248267908) (lf 95666571690012) (lf 98966248267908) (lf 98966248267908)) (node (lf 12416606375) (lf 8855401027962940342330) (lf 12416606375) (lf 12416606375)) (node (lf 103367511405016791359471638) (lf 16845684774) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974931) (lf 104463939911706) (lf 974931) (lf 974931))) (node (node (lf 10478020867438799912972) (lf 981902375437156438) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 16980091067) (lf 1080989262411497556) (lf 16980091067) (lf 16980091067)) (node (lf 9224362949183415074970) (lf 990873291277369356) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136905641107641) (lf 118759067680816) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 581639) (lf 3309861) (lf 581639) (lf 581639)) (node (lf 3959775267) (lf 1026938369496236060) (lf 3959775267) (lf 3959775267)) (node (lf 14564270279) (lf 1022399588180606988) (lf 14564270279) (lf 14564270279)) (node (lf 9076870068535266394278) (lf 114358739402766) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5435957263) (lf 3375457) (lf 5435957263) (lf 5435957263)) (node (lf 16174686383) (lf 8486340042399976734772) (lf 16174686383) (lf 16174686383)) (node (lf 1071978771065127054) (lf 1022405086678351898) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8389501029) (lf 999883789738131478) (lf 8389501029) (lf 8389501029))) (node (node (lf 3825410069) (lf 136348502523932) (lf 3825410069) (lf 3825410069)) (node (lf 1107989974287270054) (lf 9150611983537613340730) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9076798002144061571222) (lf 15235219512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056371) (lf 7969822190140798730272) (lf 2056371) (lf 2056371))) (node (node (lf 2214830097) (lf 139653010202720) (lf 2214830097) (lf 2214830097)) (node (lf 12819341489) (lf 9298140915524447191126) (lf 12819341489) (lf 12819341489)) (node (lf 17114603743) (lf 999887087601975308) (lf 17114603743) (lf 17114603743)) (node (lf 1711436586065756268) (lf 127555697705016) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1187973) (lf 3178809) (lf 1187973) (lf 1187973)) (node (lf 12684976269) (lf 1117018059967332380) (lf 12684976269) (lf 12684976269)) (node (lf 13758980235) (lf 1022399588314824718) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205353373736) (lf 8559982885914686996500) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14027202705) (lf 3359083) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 8412724202890844700724) (lf 12148170899) (lf 12148170899)) (node (lf 16174948553) (lf 1022408385615937568) (lf 16174948553) (lf 16174948553)) (node (lf 7449927727) (lf 7969849206241004863510) (lf 7449927727) (lf 7449927727))) (node (node (lf 1269787) (lf 98961684070407) (lf 1269787) (lf 1269787)) (node (lf 2039993) (lf 139651667624012) (lf 2039993) (lf 2039993)) (node (lf 103972048106303450790821912) (lf 1044959921408114758) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16980582645) (lf 114359947362336) (lf 16980582645) (lf 16980582645))) (node (node (lf 1351717) (lf 139653412872294) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 8412724223781565628506) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179297) (lf 122060555780108) (lf 123710025179297) (lf 123710025179297)) (node (lf 1148555360443678942) (lf 122060556189758) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 286739) (lf 3244301) (lf 14899871824) (lf 286739)) (node (lf 11745419427) (lf 1080959575597105180) (lf 11745419427) (lf 11745419427)) (node (lf 1026930679425286276) (lf 8855473106447699329120) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731139018789) (lf 7231817309306648477710) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11476787339) (lf 3342663) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994319) (lf 981880382318870574) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301325) (lf 1022408384810631188) (lf 121510062301325) (lf 121510062301325)) (node (lf 909421) (lf 7969822183543728963604) (lf 909421) (lf 909421))) (node (node (lf 46731190509587) (lf 3187075) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973625493) (lf 963872580610719802) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569875) (lf 124809335046180) (lf 14698569875) (lf 14698569875)) (node (lf 132507057856721) (lf 96767358402586) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 33537319477275) (lf 139651668041804) (lf 33537319477275) (lf 33537319477275)) (node (lf 9224218816401005428890) (lf 1117010363385823316) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765696388194831515674) (lf 15571116136) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2039929) (lf 990896382766727206) (lf 2039929) (lf 2039929)))) (node (node (node (lf 106501) (lf 3440925) (lf 106501) (lf 106501)) (node (lf 11879653543) (lf 139650459451420) (lf 11879653543) (lf 11879653543)) (node (lf 4899528773) (lf 1144050660095754340) (lf 4899528773) (lf 4899528773)) (node (lf 57731273252903) (lf 990888684574605326) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1171471) (lf 3178841) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 9298185929530488422446) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040845521) (lf 1130491477466808342) (lf 16040845521) (lf 16040845521)) (node (lf 2056431) (lf 8560262109091584475156) (lf 2056431) (lf 2056431))) (node (node (lf 10256777027746147745798) (lf 112159246352412) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577454265) (lf 8486484160886587736122) (lf 16577454265) (lf 16577454265)) (node (lf 135804653084887) (lf 1022431476434206768) (lf 135804653084887) (lf 135804653084887)) (node (lf 111830139851395718072385586) (lf 114359544709146) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214780943) (lf 1080981567239487574) (lf 2214780943) (lf 2214780943)) (node (lf 1564735) (lf 1080990361923141716) (lf 1564735) (lf 1564735)) (node (lf 139103053766861) (lf 999881590043754508) (lf 139103053766861) (lf 139103053766861)) (node (lf 1121531563521802424) (lf 127555160834096) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1630343) (lf 3408175) (lf 1630343) (lf 1630343)) (node (lf 1532075) (lf 1008926169741606940) (lf 1532075) (lf 1532075)) (node (lf 15638012101) (lf 1022408384273760268) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243941) (lf 14899331086) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288604689) (lf 3514795) (lf 3288604689) (lf 3288604689)) (node (lf 1974449) (lf 7896125296833490157620) (lf 1974449) (lf 1974449)) (node (lf 62127843418129) (lf 1022418280818081818) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980517101) (lf 7231844335302459260950) (lf 16980517101) (lf 16980517101))) (node (node (lf 5973155865) (lf 17045880839) (lf 5973155865) (lf 5973155865)) (node (lf 1107989973884518550) (lf 9150620990736868098106) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1777753) (lf 1044959920737026108) (lf 1777753) (lf 1777753)) (node (lf 9224480056518695862450) (lf 999902482107170848) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10625756950164750401552) (lf 1080989262411497477) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12819243169) (lf 8855446079352376918102) (lf 12819243169) (lf 12819243169)) (node (lf 17114587351) (lf 96766418878476) (lf 17114587351) (lf 17114587351)) (node (lf 14020088513050675347516) (lf 7969876248729490063420) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1253521) (lf 3309881) (lf 1253521) (lf 1253521)) (node (lf 12685025421) (lf 139653412601884) (lf 12685025421) (lf 12685025421)) (node (lf 14698504387) (lf 1022405085873045518) (lf 14698504387) (lf 14698504387)) (node (lf 132506789404873) (lf 6936696429023057936404) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812111379) (lf 3408241) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 1144037462734798900) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556937) (lf 1022425977802244128) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194287) (lf 990906277297782806) (lf 16175194287) (lf 16175194287))) (node (node (lf 50031738724379) (lf 1026919677798285319) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622825) (lf 9150548943038434689100) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930391) (lf 124809469624400) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980549813) (lf 14899478560) (lf 16980549813) (lf 16980549813))) (node (node (lf 10773348921001831055364) (lf 139654083960944) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14161600707) (lf 9298167939321234718810) (lf 14161600707) (lf 14161600707)) (node (lf 123709890896033) (lf 6124985643284297842702) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162371) (lf 7969885260326791331908) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 14765719640) (lf 1204357)) (node (lf 1384489) (lf 981883680853491740) (lf 1384489) (lf 1384489)) (node (lf 56630687899719) (lf 1144046261780742240) (lf 56630687899719) (lf 56630687899719)) (node (lf 134706081112293) (lf 6493974567954688507918) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 7453250302387237781643) (lf 3211601) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 1135002771931168814) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306960629901) (lf 1022425976996937748) (lf 130306960629901) (lf 130306960629901)) (node (lf 909387) (lf 7231970434992514236436) (lf 909387) (lf 909387))) (node (node (lf 83417800140907063963435012) (lf 3416479) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702322458773) (lf 1035930175722389562) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544182333624451366932) (lf 1022418281623388198) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8892402629997261095088) (lf 7231970438291049119770) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 18143888187405) (lf 131950321729620) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860085) (lf 1080983764853276756) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610379350171) (lf 999877191997177868) (lf 122610379350171) (lf 122610379350171)) (node (lf 13872496543863466164312) (lf 127554489745446) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1155205) (lf 3522847) (lf 1155205) (lf 1155205)) (node (lf 12416524453) (lf 117653516222492) (lf 12416524453) (lf 12416524453)) (node (lf 5436416069) (lf 1144050660229972070) (lf 5436416069) (lf 5436416069)) (node (lf 108203214755541699262988326) (lf 999902480899211278) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 9731956875) (lf 3293529) (lf 9731956875) (lf 9731956875)) (node (lf 62125695688745) (lf 1144046258425298990) (lf 62125695688745) (lf 62125695688745)) (node (lf 14966939791) (lf 1022425977131155478) (lf 14966939791) (lf 14966939791)) (node (lf 1859755) (lf 14765162516) (lf 1859755) (lf 1859755))) (node (node (lf 14429642899) (lf 117656804573212) (lf 14429642899) (lf 14429642899)) (node (lf 12819259559) (lf 8412724206189379584058) (lf 12819259559) (lf 12819259559)) (node (lf 135804250415255) (lf 15235153968) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007251) (lf 122060555894810) (lf 2007251) (lf 2007251))) (node (node (lf 4228079639) (lf 1117010364392734806) (lf 4228079639) (lf 4228079639)) (node (lf 17114325179) (lf 1135039055815114836) (lf 17114325179) (lf 17114325179)) (node (lf 1135030266232520908) (lf 6936669403027247153164) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1024123) (lf 990896383974686776) (lf 1024123) (lf 1024123)))) (node (node (node (lf 335897) (lf 3260721) (lf 335897) (lf 335897)) (node (lf 11745452171) (lf 1026943867054456860) (lf 11745452171) (lf 11745452171)) (node (lf 8560262142083443769540) (lf 1022425976460066828) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500755017) (lf 999881590580625428) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10805715087) (lf 3457381) (lf 10805715087) (lf 10805715087)) (node (lf 1466419) (lf 1080962874132299828) (lf 1466419) (lf 1466419)) (node (lf 12396716465226405969936) (lf 1022435873004388378) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 15906676941) (lf 999887088273063958) (lf 15906676941) (lf 15906676941))) (node (node (lf 14563877015) (lf 981880385204600878) (lf 14563877015) (lf 14563877015)) (node (lf 11511308765289616048152) (lf 9298239979323086733370) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426882121) (lf 972881979761164350) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121131093) (lf 990896382364074016) (lf 8121131093) (lf 8121131093))) (node (node (lf 2617548835) (lf 139653278367749) (lf 2617548835) (lf 2617548835)) (node (lf 12416589985) (lf 9150611998930776129622) (lf 12416589985) (lf 12416589985)) (node (lf 193520556769360) (lf 999902480764993548) (lf 193520556769360) (lf 193520556769360)) (node (lf 139104127525053) (lf 114361826410556) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1646745) (lf 3506491) (lf 1646745) (lf 1646745)) (node (lf 15906349221) (lf 139654620708892) (lf 15906349221) (lf 15906349221)) (node (lf 44535388872717) (lf 1022425976594284558) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803301) (lf 8560009907512451268628) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10134659219) (lf 3359091) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286629) (lf 1144039661758087220) (lf 33538930286629) (lf 33538930286629)) (node (lf 132506252353737) (lf 124809469231136) (lf 132506252353737) (lf 132506252353737)) (node (lf 2089199) (lf 14765178902) (lf 2089199) (lf 2089199))) (node (node (lf 50031738707987) (lf 139650056749061) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124558541550665770) (lf 1144037464345411660) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904298930377) (lf 124809335472216) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121147479) (lf 7010591500505180471332) (lf 8121147479) (lf 8121147479))) (node (node (lf 12148088997) (lf 139654889177093) (lf 12148088997) (lf 12148088997)) (node (lf 55531042021443) (lf 1144039664308224090) (lf 55531042021443) (lf 55531042021443)) (node (lf 1013431976714764448) (lf 999880490666328078) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293443) (lf 14765555780) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597575) (lf 3293461) (lf 15571058792) (lf 1597575)) (node (lf 7046766631) (lf 918836583665713180) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 8855473108646722584676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474179749) (lf 990879888481452046) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9887580933094851559428) (lf 3375445) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 105015240155279) (lf 8265123225404600696878) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898132620) (lf 124809334915092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 614443) (lf 103364025614356) (lf 614443) (lf 614443))) (node (node (lf 810731505810817156) (lf 3539325) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 139650459664442) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1022431475763118118) (lf 1761367) (lf 1761367)) (node (lf 958563) (lf 8560136011600552755226) (lf 958563) (lf 958563))) (node (node (lf 10477894764999764770828) (lf 17046339589) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12685107381) (lf 1117015860944044116) (lf 12685107381) (lf 12685107381)) (node (lf 122610245001371) (lf 6051198665889813790732) (lf 122610245001371) (lf 122610245001371)) (node (lf 13872496542763149099064) (lf 104465416306736) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1105927) (lf 3277089) (lf 1105927) (lf 1105927)) (node (lf 15637881001) (lf 131948912214044) (lf 15637881001) (lf 15637881001)) (node (lf 7047094345) (lf 1144052859924349040) (lf 7047094345) (lf 7047094345)) (node (lf 128108608413863) (lf 104463134605326) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187857) (lf 3473755) (lf 1187857) (lf 1187857)) (node (lf 1450159) (lf 837768492375031860) (lf 1450159) (lf 1450159)) (node (lf 1071978771065159878) (lf 124809469149206) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9224444023323630321834) (lf 7010456384819777716246) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214797335) (lf 131950321729564) (lf 2214797335) (lf 2214797335)) (node (lf 16577454247) (lf 9298167921729048674362) (lf 16577454247) (lf 16577454247)) (node (lf 135804653068439) (lf 1022431476971077688) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023635) (lf 90170691190816) (lf 2023635) (lf 2023635))) (node (node (lf 1288063580436119566) (lf 139652607565914) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 12819325103) (lf 139654889177172) (lf 12819325103) (lf 12819325103)) (node (lf 15101321435) (lf 6493974566855176880140) (lf 15101321435) (lf 15101321435)) (node (lf 2089211) (lf 118759604551736) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1187975) (lf 3375413) (lf 1187975) (lf 1187975)) (node (lf 12685025451) (lf 1135030259721961500) (lf 12685025451) (lf 12685025451)) (node (lf 6107521035) (lf 124809469067276) (lf 6107521035) (lf 6107521035)) (node (lf 66527500738633) (lf 6936669407425293664276) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879456909) (lf 3408231) (lf 11879456909) (lf 11879456909)) (node (lf 11289668610479358230546) (lf 9150548929844295155764) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 15101206733) (lf 1044959918455324698) (lf 15101206733) (lf 15101206733)) (node (lf 1941709) (lf 91269531746326) (lf 1941709) (lf 1941709))) (node (node (lf 12416458905) (lf 139649654759470) (lf 12416458905) (lf 12416458905)) (node (lf 12416622761) (lf 963882476215369804) (lf 12416622761) (lf 12416622761)) (node (lf 66526426865737) (lf 1022431477910601798) (lf 66526426865737) (lf 66526426865737)) (node (lf 8389566517) (lf 7969876233336327274528) (lf 8389566517) (lf 8389566517))) (node (node (lf 11476967587) (lf 1080990363466727526) (lf 11476967587) (lf 11476967587)) (node (lf 104466222547104) (lf 9298239994716249522262) (lf 104466222547104) (lf 104466222547104)) (node (lf 123710025212121) (lf 104463000387596) (lf 123710025212121) (lf 123710025212121)) (node (lf 1139548160517701820) (lf 127555966140476) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1006739467) (lf 3547567) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877965000868) (lf 8264952088618760306734) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 12249124497688531337228) (lf 138003608616974) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 136905372803273) (lf 990882087907393556) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10403111059) (lf 3506547) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337380) (lf 9150666023434607001652) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 16845635616) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 7010483408616565243930) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 102264984453258) (lf 102263507550266) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124557991190806554) (lf 1144040762880344140) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1117015867454570648) (lf 16846094424) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130775) (lf 990896382632509476) (lf 16712130775) (lf 16712130775))) (node (node (lf 1368103) (lf 837765192095219740) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 9298239996915272777818) (lf 55531042086981) (lf 55531042086981)) (node (lf 827491) (lf 7010438366023221690382) (lf 827491) (lf 827491)) (node (lf 3178761) (lf 990906280519008326) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p30874 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x455e3bd913287831dec1e051559efa3a7c17d8fb2a2a700dc01e84f1094545460c88cc68f971edc3e55035848a40d212fc25f0d7d453e73c8dcb03223c2a8a6c6ed09d21c628a2c66d1dfb1ba438a4dc19b6e37040c88efc9b6f062c0cb8db690e31b1c3af87b71302257c12282d906ee1f3e3e78870a263451c8a283670f0201ac02e91310cda006410a914d068e1ce43d7806900ce00dc01d82cf05021acc38c85f103a9453601b803b079e0f24143514b858e0ee48a4c36707c1451e01b803b0582092c14051018ed644028a2c2cf06ce0f841dd89f8a2871acc38c505ba0b61cba8a0c5c30bf5440601c803b05c2440289fc2191a45448e891805aa27b016c89180a4a27700f47fe51398dda13a4389513786ce0ecc1a3513589c21c4a898c2cf226144ce37587e8a26300dc01d87150d660a02897c6ef058e1c52896c3670f021eb2312c6030c4944ae16787148c4b1da433b862491af23d446b510186ce0c7a401c9011006016a26cc4d92202016a881c05b220607b2664c323069532be3ad86c70bfe0c7c18e81e70726184c3e48cab91aa242448c4c7f82aa01ea636c299042931a66558c7f18da14f40d48c68995706bc0d58cab0a7a3372638ccf9199231c429e81b5195d208e4878822a25315e403d48f9922e23e43975127916220664888818a24b016c04f9123901a2002459c8b31202448641e81cea23f21ac42a511d8856132288dc4f900f54466025804d069d23ee48488fb0e5d445e48088b2902b243c40a511586ce1eba889c897101b2444406511182c2038c03d510f875e0d1a886c04b009a0d2a885c0e500f54426399873b06ce1eb433f87af221644342b79108a21b15f46c385df1b19442e399873b06ce1ebc2bc91099b0e441e3e085b4a20b227c28c510380062002402c05b100a22d2880c8031202226287fc2d100f52116480884493bb27644ee807aa1fb036c03d418582c601ea0c1c1850042060a16ac2d505a601ea87dc2c121f31bbc15847c7a0561d7434987c68b230dec43c8590a1ef0d3c1a380ff02aa04e287ad0e10b4e1afc287850d04a2093401650f38392176a178c2f105de118a1e0c7bf0df20f0243cc87910fe230a828c7bf0f061bc43f448b9a0a222e2866d0cd0fd122ae48488aaa1e3039c03d50ef90fe21e2876c2bf0559238e47a88e2a1d723242ec50e9a0a6244a873c707056a0ab2872c7bb02ea1632871c9171191438635a87490b4d437e12a90aca1bb1b3c3ed50db88c2126286cc44f00f5435e3e1824f05d20e3a86ac80500b5434e41e886b920221aa437c8c510dd43462818524a19f18fc34450cd8e820e2a474c6ef0e311a8647486a0a1971bac3f350c98da6431e23590c08f9b1edc3e650c58f0a1f9a821c7c30e9a0bbc17890430b511fe63fc8914a187248445c509180e601dc0ea50798852408a466c6ed20f11fee3fd88cca0671f0c819457f80b642441ad457b8aa214922a5c57b00ee15fa2a2c54b0e7e1512860c6ed0d7d42fe2368469005942f630286f308521e2432550a588c242923e8c75d0fa10f061e087e891cf181430482148ffb1ff447386a0a1771a84489892111cd42e6369907d04fe0b0410a48c18ff6230245dc917117542de04a817b208711bc01644678f860ba4821446388ce118c01650b580520602859c6dd04fd42c63278632a15f181c304802ca15b0ecc1c6c7c30719224e47a8892a15716c436d87dea1530ecc12783a1206d429e38388ef922a245c47750a58dbe41e2851c86906b5238648488e0a143091414a509f875a0dc284ec6a1117e23d4474509b859e09fa84cc6c3212f1edc3e3509591722484489485191ea2142849c35900b64246436880591d62012847c2ed0e9e040c1a4429d809a18ec14e8214864700ec11681dd03f90c6618c87390645423628385a2a11703f407d874ea1130b8c1c550878f1a04e2842c2e10691420e01c876b024d408e3c59022a10314a4297874e8c83181432086bea0ff0134125824d042941f6117822d04fd41ee25a907b085612a41f48498a0f7110c2228498a0f31f0c12786bea0ef1bcc83ac4610d7d047e07c811e871305fc0c0838920e7167c35f507181f2056c08f506f84961b7c23286bea0db013c224807aa0d73dc43818f66a0d30f2c7a25067815a1b7c13f4843870205fa001c9111085000600680030002016c20d87ff110f243c44350658f7e1dec83044ef89de01ea3e7c7fd12261f3a831c7b710e221dc3fe87fb122623042c5858d0e421a4c3e750618df20ef43f4505f849e0a1413f838f010e037c05643718f7a1b543b687da86df0dbc1b8807aa0bb114c03d505b91f62424439505981ee049281ec7c10b7e40f282bc06f0af9415637d84c8a0a7248443850519242231a812d0250b51413e3e1824f071b0e841c6504d8c061892825c78d0e9d40b63e0902ca0931ef436d84650fc21cdc2d3504782ea0dfa822c2e90e9d410e1d9838aa0831ef482047dd8f7a1f72820c6dd0fb540fe3e085070b9240f623585a0a0771f0428385c908d616a281cc24f206f1f0c174838aa06b0b641bb503385d209541c55031889e1a2a817c175048a162c396837ea05b11ac28385a8a0571ee42808588a0530fa42218769081d409e3dc817506f54096286850f0059408e30286f50426192a342c7870fd91a0e34180790d09) (ReplayFast.packedGroup 6 0x46fe8de858c8577200442c82baa0f71b2483d515fa2be3b3a823d047204146f684a915aa34f07240b591a6a37722ec3fc87c6a3731dac18e51b7825e208c3fa51b58eda41328d9c6db0fb146c607f817ea35f137c23084be858b0b14161807aa35b1be486251ab877a1be434251a9830605d479a51a78b1622e645c85d8a34b18448d1c5152343229446c519f8d96425a8cec6db0b5e1f628cbc245232d466e84a9096a33311ac2d685a0a32f0e648ad9195a1d20dea8c9c6db0fb5464637b90c4a31f156c2eb518d81ca07528c5c52d0b0546263fd85d6a30f140c8c2c45b0b11460e2d585a0a3031bdc2e387e6a2ff388c0d88e08a2fb1d9c3d6517b847a1a1a8b2c2cd059201ea8afc515114222f289ec7570ab61e5a89bc45b0b1943de4008859057943d606b807aa19b16f428385a0a1731da4343507b87fe1842834c5550f2d419e0d78f6ea0bf1dec817c6f70fcd02c6058902e89831ac426050479f8a1e5480c503587d210aa817c7ef0fe940962a987969d9f116c81544d9808e13626dbc02f227932be3db8cae98e31f0487a45918f761642636c7c320bd31a61d8902e8123012404849218c0645923dac01b0f69245e6348c709223446487b47c78f6e1f1a487c04d217124263e09024920f00dc83349018f7e433247fc04f20f523f63dd904686d31dfc1b448f7833236da47ac7bb206923ce369915e91d7013463648e585d244da46ec77f1d9d049e01b812691a70f348344843810e210a31bc6010c6d18d6300863486f71eec1bd46118bfe184208bc031022d18c6300863083df00cc0f741ed806607b2201c0350805100601a8400814700bc051409f805e027a050c02f0141029601780a4825f010c097411b8062046a05ac0410169081e0228206840b0114102411d80620472202c035080907c601981f08413011410441198062046220ec0470839107e023841e8837011c20d4421808e1082319c6010c65233e48b88d29013248440448a99242237244dc921115120d64908834802723ac009481191d6204242bc8eb10ad222e475889a8fe724043f948839202220a413c901104d206e480881a90ff2404445486590fe219241bc87f106d20ce43f8832915b233c45648a5919e229244ac8cf112920c646788308d4323d435048d591ea23ca462c909120d218648488609143242445048859212235243ec87d1109227643e889c911f21f444742df918a0b7a440c8c511c921664628858909b23144264847918a211a403c911100d1fc648887f090bb244444047ef921e1fba424c90f10911cbe47f872e90b723f4397480991ee1cba16fc85d05bd201e42d82de80b7202402d4801900e016a3ffc80100b51fd63ff805a80271fd400947f78fee004a3f9c7f300251fc63f88012a2f30ffc364876108fa026414281e70c2942c6371860121610dde3dd837686ff1eec1bf43798f760de21bec7bb06f916363dc858c8b131ee42c4458b8f72162a2c7c7b90b1d184e2ff86128c2b17fc30a51638da6458a898c607226144ce3df91328f9f1b443e751538da2454a884c7bd221143ee12590faa1bb1ef486e50cb8f7e432a862c7bf2189421e0259086853b08bc14e50ab8f7a42aa846c7c1211942263e19088a0e300e4838411f8072047a830c7bf20c1085602682148857013c21547eb8f7e1faa3f4c7bf0fd11f9e3df87e68fdb1efc3f646858f7e1a122d2c7c10b49168e3e085a287231f0c1c845a98f8216a22d0c7c10b41169e3e085a6a09316bc82440ad806e02b20f2c60903c90fc630383f0824b00e4092412180720482325c6050c95416601c90588273012c09c40bd809202f2091c039024545de01c81268c4f180c31346498c0a1922323c6050c8d1916302864483fb00ec0fe440d807a1032205c03d0815104601e8410881f00f42074413807a104a1c5c7c307150e3e3e1838e8c53180c314462b8c0618aa3f0c7bd0fc11f7e3de87de8fb71ef43ed47d98f7a1f62599c7b7166545a63db91688c4b1b3431251478da6451a870c7c121c1239e02688e6a05300f481447ef8fde004a26cc43109b1024605e808f01221afa8bac05b022e206440051738b2e060a8b8c42b0c0e0fbc3a7516b8e9e04248b5516f8a12142c016516d9ea63f5c2ea8fd8a2d71adc35a8097215d2cce3dc87bb166545a63dc8c04a2cf013c2a251658c121adc0fe8280a2c70b443e451619c7e0a347c8436986d204d41a54e1b826a386a88ece9303163c523dac02508da44723d9c7b30e621ed28abd1290bf944c6223844d07e144a62bb9128a1c7062c0cb8db89e03055c0aa87ae9d9f15d42a44e1b8aea15124acce1b1d9e06d478049159e0a3b540da8e1e90e3006c00e81808f9f1bb427087188f931bb427687188bbb1edc3e74019a28e4404884887122ae25e4884913122c221c48ab803d0c4a2764363875f0f6e00dc01d806b00320b3c140878106ce4514359907f07c21c641a381c309961ce43d7854f0be225643e485dd00bb438c48a4019803201741d89157130101768ab801900b921c6898887122c300dc01d839322bf0b3c1435159828e424a438c01910e20eec4bc4871875e0eec02ec03d0c4a21c44ec401980ba01ac00c806d00d245628aec75b0d8e456e3db87c8a2b31e041b382e9076644dc1a488e7042a19b437487130f66191429a84e90af9)) (q (ReplayFast.packedGroup 6 0x2344308865b10b6283a9b6c3ad0dba1f7a506c8c511e1216e32693490bfe1b241ff865110b6283444986e926d711e42658712a6d319a49b3c6e90e254d962b885faa6c71bac86253618eea28343bb8a05142a17148fc505f8b8e417a9aec45b0a024d729afc8d7117d4d7646890c30b114d6e44a847c91b3184423c8895912a23629acc6dd0fb14d5e2e087e6a6ab113c209466b8cd61ec29a9d0950b154d4637b934f87761fa29a6c3510a9e1eba9a5c7bf0f0e4bc29a4d34914161d845015349a6964d244fe534ba696284c36a934b24ce284a9a5c75d14054d263b28a02a68f1b6c93353458f161d3a9a1c27f050a0b3405653418b7a150a99fc65b0c214cf64678904a6771e041b09084a6731d7c1cb915aa46f1b6491b53378eba425a999d33302ae04e42958339255d4cd6340801900f54cce0808103255f1e8c3d0874e8267009c0108133255d4cc617d81eca65f41dc215532d820604043a7532b810a035405680bd2653118437d9302a64f1bd4156532582fe48d405e532382ae14d409c532181da046a251c6a30d62127224dc4a30d52126a24bc497090e1afa98fc01108054c7608b8355263721bc40f5301885e0f9c08c930108014c660ac8120a0eb103c20586d720e921264248205051202f298bc6ab0d7a127a98ac027004605fa386c45309f61c3c38686bea627065c08c531181de062c08c48b380b2015c02988b30ac94c3e36686889057223c41544c78a260f9c20044c18982131a3f6c6f10fd94c362ea9018a6171004409c87d10254c2607384faa60f123c27d53058d461ac424f53038dbe495a980c87d10414bfe3819020a5fb193c20150a78d86429a97dc43510054be63c387eaa5ef1e2c37a82130c8d124635486bd04fd120e24184910d7d0d3611180330086050486a4345869a1d041a252f5820a1d3a979c0ed02314bc6170874ea5df07840fe52ed8bd615f2975c61d03f94ba630f868ca5cf045c004809ea5cb147c2be52e381f20482970c33506521d3a96fc33b0e9d4b7630f840ea5b71e342a352d981de064408c52d7810e02b296ac09303014b4e423881ea5a30fa481a866b081d4b3e176802ca59b1d2c39e834aa597022407080aca59308d40fe50a7a14e425a86cc03d21b14b1e2838546a58b302c2a88ba8a587140c27f8b98a5831ddc2aa8522a57f202448152bd818a030c7a152bb81a2031c70b52b9806200d40198e7ca56f1e2c32552b5887a35c2959cd611a4218bc6bd52b1908e2002957d16f0a8d47c63af91f0a06b110c81a52ad83ae07b2955c7c305d2412a954c15d22ed4a9e0b0857d00e60752952c4ff0a3143d687a82b0a5471bcc108864aa5431bcc35f529f811a060294ec78b0426244270cc1b51c314a6e4308300a533045418052978ea61f2a94ac6b30fd14a4e2a885d8a5231b24927528f90222072946c45b08f94a2e08a851aa513435445a8566a50f15542a88bb4a50b1b741d387daa5071e0491c528184260d3a93fc0ff027146e61b091b8a4fb0914813527b8dba499293cc6ab08cd49de37987890852191293ac11514e949ce1cb88f4a3730b848dc5271a4621f2a937c3a1240d48a63ae87ca92030edc1d1922912021f6a936c78720c149ae3ba88faa4d3038c0ea52678ede0eac3ed5265875a1f6a931c2eb042923f61d8824511f9498634a837ca4bf0e648ae525d84960a0a92dc24b056149663b8874ea4af092c35f525582ea0df2929c16b24a314042c5524f87fe1852926c3830e9d492e85f86bea4930a1424a862aa48f15bc91e5245873229d2921c4df08c247ee37991faa4831dec3f5523f810a00b290bc6f9242d48d61da9234a47b1dfc91c51df8ebe477a292c5530a4948ee2a990d0a4731dac1b687aea46f07ec313523584aa4222919c39b0ebe1f2a773c1a9035a3b9a918c7530eba2ed2917c809122515ee27f857aa45b1af41414b57a0c60de2580c0dd09392b265648b01072a2d5a564c39b07322b22915c07100ea0752480c6a30d562402914c7310e721fa4359838aa44f1a7c2c75225a12a1632486c7fb1219447e88f82bca44701bc27d522182d20de290fc0af075e06fa90ec2e30639486e1c08182a43309dc35f5217877a1fb28edc4ff23b5485640c87fea42707ec36c862aa4230edc8ff520f8eba467c84a8ecea41b0b641be520b8df61afa904c4ff0a29481e127838aa40b01742ec42f59142231447d851905ea1e6a901c7f9212d4806363875b212d47fe1279088a30711948c151fd89be16ac2fc51fb885212fa844c39f211147e63c186f10fcd47061da91c0a3ef15542ec48a387fe1b243b084ff0a2a228c44f88d71136184429191f58c9a105432251f38c9a153c3cb51f1822a0e6c28d915b23df229448e51ed872e47aa8c4d189123947ae8ad90e906f147560b49196a38f1d4c3bb91c70aa640ac20a88bd23aa19128f4c7550a06154c8af51b38b6246ca8f3c64b0c8a08cc34651e583523baa8f1c0770a0e40b4211856d0a8615148f0c0ff210d477e1cd915aa3bb1d748cf51db8aa6148a8ecc0910985475e22a9002a3ab23143268796a3a73da47b185211db146d636a91b4a2bf0ffc8af51d1811a02f28e7c7f9120947362569006a3971d543288798a3931544875d1bb21d5471e28185532056148c45588bca38b216440051c382b6048a8e0c2550715) (ReplayFast.packedGroup 6 0x103296ec44f25b94fee01893faa863055c93f542f806e037403d542d894e12cc35f542b885e0f9c20d840110ba2222a14c75322b546462e7919085431b3489c4297852e0a8435f542781de0bec08b542580ea01dc31f868aa5d3113c97454238bc60752a10c61d0645507e0ab853102715076022941b900221bc1aa5419808a10d43178801040f2134103541780e601c4207802b03f9449e08c91270ac9505629c81030271504e0ae8120a0af01cc82b5411842a008c05e505d81ce4172a07c035087243526cdc311260d23de47b8d9b031e368aa06c76f0eda07f2629cc530336063c624540b8a42330283ed07d11d60d22a04c08d215d501e66b85d519a5500e35b94029a7717546a04c95992a341469d82fd192550160618c78a4cb1b7439a9264a8070a149648282a8030d846b253e7991605246794ba58ca62e9257ac477019a0292579c2f9028e045a578c6030c0a2bc457a865315e544fe9f3913f1a214ffe17e92aca7fb05340a28c9aa7f743549fcc81d02314fde06a8cd1810a02f2629ccd1031a314a9fac03b006e0a129f5c6b70e96180c3048735050609fc91b93eaa7e7020404f52c98c06182496453f182ba16129f7c0d3018a31e29f6c44d081d4f269e4831ca7d70c740fe53c98692341e0a880f702412bee9e48afa992b341c64a82f71919341e17c82fb1a0d4fa624780aca7cf089410f8d00a5634ac40f8510383ae440a9f2d3e50332063c64453e5992a062c66853d7a7ae1ffa9f1c0c901a231629f0c8030ffe203c973c81925cd4f5e40c811c971f12542084b8997122e3a9e2d3c518a6065c64a53c583324f5a0e5c1cb27894f7e00d805f01594f7613f93db861e35929eccd710baa35ea9ebc19b1889345668a8d350436348a68ac229043e34529dac44727694f5664d85d51931321e64b8521190d21d6350887506f94f4e6c78a6b8c06181453553d18bde1f629e7c15922ed4f361bc93cb834220c443b4bb19752193c5d853ab81f20492535d3ab14d6298e329865b14c54f263278afe9acb180c3048d64a78f4f1c603865b181d4f1e328865318114f1606790f6996f011c0218cb6971702b401081229713180c3028b8b0ca22e229e1c73d0e9215242548546a783363c6be87951a8d4efe22a868894d7180c3028a6b0ca22992913d22706f94ef63018609047207f28d2c6c907fe46929ddcd5d0a2635f29dcc5030b154ede3018607081d4ed630286070a5a10aa9d9c80d013d2496492892700f54ec66be8d730baa33f29d7c489089610329d6c2cb047e1c52886c73d0e96443291bc039246d4eae30186052753299c538864f14d94c1e0ad917698bb31740cb8c9ea5bf038498351c5a38a0ae26bcc3230559359611b81fc99d733ac67282fb191532fe6b28d790a4232fa91bc0f9010e42ba867c6030c0a275603b80750d0d267646190ef06f125d63b687e092cf1dc491b48058892275218bc043062e38221f7c8050ac90cee36c904c862f011471580471c860cec1988e3307de1dac3b886231c92259c22484431ca20c5c72049678ee21dac0228e2b008e390c4b78e4113aa394418bc79512ea26747128513062e37e2311c1570a6a186e223858087df011471583311c660cec0238e4320b237e430d8e4902ae14d4223858120521da43d18e4106460fbc728461ba0b237e40228e2b066238cc19d80471c86188c2898e410886186a311c0451c56259c17d8e25064618743b48e510f2a267230dd0591bf20cec0238e4320520fa44b7861b0c4639424eac233219d25d63ca860f13a925be1f4840e8c470cec0228e2b066238cc3ca899d12ea144c17d8e411c4a188c20743ef9c4a0bec307896e8677011471580471c8632141f781570a6a111c2c0804b06860cec19887ad0c7e45c22a0c46b09890fbe0228e2b008e390c6428c8307de14ec2a092dea11f20ec4f9c819022d0fbe72480451c56011c72183ef0c7e190c728833d06624144719879513e50fbe0228e2b008e390c6428c8307de0cf41a18331211e04e21f7c07708560fbc1a192de8c8718fc32187aaa74f421c96f52c18a064b029d2c2e927471e2c1a453a185de09641c5539f8c5608e4826539d8dbe0a1299fc755267d4e6e06f80e709392c060728b00a733388476b81bb1eb14e5e06b91d0a0871d3482153958d7a096412d8908a7271c6c1eb87b2a7230dbc03d86810f654e3e2dc85f8a50b1d9c942538d8dd219b4389538ba3124cda875c55b21d54e263c08348a70f4e1c3d985770af21c7616a871b8e3a1a8c38d538789f2179427b836f0f654e1636884f10e254e0e0a98138a7031ddc2aa937fa12e4df68e78796a6f71e143f54a0d941a1c129bcc415099612fa9bbc8a912254dd648d88d50e0949061db9240a08716a42389042a6e7141c2a1537188521e242a15121900644829b7c65b0f2d41de3029076a6c30eec82850458f86411299ec77103f649e61d4831a98db08541a34a1188d612fa505c5bd2305216e42d8a129407203c04f485381960ae404f880d10a5280699e879690b70eb442d89ff1422216c4ff927b0eda282c50183ad215628041ff86c90e724d243e985ad140e31b49ae861498db24940f38c6c942349e43ef485ba6da49ec3b789fd05b21eec3b68a0b14060eb48558a0107fe1b243b38a1126c217fc9a487d30b5a281c280845b1012))) (q (q (ReplayFast.packedGroup 6 0x12fa812c7772049555e03b80750d1955569838e98a9bb5374a9955538d3623eaaa8c1910a35553e3bc88faa13b07fc1a883468e4b140437282450f761b14a99909d0e4a1cac1bf554d8aa614621bfc7bb117a230c47d90ef0d3a0dfaaa5c44d0815427622d909caa93171c3f55547807600dc13e554582d205d452955438a0216460ba845b0b215506012802902fd14963bb8524aa7f137ca9ec461093d54ee0148188aa734bd40c4509da13a54caa9bce991baa065c7a655358aa62f921d2c19d1e990e3e0ad92e285c7093c17183a5071d30ce6148651186554ce280952eaa63235c44991789b5706640cd8daaaa5f116c2c7552da87202b2a95ca0b030154a69a180870509549e35186b1093154963b086c10cb614041ff845b0c224d7c2c746478efa191a819c3bf206542d601290b4aa47016c44e84d4aa431ddc2a9879aaa3f0574091551d84620852a8dc5532029546684e858eaa2f1bec15651d98d661adc35e91d8aa2b055c09c532784264c9a940c78b2501544e3298c24aa2314042c7550f8506035492d539fa8be4134224939ea4eb49d4581539fa73e1a2c826550d8b02055c0b18344aa1708541a248f98f72140447c46278c4e40c43155043a72a410c1c8491185d2437c283817d0a1a2444107802caa131dbc93d47e18b621f82a83c2cf2a0b1b4c38c550382aa04e2a80c253041e0792a7fc6c70eb6184aa7ec47100594896286846f0b4113ce22d9225240113be27984eea9f71bb42df84c4a9f3093c13f54f7848a1b9c43ac7bb10e953d63bd87e8a1cf1bd497b82130c9a439aa79c24b29e31b4c35f48cd8da611ac4664a0b8a0e282a8dfc45b237d53be3728bb8a9db1f7c3ee86a30e621fa2a75c6c90d822d92a74c023049a4d0a88dc4f7223543a699c90e924e5488616c83952441539e1a883da974b196c5d24813847a204a99ac67f2669492636b9248a833087ca0c430782b60c1a9f5c6a527d54c760a3931ca2e3013c8b84c698f7631a2052c437014920560a78814a4131d7490442ed91ce0bb2099c0690265457e3b0915e92431a94490510b8096442aa57c35d295d509e0a39426a9cb032c05152598c064962a4dc46f29354ffe10c93fea75b1b4c9d65313828a4c4a263c433098d4cc61119330a5a3113c96851fd8b7e47f28e5c7752395478e2df91e2a99b08e4a6652eb84724baa182c23706090cbe0a8832ea86b1794a1a52e984724ba2a19c44f28654ab610c92aca67f1b0499f54038d4a500a9b4c6cd26d14a8e3c592a2a57b031c95e52bb81a64aea8ccc5bf233123ae11788ea91cb1e04472412782b2049a4ffd0a913fd25be0ac92e2862f010418b4443888625ba909c44d276d1fb63c187ec85cf1dc490942e585ce0b92893c149224d4976160925ca9c743bc48f87caa9c31e1c3f454df859e1f3aa6ec87906f9536e170835d2679536633b87692259535e22a8584830b08ec0c247e18db61f82409c2d50d1502960668477080a204c05254d58df602f2a69c6fb23a120563ca83589017010c0a18802816b031c407880b10fe205420d800d0169534635484c4a99f1bec26154cd8c3e07f2a65c14f100553263698716a98f03648e854c580460a74a1c54c38d661af426454c1901a5232a5fc0e1091e4b5aa5ec6a30d6609fa42bc857107d417611e905c8127025404986bea977039427d42e585ca00b2a5cc6ed08c21b4435f54b7921205ec01654b58d96116c23c510b82a6442aa59c2972963036404854af85c249e2159c7370e7e1eba155c2b30d660aaa3fec6010dc61ff2a56c7370fc125d636a8974a9271e04a4954ab8cda1ecaa54c6df093152860a994a10272143c2d054a7877644caa52c78d0a91528e17483b3292552860a9941524fe169aa4fc73f069152761ae9084a9370094014850d02fe169aa4cc7390691525e1ca8378a92b1b4411e871121b21262a49c367069152463619338a91f1ba432252f3827a4bca843d087282a1d3a45ac53d027115a686a88b50ad10fae205945f07d612fa97ac10725e9523603f80c10141522e13286bea9130f9ca2a4483890602b2a43c035086e4352a42c44700f5520e023912088431084a40c88f00b551fe2f1859722e60edc2e853e981c24fa2a3ec44702c214b42f3857ca8f7203c05084730815448e0c88081019a448ca2d54798e1e1a32a3bc2fb06b551d62f6828782c2161213ec27d0d560a1aa39c2f306a920ae097882b083d51c601492dca8df0bcc08d534582c250ba176c027042a0bb49a2508fa11e073aa36c5970b6951ae0c89458a8d3113c2075467889210aa19dc33b03f9519606e9463892a02b2a30c0dd015927ce4f98888a4b30b8492c545f87d2110c205545d889a15f2a2dc0cd08ee0282a2cc0810141515e3c285cf0fd55156218841aa8a708fc03d530188ee4c02a28d32d0271513e19c83410e9d513641d81ce81ab021406a80ac865f03dc09c4325865e0c943a7544b847241b2a24c087120d504e07c9412a5f7011c97d5447802e007403d5445802a006c03d5083a1060482a21d08b02414b9e40692e6a6374c6c08e544180de01cc2c2543fa65a507a206c3eb081950f60919083a106422a182c30503f90c4611f8688860f048c18383110e9d50ee2759128a623051498854398112022c35f54378a6250c2a1ac45102ae14c42be54338c3e) (ReplayFast.packedGroup 6 0x12444328c1712022cea432d4a7021d124604d87570922409c60b4491a94e0eb4367926715de0b645308395022a4b3c2d78b77059e12449278aa911a2236c122905310ca0ddc18083af29cd302604d83ad181123a616388e890131ddc4044beb97e2529c5f5559b83163ac2aa9d0a916754aae28392aa9813302404d5105812605fa404c75709fe154c404910498130dc460694a7181153f609b802ca49f1b24927907b03ce1934a5e8714a59f1b3c3ef525985c20d741a351f383fe084cabf8c1086ff05d43dd88fd06fe21ccaa9858ea32f19a438a50278f0e5722599c175204e21dc87788c1123e2cca798c7870dee1fa2599d15b0d26544204dcb330136307234dc501022a1d5c16c816f072a1a742c7869f0d36416c1be409b81360ecc79851798d660a0a798c7571666026c1d78b4114c20ee41cc95f11552244c122816920a60dea4e2c1151389355e369828093931d34175846f0b51271648c88a10a3123ee15f82808fe34894a7e85a088b349dc8f9937081372ccc04d810fa1522d0204dcb330f6e1d5c3c784590a962f4c53083990f96246448e88310eae13fc2a988a10a32044c4e489c5118a5484812822b0a2a10ec08a835510da43544348aef021e05a447d81c705b6068c04d87f129b60fdc60644598eae2ccc53083990f962474418891320a62464430816908b22bbc16c9221022a0ec40d083011552070c1a88bef857e0f8222ccb330eae2fbc53083990f96246c44988d70f1a141c3e0835d07524964a4e8fdb181a341c09a85bb0d8e116418c86df03ce53fc30a865b07e6305c16783d916020752607c6d30505116635484590d7a11948bc8b7691f71ddc2a984ff0eae2314aa788fb204a30446ab864d07624bdc5544befa1522fba603d0c324a52fbe2da8b331682060cace8f3897a301d41b1959a966742a41dd8b32979b46543e54b338f0e4d6c5994bc18762465a3c9c65b180d1a7616c8757117a230c46088a110c243bc28c830106fa1e4c34e872e96672ccc5f78b3f14be05bc2da878f28ae152c5e8855303063cc2599c78722661d5c607891911422f345998b2b158a289428081150a32154ca2b8b2096671d5c3c39133181e244c861891928ae2ccc37891f5178229145f4c16f24a12cce599878722662f34a2b8757181e244c86192cf17d12f363ab87872266303c170835d293a515c1a3812903fe2f32607d0972be61b0c59d4bcd9232244c8618bcd0de247d45e08c0f24a12f3648c88ab1236238c5e695e4abe7425c3e586c30732296aaf8c3990f9547d63bb855309fe22ac462852323ea4092a71c27d0db207f299cc39729c52fa63ab8b2b17d62f045f48ae30d8613fc3bb860105b248bc99c532784960afc99355ef876249caaf6c17520c649f2af5d09524a1570e48c9200a47703bc98e4c0f82ea2c825e7d05324a92f365e7957f2b862f325e7cc0f179e1dd491d55e9876243a2a7bc60129ed579e93e8aa4abcb2facabf8be8a94f1e1ca53527d876249f2967c17524a10bae17592ceabc73f647ef87951f6557862dd903ea6d71f04283878d0ede4bc29adc5cd0fd5124636483ff0d9e1ef437782c124ae092c22c84910506079c04c935b249d1bae36483ff08b61bac3678ecf117e235c449936b20f5104e9aa841308961c4a9b5c64d26d555461ff9550abbf3adc80b85131fed577679c818b1d6d576e1168214abb31f04377906ea9c7538c47a55d79fb23f4c2898e9eabab01fc06080a2a9e71bbca7955d3889a1612ab8c5470a8a1d143a4850b0a12013cab855d182fa05ec85755cf812623b2ae6c5cb0fd5572e3df86f920dd57262e6902eab8f3db475b81971bd146763b7919ca18b172c86255c58cd21c5aae1c5530eee4342ab8d5710d7d570636884e12a793d5e71d8ee9035e3d5aadfc4e12b7b118424e55bb8896104aadcc1752a6556de0ff957eaa73024ca9c4db3833a36ca45cc8b924a156d6471957ea57f1ddc95f9024a4af1b749329256ab67113420955b182ea1c92ad7c6d50c5556b62ad87572ac2196c8d188d70e4e242c3cb55ab807a00ec31551a38eae0ffc8d19560ab53035c048515f8a02457aaa6c4ff2a99149627f8524ab4f0774140526b8c0249aa826c553204a413428a479191421d743db85ff20f60ffc47d87910a29554648990c32a66140448c88a11236224caa8928cab4b05bc2c755a38de61912ad0c4ff2a9d567e23585a4ab3b05d40b48a54a58f15bc3bf92c6ab3704e41a45599887e200aacbc9671695565608a8978ab271bec262504d8c9a0fcc8265591828e1462ac7c1b51c9556363cb8511267d562e82990c30a0205bcab3558983161462ac3c04d009e192aac2c6bd050111ee22d847aa227444c26a558383fe42c2ac0c1dd042955fe37186530eea18ca384c4cf01921c24abec69708f555ee36b904caaf32d0c4b38ac6aaef00c401a851aaaeb194c3ba8798aa9f1804aa7508ba1160492a80c2eb2a0155ce23585bf0b4955c612b8253005923b697a817e8dff0ffc3b085ff08b61b1446b88930d4241ec37f84788ffb1ff4476556f8eea18c244ac895251955b6283874eaad716f49b95569a18654ca812c7572049559e2c7869f06f554863ab9520aacb1a7c1be55638df611ac35f556187fe4cfaaafc213068d55760b79532a44f430c8299226aab720cc0d055598df6)) (q (ReplayFast.packedGroup 6 0x308c34186b30ca642247f683b116912d0e3989180967316fc8c14b2f974e2ed43288bae964b2e945d84b17976e2eec32d8baa958f19dc38d477b85ce2d4a17ac76724f50b9e17a8b2f23222c9458b82e7167215443bd854b0b9a40623bdc2f5165e1decae442f5a3222c9458b82e71672154427f82f4944f3b3c9af929085cf0b9c5a88a7f165e289c0c1816b0b8e3cea17ad1a7144d0b9e58b963516721d743db962d16a6464459284ff0aa24a4c46588c911421fe428a909724022d341f9869116862d3c173877705ea2b1ab16d6352c5a2ce2b1ad63116a558ce2d5901cac63171cb1051b1811a46c2b17c447085558b60e48a26841f083c12982acac571704b10562988d617342d05627811a05fab12c2cf181d588e1dd8f30ac430eec97c545388a6514ab0fc7692c3b0d9c3c087aeac371fe4900557987fe3aa286ec3ad21b92d3699b92010d862d0c5a686772af248cc51356198b6a1262b0bc423098128063ab86c314024092b0ac5072331440e10c91028fb31d9c3ec56138f4e14ac3a756119f4e3a242898fa0ac1f056408f552f829203bca97560d903a046a44ad07b07fe2252905c46109c2126212ac255241555f6abe8704ac1753fc6559200855f1bbc12582c1055e0a0aaf8c45b0d4129161658a449e33180c78c55c58eba57c2837c7c120dd0e960cb83a4aac71f04ab154fb89d253ea05ac4310169205611588148267018409955bf8d9a5712993c3b9264d4a463b09290a58f16f496352678da256fa92bc7bd24ad41ee3b0907a860b1b3c93341e183c20c12b04d06d00f6012426042f58eb20bd2a0ec0332839191632686510c8a30d29abc0710d1929fe2e085ad2c121f6453f87310d624d5ab04c5c10d461aa49ab873f0b41581e23286db0b5e29faa4ac6d10e26525438c56058ede46ca384c0cf0e11149e02380430a4d2fae45088c517d5580e5278ae4ac03140427f8bc8941b283490055ff8daa56aaafec6690c5157ee8489474941b194450655f98b7a141c235903f26e217ac8fd487d8dc6194c43e55f78cb629a2506d1cf227921f6506913c904321f44108116a6c717149b155f5aa122b92a40c78929011bd63e086050dea41baae2c6e92b89492e376924aa92f05bca4b55f3859e579e369914cabcb11ac2df85a8a6df1d549b751eb8f7a47aaa87c24b2a1d57363aa86c90c254b2e36982cf04fa52f413f92cb2a0d496e37d925aab1b15542eb554d84961bbc16082aca6d713c49b5552fa42a046aa76c6cf2299539e0b7952ea90310a42a651358dda1b4489a54558d521ac438a53ad872a2a02157c0d5055d4dae36888e8a59f097413686bea57f06546e5529b89e21c6a921c5c324852fae3ab8beaa32b0e64af881692329493e36d85af0fbd48be2dd85a0a407042c18c51f3848a41328f5c6fb24ad465e0b491ea83f707ec173849504f929fe53f87d8860304541ca8300a0b71b4c38a504d8bba0dda34ec6e90d39043e3ab83ff021d124636187b70eae425c595891b1232235c462849096771ba48fa4b378eae5532595c5ff245e4802574c42507e12b9e0af81d495bb4a6c48c4aa38b0a152253fc7370b41295ea409454948b08dca5e93ac9413141c2d4908d08ca16ea500d20312091a76366919689231d5c32d958c821f196c500933e8137026c08783b307762d021bfc6530c61043e04d8f31021d026e2488b2b01360dfc50483bb0d392826248837f01362cac798869d8f722f4c57787770d350dfe04d8b2b092214043ab8a19148a0b643bb869d075e0ee41bf8a088d3b3cc4530409b9656124452b809b07761a7204dcb2b0922295c34e849114ae05bc3c68b2b06e614042c3878f294e418404d90510c16060c341858b118643bc53f865b1e7929fe57483952bcd1a760b7850115de0e5434e858a8137124452b816f0f1a2cac280809b20c2162c46190ef15460dc41c9869d24fa29fa34ec16f0a021ee408a869c95472a8c57383b12441295e52b83bb14c1295e5958a1905b21e3424885010eae29848309051141229641d8877506fd21960ac81d4892321942489027021d124659b8a570bfe1d5c3dd904d09220ebc1dd8a6117a62bbc91084ff0eee0b6482d4491a09a1eec59b849114ae196c30585ff0dfa026c3c7924f15ba04541ca82d923e62f4c1d68b3aa3e71d5c8f94add8f1e152c56e8aef0aa6406c8288682a49f1eec3ab8a19148a0b648f9c4ff257d413659b849114ae196c360809b0eae0b843b7835d07560c7418d8d0703ce184c46888d71152242c82683bb204a2f4a826c35d293a0d143c3878b03ba08b48f982149e3318143418d8e966f219459b8e61021d2cde04d8865166e39845308aef022a0e541d6816917953026298834897973a7c9d58f20966f49949b54a5790ca026c3c786dd21520eb46048a57166e41342a58bcb0aa630341dd878729da499c3f58ae70b2e0e540b48f18a09b30244328c0d1cc31e341dd95cc9813427c04d4beb89fe41325f3c08728c12b8e16c8302953f0ecc8ff4a4f87560dc2432c86509222a7c5f3865b149e1bf404d878f075a2cac5718115072a2fc459dc3bb20a21a0c74e9307279e0f72595d50901352a7e5f8809b0daa1db43018a4f0f7a24041dd878720c22cac9338a9f15c604540c181690762422c73048db8f1647d2432d0a916551246604809b17d6) (q (ReplayFast.packedGroup 6 0xb74450931d166d42760e69095ac362412844d361153e2c343b78b850ea20e7454682450762465451a40058ab62ebc48c88a1052a24743fd88c51236235c363913d0c2253fc3cf872707fa088c28c82e7000a4c7202ec05d240141860e491f6838f48d497b877a8347071c04e81a2a05f0e4c8ae4cab8aa630a2616c737152613a45a14c2987fe47748f79208984f307c1aa4c2599564772611c6ed097d307e330822329fd1fde2ad809a85bf0b7c3fb4bf58dd24e125f9c425097d2f0e39b8731268111662e18458977703e40bf4bb78296073c8698354976b11aca7d4bb186ba0f8a5d4c5c30a852cb67f381b31c952c8e3cd865f08ff1984173440397622474418891b11ae100c591876b17522cb40e686c70ea21cd4376847f09c242945ad82cf0752532432686110c260fcc0f39267013229dc1cc835d0632042c0e481a688ff100c3768bb11236224c46b8b230ed62cb45de81cd0d8e2e0c1ff929120f6079c32682cf0752532447984cb013211fa5d8cb230ed62cb45de81cd175f1b1c99b4bab8aa24a925d4c76b1646306caf98402974b0e6452e4b518b52178c2d34b498b7217ca5a2c0df25ad2d0e214948123f64a8c09b90be965b1dac3b78c411647529c2014b158d121c6a557c50107fe146a556c6d3297a1c62555c6f308d61dc43b587370e62172421491fb26e211448f34a938de61dc43b587370e62170c9b884290ada479a171c16705c528f639891811479100e2018a518e624d42523c3a904f921ee3b7873710f528f6ae48bec90f716ecb144635a4020732201c76b080642a45ad44038ed61dbc62084030c692146af593368c6b1dac0e68c3d0d821dbc62087510c6a2ae41d891d514ed18d63b58751039a2ef43b78c410d820e7461b864f0f8e2e0c37189f513e21cdc398915b1236235c471861129fe0fcc0f383b9293a4964a8081ff216218d43bc841517c604dc23183f1005a095c1d480a927391f1e83d8cab22b5195e38283f309965862201c39914ed07360e6876b0ee230bc1dd873108064d6c5fa4403955e07343b8876b185e529c61386c307762ea417987510e62425c48990c328ae55245eb8c0b23924b149298402839b07343b8865721522c5232bc7c7039a1dc432b484fa186414c63447c7839a1dc43e38a93048a213c5578751147a0e648ad891320a60dee1d8837a909f07343b88aaf0d862e9ca538bac90432464462891b11c61dd43a887390e6218cc84e87988f8f07343b88bad0d1f1cc4830465782d228f222cc7510e6e11622ebc46b0b51170639b8b38861b0efc819830d13ad0e761ae83b913ad073632b81cd23f2175c32b839d013617043b8868f24222cb2347c5d7073a026c32b85c5039a1bc455787710d1e4844591468f8ea21cc48e391f50d26246484b45d7873a026c32b85c10b8a07343788aaf0ee21cc42eb817524a222f446091f5123a1a3a2ebc731178647d448c8850873b073432b86f1155e1dc4398839d0bae17342e78bc323ea2464a5393370d862fca347d5c5148d196623285a88baf195c8fc81cc88bb12742dd439d8a02156c55782f30ea243ac1ce89191226228486185190806062c928439d8ee22abc0e686570ab646ec46485d721d6070c427850105e61d443989229266e1f1c1c9868f0d8622f44508519033205141ce94a7264e0eec1ae9259155a0f640ff83b10cb1100e28091bb0f8e494476785891192246422e85d71142145428c843701de051441084028caf21ec1d78aaf0ee21d441d983b91696195c55849dbaa6642548ee49d78e721cc4aaf487b8ee221ec8548b4a90f71dc453481cd155e1d44398837310f649648ca8213048a2ac243dc87b1695273e9408623204521ee1d8925904262ac2428d5c514a10a5601880350a39073685482950ee22d2c5578771052a1d440e68a69048a0ec48ca4659856a428232bc245232a29a214ac2951686026a292c731205d0b9e2ec85d702960344a0d4295852a0b9c2ad8aaf0ee21494a5392052b8a2992292c1c3039a0a2439883bb24b252741ae83a907b20b2410a81dd1a0e0c6214ac1cd05ce09142ad8aaf0e621b0c3729337123624741dd925906ba21443fd81ff0bb2070c29283b10529149615a83a907b10b9e2ad8aaf0ea214945a6921105cd14963b89211294e2d121ced20f0a0248a43e3839d117a21ec450881b1106146428a8117086e4c7a1e1d1cf23b907363b881cd01360f0c5a18ab0878749b41dc8aaf0ee21dac3a88731184a49640ff83c3169230aa1e1c6ef2a9a1b4c160820d0e2a1c642298688862b1ce427486ed0a8240ec212808d01fe05fc01693a104b20c540f241cd8ee20f0c55883c30ab62abc3b882f30ea214943ba89db13ae48d45a589cf1232247446287fb227a1e6c32b86590bb2052c1aa886d14d2073486a49cfab8a29a2292c77118490f0e55787710ea21cc44e78aab23560f0ca53949d183e04a43619097123222ac29285cf17a92d3e298854a969b1dd4361865326fd273e55787710ea21ce4398835d0776529c1a381ff16922ab43b894a70ea22abc39c83bb0e620d741a381ff1692273c4e887750ab60bcc5a688c9120a17642eb913d0f36052c06886570cb2506a5a6c7350ff246ec8ee8bf32b962de25a4c6c32afe4ddc84b4aaf8ee21dac3b78c2d18621cc41dd91331852418482887e9155e) (ReplayFast.packedGroup 6 0x430c45082050ee21dac39880f50d321a5c37086e50c66144404d87f711461e7c22c8c1f038e134c0ed8bc9061a163a269d02b17f5076e21492770c9608cc34684dd08aa402c80184d30841071e1c981db0ed61dc481d8aab02ce1a0c559837d038d144639b8b390dca1a5c288858f061a1a5c2c781670dca05d49218ab321be2d4a186cbdb153a05d41868b288a2314445e442df844207660ec81ec81eb100c0e0872702e2017448c88c5204a228448d88d511ae08140e682f30ea218cc07a89e51372116454987f681eb1b1c383870501a653fc110861107fa00cc07a8803113213542ad82df0f3d18ce2b095910f3d14465058a9317f511663b8876b0e62011c4f289b9085249dc37991d723cd0b7e36387070e0a034ca7f82210a2218420e0c17108260734363805d0ea2246c46b861107fa53fc01984031232231481288d501ea1e5c3cc913d0fee158460f82df0382429c38280d309aa116444c89b910051446a43886d184d116626a88992486279440142df88062464462875100ba1e5c3fb8171204a08145f0845918690706102891b11ae073402e875102e2100c48c88c50f2e1fdc2a7841329fe079c81281730dca08140e081db97b60e7454e41c18dca1b8439b8731152611842e184df13ce278c55984bf098a151ca808425017653f20b9cbe1152630d20b8c413039a1b1c02e87511236235c30883f729fe00cc2018919118a409448990c30f6e08141798775062a1e5c04d85111656076c0e086970dc627b45f08a0b1802163c0b9817502e20b7a0e0c751039a100c48c88c500ba246c46b86c70eea18443cb85610a9e0c5404d83fd204a235447182050e6e1cc4318841503821c145d48be08383100c3ba805d1236238c31884150c66246446287510f2e153c0e688d72396307ca7f8913106a0bcc39b8731283a031c06980d1214e2f842a4882102520ebc0e04413839a1b1c02e87511236235c30883fd29fe246446288d511c603d4102840305e62e048448b7f0eea1b8c85891cb0f2e1c1c38282190ac2034ca0e420580ba073420980f5039a104ca6f840321122dfc18a809b040a244c90043158eea2832102c8a90806537c8448b7f0eea263c4c68205039a104c02e87510e6e1cc44038b730b7a480448c88c50f2e153c5e18547082a18c431b86e703fe2a341dc8314900f4254812420588261edca6f805d0806073417987510e6e1cc4900891b1232244c46b88e3118a430c83d94ff204a42245ba8b7316fe14043ba91cb24d628343cb8c1f03b6026c2a785c30a86105431886370d2e1b9c102858f109605d40b888068827537c02e81cd0ede2e1483d88d12186104c602953302d629e2209c76f08061d440e6805d29be2e144f0809b20f6235c485902517ca0ffc3b8876b184a3ff420986ed246a16f48f1903b2bf213a42a0868902fa01c405e4413a9be1dbc201805d039a2e1483d88d7121640945f2875113c2026c61286ed082530963b884432b662f0a209c4130e6a1ccca7881cd0ede537c5c283ff16ba29e40b48ff70b363ca2209c76f08061d440e6805d29be2e144f0809b20f6235c485902517ca0ffc3b886ab0d66104c6128c050b7a3fea612d4df0ede073402e8b8517834d7483d49e1a0f6235c485855b227a1c9c8d249db82d20df23c8c5010f22100a451c7f701361b1c99b891b1232235c45088c529fe44f43cf81e70e4e0d4490185188f23026c3fb91a714f1191623285ab09310b6e04c84a281eb309483d405d8806073432d80f505b601745c08651186a2ee43268cab114503d63a881cd08060b6c5e0805d01ea4224907845b2402244c861864481eb1984328865f05e62dfc4f289e117660ffc28086c723ba276c48d89192aa2235c44988a10f2252d49468aaf0a2a03d4066814922e92f0602e81cd05b6100c328876f17822dfc5fd8bb32be61fdc61495e117b52fd61d891d497831ba432688678da644aa322c58d02d6290a0b6c6bd0931017602e81cd05b6100c328865b0c9a1cc40b68867186a2ee46008c17175e246445586f30c8a49dc20a92c117c1219e326913482db19344338bf510ce100c0e6865b0c9a2ee497b8ab705b605b4451d27717c1219e0e684030ca2196ca6f8c3480bb1cdc59c8867039a100c328805d18220724537486788060734328805d17660b6c36388a310ce3042451c403039a196c328805d186a1b445d9846505b61d4450584f10b562f6c24c855309fe0fcc28a88a12b850176326873100ba568a433c7f7240a4cda02ec403039a196c02e8bb905b6105453a86c70ea22f048ad8919123a22ac3fd8867182e1fdc45185d897830e6459dd0a916b1228e20181cd0cb6072460b486794162f843bb91da80bb1934368936705b6073426584f110ce2e8c521805d21e5219e0e686c70806026c3fb938a85bb2e8c5c985552312480216dc4030ede2efc16d87f7039a196c61f865118721ba4326873124ee44d45f28b850eee228a16dc76f0806073432d8c3f0ca230e416d86e92a0d0b6e3b78403039a196c2748c3e82db05b420181cd0e6242a43bb855324022464462936f16762d620b6c403039a4274a9082f30d8e1edc27f87770aa61d4485092011656246c48c82dd05b6235c45088ab0a2a2cdcabb852707ee051c61388670fde05b45e050a1a04a19843bb95210f6e13fc5d78b2b1232))))) (q (q (q (ReplayFast.packedGroup 6 0xff43ba8651062a44f45ef95b512150ff602e873126b62f12171d45700b90b76a538bfe834f0ff432f8610833f01741dd81a701ea100c0e682f30ea2067c2ad8501114214541fe851922be480487591bb1226051446490c3231e4944068958901de045c40e888b09ae196c002419f880603d42ad850100ba1dbc0cf41a781ea1404201855b00ba07343b78919175e067ea2b91a7149503d616e819f0382069c54f805d0806073417987510e620ad45ce8b19132a266490089132186414c07a8c69171a104c54a42dd833e017439882b52b922e5a15ad4a700b9067e15a82e3033e069c20181cd0cb61b1c54f805d0ea21cc49c08413161d0ad6171819f034e100c0e6865b0d8e01743a887350e661cc415a9381082605d4279932916bd0ad617181a70806073432d8751056a425416e42b58e6201740cf84130e6a1ccc5c393290569104e2e79216861b05d492a872d0b150b8e171819f0e6a1ccc99442e383822d8454f8b13034e0734900891321860ad45ca845b21c9067e0d384030382073436387b7153e17fc3b781db033e2e545898a91048a1b941718b612402116c85d42e388c21b9432d86c72402246c46b88d50dbe195c99f419f8ea207342018a9f034e196c363805d033e4e048c88b0e833f1d440e68403034e076c32d86c700ba0c34900891b1232244c46b88e311aa2314861933f05ba0b8c38284cd15124d845b1942b033d0c363b781cd0806069c0e081db0cb61b1c36f85b52402246c48988d711aa430c99f83f305c61c1426590da85c71a5c37290e5151d0ad60e0887b00b9081690081e71236235ca7f41db80ba1cc49ad81c7877601720e0c731230201720d3c05d0e6246040d3852500b9069e3b7805d034e17345cc41a78ede2e8454f8b1d00ba100c3b8876b0e721cc40ba81a7152e0ec42e7854b172215541dd94a7293a3c8c58b80ff24fe3f8c5e880770d19069e347805c81eb480448e87fb12322314363877727021554591405d81ea017454c8a9f163e07343b78bbf14861b1c3a88bf480bb03d40e6876f177e1b1c02e8751080607045b38a43034e071c8ae891b11ae184448c88c511c61cc49b583b9073a2e8c92c8bb305ba07fc3ba942b0c6d069e07a8a430ede2efc0d381c7873207168548b1e834f03d40e6876f177e1b1c02e915d1236235ca7f81e7123a20c446a88e31772290c1ae81c5153253bc38383a9056a0c6413e810b1a0e026477281a7035206920e2c0f508061cc41dc839d24b256dc5d941c18ede03d45df87510382071448241c1840a246c07a81c11726100c3a8805d0eee1e5c2ab8799038e1dbc5df81cd11ae290c900891d10621dbc07a8bbf039a100c60f89a3133e0bcc61390a910da2c7c86a81690732068a0e0c1db0ba607343b780f5177e1b1c02e840305e61d4428f81c117661dd48e58797029e480448d88d70c220fec2b288b710de309a0e0c1c103b50b7e1cc9196840b1dbc07a8bbf0ea2467a0edc473039a1dbc07a8bbf0d8e017420187511746467c48d891911ae231430881db08ea0b745c995e1040a2e6a16ec77720d108168cf89132186439427982e3163d076e20181cd0ea21dbc07a8bbf233e246c44984730d8e076c23d8b9b0b7640fc16e41db8ede01740ed8473040a16ec7d5901f0e224032102c099080601740e687510ede03d45df919f1236235cae681e7056a291a0edc1cd0ede03d45df86c700ba100c3a88bb903b62e8c8cf84cd1236235c44988d52b9a1c2cabe81e7056a026452341db8ede03d45df8bb9039a1b1c02e92011236224c46a81db099e1c2c065957c83b707343b780f5177e1b1c02e875108062ee4900891b11ae18441fd89a3123223140ed86e3176607045c987770f32307c4cf81c7100221bc0e684030ede03d45df92011236235c48c88c500ba1d443bb8799183e071ca3941db81ea0734201876f177e1b1c46a805d0ea2235c30883fb2b9a238c3db89a3133e17fc17987070e0a034c11084750d420b7c4208003110e1ffc0e38b9329120704ab78bb2838f1ddc2ac8796838b1fe48cf41c181ea26944d085c31859067e3ba86e70c6105c6369925c81eb1dbc07a840302e2154c5f285610abe153c0e085d3039a081461f86c113ee27ec02e87510e6e1cc42e193710a8630e420a87750dc618c446f88e111c6233c478890b2ac2184c38387052396088c069952282e307042e980f50ede05c4602850122d227dc4fd8205187e017420181cd05e61d4453c816b23462e140e2819f121640949b78be50eea490c61c419f8d8217fc46b86110c260ff40cf41c58a021a5c371858f187222f492188c5204a2f920cfc8d502d6140438387050442034c26a8899112e2114401880d05be071408986a10a32117c45394e51066067a0e0c0f50ede05c43c88c0482e31dbc07a8a79080605c43fb809b040a1dbc07a805d039205cc5f287710ed62aac81f8683203657ec7b8417383924094486929282e317040e6876f040a03d402e84030ee21dac3a88b8520f60ffc4f088d70136242c2df902517ca3094afc86831ff103d60e69201039a1b1c102805d08060bcc3a8891b1232247446b88c50ff653fc308902500660ff40b880f513da05cc60b87f70f3e307c17340f588060704394872702e2104c0e686c700ba1d4448d88d70c220ff4a7f803312322314812891320a6) (ReplayFast.packedGroup 6 0x228e0678bb691371cf43a58349259a0ee444548999922144c69548979a26351c17d8ca4911708cc47348858c06181403980710d0d215630288550cb6193c61b48558c061814a898c2e8c231c0c69b439180124c4a093c6030d6e1a9430481270c220e441f1836306ba07f413f439190aa180c6158605186a1cf439a82bf110a0f2c1c8488590aa1adc308846716b2180c6158605186a1cf43a59265059230fc473834724b20d9c581845f072e19446a748558c0a180c34181270c220d9c30286030d061cf439a83e310971ebc22a917a8c23181439e86ad0d6a1d2c30186070e6a184434190cf06ce212c1dc83b316b221b43d7834b08aa1a1c0388855110a04dca3384c3286a1322442c6ad0d6a4c8ca0f84c890ab02f48e880210272507c81d8c0102ea336a425c6050c06184434183670e7a1d2c43683468f3b072453a46118726180c61589e913da181461a874b10960d441b3835d10aa0f141e8845f1aca2c0c3ba87550ca234440f58d35019e49bc9328b5914ea30fc16c86c722b61a8448d89190222235c46290f70c2210e43ce487b81fe5022425c6031856181461a873d0e6a0e463d6845f0ca2363a15dc16914e9049e3018c2b13de27ac3028c350e7a1adc3a587350386215409383c907aa0d241a3815310da1eb422f8651278235146ad82bb10f601c41068ab7109647441c883b116b121ee35686b721ea239a15dc3d50c0a30d43018c2b0ca234d411389e913da01e4216845111ce35c414480d30576051c651832f0ada4242436c73d0c06181439a868304661ebc309c4550d0d049e0e188550c0630ac35b874b0e6a119c5ac886d0c9a499461f86c70eb6049c18d81e70c26221448c924522b9049e9de8b032806049c64a486d83862154436845f0e7a1cd43d6486d8d6e119c5ac86031856181461a86a50e6a1e3c32886831a9e1f6c9228c3e90ab180c6158605186a1adc352836706ba1a0c22f8d650ca233ec1e983d704fd212e6408d5b051e34d2422c2f905f63dea41ac3b907c11dc63b880f4900f56544a6479fa4ea2ee23cdc45305b91e6653b8a690ca229ba3c8cb0714f204545df47838d561acc38a45c58b8a1faa3b8c09b17451dbe22890fc8ed702640d247279eda405c2ea900c8e171a8ca6846a195ba456a34bc2eb20951a3e36587530ca64dd48cf46858cfe1a0403d466189be130232fc04b0caf393477b81af1ed918de3a98b4c8c6b1dfc2c2447588d611d2319cde31e5e064475546318de21e0cac345dd888e114425f45c18076512a2bdc04b009e15322b5d0b90f65158636387691855156614b80908aaf148477c4527815a1b4ca1c4525809e52121c6c25b0719148e7e48ddd033a3a8222fc45f187913ce1dd868488bf117c8138bfc88bf30f4293890116aa29c40b7852508be230c8778523076213ca293c5251876155c5aa852711822474538923323fe2bfa2abc52711822474538839924e1149e61e852716aa0edc538816b08bf117c61e4527987a29c40b7845f0a4b0eec61e452394e2542457f82d9292d14460aa927e89e749b455a44d7a22e15aa269c3ad2155133e93091de88ff171497c447b835638f223ac6f70991117e2c5850328ae2f72173c4612b2503d660d82e7183203d451e927a88b31114215441585b21d7c82642e7983603d45f682e7154e17348d542e794ba42a459e839902d20dec877891f05cd104e10892b688070e540b7920c81eb42a459e80f5118229745f48b9e87fb17741be437b848a0dea1fbc2750c550b7630286030d1103d68548b3d01ea30645d282dc873b414410a42dd81ea306416e8c13123a42a459e915d2922302ca6d8aea81eb306c52e839d10ee42a459e9221215203d459e439daa122baa18ac6c322b50b9e8548b3d2b8a2e7a171c6c90eb6456a16ed4a71835070612581c0852b3b940d78e3883db08cc1a241db8eca045418141cd8d96477a0e0c6f921d9069e043802c82e71f04ab640f5876249b455340f18fee306c2a88be280bb001401d8039063d00161798751039a100c00280f50eee13fc2a981730f72017436392011656246c48c891311ae228445588c52186069c28a85190f361e5c1fb80f1028e194427f852324a210740b589f280bb05cc20180f5000a154c3bb875100ba1e5c481889b0382434202ec1cd08061944326817301ea00148f48295226a100c0e6865b00ba1dc43b79361186505ce0ed8173080603d4002805d0de21cc40f691f5123107b631a840301ea00142a9877700ba07343b781ed1136240c9b782dc83db001420180f50e6201748c0809b0eee15ec0e0c12905c505ce20180f5000a07343b7875105e6070404d817303da2fe20b9c0050382100c07a809b039a1dbc328831502e6294a171c05d0e620ad61dd949c852b1dbc8448b7c83db13fc3bb85530d8e2ebc48d8919123a235c45088ab118a1fec0d382950a4e409423f9520838f38cc77181af1e95001e11082b910aa2114401800703d9067e0229102800b01741dd873100ba100c07a80052a92026a002c05d294e0ad43b585d3033e071c171854b080603d42ad81cd05e61d441ce86c7175e246c48c891d11ae22843fd81a7052a0d742ec81c92152001432d866113622a6c59382e707623ed21cec05d0ede1cc49ad8bc6856b067c0e382e301ea100c0e6876f0e620ad492c839d03fe)) (q (ReplayFast.packedGroup 6 0x2f643ca8945928a44825eccbd91ac12a465bd8be31aba36145498a9b0c064f645ff93d5152235045ec84431ac12f661158b7b032e03246ae80470c06181c2088ba588e636da548cb7b1aba361454993d917fe4f540cb80c9005e1cf439a87b117c62a6c01e87490c0a175469f87950456306c60f8d5f008e4bec3ff880f103230942a88ba5276e31e4032807910f62f142a48a9117b1309635686b525e632e4025887b0985307e5c68d5c98372dec0cb8d5d1b0a2a4c064940718362e346af4c1b810200bc301860725f6203c5e180a097ff2dec064802f17c635746c28a930c06181c9db8411088601dc23992e3280e02040c680a1101e2ffc97d8d610baa357a5ffcbff045634ea60cc4f51109304e11f90d895ff0284a46808118f62bfc66b4c0b989a4f6c6284bff8456089469f93db1a152ff666c818b193d2fe666c818f1a992fb60a6813f19752fa602380451a392f8e0a6814b1a812f7610b88e7227d2f6e0689404978f337c0d48cc0978b1cf43a586050c120854153834895f735eca058d6695f3180c304922b03f92bc63028af115f6193c32d8af8978711cc2084bb7963a1cf43a5834e86270c4c9de4afb8c0a2bec5784b3d967a03d25d7c71327a52eb652589ac974b180c30384111ada11cc24a948d18b12e7e3018605173d2e8621994ca973f1c448bd4b9d9aee148465e4b9989fe146a5cbc6fd0d0d2e563018607171d2e469e0845f0c23363c3088d72971b180c22144f18d5a180c35286050d0613c438c4b7b96f6362a5c3c15324fd069e02580ff034d17962f28b7f81ca2df60b081d496f7357467e93b700e601dca118d8496c703740ea4b6181f24edc03b812096af1cf43a4804b009e15225aac049247d2d4e24785ba969b11449f84b3d8c0618149e34b3981ee507a595c02126312bfe0248afe964f181430384589647035c0ea41a78c12181c01b81a6963b08bc14d88e6962f0204065809e961f0ea49de488b853e474242ac74b0e6a09a418e92c8858f1ab43528855058e222c38a42c7858e1a9489788e911c308cc3cd42c7858e1cf435686b70e961a9439a836711d20ee41a482b107c23c0406d88e127a20752436c73d0e6a21b43d6464f8ca2193c22f48ef961e06a40d58c668e0f1c1c477831490971cf430186050e6a212c3d64b1380ba25e2587ccad036a31ba57fc0390c12181c04680f900592bae36186c718552b760ba8b56956b065c6264ab395562c1c566839914392aae555839b072a2d72555ca79072e28ba553c6ad0d6e0f441e282ac95232a446af4a89951233ba54dca9b088210fc6b54a9ba56a35ea549c6030c0e4eba548cd710c5e347a544cce70c5e33ea525ca4b1b1d29c630286070b9210aa52ecd0d0a263232529cc5518b6144c6224a4b9a4a18bc6b44a4786164c1a51ecd8f1aba183c68947c78ec21f1a44cc8991a6128360a69120824f499409348eb91d627b60cb818d191113c611e82dc824f13c44f6823f024e0d9c1ae879b1aca27dc35686a507a21c624f6c4f1024e27b44fdc6ad0d4a0f4438a49ed89e2049c4f68d6513ef1adc352909a93e71adc352828493db0d7427849e98d5a1a9438c47c78d8e1f1a4f2d3bb194926661848282932b32a463581af198d2436119821491d7454464548e1a21a23aa278d10d024e1cf43a584f1121a26541e488e0932b049c27889e5121b1cf43a58855079e0d1a475c73d0e9623861a4834702a61ab430186a50c0a1c6438a845301ca08cc99a86889137088c1138d0289e3243439a84f11136049c39a94af059e42a456683e10c062bdc3ad86c7143a0ee4470489ba95e2c1a278c90d024e1ab417990a909e20b3c4cc889b20b233aca8384e9132913c627883af024e0b3c1f044f1921a049c35682cf1332541c475812713da2a1c50a82f3024e226c82c8ceb0392488455490ef09e2247c0e68a8c91d71adc352890d024e0b3c14089e90ebe0e4c475860313e62d2c36389fb091e27da4fdc60316961b1c517875f05e6049c6c1889b20b233ac0e48b4109e227de58687c7163d27ce093860324e643bc48f89f314d207342708b7a93e740bc4f449ed87720b1c1f049e9824e0b3c4f2c6b7121a1a9413f490d824e1ab4352890d25924ef438a490d824e0b3c09386ad0d4a243438a49e187520f8a15ec227019e0af24dcc03b046a43fa4d8cd010c1e346a4ccc6ad0d4a1c52481c795212523c6191834691d723ac32686a5024e1ab438a48eb859e049a454c73d0e961814304834911d64b32453c6b70d4a0a0442ac2c10596239a093c735024e229c326912d10a9229e6c788f105e622a4453873d0e96180c302868311364ef4481834711ca266482c8c9493331814301868307921cf439a87af05e64ef482c8ceb133215bca18926516ba29e43c8816919112666932899594f2072460e4903915221b2478c8f1120622a4486c74b11361cd41d48d070639240e4539265160d23c639a912d1e31237e17d931c919f00cc1119120914f237c45488cf1136193445381270d861cf43a586030c0a1cd43d7886d08aa0d1c4728687077208e43ad874b0e6a351c6898d07195e329417d8a1d159a23865fa8a8291bf180c53488cf114e22a409386c30e7a1d2c4368bad068e23943ae83b916962fd455848cf914e22de39a912c914f229c09348a9824e0d9c453c8551e31) (q (ReplayFast.packedGroup 6 0xfcc35a86a5093203546b680c718f90276029800f017e1ad43a4809d25ae49942dd8b510b710276454805500a6003c01b80bf0e7a1ab435a87490e961d0c3028735013a012404280510212499405e842b0b6a0754848859702c204cc8b884be885700041f9873d0d5a1ad435286050c0e19142f685e3030655c425f842b00f20e849f5405580a61d2c39a8055279e49e4007805300aa4f3c39e874b04d607dc04e8bc506950156029800f00aa0144103c3d7013b4fbc63a80c71a5d01569ed8053001e02fc35b802107a60f5c4834053872202fc029805519e2031c0698c6f19d2222c5db4055801e014c1c894bf19e9014e007839100a601444778cc680a7014c1c8800f00424fa467a40538722003c3a4874b19e2031c0698c6f19d20214028826b021201541c88ce5163a339c0eb8053017e0bcc42092ac80ab4c1c4544051806e18243038b54801f31940658a9315362db49e18b27001e34b465a80cb1a6214841c88ce9017e2194065800107e6226451b809d2855003e4548c6501820e440078b1d07ae31ba007c8a916da266454d93c3164e0e44028805500a600045bd83d719e6339c5448cef07ce148420f882b111a003c1034b7b91520e441eb8cac94bb00043018a5d0a261fdc6518c870c1e2f5a5b6cc65019603341c88cf1109234ba54dca93017e2df454d4b618d5a1a94342871495370e4467e4a9398ca0e445498a9b0be217ac67a4a9b819a35ca549c73d0e922a4c2e18546952731941c88a9315362db45bd8b61195a17bc65e4b7b99e617bc6bb4b6d80020fcc35a86a5094217bc67e4b618ba6032c060839100a2015400086030c0a2ad46378ce919de266458e83e70a422a2420f8b6d17aa221c1ff88af0ac92ad62f78d8495373194066839119e235b42f18d6e9527319406080cd164e31e425d8d6e928b0564a11484987ae22a21c8c0c90722030c62193e30962317a1c8c39101a202fc4a28bdb04de01240428b1d1a96347c4248a9319a626d40d68d54952709ac685923727fe3262424c0d1128a0e441358d0b17b62c7468f81d7010a2a4a420c84910812a4e4208053017e21224a2c0c319062514a5f84b11b01251604284b1128926d614f80bc928b0e4405f894519b526662298b9e928b06b405e829f1ab113561f3841a8723033c69b41718c06182410b822103fa343a050c80d10320e44050411d819e073a02bc43121a9003608e8819289900066ae92131aba180c303946916f6181430489450002085c26a80571af600341148225043e34c4690826b153605c410a40579aba36143018607171e015a43dcd1504d644fa02bc00110f6087c26a89451aba36145498b7b1332347c2ea805693332dec26a800110f608944a282170452266454d833113692a6e9e28269156a32324ccc6b70d4a340c4cc8d64936b1814304821506562dec0b88d09036232c20b8c269280205c4535405780ae345465981a9199a06bc0d88c731522346202bc05700a60cc46478c4f227e35941798197153521ee26a800100ae014c4a28d5d1b0a2a4c5bd93d9194621ec6b282f30612353c0cc89b518c62a6e973944c95230364445487b96f644fc19583311ab606c466044d5800225145bd93db02b644fc9718331178e4f6c89f8331044a32c40d48cca801b35ec1128d0c800325145bd8001001a056c9718cd70352341c65d400d8002307c6b0800d16f635746c28a931ad603446bd86030c0e4ff464d803125f620f4208849509aa316a006cd5d1b0a2a4c5bd81c3276100066ae8d8515262dec5488b7b000225146ae8d8515262a6c60f8aff029a180c303887b00621ffc02d880d1032223c2088d5d1b0a2a4c60f8b7b0baa357c239849518b2065c0508009001a4c4c2a8841a90f72dec00085d5128a35746c28a931536307c57f814d06a2180c30393d5171e056c2088bff16c2316423987ff101a2e32000cd5d0c06181c5e18d851aba2a4c54d8945183e000226acb7b032e073a000caff16f605341a88d5d152600f43018607276e10440328077092a4f8c5b087ff00b6203444e84d51abe31645c68bff19a6065c050948d000231e4290887b19712e360c6945896c300c4019802f1816311257fcbe9066232da548c0bf17b64f8c0429462936b35745ca8d84928b35746c286030c0e2a444a289b5171e318a4dacd5d1b0a2a444a2873d0e6a1ec45bd8be315262a6c30186070822110c239849518ae316c62c8c51008e1e542ea80d1136a341c62280312a4526d662b804718b61cf43a48549188e14844da856895231cf435b874b0d4a18143048a91045208ac112821f1a52341468b826910aa341c83e4a919a8a089c1118d351a22215468388a8928b2a445bd8be31aba36145498a9b128a2bfc5bd80c9005e357430184432906359a57fcb7b1aba065c0c68ca316c2337a4a2cb7b1aba251457f8197031a324c5b08cce95ff35746c28a93128a2a445bd80c9005e2f8c54d8b8d290634f24a2ca9116f60324017873d0e6a1ec45f18d5d1b0a2a4c54d86030c0e2f644a28c9b276e1044221807708e6358497192fb19ae203c0c68afe928b2dec064802f1aba180c4a2818d08862a4c3018607276e104403b847317fe548c0238cb71a0e325a5ffcc9925c6334a4a2c795128a2dea5ecca9116f60324017873d0e6a1ec45f18d5d1b0a2a4c54d8197171a) (ReplayFast.packedGroup 6 0x25ca4b6c76712d925ce4e5806100be012402581d510e225440e4891492db0184027804b00ca1cc439b8aa292d71a8c35484c292d31cc439b854892cb012402589639c9e419c77c47b1a26a1f3c27086d108c21bb430386050002519c1f984c324ce4e6c1608cd086730ce43a7427784c609dc4af41d783ae1ec24afc4bd096e1afa4aec19315e50c7e002831e92b70554a0a92e092af12f4a5849558ce23bf24a9c195162d253600a945283df539400581ee883700bc40187f5101e221ca46841b08e60f9420549439e62174249fc0ad04e650e22aec0470aba154452b4939810e165c0c0484381fe210a49ac07300e21a2a498c01503a20b52496c34524c60d2232cc15d0cb1249600a95d102e51ed604687b492030a3c1468f8e912b38bc714828b1c75223626691872186231cac648759d3e065c6ed4821804a54ea403c6df04a202a41404755829203442ea8199211d1476043952b25ad02ee12b80bb012d145e28e87210a2d1a6e43b90ef1182247c2c786930f99105636e827d0506061e0ef81fc80db005403d8185047a1eb2035c015009631fa02ec75d237a544200ac05d002901a635186b30509019e6f88e8105263a1a02ace511fda0a4c7cb40378f0a015200cc6bd0939005601b8019002a588c4fc89eb21522604a4881872c46257c8548981006e00544fc891320a657ba01ec6c32bd100ee37b83bb29e900de01b935112f100de3c389788033005400c80370742019c01b803b007a01aca5389d913021b345bd86292b5626844f1864d294e27c43ba80690dce00544fc875f072601b441087ca80db00544fc83af078e49cc43988c5229a27c489e89c680d7529c0348067006e2604122801513f21b1c1c983b1082901a60c394a712bd00de01b803b11e5019ea538978802b0eb400a878707761fa435186b327e900e63c3934e802b019c17a89f1002a271c034803900da26842c2855b100e3ac2033c2f513e2005444689d900ce01ac0368305268e1a3427d89eb131a196c57c40158d36005482f89a0802b1d5443a85ad137a1a6ca849285100e005243ac69b0ece4d623aad05f0d351bae002934a8d371a6c035806900ce01b444689dd0dba49ec1d6873127ea0eec94a469b911a061c034806700d601b434d895d124a1bac346875509a6254a3aac1870dd6256c4af8a7f12ae255432d86c1007200f4a92889507fe064475346eb830e257c53f89570eaa2e744a986eb12a91a6e34d8943007200f44cd950912e60454269957913151a6e34d890109a621d44d049018d3624c243ac92d0d3617fc48086dd2a120eb44b293f5132e260c4c994eb12fe0b641ca816b04861b9422d8874925b1a6ca5389a08d371a6c5c6894d111a00e401b803d00d601b434689eb0cb624b45cf8ea71bc2201c0ce83ab1fa124b601c93470b62201c75a469baa121d54446869b07fe24b43758a7f12d624e2496d19100d601b434683ff00d200e401e8581125a196c49f8bc3135d24b61ff913a8d372234034806b00da1a6c34691910b0224b44b6896312d216c4a8d492d80d601b4446869b0d1a00e449689af126a261432d81150b623ad2496c06d00d21604035888d0d361a342a9892d0db600f401b85b109421ac48d98731269d24b601c898916aa196c757469b94fe2e749b1892d12c6261c4c289010f721ddc34d897c92d7264c0348039007a01b453f936312d616044d381151787154c7524993934229fc4c94bb78d9e1c625cfc98d07fe2682508c6ed09d216fc5084b9d8b62454a5c6c2cf17192d565aa8982972b06447874b8f8ece1f6a5c6c3ad2a8d2e2608a8b3680331b4c00c4b7b8d9a00ec01e95fc96db0d9c3d94b55925a04544b14971800a0db43d6493f92e2045449f47d98d9e1f625a8c3ff1fe52c9e2898ff492db25b432d89709627010c8db4af9806e00f46f68ffd08ee404255ad0df05d241e494e4a898d861f32186d0e50d3e0c324cec6cb237d22660da8ed689233bfc70c8ecc830f12448328898802f26742c540159302253401c8017002a161c0b781871cd122664a68a891342092c4bc8115007200dc01d803d057e3aa414086d90dbe22644ec4a89a202124244cc3ff13191246936849105e60d745444491a15249b44c0897905b222644f889a1075a27e48a382bf092227aa54dcda31cde063472f4a9382963a3a248c0370076092c993828113c61b643ba849113b12a264bc82e1162529763ba865322790f0e1e1902494a30b643b286cb23d9228e3c6800505c205ca44cc2bf2a8d22363b695fe80bb0b841ae805c9117444ca46484187ce016c44792e5083520ae11984490c7e1a1a3d8d33125a6509a32cd2a9000a510a2e2c22f079e0d12215c2271145081e5288a2e813b529c514405587761712029c5bb0cb216d2007c05300aa2ad4029800f017e2df2007c207013a0154029800f0e7a1d2c39a93c3164e10ac6bb8d63173a20ac135899906361ec46c193cf14ba2e22415c0530856027405f86a50d6e09fc3a5873510ca0c7457c442b80aa4f0c59382070002014c007826f1a6635dc6b180c5173a31f406a84730856144c64f8159075245da215d42b0001081e932800f16a6015204ec05300aa2ad405f8ae680ab014c00780bf00aa10ac04e820700020fcc3a486b70e961a9402880d502122b9c1e683d30c8a0e2c0c1442b8002)))) (q (q (ReplayFast.packedGroup 6 0x34663df87c10ba12fd621b83e717e9345e35286b50939345607b93189a23416400283389a1f3e2c10d8f989a1b0be417e8f769a171afc2cf9538919f052c4674d0982ae1492681c22b2b3133ee111947691ef2a6c0cd88f699df1e242a44ceb832606546ce4a9b9b822a6a673cebf1dfe06bc7064ce599ca06e40d681b71bf9339624881ab035237fa19cc52b0671337e0c6818b1b59226666f88990352381a66fcf071132388266dc21b044e3b6a66cd00d1bd211dc7fb4cd78446089c7ba4b95972a373a669c44b09f533462e392f8999f05d486190532acd33368cc85ad2959332e3b2928a9983057c072894c9977092c65cc6030db21afa3b7c0490edd002e005809e996b05240a6814f1cd932ce35a86ad0985187e01080bc88c700c49f0440d83ba0a74026844f0c3e4b3c231840c99634cb49c14caf82c215f244cc1ab113132ae1dd83e099533dfc7db82fb1d41326e0948915035206bc708464b895212bc3254c998baa3aaa64bc0d900f532562e88c938dee53d2648cf4b1f7e17547de4c8f81ae03641f04c8d88c2322637984c2990f012c026834499070134119807a99033ae40c58f6e98ff045463ec1c924a605acaad88c298f707240b493cb13b50c0616c850102de489c1804c79a32616ca63ac19d033639d2639c4eb09ca01ea3b0c7610eca2bda638d30d201d31be6eb8e9b032e3d3a635c3ff117e22f444988a1251a06744c44c67808603b48db4c639e1e3cbc3818f3c91b31d8c16c86c920f60ffc46888d920a61a7c1bb44c790ba131a62dc42f21ed31667838ec7035e384a62bc07900ea15f262ac2a5094e1afa623c3b1150523e616c88f88b131a4c390858898873de47d882fb1d2930f675b92a9202d30ee0e981d118761a142bb85f10e3930ee0e981d114ae1a1427b9392986f089c8904c3387e60002617c2e106c20c7a45cc7f7117130b62808c298fee469a603c1150a32301c44f47b98f725462613c0772445309611c823f063d18963128b4a983f08ec11b827c91bf03bc46f4c1b81da2bca241d4390905302e28385c90a852ffe35486b1090e50e4a304bf5a8b611dc9854be38c061da43a74bdb85c20c6a180c89f10be1d9408a8301269a14625ecc10b06a20c725ebc6cf0e252f5611695809687114c27d470d8f161bccac390bd085249dc10882330a861d144fa846d23f6132422980db011e01ec048870d1c361b5ca3c4543a4ee42f4119821108521e2c37995871686150ca40813702ae27643b784c8979b23049284bc78f7257c25e2c02f006600d40188e7f1b3e125473e4ae38ebe2b8a5e1c08702fd2e8633b82a092631b342e184e92272453433c893126ca0b525cfc77f2ad52e763d483e295c700cc018839715c52e362d6936c96f700cc01a87630c292d8617c931c802b00545b0476f802a1dba342c0150d09149600a85248d2f005434b4b55802a410a5a1c01516851c7600a871c96670054b044b17802a492a175c01505d51fc600a87f0939300544e44911802a2442277c01509dd2be600a911a95d3005488542e5802a0b9255ac015296d061600a8184902700544094aaf802a50ea551c015272929fe00a905c94af00549c849f9802a4e1a4fac01522dd0b1600a82c49243005449049f1802a45aa4f5c01522c9279e00a915693c7005489442f1802a0bc24eec01518e10b5600a82d493b3005485f49cb802a42da231c01508c5271e00a90ae9213005448449bf802a41b2016c015005901ee00a807a86df00541b749bd8f861f040c149bb876605fa420c42f108126d61418251049e05fa378c6f90de208521ced26d073926bea0687da934f005422890f0934345fc0dd81b31db1028e03f80c1101e028a4cdc6b32a0d265e3bf96128e131b143844979800a25e202bc04700ad07be11081ee814303240504993808e2e820cfc033033d0abe36982ae931f1d745fa496b8d7625aa12ac7c304a926360a981d49317054ca1149898ec22aba180c76506012576077895c89ab10bc26a40bb88da02ea4c3c0d9136926161df8ab4856b1e1c15a45098a122ba223ac5cd08e907061de81c09307001490e4981800a52ba18dc00506350c860028320863b001418e4773800a1dca4bfc0431df125f600292ea860f1ccc39a87370e620c1a0adc15b02ba1eca4bcc2e127910e26049838890fb1dd443e49738eba2cca4b5c6ab23b125869db907486030b6418049238eca4a62476c75f26711bfe3dc86fe847b005422a823d22211ff6a0a93a688330014a10405781a2015a20bcf6f1fd606cc727437ba08a23b2148c3991799080e37684e10da211943e085af207e570424c83f300024cac2619035088656fc137897484030d3c1a381032a0504b60b4837a82573bdc0da8e4c816706ac70240b183523bda01fc03f207e25ca01fc9790d620124027896b007e263c24c86ed0de602c44e580490166018402f804d003a006c02581d5122a23940bf40b383922542058c9bb13ce27bc4e5806100c601944fa90310b06194c2aa9014807f25e437989e70dda27bc37d89611246272c2668291207e26ec027804d007e01240258eef1f263ffc722812b025a080c1008417083202cc058429192f21bb44f786c51396133437989e70df625843708049009e01344df87b908b63e4c7ff8e450c5e0a443fe870492f3012402784c308d6) (ReplayFast.packedGroup 6 0x3a3c6d94ff19f2e060a7f6c04b0a561a5a7f1c74d06913f463de865889931abc35c84c89f7b1da433e87ac9f6f3ce47b681ab1c993e5675c8f951f893ed667f8cc5035e32127d8ca631a753e7635a86ad09893e5e3e1924c9c8b54f498286a71c8936ce6ae8e791e963d9c6d98f630062089c069843121253e5617d8f849f273bdc7f481b71e7135de0668d769f1f1184a544f87a01e4bfc7d64f7fa7ee035423091ea9e9b1a8c35582ac9bb33d346ec8e73031e398a6eccf4d033237627a6ce991e9a062c78d4f7b9e6e3acc0c58f6a9bcf379c79b818d1ed53a465e183a49c2305147484df5806245626cacdf51b2a064470849078046078c4834e559caa3daa7bccf431edd3dde06d91d09e873cec0d48ef89e633db46f4818d1e713c8e1b683e29cb7396c7a24b3f8e720d2a576cb3f072a2bb277fc0c701a638c2776cc5501213af606580cd1f4921d643a8f529bfb3bb472b4cdfa29e337c75e8e689ab33f0c7c18eb71f2a051c6fe40178a02005a69fcd3f1ab136b60cd81991b593bf621d84351fe13bc60a2814b1d253bbe79c8eb7032237a214ac2951ea534ee69d8f709ddb378c0cb8e869b9b3b840d88f9e9abf00048908dcd085e357a76ec0c30192366276dc735219e1eb276ac597243507b682881ed1bf53b460cb8dce9d9b0bbc0164e5f810e0e0c0bf4d419a8235b40e38e5f19ae424c0d5842f1c853b2e3818e509d57062c0cc8f209c5f3aac7d74c9b8b6a38024f8ce5718c638bc0c58c9a932b1cd43a5874913e123be47789949a7f033c69f4ec580924cac04289c69d8706440c98dda9d8341446fd4ebf8dbe0a0a75ec1971b793ad609f814b1dc53abe77d8ee10e063bc2755cf890c5e3e8a6a5c7031fd933966728d4a9d4f0d9c1dd8dfa9d4b0eec1ef412b82563ce26e2cf6d1fb6063c79c4d6f9ade37147a64ea181be01b274ece5718c606a46aa89150e063bea74ac18f03163a726f1cdcf1bda1c0c6f14dfba4da37ea747ce8f1e4e06c47644e8f835a47922c1c06500c2160a743ce871d11156625b85589d0f3aec3818eaa9d030f44425430b800a0c2c3d64e01a01a37c67d58703203d25664ac8df1035606a47004e7f9ada36766ce8e5e9cfb57747b64e6f88a213ea66dc33b0352336c72c8db11a363bb2736c2f50b75397e70a81af1d9136760d581a91c1102c60588f6c99373a243818eba922b367478740b181623ce2378cf671d56062c79740b38de2326c059891499d733ac7b64e2f98c6395c0c58eaa92030ec479346758cea01ea44ac901112a38bc7ce4e5b9d12062c7874e57a0d63d1272acf3703523bd2729c74d0695387e76a81bb1c3d391624d931708c211344b083e9097d006635580189c4f484c71e4d6f9ade37540c68f1a9adf063c71349ed93da35ba71ec6a50d6a1262250c6a50d6a1282717c2931f0d38b6170831c9c5311343228182938f1d2c3a489c69bb3064c78242e585ca0c7255ecabd099a2b126a0c0431a81369e03c8da69b67011c0218ed09b5701cc03785809b4f01d42c046f199363b12138c1dd0de1097e138825e99d7438c731818d1b4d2a6e0c881d691ef23dc54d8ceb1b66396a4f6cdab1bb2065c74e48eb91d6312c4f68c4503163122713c19b1b7137166e281951e09387650c8a5f072e289270dcc5319e9240648088949c334ed4659457f829615fa70bc02303f933268dc92ef1991022e04580ac9c1f098413986be9c1b1a9435b82829c1752a40564e078d5248b26e4c6a322f10e966e483a51ce53726a9b819b0332369a1d2c3a51b8935be7a88e77033a3722531c6fd14c535766ae8d6e94c7298c9d44e0384c648626ffc1c90f2537f617d819e9bc31b7c24f4ddd81d2511213cc2792915370e35495849b4b1d7c18a4d9f808e01140208e269b07008c6fe4c21a36a11546ee433b806200d40178da4864f0cec9778de085630c9c3a786b70561239e61088e69a83011c6a04d6f9b06394c0a08e6c99cf276425f4c21819e35ba473cd6f01a6032c6e1465d806200cc0178d9e888f111c8c542b18562239a32ac65d0cc61954610449199ce12426fec027031105b6355816c9bf71e1c49649c78212271a6f8ce0f035e3b026eec68b0d0608e4ad74dcd806a03446ee4d5b80863732672c0cf1ab512462488ce51c1606ec75e4d4b9a96356a6f7c1a903623c926aec1451ab9352e0698d4a9bc318243a74ddd886e44826a7c2f91a9d373602380451db93706026822f00f536fe7188f0f036a3b826d1cf451c6206bc7704d9d9e8a06a477049a1934238fc7ad81af1dd5364e01893d6952732d45494d919d8606c479147938f2603d26c1c147028a04f47654d77903a2044a354c978092325a673cce519ce06cc0d88dfa9ae31fa42e8443f887e404421a9000887f10fc21890089adf35bc06480d11b9935be6df80cd1e8535666ac8e17018236fa6b6cf0b1c4606d476c49718f0225c26aec14b027e39526add2bd257638b23c9c6530f2500360a2800c9ab303240618d928e0f1b0c3a987069aab3cbc7b381a91de1353e0a3931b06b5352e0628e1c9a8b122ca194d418082380a69fc0c50196364269ec0ed025d34ee77d81af1ca134d60d78e569a6306bc6d7407d80fa4eca697c28b051e37ba696c6d1241534ae0ab85829a4314844d64d1f8e8e1cec1a44d1d82c2517268dc4372245)) (q (ReplayFast.packedGroup 6 0x1144073858502ae37040258537078e0f44036828b8e720d1a058c0b1012e0f1c1ea8f7909621242058c3391fe9025e04b92650162025c145946d1b1510fe30186050dfa298c78c428b816240ec2da405180a223ba051d16105160a3c71540978162025c051816129ae10fc3bf87a305ea16ec2da850708ca3e5c5be80e92a821b7c40392dd160110fe051809702c2535c17a843e89c73a8c6ef81911e4d13265ca8e88887f02c4051809702c2535c27d84c90a620fde1e4838387060fdc0db81b91c110fde70a81bb1d910e0e71f8eeb036a3c9a04bc3830146025ca6b816307c21bf422a80750d16302c90d4385885232321c1c0b1067340ec1d685b4854b065c6e941739da23a2205bc5a908e2272204bc0971cda02c204bc0a30f461ea43bf845501621bf405b8173091a025c3438383193626f407480930c7618e419c82a4870702c427181730aea025c3b78382812f02c43bf80a30f4605cc24687a9012e326c4de80e9012612ac1c2833986720f821c2c233054b1dfc729854c812f02c40b984890dfa028c11c80710efe1e8c1fb8481091a115496f87a90f1e40ec2da87bd012e0e146ae833b0549025e29a8531165a10fca618096887f50b40478b2c866f226462c42a59a7e3de44ac852d1a8105ce05187a30aea1dfc22a82a502e602c427180b701461bf422a82a50d0e02c43bf87a307ee1ea43c78f79122a14b46d9903b0b6a1ef419b9080854b1dfc05187a304720a9440380e8854b0a94298852b087e02c2152c0a301621dfc3d183f7054a16bc2978e7e8b5f021c074452f9d8a3dfc88342a581620a9473f8c9b12c50a96058877f01461e8c1fb80b70a5e239c11982390f5215d46aa8f790a5a0a9473c8f4b1b963c2c7a08a9b1e7d14be04680e887ef3ff47e89106866f0cdc85e42a59ef208e45e28233042e01c422a8e8f07ee124ca348025017a0a94185895e87ef356c48a8d5d19b63cac3eb8f2882e703a40438172802f05d400b40b781461e8c05b86d7016212541fb44fb941216d2173d4cf0a5a0b9a271c5310a5610fe17a8052870736746b6417381d202346ee40e9937a4bd40c0817f070605ca05bc6d7014619f43d1857508aa02c423080b7091210fc31540b7814619f405880b720760bd42da40b78f4615d43bf8455193626f459992f500be03a405b817f03020e0c492443f8ede138c03d804b1f6a258c2578e02816b14c405a430b99c606a466240b59ffe1faa051c0b1016a1bf422880a3288213ec2c2815702c651d4185843f0a5216bc90d89a08a5351b44b1443f8dfa02d422880b1014651d4a20858502c6055c18584fb091249dc81d85b5236a3ec46b68dff1f090c2e22884fb091a12cc1c289bd06150e16259848d207616d43de830b9dda0f8215bc19118c502d67c380b10a5e14a4051944116fa3a742cb946d0faa3fc2051c575070a46340588e6d20360e14051900b1bc5028e1c2888f132e02c426480a3193636fa051cebd070a223c4cb843f0efe0c2c7438eaf027a010c26484730062147c42e8b23202240240518803056e02d4aea4b239d7a02c43bf830b1d0e04f401887030452400497d880f28d6326c63149978efe153439b83d30f59223e2968f8690bb3b2c72344c98aea2c8a1c2c3850a6213247b74841808e1ffc02d885d111e395a3ebc0471081132637e80b10fae0e1429a85310efe37bc73780db0992265c8be85ba9bdf1bf42b980b10fae4b7c1c285350a621dfc185851f08e612248038def20423eb477e8229019e011c19d87f50ffe221c42e8ffb1caf0f9c97e841e9bdf14ac0a28ef1194e1e9c97047d7a0360e166f7877f0162395c3eb8c9b12c626f424684b3285a12b41c2854d0e6e573a3ebc77f0b6616ec2e487c10a0e1d9c3eb854d25ea3e5c25591049caf37bc0588c9b1f0d37be6f78e571adb3de42588d6c9bdf02c42b986fd1d3a3d0c0d481af1c2a036c25884b309f637bc66e848d1dd93d0e76481ab1e8612c4704430b86164aa264dc77f0b2e14a4a3687671fe12cb6295853507e23fb2058cd8501610a1e2968d6881632cb464d80b108aa0a1a058d01d19362cb4a6b816307c202c481f921a816314c4058500b81ba2df27c2cefb1ca206d479e4d3d9f0a0bec75c4c9b9c022cb4228858502c2058c1f08157207e486c7bc84b10165205e40b8823904634f2596cc9b205614c429a900b0f520f84596857503aa035c260502b9936402c3d483e10aea075406b90259fd23bdc0dd8e4c9d3b3a7480dc5311f0d326e81f8c9aa0172cb47004c9b87920bd4596877f19361e8c6c38339243602c2801c2eb06913ffe3c287bf067128ee51d809b01e908063a68200911710c44454edb8e7a3b6a549c145152522660b3889899f7051c67d40a1832e02822e2c3630b893e7609e93209cbf041472f4e199c323e7269ec13d1a792ffe0ac8b62973f1ae45ff42718ade2e7a116c22d04e1142623485088837030420d48fb849623ea003c033000d2446018952e877f0efc4884ffd82ba420a445c0cd11151a863af86a08d1f1b8c3474b2d9b0a2cb47fac53120392cb681f877f0aea463459684b1095a15342858ff4965b15d48c6903f0efe02cc59681830f4e3fe61c083e0965b02cc0c18ff1070214a45964ff5a53e39527f9cf411dbe06bc7154b2d965a3daa6a5cd4b1fc1265e19489969b67) (q (ReplayFast.packedGroup 6 0x27ee6e4950693df1e0435049cd8f022cfc3d749c9889e320a23dc9c9035a11ea4e4cf250366384a388c0e70e222d0a08bc149022d26967858e2303723d6a4cbcee71b2125867f581b11df1256669a8df683f336140fc48419b8e34c46cb41f9a03a1744420895903f21f049958d6f14c1256642081f901660cbc6ec8a60908325640fc90a9137a2104530495983f2256228bc5171c3e3d5a4acd0a90cae03fc1978e9114c124fe70e8aed1c3a0e641cd8ac4924b0ee41ef49238f661ebc3b4935483e70d740f98bda91db1e04a5148e78aa2292244cc8991481233611592fa9133155451b45a5a02e3bdc290900486334b5423341f9a03a07e42e84187859e1b4c4798283183e061a0fcc727063207e423585a70b4a12bc25889dd0dbe309ca0a80b286334db418c8726911f3f6c192cf6d033637a218cd0a906320c947ed838f10c73db40cc8eb6864b0c64192901d096214444d043258f8240742ce8fdb06ba0c941038a79072e287242ec73129310c669b6831890834cac0468bbb07490c6618c83dc900f2aac5668399160d0c6618c87268faf1bec65d47d59592286c539839714510c663e083190dbe40741f184af0712039c16484dd01fe03e40b294468f93038496b431983f211ac61387c1203a0f8c7ed84af01ce24fc96792e3074a0c64854836a8f2701cc9ab475b8f0224b2350c00525e119263ae875b0ebe2b520fcc8cd03f1139e1ae897883f31c9c27081f92b3e12c47db436b955628720fcc1f909da4b5c27386ed0f82550436982cf136a23cc04980f903ee0b941b5944683f3139c27692d727561b4c16789b511e61a8407f84a90c9207e43c994468c931b4c16784ed25ae26d401386ed11e64eac1d284e703fa0c8c03a82390c92295c078879920291e9e1b2836300f51e4e1b281648edf284c9d68a8481e303c45c985550aa22ef238bc46b0b4d1b5e126802c8d471f0486446a18f8211acacf86ed0b42041c88246878da6430233ec6a90d621c6233bc7150f92320a297c6ed09c214bc3e746559d7237ac0cb8f6e89eb3cec6f581911d7101b605584f500d915d62ba8e751b8e064478346258dda2eda2d7c2290442086c7b945899a5e3a0c1468df28aeb15d4732818d1b5115d60cb818b1b7515ce21d8b148a9b1ab435284f10e2514de77a958f1e6d14b622a84510e2d145e28b81b1035e38ea28bcee90366381221dc45508a21c6a1cfc001087610bc6b34171876223b205ac20d068901b6368839e802b0bd4036877f016a1cd40b887ad058e1ab435a874b0d4a15d42b9852d0a6e1c64886834b002a14c460c85168a5b02d42da8d8482e31ea44fd406d80da02d435690c5024e02d2036c0b500da0ea474085b5255234cc64f81711b02000401a85310a5a003c65e8cb71ac604f462d452fa966130a0f6c049009e130205ac0b50a5e07b42ba85730a6f0f441e38c8705a914be03685730aea07b44f789ea8a2f141c91744a38f9a16243e5439f89461c62161c86f19f507b616180b58efe02d41b383bb225a4dec39c8c08816b1dfc3d187a9016a0eec0f642e78dda541a161c3a1075214bc173857507260b0c29b854d073e26948b18684873f153c1cf85168a9b1b4c2a6439f8c9a19dc2d786550c4a0e7c56887c715ed0e7e08a839e8cab1b4c474918d2295189654687c7156116be5bb87c71819145e5868acd039a045448c88a10a2e0fcc1ff86248a6f1f3c173439f85b20e7a161c6d30aea1dfc2b98a4312a228bc50e8537146a16bc38d912f09ea463450a836f00f60b0c7de90e90d8e29a22d7c6d30cee1a1427a80ab2a0e128c3598561a82e0a0229bc5370a9b1bb438a45378c9a19dc299c7c714d114be1d482f516ba29e460e82e70726153c583879105b230f42da85bb2bb22aec1cfc24518f50b9e17382f50b7601b41c9854f187e2ee45c08a750eba1b2c8ad891912262284861903f180255742808b590a320e7c3cf42e7874201b453a877f16b205a41d48a7517720bd461f83930f3e2c0c17381c3099f0b640d0882d1066414c48f84ce86731a548ef42e785b20bd461f83930a9e0ce417383e106a21e9c49186a110c61b1c4528c2b0a2e0fccabd42e785ea30fc1e282e70ac21eb219cc2d905ea30fc60b87a907c20b9c34a8c7a85cf0ebc8ef891320a64882161c3af22910a1e5ac83b1156d075e6288c49188a31340eb8c4e812f292c4e6406d812e01b413486030c0a1bf41e883d510963c6432a82c3000200d430186050dfa147c6898d4719fa3c646b9822502960e443c984cd10820a1c6c542c38dfa212c228858502ae22a2152c2a51d2501b61d6806c81d31094016406d812e0f1c1ea806d0b763db47f480e90a6206c477b40e98b764072036c09707aa01b417380e90b6a3db46c3932b1c8a0ce498b849b0a6211344b08ef7216a06a479c40e987a20f1c64784610f82172481d94c7011a0b0c37d8297097e1b5c299852501d215d43b942e7812e0f1c1ea806d05ce39347b681b31fd10b9e23082e70b6a302c2e484c10a6a14cc04b83c707a20b244964529835a3faa246c5b51cf90ce635886a30b6a127a058cf6b1dea06bc725406d8dfa025c2289309016201b41d183390b92060a19cd607030501b60368097016211441e383d50672407425889a086731bf49848461091a16d43e08529096652ca036c09702ae) (ReplayFast.packedGroup 6 0x115c09a807a8caf09341e383cf0306195c62846db8db61b742464657849a0f1c1e782bf04e6195c3f28d671b7b09cc6a387de9acf060c2da8dc48caf4fdc82c85d10cae359c95488a90f7a1f7c2468ddd191d36a6167824c986b0f3c1e388f6925b250c6b3892d2552378a211d26708c240d4297424d830609342118da91b7a36a41268c348fd337243f44c35830623dc9158db5186936a69838422873b0d8c4a1878d069f0e741a74c519b5231426fbc2150f1a0d2a36dc6db0fb60dc439887370a9212a424bc4432b7912362d987de884709342118425875a36d491583e28847108c12681830b6a3bba211c42300de45da211c24d08460eb443281830b6a3cc2211d3cf07c509361268423075a4db42d980ab084a2b9c7524425849a108c1d68df68847108c24b83d3084a060c24644978846093424b922b01ba0f244c68ec0892f108c212824d0f7e060c1f087e5092e16dc73e449784ce09ec13a81831cfa123c24b8719112d108e6ff84231c0b03745734dff849a37de1dd83da884b416412684251bee0f148e19051004e03ec936951d0f0e0d3a6fbc24d17fe0f841de93f703062ffc6cdd0591cfd10965ff84239d4a093621180dd131a2df45ff85d10306366c3de8f7f24f649949b687310e6e1ce42d985491bba042424784250499366e21180dd131a060c6cd83c90b6a3e4a6cdc42317fe30d60c18a7c890f14c473f44238846060c1d6848d0846121c98383e0890f0eb482c84870caf16d432b4bbb80420492211c5d108460dc47bf83e3030649ec9b68d9b0b66537c24783850d062eec4f88c350c9e30aa211c18316460f7c211848787724fda211c3e32386008400e85d11ace41640c18dc50b6e4aa424393e90156377426184230f4d37be8b187cf0159375e6ec8def1bad37ce13980df1a3254b42308e0e9bdf16d45db4c6d8272009c0808c6c9bd309ec68c8ce708c254b26a0d44116f92b7e6a08ade9bcb1d34a4f4de3885233ba126c0a908c2125c261824d009e00b26eec4b92949375e64785b69bab518404490b28e071c0c7eb4dd1a4ca1b74a5e94388e071c0c7cd4dc7878a0e926dec3d319bd36d61b88414920f241c10a47038e063f7a6d9c77f0ece2e3c00a87ae9b5b4eac8164da99b524afc7854da9831e066c6de42a59b520a941378fb2854b0a947a54da99e9606647494da1a23a3d2a578d4bf1b2d225e78c889715e1367675581931e15365e43a8dad1b96067473c4ac59dba2b146e54d91843a2c4a6bcc18f1cd129f62da8d6e912b2254aef8f831d6e3f0c17d8a7c9adf3adc79c81931fb52c4e0a08b129adb1754acd8f349acf1cdc3a2873f0e92422a6aec0a31f3e3e241498e309ab71dfc15985489aab1aac8a14d4b8dda1c2c38c4d478f7a499469ac0df1a6935066a08195033a39726a0cda1032636d269fc7bd01be49942934d35991e54b20f1c1e32b4d34c631f890c9a5f34bc0a58e109a5f3d240a38e72890703842414d179c0e1272496c78d125934362ea843708623fba67dc6b50d61339e133827b0d7d03a60f680e9098132366ea8c8d1e352c9e7598b27202532d601880331cd51126224863f12692a4e5498f6508723d72549c43d086e3d7a386ca93196a3d1c0a3814b1ce119d6302870c8ce719cc33a4cdb98a633b20f0c1e124dd2ff66868e7b05ee3a32483c1dd120d07860f094f897772ff45dd4cbd887a0fba099d177024a4aa40994c9b9e3a3a6c0c88dd6991f098424b4c8d83223a62643ce931e2a06446e94c7598ea3c82640c159287931d67618e9e98e3058c2be4c6f9ed24f3c62d4c5f80e602b262dd01720323ac46f2859703223cd253dc7bb10111dbe3b7839b073229ea0fac24d03ea4922373c6010dce2f1a3dcc5810bf50b6e48c891d114220c466581a507e60b6a397cc7319cd1c7e38f87b88d2324743af91df0d221cba62cd07110c52f2e1ca8115179531467a98ddb031a3c82627cde91fb6067475b4c4da8ce130261ec7530f2d30ce1d489eb1e45202616c811510112b0e4f583e08e5b0e6c1cc8ac287fb456c48990c302de16342c5869f0e5a0ff2323c6f30c8d309e17a8a3a983f1d043d74c198ebe2672604d51d069d077e37690dd24ca0eb443392cb03be1a8a3bec6e90f1619bca648445291d1c1e32987068b47014c2d1466b8efa1da43354bfd97fa063c0c98e7697fb399c0cc8f0897773c7c74a8f50976f2ff467a4b95a7ca33b25a1c6ef0582541259fce9f1ea6062c79047d187321b0c3e84b3399ee32840cb8c5e965b320479d42ef85de31ba431c8631fb50bbe63a8dc7033236a212cc25905de0792591c5b51bb12c5635786b9097d2c0639b873f0f592bb635885a695bf374474581911e21214e6a58f9e856f3a1c15b8de28d631f0435486b108ca54b2146c07f051a214a56ccc8720052b56018921512b92b4e10e82271f112b1676e80c11c45077e0ef897c88931124a128c82953700041f98d16950b2a142ad855115bd2a16569855515b1265e36f9303186612724c1c9971e063d540db8ed29043260c41082e4894300041f984a094c71ef47038dc924ca495c0484a499976092c6bc4853844e214a51bcc711edd28a611390f68cf719ec33c807a8a5314a47b749539e763eb46f58eb91fba3f144ae928f12a5286e79b8ef5036e3f9a509c66d1219282625f94d30981)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x124215bcaa726560aaa0e5c64d29ae3c64ab181ca83173d6c751818b1e4d072e9fb8e7d01461bc43b88d6d1349028e2c987de811301ac00380fb04c60aa415b896906ca0d8c07093e90046006c0448085288a253487c842d088a112c3be951d1b3e1bf41ef82752572396c05185af1552072c4d242b79bb2099c21242a984c6001c196848701f5098e07d8bc301fe041498a800704c60eec154426380d6165c431800701f601ac5e1801d04c609ec1e28bc301fe00742cb859f056e02ac24c87a7089a195a15bc0d51341098e07087c909ba1e9a07dc007056e098c82c91c3004e03ec17383cd05530d8c3c3834e84c70adc003826319be0f341fb426380d60adc003859704c60aa41fbc3d30f0e1fa215bc007056e0b9c91583d3260e36d427642e7800e4c1c66f82b7800e01ac8388597056e0f4c62742b7800e41c4154c1ef00d5098e1e68dc6800f01ac00382630b9648ac1dd905129c21be43f18dfb04ff054c63642798e364c3c38c42639956001a0fcc42f087235820f7c5972b8d001e0fc806b0552098c00381ef04f2424482494bb1a8248ac0e183710d1a09fca308dd50dba008c4d7427f95be0b9c637427983de001c13181f9212248ac154806b0f8235bc2ca827f056e03744c68b7d1d8a1284278868b191218f422486390d1a0fdc36c8279011251941a587390c5512862a58e8718c6064c38143f78d161a34644863919710ade6b79091245631d413e8ac9056e1a3430c92e91a2e16ea13fcd6f25be13b20f7c3ad055207e400383c900d61f040f780dd131a3b141c141ef80d60aa40fc8263000e0f2413f8d41212248ac3e08633190e1324271892101a6089c1fb847308ca1b7c24e8c5b087a053c173868b0d1a4ba437a860b0cba0a0435995a9062e47144018801051e203c4238d9903de38921fbc007055216ec77742e7856e117c3ca8ded1e7a064475d427fa12248ac57484b107ed001e13181f924560aa403587c10b3e165c2ce82e701ba021c5e1898d16fa007400393eb26561284705936d212248ac7ed900d1d6e405c7e184c7127e10f477f82f90d164ba46ac827f1509152e22f8ac92bc5131e7ed8e011591128603587c105ce07e49158bc3003a001c9f580dd16fa165c2cf82a9095e172413c936d1fb63adc80b8fc3127e2114542400783f20b9c5b1813b01ba2df403585970b3e098c15487c1079209d444b932b19ce12bc8068fe91d6e393480b8fab1f063f0c21e8eff051e0bec00342e783f201ac154826305ce165c627859f0b2e55043e084c7094217245c344c79bc2424406b939716fa07543eb840b2aae336470095df16c912861e4859720490b9e035859704c607e4848922b055252ec57484af09424c543e086df220a041462784a120de48ac1e483452746085213fc63f19dd098e03584c704c607e417380dd03aa018491587c10a9617949f486d3004600840448b1704fe180c0fe45e58f82438437684e10a4d152e1d6826716a6109687086a284c7109413184c7055213b64038c7484c7131c0fc922b00d60f2449084ed04c61f042ca892d24562484369909105021acc6aa8ae901ca02441c144ed89da098e13186a289db1b4c6e182810d6635544ee80612319131e26380871bdd131e4b4806b0b2e0aa462781f90bca01ac2cf859d0b2e0aa41d683c9212248ac3e0892129e64e5c36995410dda57043518e03220a102c263869d20fe2252263c77305da22520fcc1f900d6131c2cb82a92b8d07e603582a9098e13b45e1801d0b2e11ac2e487c103f209d444b8ce7095e152c32bc7270ee113b632b86ed08d61f0467384ec8caf165c00083f31a5a4b5c3e480d500e629c465944ed978600742cb85c903f3152c0fc44c78552337c03585c9055213b426384af01c20f8c13a88971bd1131e276806b08d6172415487c107c609d41d68e7d1b42396c378889719ae034c673932b09720c5c2a585bb0ee21c342398495178a195c6b687ff1ed239e47b084c71ec513b603587c10dda25a427084ed0a4e077c3a487de92d31bb4a82492d8da61bbc52488fa8fbf03845a990e115d9195e6868a9285534eac9e78657084a0aa432b85bb1e610aa69d5806b0cae41649e7812522ee0f84010807500de24843ef906f055239fa3efc0bd1cfd1b6e30287c108d64a8232bc23b17fe41641f0848787720e769fb8e7e849b01c403a8b8a847703e45e1406b8306093424383d707a23144126848707a20f5c1e5806b04760e749328968873b060c591423ba0b2470c01380fb073901ae2e8824d01be121c11d83cb07a20f5c0c182bf04e60b3c9838dd90cae0cc403585310a7a42f42da83711a8e123434184af092a115a32bc18327ee1242243c24d090e24b491580e3131a3b042e88657049a24b41ea87df01c62df44c68c4f0db616d23efc92d049a038c4c6922b0fbe121c76049698dee173c6f947df925a09340718b7d131a0f5432b81830ba209cc53e87df24f6351c25c8968925b195c0c18cdf090e0f74137824c8caf093424382bf059241644964487830609341e383cf0cae376461a8da9057e09ac139896d090e1efc3f288971a69121e9fb8183090e17424b6c183186a0f1c1e7896d0f7e1f946de8dd692db060c61a827304c20b2406f83c7079e37642e885b50f7a0dc493d8d47091a41dc39b896d097212bc24a86831bba) (ReplayFast.packedGroup 6 0x1461378473071e18e42e982a900020fcc35686030d4a181438c86830c22117c9e0830900a20cc443d805b008a27444d88d2280b70aa430286030d5a1a9438c86830c221c0c000803500b6227426d8d7280a31d243a5810900a111762fd85bf0b710aa6276910d09da018400e845d05520f4c1b68d651252048c34e44ed89da117430985f116fd184e276845d0e7a1cd43d58cc10f5d13b632e845d0e7a1cd430987c90cba1be427686130d6a117237cc65d08ba1cf439a86130df21f2611e87ac8df3197422e85ed0c261ad60b0873d0d5a1a9439a87ad0e3222140ea461388ba0f5c30944ed88ba179c6c0445d86ce4434276873d0e6a0d9c3d6865d08aa212c22e86b50e960c7418d815d13711ad627683671096117496489f6812f00041f986030c0a28f404b469d9aa2329417e8d128c270aa43d489e90c22500400083f30c06181e51e8a64893b184424e44ed916e11745ce865c88bb11746c2449d8002180c51f8a6507fe28ca22ec65d002a1cf439a845d02ba291c3e4849c802b15bc00a449d8afa11543d6445d8e7a1cd41b3845d09da1cf439a83670f5a2c3c32e845d05ea17ac35b86a516a60a0222ec3670e7a1cd43d6865d06ce1154303800107e61ad4352826f093a184c17a800107e61ad4352826f08b9184e425865d0552000430185790df20b52303c65d0d5a180c35286050e32184c303801518ad181e32e83670d5a1a9438c886d0e061f7c34e86068fbf1ab430186a50c0a215411c87190c251f2632e87b18bbe362a303c2a90c0a181c2e9856f0bbe58bc5f48001006a33dc6a18ca1028e357a37ac6b70d4a0a02193c6f5163a2fa2184c00107e61cf43a487430c061cd411b8309064d1df61c88001006a0fcc57f81f90ffe36dc40c8a53188a4c446244727872233a40658c4a8e070e4467880d319d11be649d893307fe24ba0fcc1f90001067e689819f1a490ac619582b08d3b1a7444d82211a09050e5f681428deb011c0208c768c73000421b84391ad50f0639e8743009a2c741988994871f4ff49f342a98c7219741548161231a197415481610c7249a435686a50e320aa432e86390c06181439a922b0c2644b2154c65d05521bd41e086f505520e3c32e86390db2504c37c46f58cba0aa40ae838f08a218e431fc0150af90aa61c782a905ce195ca5f8d4d19ea066464f44ed93321eb2154c65d0c720e3c22880150dea31c4154827509da34cc00086050c0e58bc6b1842f0afa055c65b800f0276000401a8edb0dfa0b1c31f90f68deb1bd459986f511d63b5432e8639002a165c39e86ad1ae11bd631c86d9071d0f06a098632871f0f041c789710e4d0f066c5865d0c721a941e080150cae2e3ca368862878318e439e86ad07820b9c154870311d50f0639e8735071e1eb432e863900020fcc35a86f5010e0f0482b8e0a8783197431c859722e617441e093f71c311bd632b83d11c321ab435b874327ee3b14198832d05590e3e6c586f50cba1ea431c800107e61ad4352877d093a1ec46d980150b760e3c70d47b18cba1bd40ae84550c7215f23bec65d02ba11543d486390e7a1ab43a586030d4a181439a87270bca15f475080150e320c6c11c86128e4f4aa432e46f58cba18e439e86ad0dea0b9c15488eb002a1c0e2cb8ed51ae11bd632e87a90e961bd432e93b50f5218e43a486a50e0614c46d9801511ba195c393946d1c4d1c9e32e84550e7a1ab4352873527be03547508719110a4b5c0568021283e23ba381d3bd0cba18e400083f30d5a1adc30186a50c0a315c30987190e0638f45db84ed2a511c0e35687b11a7e16ea31fc63f0d391be65fc8cf48deb0c7c13a831c8db349945a9469d913634a2346c0d5066d18e631c8d8a828733cc0a18cac8cbb1cf439a91148caf2e549f28cc70326322a31fc2210436340231cc73d0e6a36142ef91148c67314c66d8c4b032a331a1c7c73d0e6a504c1c787ae8c5703fc5e145e5803a018409045cd81c2123c29345afa10a2f6c1a2878b2bb5164e1ae8bda8a971104405452d81ea270432889c289e316d42e4832e86cb1ab4352836489db09bc15444e380ca018c16e44dd99fa32940cb826f18c9131e67e8f1903922cf2250c4b70dda12c4a598718893305040a58ed8873b34641ce44919a0e0ad21b2c53106c9121e1d48262889b1f0483944498d5a27dc16793bd20b510965698d0e87ef39640d78df8873b431c2e843658a5a34aa1a7c6ed0d7e129438c42e7a78a312c676819d19150ade60483488553317467a4263a152001a0c5c345274a0852044cae9204901ae011801b0042094458b400780d6416400382bf059a2194044839d00d6062c00382cd10ca0224628418b800e01ac1e383d501120afc1669059024a008405e849081134eac035c00704c601ac3e0808901c626340c58ec5079e0e0a131c00701120f5c071898d079e48ac76080070112038c4c683d7079e098c42e927a84c7001c04483d509da062e044800701c626341eb83cf24563b04003808907aa45cc9b688071fb50226044818b03972cfc6ce8d791cf1062e03580890b2e218a07dc8f70b2e0e92044c00700d609bc0f78cde800f001c07d8e05260e0222051d5070e361ba4188408981121734035408981120aa4003836504c603ec03587c107be099c1d6827b1cfa028c0c581cb13e20a1c15b83311d8a)) (q (ReplayFast.packedGroup 6 0xec461c89d7157504b622e85ab21521184096928318021cb4361878106ce1ebc399875122b62474418872d17362b9459a9601022a263cace81a505b62a8404c8996825b0efc9418ac916b205ac5819063025a488455b83af06ce2fba1dfc6c325061e041b387af0ea20e8c403816b16522b845c9906308061a7c02e43a38d86140c403816b26a6456a1cfc91d0fa10e4616c928314390b1e84b82c724610e3e36186cb14650d9600086ed0d561af41b2437f804a00ac237890886cb1284261413182620d12193c0ff23c24dcc09c432188d6556218dc16b2772163422d85c316e50c4e07c929e8613256473a4301824a4eac28785d685cf1b8c1bf42dd811a4c92169c1e304290b4655c83b116b50b2e235959284d31f04154826911ed0b1e84c875d0ea629020f9c46b0bae1314385850d0d6607ca160c2c108f63c1c0dc8e20858311ec7ac42b786ba38b2158cc412a6a2efa154c001289e03fc3b98617220909a600087c10b521aa435e846f08e21ac49a182eb0f2618743a7424d94ee29e45268a350786290a118c001289d080600092aa83f31ce460f41f38db631320ebc0010f4a256a0d3c00119cd03c62e980f080fb1cfc03e406d85a201b20cfc73f0401063e1d481f2830b010420d414384620ac209dc4310ab9049e3c08cc882130e5418040a98062346a04bc5d3117101f628783be80a31db461040358d9231aa007c22311bd00066c2800100c2003c02f807d0bda0752007d2650002003c01a805080fb00045ab82a909c6013c026804b0c0a35f46618a4b1a4235a2028c2a909c6013c025873d0e92180c302857b0b0632fc4db89ab135a19446c4403580a2000400d803527d201f2028c0010552180c3028949128e24ec49e80510ea648043ba86510a9e4df203ec00f00020aa424386330b2e21c2028cb570552138c027804b0c06181449b8947127624f43288afa806b003c154800109c60194276848700a24fc401a82dc80a30aa4271804f0096180c3028b57276226a42968afa801f0aa400084e3009e0134025873d0e921814007857b00a217ac65f8bac80a3000400787490e7a15ec030806505521ee2007c2a90002138c027804d00ca177c2f0854d001e184402880971b1e354413580a914d501462f082a90002138c2ef80650a9a003c308804f009a09a404b400f96ae0aa4271804f0096180c30289b313a6277c3278afa8003362c093800101c6262c4244001801e1a9439a87db024e01f4028800109e222a2000c109033e049c03e93db055200041f98603087e0b3c3034109824e0aa4028800f0e96098c084831b04d60adc319410980fa4f6c00789f3246e063a03ec00f0d4a1cd43ed8109001e1d2c09d807d063a500a03ec127001e014401a8109027612a40cf807d071e16eca3684730782349467e877d043e363a03ec0e700f904ee02886d882130144093800f006a067c276403585521d2c13182e704d60c82007c12707aa049c02882a9090e067c00783d1034e2d3413482a900020fcc30193c1147a299a007c00f021200d203ec451030900d60cf81a70952049c13780510552121c39e874302860f4416982c7006a269c0ab84b1132900d615480010c0a4f045368a41194a144c959400f80a251b40cf812704d20144154848702860b045ee81a704de229c16584a9073e0c9c000803503f2269c09d815702c6003c4e381d700fa1ffa0fcc38f0b7611cc67e83910efa36dc0eb41a780a20aa424384db033f1814301812705520b3c3414127824e067c0ac8051231a069c093819f00a20aa40fc909127e107e635286ad0e2a0aa4308845f27824f6c5ff86f4834f049c0cf805105521814301868302b21ab4352918d0e31067e0cf81270d6e1a949ee83e2833f0144093819f0552121c35686a5034e1c64189879b0d6e1a941d48281091e09320cfc2a9090e0c22093c1f9024e067c0b08e0d01ba508a184c6030c0a1a0c0d3419f833e014416ec2a90d5a1a9438a84c7034d07e60cf80510552121c0d3c2a90d5a1a9438a93d2833f0aa4093845505ba08cc02886050c061a0c1b283112599049e35286ad024e014435282a90d5a180c30286830e321e6c25486d92456067a093c715024d067e39382a90c0a180c341838f0d5a1a9438c879b042e238437e8001006a07e45f490f71a6d014602885e11b15050e15484dd27a501463d88050824f0aa400083f313ca3c6415486030c0a2c941844051a4ca0142084c3a322e5014602886ad0e7a178c3f38126815333f40cd8c6480a312740548d070152014408488a900a202a491b82a90d5a1a940a1871327a6063e67e8d51031e33820a1c0510152042498382f30c0618241358143001e1adc31c82a90c0a1a0c487819e82131adc35293dd021102a602880a90e96069c32b846704d60c8422484ed8552136e35686a5175d112630182a90c0a112434144678552000435686030d4a181438c868314d618446bd8ca30a2628fa054c051015217ec15bc597056d0c2615486030c0a2cba15bc6b708ce060a054c0510cae271c15486ad0d4a02a44548baf0552181430186830e7a1d2c3528609079623a415b40a981520c22028c051093b2a6c22e430985521ab430186a50c0a1c64341849c80a301445238d071152042615486ad0c061a9430287190d062e42028c5fb08ba014402dd0a922e5) (ReplayFast.packedGroup 6 0x732140d62f141104c601a8579050219b409885770e3904c62f584f909ee04c2140c0350bd615dc2bc82d50e3a1ea43d083e12212180c8a583b308460a041708c2f071f2f541a542818af21a1434085eb158e35542ef91090da60a04055856100d90a063d087a90f8a16e416e838f08360d2c2cc83230d1a0a021c7c2eb25de029c140437993b22fcc01642a18d9a0a84334914d0cf2204a1a4cb4309e2129c87d431b8de647ec9b884290826142c4ec427182ea1d7416c839722b60174489869f179d061ea848aca806b58c401a40a3848a100a01ac08b006a16c4a8486cf05ea49ec16783ad0eda0f8c9658187148a26bc01193e918be028a120c2d9022a4f3201ac08b0b6216b401a90a90482060c1d68c5103964fa4a848bba84d32bc40e540358b6216b401a90a904830bd451a8a7714aa29d45218a2f02ea549484f8a68806b17ec2d885ad215245cc01a82bf075a249201ac5fb006a2dd45868a8d16ce05ac1d89251118643bc910950915a100d61208269156e2ee46008b59050e0c6c28082450b220e4c01a8371185509a6134827117362cd4ace85c30f762f24b008553234633545fb88092c0509c60b5845b0b1a22fc45e88c3114243bc37286c504e22c7c1a485c316510d268f48b891696293c5664271848a23f43958bc684d32a8454c816b2a4a427c558424185ea117c6018b83177a2ae45ad816b08b60b4436285010dca091438f87248117005c04585e12c41022e0458a7901160f0c60283790a0e09c400b85e10f1a151c9b984e9187e111409a85e10aba36b43c68507188216ac3e084eb08d640ec60584ab18e60d243d394bf18720904561865304d227b21bcc08b078630145df8271056216ac5c280170bc20de4a6d95bb16a230c21bcc3010f223ab21b7d1d112c509c600b84e901160f0c60285ab170a2efc3e0801709960dbc283877f04e24b1c91e8b0706ce04d40fc87b314fe2f8c326882b07c20f8c61888e5075e0e4c46c8b5c86df022c1e18c050b562e145df8be525061e041b38b070f221ebc3d987650ed2193461883ff20f646845cc42ddaa820dfa163c2cf13c1022e00b84e901150aa6113911f06b1093655190ac8117005c26f808a82630dbc3d9408b802e1784098808b0b72093428384cb26e21132126c1310b724b1c00b85e1011604d413884450efe141c1c784eb26e2175c639836f02ce07e43d98fbd190645ec1a383af0efe0dbc3d7875106920f8c103839322b6244c829839106f1022e09880170bc216e4283824d1b5a022ca5f8dad0ca909362ae85b8848304d41a487a713d60f8431c833d05520902045ccdf0b5203840454131802e137c098838f0ba60b74163891b1232224c46a88a1118a252c51a894f149a29d4521824d14ee154ca9086650cc62cdc7b481470e12448216ec131146a290c941878106ce1ebc3d987690c9a29a4854836b0f8d04c600b84eb09ca17840988f791a0e2cb2098c5b9297e04c46838654826311ac4b184ad23a204c4180865482631e9c1dc905507c20a6c16e813105891a967fc83e28143028445843c3802e137c1e1444d946a29d453b868f14dd0006000844c80d7000403545cd80021732241c00109050e76000839c8d470004ad4434f80020d3a350c0011a691a760008c808d2f00044f746878002383a32ec0010d45196600086868caf0004350465180024412327c00128a1097e000825e8ab300042ac46398002380a319c0011a2118760008d0a8c2f000462a4613800232c2206c001081918460008b9e8c1300043fe46078002256a13bc00104ed181600089568c0700047fe45c78002257a12ac00104a9160e00092ce86f700041bd457b8002421a2aec0011145153600086588a4f0004293452f800252ca296c0010d2d144e00095d881270004049450d80024ca2284c0012ac513c600094f289db0004a6244e3800252e226ec0012871136e000942c852f000414b44c7800250f2250c001287d127600092f488f70004a21447180024cb2237c001274d119e000904488bb0004995444980024cba21fc0010dd5108e0009332883700049574091800202421c4c0010711101e00086be87fb00043a743d19a0e3de21e1c5870b710d2617483b30f4e1e341f08347069204d46e0401788ba005c1e883c30b5629521e8c3c3002e29e4854801708ba0f4452185fb0b8628bc53b85ab149a154c8d443d1a152005c22e85fb14860ff453a91090b860f421fec3fd0b8629321fec6c3145e1d740ba93b911824a0c48e836b22b50f4600086d107a21184a5c86ed0f9e14bc9b48c8f088600621e8c0010da2108c3768c8f0f9d005e00b83c38b8e17ea1e0c76b2b790efe1cc83fc85b7101c2844017a282005a096c2cf07522ec2084d0a91599005e22e80170b5604241588c41180a2f945df875725861ddc0b593b9117a230c45088ab21de1464868810b0f2204a454f82b703062d741c9898324fa0ee455d41098b5604b40848b9b17920b6ca6f8c0085b7300c2a9863721322fec48c86f311b5042616d810911822474a6f90a9177257145ac42db8d8604b48cd8108825b1d4c3ae8bbc802f000422e80170da244243e786ed271a323c211410982d649449dc8b92802f11742d5812d215230149419169100e05ac5f28bbf160e2d7492892c30eca1e041b382d9117a042400b954f075e))) (q (q (ReplayFast.packedGroup 6 0x3a244108f9b18362074408834d21aa3dd4212822b03ba3ebca668af51f41086669c802f041311746e7415580ae3b847d681c31b46245404686d7027e073c41c88871f3212c47d281450086233c7ba883d0092373469c91211a06085c2128faf03ba0a9c20c82151a620cfc3168fa3093a10741f2802c828b10c425d8fa280af3eb40e1814500ae341c7d58e5b127205ca02bc2a300ae3e9c0aa853d1f4610cc023813f04123c3c6838e89043217547d58fa5096238c40d98f9f065a3b547cc8f9b05f2083c0188d930ab615fa10cc0571f4e055428f853d1f46341c7448031054610cc023804b027e070c10c83ef0ad209dc3fb42a381a2030c7d284b11c6108660aa8539028a34e410c8f99084a08ac66b8faf083204d42374277806a3eaa10cc1c31a720cb41988f9f1f1206cc10c8e311eea09dc1ef420980ae055429e8fa30a7e14e469c81ad1f3e0cb410782091d12195c82c4209835638c47d382090baa1b42104cfa7027e0824368420f867a1092104c0d1006210cca41415584123e9425880571f4e08247d2820f065e051409c81551f323a24018813f062e38c406181ab03663c3c7cf833d084a506c7d582f91daa3e6a107c43309523e8a104c32f028a04e40aa80571f4e04fc2ea843d041e009410483171c6206ac0d98f0f1f3e0cf421286b7060d08267d3843d0baa03440aa8f99065e3a24018806f00ea01dc09f8d39096e02f437d84bb1f46408c023820905460d0c2e384d90456335c7d784190c3217d434444d981a23a240189523224211cc06a817284133e8c023902305123e9c21e8d391f12109440084d9109a1bf41048e2f19762752107c145027201bc02585811f3e06b40d98f0f1c620234a6991d1041e00b22c0c0571f4e10f42ea814502720554197813f067a3e2421280450d7e0c1e0688e89006205cc890414580ae3e9c02581c301fe3c3c0d581ad1c623e7c2588fa50baa0cb41a0858101ee00a469c84710b62026cb08876928d21eca02bc13f038605141838fad1f3e3e64a1b941f1e1e03dc19e81ab1d12396c7c484251c62011436b80311a7212f425884bb096e3e947d1843100ae2b5440e8f9b284e18e47ba46d781a21b462588fa4860f05141968f9e828b06b478794371f5904fe69c814d029604fc0a28fa71f323b8474480f7065e0cd419483070a560ff235fcd390d7e117471846cf9a72117235fc1c3015e06ac6d18f0f1f5a03fc35bc9391f5501ae9f492df0da601aa35acfad0bc63eaa358c0ed069a0becb0646ad83aa16ac0c08183020a481a354c23f137d1a9664c8eb08d43087410f8fc68d1b074c0e8807a8c931b2c324915a8d0f118437686870f9d19e60258e7e802f005c2fe4665ab3a2cd2331d2871829198601a85f68137026c07a460384e61a8204dc09b0b6117d6780864e8117178c2ef808a8bc3012c8b345cd89c2266c27145b9802a4a0a2d8d623174516be3e0859187720d222c6c6e30e0d149e5b996310a4d160601a85fc8a8f00d42fa452794622dac2938b710392151c5b485b702d61604584818308263cdc78283c9192a121a2c0cb6b146207242938b710a8e2da42c0858d16de43ac5af458d876e325492045818a8e149c2db85618ba240722a3c54716e615845848acf1462149c5b881711516419413191aa8ac30e841db92070e824d6a2a3cb730a530ea4248c491056d149e5b98a310a070bd4a8484f984c6588227bc3b1145d12b637483ad06e20c1436787bd075a4db4167950512aa173420a44ab91821fec45693b90bb206a48684445ac46285218ac315140e58ac50a4315862a57cc5074315a152161c0c189ff02ea12ac42d831507260e5c4fe8445142a0eec7934445875e0adc0c7832f08890c5618a83af19a2285218ac85b095628144ff9349095a244c18a44ad8a06333a255c0371429113616788f3297a149a222c35d0b5d104e1cc816f1e350f0e12886d6874715b42b882d48723060c79d836fab3a28bc0b58b34858b177c01a42878a523cea140c66129aa46ba0e6c0350bd6177c06f81cd05020934a18859b0b32258c12683b31b56474414391310f4e543414d86a48503037c01a81cd0bd6177c16e82812862258c143cdab011a474417583b9139e58bc190428181be00d40e685df1ef2055c09c825b8a1e57920e6cdab0bd6177c3e285b9039a096ca1890b512c611848e889850501096e1d990ad21be0b0412d80bc839b1f142dc8dab0bbe060c7bc81570c4604e42c0866108c2187c37d85dc82630dbc7bc40df826200d42bb857906ce0b142ef96210ade17ac3e280df050e1b0c0e6839107462e6c58f8a99073257b21c8ca15145e0ec41c843a38eba1f141e18b29166a30cc1d143c38d860d9c16287d12b3a244c861898f153a263c9dc8aa0839b04c401a85df2c4215dc2bc8367058a1f142f5856f01be0a1c361854f0b560f0c1d78413039a2c7c54c90e918662b6a209c3c3075e1b0c1b382c52c4228545178391a1d230cc50e41cd8d860d9c1629621039a13fc594898f153907361b382c52c420e4458681cd18662b321c8c6c3131e30cc1c8428796b20a1c5dc8a75156e0e644c782450d9625cc5c085ab1801037e1b387810f860ecc47688e507c2193c93f81391b821da45aa90ad0052037c9f680190b710f0e1b38ac2858b0b1441a4391951a2a0c0e6c75d138a) (ReplayFast.packedGroup 6 0xe4c18884b707c2074c2968c8304720fac02885710ada013c1f0856f28ea4d8c27b810f0f1a49649548ca9142d12de189810f00a20f242b8856d009e170c27487cf09c24e3a1f5c4f7145e0914aa187cf14690c46028856d0ade12dc188431380a215c42b6804f06260f6c1ef823f0a590c4e2b680510ae2013c1d7831506260f8c2f8852d04722ab2189c10f09c601449b1856d0ade0c441ae8371145e0fac52a836b048a25ca087c051096e01442838a0b0b7a0c4c2b8856d009e15bc9df80710472043c2f58d550cfa16a496b8d56821f141c50585bd0ae215b4027908d0b424b5c6e1405180a2043a2a1d62314ed043e2b7803714ed0146028803714e90146028962314dd014627185430a8e1d5c2a786010eea194c0288797120a282c1f59623268e295447c8a1c80a3194c371877509c6150c2a387570a9e1e5c48588d50aae1b14087870509960facb118051062a585412286e714a90fae01b8a7880a315b42b7962314d201442e186fb07d5155eb118a348a8f081c93d8a2c8a87150c01b8a6e8a87153c31b44e3806e290a270c04f29d9111e214844681b71acc35580db01210d960ab848284b75454a18825a820b0c2491c401989c6138434383650031006e00d81048687006c1a1431380360c4a162c01b058914be00d86608a5b006c34645178036151a045c01b01150f0e00d83c286f3006c1bc42a180360a8216ec01b05b9037e00d80de849b006c12641cd8036073201ac01b006902de00d80b686ff006c1bf450b80363302277c01b0ce5137600d867a89b3006c3d342e580360b9226bc01b18e5132600d8c3a896f006c498448b8036304a241c01b134d11be00d9344847b006c11e43b780361a121d2c01b0a590e0600d871c85e3006ca4a42eb80360baa174c01b0fe101f600d807c85cf006c27742d580362be2140c01b156909a600d942e83db006c557419780362a8a0c0c01b14fd02c600d8a5680f7006c4fc4065803627d2031c01b13d5018600d89e680bf006c4f1405580360bc2027c01b05a9013600d89ca8097006c484402d803600b2024c01b00f500fe371865305ce4de4382401fa6ea50a200ec26910c5006e03182e900c61f0c00f801b27be093c36f805500c2017c00d804f03aa007c00e8049009600fc49c8e7e80370134027805f003e01840ea801d10e2165c00d406380c2017c02781d5076d01562578482809b018402f804f03aa015200dc121009a007400d8ceb00ca05fa027c04f0092012c73f804f00c501960268049009633ac1d283810a2d013e00f801d0036178c2f2804f03020134024804b07060f246b7404f8b7e007e02f804f0036122c0f680b1050211bc4b285ef009e012c2a2801f00ca17942058b27132102c60f6806100be012402581d5066e179405894bf032d11be245846e8163012c02480b08917012c024896300c2017c027804903aa17c4260431d8bce17b480e43098a9a0c72031c87100c625920cbc04d003a006c0bf80490096210418482ef032e0e049cc406380c60152237c04f009640642ab9006876f007400d8049009605fc73f404d809a2542031c5970092197a02ac0490cf1013602694a71281013602680550382249a02ac0630c621bf4032846f0d16251c49e8653009a01241dd805485d30edc1748787223111be318804b00c63a9a082c1051d9a05fa224c74d0e8a0d742a6831e888f49dc85e82330f121bccac392a30a86082428585710e5d0c6e93b90bd0466178409a8c730635110e36f8448883b1fdc47343a38eca56821b2c44306c90dd61318f3a86a7588c582434d88d62ed4376852f22990d0e2f182c4866b0d04319832e8653052c0678c3686270e8c2b8856d0e3a51542f590cc860f3c941e48f068177137405d408f811e171a153c3b115190a8e06b886483333c1c78e8199033639946dd8d0708ba0cda13ed1090b9909de61792392212153210fc2f50135082683c8674828b10f40a7880080b7510400a905680af087c02b8f4504123b840a2805b1b7e3c3c0db8f9f079a3e647d680d71a720f24432845d09623e6c7448dcf1d7a306c40e881127e5087e02b8f450412016c6df80d7028a34e4432845d0991086631f8584841f00542c2420982a605140ea820907923e7c02d8f0f01ae06e4718420980b63c3c68a8e8903863e6c10788d31f32257440f886f0411083e02d8f0f1f363e7c1ba83db1a2a3a240c990d706520cd40a98d39040e11c42bd8fac80b73eac02d8fac8413051c1c9835105f20f6c107835482e709f46e48e071491058e2298c8282ab20f41a984d6828b1ad402b8f44827f122c5f34057838634e402b89151b463eb409f845d02e60a8c7d5413f9f56070c02b8da31a72082402b8ee1038624546d18fad1b9a165c0aa821909623e940a286d7008604fc0b18faf043e44842e98ba50b65058e02b8ee1038624546d18fad05463a240768dcd1daa3e6c0aa84b11f4a09dc0b18fa72c221d5417982fd1eea4b7401594cc82c7058c2ef87a929ad0a8e2cb831284ef05540e180571b463b847d684b11f4a1b5c09f80ed25e6206441d81cf0ba617547d381630f52111cae98fa326023e8210fc21f06563e220aac0570386368c10c81551f32070c02b89151b4608647708fad09623e940a2808d0dae01240218dcd027e17543678fa71b9e3eaca0985971daa)) (q (ReplayFast.packedGroup 6 0x26fc42e8ba904fd020e534800314a9018602f803500c101763d687af047215e4296806307c500ce255891c8033588c52640078bde00d2001c00729be000a00bd2a9279e005a003d0a9000e2d6400180650066001c00c8501000642a45ac8b5d0d82017436f8a2f155604548ef91f118fa24741f98b411062137c1e0405d8b0e0dba019c109000f00640018007143a29d4360806504e229e2003c3730b0e060c00c800700662c0c61f86c704e100ce00c83730b0e060c00380830066201c00186df02ea1404305876100ba2c1c3c882d9012e20b444f81a50342146404c81c30a9e00d4a9f4097a186414cab280f280bb1b040ba860b0ec209c48ad805d131e246c489869f1506238c829958b0df6276c12582bf075e0ab439481ff042642c457e408386e6201c9298c7d11821e7c1cf879080672bbc60b8c1d0d8209c2003c17506e6006400184d3075a0bd43b8800703923c741ca809716090066001860b0b0e2b6c8548b1f0066290c5df8183003201945dc4019872a05bc3de83ad00323c72019d0a9163e2b6c1cb86c71486477c009c9132186414c18640038006004c0e2400380660ffc28080130006161c0418a2f19960dbcab4889e810700cc1ff845b0a02000c3b1824f021a22fc45e88c111ae228448e92910106146c17e82e3014629e2086cecf0065028e1d386dd2a6100ce2718013844a000c009860f0146227c0198b67146a020e2808cca8067028c489889f11220894009860f000607ac306803303ce0b643b1860b08b60e140868501251a332c4c481d90a2a11e406682fd0882253c3ff880d27e6027c04194dc821b290c5df816f251a02641af86dd0806090c1d6828481470894009860f000607a430680330c16430c086845b0346268c0518397070a30648c2891b02de05dc0bc850511261fcc23c847d101e033404f40a3a0a604440518a428347000c08690c32a66161cace410da0a6430c5b38a3508061a7c0794013855e1a7c08690c300262d9c51a80f38a025692009c10d21860abc122824704921a7c34a800305b21d8c3058a271346267c0888397070a246c48c88d710c2185418182ff07ea051c079801302de3062079c0f301de163a009c01327f1044654c8bbf0dba0eb4270410d855e091c124869500060b64112876311a220b442f82db0c2a2dec94883fb07ea290c4d1816f072a0c0c17f8111021a08ac3f781a30fe90abe00182af0a020c54521816f08060d7e43b88c1226d0abe157800311a20b6c948835f14850e161cb864886bf539c43c840285b7217c16c8b67146a0e540ed42af8006414c2018a350006414c20190c32b72290a112c2af044a1b040018b6721522c3413884b717090abe5e080030b0e290c0b582db177e42a458f8183072a0eb478d85b306863c72112c003044a0c541578bbf05b71d8c521839b02d62672157c225062a1b2422d8bb90006182c8548b1f05b2290c0b78395075a12b49658bb3064653dc1578a98844b2f045c095f317822e0400182250fee2e0c5bb85870b6628d43ec8115170a0e6c63e4225978214040018763180e28d2001c00315a1076628083ff1312052428a40038d922b6c1ff845b12ee25ec2ff8ecf1782457c51388bf117a230432682250882224c450891d08f24a344c484cb019a05243ff800303b22f1c37f86e116062f5c9008b0685af4aa49e78034850305ac9dc41bfac462a1a0dec77b031f173c104416382fa0a02094c1831ef503c61319606815f12dc032c4d3075a493c17a90a90f7a143436e82db015e019443980f1166a2a841d892212be903c626987bd0dba143417a90a9075a493c16d80af00ca22f492940af85ea0eb43b8924f215215143de850d163e083454c81c9109e231c2ec80f1015e230c2c584fd0636098c1c840af875a493c10690a9163e1ef42868a99048a43bc201934715b501963de86dd0a1a134c17a90a9075a493c16d877100ca140409480af18522d6a094c50118522ae2032c8c509a60eb492782f50ee21ef428686fd0dba300c52e8bfb0f1641dc379825123ea2f2493b90bd085201943c9955702c625aa057c2f509a60eb43b8924f0f7a1b7428690a905b615141229251118643bc20190c3118e20dc28081c90762469c47e81bf0bb6025c0de80f105ae02bc2658b0502520e141af818f06ba37da16dc771142a28bc53b8a430fee1d5c52a82db0a02213c45088c5118e145452e918f07e629bc26595bd091e436a16dc8bd10e631a452a41f58136107444c40658f7a1db44ba81f500ca0b6c1d2455b8dba3dfc531448f8de6118422e848f098a0e142e8454582d61992270c6fb07720afca8744b7896e2ddc51a86dd075a42a46669509161a0c545ba8ad102de2f2a25bc4b716ea11ac8f58a8d2a1228d45688315022a1384271d0a916191386122839505b231ea25bc5d3088f1b742c383ad09190fae57b95ad15a10e0683f8bd505090d7e1af81f717b50c6e3c68656862b588c5b34313839a17f2188c35d24b20d143c6832e84f31db486e420d94722e6c8548b11030605a493683bb12022a3a087c78724b1014621485c300a20c6c2a2404fa152013c028c5c3088d013e2b8856d0ade0144027810f0dde083416a8278841b0ee4377820d06c63d341f085f10e31043e02885710ada043c2748380821f0c5402885710ada013c9b184e30626) (q (ReplayFast.packedGroup 6 0x89c7c6832b1f65083e0688d5308ba21d20ecc03127f64354131881d28dd05560078ee5041e3d4c7ee81a91e420a540ec8d5308ba3f6ca36859702aa0dc42d990b50fa64fb4ade420f801e3b945be8d4101ae0bd471c8fdd036a3f6ca368f2083d30554a3680050ece098a0eccb7f038b003c14a80e789623f72068c0d1001e3b940738f21038a035c0da8e38838b3f6c06889451fb905de2f7918c819f05642f680ce81cf25bc068c0d11fba003c07382c50bfa12c414a40e781ce4eac0028fdd1fb60556a36859718f1039e7908f53001e06a477240d19ea6003c772941303523c82067c1770a9902a681a902925a2190c32340a18192033c6ed400f801e3f72023cec31e4100a62f68fda801f003c0688fb302aa3c8405085e70a622ce4a0f8e9f028e51f47ea8047286a3f5c01480a91bb603744c640299f660874113822b044606747c68f9b1fbe3df40148fd2815302a468e8fd2814302840738ddb0182033411e410189623f5a050c0a11bb6039e00780e71fb502860688fb31fb2053c0aa81011e42003c0a980a11faa14f40f588b5065e03ac74f84a91fae07640d184771fa607140ce93fa83b300bc7d98fd9029e575c0e284bb033a517c71c87ff08e65302050c1551e4200bc0688fb31fb204040508993101e4fca07bc211065d02860aa8f21010204040688fb3001e054c113822b01ee06747cd8fdf014206047eb415582aa3f6a0d6c0dd0a3a2d8a0aac0ff0b2e0c648b940d1801e354c3038739065a03446838101170e03fc0aa8c4f0b2e45cc96a838a82ab037428e8e048203003c6838e9f1e4235bc76180e781ba262a068c0d11c72003c1968fcd06623e34149844507ae0aaa068c00f01ae262c7ed40a19fa6575c5fa400f81ce3f6c2e980a1001e165c4a183bb0ba1003e7a980e7001e45b479081ab0449003e07385d31ea603441078d5302ae50dc7908101167212ec74f941f282a3f540138021008e08647d981ad001e3f347be833d0462261c4be84251fbe10d46fa878f169d04067a994371e4206ac71c40e79ea602840aa81011faa12ec0808fd503b23f640f58f53014203441078317065e039a0ecc1011faa50dc7908f53035612ec71c4101841e3d4c6a9804703b2055ca1b8f2103d23a7c01882431f6606ac0d6941f282a38e47e68027004204041a083fd130e015c194842b086a45544be8fde8487076410cd437048d07a6050832e83b302841978fd908663d4c02380a101a2083c07381558a223c840d6828481cf3a7c7ec80e72bae05540cecfb3044606720aacfd91d3e00c45068f5281cf3d4c018814d22423ecc7a9814d039e055400640a19ea60344107851f0a6214f429f8fd91faa0534023843304323a7c01882491f66097c6ed80e706523e6c7ed80a104860a34aeb419d83b23df2050ce9f1fb210cc6a984730142575c2448493090a3f5c4458e39052e1812050c14d01421592073cfd90866011c7a9814d0ba645b47ed81e90962039c71c8473091252347e995d7101e220c0ce41e9a2da12c40f440e79f663a7c0188fd90e22039c7ef95e30456200494488812bae56ec669860b0dfa199a12fc249043214c429e8fd51ea614fc107825f22da12c47ed8e39297e06ac790425f9d3e3f64219851f1fb6097caeb8495051b248c01a809a84bf449c07580ef12723c82124c5310492097c8b64247848e0a161968fcc84bf3d4c19684b11f9a06cc71c4249841e14c46a98607000a02ce7ed80350165091e7a981ad1e41090e45983ee81a30344061823d9fae08962588e38843314e46a982118636416207bc15101ee354c10e822b04463e347ef8f7d08321822107cd070396218c6cb80ff127107fe3c782f304c507ae21e84a91fad07a671c8fb300ae0a540f4828d1f1907a67a981b3067a3f32067cd5301a2033c0618fd71f3638e406a86df04c2136a0eccfb31aa60874113822b1f1a3e6c7ef9471081907160238317038312ec7ea40a5886610e47ea83e91fa500a6052802907ae3eca052c419046a354c07b80f901fa0bb414d8299070500a611e8fd9029e0d4421c80210052077414e83f3046a354c17295d703fa09ac2c1860b1bb602947eb81c108e61c442f78fda83831014441880f2baa129c71c40a59bb607740fe860b1d3e10646a98477014a068c6278f210b36041c0c1903305d9068e6bb92d8833b0f9c217840082f305e42f88161041d05e622885f1195d05de31a857c82df1144976411d8e2e3252088c5231b2a32340dc8db9033a398a086c4870922098a084ca610a5202ce53090a9144a04442228a1905b202cc3af8c27127e042452d86c3021a47ca088ca190166042452d90a9184e24fc5308da51236235447181110d32092c36183bd20ca070407a81ff2afe439c52c411194c242a45128a1905b2309c49f80b30212296c6d2891320a60ddc086d0a9144a04341d88444821b419451d4109a94e2982079c2bd10ae0472059cc2714bd028e2578602812f05842f3821880c336c46cc81af1b95017e1b382cd0592017c04b8035056640f416783670f020b34164805f0f5e1da45b6809700c206044ea80350bee192c8548367059a0b2402f878116da0b3c04b80610302060c01a85f709621ebc3b489d50e66084414e84a504be0f7419e80b2812f0b34164805f16da0d9c3c087af05660afc0e883cf09de) (ReplayFast.packedGroup 6 0xe02093c367059e0f8c264878122121a7491594d91aaa06740a9812715590676915909104d258920c8c367059e0f8c264922b21220584237918d13f50416884836d03221e040824191800a44b42dc82890cda062e1b6800522121e04170818b0bea0e3a082c2e10209062e3c0827681db03b45b041858f820d320b1d03b03e5056ea848db482ab26f432840f5897a03d2050c7370141013602681628177024c05d414397420a8206dc6bb01b5043e1dd810e816f1d3405b40078bd6001a09fc3db00520f7209ec0cb145104ee1998142824b0e840f0411b8f6e1a4208cc6ed0ced045e1ca84ce81eb03642ac40ef937a0dea034c781221245dc092854d02b6009c50989cc80530f3c034802901c60f5c0ea922b02a63b02034c3d5001e00a407183d7079e01a407a85c51a3e0d1407788651c5a04641c1829b282202f422286f308da13dc2c18117143904661eb83d501c600a44328e2d00d20f3c42e8b7d2c3a03d42e280ef001e04643ee836a8233060c2cc917325b607d480c41179f720bdc7c040f580d20f541eb83cf10ba410401480e307ae01a41e783d510ca38b4915811101df4e84819818a81cf311c56640c1abee29da034c153005249a202fc3eb160500a603480ef01ce0afc0e883d507ae0f3c8bb802900be111427b8a1d17fa310a034c2bf03a20f5c1e787bf08fe1e1c07a822f0b8a0404309405f859e0f3c1eb83d503a20afc07380ef00be00a403482c90a5a030407a80e304e609848bb800f022e1ccc42e862b1ade17bc2f68611100e0dc485580ad29d2009427682150822190422b4117a082201a060c27322ee0d1431581011ade0d0c08b85ed0f16189c34180c0822f17bc1a18101068a4fdc1a387472c2e184a07ac78701e90406398828a81df0f541e7903880d300a407383d500d24db41ea80e7005201a40e89177068616b40c184f480d304440348038805307440739177057e0f541eb83cf046a00a485480ef01ea0404088c807001d04061b5800e81eb11fc8288c6d1d8103be93d83710e7223c2014c0e7057e07441ea80e307ae0f3c398878d0f161e1c5ea834523c24e0c86b861f208209ac07783430222111427b800f1f723e447938ddf1d46087417c802881df03bc22284f71fd503be4038c9a81cf0afc1ea83d7079e164c4bc82b706221e2c5ea40d182d605a459840cd81523c6c0dc8e3481833f148238d3d06a502a60548d8708b902a60548f30816b12cc30b80db09b502a60548eef01ae0ee4059cb2b017902a67778d071f25029605a852c81471dfc00a87ae81431cfc23d404788aa320a014c0ef03224c7200ecc790b69003e0078d53003a38e406380c1018a3f5c6ed8f9b1fba028c7ed401d9aa611740078ddb019a039c7eb400f803a00a4059916d001e3ecc05080471c71003e0688029014a575c00e8fd90aa202cc7eb843d001e3b9474f80ed00620d440ce8b12814b003c77280291fb202cc05285211faa147c00e8fdd015245b2052c00f1dca034474f8817001e3b940688e9f027a03b40148fd9003a174c0598fd7087a3f7408c811b05e6098c3c780a50acd02ce0508e39003a174c0148fd9001e3b940688e9f027a040407a8fd50a420a540da8fdd01ca3c8408b95d7089602cc09f8fdb1bb607a40c241178142003c0148fd91dca03d47ea852101a23a7c080829501ca3f7400e85d301da04f4021811701663f4c26a8889110e20644578119023607fc2b3411780624a243c781d8820300a47ec84331faa03d62548fdc814302847ee40b38896045a050c0291fb2028421e81008143007401484bb1faa12c47eb916d1fb6028404693970b2e45cc85a801b2381028606b80291fb2003c772852101a23a7c09e80311aa63c847628ddb014202cc2278fdf18ce03d40ce40b3814200740148fd901a23a7c0078ee5022e03b409e80310086064404093fb01660f9409d4117842e06740af8048816700c4405947a814300a40078ee501a23a7c09e8fd32bae11dc0d1401d80523f640078ee5003a3f742908fd5016612ec05040b380523f640078ee50a423f540f58fdc814302cc00e851f0052003c7ee81171c723f6477285211faa02840688e9f027a354c0238fb30d623df40da81bb1e423f34a3f8c4f17ce1b7c132907711fd045e0078294808f003c77281bb022d007600e80b3001e011c1078294808f034474f8fdb1fba178c70281e9008d0076059801d001e3b940688e9f01da00c47d98b1300523f640078ee501a23a7c09e819d2bae1594052c823115d00760148fd9001e3b940688e9f01da04f402c843d087211040528fd71fa63f7c00e850b1f6604bc414882510de20640aa91551f3a157c1ab4155a86635142448c4e822f0f347e640b380523f640688e9f1fb6003c77280ed02aa045c17980b30212178c7ee40b3805202ca0aac0d102aa3a7c00788171dc905560078ee500523f642908fd51fba147c0aa80a91ea503d611483d71f3502a60078ee5097638e40da81bb1e423f34a3f8fda814300a47ec800f1dca14847ea851f01a2575c2a980a1015203d20aac1c300523f640078ee50a423f547ee84bb052902867ee83431fb500a60aa80291ea602842e9800f1dca034474f813d0062010c14a81a90362083c7908fcd1522015c10891210052003c0e28fd71fba0a5421881c0805300a40aa42118436))))) (q (q (q (ReplayFast.packedGroup 6 0x17c167936d015e18943de93e900d603841d6844d21ba008c03c940c815f0eb402f8305059e174c1b8841524560d8c1f1405f8ba6588c00184732152033417a805f16b20eb436e950906e21234131879f160630ac5dc82dd072a0ffc3fb816908223c5c7e794131d2d017e001962321520334a8483ad06e2003c02f8b1f072a2b6a02fc4732b5a017c1ca8b4a80cb150422c84748007588c25b8003213e02bca6f8c2a800742a40329623161a033c59a80d12c0a000a068d0a9019e2cd451780cd168230b458f40cf89a642a48ce82f501e228ba032d6232152033417a87bd00ca0c14068800309a61dc40ad82cf04c6581cace8183041a2b9479b87f7022a07247998e651e0e10ec067415b860a000c1018a5481a3019418280d100062e345ba40d18aae0194182816915a20e543de8b7703920c5412083af06920a9a032c4b7019a0bd40328a7501a200141d5919d0fc230045dc8c2d0ee1034653a82f500063004b0384d304c5033617a87bd02b64d1c854815f075a42ac0b6826301a2060c0668503180503361a980cd02ca3c7402a82f91e25059606693cf1cc9057e0af815b85ea05cc0ad90a9032605cc17a816505e6061a0b2c2f516364db42d680d103060d0c1a982d702c9064e22382f502e6064c1d6950924f60dc41a9873702da098c8548b1b16160b745a3811508220ffc2eb93ab1d51064e17a90a9166105ce0b682f5075a5424007839506a505b617a854282cb0454732415f875a493a0add0a9145504ee0148056825300d4866412588ba39fa091c35d079a074c1e98029001e42a455983632156156c0ad92d707060cc41558d5d08890416aef849b0209044607f8b8702a606b2066c16b033101560af805481170be47168070810f10f465e8115283502161cd81a080ab0d9c01483d30072022c5f3836304d20f345b180dd010e1ab4066805508121b7c092931503fa52f408881830b3a42ac04289bd0ee604ec0d8819c80ab1b7c32294a902da060c02a838a82231b7c8548e290be5033601c808b16c62f9c1b182e681170d9c01c960f07a6022c1318343189d022e1b1962107a600a40ad90a90221021601c89bd07a60f34014845d02e64e5a01cc03901ba38141b181c10246142c24586a9019a117404280d508c204a40458e0a819b0f340668331070503360e083d3079a413c0888029079a0aac0e0904f03460f3401c8e0503820f4cb10808b019a3f22091c1c1007205941b183d31c0a00a409183d3079a413c0c941c186c60f4c1b881c08327003c98387d51d0e064c631412381ba05dc17380ad0042048c6b74165807238141e9802902ca1c6c94d82d5046e4b2a0b2c0391c0a00a406e83d3047e142c26e848b0d5219f40b285e31845070601c8e0501ba0f4c85581c11c2e02b20b2c0dd1c16059401181fd259507061e980290f7a00e48558dd1015906c64de802917ce512422e90ab049e092c0d1cd5d0edd00e61e9800f07a6435c1b180291b92056c01c8806833b0f4c00741918306023481e810702fd05ce12582830d4e05ca0c5d0471f0e117a0b7c5ed01bd0596a9382f0826f341c73f41298d721abc26b84be81b3036481991d0824f03e411d89b482330d0c9b6410599b20c52079c0070b4102fe0ba92970163418c055c91321860c32053c4d915b101c6b118a1c80db0bac1fe406987fe0fe4958402ba94e01b4034802b059e1b4c8a68aa880d300ac85481bf0ba60b3c17a86d3228a029c03483af016201c41c9844501562a5c0b481c9048102ae16786d3228a029c05580b1a94e2a0a038c071215206fc1cb800e80d30b3c3699145014e0d9c03483e0815742a40df94a7088a05a40e48117022a2a62053d10906ce1e0494182e1061216e40c5407ba5060b841d4830880e30bd4a538aba80d31b4c1678367027e01c4034406da2121642015c12706ce041416782890da64514038802b09920f24034c75b02a61e0463681d501460374169810080570b3c369914d020a049c03882cf051201ec1b383e10da6451485494d905ea02c4159802b05ba168c98a81fd042a273442180ff0786355a015c36701620acc0828127059e0a2403d90a905ea01a401586bd04fa16eca4d85a701fe0f0a015c3670162049c0828289294e0b3c038806920b21c341f0833d0f6619fc15981f92c3a0ebc36990a929b21e0417a878f073a04d429e8137076e00ac0fe8d5701c202ac053867d12460fc4016402b817e1d441c986fd0056079498a840f03ce09d403685bb19d6081c50e82d911ea21cc43082ff0552015a034c7b30cfe1b4c4e6806902ca0462058c105024e01c4167807b0da6451485483670f02529c17a843b002a15f40ab80f304fa0e742dd949b016103ce0938015020a01c4167828900f610ec2be815700b61b4c8a290a906ce53643c0910905ba02c4079834b042a078c67d865881e74bbc05b8e5f1aad02c683f825105d60d2a03dc2cf06ce0f8403886d32152529c17a807b229a060c3699145221216d405881f90ac240748b1834f076e41fc1b440b1802a108c2e88e5480f70b3c884878328aa1962038d0a906ce1e0488482cf0dfa01e403880750d0202c4263871b28aa2c0400a81790afa05bc2e9807b0b4204a47b58d2f1f8203cc7d441278322041414483670f6652ac16783e3099248ac84881270e1e039457489cd120e) (ReplayFast.packedGroup 6 0x242025c3cd021a00a40b1818a8073407402980af02e6119405b802901ae1b7c0258038816f02cc0138a1a81670f241e980b303aa054c80e8de500a502ce05b806f016601bc1e480d9024203f40298f9281b3035c06c873f00a614da06cc0dd07a60f241d080191dde3f8c02940b780064072059c1390206014c80e4027815e014c39b87450e7e05cc232802706fe00a405980dd012102ce00180af00a61cdc3a2873f0c2605cc2328ae7016d02461e18ebe80971acc3a2845d07923afa01cc73f0e8a1cdc2038091032e012a00bc3d100720a8c2f783a9002d00e6007845d072600e46288039072602cc06c808d01f205fc1ec8a9f20e1036604680f9072603640bf40b3811a03e44dd403988ba37ac06b82a3063a25bc014819b008600bc0ca80a90bde00e478a8f2f1d7a015c79a814f044e10f48e28289016500e60ac835d0071066e683845d033625bc6d881951d91066e683845d1b5e066c76b418d99f233740c68c6083171c6c3d9818a831f035c1c680bc82df1ccc0518d18816f16a405b949e8283341c758413d821a0c7400a8d40824706dc77c410d863a4a9a072c23904b1038e07280e281df010c01781410279038e07180d71a95037e2838bb5030a40ec3c6808d0d9a04b407740d1821a13ca060c0af20390276461891f0945025e2e784c4803f39242ea8e468033007c00c401d803e007400c4047803e00640238a77003b491c00e40478f1e1bf4002801f00320ea4a6d80c10aba0d74716878d06de060c6718f3d2aae11ea00fd623012e29d40238a770346007c5218a0129b6030200fc01f012f0b3caf386d32c46147c04b824b0b5e0e741c84097888a00fc0389623006605c40d1401fac4629d4038801f2c46068c01e8032803f588c0fa80710346011c53b8753088a4c9c537801f0b19011e02396230a3e025c2e88390812f588c0d180330f761f040158a7500f601c416c9491007a2464222932714de0e8c521407b8f020d9c03d405d85ba519c1904047ac46068c04e84c914ea1b0c0e981d10246147c019805d148601c40fa827114aa011c0b780970b562db43b48a350c9a14ca023c46b0f02528481e874d16020acc023834a813b00acb1181a314ea1b0c019836700ba290c038809d04e2295204ec7810346037c2df91fd207a55cc29785f9146a1d3458081670aee15e42758c83221e294202ec78106ce00141d48981250615dc02e403f81a2260200ec77f000a4a0c1b082e10aba0054184801d1b0d00ce01981092c6228ba019ca2f013a28bc0199027144500ce10481bd145628bc2a386c3040e174c84c891b007e00cc00c403f91aa238c37b85cf031e1dec3ba803e837b28ac51785d30a8e11ac2308a23143e223426680190d1e06f2104c03b145d081e2a3875d1441080e0b9903e83e31e2c00287c108f506d603883930921034e59b8bd92a41007e36187750ca61b8c8ad801f1236246406988e310c22314abf956f187a55d4022821b0862053c8e28ae3125505e60bc81b50d86067a0dac1b5215207c4007819f07322d6a0f8d0a907520d4c0cf95e916b506d655c81798a521e1c1dd8cd104c61faa0a4c1830825044e45d87f9094503561b38b6d2c3a07e49c48101046609fa056c4872031025e0b7961c80d33cec77c81b51c9d00967778e7d01ba02b401280d5062e35bc13a826f00ae3ce475b8e4d1f0600c40628221040605e403490170292244440095df108e104430581f080d339f475b8d6f1dde09d47c1820304de015c11080d51c9a031401880dd015a009418b827b2a963fdc04b8451087611548068df1203e18a43078ba716f2044c03440979cfa35bc04b901c82f310b42058ff7087210dc0bc420385e60bec02a8fc282f340340bc901680b30154091400d80b20be46a7856300190146028820883ff05742414003800613ea00bc003002d07de001866283eb000c55941f380060ac20f5c00316a50796001880683c7000c3ea41e1800624fa029c00300a5077e0018b4883b3000caa241c580062a020e0c00314e506c60018bbe835b000c60e41a3800629e20cfc003188106760018aba8333000c5f2419380062f7a0c3c003187d05ce00185ba82db000c2db412d80061dca065c0cb2249031e71f80c71fc103461d482b701a21acc1d4830f058e05645ff9269181d03461d481f7056e04b40ac950701a2219a019c7530eee1554019909882cb11c4a8a415f87da00b2025c027080e055412b82530095056e3d184a080fb01f423585a0804f009c010849d009501b61ae806c82330d74170878b0772557a053c5bf077240fc81d878d23c6001caa082cb2362023405c80a681e325847b740e18f961f3439087230d2a1a6c1be40d188a6039402440cf8b321a5a00fc6c3003d033619782b6817714ac18d40098012280a057c0030b69020e02a813e80db0ee409f405f809e17da001d62300be54240018a6124f61cdc3b691990105000e02f9623148642a4066950900e21d6405780030d8a1ef426695ad10fa29a453786d50eda01b422286c5099a21f453795ad14d228bc27b95b114aa302c526958d17d6232a036c6f30f1602ec1dc90792046084c213819f00d902be02f962314ea542402f9623000611cc13c81df0105017e057936d0b5a588c02f90a90721017e02f962305ea04643b840af843e017e00184730ba6)) (q (ReplayFast.packedGroup 6 0xdc5f08b5914ea014c581879f09fe00b43ae807b0a32153c16c806b08be00dc0218169022e070c0e6839900c60194159800b062501ee16c8399113e228482989190672276a035c4ff0eee2e24452811a80cb0d9c523845f193a29ea031d555003d014e3e0805300f6117a029c03717c200b45ac8a7505c2571448c88a1118a0ea40694037805a014c01b875d14ea0184170835d153e2d64031802d073224748ad933d15d5018e53a816b179901860168b03008a2cea029c78d006e010c60085c30aba04cc3cf8eb8808b05d4138839705b21a54349837d10f2544200fc01f07c500de01b80438212554c0b4802d01361d740218aa5048a0ec41484043a0ca305a016c02d0086515c0c340438776061a016c187077633440c98787192607dc01681c101a208b402184e7015a112421f40438776334464984f8805b061c1dd8cd1021e324cb1082630381008e7a78e3703663f2a010c6f700c9007e004813e802303fc0838d1f068a2174176400d8ade04a2005c007207900260058009130e2a44059833d046a024402283c7001e00a4008801f19fe349c6718d8d1afe087400684b1194e35d419785d50b86042200fc029016608d4004800b1522261c008809104da023c05a85fb146e0422008c02102ae507ca8a8c97207615b4060400b80160ecc0048157016608d41b28091059a149405b84c080170114014800b00120f1c00780910796341c0458e78801b0be491d400b878e003c02280910796002c085808a80170024006800b028100360228009067a08746838e848017002c0d580c300520c5c00680111cd23ae41d9800901fe01140a580b3046a02441e383cb1c5a007c0e786a51d6e165c6c1818903fa094404a84af1971007e41e883f10d6503c1ac88151d521e3c75d82cf25d100466838008801b33fc0d589bd19c5002e02280291c46052c18b8009016608d404883c7001e0b341358ac51b320cf4715821d0016390c6848e49002237e417c8463001a4b9c2af90a280233214197853b01ed002e02280b300120cf4715821d04d636640148ac5059e388c0a58091078e003c0058df905f24b9c434831708c60d6c21a842f0f1e39449748e40801702cc1358d99005e00a456280451c46052c64283170012024419a8151067a39247158433043a002c8908e510302007a004c0b3046a024402283c7001e00a424c82bf059a09ac136825d0046010c0988011035e00b407a8009158a39fc0308d3b005e08ac03181dd17aa03b402980f900d6390c21a909328361e54179951f1c9101ae320809502bd018e115802f008612647f980ed00a6002c72180631c921104481406382ba1492005c02f119a5064407800a805b3214548830a8013008c00881af00520b3415f813101660974136826b008a126404883c7001e03d45628e7f00c200b47f9821d01da014c03180931c92390c10e802f008610cc2908d9110060022016c1dd067e106414e83b30c39004601482cd057e04c401180b304da09ac0228499046a02441e3800f19fe372c07a802f158a39fc711807f013e203c43f881b104e306c73c802d1ee2018c7b4806b025e00440498f630866264c20f821d0c5a2f547a04093897203e4136838880d733fc8e984b9096a160a031c45500d500b6021822b1a06152c7b381ff1ed1008e0148ed9016609ac6d880c9005e331413682cd057e011424c8091078e003c09880f5062e382403f809f101e2034435883b039e008c0ee8edf043a018a011c3c7001e01140488029016609b466282cd057e04c407a8e7f04d636c476c80c91c1201fc04f880f103603640118093005a11a42c140d981d603e45798e58812700a402284991db20244059826b1b6203241368cc5059a0afc09880f51c1201fc04f880d1076073c407886b062e00bc1e380d9001d008e014804509323b6404880b304d636c4064826d198a0b3415f813101ea382403f809f101a20ec0e7880f10d639fc18b802f078e003c011809301b30364031c803085a018c1aa835905f2158c72c815d1de50366115821d1df60a7476f40b3876602cc1e380a3877607d40074091878e00a404881cb18a2028c09b40b3878e164a048c091078e00a40598343111e218c1d9823a81670ecc01483c7012214bc0c194131b2e218c2d58b4481232a441e380290122365c43181e901660ecc31540b38052258a048c3b31a0e03e454883c7001e00a45e18183064a165c4b14045879600a402282a51a0e02ca022c3cb008a374c0148f4b014638cc0d580911e29028e14f93f681230f2c0148fc5016601146e980ff12723f0a022c3cb00523d2c01780c9012202cc7e280d900520f2c1dd8f4b0166028c19e80451f15036629883b3003102de2988018808b01142e98f4b19223efc7e18fc5096212a47198fbb035610cc78a85970ba2147c09a81811f8e1a84317842081673b8c7a581c703522a4478a4091879600a47a580c90146073c41d880d0121028e6a4814d1de23ad419a8fbe81234fcc04f8f1500fe2a44719406b82ba018a029c3f71cf1012e326865b2b2d007e00f8e2280732e1c8124027802a0f4c848922b0ad6028a001c0b30006054c0ea80d70072009c7f38e4b03723cda01cc003065a4244915815304d2341c059802912a5000e0599091005202dc80e8053015e000c0b9874506fe143c01c804b00d6) (q (ReplayFast.packedGroup 6 0x432a803c804b005c01e8001002607bc0c14017a756004a000c26f00ae004c4de81830c561174133827b002e0f1401289630002397c98a803d0056142436d84af0b7e41ac2438781121a0d2a015c013137a18ac22e826704de09ec06e8962804b004c4de845d0c56258c01281af002618ac0c185971ded009600989bd08ba18ac0c189630b2e393200bc013137a117431589a0802700ac0128013007602bc00b402b804a005c009803525522cb401e4017804a004c00b803d1b1a117419b90591cf9004e00983431b0e005c22e803d00260d0c0128d9b1cf9004e00b8071004a00f40099059024a121c39d87451a3200542a484bb122d004e0158017004a00f40098e7c805701c401e8487005601c401e84870f1e005c1378275004a27c473e80af0f82165422e81a719ca39fc0eb806307c21c343f280571b420c5c3788031044e13440e48e79196a3cfc1618800806300dc0d64017807a009466f9059004a39fc012803d002e1f046c3818d068602ba00bc025007a00c46f380170ae900c6012803d1e62009401e8cdf06862eec8bb806f00a602f2012c09500ca009401e80550386011404e8f131e3a384c0208029027a0c1c7868f3303760a3c11380c51d8e0ae482c815310b239940bb8031028a3cb204ec045001e025401283c901333fac0dc8e4e812b009404a8d8d08b90256012803d279e13d2032d01d004b02542f385e90686170c03883c90052074c0e880990142496c700802509de1e0406a4025807a02542e180710792026401485e901420e0c1a190591c02334404e925b03a2074c2f3813b004a40340bc8f8f0e0227246ae8545037e2a840328f35077e07ca050c03d012a0d0c054409d8b7e025204cc02901e90256038803d04c600ac01e8055027a098c0fc82b302de0254848922b005202643bf80270b922f8c37990bd0852378c057832302a62ba405482691b86130a04cc13d0f660acc0b783c91926424491585d1023a11ac04c961f172d026609e81f90792424491586f30cd6069c0b986df0d464e2457484970985025601e826300aa01c41e4813d02de0acc04a80d7131a12ec2868d5b02e6047204ac3c90052496a041c083007901c60078045ac4607d201dc03d06022cb201bc09b007600dc5f8803d03c22bbc3af8b4102d20b6402283af07622aa499382bf182201c48ad8919123a218441880d9012a1b7c2d8811501be06940f3809911f50256038915b1236238c04a877904961f0423586fb0fae0ab4ac18c0c812b080c5e940718d861b2c0508b76808b05a416f8695052100de01b81e1008a464401e816b015a1b0c544891321860a042c58b210e420efa01bc03d039201142c3818302d600dc1cd8f0b001e0f246498374806f00f40228071015a044c46490f30996027441b81c902d602545448abd1226118486182811582515c90f803680e300f4022816b073202b43618851157d011601e816b03ca0114038809581622a22038c1e5168201c45664045808a2b3401e81e5168201c663f8b1e808b00f40f28045017e00ac1a94045805600f40f28263017e1d7c16c8587030605ac56e899d19ba3cdc1688b83012a1204070403d814e00f452a803300e202ac01e80448157068c01ec03d0159029e01e8019014e17240d1878501a1029e0388033007a05c406c8444807b00cc03880ab01ee029c01e844501fa1f0428640fd84060062053c0f7015601c400c8033007a029c22240f78156006473081a2808b011452140ab80e200cc00c80ab01ee0e5c6d2803d122611148619053061a46b452a40f78066060c0ec8f3a81570064055800f0b9e07d2055c03300e200641c985cf2b3a068c52a90630156369206fc39b03b5023e047896681b3092c06c400b81be002a013c6fd004d038e071800a807f00fc005402b8056002a07ad5e7001503ce0c2800a81db0d2400540eb8286002a070cb43001503761a7800a81b3197400540d1a196002a064c5730015030e508800a816f1bf449a40b58dfa20aa059d4df001502b6a53800a8143144c005409f8dfa4e7a04bcbb500150256278800a81271bf497440918dfa1a2a047c6690015022e338800a810b19bc005407f8d9a002a03dc6fd0d0501ae274800a80cf1c6c00540658eb21d4c0e240638f42056a030c50f01e5010e2c48066806f1bdc04b402d8e8a0282009c00703d5002e854800b163200dc0ba8043005a004c070404380c200b40218397073206d2030c02d248a010e854839316b212440f14037806e018400580430016157456b802d00c62ee48d581711529018e00585cb17710186005820c806f002c106800b006e58ac5dc4037801600dc5dc4043a1522c6201bc00b006e00ec27c8a3e806f002c170835d008600ec08782b5065e0c7c01b8a3e80872ee4005d62300860aecb11800b0f3a588c53a8063021601841ae83a91c59018e021802d07320184b11800b0eba31f40d08c01105e22845d5855d17c101860219623005a002c5818a750f3e07240b4811680a714340b94043a152588c5ac4037845a0342005c00b2c62010a005c00b006e014c1d48a9f14ea3004016814916b1014e0058061180100de016800b180200dc5f080430686001c0e685ed03be070c53a816b0502230c4608833123a014c581879f0109014e53a8029005a0ea40fd90a91856497c5ac400ba152) (ReplayFast.packedGroup 5 0x96013802a8007000c1d98003005e341c01280270001000e0178d8d1a0e000c018845d09e900c604c8f3a8007000c66880251e7600cc0188098805f3cec0918feb004a0f240078069004a0f347e280250052015c01b814f12fe3cec1138039005e02040ca80cb087a10cc8e6900e8073363422e8dea806f0094001831d203100ce000803300321574ace4031a1be063a013c3c9056d00966c680030a5e00941608337004e00ae1d98000804f055c00280bb0682193a012c3d108ba000c013800719d60094001800700bd009e012845d0006145c66f804e804b0084012845d19d62a7c00c40259ef2000c01a800502ca0d04143400380060302011c16d1b0d000e0018f7908d616a4283824d000200240664021a152000200ed0a92506000200ad3f702ae474493f80ff1eee4e5ca638535003a589c0ab927f0a6a2c5405d852b23c240dc82c805b206e00542338051025a03ac02780b71bf9007635986bd01b612fa00bc5bf0a5e096c6d5813080130ea40044013a6760ee4170838f0b25004600e800080130e84000c00100120f2405140098026000401e8055262a060c4de8029001204f400b85970b3600442d58007004203b4125951700461f5c05a818a8047074c504402199a200a4b07805500423fac0738023022a0094486863b0c723e52012ce8700cd00869cb8be719a2074c0e885d3027a00a4b0780550386059c1a28b87064e147ca2f833b0042039c0118115008606fc08b819c80472a641d88b1e804300844df8217062e3ee47f28fe1018e3a8c0a380868023004c00089bd002e05cc28686df245600f402a80230de600440aa40238002002400b8173007a004c4de850d245642440c193152a8201542cb939700462ba4a85402381664244915813d005213042a086b30de6110c0138091031500864298066802f000400993150306005c0c880230b8600e200bc0010012004c98a8183007a005c2438021004740945c380ff0a0e0ba2010c1832c4e11ac08385a0802f0004004813d007a0154009931503060acc0fc801705d203fca4940178002424491580170962022200bc013000226f400b811108ba409200bc0090026060c2cf8001027a4244b0795411bc2102c08240098106000600480132a82060c011801726f61fb400082bf298e0082000c00100120f7a00bc03d00260004004802303ca005a011c0010026060c01e859718b2007a00bc9bd0046589c22e80f905dd00260008013030600f40048017275603ea00bc0130476060c00485970002218c01e4009802626f4004862b08ba258a004c009000200f46cb800100264c5408f807529c6049a000c025002e)))) (q (q (ReplayFast.packedGroup 4 0x1bcc002809f00f63e1a002c00500b22172013c0150036003400b81d10b7e11ac003806109ae40f43a68bd080371bec00a800b005e11ac2df801b00e601dc03c84e50bba28244df851700523e1a00dc6fb005e16fc00d903d00fa143c000817f02321ed200dc02f0b7e001c16580b90772136400d8b870149006e01a943101e10056006802f08d616fc2ae903f23c60004003817d02f6080409680150df609541bc86212a01005600083b3000e00549cb80590a5a03a41058100802b00d40788015082d002e04b80c300d600bc00685bf01e6002c355807f0036145c9cb80e3006200a40338805004e545c1da805c806316fc035801b03a2145a00dc00d0016030c03585bf0036186c0b085f88037025c017800d001636ac8e887c100d6030c046859901e601fc6d3812d00360a7c2df85ed0c4603c200dc067019218f4213801b07f900be2df8002801b16fc0018021000a44b401985770af216fc01b8001001a001c018922500990036235802f001a00cc3d187a10f8215e401b80010c9e16fc2fc859908360e1c07840378b7e00cca09802f0f8200dc06785f8806f00cc00381ed207a1d346124033805e00d42df85f6806313ac26b8c8301c900be85480010aba16fc0018b870b7e000c4b7933b079246e2015c1830005009e04580850091) (ReplayFast.packedGroup 3 0x121c0008015001e0e642c994db16b6012c0f3960b1695005601f80008023121c000855d05c2026c0cf819920c2232c45088c501a606c2006cfc51bd63be48079019087a03ba005c31d03a60d0c2e18e010b82024c24d8cd90b4a149a003d0a9003246440d1800b015a42a4000800714de002c0478a6900020044326800c8023001c53792770031001e854800129b6001c85480010c5a29a43cc800d840a2602005c00b21520062005d0a9000246440234007a1520042002d63100360054006802f002e25bc0128005000e009c39f903c800b002c00a801b001a005c0e9802f170e00a49cb85bf2c6611ac2a0870b1412)) (q (ReplayFast.packedGroup 2 0x43400482b71a0e05640f8918d10ca2ffc014835d0002062c02b80b7001900060028021153e00242488000800b00140108a9f001e002403685c3019a0d0c0c1800b27ee04aa005c021153e004418e800f003a00242e180cd00520adc0ac859301ea17a4014800a802300241ae801e801f001401540018022) (q (ReplayFast.packedGroup 1 0x12440028bff231a00040c180030ba200b418d86a70d72008c057849e800300840088009056e05641ae81f11a0e00043c080128003001401080110aba) (ReplayFast.packedGroup 0 0x380210022002415b8159153e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30874 : (runProg 6 (evenMask 217) (s30874,get4 s30874 0) p30874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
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
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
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
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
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
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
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
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h47 h63 h64 h78 h79 h86 h91 h96 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30874 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3352,(R (R Z7822 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z924,(R Z4772 u78 78),Z924,Z924⟩,⟨Z1734,(R Z5834 u63 63),Z1734,Z1734⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6909,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z180 1),Z3633,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1125 86),Z5206,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1952,Z6094,Z1952,Z1952⟩,⟨Z2710,Z7095,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z427 65),Z3854,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1311,Z5413,Z1311,Z1311⟩,⟨(R u57 Z2089 57),Z6350,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2875,Z7299,Z2875,Z2875⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4418 u63 63),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1476,(R Z5704 u63 63),Z1476,Z1476⟩,⟨(R Z2292 u106 106),(R (R Z6690 u46 46) u47 47),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7538 u64 64) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3420,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R (R Z4816 u78 78) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1790 u39 39),Z5854,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2604,(R Z6943 u47 47),Z2604,Z2604⟩⟩,⟨⟨Z250,Z3710,Z250,Z250⟩,⟨Z1165,(R Z5291 u63 63),Z1165,Z1165⟩,⟨Z1975,(R Z6158 u47 47),Z1975,Z1975⟩,⟨(R u53 Z2736 53),(R Z7141 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3881,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1339,Z5552,Z1339,Z1339⟩,⟨Z2198,Z6430,Z2198,Z2198⟩,⟨(R u57 Z2917 57),(R (R Z7361 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4586 u63 63) u106 106),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z5772 u106 106),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2342,Z6737,Z2342,Z2342⟩,⟨Z3086,(R (R Z7666 u64 64) u128 128),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3488,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1018,(R (R Z4865 u78 78) u106 106),Z1018,Z1018⟩,⟨(R u4 Z1838 4),(R Z5872 u63 63),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2658,(R (R Z7015 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨(R u4 Z335 4),Z3739,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u86 Z1212 86),Z5331,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u103 Z2025 103),Z6226,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2754 53),Z7180,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4036 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1386 91),(R Z5571 u63 63),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2235,Z6514,Z2235,Z2235⟩,⟨(R u121 Z2938 121),(R (R Z7422 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4652,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨Z1594,Z5789,Z1594,Z1594⟩,⟨Z2430,Z6783,Z2430,Z2430⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7727 u46 46) u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3566,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1105 86),(R (R Z4888 u63 63) u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6020 u47 47),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2681,Z7059,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z373 68),Z3787,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5389 u63 63),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u103 Z2059 103),(R (R Z6290 u64 64) u128 128),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2806,(R (R Z7237 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z590 68),(R Z4252 u63 63),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1424 91),(R Z5665 u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2258,Z6634,Z2258,Z2258⟩,⟨(R u57 Z2954 57),(R (R Z7467 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4705 u63 63),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5813 u63 63),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2482,Z6861,Z2482,Z2482⟩,⟨Z3209,(R (R Z7786 u64 64) u128 128),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3359,(R (R Z7832 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R Z942 u27 27),(R Z4777 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1750,Z5839,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6916 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z207 65),Z3644,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1129,(R Z5248 u106 106),Z1129,Z1129⟩,⟨Z1961,Z6106,Z1961,Z1961⟩,⟨Z2716,(R (R Z7117 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨Z436,Z3861,Z436,Z436⟩,⟨Z1325,Z5523,Z1325,Z1325⟩,⟨(R u121 Z2123 121),Z6366,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2883 u64 64),Z7305,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z651 u79 79),Z4498,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1487,(R Z5755 u106 106),Z1487,Z1487⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6702 u47 47),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u121 Z3039 121),(R (R Z7577 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3428,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R Z4822 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z1808 103),Z5858,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2609,(R Z6967 u46 46),Z2609,Z2609⟩⟩,⟨⟨(R u86 Z264 86),Z3716,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1175,(R Z5297 u63 63),Z1175,Z1175⟩,⟨(R u103 Z2008 103),Z6170,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2740 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z493,(R Z3988 u78 78),Z493,Z493⟩,⟨(R u91 Z1370 91),(R Z5558 u63 63),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2216,Z6450,Z2216,Z2216⟩,⟨(R u57 Z2922 57),(R (R Z7376 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4596,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z5776 u106 106),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2347,(R Z6745 u47 47),Z2347,Z2347⟩,⟨Z3098,(R (R Z7682 u46 46) u47 47),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3498,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4873 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1854 68),Z5966,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2662,(R (R Z7030 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u4 Z345 4),Z3759,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z5336,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R u103 Z2029 103),Z6236,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2759 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4044 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1390 91),Z5575,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2239,(R (R Z6532 u64 64) u128 128),Z2239,Z2239⟩,⟨(R u121 Z2942 121),(R Z7440 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4671 u63 63),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u96 Z1635 96),(R Z5795 u63 63),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u103 Z2438 103),Z6791,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R Z3180 u64 64),(R Z7737 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3582,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1113 86),(R (R Z4893 u63 63) u78 78),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6036,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2693,(R (R Z7067 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨Z384,Z3806,Z384,Z384⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5399,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u103 Z2064 103),Z6302,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2833 117),(R Z7261 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 Z602 15),Z4278,(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u91 Z1430 91),Z5672,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2267,(R (R Z6650 u64 64) u128 128),Z2267,Z2267⟩,⟨(R u121 Z2974 121),(R (R Z7482 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z873,(R Z4717 u63 63),Z873,Z873⟩,⟨(R u65 Z1689 65),Z5818,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2489,Z2489⟩,⟨(R Z3259 u128 128),(R (R (R Z7793 u46 46) u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3376,(R (R Z7842 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u91 Z958 91),(R Z4781 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1763 u106 106),(R Z5846 u63 63),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2581,(R Z6928 u46 46),Z2581,Z2581⟩⟩,⟨⟨(R u65 Z214 65),Z3671,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1141,(R Z5270 u106 106),Z1141,Z1141⟩,⟨Z1966,Z6122,Z1966,Z1966⟩,⟨(R u53 Z2722 53),(R Z7124 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z452,Z3868,Z452,Z452⟩,⟨Z1330,(R Z5543 u106 106),Z1330,Z1330⟩,⟨Z2138,Z6394,Z2138,Z2138⟩,⟨Z2904,Z7343,Z2904,Z2904⟩⟩,⟨⟨Z657,(R Z4556 u106 106),Z657,Z657⟩,⟨Z1499,(R Z5759 u106 106),Z1499,Z1499⟩,⟨(R Z2321 u47 47),Z6716,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3060,(R (R Z7604 u64 64) u128 128),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3456,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4840 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1825 4),(R Z5862 u63 63),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2634,(R (R Z6981 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨(R u15 Z289 15),Z3726,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1179,(R Z5302 u63 63),Z1179,Z1179⟩,⟨(R u103 Z2012 103),Z6178,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2744 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u91 Z522 91),(R (R Z4010 u78 78) u106 106),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1375 91),Z5563,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2222,Z6474,Z2222,Z2222⟩,⟨(R u121 Z2930 121),(R Z7388 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4607,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1567 15),(R Z5780 u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2388,(R (R Z6763 u64 64) u128 128),Z2388,Z2388⟩,⟨Z3102,Z7688,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3540,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4877 u78 78),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u68 Z1862 68),Z5986,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2668,(R (R Z7036 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u4 Z352 4),Z3775,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u86 Z1224 86),(R Z5362 u63 63),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2047,Z6254,Z2047,Z2047⟩,⟨(R u117 Z2782 117),Z7195,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4048 u63 63) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1394,Z5579,Z1394,Z1394⟩,⟨Z2243,(R (R Z6566 u64 64) u128 128),Z2243,Z2243⟩,⟨Z2946,Z7451,Z2946,Z2946⟩⟩,⟨⟨(R u96 Z803 96),Z4679,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1643 96),Z5800,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2450 u79 79),Z6829,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7746,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3589,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1117 86),(R Z4898 u78 78),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u117 Z1917 117),Z6044,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2699,Z7077,Z2699,Z2699⟩⟩,⟨⟨(R u1 Z395 1),Z3828,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1280 121),Z5403,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2070,Z6326,Z2070,Z2070⟩,⟨(R u117 Z2843 117),(R (R Z7282 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z612 15),Z4298,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u96 Z1439 96),Z5678,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2275,Z6666,Z2275,Z2275⟩,⟨(R u121 Z2981 121),(R (R Z7488 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z890 u22 22),(R Z4726 u63 63),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1706,(R Z5822 u63 63),Z1706,Z1706⟩,⟨Z2498,Z6889,Z2498,Z2498⟩,⟨Z3319,(R (R Z7802 u64 64) u128 128),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R Z4792 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1779,Z5850,Z1779,Z1779⟩,⟨Z2599,Z6937,Z2599,Z2599⟩⟩,⟨⟨Z228,Z3691,Z228,Z228⟩,⟨Z1160,(R (R Z5276 u63 63) u106 106),Z1160,Z1160⟩,⟨Z1971,Z6146,Z1971,Z1971⟩,⟨(R u53 Z2729 53),(R Z7133 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z462,Z3876,Z462,Z462⟩,⟨Z1335,(R Z5547 u106 106),Z1335,Z1335⟩,⟨(R Z2159 u46 46),Z6414,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2909 u128 128),Z7357,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z664,(R Z4575 u106 106),Z664,Z664⟩,⟨Z1510,(R Z5766 u106 106),Z1510,Z1510⟩,⟨Z2328,(R (R Z6730 u64 64) u128 128),Z2328,Z2328⟩,⟨(R Z3074 u64 64),(R (R Z7642 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3469,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4860 u78 78) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),(R Z5868 u63 63),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2645,(R (R Z7000 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u103 Z317 103),Z3733,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5311 u63 63),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u103 Z2020 103),Z6210,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2749 117),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4018 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1379 91),Z5567,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2228,(R (R Z6492 u64 64) u128 128),Z2228,Z2228⟩,⟨(R u121 Z2934 121),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4619 u63 63),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z5785 u63 63) u106 106),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6775 u46 46),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7704 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3550,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),(R Z4884 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,Z6006,Z1871,Z1871⟩,⟨Z2675,(R (R Z7052 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u68 Z366 68),Z3782,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),(R Z5379 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2055 u39 39),(R Z6278 u46 46),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7201 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4226,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5583 u63 63),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2252,(R Z6590 u47 47),Z2252,Z2252⟩,⟨(R u57 Z2950 57),(R Z7458 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4690 u63 63),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 Z1653 96),Z5808,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6846,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R Z3205 u128 128),(R (R Z7762 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3596,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1121 86),(R (R Z4903 u63 63) u78 78),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z1945 u46 46),Z6078,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2704,(R (R Z7081 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z418 65),Z3835,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1300,Z5408,Z1300,Z1300⟩,⟨Z2076,(R Z6340 u47 47),Z2076,Z2076⟩,⟨(R u117 Z2847 117),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z619,(R Z4310 u63 63),Z619,Z619⟩,⟨Z1470,Z5694,Z1470,Z1470⟩,⟨Z2287,(R Z6678 u47 47),Z2287,Z2287⟩,⟨(R u57 Z3013 57),Z7522,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u86 Z903 86),(R Z4730 u63 63),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1723,Z5830,Z1723,Z1723⟩,⟨(R Z2504 u128 128),(R (R Z6900 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3331,(R Z7815 u47 47),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3353,(R (R Z7826 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z930,(R (R Z4774 u78 78) u106 106),Z930,Z930⟩,⟨Z1735,(R Z5836 u63 63),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6910,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z181 1),Z3635,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u86 Z1126 86),(R Z5207 u63 63),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1954,(R (R Z6098 u64 64) u128 128),Z1954,Z1954⟩,⟨Z2713,Z7098,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z428 65),Z3858,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1313,(R Z5414 u63 63),Z1313,Z1313⟩,⟨(R u57 Z2095 57),Z6354,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2878,Z7302,Z2878,Z2878⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4474 u106 106),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1479,(R Z5706 u63 63),Z1479,Z1479⟩,⟨Z2293,(R Z6694 u46 46),Z2293,Z2293⟩,⟨(R u121 Z3036 121),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3422,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R Z4818 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z1796 103),Z5855,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2606,(R (R Z6945 u64 64) u128 128),Z2606,Z2606⟩⟩,⟨⟨(R Z251 u22 22),Z3712,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1167,Z5292,Z1167,Z1167⟩,⟨Z1976,Z6162,Z1976,Z1976⟩,⟨(R u117 Z2737 117),(R (R Z7144 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z3970 u63 63),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1340,Z5553,Z1340,Z1340⟩,⟨(R Z2210 u47 47),Z6442,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2918 57),Z7365,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4587 u63 63) u106 106),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u96 Z1530 96),(R (R Z5773 u63 63) u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2344,Z6738,Z2344,Z2344⟩,⟨Z3092,(R (R Z7672 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3489,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,(R (R (R Z4867 u63 63) u78 78) u106 106),Z1023,Z1023⟩,⟨(R u68 Z1848 68),Z5954,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2659,(R (R Z7021 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u4 Z339 4),Z3741,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1213 96),Z5332,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u103 Z2026 103),(R (R Z6230 u64 64) u128 128),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2755 53),Z7183,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4038 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1387 91),Z5572,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2236,(R Z6522 u47 47),Z2236,Z2236⟩,⟨(R u121 Z2939 121),Z7428,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z758,Z4656,Z758,Z758⟩,⟨(R u91 Z1597 91),Z5790,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u103 Z2432 103),Z6787,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3569,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1107 86),(R Z4889 u78 78),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u117 Z1903 117),Z6022,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2683,(R Z7064 u46 46),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z377 68),Z3789,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1268 121),Z5390,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u103 Z2060 103),(R (R Z6292 u64 64) u128 128),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2807 53),(R (R Z7247 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z592 68),Z4266,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5667 u106 106),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2259,(R Z6638 u46 46),Z2259,Z2259⟩,⟨(R u57 Z2955 57),(R (R Z7473 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4706 u63 63),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5815 u63 63),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2484,(R (R Z6873 u64 64) u128 128),Z2484,Z2484⟩,⟨Z3254,Z7789,Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3372,(R (R Z7836 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u91 Z945 91),(R Z4778 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1760 u106 106),Z5840,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2560,Z6917,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z208 65),Z3645,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1134,Z5249,Z1134,Z1134⟩,⟨Z1963,Z6110,Z1963,Z1963⟩,⟨Z2717,Z7118,Z2717,Z2717⟩⟩,⟨⟨Z440,Z3862,Z440,Z440⟩,⟨Z1326,Z5529,Z1326,Z1326⟩,⟨(R u121 Z2125 121),Z6378,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2885 u64 64),(R (R Z7306 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z653,Z4502,Z653,Z653⟩,⟨Z1495,(R Z5756 u106 106),Z1495,Z1495⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R (R Z6706 u47 47) u64 64) u128 128),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7587 u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3430,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R Z4823 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1815,(R Z5859 u63 63),Z1815,Z1815⟩,⟨Z2611,(R (R Z6970 u64 64) u128 128),Z2611,Z2611⟩⟩,⟨⟨(R u86 Z270 86),Z3719,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1176,Z5298,Z1176,Z1176⟩,⟨(R u103 Z2009 103),Z6172,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2741 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u15 Z500 15),(R Z3993 u78 78),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u91 Z1372 91),Z5559,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2219,Z6462,Z2219,Z2219⟩,⟨(R u57 Z2927 57),(R (R Z7382 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4600,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1539 96),(R Z5777 u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2376,Z6746,Z2376,Z2376⟩,⟨(R Z3099 u128 128),(R (R (R Z7684 u46 46) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3500,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4874 u78 78),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u68 Z1857 68),Z5970,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2665,(R (R Z7031 u46 46) u47 47),Z2665,Z2665⟩⟩,⟨⟨(R u4 Z346 4),Z3760,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u86 Z1221 86),Z5337,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2030,Z6238,Z2030,Z2030⟩,⟨(R u53 Z2761 53),Z7191,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4045 u63 63) u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1391 91),(R Z5576 u63 63),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2240,Z6546,Z2240,Z2240⟩,⟨(R u121 Z2943 121),(R (R Z7443 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z771,(R Z4672 u63 63),Z771,Z771⟩,⟨(R u96 Z1637 96),Z5796,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2439,(R (R Z6792 u64 64) u128 128),Z2439,Z2439⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7738 u47 47),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3583,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1114 86),(R Z4894 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6038,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2694,Z7068,Z2694,Z2694⟩⟩,⟨⟨Z387,Z3823,Z387,Z387⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5400,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u103 Z2065 103),Z6306,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2834 117),(R (R Z7264 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u15 Z603 15),Z4282,(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u96 Z1432 96),Z5673,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2268,Z6654,Z2268,Z2268⟩,⟨(R u121 Z2976 121),(R (R Z7483 u46 46) u47 47),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z879,(R Z4718 u63 63),Z879,Z879⟩,⟨(R u65 Z1692 65),Z5819,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2491,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2491,Z2491⟩,⟨(R Z3260 u128 128),(R (R (R Z7795 u47 47) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,(R (R Z7843 u46 46) u47 47),(R u1 Z18 1)⟩,⟨(R u91 Z961 91),(R Z4782 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1764 u106 106),Z5847,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2582,(R Z6929 u47 47),Z2582,Z2582⟩⟩,⟨⟨(R u65 Z218 65),Z3675,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1146,(R Z5271 u106 106),Z1146,Z1146⟩,⟨Z1967,Z6126,Z1967,Z1967⟩,⟨(R u53 Z2724 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z453,Z3873,Z453,Z453⟩,⟨Z1331,(R Z5544 u106 106),Z1331,Z1331⟩,⟨Z2151,(R (R Z6398 u64 64) u128 128),Z2151,Z2151⟩,⟨(R Z2906 u128 128),(R Z7350 u47 47),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z658,(R Z4558 u106 106),Z658,Z658⟩,⟨Z1500,(R (R Z5760 u63 63) u106 106),Z1500,Z1500⟩,⟨Z2322,Z6719,Z2322,Z2322⟩,⟨Z3062,(R Z7619 u46 46),Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3458,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4845 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1827 4),Z5864,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2635,(R (R Z6991 u64 64) u128 128),Z2635,Z2635⟩⟩,⟨⟨(R u15 Z295 15),Z3727,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1180,(R Z5306 u63 63),Z1180,Z1180⟩,⟨(R u103 Z2013 103),Z6182,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2745 117),(R (R Z7167 u46 46) u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z523,(R (R Z4012 u78 78) u106 106),Z523,Z523⟩,⟨(R u91 Z1376 91),Z5564,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2223,(R Z6478 u46 46),Z2223,Z2223⟩,⟨(R u121 Z2931 121),(R Z7389 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4608,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z5782 u63 63) u106 106),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6764,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R Z3103 u128 128),(R (R Z7696 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3546,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1062 117),(R Z4881 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1863 68),Z5990,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2671,Z7038,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z353 4),Z3776,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1226 96),(R Z5373 u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2050,Z6270,Z2050,Z2050⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7197,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4206,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1409,(R Z5580 u63 63),Z1409,Z1409⟩,⟨Z2245,(R (R Z6568 u64 64) u128 128),Z2245,Z2245⟩,⟨(R u57 Z2947 57),(R (R Z7452 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u96 Z804 96),Z4680,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1644 96),(R Z5801 u63 63),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2454,(R (R Z6838 u64 64) u128 128),Z2454,Z2454⟩,⟨Z3201,(R (R Z7747 u64 64) u128 128),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3593,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1118 86),(R Z4899 u78 78),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1924,Z6050,Z1924,Z1924⟩,⟨Z2700,(R Z7078 u46 46),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z396 1),Z3829,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1288,Z5404,Z1288,Z1288⟩,⟨Z2071,Z6330,Z2071,Z2071⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7286 u64 64) u128 128),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u15 Z614 15),Z4302,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1447,(R Z5679 u63 63),Z1447,Z1447⟩,⟨Z2276,(R (R Z6670 u64 64) u128 128),Z2276,Z2276⟩,⟨(R Z2998 u106 106),Z7499,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u86 Z895 86),(R Z4727 u63 63),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1712,Z5824,Z1712,Z1712⟩,⟨(R Z2501 u128 128),Z6892,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3321,(R (R Z7811 u64 64) u128 128),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3415,(R (R Z7848 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R Z4795 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1787 u39 39),(R Z5851 u63 63),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2600,Z6938,Z2600,Z2600⟩⟩,⟨⟨Z230,Z3692,Z230,Z230⟩,⟨Z1161,Z5281,Z1161,Z1161⟩,⟨Z1972,Z6150,Z1972,Z1972⟩,⟨(R u53 Z2731 53),(R Z7134 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z464,Z3877,Z464,Z464⟩,⟨Z1336,(R Z5548 u106 106),Z1336,Z1336⟩,⟨(R Z2161 u46 46),Z6418,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z2910 u128 128),(R Z7358 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z666,(R Z4578 u106 106),Z666,Z666⟩,⟨Z1519,(R (R Z5767 u63 63) u106 106),Z1519,Z1519⟩,⟨Z2330,Z6732,Z2330,Z2330⟩,⟨(R Z3075 u64 64),(R (R Z7651 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3470,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z4861 u78 78) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),Z5869,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2646,(R Z7005 u46 46),Z2646,Z2646⟩⟩,⟨⟨(R u103 Z323 103),Z3735,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R Z1207 u32 32),(R Z5312 u63 63),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2021 103),Z6214,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2750 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z546,(R Z4028 u78 78),Z546,Z546⟩,⟨(R u91 Z1381 91),Z5568,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2230,Z6494,Z2230,Z2230⟩,⟨(R u121 Z2935 121),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4620 u63 63),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5786 u106 106),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6776 u47 47),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7717 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3555,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R Z4885 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1879 53),Z6010,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2677,Z7053,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z367 68),Z3783,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1253 57),(R (R Z5381 u63 63) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2056,(R Z6282 u47 47),Z2056,Z2056⟩,⟨(R u117 Z2787 117),Z7216,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4238,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1420 u32 32),(R Z5585 u63 63),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2254,Z6594,Z2254,Z2254⟩,⟨(R u57 Z2951 57),(R (R Z7460 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4691 u63 63),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5810 u63 63),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6847 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R Z3206 u128 128),(R (R (R Z7765 u46 46) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3601,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1122 86),Z5194,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z1948 u46 46),Z6082,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2705,Z7086,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z421 65),Z3837,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1302,Z5409,Z1302,Z1302⟩,⟨Z2082,Z6342,Z2082,Z2082⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7292 u64 64) u128 128),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z644,(R Z4311 u63 63),Z644,Z644⟩,⟨Z1471,(R Z5697 u63 63),Z1471,Z1471⟩,⟨(R Z2289 u106 106),Z6682,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3026 121),(R Z7527 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u86 Z908 86),(R Z4731 u63 63),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1724,(R Z5831 u63 63),Z1724,Z1724⟩,⟨(R Z2505 u128 128),Z6901,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3337,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3355,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R Z938 u27 27),(R Z4775 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1738,(R Z5837 u63 63),Z1738,Z1738⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6913 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3641,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1127 86),Z5233,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1955,(R (R Z6100 u64 64) u128 128),Z1955,Z1955⟩,⟨Z2714,(R (R Z7106 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u65 Z430 65),Z3859,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1316,(R Z5416 u63 63),Z1316,Z1316⟩,⟨(R u57 Z2100 57),Z6358,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2880 u64 64),(R Z7303 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4478,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1481,(R Z5707 u63 63),Z1481,Z1481⟩,⟨(R Z2294 u106 106),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3037 121),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3424,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R Z4819 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z1802 103),(R Z5856 u63 63),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2607,(R (R Z6958 u64 64) u128 128),Z2607,Z2607⟩⟩,⟨⟨(R Z254 u22 22),Z3713,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1169,Z5294,Z1169,Z1169⟩,⟨(R u103 Z2005 103),(R (R Z6166 u64 64) u128 128),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2738 117),Z7147,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z3982 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1368 91),Z5554,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2212 u47 47),(R (R Z6446 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2920 57),(R Z7367 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4588 u63 63) u106 106),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u86 Z1531 86),(R Z5774 u106 106),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2345,Z6740,Z2345,Z2345⟩,⟨Z3093,(R (R Z7677 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3491,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4869 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1851 68),Z5958,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2660,(R Z7023 u46 46),Z2660,Z2660⟩⟩,⟨⟨(R u4 Z340 4),Z3756,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1216 96),Z5333,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u103 Z2027 103),(R (R Z6232 u64 64) u128 128),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2756 53),(R Z7184 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4039 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1388 91),Z5573,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2237,Z6526,Z2237,Z2237⟩,⟨(R u121 Z2940 121),(R (R Z7433 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4669 u63 63),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u96 Z1633 96),Z5791,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2433,(R Z6789 u46 46),Z2433,Z2433⟩,⟨Z3158,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3570,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1108 86),(R Z4890 u78 78),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u117 Z1905 117),(R (R Z6026 u64 64) u128 128),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2684,(R Z7065 u47 47),Z2684,Z2684⟩⟩,⟨⟨(R u68 Z378 68),Z3799,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1270 121),(R Z5396 u63 63),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u103 Z2061 103),Z6294,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2810 53),(R (R Z7256 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z595,(R Z4274 u106 106),Z595,Z595⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5668 u106 106),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2264,(R Z6642 u47 47),Z2264,Z2264⟩,⟨(R u57 Z2956 57),Z7474,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z859,(R Z4707 u63 63),Z859,Z859⟩,⟨Z1659,(R Z5816 u63 63),Z1659,Z1659⟩,⟨Z2485,(R (R Z6877 u64 64) u128 128),Z2485,Z2485⟩,⟨Z3257,(R (R Z7790 u64 64) u128 128),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3373,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u91 Z948 91),(R Z4779 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1761,(R Z5842 u63 63),Z1761,Z1761⟩,⟨Z2573,Z6923,Z2573,Z2573⟩⟩,⟨⟨(R u65 Z212 65),Z3649,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1135,(R Z5257 u63 63),Z1135,Z1135⟩,⟨Z1964,Z6114,Z1964,Z1964⟩,⟨Z2718,Z7119,Z2718,Z2718⟩⟩,⟨⟨Z446,Z3863,Z446,Z446⟩,⟨Z1327,(R Z5531 u63 63),Z1327,Z1327⟩,⟨(R u121 Z2126 121),Z6382,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2891,(R Z7340 u47 47),Z2891,Z2891⟩⟩,⟨⟨Z654,(R Z4510 u63 63),Z654,Z654⟩,⟨Z1497,(R Z5757 u106 106),Z1497,Z1497⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R (R Z6708 u47 47) u64 64) u128 128),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7596 u64 64) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3451,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R Z4824 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1818,Z5860,Z1818,Z1818⟩,⟨Z2613,Z6976,Z2613,Z2613⟩⟩,⟨⟨(R Z276 u78 78),Z3722,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1177,Z5299,Z1177,Z1177⟩,⟨(R u103 Z2010 103),Z6174,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2742 117),(R Z7164 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4002 u78 78),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u91 Z1373 91),Z5560,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2220,Z6466,Z2220,Z2220⟩,⟨(R u57 Z2928 57),(R Z7385 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4604,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 (R u86 Z1541 86) 96),(R (R Z5778 u63 63) u106 106),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2377,(R (R Z6747 u64 64) u128 128),Z2377,Z2377⟩,⟨(R Z3100 u128 128),(R (R (R Z7686 u47 47) u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3505,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z4875 u63 63) u78 78),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u68 Z1859 68),Z5974,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2666,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z347 4),Z3762,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z5339 u63 63),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2044,Z6242,Z2044,Z2044⟩,⟨(R u117 Z2780 117),Z7193,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4046 u63 63) u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1392 91),Z5577,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2241,(R Z6554 u46 46),Z2241,Z2241⟩,⟨(R u121 Z2944 121),(R Z7449 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z773,Z4676,Z773,Z773⟩,⟨(R u96 Z1638 96),Z5797,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u103 Z2441 103),Z6823,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7740 u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3585,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1115 86),(R Z4895 u78 78),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6040,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2697,Z7071,Z2697,Z2697⟩⟩,⟨⟨(R u1 Z389 1),Z3826,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5401,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u103 Z2066 103),Z6310,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7271 u64 64) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z607,Z4290,Z607,Z607⟩,⟨(R u96 Z1433 96),Z5675,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2273,(R Z6658 u46 46),Z2273,Z2273⟩,⟨(R u121 Z2977 121),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z885 u22 22),(R Z4719 u63 63),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u65 Z1698 65),Z5820,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2493,(R (R Z6883 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3263,(R (R Z7796 u64 64) u128 128),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,(R Z7844 u46 46),(R u65 Z20 65)⟩,⟨Z966,(R (R Z4783 u63 63) u78 78),Z966,Z966⟩,⟨Z1765,Z5848,Z1765,Z1765⟩,⟨Z2585,(R (R Z6931 u64 64) u128 128),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z219 65),Z3677,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1151,(R Z5273 u106 106),Z1151,Z1151⟩,⟨Z1968,Z6130,Z1968,Z1968⟩,⟨(R u53 Z2725 53),Z7128,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z459,Z3874,Z459,Z459⟩,⟨Z1332,(R Z5545 u106 106),Z1332,Z1332⟩,⟨(R Z2157 u46 46),Z6402,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2907 u128 128),(R (R Z7352 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z660,(R Z4573 u106 106),Z660,Z660⟩,⟨Z1506,(R Z5761 u106 106),Z1506,Z1506⟩,⟨Z2323,(R Z6727 u46 46),Z2323,Z2323⟩,⟨Z3072,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3460,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4848 u63 63) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1828 4),(R Z5865 u63 63),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2636,(R Z6997 u46 46),Z2636,Z2636⟩⟩,⟨⟨(R Z304 u39 39),Z3729,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1182,Z5307,Z1182,Z1182⟩,⟨(R u103 Z2014 103),Z6186,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2747 117),(R Z7168 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4014 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1377 91),(R Z5565 u63 63),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2224,Z6486,Z2224,Z2224⟩,⟨(R u121 Z2932 121),(R (R Z7391 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4609,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1581 96),(R Z5783 u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6768,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R Z3104 u128 128),Z7700,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3547,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),(R (R Z4882 u63 63) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1864 68),Z5998,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2672,Z7042,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z361 68),Z3778,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1228 96),(R Z5376 u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2052 u39 39),Z6273,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2784 117),(R Z7198 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4214 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5581,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2248,Z6578,Z2248,Z2248⟩,⟨(R u57 Z2948 57),Z7456,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4683,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 Z1646 96),Z5802,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2472,(R Z6844 u46 46),Z2472,Z2472⟩,⟨Z3203,(R (R Z7753 u64 64) u128 128),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3594,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1119 86),(R (R Z4900 u63 63) u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1925,Z6054,Z1925,Z1925⟩,⟨Z2701,(R Z7079 u47 47),Z2701,Z2701⟩⟩,⟨⟨(R u1 Z404 1),Z3830,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1291,Z5405,Z1291,Z1291⟩,⟨Z2072,(R Z6334 u46 46),Z2072,Z2072⟩,⟨(R u117 Z2845 117),(R (R Z7287 u46 46) u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z615 15),Z4303,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1450,(R Z5686 u63 63),Z1450,Z1450⟩,⟨Z2278,(R (R Z6672 u64 64) u128 128),Z2278,Z2278⟩,⟨(R u57 Z3001 57),(R (R Z7511 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u86 Z897 86),(R Z4728 u63 63),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1718,Z5825,Z1718,Z1718⟩,⟨Z2502,(R Z6897 u46 46),Z2502,Z2502⟩,⟨Z3323,(R (R Z7812 u46 46) u47 47),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),(R (R Z4798 u63 63) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1788 u39 39),(R Z5852 u63 63),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2601,Z6940,Z2601,Z2601⟩⟩,⟨⟨Z243,Z3696,Z243,Z243⟩,⟨Z1162,(R Z5284 u63 63),Z1162,Z1162⟩,⟨Z1973,(R Z6153 u46 46),Z1973,Z1973⟩,⟨(R u53 Z2732 53),Z7135,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z466,Z3878,Z466,Z466⟩,⟨Z1337,(R Z5549 u106 106),Z1337,Z1337⟩,⟨(R Z2162 u46 46),Z6422,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z2911 u128 128),(R Z7359 u47 47),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z669,(R Z4579 u106 106),Z669,Z669⟩,⟨(R (R Z1521 u22 22) u32 32),(R Z5770 u106 106),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨Z2334,Z6733,Z2334,Z2334⟩,⟨Z3076,(R Z7656 u46 46),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3471,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z4862 u78 78) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1836 4),(R Z5870 u63 63),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2647,(R Z7006 u47 47),Z2647,Z2647⟩⟩,⟨⟨(R Z328 u79 79),Z3737,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5328,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u103 Z2023 103),(R Z6218 u46 46),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2751 117),Z7173,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4032 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1384 91),Z5569,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2233,Z6506,Z2233,Z2233⟩,⟨(R u121 Z2936 121),(R (R Z7397 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4646 u63 63),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u96 Z1588 96),(R (R Z5787 u63 63) u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2428,(R (R Z6778 u64 64) u128 128),Z2428,Z2428⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7722 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3560,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u86 Z1103 86),(R Z4886 u78 78),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u53 Z1888 53),(R Z6014 u46 46),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2678,Z7057,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z371 68),Z3784,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1254 57),Z5383,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u103 Z2057 103),(R Z6284 u47 47),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7220,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4242,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5586 u63 63),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2255,(R (R Z6626 u64 64) u128 128),Z2255,Z2255⟩,⟨(R u57 Z2952 57),Z7462,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4692 u63 63),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5811,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6852 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R Z3207 u128 128),(R (R (R Z7767 u47 47) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z175,Z3613,Z175,Z175⟩,⟨(R u86 Z1123 86),(R Z5198 u106 106),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z1949 u46 46),(R Z6086 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2707,Z7087,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z422 65),Z3839,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1305,(R Z5411 u63 63),Z1305,Z1305⟩,⟨Z2083,(R (R Z6346 u64 64) u128 128),Z2083,Z2083⟩,⟨Z2859,Z7297,Z2859,Z2859⟩⟩,⟨⟨Z645,Z4374,Z645,Z645⟩,⟨Z1472,Z5700,Z1472,Z1472⟩,⟨(R Z2290 u106 106),(R (R Z6686 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3027 121),(R (R Z7530 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z914,(R Z4768 u78 78),Z914,Z914⟩,⟨Z1726,Z5832,Z1726,Z1726⟩,⟨(R Z2506 u128 128),Z6902,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3341,(R (R Z7817 u64 64) u128 128),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3357,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u1 Z10 1)⟩,⟨(R Z941 u27 27),(R Z4776 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1744,Z5838,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6914 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z206 65),Z3642,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1128 86),(R Z5234 u63 63),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1959,Z6102,Z1959,Z1959⟩,⟨Z2715,Z7109,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z431 65),Z3860,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1317,(R Z5417 u63 63),Z1317,Z1317⟩,⟨(R u121 Z2121 121),Z6362,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2881 u64 64),(R Z7304 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z650 u78 78),Z4482,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1485,(R Z5753 u106 106),Z1485,Z1485⟩,⟨Z2295,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2295,Z2295⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7574 u46 46),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3425,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R Z4821 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z1803 103),Z5857,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2608,Z6964,Z2608,Z2608⟩⟩,⟨⟨(R u86 Z257 86),Z3715,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨Z1172,Z5295,Z1172,Z1172⟩,⟨(R u103 Z2007 103),(R (R Z6168 u64 64) u128 128),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2739 117),Z7150,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z3984 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1369 91),Z5555,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2213,(R (R Z6448 u64 64) u128 128),Z2213,Z2213⟩,⟨(R u57 Z2921 57),(R (R Z7369 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z678 u46 46),Z4590,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u86 Z1535 86),(R Z5775 u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2346,(R Z6744 u46 46),Z2346,Z2346⟩,⟨Z3094,(R (R Z7681 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3495,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4870 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1853 68),Z5962,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2661,(R (R Z7026 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u4 Z341 4),Z3758,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1217 96),Z5335,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u103 Z2028 103),Z6234,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2758 53),(R Z7185 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4040 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1389 91),Z5574,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2238,(R (R Z6530 u64 64) u128 128),Z2238,Z2238⟩,⟨(R u121 Z2941 121),Z7439,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4670 u63 63),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u96 Z1634 96),Z5794,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u103 Z2435 103),(R Z6790 u47 47),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7732 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3581,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1110 86),(R Z4891 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u117 Z1907 117),Z6034,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2692,Z7066,Z2692,Z2692⟩⟩,⟨⟨(R u68 Z379 68),Z3801,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1271 121),Z5397,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u103 Z2062 103),Z6298,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2819 53),Z7260,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z599,(R Z4275 u106 106),Z599,Z599⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z5671 u63 63) u106 106),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2266,Z6646,Z2266,Z2266⟩,⟨(R u121 Z2973 121),(R (R Z7478 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z864,(R Z4708 u63 63),Z864,Z864⟩,⟨(R u1 Z1663 1),Z5817,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2487,(R (R Z6878 u46 46) u47 47),Z2487,Z2487⟩,⟨(R Z3258 u128 128),(R (R Z7791 u46 46) u47 47),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3375,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u91 Z954 91),(R Z4780 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1762 u106 106),Z5843,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2576,Z6924,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z213 65),Z3651,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1137,(R Z5269 u106 106),Z1137,Z1137⟩,⟨Z1965,Z6118,Z1965,Z1965⟩,⟨(R u53 Z2721 53),Z7123,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z447,Z3866,Z447,Z447⟩,⟨Z1328,(R Z5542 u106 106),Z1328,Z1328⟩,⟨(R u121 Z2128 121),(R Z6386 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2897,(R (R Z7342 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨Z655,(R Z4512 u63 63),Z655,Z655⟩,⟨Z1498,(R Z5758 u106 106),Z1498,Z1498⟩,⟨(R Z2320 u46 46),(R (R Z6710 u64 64) u128 128),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3052,(R Z7601 u46 46),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3454,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4825 u63 63) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),(R Z5861 u63 63),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2623,(R Z6978 u46 46),Z2623,Z2623⟩⟩,⟨⟨Z281,Z3725,Z281,Z281⟩,⟨Z1178,Z5301,Z1178,Z1178⟩,⟨(R u103 Z2011 103),Z6176,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2743 117),Z7165,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4004 u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1374 91),Z5561,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2221,Z6470,Z2221,Z2221⟩,⟨(R u57 Z2929 57),(R (R Z7387 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4606,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1553,(R Z5779 u106 106),Z1553,Z1553⟩,⟨Z2382,(R Z6761 u47 47),Z2382,Z2382⟩,⟨(R Z3101 u128 128),(R (R Z7687 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3538,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4876 u78 78),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u68 Z1860 68),Z5978,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2667,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u4 Z351 4),Z3763,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z5354,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2046,Z6250,Z2046,Z2046⟩,⟨(R u117 Z2781 117),Z7194,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4047 u63 63) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1393 91),Z5578,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2242,Z6562,Z2242,Z2242⟩,⟨(R u121 Z2945 121),(R Z7450 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z784 u32 32),Z4677,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1640 96),Z5798,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u103 Z2444 103),(R (R Z6828 u64 64) u128 128),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R Z3183 u46 46),Z7743,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3586,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1116 86),(R (R Z4897 u63 63) u78 78),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u117 Z1914 117),Z6042,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2698,Z7072,Z2698,Z2698⟩⟩,⟨⟨(R u1 Z392 1),Z3827,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z5402 u63 63),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2067,Z6322,Z2067,Z2067⟩,⟨(R u117 Z2836 117),(R Z7279 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z609,Z4291,Z609,Z609⟩,⟨(R u96 Z1438 96),Z5677,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2274,(R Z6662 u47 47),Z2274,Z2274⟩,⟨(R u121 Z2979 121),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z887 u22 22),(R Z4720 u63 63),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u65 Z1700 65),Z5821,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2495,Z6888,Z2495,Z2495⟩,⟨Z3317,Z7798,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z970,(R Z4791 u78 78),Z970,Z970⟩,⟨Z1773,(R Z5849 u63 63),Z1773,Z1773⟩,⟨Z2597,Z6934,Z2597,Z2597⟩⟩,⟨⟨Z225,Z3690,Z225,Z225⟩,⟨Z1158,(R Z5275 u106 106),Z1158,Z1158⟩,⟨Z1970,Z6142,Z1970,Z1970⟩,⟨(R u53 Z2728 53),Z7129,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z461,Z3875,Z461,Z461⟩,⟨Z1334,(R Z5546 u106 106),Z1334,Z1334⟩,⟨(R Z2158 u46 46),Z6406,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2908,Z7354,Z2908,Z2908⟩⟩,⟨⟨Z663,(R Z4574 u106 106),Z663,Z663⟩,⟨Z1507,(R Z5764 u106 106),Z1507,Z1507⟩,⟨Z2325,(R Z6728 u47 47),Z2325,Z2325⟩,⟨(R Z3073 u64 64),(R (R Z7632 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3467,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4859 u78 78) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1831 4),(R Z5867 u63 63),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2637,(R Z6998 u47 47),Z2637,Z2637⟩⟩,⟨⟨(R u103 Z311 103),Z3730,(R u103 Z311 103),(R u103 Z311 103)⟩,⟨Z1189,(R Z5309 u63 63),Z1189,Z1189⟩,⟨(R u103 Z2018 103),Z6206,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2748 117),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4016 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1378 91),Z5566,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2225,(R (R Z6490 u64 64) u128 128),Z2225,Z2225⟩,⟨(R u121 Z2933 121),(R (R Z7392 u46 46) u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4612,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1583 96),(R Z5784 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2398 u78 78),Z6769,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7701 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3548,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1065 117),(R Z4883 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1865,Z6002,Z1865,Z1865⟩,⟨Z2674,(R Z7050 u47 47),Z2674,Z2674⟩⟩,⟨⟨(R u68 Z365 68),Z3780,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1235,(R Z5378 u106 106),Z1235,Z1235⟩,⟨(R Z2053 u39 39),Z6274,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2785 117),(R Z7199 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4222,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1418 u27 27),Z5582,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2250,Z6581,Z2250,Z2250⟩,⟨(R u57 Z2949 57),(R Z7457 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4689 u63 63),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1649 96),Z5804,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6845 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3204,(R (R Z7758 u64 64) u128 128),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3595,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1120 86),(R (R Z4902 u63 63) u78 78),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1937,Z6074,Z1937,Z1937⟩,⟨Z2703,Z7080,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z415 65),Z3833,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1299,(R Z5407 u63 63),Z1299,Z1299⟩,⟨Z2073,(R Z6338 u47 47),Z2073,Z2073⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z618,(R Z4309 u63 63),Z618,Z618⟩,⟨Z1469,(R Z5692 u63 63),Z1469,Z1469⟩,⟨Z2285,(R Z6674 u46 46),Z2285,Z2285⟩,⟨(R u57 Z3002 57),Z7513,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u86 Z901 86),(R Z4729 u63 63),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1720,(R Z5827 u63 63),Z1720,Z1720⟩,⟨(R Z2503 u128 128),(R Z6898 u47 47),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3325,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3418,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),(R Z4814 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1789,Z5853,Z1789,Z1789⟩,⟨Z2602,(R Z6942 u46 46),Z2602,Z2602⟩⟩,⟨⟨(R Z249 u22 22),Z3707,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1163,Z5285,Z1163,Z1163⟩,⟨Z1974,(R Z6154 u46 46),Z1974,Z1974⟩,⟨(R u53 Z2735 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3879,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1338,(R (R Z5550 u63 63) u106 106),Z1338,Z1338⟩,⟨Z2189,Z6426,Z2189,Z2189⟩,⟨(R u57 Z2916 57),Z7360,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4585 u63 63) u106 106),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u96 Z1527 96),(R Z5771 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2336,Z6734,Z2336,Z2336⟩,⟨(R Z3078 u64 64),(R (R Z7659 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3472,Z88,Z88⟩,⟨(R u68 Z1016 68),(R (R Z4864 u78 78) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1837 4),(R Z5871 u63 63),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2649,(R (R Z7008 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨Z334,Z3738,Z334,Z334⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z5330 u106 106),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u103 Z2024 103),(R Z6222 u47 47),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2752 117),Z7179,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4034 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1385 91),Z5570,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2234,Z6510,Z2234,Z2234⟩,⟨(R u121 Z2937 121),(R (R Z7410 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4648 u63 63),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u91 Z1590 91),(R (R Z5788 u63 63) u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u103 Z2429 103),Z6781,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7726 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3563,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1104 86),(R Z4887 u78 78),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u53 Z1891 53),(R Z6018 u47 47),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2680,Z7058,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z372 68),Z3786,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1256 u27 27),Z5387,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u103 Z2058 103),Z6286,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7226 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4250 u63 63),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1422 91),(R Z5663 u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2256,Z6630,Z2256,Z2256⟩,⟨(R u57 Z2953 57),Z7463,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4696,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5812,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2481,(R (R Z6855 u64 64) u128 128),Z2481,Z2481⟩,⟨(R Z3208 u128 128),(R (R Z7768 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3620,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1124 86),Z5201,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z1950 u46 46),(R Z6092 u47 47),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2709,(R Z7091 u46 46),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z424 65),Z3840,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1310,Z5412,Z1310,Z1310⟩,⟨(R u57 Z2086 57),(R (R Z6348 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2865,Z7298,Z2865,Z2865⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4382 u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1473,(R Z5701 u63 63),Z1473,Z1473⟩,⟨(R Z2291 u106 106),(R (R Z6688 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3028 121),(R Z7535 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z917,(R Z4770 u78 78),Z917,Z917⟩,⟨Z1729,Z5833,Z1729,Z1729⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6908,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3351,(R Z7819 u46 46),Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30874 ok30874)
