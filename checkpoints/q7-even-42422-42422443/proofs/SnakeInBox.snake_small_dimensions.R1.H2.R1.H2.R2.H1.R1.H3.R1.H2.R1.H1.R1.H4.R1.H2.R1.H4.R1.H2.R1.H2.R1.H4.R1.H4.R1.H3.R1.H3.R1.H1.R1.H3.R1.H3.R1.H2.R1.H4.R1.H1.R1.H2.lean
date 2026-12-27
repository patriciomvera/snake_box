import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s30152 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125351036682247) (lf 90117) (lf 90117)) (node (lf 125905692598437) (lf 837756396404949022) (lf 125905692598437) (lf 125905692598437)) (node (lf 59928820162573) (lf 1022425977399590938) (lf 59928820162573) (lf 59928820162573)) (node (lf 8121147495) (lf 990899680496353306) (lf 8121147495) (lf 8121147495))) (node (node (lf 1646761) (lf 102263641866298) (lf 1646761) (lf 1646761)) (node (lf 97318390243469) (lf 9298086850338686091310) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106488855) (lf 124809335259198) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445881521099734106334) (lf 122060556255302) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 96766755192972) (lf 136348368306272) (lf 96766755192972) (lf 96766755192972)) (node (lf 16577257623) (lf 1144050653250650176) (lf 16577257623) (lf 16577257623)) (node (lf 1876069) (lf 990876589812301836) (lf 1876069) (lf 1876069)) (lf 3457327)) (node (node (lf 837756402512576650) (lf 1035930175722176540) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14161600707) (lf 138003474382860) (lf 14161600707) (lf 14161600707)) (node (lf 7315693613) (lf 140752387686414) (lf 7315693613) (lf 7315693613)) (lf 3309929))) (node (node (node (lf 1138823) (lf 783713205641134110) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 1134993975837982750) (lf 3825541159) (lf 3825541159)) (node (lf 44535523106831) (lf 124805576261668) (lf 44535523106831) (lf 44535523106831)) (node (lf 66527500640313) (lf 990899681167441956) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13624369291) (lf 136348368306240) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155307) (lf 102261024358458) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609976533143) (lf 1022435875957178438) (lf 122609976533143) (lf 122609976533143)) (lf 3547567)) (node (node (lf 1243006692703223812) (lf 1144050653250650119) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1531963) (lf 9150548944137946316878) (lf 1531963) (lf 1531963)) (node (lf 135805324288199) (lf 7969885229540465754124) (lf 135805324288199) (lf 135805324288199)) (lf 3277119)) (node (node (lf 17044242358287) (lf 112156226453532) (lf 17044242358287) (lf 17044242358287)) (node (lf 47834057990211) (lf 1022435872199081998) (lf 47834057990211) (lf 47834057990211)) (node (lf 7449927727) (lf 855765298430066708) (lf 7449927727) (lf 7449927727)) (lf 3473785))) (node (node (node (lf 1351813) (lf 1144001175697211422) (lf 1351813) (lf 1351813)) (node (lf 15637815465) (lf 1116979577060327454) (lf 15637815465) (lf 15637815465)) (node (lf 8781650092016033906830) (lf 1044959919260631078) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153058410315186392) (lf 120958090870832) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 43433863667727) (lf 1144026464464650316) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959233624260750) (lf 1135009369000984634) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12691900407449987383320) (lf 138003475005528) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3326223)) (node (node (lf 7895918115861830975622) (lf 783720896249823260) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738356244527) (lf 9298194958719975735382) (lf 35738356244527) (lf 35738356244527)) (node (lf 136904835899561) (lf 999880490666328078) (lf 136904835899561) (lf 136904835899561)) (lf 3457357)) (node (node (lf 999903581552459918) (lf 117654187327516) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4899528773) (lf 1022424877485293588) (lf 4899528773) (lf 4899528773)) (node (lf 17248936113) (lf 140752253517844) (lf 17248936113) (lf 17248936113)) (lf 3539327))) (node (node (node (lf 335897) (lf 918829990421299246) (lf 335897) (lf 335897)) (node (lf 12550758539) (lf 9150548925446248644652) (lf 12550758539) (lf 12550758539)) (node (lf 14832836819) (lf 1022424879901212728) (lf 14832836819) (lf 14832836819)) (node (lf 1711436586065756268) (lf 140752253812792) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7600842263877932630150) (lf 1117010364392734806) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 797232803100295312) (lf 1117010363385823296) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122609976598687) (lf 140753059471464) (lf 122609976598687) (lf 122609976598687)) (lf 3178785)) (node (node (lf 14564139161) (lf 927837185984806940) (lf 14564139161) (lf 14564139161)) (node (lf 140200551866527) (lf 1144052852273938528) (lf 140200551866527) (lf 140200551866527)) (node (lf 1941731) (lf 792711605111881742) (lf 1941731) (lf 1941731)) (lf 3359067)) (node (node (lf 10625756967207180632080) (lf 139646433230876) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 1663051) (lf 1022407285433204758) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 990900779739562006) (lf 974899) (lf 974899)) (lf 9060220956)))) (node (node (node (node (lf 155655) (lf 136348368306204) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 837756398552432670) (lf 1368103) (lf 1368103)) (node (lf 121509793849541) (lf 138003474497562) (lf 121509793849541) (lf 121509793849541)) (node (lf 7986798679) (lf 990910675612794906) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812045835) (lf 112159112134720) (lf 1812045835) (lf 1812045835)) (node (lf 11611185293) (lf 95663954804782) (lf 11611185293) (lf 11611185293)) (node (lf 122610110882003) (lf 140754334236734) (lf 122610110882003) (lf 122610110882003)) (node (lf 9408965512754617893054) (lf 17181671504) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1812127763) (lf 139646903238752) (lf 1812127763) (lf 1812127763)) (node (lf 135252279607446) (lf 963882476886474828) (lf 135252279607446) (lf 135252279607446)) (node (lf 107598678076773038304280644) (lf 990882087370522636) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178809)) (node (node (lf 102264984453258) (lf 112155286831132) (lf 102264984453258) (lf 102264984453258)) (node (lf 55530505150531) (lf 140754333827084) (lf 55530505150531) (lf 55530505150531)) (node (lf 1941733) (lf 990874391325884436) (lf 1941733) (lf 1941733)) (lf 3506539))) (node (node (node (lf 1597579) (lf 918821194462494750) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 9371864810638310735902) (lf 7046766629) (lf 7046766629)) (node (lf 12322920480632667160590) (lf 1044959919126413348) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13872496543862660726840) (lf 1153018272770555942) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 80999653353768227677749252) (lf 139646432968709) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015240155279) (lf 1144016568389730362) (lf 105015240155279) (lf 105015240155279)) (node (lf 9076798002144061571222) (lf 138003609075782) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227913)) (node (node (lf 1220755) (lf 837756396002066460) (lf 1220755) (lf 1220755)) (node (lf 11585104751532957843482) (lf 1135020364117311566) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9076870067985174806694) (lf 120955674951692) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3547567)) (node (node (lf 105014032031895) (lf 1117004865827602460) (lf 105014032031895) (lf 105014032031895)) (node (lf 98531217785703672605851654) (lf 138003608616974) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958119) (lf 1153029266679037972) (lf 1958119) (lf 1958119)) (lf 3391869))) (node (node (node (lf 188423) (lf 94566925991980) (lf 188423) (lf 188423)) (node (lf 3020251171) (lf 9298194927933650157598) (lf 3020251171) (lf 3020251171)) (node (lf 12396576851988690042896) (lf 1022424879364341808) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1024123) (lf 122060556075056) (lf 1024123) (lf 1024123))) (node (node (lf 81605370723245044590043142) (lf 1026933973664432206) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 35737416605713) (lf 1116994970223116346) (lf 35737416605713) (lf 35737416605713)) (node (lf 136903762043033) (lf 140752723837016) (lf 136903762043033) (lf 136903762043033)) (lf 3277077)) (node (node (lf 3825410071) (lf 927836086473162780) (lf 3825410071) (lf 3825410071)) (node (lf 69823350956079) (lf 126450683084890) (lf 69823350956079) (lf 69823350956079)) (node (lf 909421) (lf 7010438366023221690382) (lf 909421) (lf 909421)) (lf 3244369)) (node (node (lf 6509813789) (lf 1135024762163740700) (lf 6509813789) (lf 6509813789)) (node (lf 5436416069) (lf 137998642053140) (lf 5436416069) (lf 5436416069)) (node (lf 140753462198504) (lf 990876590483390486) (lf 140753462198504) (lf 140753462198504)) (lf 86863432089605))) (node (node (node (lf 1253511) (lf 95666437881902) (lf 1253511) (lf 1253511)) (node (lf 26941055082509) (lf 1135001672419639340) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832787605) (lf 1022435875017654328) (lf 14832787605) (lf 14832787605)) (node (lf 1153060609606910172) (lf 120959030394942) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1140973581) (lf 8926265434) (lf 1140973581) (lf 1140973581)) (node (lf 1515669) (lf 136347495645248) (lf 1515669) (lf 1515669)) (node (lf 122609909481630) (lf 7969633027961332547596) (lf 122609909481630) (lf 122609909481630)) (lf 3326241)) (node (node (lf 50029859676187) (lf 1026916379263352860) (lf 50029859676187) (lf 50029859676187)) (node (lf 140200551768223) (lf 1022399588180606988) (lf 140200551768223) (lf 140200551768223)) (node (lf 1958115) (lf 990893082621181966) (lf 1958115) (lf 1958115)) (lf 3490139)) (node (node (lf 3422855203) (lf 1117019159478976540) (lf 3422855203) (lf 3422855203)) (node (lf 6107553867) (lf 1022425977131155478) (lf 6107553867) (lf 6107553867)) (node (lf 111830139851395718072385586) (lf 140752253534230) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 113258757996572)))) (node (node (node (node (lf 286739) (lf 138546786828295) (lf 286739) (lf 286739)) (node (lf 11745435815) (lf 918821190502973470) (lf 11745435815) (lf 11745435815)) (node (lf 130305886822541) (lf 140752723329050) (lf 130305886822541) (lf 130305886822541)) (node (lf 2040055) (lf 140752253567002) (lf 2040055) (lf 2040055))) (node (node (lf 9597722763) (lf 117656670355520) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994343) (lf 1135002771931267118) (lf 34637904994343) (lf 34637904994343)) (node (lf 122610110881943) (lf 124809335308356) (lf 122610110881943) (lf 122610110881943)) (node (lf 17249050873) (lf 140752254074968) (lf 17249050873) (lf 17249050873))) (node (node (lf 10403094675) (lf 1135032459349426276) (lf 10403094675) (lf 10403094675)) (node (lf 1405158271937216536) (lf 1026932871938179148) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1062977070778040516) (lf 990893082486964236) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3309881)) (node (node (lf 1279038238836817932) (lf 6442975260) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13758931139) (lf 1022401787338113038) (lf 13758931139) (lf 13758931139)) (node (lf 16980484325) (lf 1153006176934510612) (lf 16980484325) (lf 16980484325)) (lf 3359091))) (node (node (node (lf 7158066364012550996100) (lf 86870479028254) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 9150548917749667250206) (lf 11342766245) (lf 11342766245)) (node (lf 122609439662223) (lf 1022418281623388198) (lf 122609439662223) (lf 122609439662223)) (node (lf 141303956299961) (lf 999900284157624368) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 112711552835723) (lf 963882479369502796) (lf 112711552835723) (lf 112711552835723)) (node (lf 96218744414351) (lf 7896134307331279798330) (lf 96218744414351) (lf 96218744414351)) (node (lf 1777753) (lf 15235514448) (lf 1777753) (lf 1777753)) (lf 3195149)) (node (node (lf 84023517438318590189256710) (lf 963857187447488540) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550758555) (lf 117654187360342) (lf 12550758555) (lf 12550758555)) (node (lf 66527500738601) (lf 1153040261258608652) (lf 66527500738601) (lf 66527500738601)) (lf 3260741)) (node (node (lf 122608365592731) (lf 113255738097692) (lf 122608365592731) (lf 122608365592731)) (node (lf 127007486173379) (lf 1022399588717477908) (lf 127007486173379) (lf 127007486173379)) (node (lf 17114718439) (lf 1153030366190682132) (lf 17114718439) (lf 17114718439)) (lf 3506557))) (node (node (node (lf 1237127) (lf 94566926204972) (lf 1237127) (lf 1237127)) (node (lf 11745468587) (lf 837764095133827116) (lf 11745468587) (lf 11745468587)) (node (lf 6107619411) (lf 1130522265537675312) (lf 6107619411) (lf 6107619411)) (node (lf 2072827) (lf 1153049059767681072) (lf 2072827) (lf 2072827))) (node (node (lf 113810124972175) (lf 1144027563976278094) (lf 113810124972175) (lf 113810124972175)) (node (lf 11215908654132547092496) (lf 927853678659469376) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1558312547387064394) (lf 127558584336488) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3211543)) (node (node (lf 5972893717) (lf 1026915279751708700) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705567) (lf 1117018059967332448) (lf 69823216705567) (lf 69823216705567)) (node (lf 909411) (lf 1153003977508569102) (lf 909411) (lf 909411)) (lf 3408215)) (node (node (lf 4362313745) (lf 126450683035676) (lf 4362313745) (lf 4362313745)) (node (lf 7047094345) (lf 138003474448404) (lf 7047094345) (lf 7047094345)) (node (lf 140753462165680) (lf 7969786155846221561878) (lf 140753462165680) (lf 140753462165680)) (lf 94560953008133))) (node (node (node (lf 1253509) (lf 1116988374025961518) (lf 1253509) (lf 1253509)) (node (lf 11068532859376786292748) (lf 837765194645454894) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14564237461) (lf 124809469427768) (lf 14564237461) (lf 14564237461)) (node (lf 1720444884832141374) (lf 122060556189758) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 139277) (lf 126452763508826) (lf 139277) (lf 139277)) (node (lf 12819308711) (lf 126450683084864) (lf 12819308711) (lf 12819308711)) (node (lf 6510288977) (lf 6051198665889813790732) (lf 6510288977) (lf 6510288977)) (lf 3309861)) (node (node (lf 50031738707987) (lf 1144009971319816220) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362592305) (lf 1022413881831981068) (lf 4362592305) (lf 4362592305)) (node (lf 1859787) (lf 1153025967741452302) (lf 1859787) (lf 1859787)) (lf 3490145)) (node (node (lf 1351717) (lf 1144050653250650140) (lf 1351717) (lf 1351717)) (node (lf 13758980291) (lf 124809469149206) (lf 13758980291) (lf 13758980291)) (node (lf 2056419) (lf 990888685379911706) (lf 2056419) (lf 2056419)) (lf 8926216220)))) (node (node (node (node (lf 1138821) (lf 139647037456412) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 86867861569566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1062962225558880396) (lf 1022418281489170468) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577781975) (lf 990888686051000356) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403045515) (lf 6442975239) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169894) (lf 9298276001523035996206) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609976631495) (lf 140752723673156) (lf 122609976631495) (lf 122609976631495)) (lf 3227907)) (node (node (lf 14161240211) (lf 1135033558861054054) (lf 14161240211) (lf 14161240211)) (node (lf 1515673) (lf 1144026463994642508) (lf 1515673) (lf 1515673)) (node (lf 108203214782563847118798918) (lf 990896381021896716) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473723)) (node (node (lf 4228112411) (lf 138546787123228) (lf 4228112411) (lf 4228112411)) (node (lf 125907840344261) (lf 1022413881966198798) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906480301) (lf 990888684977258516) (lf 15906480301) (lf 15906480301)) (lf 3375481))) (node (node (node (lf 303109) (lf 1035914784640122910) (lf 303109) (lf 303109)) (node (lf 11879653541) (lf 1134993975838195742) (lf 11879653541) (lf 11879653541)) (node (lf 999912930287337614) (lf 124805710479398) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 141303956185305) (lf 1153025970023153712) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 7527046280383705464964) (lf 1026932874152804428) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651750) (lf 963872581281824826) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769417) (lf 127558583386192) (lf 66526963769417) (lf 66526963769417)) (lf 3211535)) (node (node (lf 14429659287) (lf 1035914782559158300) (lf 14429659287) (lf 14429659287)) (node (lf 16980074669) (lf 1135024762163822678) (lf 16980074669) (lf 16980074669)) (node (lf 16712016103) (lf 140752387670028) (lf 16712016103) (lf 16712016103)) (lf 3227975)) (node (node (lf 122608365592719) (lf 1117005965339246620) (lf 122608365592719) (lf 122608365592719)) (node (lf 8486466154191170060422) (lf 1130500273425743892) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114718383) (lf 990910675210141716) (lf 17114718383) (lf 17114718383)) (lf 3408255))) (node (node (node (lf 335879) (lf 1116987274514333740) (lf 335879) (lf 335879)) (node (lf 11745452195) (lf 1026915279751872556) (lf 11745452195) (lf 11745452195)) (node (lf 1728707) (lf 140749300326448) (lf 1728707) (lf 1728707)) (node (lf 1711436586065756268) (lf 120958627741752) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 113811198697611) (lf 1026938371710943318) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879702697) (lf 113256140750912) (lf 11879702697) (lf 11879702697)) (node (lf 12765696388194831515674) (lf 138004280361064) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3162395)) (node (node (lf 10268893333) (lf 1144008871808172060) (lf 10268893333) (lf 10268893333)) (node (lf 12819325087) (lf 1135033558256894048) (lf 12819325087) (lf 12819325087)) (node (lf 811051) (lf 999883789201260558) (lf 811051) (lf 811051)) (lf 3178841)) (node (node (lf 6510092305) (lf 125351037239324) (lf 6510092305) (lf 6510092305)) (node (lf 15638012103) (lf 140752723279892) (lf 15638012103) (lf 15638012103)) (node (lf 958547) (lf 990893083158052886) (lf 958547) (lf 958547)) (lf 95666571690012))) (node (node (node (lf 1384593) (lf 918836587491065914) (lf 1384593) (lf 1384593)) (node (lf 97318390292621) (lf 1116988373153087534) (lf 97318390292621) (lf 97318390292621)) (node (lf 118761350267028) (lf 140754334187576) (lf 118761350267028) (lf 118761350267028)) (node (lf 141304358887647) (lf 8560181070686570725444) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 5436219409) (lf 125351037239301) (lf 5436219409) (lf 5436219409)) (node (lf 16577405079) (lf 1144039658134208576) (lf 16577405079) (lf 16577405079)) (node (lf 1876195) (lf 1153002877862707212) (lf 1876195) (lf 1876195)) (lf 3309863)) (node (node (lf 85232590957989897477251090) (lf 963872580610506780) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 5033730115) (lf 124803965648908) (lf 5033730115) (lf 5033730115)) (node (lf 1663147) (lf 990910674807488526) (lf 1663147) (lf 1663147)) (lf 3457381)) (node (node (lf 10773348923201055662084) (lf 9371720695450234617886) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 927853687049044106) (lf 1022408385213284378) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389599349) (lf 7969849208440028119066) (lf 8389599349) (lf 8389599349)) (lf 6442680327))))) (node (node (node (node (node (lf 155653) (lf 125353386082332) (lf 155653) (lf 155653)) (node (lf 15369314469) (lf 7600896314765679738910) (lf 15369314469) (lf 15369314469)) (node (lf 12249124497688531386436) (lf 124804905173018) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8121147479) (lf 990900780007997466) (lf 8121147479) (lf 8121147479))) (node (node (lf 7379454317793767374980) (lf 1026922978548154426) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879686285) (lf 963865984212058158) (lf 11879686285) (lf 11879686285)) (node (lf 12618104419557713788998) (lf 138003609010238) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9445881521099734106302) (lf 140752388145222) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1204243) (lf 136348502524000) (lf 1204243) (lf 1204243)) (node (lf 104465954029718) (lf 1144052852273938496) (lf 104465954029718) (lf 104465954029718)) (node (lf 57731139018789) (lf 999883789067042828) (lf 57731139018789) (lf 57731139018789)) (lf 3178801)) (node (node (lf 86871821664394) (lf 1116994970222805020) (lf 86871821664394) (lf 86871821664394)) (node (lf 14161633475) (lf 124809469067276) (lf 14161633475) (lf 14161633475)) (node (lf 8389501005) (lf 1153049057485979662) (lf 8389501005) (lf 8389501005)) (lf 3359083))) (node (node (node (lf 1204359) (lf 837756401169678366) (lf 1204359) (lf 1204359)) (node (lf 7046766631) (lf 1144001175226941470) (lf 7046766631) (lf 7046766631)) (node (lf 43435743043599) (lf 1022435873675477028) (lf 43435743043599) (lf 43435743043599)) (node (lf 13872496543863466164312) (lf 122060555976740) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7453250302387237781643) (lf 136347495432199) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 1035930175722225722) (lf 97318524510351) (lf 97318524510351)) (node (lf 135804116066455) (lf 1130522267014070342) (lf 135804116066455) (lf 135804116066455)) (lf 3383707)) (node (node (lf 1243008891927830532) (lf 1144052852743716988) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 32439015923739) (lf 113256140849230) (lf 32439015923739) (lf 32439015923739)) (node (lf 128108608413863) (lf 990900779068473356) (lf 128108608413863) (lf 128108608413863)) (lf 3350935)) (node (node (lf 34636696870935) (lf 112156629106716) (lf 34636696870935) (lf 34636696870935)) (node (lf 56630687883331) (lf 124809334865934) (lf 56630687883331) (lf 56630687883331)) (node (lf 8523735119) (lf 7969849205141493235732) (lf 8523735119) (lf 8523735119)) (lf 3187075))) (node (node (node (lf 1613957) (lf 1144001175831429150) (lf 1613957) (lf 1613957)) (node (lf 15637881001) (lf 1134993975838244894) (lf 15637881001) (lf 15637881001)) (node (lf 53331750412365) (lf 140752723427366) (lf 53331750412365) (lf 53331750412365)) (node (lf 1153058410315186360) (lf 140749300170800) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 81604190059559036492267526) (lf 963883578881130574) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1450033) (lf 1144016568389943354) (lf 1450033) (lf 1450033)) (node (lf 14564384969) (lf 124809469689944) (lf 14564384969) (lf 14564384969)) (lf 3178773)) (node (node (lf 1253401) (lf 837764092583575580) (lf 1253401) (lf 1253401)) (node (lf 35738356244511) (lf 9298276023513268551766) (lf 35738356244511) (lf 35738356244511)) (node (lf 16712016073) (lf 1153002877996924942) (lf 16712016073) (lf 16712016073)) (lf 3457359)) (node (node (lf 999903581552427150) (lf 1026938369496236060) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 5436416071) (lf 1022425976996937748) (lf 5436416071) (lf 5436416071)) (node (lf 17248919785) (lf 140752387735572) (lf 17248919785) (lf 17248919785)) (lf 95666437472263))) (node (node (node (lf 598041) (lf 927837189676056622) (lf 598041) (lf 598041)) (node (lf 6862972516324592599178) (lf 94564443177004) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564352197) (lf 1022425979412856888) (lf 14564352197) (lf 14564352197)) (node (lf 17249050861) (lf 140752388030520) (lf 17249050861) (lf 17249050861))) (node (node (lf 7600842271574581174406) (lf 1135024762768031830) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3959840803) (lf 1144031961552699456) (lf 3959840803) (lf 3959840803)) (node (lf 140202699579551) (lf 140754334580840) (lf 140202699579551) (lf 140202699579551)) (lf 3211553)) (node (node (lf 972878684850667668) (lf 963865983540641820) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819226783) (lf 9298276032309361573990) (lf 12819226783) (lf 12819226783)) (node (lf 2056429) (lf 7969786151448175050766) (lf 2056429) (lf 2056429)) (lf 3391835)) (node (node (lf 1335331) (lf 1117018059967332380) (lf 1335331) (lf 1335331)) (node (lf 5302231115) (lf 1022408384944848918) (lf 5302231115) (lf 5302231115)) (node (lf 811091) (lf 990910675344359446) (lf 811091) (lf 811091)) (lf 112159246352412)))) (node (node (node (node (lf 548871) (lf 136348502523932) (lf 548871) (lf 548871)) (node (lf 56628003282983) (lf 9150422816960100646942) (lf 56628003282983) (lf 56628003282983)) (node (lf 112713566560397) (lf 124809469181978) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114800375) (lf 1153040262198132762) (lf 17114800375) (lf 17114800375))) (node (node (lf 2885787659) (lf 112159246352448) (lf 2885787659) (lf 2885787659)) (node (lf 15906218125) (lf 1026916379263762478) (lf 15906218125) (lf 15906218125)) (node (lf 119311441748119) (lf 1022425980218163268) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304359002361) (lf 17181687888) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 3422773267) (lf 139647037456480) (lf 3422773267) (lf 3422773267)) (node (lf 135252682260630) (lf 9150548943038434689100) (lf 135252682260630) (lf 135252682260630)) (node (lf 107598678076773038304280612) (lf 792710505600253964) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211577)) (node (node (lf 1946378261) (lf 113254932676636) (lf 1946378261) (lf 1946378261)) (node (lf 11953832472922519257092) (lf 1022398488803180558) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2072813) (lf 1153003977911222292) (lf 2072813) (lf 2072813)) (lf 3539307))) (node (node (node (lf 1335443) (lf 927828393717252126) (lf 1335443) (lf 1335443)) (node (lf 3825606697) (lf 927828391100006430) (lf 3825606697) (lf 3825606697)) (node (lf 122609439695047) (lf 140752723410980) (lf 122609439695047) (lf 122609439695047)) (node (lf 13872496542763149099064) (lf 1153022670817132582) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 81000833945388945089052676) (lf 139646903238720) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131404458762415) (lf 918836585008037946) (lf 131404458762415) (lf 131404458762415)) (node (lf 9076770979996205891734) (lf 1044959921408114758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260681)) (node (node (lf 1253525) (lf 86865713807388) (lf 1253525) (lf 1253525)) (node (lf 11585104749883086422042) (lf 1144027563506270286) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1908841) (lf 140746884251660) (lf 1908841) (lf 1908841)) (lf 3178821)) (node (node (lf 122606218076311) (lf 1135019264605519900) (lf 122606218076311) (lf 122606218076311)) (node (lf 98531217821732469624815622) (lf 1044959917650018318) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2089199) (lf 891794095449096212) (lf 2089199) (lf 2089199)) (lf 3416479))) (node (node (node (lf 319495) (lf 918828890909671468) (lf 319495) (lf 319495)) (node (lf 3959791659) (lf 9371981904228622581790) (lf 3959791659) (lf 3959791659)) (node (lf 12396644407632502259728) (lf 124806381568048) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1040507) (lf 1044956071641022512) (lf 1040507) (lf 1040507))) (node (node (lf 87420906365067) (lf 1035941172919189582) (lf 87420906365067) (lf 87420906365067)) (node (lf 91880723694654925561987088) (lf 1135009369001033786) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16711885001) (lf 140754334449752) (lf 16711885001) (lf 16711885001)) (lf 3293461)) (node (node (lf 5972893719) (lf 963864884028997660) (lf 5972893719) (lf 5972893719)) (node (lf 69823350956063) (lf 136347495694426) (lf 69823350956063) (lf 69823350956063)) (node (lf 893027) (lf 7305586271203111387150) (lf 893027) (lf 893027)) (lf 3260753)) (node (node (lf 6510092319) (lf 1144031961552699420) (lf 6510092319) (lf 6510092319)) (node (lf 5973286981) (lf 1022435872601735188) (lf 5973286981) (lf 5973286981)) (node (lf 1153052362330144944) (lf 999883789738131478) (lf 1153052362330144944) (lf 1153052362330144944)) (lf 86870344319004))) (node (node (node (lf 1384583) (lf 95666572099630) (lf 1384583) (lf 1384583)) (node (lf 59926403915789) (lf 1144008871808598060) (lf 59926403915789) (lf 59926403915789)) (node (lf 14161584277) (lf 1130522266074546232) (lf 14161584277) (lf 14161584277)) (node (lf 2089087) (lf 140750239694910) (lf 2089087) (lf 2089087))) (node (node (lf 139279) (lf 6443188231) (lf 139279) (lf 139279)) (node (lf 12416491669) (lf 138546787336256) (lf 12416491669) (lf 12416491669)) (node (lf 139652943757470) (lf 990869992742436876) (lf 139652943757470) (lf 139652943757470)) (lf 3178789)) (node (node (lf 32437539397643) (lf 1035923578652311580) (lf 32437539397643) (lf 32437539397643)) (node (lf 1144019321196232862) (lf 1022401787203895308) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 2056431) (lf 1153022669206519822) (lf 2056431) (lf 2056431)) (lf 3539291)) (node (node (lf 11208532131) (lf 1135033558256893980) (lf 11208532131) (lf 11208532131)) (node (lf 6107521091) (lf 124804636737558) (lf 6107521091) (lf 6107521091)) (node (lf 2056439) (lf 140752387751958) (lf 2056439) (lf 2056439)) (lf 117656670355484)))) (node (node (node (node (lf 548883) (lf 138547525812252) (lf 548883) (lf 548883)) (node (lf 11745419427) (lf 927828389891932190) (lf 11745419427) (lf 11745419427)) (node (lf 130306960629901) (lf 140754333941786) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114783975) (lf 140752387784730) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403029131) (lf 8926216256) (lf 10403029131) (lf 10403029131)) (node (lf 26941189316623) (lf 1144009971320225838) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804250415303) (lf 124809469526084) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304291885304) (lf 140752388292696) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 14161191059) (lf 1144039658604183652) (lf 14161191059) (lf 14161191059)) (node (lf 1405189058262794264) (lf 1035940071327137868) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1062977070778040484) (lf 1153022669072302092) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3359035)) (node (node (lf 1302559) (lf 125351036977180) (lf 1302559) (lf 1302559)) (node (lf 125907840311491) (lf 1130488178395004942) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676941) (lf 7231862348601457147924) (lf 15906676941) (lf 15906676941)) (lf 3391859))) (node (node (node (lf 1089541) (lf 86870344859678) (lf 1089541) (lf 1089541)) (node (lf 11879653543) (lf 86867861782558) (lf 11879653543) (lf 11879653543)) (node (lf 131405532684431) (lf 1022421580158320678) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905775456473) (lf 1153022671488221232) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 112711552868493) (lf 112159112249420) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015105872015) (lf 927843784262795322) (lf 105015105872015) (lf 105015105872015)) (node (lf 53332287348809) (lf 16846127184) (lf 53332287348809) (lf 53332287348809)) (lf 3244301)) (node (node (lf 10256777027746147745798) (lf 86867458637852) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1126004372998013082) (lf 1117010363385856086) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 13282196222757367775272) (lf 122060555780108) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3342661)) (node (node (lf 105014031999119) (lf 113256140750876) (lf 105014031999119) (lf 105014031999119)) (node (lf 127008023109831) (lf 1022401787740766228) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911055) (lf 972858889278717972) (lf 16040911055) (lf 16040911055)) (lf 3539325))) (node (node (node (lf 1368199) (lf 94566926254124) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 927836086473326636) (lf 11611234467) (lf 11611234467)) (node (lf 6107586627) (lf 124809335144496) (lf 6107586627) (lf 6107586627)) (node (lf 2089211) (lf 990896383974686776) (lf 2089211) (lf 2089211))) (node (node (lf 113811198713999) (lf 117656670388310) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524526761) (lf 963882476215304256) (lf 97318524526761) (lf 97318524526761)) (node (lf 1558312547387064346) (lf 17181728988) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3227927)) (node (node (lf 466969) (lf 1035922479140667420) (lf 466969) (lf 466969)) (node (lf 69823216607263) (lf 1135032458745249888) (lf 69823216607263) (lf 69823216607263)) (node (lf 909387) (lf 6493947546356924235790) (lf 909387) (lf 909387)) (lf 3424599)) (node (node (lf 6509797393) (lf 136347495645212) (lf 6509797393) (lf 6509797393)) (node (lf 7047159881) (lf 124809469132820) (lf 7047159881) (lf 7047159881)) (node (lf 140753327947952) (lf 990888685111476246) (lf 140753327947952) (lf 140753327947952)) (lf 94566925828124))) (node (node (node (lf 1384581) (lf 1116988373152940039) (lf 1384581) (lf 1384581)) (node (lf 11068532857727317475340) (lf 9150422825756193669166) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14832672917) (lf 138003608961080) (lf 14832672917) (lf 14832672917)) (node (lf 1720444884832075838) (lf 140752253861950) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 5435957261) (lf 136348368306266) (lf 5435957261) (lf 5435957261)) (node (lf 12819308695) (lf 136347495694400) (lf 12819308695) (lf 12819308695)) (node (lf 193520556769360) (lf 7231790286609372577804) (lf 193520556769360) (lf 193520556769360)) (lf 3162407)) (node (node (lf 50031738707979) (lf 102258876825628) (lf 50031738707979) (lf 50031738707979)) (node (lf 4362543153) (lf 1022418279878557708) (lf 4362543153) (lf 4362543153)) (node (lf 1859755) (lf 990900779202691086) (lf 1859755) (lf 1859755)) (lf 3514795)) (node (node (lf 55528357437477) (lf 1144052852273938460) (lf 55528357437477) (lf 55528357437477)) (node (lf 13758980235) (lf 138003608682518) (lf 13758980235) (lf 13758980235)) (node (lf 2056403) (lf 1153018271965249562) (lf 2056403) (lf 2056403)) (lf 9060433948)))) (node (node (node (node (lf 1204357) (lf 774706006252159006) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 1026907583170478110) (lf 1384489) (lf 1384489)) (node (lf 1062970472097464460) (lf 1022421580024102948) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023655) (lf 1153018272636338212) (lf 2023655) (lf 2023655))) (node (node (lf 11476787339) (lf 9060483136) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 927843783054721082) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609976631447) (lf 140754334285892) (lf 122609976631447) (lf 122609976631447)) (lf 3260675)) (node (node (lf 945840594210685075) (lf 1144040758115811430) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 2039993) (lf 9150621000632472748108) (lf 2039993) (lf 2039993)) (node (lf 108203214782563847118798886) (lf 1153025967607234572) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506491)) (node (node (lf 2080563215) (lf 139646432968732) (lf 2080563215) (lf 2080563215)) (node (lf 15369609413) (lf 1022424877082640398) (lf 15369609413) (lf 15369609413)) (node (lf 1957999) (lf 1153018271562596372) (lf 1957999) (lf 1957999)) (lf 3408249))) (node (node (node (lf 565253) (lf 1035914784774340638) (lf 565253) (lf 565253)) (node (lf 12416524453) (lf 1144001175227154462) (lf 12416524453) (lf 12416524453)) (node (lf 1071970524325265550) (lf 1022435873809694758) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 141303956185273) (lf 990899681972748336) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 918828891447050372) (lf 1035940073407561804) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781442908838841073806) (lf 9150548933142830039098) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 66526963769369) (lf 17181728848) (lf 66526963769369) (lf 66526963769369)) (lf 3244303)) (node (node (lf 10671546515) (lf 1116979577059786780) (lf 10671546515) (lf 10671546515)) (node (lf 2072749) (lf 1144031961552781398) (lf 2072749) (lf 2072749)) (node (lf 16712016101) (lf 5534689832924518449166) (lf 16712016101) (lf 16712016101)) (lf 3260743)) (node (node (lf 855771350710796430) (lf 1135020364117164060) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8486466157489772093574) (lf 1022418280415428628) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16040714415) (lf 1153040261795479572) (lf 16040714415) (lf 16040714415)) (lf 3441023))) (node (node (node (lf 335877) (lf 1144008872278605868) (lf 335877) (lf 335877)) (node (lf 12550791339) (lf 1144008871808335916) (lf 12550791339) (lf 12550791339)) (node (lf 1728659) (lf 140752723509296) (lf 1728659) (lf 1728659)) (node (lf 1711436586065756268) (lf 8560262128882793775160) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 113811198828687) (lf 1026938371845161046) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702673) (lf 1117005965339246656) (lf 11879702673) (lf 11879702673)) (node (lf 16980353229) (lf 17181687907) (lf 16980353229) (lf 16980353229)) (lf 3244315)) (node (node (lf 12416393367) (lf 837765192095219740) (lf 12416393367) (lf 12416393367)) (node (lf 17114325179) (lf 1144040757645852768) (lf 17114325179) (lf 17114325179)) (node (lf 614443) (lf 1153006176531857422) (lf 614443) (lf 614443)) (lf 3227993)) (node (node (lf 10625612833327407104016) (lf 126450683084828) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 14564270277) (lf 140754333892628) (lf 14564270277) (lf 14564270277)) (node (lf 958515) (lf 990896381692985366) (lf 958515) (lf 958515)) (lf 102263507337244))) (node (node (node (lf 1646737) (lf 927843786745823290) (lf 1646737) (lf 1646737)) (node (lf 11611234469) (lf 918829987938271278) (lf 11611234469) (lf 11611234469)) (node (lf 120960373522580) (lf 1022424880303865918) (lf 120960373522580) (lf 120960373522580)) (node (lf 141304358756543) (lf 122060556238916) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 9731956877) (lf 125353251864672) (lf 9731956877) (lf 9731956877)) (node (lf 12819161239) (lf 1117019159478976576) (lf 12819161239) (lf 12819161239)) (node (lf 1892579) (lf 675616915288408076) (lf 1892579) (lf 1892579)) (lf 3375405)) (node (node (lf 85232590957989897477251082) (lf 102260621656092) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13356277955) (lf 1022435872064864268) (lf 13356277955) (lf 13356277955)) (node (lf 9224444023323630321834) (lf 1153040261392826382) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3359079)) (node (node (lf 11611185315) (lf 783713200876404766) (lf 11611185315) (lf 11611185315)) (node (lf 1679437) (lf 1022413882771505178) (lf 1679437) (lf 1679437)) (node (lf 8121131109) (lf 990896381961420826) (lf 8121131109) (lf 8121131109)) (lf 9060483100))))) (node (node (node (node (node (lf 548869) (lf 126452763508764) (lf 548869) (lf 548869)) (node (lf 15369347237) (lf 7896044219945569435678) (lf 15369347237) (lf 15369347237)) (node (lf 12249124497688531386380) (lf 1022435873004388378) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523800679) (lf 120956614475802) (lf 8523800679) (lf 8523800679))) (node (node (lf 1138699) (lf 1116994971095728186) (lf 1138699) (lf 1138699)) (node (lf 15906250925) (lf 9150548926545760272430) (lf 15906250925) (lf 15906250925)) (node (lf 12618104419557713788950) (lf 1044959920871243838) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9445881521099733975230) (lf 14899970128) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1543675923) (lf 138547391594592) (lf 1543675923) (lf 1543675923)) (node (lf 135252682408102) (lf 927853679867445324) (lf 135252682408102) (lf 135252682408102)) (node (lf 59930162274341) (lf 1153006176397639692) (lf 59930162274341) (lf 59930162274341)) (lf 3244337)) (node (node (lf 102265185853586) (lf 1135009369000722460) (lf 102265185853586) (lf 102265185853586)) (node (lf 8338874188302428700867) (lf 1044959917515800588) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8389500973) (lf 675621313334919188) (lf 8389500973) (lf 8389500973)) (lf 3391851))) (node (node (node (lf 1204363) (lf 86870344597534) (lf 1204363) (lf 1204363)) (node (lf 3288670245) (lf 918821191442595870) (lf 3288670245) (lf 3288670245)) (node (lf 12322920481182758551622) (lf 124809335046180) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13872496543863466164280) (lf 140752253648932) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1155085) (lf 138547391594560) (lf 1155085) (lf 1155085)) (node (lf 105015240155303) (lf 1116994970222854202) (lf 105015240155303) (lf 105015240155303)) (node (lf 9076798002144061571270) (lf 124809335324742) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178761)) (node (node (lf 10268876947) (lf 774706000279355420) (lf 10268876947) (lf 10268876947)) (node (lf 11585104751532957909034) (lf 1035941170838765646) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9076870068535266394310) (lf 1153030365653811212) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375425)) (node (node (lf 34636696838159) (lf 1026932871938015260) (lf 34636696838159) (lf 34636696838159)) (node (lf 56630687948871) (lf 138003474399246) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523735087) (lf 990896381558767636) (lf 8523735087) (lf 8523735087)) (lf 3219847))) (node (node (node (lf 1105927) (lf 783720902088310828) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 1144001175227203614) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 1022418282294476848) (lf 53331750412361) (lf 53331750412361)) (node (lf 1153058410315055288) (lf 990910677089189936) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 81605370651179753903570950) (lf 113258623877198) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 35737416622125) (lf 1026922976333529146) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711885015) (lf 138003609223256) (lf 16711885015) (lf 16711885015)) (lf 3195157)) (node (node (lf 1677910037) (lf 94562295316508) (lf 1677910037) (lf 1677910037)) (node (lf 69823350956091) (lf 9372062999808240975958) (lf 69823350956091) (lf 69823350956091)) (node (lf 16712016041) (lf 5682272792713718054926) (lf 16712016041) (lf 16712016041)) (lf 3178833)) (node (node (lf 8191210140077751713934) (lf 1035945568885194780) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5973286983) (lf 1130512368053829652) (lf 5973286983) (lf 5973286983)) (node (lf 17248919729) (lf 6493947550754970746902) (lf 17248919729) (lf 17248919729)) (lf 125353386082309))) (node (node (node (lf 79791760605869320014184452) (lf 963865986695086126) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1417261) (lf 1026915279752134700) (lf 1417261) (lf 1417261)) (node (lf 14564352149) (lf 124806918438968) (lf 14564352149) (lf 14564352149)) (node (lf 17249050845) (lf 990899682912272446) (lf 17249050845) (lf 17249050845))) (node (node (lf 7600842271574514024582) (lf 1144031962022789206) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3959840787) (lf 6443188288) (lf 3959840787) (lf 3959840787)) (node (lf 140202699514015) (lf 6493893502061884063756) (lf 140202699514015) (lf 140202699514015)) (lf 3244321)) (node (node (lf 1269787) (lf 95663551791132) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 1022398488668962828) (lf 17114325167) (lf 17114325167)) (node (lf 1941707) (lf 990888684574605326) (lf 1941707) (lf 1941707)) (lf 3440987)) (node (node (lf 2617548835) (lf 1135032458745249820) (lf 2617548835) (lf 2617548835)) (node (lf 6107537483) (lf 1022418280549646358) (lf 6107537483) (lf 6107537483)) (node (lf 811059) (lf 1153040261929697302) (lf 811059) (lf 811059)) (lf 113254932381701)))) (node (node (node (node (lf 155659) (lf 138546786828293) (lf 155659) (lf 155659)) (node (lf 10846892702916925472774) (lf 9297996769550045495326) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 121509793849485) (lf 138003608715290) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712130791) (lf 122060555894810) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812062219) (lf 113258623778880) (lf 1812062219) (lf 1812062219)) (node (lf 8707655931444491223180) (lf 1035923578652721198) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122610110881991) (lf 124807723745348) (lf 122610110881991) (lf 122610110881991)) (node (lf 17249067261) (lf 122060556402776) (lf 17249067261) (lf 17249067261))) (node (node (lf 5570256915) (lf 1035953267681312868) (lf 5570256915) (lf 5570256915)) (node (lf 1515577) (lf 112156629221452) (lf 1515577) (lf 1515577)) (node (lf 130307766132901) (lf 990888684440387596) (lf 130307766132901) (lf 130307766132901)) (lf 3227961)) (node (node (lf 1946378253) (lf 117653516058652) (lf 1946378253) (lf 1946378253)) (node (lf 11953940559313576148996) (lf 1022399588314824718) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941709) (lf 990876590349172756) (lf 1941709) (lf 1941709)) (lf 3285391))) (node (node (node (lf 1597587) (lf 963857190602063902) (lf 1597587) (lf 1597587)) (node (lf 7046832169) (lf 9371873817837565493278) (lf 7046832169) (lf 7046832169)) (node (lf 113813078204559) (lf 140754334023716) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303956300009) (lf 990896382766727206) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 95117487743115) (lf 139647037456448) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403519221903) (lf 9150503897146556252218) (lf 131403519221903) (lf 131403519221903)) (node (lf 9076798002144061472918) (lf 124809065988176) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293449)) (node (node (lf 1237015) (lf 918821190502694940) (lf 1237015) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 9298194954321929224270) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66527500755045) (lf 990910674673270796) (lf 66527500755045) (lf 66527500755045)) (lf 3195205)) (node (node (lf 105014032031887) (lf 1144026463994478620) (lf 105014032031887) (lf 105014032031887)) (node (lf 98531217821735768226848774) (lf 140752723230734) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958095) (lf 7969885233938512265236) (lf 1958095) (lf 1958095)) (lf 3441021))) (node (node (node (lf 581639) (lf 927836090164428844) (lf 581639) (lf 581639)) (node (lf 3020251147) (lf 9372080983420424912926) (lf 3020251147) (lf 3020251147)) (node (lf 12396644407632368042000) (lf 138000521101360) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1007707) (lf 140752253747248) (lf 1007707) (lf 1007707))) (node (node (lf 96216999387275) (lf 1117005966212005966) (lf 96216999387275) (lf 96216999387275)) (node (lf 11215841098488869093392) (lf 1144016568389992506) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711884953) (lf 15235530972) (lf 16711884953) (lf 16711884953)) (lf 3326229)) (node (node (lf 204821) (lf 94564040146972) (lf 204821) (lf 204821)) (node (lf 34638576082975) (lf 138546787385434) (lf 34638576082975) (lf 34638576082975)) (node (lf 893003) (lf 990874390923231246) (lf 893003) (lf 893003)) (lf 3342673)) (node (node (lf 4362313753) (lf 6443188252) (lf 4362313753) (lf 4362313753)) (node (lf 7047028805) (lf 1130522263658627092) (lf 7047028805) (lf 7047028805)) (node (lf 130857723297968) (lf 1153006177068728342) (lf 130857723297968) (lf 130857723297968)) (lf 86863432089607))) (node (node (node (lf 1646727) (lf 1026916381478387758) (lf 1646727) (lf 1646727)) (node (lf 11068262641749675245580) (lf 7600896323561772761134) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14832836805) (lf 124809335210040) (lf 14832836805) (lf 14832836805)) (node (lf 1720444884832141422) (lf 990910678028714046) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 3288473615) (lf 9060483162) (lf 3288473615) (lf 3288473615)) (node (lf 1351829) (lf 139646433181760) (lf 1351829) (lf 1351829)) (node (lf 139652943691934) (lf 1152999579327774732) (lf 139652943691934) (lf 139652943691934)) (lf 3195173)) (node (node (lf 50031738724379) (lf 1116988373152940060) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356228145) (lf 1022407284762116108) (lf 35738356228145) (lf 35738356228145)) (node (lf 1958091) (lf 990896381156114446) (lf 1958091) (lf 1958091)) (lf 3318163)) (node (node (lf 11476983971) (lf 1144040757645852700) (lf 11476983971) (lf 11476983971)) (node (lf 6107521035) (lf 1022435872735952918) (lf 6107521035) (lf 6107521035)) (node (lf 2023651) (lf 990882088310046746) (lf 2023651) (lf 2023651)) (lf 117656804573212)))) (node (node (node (node (lf 548899) (lf 139646903238684) (lf 548899) (lf 548899)) (node (lf 15503515811) (lf 963857187447767070) (lf 15503515811) (lf 15503515811)) (node (lf 1062970472097464516) (lf 1022408385884373028) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114783959) (lf 8560036937906308562980) (lf 17114783959) (lf 17114783959))) (node (node (lf 11476770955) (lf 9060433984) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994319) (lf 9150620984139798331438) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311441649815) (lf 138003609059396) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162371) (lf 127558248792168) (lf 3162371) (lf 3162371))) (node (node (lf 10403111059) (lf 1144039658738401380) (lf 10403111059) (lf 10403111059)) (node (lf 11511308769138242289688) (lf 1117004865827766348) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1062975421309026468) (lf 855760900383555596) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3391803)) (node (node (lf 2080595991) (lf 126450682822684) (lf 2080595991) (lf 2080595991)) (node (lf 15369543875) (lf 1022407284896333838) (lf 15369543875) (lf 15369543875)) (node (lf 15906676909) (lf 990882087907393556) (lf 15906676909) (lf 15906676909)) (lf 3424627))) (node (node (node (lf 106501) (lf 86870479077406) (lf 106501) (lf 106501)) (node (lf 12416524455) (lf 1026907583170691102) (lf 12416524455) (lf 12416524455)) (node (lf 131406606491791) (lf 1022424878693253158) (lf 131406606491791) (lf 131406606491791)) (node (lf 136905775456441) (lf 990896383437815856) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 774698310208405636) (lf 112159112298572) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403384938639) (lf 9298086856935755857978) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526963769431) (lf 15235530832) (lf 66526963769431) (lf 66526963769431)) (lf 3293453)) (node (node (lf 10256777031044749778950) (lf 86867861291036) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1532077) (lf 1035945568885276758) (lf 1532077) (lf 1532077)) (node (lf 15638257893) (lf 1044956069225103372) (lf 15638257893) (lf 15638257893)) (lf 3162439)) (node (node (lf 122606218043535) (lf 1026933971449659420) (lf 122606218043535) (lf 122606218043535)) (node (lf 7896134315035445444742) (lf 1022407285298987028) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911023) (lf 120956211822612) (lf 16040911023) (lf 16040911023)) (lf 3359103))) (node (node (node (lf 1630343) (lf 1026915281966759980) (lf 1630343) (lf 1630343)) (node (lf 12550774955) (lf 94564040310828) (lf 12550774955) (lf 12550774955)) (node (lf 6107586579) (lf 138003474677808) (lf 6107586579) (lf 6107586579)) (node (lf 2056379) (lf 999903583229427768) (lf 2056379) (lf 2056379))) (node (node (lf 96217938911371) (lf 117656670437462) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524526737) (lf 112156629106752) (lf 97318524526737) (lf 97318524526737)) (node (lf 1558312547386998810) (lf 17181925596) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3277079)) (node (node (lf 729113) (lf 1116987273641295900) (lf 729113) (lf 729113)) (node (lf 11732696719620923932702) (lf 1144039658134208608) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 909355) (lf 7010456380421731205134) (lf 909355) (lf 909355)) (lf 3473751)) (node (node (lf 6510092317) (lf 138546787336220) (lf 6510092317) (lf 6510092317)) (node (lf 13490512069) (lf 138003608666132) (lf 13490512069) (lf 13490512069)) (node (lf 974965) (lf 1153018271696814102) (lf 974965) (lf 974965)) (lf 94567060045852))) (node (node (node (lf 1646725) (lf 1144009971790233646) (lf 1646725) (lf 1646725)) (node (lf 11068532859376786243596) (lf 927837185984954414) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 120960776290500) (lf 1044959920468590648) (lf 120960776290500) (lf 120960776290500)) (node (lf 14093884496544902529086) (lf 140752388079678) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 401425) (lf 138547391594586) (lf 401425) (lf 401425)) (node (lf 16577454265) (lf 138546787385408) (lf 16577454265) (lf 16577454265)) (node (lf 827491) (lf 990873291277369356) (lf 827491) (lf 827491)) (lf 3211559)) (node (node (lf 85231410240267290920763402) (lf 918836583665713180) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1441187619047669808) (lf 1022424876948422668) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2056395) (lf 1153030365788028942) (lf 2056395) (lf 2056395)) (lf 3375461)) (node (node (lf 10773096719422698307588) (lf 774706001621647390) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13893198019) (lf 1044959918186889238) (lf 13893198019) (lf 13893198019)) (node (lf 1859795) (lf 990893083426488346) (lf 1859795) (lf 1859795)) (lf 6442680325)))) (node (node (node (node (lf 1335429) (lf 774706006386376734) (lf 1335429) (lf 1335429)) (node (lf 2751782949) (lf 1035914782559436830) (lf 2751782949) (lf 2751782949)) (node (lf 1062970472097415308) (lf 1022424878559035428) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023639) (lf 990893084097576996) (lf 2023639) (lf 2023639))) (node (node (lf 13624270987) (lf 125353251864640) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 963872580610555962) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 118211661586583) (lf 124807857963078) (lf 118211661586583) (lf 118211661586583)) (lf 3416479)) (node (node (lf 1220629) (lf 1135043454465704056) (lf 1220629) (lf 1220629)) (node (lf 16711622825) (lf 9372062994310682837068) (lf 16711622825) (lf 16711622825)) (node (lf 108203214755541699262988326) (lf 990899679556829196) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3522875)) (node (node (lf 4228112407) (lf 927853678659469340) (lf 4228112407) (lf 4228112407)) (node (lf 8412634141899923931268) (lf 1022425976594284558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523735143) (lf 990893083023835156) (lf 8523735143) (lf 8523735143)) (lf 3424633))) (node (node (node (lf 1155205) (lf 1116979578067157022) (lf 1155205) (lf 1155205)) (node (lf 15637749925) (lf 1026907583170740254) (lf 15637749925) (lf 15637749925)) (node (lf 1071978770998050958) (lf 124809335062566) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 141303956054201) (lf 1153029268558086192) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 918828891648401540) (lf 1117004866700378188) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959783715651726) (lf 9298122885732774887482) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12691792317210438467608) (lf 17181925456) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3260687)) (node (node (lf 14429642899) (lf 1134993975837704220) (lf 14429642899) (lf 14429642899)) (node (lf 16912957612) (lf 9150611998930776129622) (lf 16912957612) (lf 16912957612)) (node (lf 15638241481) (lf 7969660050658608447502) (lf 15638241481) (lf 15638241481)) (lf 3342663)) (node (node (lf 999886538786652302) (lf 1144027563506122780) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8486466157489704943750) (lf 1130504671472320532) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 17248936169) (lf 122060555845652) (lf 17248936169) (lf 17248936169)) (lf 3473791))) (node (node (node (lf 204817) (lf 837765197128482862) (lf 204817) (lf 204817)) (node (lf 11745452171) (lf 9150503889449974857772) (lf 11745452171) (lf 11745452171)) (node (lf 14430134467) (lf 140754334122032) (lf 14430134467) (lf 14430134467)) (node (lf 208915598884980) (lf 1153040264211398712) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 6420178585566483398790) (lf 1035945571099918422) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879686313) (lf 1144027563506122816) (lf 11879686313) (lf 11879686313)) (node (lf 16913244364) (lf 17181728990) (lf 16913244364) (lf 16913244364)) (lf 3277083)) (node (node (lf 14563877015) (lf 95661806960668) (lf 14563877015) (lf 14563877015)) (node (lf 105015911243935) (lf 1135043453861691488) (lf 105015911243935) (lf 105015911243935)) (node (lf 109412288176133264657432618) (lf 990883187016384526) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3277145)) (node (node (lf 10625756948515482959888) (lf 136347495694364) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 15638012101) (lf 1022401787874983958) (lf 15638012101) (lf 15638012101)) (node (lf 974947) (lf 999903580947726358) (lf 974947) (lf 974947)) (lf 102263641554972))) (node (node (node (lf 1384601) (lf 102263507599418) (lf 1384601) (lf 1384601)) (node (lf 11611234445) (lf 9150503890549486485550) (lf 11611234445) (lf 11611234445)) (node (lf 120960776175764) (lf 1022425979815510078) (lf 120960776175764) (lf 120960776175764)) (node (lf 140204310388959) (lf 140752253911108) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 11879456911) (lf 125353386082400) (lf 11879456911) (lf 11879456911)) (node (lf 16577454247) (lf 1135033558256894016) (lf 16577454247) (lf 16577454247)) (node (lf 1859779) (lf 990874390789013516) (lf 1859779) (lf 1859779)) (lf 3457325)) (node (node (lf 102815008776339) (lf 102261024309276) (lf 102815008776339) (lf 102815008776339)) (node (lf 13624713411) (lf 1130522263121756172) (lf 13624713411) (lf 13624713411)) (node (lf 8389501029) (lf 122060555796494) (lf 8389501029) (lf 8389501029)) (lf 3424615)) (node (node (lf 15369281699) (lf 783713203023888414) (lf 15369281699) (lf 15369281699)) (node (lf 42336231399437) (lf 1022418280818081818) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389566565) (lf 999903581216161818) (lf 8389566565) (lf 8389566565)) (lf 125351036682245))))) (node (node (node (node (node (lf 90119) (lf 126452897726492) (lf 90119) (lf 90119)) (node (lf 8412490009117514285188) (lf 837756398149779486) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249124496039062568972) (lf 124809334964250) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523800663) (lf 140747823775770) (lf 8523800663) (lf 8523800663))) (node (node (lf 1006739467) (lf 1144016568860000314) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 9298122879135705120814) (lf 130304007577741) (lf 130304007577741)) (node (lf 12618104419007622332438) (lf 140752723623998) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9445881521099197104318) (lf 127558113624144) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1812111379) (lf 138547525812320) (lf 1812111379) (lf 1812111379)) (node (lf 135252682408086) (lf 9150512914241415659596) (lf 135252682408086) (lf 135252682408086)) (node (lf 64328208785445) (lf 7231862344203410636812) (lf 64328208785445) (lf 64328208785445)) (lf 3309873)) (node (node (lf 102265185853578) (lf 1144016568389681180) (lf 102265185853578) (lf 102265185853578)) (node (lf 1613893) (lf 140752723214348) (lf 1613893) (lf 1613893)) (node (lf 7315497005) (lf 7969669061156398088212) (lf 7315497005) (lf 7315497005)) (lf 3457387))) (node (node (node (lf 1335435) (lf 86870478815262) (lf 1335435) (lf 1335435)) (node (lf 3825541157) (lf 918821191845249054) (lf 3825541157) (lf 3825541157)) (node (lf 12322920481182758551566) (lf 138003474579492) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13872496543863466033208) (lf 990888686185218086) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 42334217805837) (lf 138547525812288) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 1135009369000771642) (lf 97318524477583) (lf 97318524477583)) (node (lf 8191327264458147414166) (lf 124809469542470) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211529)) (node (node (lf 10268876947) (lf 783713199668314140) (lf 10268876947) (lf 10268876947)) (node (lf 11585104751532957909018) (lf 1117005965339394126) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9076870068535266394278) (lf 972854491232206860) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522881)) (node (node (lf 87421577519247) (lf 1035940071326973980) (lf 87421577519247) (lf 87421577519247)) (node (lf 98530627489893313900199942) (lf 124809469083662) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449731119) (lf 1153025968144105492) (lf 7449731119) (lf 7449731119)) (lf 3375485))) (node (node (node (lf 122887) (lf 837764097616855084) (lf 122887) (lf 122887)) (node (lf 3154485291) (lf 9371972897029367824414) (lf 3154485291) (lf 3154485291)) (node (lf 101553310987325458780586000) (lf 1022421580829409328) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1121531562716496056) (lf 1153040263674527792) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 81605370723237347941498886) (lf 113258623926350) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 35737416605737) (lf 1035930175722487866) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564384921) (lf 1044959922616074328) (lf 14564384921) (lf 14564384921)) (lf 3227925)) (node (node (lf 204823) (lf 918828887084204060) (lf 204823) (lf 204823)) (node (lf 35738356146207) (lf 125351037239386) (lf 35738356146207) (lf 35738356146207)) (node (lf 9150634525732254580904) (lf 6493929531958414721038) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211601)) (node (node (lf 4362330141) (lf 1117010363385823260) (lf 4362330141) (lf 4362330141)) (node (lf 7047028807) (lf 124804502519828) (lf 7047028807) (lf 7047028807)) (node (lf 17248886961) (lf 7010456384819777716246) (lf 17248886961) (lf 17248886961)) (lf 126452897726469))) (node (node (node (lf 1187975) (lf 95666437832750) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 1116987273641721900) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832787653) (lf 138001057972280) (lf 14832787653) (lf 14832787653)) (node (lf 16980484317) (lf 1153029269497610302) (lf 16980484317) (lf 16980484317))) (node (node (lf 1187857) (lf 6443188229) (lf 1187857) (lf 1187857)) (node (lf 1515685) (lf 125351037190208) (lf 1515685) (lf 1515685)) (node (lf 139652943757518) (lf 639588118269378572) (lf 139652943757518) (lf 139652943757518)) (lf 3277089)) (node (node (lf 32437673631771) (lf 95663954444316) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325151) (lf 1130484879725854732) (lf 17114325151) (lf 17114325151)) (node (lf 1941675) (lf 1153018271159943182) (lf 1941675) (lf 1941675)) (lf 3473755)) (node (node (lf 2885984291) (lf 1144039658134208540) (lf 2885984291) (lf 2885984291)) (node (lf 5302214723) (lf 1022424877619511318) (lf 5302214723) (lf 5302214723)) (node (lf 679987) (lf 122060555862038) (lf 679987) (lf 679987)) (lf 113258623778844)))) (node (node (node (node (lf 548875) (lf 138547391594524) (lf 548875) (lf 548875)) (node (lf 10847144904496058220550) (lf 9371783745845017919518) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 121509793800333) (lf 1044959918455324698) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712130775) (lf 1044956070164627482) (lf 16712130775) (lf 16712130775))) (node (node (lf 5033385995) (lf 113258757996608) (lf 5033385995) (lf 5033385995)) (node (lf 1433647) (lf 1116988373153349678) (lf 1433647) (lf 1433647)) (node (lf 135804653084887) (lf 1022435875822960708) (lf 135804653084887) (lf 135804653084887)) (node (lf 17249067257) (lf 1044956074325377112) (lf 17249067257) (lf 17249067257))) (node (node (lf 10134659219) (lf 1117018060839911524) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023593) (lf 1117004865827717196) (lf 66524816023593) (lf 66524816023593)) (node (lf 128108474179749) (lf 1153018271025725452) (lf 128108474179749) (lf 128108474179749)) (lf 3277113)) (node (node (lf 1946329101) (lf 6040322076) (lf 1946329101) (lf 1946329101)) (node (lf 11953940561512800755716) (lf 1130485979371716622) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1941677) (lf 999883789603913748) (lf 1941677) (lf 1941677)) (lf 3482023))) (node (node (node (lf 1597603) (lf 963857190736281630) (lf 1597603) (lf 1597603)) (node (lf 7046897705) (lf 963857188119035934) (lf 7046897705) (lf 7046897705)) (node (lf 122609439694991) (lf 1022413883576811558) (lf 122609439694991) (lf 122609439694991)) (node (lf 141303956299993) (lf 990893084902883376) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 112709673787531) (lf 927853682350473292) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015105904807) (lf 9298077849736501100602) (lf 105015105904807) (lf 105015105904807)) (node (lf 9076798001593970114710) (lf 138003205521488) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326217)) (node (node (lf 10256524826167014998022) (lf 927828389891653660) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819325083) (lf 9298276019115222040654) (lf 12819325083) (lf 12819325083)) (node (lf 66527500754985) (lf 8560262104693537964044) (lf 66527500754985) (lf 66527500754985)) (lf 3227973)) (node (node (lf 122606218076303) (lf 963883575726948380) (lf 122606218076303) (lf 122606218076303)) (node (lf 118211393167559) (lf 140754333843470) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958063) (lf 990900779605344276) (lf 1958063) (lf 1958063)) (lf 3473789))) (node (node (node (lf 1171591) (lf 963864887183458348) (lf 1171591) (lf 1171591)) (node (lf 3959808043) (lf 783720899605282860) (lf 3959808043) (lf 3959808043)) (node (lf 1728595) (lf 1022435874480783408) (lf 1728595) (lf 1728595)) (node (lf 1007675) (lf 140752387964976) (lf 1007675) (lf 1007675))) (node (node (lf 96217938927759) (lf 1135020364721520718) (lf 96217938927759) (lf 96217938927759)) (node (lf 11215908654132681310224) (lf 9298276008120105762874) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1117012018962432152) (lf 16846143708) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3162391)) (node (node (lf 3825410069) (lf 94564442800156) (lf 3825410069) (lf 3825410069)) (node (lf 69823216705583) (lf 139646433230938) (lf 69823216705583) (lf 69823216705583)) (node (lf 892971) (lf 999881590177972238) (lf 892971) (lf 892971)) (lf 3359063)) (node (node (lf 6509797401) (lf 125351037190172) (lf 6509797401) (lf 6509797401)) (node (lf 5973352521) (lf 124809334915092) (lf 5973352521) (lf 5973352521)) (node (lf 140753462198448) (lf 990882088041611286) (lf 140753462198448) (lf 140753462198448)) (lf 86870478536732))) (node (node (node (lf 1187973) (lf 1035923580733145134) (lf 1187973) (lf 1187973)) (node (lf 11068532859376786292772) (lf 7896044228741662457902) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14832836757) (lf 138003474743352) (lf 14832836757) (lf 14832836757)) (node (lf 14093884496544902529086) (lf 1153040264614051902) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5435957263) (lf 125353251864666) (lf 5435957263) (lf 5435957263)) (node (lf 12349374612) (lf 125351037239360) (lf 12349374612) (lf 12349374612)) (node (lf 1144036915261587614) (lf 5534689831825006821388) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3260709)) (node (node (lf 50031738740763) (lf 1135002771930857500) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592313) (lf 1022408384273760268) (lf 4362592313) (lf 4362592313)) (node (lf 1958059) (lf 999903580410855438) (lf 1958059) (lf 1958059)) (lf 3375457)) (node (node (lf 1017906985415508131) (lf 1135043453861691420) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 13893214411) (lf 124809334931478) (lf 13893214411) (lf 13893214411)) (node (lf 2023635) (lf 990883187821690906) (lf 2023635) (lf 2023635)) (lf 6040027141)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646432673799) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 86867458916382) (lf 15503581351) (lf 15503581351)) (node (lf 990904631520952460) (lf 1022413883442593828) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2089207) (lf 1153012775078117412) (lf 2089207) (lf 2089207))) (node (node (lf 13624254603) (lf 8926265408) (lf 13624254603) (lf 13624254603)) (node (lf 34637770711055) (lf 9298194936729743179822) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804250415255) (lf 1044959921273897028) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195139) (lf 17181688028) (lf 3195139) (lf 3195139))) (node (node (lf 14161207443) (lf 1117019160351539302) (lf 14161207443) (lf 14161207443)) (node (lf 1515689) (lf 1135019264605683788) (lf 1515689) (lf 1515689)) (node (lf 57731273252903) (lf 7969849200743446724620) (lf 57731273252903) (lf 57731273252903)) (lf 3440955)) (node (node (lf 2080595983) (lf 136347495432220) (lf 2080595983) (lf 2080595983)) (node (lf 13758963909) (lf 1022408384407977998) (lf 13758963909) (lf 13758963909)) (node (lf 16980484301) (lf 990883187419037716) (lf 16980484301) (lf 16980484301)) (lf 3252619))) (node (node (node (lf 172037) (lf 1026907585385365534) (lf 172037) (lf 172037)) (node (lf 15637749927) (lf 1035914782559649822) (lf 15637749927) (lf 15637749927)) (node (lf 1071978770998051014) (lf 1022425978204897318) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136905775325369) (lf 999903582692556848) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 918813498284261508) (lf 112159246516300) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7010555477762724118670) (lf 963872580879171642) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 66526426882121) (lf 16846143568) (lf 66526426882121) (lf 66526426882121)) (lf 3162383)) (node (node (lf 10671562903) (lf 1026907583170199580) (lf 10671562903) (lf 10671562903)) (node (lf 2072763) (lf 1117010363385905238) (lf 2072763) (lf 2072763)) (node (lf 136904835916005) (lf 140752253452300) (lf 136904835916005) (lf 136904835916005)) (lf 3211591)) (node (node (lf 122608365592727) (lf 1035941170838618140) (lf 122608365592727) (lf 122608365592727)) (node (lf 8486430125394151096454) (lf 1022408384810631188) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114718415) (lf 140747421122580) (lf 17114718415) (lf 17114718415)) (lf 3383707))) (node (node (node (lf 204807) (lf 1035922481221517356) (lf 204807) (lf 204807)) (node (lf 11611234443) (lf 94564442964012) (lf 11611234443) (lf 11611234443)) (node (lf 1761491) (lf 1044959919931719728) (lf 1761491) (lf 1761491)) (node (lf 2072701) (lf 1153025970560024632) (lf 2072701) (lf 2072701))) (node (node (lf 113810124955787) (lf 117656804655190) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879702701) (lf 1117004865827602496) (lf 11879702701) (lf 11879702701)) (node (lf 12765696388194831515674) (lf 127558584352872) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293463)) (node (node (lf 5973155865) (lf 1135001672419213340) (lf 5973155865) (lf 5973155865)) (node (lf 12819325103) (lf 1117019159478976608) (lf 12819325103) (lf 12819325103)) (node (lf 811083) (lf 990876589946519566) (lf 811083) (lf 811083)) (lf 3490135)) (node (node (lf 6510092313) (lf 139646433181724) (lf 6510092313) (lf 6510092313)) (node (lf 14564270279) (lf 1044959918052671508) (lf 14564270279) (lf 14564270279)) (node (lf 958563) (lf 7969822184643240591382) (lf 958563) (lf 958563)) (lf 95666437472284))) (node (node (node (lf 1253521) (lf 102263507386426) (lf 1253521) (lf 1253521)) (node (lf 11879686315) (lf 95663954591790) (lf 11879686315) (lf 11879686315)) (node (lf 120960776290452) (lf 140752723574840) (lf 120960776290452) (lf 120960776290452)) (node (lf 141304358953183) (lf 7969885260326791331908) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 663569) (lf 139646903238746) (lf 663569) (lf 663569)) (node (lf 12416508055) (lf 139646433230912) (lf 12416508055) (lf 12416508055)) (node (lf 843875) (lf 999880490532110348) (lf 843875) (lf 843875)) (lf 3227943)) (node (node (lf 85232590831888008332066826) (lf 927843783054671900) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 1022425976460066828) (lf 4765294659) (lf 4765294659)) (node (lf 2056363) (lf 120955809169422) (lf 2056363) (lf 2056363)) (lf 3424613)) (node (node (lf 10773348921001831055364) (lf 774706003769131038) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893197963) (lf 140754333909014) (lf 13893197963) (lf 13893197963)) (node (lf 137455464104146) (lf 1153022670011826202) (lf 137455464104146) (lf 137455464104146)) (lf 8926265372)))) (node (node (node (node (lf 1597573) (lf 783713205506916382) (lf 1597573) (lf 1597573)) (node (lf 3288670247) (lf 1116979577060065310) (lf 3288670247) (lf 3288670247)) (node (lf 1695823) (lf 1022425978070679588) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 990896382632509476) (lf 2039929) (lf 2039929))) (node (node (lf 11476885643) (lf 126452763508800) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510375) (lf 102260621705274) (lf 97318524510375) (lf 97318524510375)) (node (lf 135804653068487) (lf 138001997496390) (lf 135804653068487) (lf 135804653068487)) (lf 3514795)) (node (node (lf 10182728842672787832836) (lf 1144050653720461432) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711622809) (lf 963883576398102606) (lf 16711622809) (lf 16711622809)) (node (lf 108203214782563297027211302) (lf 1153029266142167052) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3244351)) (node (node (lf 4228112399) (lf 963882476215304220) (lf 4228112399) (lf 4228112399)) (node (lf 1630279) (lf 124804099866638) (lf 1630279) (lf 1630279)) (node (lf 7449927759) (lf 1153022669609173012) (lf 7449927759) (lf 7449927759)) (lf 3449251))) (node (node (node (lf 1220741) (lf 1134993976442454046) (lf 1220741) (lf 1220741)) (node (lf 12416589993) (lf 1035914782559698974) (lf 12416589993) (lf 12416589993)) (node (lf 1071978770998018190) (lf 138003474595878) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136904835801273) (lf 1153030368069730352) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1171471) (lf 1135019265209892940) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 102261024571450) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12691900403601495359512) (lf 124809335472216) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3293455)) (node (node (lf 14429708439) (lf 1144001175226662940) (lf 14429708439) (lf 14429708439)) (node (lf 1564735) (lf 9150621006130030886998) (lf 1564735) (lf 1564735)) (node (lf 15638241449) (lf 990873291411587086) (lf 15638241449) (lf 15638241449)) (lf 3375437)) (node (node (lf 999903581552459926) (lf 117653784674332) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1646665) (lf 1022421578950361108) (lf 1646665) (lf 1646665)) (node (lf 16040927409) (lf 1044956069761974292) (lf 16040927409) (lf 16040927409)) (lf 3506559))) (node (node (node (lf 335889) (lf 95666437619758) (lf 335889) (lf 335889)) (node (lf 12550758563) (lf 963864884700430380) (lf 12550758563) (lf 12550758563)) (node (lf 14430134419) (lf 1022421581366280248) (lf 14430134419) (lf 14430134419)) (node (lf 208915598884972) (lf 122060556140600) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 7600770206283894702214) (lf 1117010364258517078) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879686289) (lf 117654187327552) (lf 11879686289) (lf 11879686289)) (node (lf 140202699579599) (lf 17181925598) (lf 140202699579599) (lf 140202699579599)) (lf 3490077)) (node (node (lf 14563877013) (lf 918829986595848220) (lf 14563877013) (lf 14563877013)) (node (lf 140200551866543) (lf 1144050653250650208) (lf 140200551866543) (lf 140200551866543)) (node (lf 1958125) (lf 1153012773601722382) (lf 1958125) (lf 1958125)) (lf 3342681)) (node (node (lf 10625756967207314849808) (lf 138546787385372) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 15638143177) (lf 1130488178931875862) (lf 15638143177) (lf 15638143177)) (node (lf 974931) (lf 1153025968278323222) (lf 974931) (lf 974931)) (lf 8926003228))) (node (node (node (lf 1646745) (lf 102263507648570) (lf 1646745) (lf 1646745)) (node (lf 11879686309) (lf 927837187193028654) (lf 11879686309) (lf 11879686309)) (node (lf 1761367) (lf 1022435875420307518) (lf 1761367) (lf 1761367)) (node (lf 140204310257855) (lf 999917877820325958) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11879456909) (lf 126452763508832) (lf 11879456909) (lf 11879456909)) (node (lf 16577454231) (lf 1144040757645852736) (lf 16577454231) (lf 16577454231)) (node (lf 1859747) (lf 1153003977374351372) (lf 1859747) (lf 1859747)) (lf 3522861)) (node (node (lf 102815008776331) (lf 1026922976333217820) (lf 102815008776331) (lf 102815008776331)) (node (lf 13624729795) (lf 124809334849548) (lf 13624729795) (lf 13624729795)) (node (lf 7315693645) (lf 140752253468686) (lf 7315693645) (lf 7315693645)) (lf 3457383)) (node (node (lf 11611218085) (lf 9371729702649489375262) (lf 11611218085) (lf 11611218085)) (node (lf 44535388872717) (lf 1022424877887946778) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523817079) (lf 1153025968546758682) (lf 8523817079) (lf 8523817079)) (lf 125353251864604))))))
set_option maxRecDepth 524288 in
private def p30152 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7827e5c7070eda1afa7d8c10502611c362b58fb10b9d1ac6386870482f705ec3584fc980a2014c18547958f3e1e542f4475b8f2e1d6a7e3c6e11f8b1e8c35b4fc38eb61e5c3724fb19f623f0a33ac6050b3a10ec1cf86750efa14627e1c5eb1f830c6c3224f098c12120c78485189f7f1e943584fb19f6e18fc7c98501099a3ec27dec1b706113eee09f83089f73014402983089f6f17ac7dac31b0c853ebe29d85c89f3b150c2e44f9386363e4c2b58faf0b9e3e747d84fb38b3a18147b24fb18bd6190c29c85430a8a191432985750ad6335466f84c508de139c7d880831dce013c21d4fb18aea15ac03380fd05be10ec1dc82ef005e081a7d7c5eb06363eb6266864491fb23ec47e80829f571bb43534fa98be611da7d3c4c10d570194355875c9f433e843544fa5879e055427884c1089a3e8e3ad8fa18f2e1d227cfc2df01053e7665e8575008600f420c8c9b17120ffc45c4f9b8caa0cf27ccc04f05812456489891501053e5e0b080828ed3131425441878c0e114426987690ee61c6c3df83290aaa19d20c2c187004a0612782c5a50c0e3c127cac28306793e4e2f885eb0a76190c17385129f230b5c2d782bc89b30ca47c484d89f1f0c2c182811502b605027c6c38106f611d27c5c5850cbd3cee32985b91e753e2638e87290ed53e1e32986130b621a0a3a9c79f0ea51e46327816d0f213e16394871c8eff1e3c3bf4f83858a0a6a7c0c3b30a491ed63da87130cdf192c33785e106493dfe76987a68e2f193c1a1816f1ef20c9c2ad87169efb11442684f7b8c9e05bc26a4f7986863a8a785c4f71e153dde302859d0cd93dd607e80de9ee70e9428c4f238ee23c8a7b8c3ef08293dbe1ee80828db31e8c36c4f6d8d560192386c7970e191c463b687109ed711442424f698a46151a7b3c58d0b913d96351866c9ec716bc2e747878f0e1572781c5ab0d011ea632486070ce11a7634e87a88d4719343da87b90d461a743d387631e06153432f4f1b8c9a0f942c18f1a9ec3096c2bd4f5f8ee21ec47998f229ebb0fbc06d843c9eb70e6c20a4f598f6e1d82791c64d09aa134c2a98f228ce7192c3394f578766123a76ac5a30ce51a1e2d586868ee319243da87b90d461a743d387631da91a7e34f87709eab09840bf8f5386b20cca79fc5851e7e19b27a8c45908b600c27a7c65506c21a227a6c24105c13d2e32a835b1d353d2632a835b0d113d1e30e813f061512b630e830a894f12b42f784a69e8b16b42bd4f4387ee0fd401846598c9619647878f418c9618142ce866e8a3f13dc28f4eef87de3bba79fcf0f0cbd3cf634686829e770d7c3414f3986ca1a0a79bc4fb09fe0862780cea70cd91cfe2028f010e7e178c3c1c6a30f061572330c6611e6b15743d387b70f053cce34f87689e63160c797c64b1e561964796c7a70d461d843da87269e570fa42d1864b0baa17643368ed109a13ca63d587629e4f0fcc1f880309da33b443b14f2581420e0c08c80308efb1df43dd4f238bbe19b2790c4fd09fe00c2199c65506653c7e303866c8e831e3c3a04f1d88ae12aa777c5991ddd3c6e3dc869d0ec61ed435187a70cb217642684f198c9619ba78bc4f90b22144a78acda7031e346a789c0db04b60d7415e4f118c3a04fc1834f0f9dfa1ed277dc64b048e3bea3bec79f0ef93c3612782988f0b1e142ae4f0b874a147a784c77f0f1e1d5277dc349058a19d477d82989e0f15743b3878f0f0d3c16326824f069e05b4765cecb0ce93c0e32684d10bb21972336c64b0cd93c0626884050ec21edc39f4eff8ec23bf63db87a68e031e3c3804efb8e021e3c3de4ef986da0c4277bc0650e1e1aae3c686aa9deb17dc08b83069de70dec1db40b5807a0a0c05a417b8f4a1b8a0bcc17b001a05e2089c1130bed016e02f805b011202a274fc61d0281123e30d8e9e8913122424785f69de307ac103437f80aa0dfc1f783b49d3b07b4131442b88563a72777c65504aa15ea776c16107be127a775c5b31dd30fbc2bd449f80a608d40414499893e12642fb4ee780aa0f640414ee58232060a771c4fb0ca6184c2fb4ee185123b7276fc32f03013b7601e80b48ddb1e9437647358f461cd276dc6491dae135419387610bb63b6635187a70cc13b5e32487130e361a8c34f87a70ed23b5626984d50bb21534330479186561c5e2f384d68a97152c33087a70d461c4c3c883250ab217a22a5c54b0a9e17a419287950f3e1c5a759ceb30ab6101a769c7b70e253b4634e87b8838b04fc0e24ecf88860f8c2024eb38b0e3aca766c64b069e169412786731d973adc1944ec989f21442763c6d30f2e1aea762c61d0bed3b0e0f882c304dd3b0616182708e4f192c2d183e90cda177c26846a18d421c9a75fcea10edd0e4e1c980309d7b081475dc4f90736145275ac64b1d693abe19385db1d5d3ae632581671d6b3ad435187a70cba17542ed8671064e3ade3dc87158f561c5275ac64b0e261ed419385e10ce13ace05382729d63110c2794eaf8652153c32d4ead8c961d843b186a30d3a1e9c3dc86590a9219b2755c64b0ce21ee434e876307ca161c75485e309a13aa632585a5048e19bc753c55d0f721e163d587849d4b17e42c1865a9d4719340b783288e4b0b142d2834906ea19bc3928ea18f6e1ed274fc4fb0b6a085c2944e9d86fe0ef274dc6170d113a661f183a50849) (ReplayFast.packedGroup 6 0x1e7a823c5f9208b160c8148eff0cb5410e7bf8328a0831d0c3b3503f896a3a4a81ec59709b619a281bc48d099d40d634f84f2a05311447ffc3e509a11986324824f0cc13ec60ce8d509f570fa426842d18d4e1c1c1684fa5896a188a7c7c24f06593e2e3a984829efb03f407144398ada10e27b9c37b07713cfe79984d09e7b14b431146758c9619d239fc64d0e7d3ce60269036972719245c944d98c9e1362784c6491e7d152e324854a9dfb013c81a4efb89ee3c223c8c3e50f213be67e48f8e830f193c0c34eaf8c923aba392c64b0e493a6607b8fa48f6f18247b947a58b4a3bea3d1c22b1df11e7e2cf8e988f3b13dc81447978bde3ffa3c7c6531e711e360248fb08f1713dc7d542a580a60a923c4c64b1df91e1e3268f7c8f0319247c5477b8ca63cf23b9c0931dc9147627b851c8653193c194450989ea142228cc4f70a3107de01c81f683eb00e40fa438b80760e2a1c6c03b071902a601a80a8815700d40554133809204ca098c049026104d60248134825f01240974121806e0482061c0470185031e02380c6818b011c06240c9808e0322107c04b041d0836025820c824700dc091438f80760e3a0fcc03903f1047e01b811e875301341d443ab809a0eaa1d3c04d074d0eb602683ac8ce3192c338451b89ee146a3a7c7b70ef51d2e3db874e802f1e3400b47318f1a1cc2377c78d0ddd1af63c686bc8e771e343a547398f1a1cea34cc7970d311cbe3cb872e8def1e5c37b46d38f2e1b4a363c7970d8d1ca63cb87388dff1ca437f47578ee61d5a36fc7730dbd1db63c787868e671e7c3ce47238e461cca3afc7230ebd1d36391874c8e7b1c8c39e472d8eda1e02383c76d0e0d1be63b686f88de31db437846978f4a1a5a379c7a50e591a563d186948d5f1e8c379455d8f161572356c7890ab9019635780648d4f1ab403246a58d4e019234dc6a500c9005e34d80168d331a6400b46978d2e005a765c34f0b4a192c0b6824f1d951c7638e87290f823c623d5c35102de0c9c2f3864b0652156c2f085551e321d8e3dc87ab0ec6135a76ac64b1da90c963278324865b193c19643278c9e0c9a195c64f0655197e324865e9d4b192475244d58c9a1352268c64d09a1134e32684d289af193426b450b89ea142a810c58f20413fde3298ff69fb3194c7ec4f75809e3dd27dbc4fb1f6d40ee2c690048e1b19443864f9184a23e42343c6530d0d3c0e3298f029d3f014474f40b581fe02d2779c0551de53c4e2dd8f12a073168c78f442b80aa10aa778c2311de108660298218877301541dc43bd80aa0ef21dbc055076d0ed602a83b4877701541dd46858ca61a12341c6530d051a0632986808d13194c3444e9b8ca63a6a103c041040d02ee01e80ba816f00f405b41ef89fe07ba1c2c4fd0709038602780e081cb013c072452989f614a20a0c0510281038e02780e281bb013c06e40df809e037a05cc03d017102f601e80bc8a2713e4289452789f6149a292c4fb0a490e76021839c8a2b13e428a46698ca219a2288c5890a213f9e2c78fe69e6f014c79b46958d2a005a81bc3c31f4140d606e809b206702742bd5031877213f41c085f6a05f17dc08d902aa05b15cc130825f0bee117622e845f006140ae2b9857101463c827decfbd060940a62ce851aa04f096c1ab82bca04b013c02982ba9fe313ec10b8ff0a0470d647a34f818c1e16b427d85391f01129e02a84a6a0430b7c802501f86e6398a18fc6050c0e2d0218ec31f0639388e74a8e230a0639ea80ecdf3031a343a80dc60f098a191280cc5a50b3a2a5a80bc45708f1405668c818f1b49404e0c5818f1a0140460ae815b0c89403e2d683ef08790c7618e8082a01b36f40c78d32a01718442a2831d0c85402601080230305401e8038a2115ea07244cc5007a00e071c0e589dea00f290c0ea893ca00b16b42e750038c220c7c09b83069f3b16b47ce47138c921c4a800c5fd049e0d3c2d287b58c921ed27ffc48b0c893ff62fe8ffb8afa196e324865a9ff313ec7f84ff78c163f627fac34b0cb11bf63c786fc9fe7072c434465d8c9219727f8c5390c1a3eda7f7c2770af520de0e388369fdb14e42d485ca9dfb114426947b58cb63bf43da4feb90ce3cbc43147438f1e1d0a76cc349068a2172389ced90e253fa63d986a106e93f9e01e804105ae09441464299858a0a627f2c7010e313f8e01f80411fc30c6c1774fdf843a31027e7cfcf00c93f762d7825b06ae0b027edc06f00e60b827ecc5ab0d053ede2d485268533091c14c47618ec21edc3b784f29f273e4c452451189f214427c9c8bf1209144629d8510917f0754407470d8e1a3e4c01e80430aea10647ec88be9f273f6c386803d00863edc29c8f930aea15f42fe8419007a010c3298fdd1fb223027eec03d008619547ec88bb10f20d1432c47798f1e1de27edc70d007a010c2ba8419007a010c4448fd9997a326c1ff8b888d6f011c3d186b701893f5e1b182e09fab194c32a82a906d53eae2ce85188d531e5c35480648dd31d340ee87230dd13e862258bdf9f4201925d4c0651f5607d25c9c5fd0afa13d417781f10a16196c3bbc7770f3e1eb2152c2a504312e3e5ef8ba9172612840ca8b8e97bf066c0cb8bdf094230327e9c7590d9f1e8c36747938efe1d9a2f4c7ab0f2617a2362c7a50d893f4626e8cd49f9f3efc3534fcd8dca)) (q (ReplayFast.packedGroup 6 0x418c31151b78c2e46ba8dad0630c4d3f363548fcca36718448d7510788ae441a775c4fb1dd546c61c38508a35f19542fb474f8c3a0c1a28cc6230e9e14628c4c6171e0516562ca896692830d14125913c8b2b46244b8894112de17e44b6868f0b2946b67d591ab9e661ec432f518b9dfe134a2cac95d231225c44a0896f0bf225b43058f03128225bc2fe89690bf225b48c489710bb24694272896512c23eac79987b1231508162ca8205235314ec28949418b1625028d3c3a51df546960e58926928346244b8894123471a3433451a18ca6185c2fb4941a31225c42ed85d909b6257c4b283370676256c4a0824b0b563ffc3b58f85064a0cfc30b877aa31346244b791a3067646844a051a3a31225bc2ea833712ba256c1a28670a3431ee438a918912de176c19b895d12b60d148cec24b064946262fc85fd12da25a48c487b90d3a462e2c4853b0a2608143c08940a31317f44b485f912da46242ea85d912ca3cac3388f770cda3ffc4b0833f12d6166c3b2853b1f021834292875312c60e7c243812d231546264af919d12de165c8cf896d0bf6462475d8968a33f1a4481e519d8bf217f44b6896923370e6c28851998a56412a8c4c5f90bf625bc4b482051282462419b895aa32f186c2fb5189849646242ed85d5227619c28cac61706093af62cc8ebca3270e6c2c9851505da11ea8c8c2ed08f9463e22b84cea31b18448c5c31b060d46261a2895ca163165485851878a8a3f8c04151858c6617da87ec29704190dfe1dc83b506fe43f28c1c1170bed460604880fb1dba02dc8a280dd07de16ec863517f8b6a0ae28bec105024110762af856d0831105e20e8565082d1036209840d0af51ba607b86e9088d45ee2ca8512a2f303dc372874903ba111c0c9841f228945de2908493077145d607880350092041435286c522e145ce2b38579083545c60c7811ea2df041c0c5811e9dd318fc1ef85470a2a18fc2c48546887f0f64291858d1dd20eda21cc439087d1c1e2d88688859b1a9c38382cca2db13c4749516b80fa133a8b4c4610bed459e03b84cea2cb0f641dd51638bde11da8b0c55f0ada106a863c599218d1ade04686b6a2bf0f1c35445278c3616d410b8526a2bb014c0ac82110105456e1138039009205247b646f18c420c4a02ec1e500ba017c37c87110de2083c189852d03ed456623185f6a2af041408f5155823e454e00680a8a2a30be42fb514f812602da8a6c20f0d5f1abc375514b810e03140558fbf0d7143fe08f90ff0261452604380c6a28f449435d5145812203ec06f466f9d423b4c33751438bda0c228a0c64f227e1db438c87bd0cdd44fe2ee85e5227b3c6489dceb7064908ee11d8206a27318441824f6f80863dba89bcf6d00ca1b5439e813300260e9a5b3c037006a2d9a89ac0d101a60daa899c5a5151144c630184b5090544be7a88478a25b17ec2ff86250f421e643bc8ea10a12152478c512b8bc20c92894c109025d449e04680c4a24b1b4c09751238cf613aa890c61b0a51447e094811aa23b169412787b4a2370f3c65c4fd581fa0aa47ea8efca233194c349511783aa279a17ac2f50bed445630085f90c4a1e843cd877f0d3a14642a4865aa22718147a0877d0f153dce1ea8f72a22307940fa42818502081a887c05520614436576910b969e07544eb5109855203f417046598bfa1962883c6551d894416787865ca20716cc10a8528a203047c87fc6c50da143f62d9857aa1f7024c0c150f98132060a87bc0fb017943d62d28f18a1e70d7c87650f18bf2197286ac35b21aa435a877c35721db096c19950eb8bfe19c2874c6070ce1439e10b830aa1cb160c32f50e3822a0502870c5df21bf154c26850dd8f7e1ec433986710a92436e2ea865aa1b305bc1a18eaea1af185c1ad8682a1ab15bc1994fc18c223f02869c5ff2171433e3b58f331f0a1efc86750d18b6618641d98524a19f0d4433986710aaa178419650cd86a6432e2d286728f1f185c2dc878ea193094415e50c784a215ea862c16f0655430e22b85f6a18316e41af8688a17f0fa42d38428a17b3b4426a50bb9e8615ea85cc65b216f3c3c338508d8b6642322abc55709a142d60488030830f05b40c3426f8b0a09ba859cead1e4542c61028512a15f1dc433850ad896a1212855c0c10b4e0a6a854c3ef09d1429e03d839ca14b156c26b50a39dfe1352850c32f0309427e10285950a2942761258328a13716ec2bd4eb986a23ae25efc3d1045e2f7c2245099869619c284bcf330f7e19c284ac5ff0bf24222849c5fd0cb5424612f82611ea1423e04a8edca11b0ecc21b45378a6e412a845c5850cb5422675684d10a9a154c843c65b1e1e19b2842cea109a2154c3365083873e1492840cf3309a541fe2588622a0fb3c3c32d507b86f60ed283cd04d088640d681a87b0a0ef065424250758cb63dfc1935069a0d21492839c5b10c260f5c1ef8524a0e33ccc3df8f76a0df3ca4268506d87161c8c032506b8c461d3e3a78798a0d31ccc29586228733164c1cc8ec8a0cf096c160506581320372831c69d0f3519861f18660a0c30584267505f8bf614b4312505d8d4e1be4106505b8f62196a82cc48320af1d4c3b2505586a21c743d550538d4e1c1c167505182661b3c34d4f5b8b263d6a827c09901bd41362c1865aa097164c1cd8ec8a0933bfc32e479f8886) (ReplayFast.packedGroup 6 0xfbc80782a3854603f477e440387c6100a93ac5ef0c89451e93a8109228d459e7e286cf018a003409742bf80f6459a15bc2bf0ade0ada96aca2b09c62c7a966d2cd08294b4e0498edca5a316341208f6f08294b3e2fc9086a59b166476e8416a59716a429252c9874a14b477d5101820a44028abc14522ad4b1e74f92670bed4b162508140a5870c4c36b812ea583021c9604ebb8b263aea960c0e901554afe36a8132a57b079410652bb80760f247b652b987ae020a95bc08d24ed4ad67b686e703b94ace3179182a563062c0ca81dca55f3db4956c6d5025d4aae026923ca55304642fb52a788fe04ca897c0250046006c015912ea54b1b4436292a3828a45f2950c02b232e086294fc50f0a8d4a761ec83b8a5370f7c2675299881e02da94bc0f307fe02aa94ac08901554a4e30a84df086548be1e183a68daf1c4436b5101828a44049175291810e03a4062528fa3060502946c2ff0bed3fde3478ff6a5170f5c1da5289812203ec05b4843a28a0d7490f484190862104041515f809a457a943c01b0046020a942c0190042020a871c1ab21c545567df9154a50701dc03d918ea5030df41ce527f8486151a8b7c14d22dd49f608c8188a4f7025404b857aa1c7124487141e1806e078437186e50d8a1aa4004811ea4f3143c1ce52778842031293ac1a1224d48f601b923ca4e706b483251ff8b1e47fa871c15d21c549c607d8edc8e6f0f041bb83a707161bcc39b44338b6e1a22216c5f90cb50ab621684330af50a8e15182ad0af549be0d590e284eb041c08f426d84da153c13a4fc383ba3f0c25e526d82ba12440a0526b83ca012c35286a70dda1be438881f5041a0b14188526980960f1c28b86a70df2083a933c49b022e0502932c22706de0c42931c219004e03720fbc21d03ca07da930c431209d497e22b84c508f1497639c8f6d000a0e9a92dc09b054603828f1d1e303b9496601380e0a4af02340615255927e24a41a78926a4a712045fa525196f213c45bd524f81323c82926cc0509e2300a925c97d13b627844e0899113660d141d29112a49313c4634524781d62e7a922c5f5070e11e2921c145245f0414097522ba456325c1e48cb89fbf48bc7ef8c28a48300440fa523f82aa05345e5523d9eda1b2408f523b81f648e604880dca42348440ed523781e20224054523589b60e72919c1ab030948c67b6870f062548be1148223182948b601d8039183948ae1e883cd19192ea60f28ba8a44b4894352522981e203dc5bc5227a41e27728aac6c522a948963628122a40f073c90352238042019c05b5221997213c4663521f8122038290ed21d18ae087c620521d845a088c61751fb87ae47ea661ccb509e2330a90dcbcb09e22f1a90cc18b1815485e0c58bfea42b062c6014bb1978612045d84fd382623f4c25e417b831a05ea909cfc5018505ee0788089032a02a40bd81dca4231b84367812ea41f13e427d89db0a5a2762906cc6d0c4232fa905c5f508e9482639886d4a40f03d41684cc9809a01245f44c7799c233243108c76a40b0f7c2a340d181a210f2901ccb109e232fa8f5c5ed23d5480622884d2a3ff0b7c2e751fd87be47e2396c72d0d4d47ee27d84fd091a0ee23ecc7d70fb2020a8fcccc909e232ea7dcc5ed1f7135d601f8d74a3ef17b427d84ff060e0c241b18218871f0194391838ea3eb1ee438a8326a3e72dfc0c78bcea3e331d41b98c56a3df30642818c60a3db31b41b98c52863b0c7432251eb827a0c228f4c2f10c85479e63b837318b547966538cc309022fc28f0c2d70b9540c60e38a089ed305a455f4d83a07a268a6bac11101263c826b5cb87031e2f626afc76b1f0a0c9a5d6c1c7148124861f484d4914705b45a548738d1a3c0a378c5b709ca3a6a355c3d91ed1015e02480571aa1016635584bc80af01346ba8baf175a128c0258d5f009a35d45d78bad0de2015c0ad815d23c235ac6bd85230c42360a02bc6f100b2015c0258d5f009a35d40288baf06020bdc8188d6b0a46360c31084cf1af51bc602c80570096357c0268d7500a22ebc17d83011ae240c410b8f8710e624841a488a280b3015c0258d5f009a35d45d78bad0946479202bd1e7009a35d41ec8d8307ae35ec0258d5f0012015c02c8d4302421b2c38882f70de235aa8f3c04b1abe2ebc5d683010bee11a46bf4f69846e3da28f2c05106020bdc32185232061128e24e84a30bed478e37186c5023d478603f83b907020c042fb51df9d3e17da8eec0ff1db944c62289130a397145411e8ec892d703fc20c46318c6217da4b4c96b12e225a48e58962a3b7114426b496b92d647662d58f4a9e931a7432d49699e9225c419b896f0caa25a27a4c96b0b5618547a451d7898a19028e8c4f9220d470e27d91068ba716a42e94ffb836213b24b5c96b066e25ba4b5d1d112e219548e1896312d347544b58f770f721a7422b85950c3a46bc27c8ffb12d1475627d86192185474e23c840f08ed47468e1896309c6471449351c3a38a249c8e589710b5613944b2896123a2470c4b751d188a216548e7d0491f55472e2ca8337239625ba8e6c611060d472e4b291c98c0e114484451c788a246fa2e9c5390b9117462e9855f0ba11ede27b87b6a38b25740e58966a3871a3486b51c18b56435a8dfc65b237b3bfc7d54f4f8b6e13947a751bb8c0612d48dcc65b20c7))) (q (q (ReplayFast.packedGroup 6 0x3c7aa13d2df03114ebe30d93aea84b062c6dd513d869e1694127913ca8474b7c0c054219da2134aa0fc5790579507605f82c0a7430fa49d046858c2e1a0c34285b709d1506e30b8fd8a833036c0e154178c364b2a7c5cf8b0f753b262c48ec8a82b163c14654138b0a4ac23c1c4f70f05410e821865ca8234d642e7540f8c2a17daa06cd2d0cca34c28d1c58b2345502e2d58688a8133a8437d54078b563a6a992c159264950161a490f4a8071674961540181764cbc1308f52838b0d8c0e246eb81b60ada34ac2e505c61a5437581f4a7ff16b42e653fda12e1e229dad3b527ad4fce2d293f2a7f7091c98f53f99da23eaa2a8c5590aa14fde1a48a70a7eb070c0df809901c14fce2d18a7ea20b16941a491051e313d862d78f60a7e3161496753158b5e4c529f7cc7906e631729f6c34506822a4a9f5c23305c14fa627b83e90f054f9e77e903aa7cb194c2dc8f60a7c737040c78d36a7c305b426c53df86ce4bf29eec61706ce3f629edc3310af54f661a18328a7af16349b64f5d8b5613947ae4a2ba5aa28ac26f8a2ea5ab064c27292d4a7ab0fbc20c53d386ce3a6a9e8c58316214f3e1b393cd89c63a6a9e5c1bb0cf606f29e4c36909ca10ca9bcd2df26f14f1e09684848dff4dac37f876aa78b16c42924da38c2a16e46d147a18f42188a6d1c4e31b454f0e02180410a29368e1b486889a2f345c0c78da2a6ef161484582c5048e4ddc3d753c187d21db29dfc61b06093b0e29a85268a2716242e68ec30a254ef630e8fbaa77717cc2fa92d8a77317b41ac8f5302fe3f240be8f20a76f187481653b5a4e210ea9d9c247058a4daa9d8d27b01754ebe2d98524a75b15642f28324a75705bc0b389d6a753184418d8646a74f4e6c71753a593f2071c4ac46b58e221ad29d1c60d0a4919862c185a70cc14e862d3876c8a53014c02a8528a73f15e4146539d82ca43ba9cdc36f1c694e660f58218a72f12c43135395820e478a9b9c4f726e54e4e0b6938ca7230d8c873538f86c63c429c6c341049e0ca29c5d14b04e14e262c08508a70f3c9c20a538584964dac1b8909ca70713dc2cf876c8f07167c3c15381867e4c9a9bfc4d726fb156c194537b812606229bcd2a903114dde37e8270a6eb05b451d53738c121e528bcc6a922f14c661299318a6e316e41b28e9aa6df059c0b789d4a6db0fbc20d536b814e161c138536980fa01dc17040b981fe02e29b3c23f05c10df61be83f8a6cb0fa426b536386b60ccc2b78f4a8823102c208857aa6c337d40c68d10a6bf279c0e38a46a6bb0f9426b535ba4f602da9acc0ff01794d5e2af856d08290e4e2c98ec90726144a9aac3e10af54d4e93d91dca6a301943a68446a69f36640c58df0a69b08d410c534b9e0e135a73fc3a51cfd4d260ae8140a2ff085c8bf50e78c36439a9a3c051009e070a7bac2b91eea0b02984d30906654d1610982b6a687037c15b5341882e106c0218f26a67f153426b439383fa0e4a99ec77f0a3d4cee16b8f12a6730d2c3d45337a66a05fc0be8f2120461874109845d235d4cd612d835d06654cce1f7858d201e49c420d5331869619ca2aec3e50aba1db47c287670f2141be78f845120de1ee2997c09301754cb62c785cea65707ec991532982b60502993c2170c36149c182852b061a1892992c10f02814c8e12c821303dd41d67fe87a71da63a842fe857d20ea4c8619485e10aaa3c62285c57d0bfa142a98fc581058a0634138531d842a07ba98dc3e521463ff298cc1fb03dd4c5e0b48f22a60f1e9c2aa9306a62b09442c7857aa62705bc33986710aaa154c2ef84d8a623123c293930f87b20ed2984c0270056060a967d07d1e3107860a681e0a30f150c8c3467589ee19d239fc3e50e7d4b0e3259308a26f0f1489b51e3829a478a934c149258549761119268a28f013492e502d8caa40b20d0c1a1228d49960a39264a5433cdc95052b18bfe4b3a8bac147256144fe0a391749dd3090c77445518aa244fa8aec03f22b94ba61e992e8a61b053c13a52b781de4ada93bc0ef24ed05ee0a3817aa2e305348b8514b81d2452a82fc60120bd4a7e11e929ea25f04a4897484381f6210a93cc3dd24f1444610e9110a4c306bc9305237831a48da909c31b22711ede2cf87b6a2ef0f7c8bb51038c36440a8a4c0e922910a0611c82808f3b18143ce478d828a1e323c5c6050f150a9611982a48ef716ac3bd470381da0b3c909870292b725a44ad5271812249c292dc0fd24b5015e0238056a43f03ec90f46f186ce1bc2383c6130e0d41ee1ea907a8e1b158c3864ef387aa3bca778c0411de14c2e2dd80db05814c2627b8ea71e813c0e3058f02a60f3b4c19243998a7a0e62982c16d09a94c0e1a2816d0e3a0ca2980c45109b14bfe19f92fd8c2e1a0a97dced11e314afe2a4854f22793e5e11f8f96a53f0f7494f446b88d617da827c1a7209e16ec832504f834e413a89bc04d090244dc92e8003257d4be67648206a5ef020403d85af05c14bd607e80e124b640ca15ac25d056a40ca979c1af209d4bc62d685cd0aca10f2977c5bb08754bb60ab86a8a5d7163c2e652e982ae188426052e780761cbc354800b07154b9607f92d2a5c703f48325153823e09948a952e1832e495a96fc0a1013e15ea96ec48d09d14b6e0178206a5b316b41f7858d0af54b5e30a8fd89e071a3c7814efd8b1a) (ReplayFast.packedGroup 6 0x1c6c3d8816d0cb6176c19548a38afe424a356ca670d5a299c38d890115921efc4518a8f0682513c9c685e1280a2d7c9ee8a4102ce2772451c71b12022b243c78b5f068a427445189dc8d5b1c6c4808ac90f7e1ec4125864f27ca2a3c9638b5f0d1a2d7484585851ffa175c2ed8b51064a3b0c6ff8b57164e2d2c2cf83e90d594b1e4808ac9068a4b1a9f2c90115921efc38d87b10682513c2ed85e1211650145ae868d16bd4cde79987bf0ed63e14949c34522553d7627c825d1ea246826ffc90115920d0c3788a40975b08f4103490192022eb48774901a9b60d644804903a4f602d2480c901066e2d72480ca8f12020cd45338af3058a3d7432b86931c723d745d68dff066a2774199818d04c2477468d4901a9b62eb4481890106c20ccc2b98617212246ba5d6cbad16950fc61f89490975b2bcc99b8b5f13ba4a4c1b08baca5274cdc5af861725262d7499b877b16bd4a4e4ee933716be059419a8a670c2e502c3c087a71eb2134c94984d508a20fa4515507da0fa4b1a99bc1651eba4b1c3dc8f29266e248459353379eba4b1c3dc8f2902ca195479184d516ba0f947c78b15065e0cc464092d8a58f3b5433986711eee2c9c2d2860716ae2a3c7ab8b36a1f3085c985505b9d423d6422894411e3d3d7682d8a8f15e63d745af834b14822d2c19a8a671206240499b8337166e2d743038451210a1e9c3c04f5da0b62a3c8778165066a299c19b90f91eba2d2a87cc61720b62a3c9b885b90f1e43bc19f865512062404963821329b24aa49f290f92941536619f833713ba29045ae84f916a23ff43d38f5929b14f9630b90ef235e3c949f252c7a1de1954182830b1fba0c6408a80991e424b1a7aecb5d1b462cdc22887810f4e3d64a30935d164e3d7458a4f0b8b3e3c2a82dcaf3066a299c1a38a4112024ee41a48b5f2342113c5a586f1164e0fa43268247066e2d742c284d10ece3ccc9d085d720b5536e5208af3038e2772a6ccb4b252705a426a84d307d211445939293166d50dea3086f1164d4c1e0498030a12f425c26a46598afa19627c7c4d507ca136c58a471d8bce177c1a7871d1f1d4afe2f385df0bb20d1495f9437260e196aa6bc431056d5356020803f05dd3dfe7bf944ea9a70e7c89854d184120e7c89052c98b3e4b22a67c3ef086d53362718361281545360f2914d22212ea60258ba8a997072c0e4898ea99314b43db50c582de43142f384d2a98f11440b784d6a98b3dfc7fe54c38bce135a28cc603074a167c28c54c1814a4f5aa5fc7a71ff93e963018fa4a97b0f641db54bb8d26173aa5cc579082952de29594b5873e4f123c5c52d0f1552ce1a292ce8a3314b428c549584125252a58c5ad086d52be2d18784a95b03d40788270a10b3d6484254859da2521285bc5ff068a42da536c5a30b4a29b285bd0b71ff9420e2d490829e9b03fc7a654ab86d60c12543c527150d52a60b68f22a94f0d24865543f8c0e271a881c34d065142361a78672827b0ecca1f908d220604f47a154a59e664372895c6730ce2155489554a3849e4e82a50c5c5204d527e2a385d08e1f1bbc387533da67a121aa4ec34515e5526e1a29074a9334e347bf842ca92f04fca1f5381a70219c27d0c3c91f4152561618f0ca927163c16b85cea92316347b0548f8f4e092c3c1548d9eda1c3c18854858b4619b297dd2fb0f113ebe1f494848e5b16ac7d745338e5a14caa45c43729130f5c1dc42b98426096415c54879e3643743388f330bbe3ffa7d7c5891f5d42be3b88f23215e19cc79985d50a92416aa42c5a320dd520e1cf8438a9031a349ee547f8c22191aa3ec367280d51ee34793dc958f17fc3364aa38b564f3a4c0caa313022b1a20ed16108da10723b4c4570ed100ae013802b031151e606d84e106c604fc0e141c581b613840e2498183aa2602a3bc4370876036c27554758b9a17442c58692a8e70d2c4c34ba9843a2ea2a38c087018551be14192e4a8db012c7b6517587b6010c02780fd1f2d3f1e0cd80eb22ea3f1c92b4e5786e2395aa35c58d28d31a4c2e554678b8249eaa32c0170dba05d2a31c25b1dd53d9e2d68f66a137096c84d546188a23eaaa2fd3e90f4d1dde28587771ff951760b689209d83029476051919d760e6c8c853878b16136c75d839b232607f422d93869f9f3f3c91b545b87ca1db2989c35126254fa632693e89ec319547b054598ca217da984c25f2611515e2c693d4a77315cc9dc526b807249aaa2ac3e50809514e29a904aa78b184c9e24795a4e23dcc9ea45598eca1dac3ca8f850ab20caa9e1cf290f0d16462c893c2a8a3110c20150ff820a43faa27c24f064950fe30c943ea89b1ddc32d544b86f60e728f0c58f0b5e4782a24c5ad087546c62e684150a5646c283fd04b073614ac83f8474a17716b485d54479d7a27627e9c14b1fa550f61ed847aa7f34fe4a1e40b9a1ee02e41fb843ca88b063476753138f563adc989544384a216bc16b82b88f833e143e0871b1e66114478c94418aa6135a1bac2c306e950fe1d984aea87b168c78c4a818b4a2a02a1dc25105752a062d18a80a17f030485f543984aa0b82a1bd2bf259d50d60b68a32a8673c3c7fe54318b5a4f9aa17c713064943e60d790f89e0f13dc2d08f06a85b014402781ba8aaf1eb43d387951eb2155a99ed33d0ea941c68388788a8571694a14c7891da2)) (q (ReplayFast.packedGroup 6 0x4ee417783af065e0c141198f36875f043c7ed93690ae60ccc1d78a2d205644241208cd0945b15c407f935925a2334228ec197127d0ebe08785ed0ad215842378473075e03fc17082410b92191c34943af9fb640ac7be945709b9099e87794bd022a0594a208fdd05b6032c10885ed29aa0bbc9dc811d22ba0ebc28e82671606071c5264267a77213e456e826713f3071c4fc426789f6536c2c285fd0cb61ebc3d387b10ef21b7c2858191038e099c5258a2d27d228ea28ed0270a392b7657c8add15da296c2fe83e909aa3bfc845529f80f601e458a51ef98a630941348b7e982b311460c826916e50336113822b182d032e065856909f2158427f9437019a2eb4a3440cd85da50dc0658211019a47c48f740cd83fe0bb42fa84fb162a4a7c1ef84788197305406582ed042247bc27c8163026e4d7a065c5ed182a191432385c709f213fc5d6854500823ee427d93a301960c1c8a1821905660a2408040cb8bda305432380411f724e8c32285c709f213fc5d6854505da0cd414494dd1e42040406580cd1e6e52aaa6ec21123de13e409d935fa00e2e4c9af51ef89f22be45c98b02982b3ee42b48561182a1734a5e815d09963e7a60ac0411f7217b42b484f90ac213fc2a18545175a18e48ff85cf01064044a5e45338bea11ea108c21129c217b429594dd0c8e187c7dc85690ac21734a5e815d182a49747cf853308e20bba7cfc4f909fe010411c8f9f040d14ce2b485610a5617347dc84fb09fe14cc119821905b653540414533a3de14ac9158532a4bb13ec27e8495077130562f6852b29ba538426586468a6708bc9168153182a012c92e8c21183e03dc28b8532a4bb140c0f28c8d191603dc92e4c15982a140c61a421189f22be427c8210a9c73ee42f682d705ba0a0c79b94970609538634994e09237246c296891ea9c314aca6fc5610ad21722a6ec52b0ac215a42e4831b0d25536e27c891329b52bfe57f852d16013fa67f48ffca9b74ee49af54d99336502c4f054bd8bda13ec27f8307054a450aa4bc5ed0ae6158414694bb05ae0b74184836b292e04ec0d9902aa97715cc2b0828d05ae0b7479b544da89a1422a50c0fb0105316e6158c5b04d22e1aa4ec2371e6d445e27d84fd2979084688b8b54835317b4182832f013206a4108836aa92f17b427d84ff04320c140d4836aa88317b415482a7060950de27c84ff04fe507611c8206a49f0f6c23b4fcf96ea2ffc078814d1f9d41ae006917098bf04549274c478c0217ec296906b0a351cde62f8373188d08462b4857304220aea1d7c5690ae201fc0a083af0875147632a89f112b2205440c8357066e0c1c18289f3042e084c2c2842d0f5e1e9c3bc877f1eb214742fb90c31e4a275c4e58f610b1a40a44d6451d93e227b430085f9041205944ac881509f24ee477889e7220a0bbc9c4851b0a3a275c992859f08fe4c6c39b502786ae0cd487788151032184418d918d24260454a0e84f90ad24ee47908ef101320bbc8139325098a406c2e38646a83b0d5c909821321de463408a831b066e27cc19a895902ca205440c91b3089e3c944eb9437135a507477882ef0256115c7a8817f028150de2c283e52356135aa0ec5931ec1502e0e581d5127d44164f889e70a5a27b2849c5f92209408e2c2842c9d233a442788e88901f203c9dc91069ad700bc10a83b6901f0d648118da3101e23dc09f90e711e218142ce833711ea0cd47848850901f0cdc09f83592046439c6d1909302ca35ac402880f102a1dc47bb4d6b807e00f432a940b0c3a35ac861540b866e0d648118da3027e4634349502386b2408c78882351e6e441a849c359027e4cd40378019212603840dd53e588a242529d1c5430a8a020a9bece8b1d0610846c0536580d201b478184cf0c2a115c257533f9e521a747ff85d920994b1e2d68055009e0fbc21d4f3d8c023cf2961c5a3158d16c62d886130a514ae62d685650b9144ee29c93a29f07091c7c151038b0a0d2487a87b90d3a197a257c05100aa12ba855c0b7017a163c93d509389c206fa785c055257135be1f7837b08752d7e104941c96bb19348d685e327412d5e1258b4b869e2cde2d287b48f83181c3e04af38b3a092c2c392c283530c140d48308959308243bf8900951f065c6b74a6788a24d923cecf410efa1e72520c68d0f1d277630b88729203182478546198c322d2a356c457292d18663568b3712022d5c30c84fb151e2d7422b94589203240456489dd15e629045af8a8f16ba1674302833b14ce092c981444187ee035c22046ad94822d7c3568f3312022b2457989dd20fb0d14303845102da135c3e0937c9fcb093c8558fe51d453e3e1a08e3894832a3c5ae907d1482468c5478b5d0d5a3ccc4808ac902de3e3a191c4510c9e4dcc19193e89e6b13d42be8f351ff92a3e8498a41151e41f683e8aa3166d424e4808ac915e61ab4799816f0e2e3e143d9865d0cbe176499f47138e260caa83ec6ad1e6650da5a8c24f22052c5627d84f90a8d2a3e54785830afa161458a8b511d7a299a547cb5f12022b24a4e8b5f212616745ab85a5151e3b0c5a885fd20f9424e5af865712022b243da824f04962a3c533858f05ae16bca5d4dff868a1ed63da8dff0bb644ea6ffcf190baa1ed2356caf30d5a37fc19d8b5c9bff2bcc35687b11ffa2d4432f8ebd0b062c52593c5850496) (ReplayFast.packedGroup 6 0xcf211dc21f00960a441b89052846b13e427f826504d208ec60e40c3846a2e6c0618b75010e038c37681a5186a083c0258133191a3efc01b814d286e063c60e92c1043a1aa437286bb0dea067c28b8c7a8deb031422181dc8a2f4da41798be6818708d45cd823f01c61bb40d28c35041e012c099803709f213fc14080ff183a0874141946f05c22ffc147808d029a065c35486bb018508d688581a5186a038c376820f05ce04cc0a686c51f7e2dd40c79153183a087407e823f05c20a3c82e420f991a13e427f80f901de03cc6248b9b16ea0a0488d8c1d04ca44420d2c133191a08d479b81a501f203bc62482a7173504ce1df8132834b069417b8be7028a0bc463d935f006e3db436a8516834b08d479b828f05e231ec17b8be709f213fc37a86d50d7a083c62482a717360694a3880c916ea107c21082811916307488b8229192d083e112820e81c71b4407186f585ee0bc45f38c7b0a2f0674921413389f213ec64683cf2456323c31f927e81c730d40998c93029a0bcc63d86f5006e2e647cf91eb192e038c0f2820f85ce3072071d0fd041e08345cd8517051e06d40718431191547ae5cc82f318f6056c028804b0dea090c8f58c1d03ca43f41068b9b051e06d406e8091250a2dd41df922d0d4947ae12184f909fe010404183bf191a1a9407980f916ea0a046244f9f843e088c62491eb192d2e660ad805100f62e6410e821f183a3e7c6244b9981ce01ec02584f909f61a945cc8c97063649fa099cc3500961b4401b85ed17ce0c2c0a28105248604cc23f93691892087c64992612492066c5cd52618bda17c427d807b01ce443c96886a4a49303d40ca86a517fe32349309248a6d3066c5cd80fd055249cc0ca8bfea6bf012c0248c3505ee2f9a387c3130e1e07d2916c0f3191941760258c1d245a079482e52d1991a49261e18c8a97330efc5cc83c723fb497464551eb8b8e32628aec28924e1446e04891dca217024405a4f99832a065c5c64b039606014c2b4857306ba3e645814fbb807e13fc27e8099022200c27dcd3ab26ea24fa7a4c1b302353c366ba806725a533866178c9c9863107c77943d398620f4c1e88cac9863446c6634c2f9972145c61c4b99879a0f4c6474b0383524cd257ccce11932140c61541a982fa05fc79040cb89fe13e4065833b03521a4480582070ac219a42f68af9160619125b8c1d510292be618d81a893f303fc9428edc83532dc45fd81a916e227e406589e10ad215842e68af90bda13e427d83df24fe2c5403e823728163eec2674b7196e22e644fc8b7113c233848fe8c0a982b0f7c6054aff831e06345d949f996e2032c57f8bfb13f206a457f8bfb0196305433291ec982b2bfc5fd80cb067613e427f8bad09f60ebc77485f50cca11d25fdc5690ac2173a57fcb71019615a42b08bfb15fe302e1208b1497f72dc4065833b0ad215845cc85c907be47e4535903d26b22c640538b869733032c2e389f896e313ec5cc8bfb035213e45b84bfb8c3214b45ad4b99835213e427d8b5516e307548824aff93f21722133cc2109e2308a0d4c1a9019615a42b082670b9e2bdc57cc665240506a613384f909fe13ec4ff88ab115a17b427e83df24fe2c5403e8237099e0c2424891eb027e00c45118aed0352266c0b48c0a93ff15a42b085cc84cf099c27d84f915f22bfc2b4856113fe1722581c46f05dd27fe06589f98cca3342133c4f909f609042a385c707be47e457b42119e921e6a065c2670d26032c1088ce08197099c06585f509f213ec1218547075e0f7c1748478875f13e427d8243075d1cde8e9839c8a3b15a42b085cd0c76173a284c19322010ebe1ee854684cf0c6c06541d1902a075448441919fce216a065c0cb04ce15cc2b081d1051a535419e93b903224e9460a837306de2dc439b832f06ae2fec1d7818d0a390ebe27c84fb182a0dcc5b8818d13e6279c4f689691ffa16841d787ae83a3099c0c880cb09f200f4052850917f60744132833d24e24ee487789f9038e065c4b482c5173127e65268a47160627fa284cfb91aea0bba0e8c03d0322074419e8959277227e20e8c26703222fec8f680cb05de099c0c891e70196084427c84fb08e648b488581d113e6279c4f6857d0bfa3ff43bb83350f5e1eb44c387790e021ccc0b78509127e47c46178c6520be27c431c924913c130be27d89ed06e6054c1b78c4b0e6e03dc1e48363175225c42d08f0c83a3099c0c880cb042205b40b4922d23e207440e68c2f188a30646328c6106e20f2439b8ba922ba30c2617d22d06e60dbc60b8c4b18921cdc1e48ba9185e457617d823723ee3cdc1ab8a0e97f72fec1b98bfca217442c0c84b038bfa4dda1d7c7011f05064645582670ad206448a183af14464ee48fb833d046e4baa1d7c191228617b4183899b01960bbc4558fb90422064c1d7833d15520daca4b8167056635d45ee86df83362e420c8c19122ba288a0c8c8ab1f72032c177810f1e42266c08e8b0309f22be42fe857d04ce15cc2b08f55067a2aa414680a50cb61ec436f819102da2bb28aecadd1335409e11b8218875f17b427d84ff060e450c1978357043208dc5fa8195181d099e06585ed04ce0a0ca5d8305075e0d64a6c90271446502c5225027838e2b760e48af6945b0f7c58a43af84ce032ca6a94e284cf0cf4a5e80cb1f7208442f682671fb6)))) (q (q (q (ReplayFast.packedGroup 6 0x3d241e984bf008e2f0448684f116f2322c5cf44bf824e00242398621195a2f2c5bd80f7173212fc35280e324991886093800908e6188430c84f124362de42078b99251248549268c9718eb041c91e4c418ad215846468c929783002409382eb03c217b43238047178224365bd8c8b174112fe09380090d4a0194362875f25d22f2c5bd916f17323012175c2eb045a08bc1148c45286e3062175cc750456089c62b94371851078617580f1006a3d24004812707a613ec27f84bf18ea1f1c2398bd703c20dbc8f88c8502460a94364946d18811f1e004818f08e62f5a25fc127001212fc3e3818f08e62eea3e3c2eb0bda191c91344bf85d617b43238009024e12fc5e08473179512fe17585ed0c8e063c91342eb9e9200241e984fb198648840ef921b05d631a411784bf19423dcc250913f17d912fe117818f01e200d4026922485d7002491081df2436063c66180f1006a3d241e9804309e23194310822f05d61f1464e804d0d4a0194362875f0ad215c48ab84bf17d611fc02881ab18be10ec27447c5801213ec7b984a1227e2faa175c18f0012049c66180f1014a13ec92682eb193a3bcc2188c1c85d7041c95541df801211cc093ccbf1962002427c84fd0ac2049c2b8841b073a0f541df8c35240605540ef84bd0eba1f1407b8b7f006a32940268f6d045e08a463682eb18491f1600484f909fa15842b8841b073a0f7466841df9962002427c84fd0ac2049c2b8841b073a0f541ee83bf186a33440ef822f045231b41758fdf183e120417b8be08e6f2db41758b7283bf1cdc0ef82ed1e6d1cde0268ca483bf055407b92031eda1d7426082e92419049e004804303be039c07b80f5192e312c02780911e42049c027804301223e8c79041278e6e09040938f6e83bf17d40ef84768dd3065c3744531980e062c5e74045808a13e4298852d0a5e1f140324531808a13e427d890d0f8e14c403241df85d2077a11dc0510475077e0ef85690ac21734141935919a20fec9068cb11d3232fa7d1c0250ad2158405a85cc83bf13e427e800907ba0e741fd920309f632fc0aa81df1de63dcc20f847f196231261e784471f4612f20efcca5197e0f14026815509f213f400483dd073a0fec39b920319620bb461280391f9e086c12182411eda01648f686e708fe31240ef819326493f3e58a8fbb8c3e3a627cfc197256d30de026804b186d3d260aa815318d13cde01c803516d9326610d8f371fbd325e07b92468dd310843744c93806e00e45da4c91998e494c6554c8f82123f4a31dc63b075d3236a1b85cc9917103c9444c7b997210846554145828a43fa381c0870e0531861e292ec989332fc2408bee986b17d427c84fd249e0e7235bc6c10e9a112a077c0ef017e15a42b884fb1de63dcc20f843d088e12843a28f990d6d307602185690ae217d427d80551de63dcc815843d08e6128408d4bff89023f4a5f3c5fd23912f063108618973732d42108ca6876f17f41db4b9989f213f4049840f214e4a62054c051022a02a239bc5f509f213f41ee873696eb199426e46ef897a1d6436781348a2f17b42fa805100aa12aa0d3c04f2169069614a8702801300240d38c8e8013323464c8009034a1a3c27886188013069464984f9193219ec63d80090a56171c3468c49191a069c64784f106e22bbc57a85fb076f15f4a26400980122f0464b81a7191e18841748c60834f00245e0846f1921069664881a5034d08ee0878f20834f069c30f86931931083e2b88414834f326464881a70d2200245e0846f09ba323c1fd8e991919069e3498665192103e60278fba8187297c0538b088013324c07c8009242e083c62480f5018631840a7823b191e438c5f38105034e048211dc11d0bea08d62588478841f03e4004820f031e2dd2107c0f9001251bc90b40f9818631841158227189250dc60e4009991a030c630814f00122f9c082811f034e03e4a5e8c48834f04140248c8d018631840a7803709f613f436186c90d9e3db41df83c319164a9c1dc40098186047400482ee815313fc27e803d260d002664680f7006e08d40618c61029e00245cd80470d4a3efc10786c900a215a427c856109fe13f40209437023e040c006810700622ffc0498b75015209945d685cc8013083c3648051018631840a78009183a010462f827517fd002610786c9034e312464680f7046a01440618c61029e00dc986811f17fe00240088c5f0d4a00f43768b7504d207d20d3c0c318c24c345ff81a728824b8a107cc8d0dde08ec07c80ef041e31245cd8c35059b08cc1538f368477323411a80c318c2053c01b85690ac23db4026804b008e322c61a8b9b047602041ec8f37054e173211dc037191a08d40618c61029e3db40238b9b009a322c27d84fd076e10c46494235877e0f3c1e191fd191d06963328c9882670aa493940e38d8a45ba061c0e30dda047401b85f509fe13f409981a5186a012c10780c31892087c0a6823b18f60b3414782931736013c28b8235007a03ec04880311e92037211ac517034a30d40618c49043e012c099803716ea08d47e74517818631240d28c35006e012c07186ed041e087c0a68133047631ec16682931736013c14786c509fe13f4939809900de03ec0188b75020645c2166c1330d521aec2b88561059a099411a8c9916ea49c45cd92e117fe4cbc19784150cca) (ReplayFast.packedGroup 6 0x103c91483fb08e648d429585690ae613ec0308cad17962dec6348c3b189e00dc0c7822b009605ec66184bd078632847798f73086213845d082bb183a0614149896882f727641db89de80c30024093800507ba13e427e839d081e11cc1fd806102663f3c11e82ee82672de40c78bc680c3001429584f900c20edc4ec813302f5018627e84f90012049c00283dd246a277c030817b89e2312a099c009024e13e427e800507ba0e74207922907f613ec40089d90ffa330c2788c6516f208ac25e83c5096632744e18ef3086212842708b9f17d6066c49b40618012049c27c84fd000a0f741ce840f24520fec91a84fb102220344ef8cc309e231945bc822b097a0f142598c9d13923bcc21884a109c22e7c5f5819b12790116093800909f213f400283dd073a103c1fd8473246a14ac0218237162a011428e81331f9e31945bc8c4b178e0dcc0c780608267002400283dd09f208dc0938043008a2c5428e84fd073a103c23992350a562f2c5bd818f189e31a41b9806193260edc4cc4045846e2c54a4e80530bda171c16d831c800b00140308cc7008a08b4a1b8c4e80c3077c00281e10012049c1e984f909fa0bac1148061081e0e741ea813305e20bdc1738bb51842306c5f08c1f09e204140ce8bfe826713e427f921d05023f7a030c00505d6088c0ef81e1026630e427880608267077c00282eb0452078410d822d02f6017c17b813282f70b9c60b413389f613fc10c828f05e20b34a1b8bb516da306c5f08b95033a51c4763924280c30ea4030805f043613e427f8bb7243a2dbc7ef8be3031e081c132915502f61b8c5fc81dd033606745cb813318650ea617b921d05ee50dc7ef42eb83be00140f0812724422f5c17382ea826703f409942eb80be00247ef8c9918520bc4147822505ee321462b8bf5033a0b349218bab0daa3f1c35e8c0f28e22e645c24045998e08a461140058012049c2398005179648fc0f083a9008a00240938cad01ee0f4c39a8c0505d62e645bd42eb800a00241e9923f179632b407b81e10752011439a8c05006e331c650915f0dca0bac021818f227e07745f6805118be0bcc5d0819f18fd0ea61758009024e001465680f703c20c341e984f909f613f477983d5083e0e7423983fb081e48fc5e5844716f60ea40c787490ff21aa2175c0050012049c1e984fb19860bac5bd83ab1ee612842398bed227e486a1d5c1e1061a0bac1d4800516f632b407b83d3008a32841d583fb097b00240938473247e486c352818f1f7e02ac006923c875700240938cc3195a03dc27c84fd073a11cc03f923f24361a94032818f227e1cd47df873d247a2fb4926800d002649bc055847f088648ba175c009024e001465680f703c20f4c27c84fd08e6103c91f921b073a01ec1ea80450e6a453c92640058012049c25e800509e20784004812707a612fc022815509f213f417580370d4a01947df86c50e7a18841ce807b0eb21cd492683ab229e2de21d5cc9d22e244fc0098beb07560bdc67046218012049c27883fb081e18845bc42eb800a00240938473243500160f08009024e0f4c25f804505d6055418684f909fa00141fd839d08e601fc39b86b707521aa402c86e508fe1d6c5b28bb117a649bc57f8bb303ba06641798bbe8eb701140aa830d07523e9c02c807f0e6a11fc3ad920f031e2ddc2408b6924de2e0a3adcb6b15fe483a35bc12700120f4c0f084bf09fa13e400283fb08e61cdc3ad839d00fe01ec022815517324a2405b8025010a1adc01b87350d5201646008b910d7611fc240927717ba064c0a046b797862ecc5c584210d6e3e7a3adc04502aa1d645e3803700b11cde64b9289245100160048127097a049c00483d303c20bac25f8005008a055418687370eb60ea4032874d08e611345e3475d81fa4bca3adc00908e6103c5e38bc308424a245c54737824e0f4c0f084bf008a055401b80650e9a016422687588c43063c260d06b01550eb60c69294875300dc01c80350e6e2d92022cc3705ee3322002c1550012010c27c83ad0c421d6422387490e9a1b1c3ad84c1008a00142398bc3006e45bc0328c01008e332462f8b9c800b1ca48af8005075214b447c475988fe05540048c9d009a120465a8beb02b649bc601873508e62f1a39ac18b18e9188600484bd81ce325c914809125310eb60aa84bd0eb21cd431080f701ea325c64e8c4b075a0b346174621897a1d746249147193912fe004812709f213ec27e8ef307aa3dcc20f839d08fe11cc1fd840f0c4248a425f4621824e002427c84fd07aa0e742078473198613c490d87c516f112fe0aa84bd18921d7c5bc8bc7006a063c3fc806485d7055400484f909f613f465c922101ee0bac77983d51ee6107c1ce847f07f63122175c1550012049c91082eb170a1f1c65c80f707a632ac02680350d521b940ee81930d4a1b140f0847300b22f5c23f8c9122e2056c081814085d732ac0268009024e32e407b922102aa0f4c2398bd7006e18820f0c009024e0f4c27c84fd1e920bac0f084bf198e32e45c2922101ee11cc2078bd7073a00dc1ea8cab009a188602c86a519221b14054916f181d12fe004812705d607847a483d309f213f423984bf18d231945b98bbb09e203dc2078037073a0f54631804d00b21a9424086c517ca45bc0548bfc897f0024093847318820bac0f085ed0c8e)) (q (ReplayFast.packedGroup 6 0x7543ff4211832212fc0208ebb042214ac28e863b122214b429389188c770644108851d0bf217fc0208ebb0c761b2c7f38737063a1ba446447378afa064446286e98b46421a365c1910a561b2c2be852d1e5e149c46546cb832223243658f2e8c7700f402194568a3b00f40218369a8ae12fc48e80411d760da44874211832212fc0208ebb007a010c7f394570422243c48e8369919a15f479788f2842300f40219457097e010475d8369063a08444638f2f11d108460208ebb097e00f4021945706d20c742fc85ff0422188c258851c842317e41084621a586231228ec0411d760c742fc803f0086196c3d687a70e663a847d292c30757405c46143698bfe00fc02189051222233c2fd92c30f761ccc3118fa50962405c471419186d23f8c48f83a9122617ec0c8807100de00f4021807300ea0eac460945711a223dc1f484bf1246205484587a71eb21354a2e816502d2221c99a884087ab01c401f804300ea0f5225fc071007e010c03a84db07ab11f48c7847a87570da41d4891311ee0f54491890907ca06447f1891f00e200f4039807507561d943a984bf08ae239426784b522620e7c24788150a8e246c0538d2e897f19440658071007e010c03a84791d8a133a1d5c36909aa059487783ab110d0f561b483a9122623dc1f28fe3123e17ec01f804329aa0c3445190450f5a1e9c47287331eb2115c26884790bbe4e5a1d4c04100861b921b4c4bf06d218ec1d493c90c410ea6038803f008601d428e43698c7601c401f8041008601d41b483a907aa115c267847d0dd2237c46688f328c23ccc3d88ffd121e3aec26e46e986d20ea42fc83d508ae010437488c71186231425a8603208e22bc75d88c929aa3ff418691b48dd30da41d483d5089e115c36f46e58b12145236fc5f929aa0c3432e87ad0f4e1ccc7ac8fab11d2234c25a86030c4d0f561b4863b00e200fc021807508f2133c6d18fe707aa0cf2365cfe706391b0644891c711250da625f86210c7601c401f804300ea368c1b484cf08f217bc3bd43a98c7612fc41f8905119e24746d1836911c623d4a3087650ea644c41d2891907523e1a31dc63b06d23fda35bc451235918ee25f8621904a20cc25f81d50f9514ce01f804300e201d4267847d0cae010426e8ebb039200f402188090fe21ffc3f585f90afa471ca2b87e6897f0f1c44b83c7097d14762f786150983133c23c44bf83921f7a25ecf7b0ab64312250c5ef08f50f561af825b003600640c1833287a71a3c3c743c78396071c3fb43af9abe134a1d5c16d10290ea61b293710a4e123c10b83a90b8e535a1d4c36500de006400f8527042e4c442e38da326850c762be858510a90bae2fc91ba84531a44334422380a6013c2bc856d058107861ea944a82fb05f499a41df832a051c90841a788ca17da0bdcf770b4a26047ab895a823709e484740ef800a0e1c2994063807a13fc27e81a680bb00141c3920a808b49140024009a45203bc8858c96800b046c004800508e211b40228c350ac215c420d404580120014031805d0152077c8b786c9008a05ec35c846d07b64974652804d02ba01440a68037008632c41e18f9f1eda2e8c10d94a080bb0024031814d006e0174002846d03c21b246588c5317de01246668cd323f632941e18f6d045a08ac668863b18d90786031814d00120014236917d17dd05ee004800500c61b148b7846d08e230d41fd811f22ae05ec0ef80a917dd077e004800508da301a0bdc00516d62da48718b82823f3efc36284c082370174077c0f701ea312a031c009000a11c42368bce80c350dc177405f8d661b1c091405d801200142b0846d08e230d42b8841b001200142368471179e51bc004800508da017402f8ba3180e33348b791fb0d8632947e28f9e80bf002402e8c97029a51bc27f84f9050200142368c21173e300c0238cb5197647ec2e38ca5197208a41e3873480bb0534a3780ff00120184002846d07b611c402185f5009e02441668f210206046c0ae925d010630dc652821b0482017491e83c3078e32e202ec14d00c20024002804f008602447908103023e1b2c388917500be51bc07f84ff09f20a04004800508e20f6c02185f500c603dc64b8bc71842300c0278091059a45d48b78f2118723194365811b02ba020c120805d1971018ea37800900c200142368471186a0fec0bd8bc71766077c5c5819703c21b047e2874d0dc20774031844701de10845e141e1832e0024002847109f63e7c8938c311785077e27f84f905020024002847102f62ed45e3946f192601842368c3507f60f6c02185f5009e024416691751e422edc5dd811b009608740a9925d17860f0c8bc417b81fe00240308005008605ec027809122ea3c8408191e30326510406e417ba8de01840bd84ff09f20a04004800508e203fc02183db1f2e0bba0bdc14d00a201540bd81df020a478c7cc86de83bf0024002846d08e230d41fd8be9171a2f741e186e882f70024002846d196104ce1e18f6c824f0f1c7b6405f80be03dc0ec831118c90186004800508da11c48f9946f008b0024002846d08e214c2002c00909f213f4093800507ba0e7423983fb081e0114120806102663f3c5e5818f16f501860048127000a0f7427c80450b8e47e427e92350a5605ea022c009000a011428e83ae808b0114004812709f213f400283dd073a) (ReplayFast.packedGroup 6 0xfc44e85810b16194404382c30592091c13285a500b600f400c801d0082316c19b826310ee0d3c33791410f320f847f1857b114253542d4830d20be227a043c03f05920c7412385a5010e0cdc3ef8877069e19bc37d8fe326d612fc4444087807e00cc452403f863a0b2401f85ff07561c9201fc2c9063a0d241238033080e50143de87b90dfa1c542bf8591007e243c19b8809110a017e98f909c807f00cc1648349063a16941628407280a1ef4380857f1f06099402d8fdb007e00f402080430d22386c6cd8e3d1a1e3164392826b01d2021c0a7818f1d520ff402f80aa880f00cc203857f9fc62472203c6051fc6162c2c8865105920d2418e824704ca169402d8019003a243c48b858109f616a419b888504c64d548a0431d80660c7448288a5006622fa202c7db03aa21fa18ec33b10921f4c0ea88528593016c038806f00e601d43ec885f03aa21a2163c34f0c81073612a8f52806718ec1d480330cae0cf2019c31d0c96016c019889d1092217c12385a51e6a0f944494033a9aa0c3418e805b00661ae43e1884510da1f5c31085fd0afe3ff43d78741014e17f42c193f11fd207542a985a305920b1c0e684051f42101a35cd4d5061a0c7435c88550ffe1c9405385d526ed1ae61a485a529aa0c3432a831d0b0617f432c8fe9259e0b14303885723aa213a31dc3350086427c18e858300b618ec42e888310ee16941a485fd259e17fc7f188848c77010c84f831d0b06016c31d889d2002217a31dc043213e0c742c1805b1db2190443687d720ea05b4433462180b600fc02185ff0c0e21c492f88648aff0d2c40f880f10ca411443344c18c0e421a1b4c5a922750c7631d805b0082010c2608515063a222443088b910960d242fe857d066a447443c431d8082010c2608515063a016c19a857f0a9e15242be889d10da220c1a4866f0f4e3f8c32e85f906d115fe01e804328ae016c2bf8621049e3faa18ec03d0086515c18e884d1e5e2142320c24f166d18ee1d4858500b65354186863b1112218445c82c506923fa231dc05b007a010ca2b8feb0b4a4ac47f183688c432d2c02d803d0086217c4308ed928ae1ed42d188628aff21ec797887c86d300f40218369117913062c6858f109512ee7698ea106a244aa212c0410086164c28a42298b1608a2201c25b06ae45fa11ad3371ffd016e7f1805a84230b0c78941918c1a14e4320408b87ca41ba02dc21100b601cc03a851d0a02022c2a3852b116a1b2c2fd81910bfe01c401f80431166100c11a84792586133c7ab88ae880717fc2278457210a22c43cc8fa48117084402d88b50a3a1b2c2fd81910bfe00fc0218527117614b47bb87bb0e66188c7d284b1202e22c202dc6cb0a3a016c045852b0a5a149c47843ab861a53521c4c04920a107169618f0f1d49022e045805b03221b2c2ff851d038a1884045805b03221b2c2ff851d038a3ddc338833f032223c439b887d068a224a0e2c5fb0f761ccc7d288d308ae08d2045c8e900b714742bf86cb0bf606442ff84f50422192c00c801f07ca016c04584b1038a0fe446385a325863cc43de87bb120a16bc2c5876d0e66194412286230af614b427d88fe838b01c403a851d0d96016c04584cf096217ec0c885ff038a188c3cc8ea107123d5c47f43899eee06420e2c52b0a5a434447f408b8bf6064401f804307ca17fc23c844f08ae2354837908509a216743cc8f3311fe1efc9c0405b87ca14742bf86cb09ea0644325828f006618ec0e284b1096a12e425d83ab0b46110c96187bd0f721d043a1876d1e523b3c2018425084e022c7ff84d5031a03c41c4804d25c2115435d86b90d321aa47df824900b50eae01f80430755071600c8211003e18ec1fc81910a3a1b2c0e2803d00361ba446784c107aa1f9c39e8189014e21ec0b686651a091cf62c58041008601cc03a8f61162a199457c46e99d623afc961463b8dd20cfc1ab863a8dd3147436585fb0a0201cc03a86e90e7a151c3ac81910bfe4c9a3acc1910d9617fc038803f008601d43cc9085089e11e47ab84ce8e7b18ec0c887591ffe3ccc3df8f770a4e1cf23acc1910d9617fc28e844f0a4e1d6411a8f770e7908d63dd873304691cf639e81908eb31b2c28e81910a5a1cf64c08345113d18ee31d81910a3a1b2c2ff86710f761ee43998f290e2a3ffc22785e7046a14ac29685270e7908d62fd803f008608d4311473da33a2602374c6e907ca1ee4794939d09a91ba631d81910d9617fc7bb866d0aaa1ba412d83e500360064199816509aa1d9c37e81831e260b0c9b587de8e6f096c8778f57042e186c9858ef88dd306441f2851d0d9617ec2ff90ef02ca13543b28733264e0754402463b83221b2c2ff801b00323f9c31d8f330f7e3ddc3388857067e1ba4423825b21de43e40c146e99fce06441a288488c773f9c3e983e509aa05940b4816d10364cd442344c19fce21320e2c1910d963c6c7bb8f31038a232c293852b0c75071628e8191263605942bf86cb0bfe17ec85c8f1b1eee425482281c509821cdc37493131eae20e239bc33f21d91ba60c88f770a673d5c4c044c18a6620b20e2c51d263605942278071007e010c03a81c509811b2e404861903aa228228ec51d075223ea28ec3a90a3918ee2ff803f008617e475287ad0f4e1ccc7ac86231f4a12c423c844f08ae3ffc469451d913a))) (q (q (ReplayFast.packedGroup 6 0x3b5433886730baa15242d2865b10dd21ee3df87b110f621f433886730baa152432d887890fb1efc874487b8f7e43a43df86730f7e1ec42a4887b21b619c243dc7bf1e822d043df8f412032168c5969479149207244f548798b4a14e45438f811fe22a0243bc9b9138e3d5c4b6486f90de2d8a43ac98102da2652438c5a514da29bc7c08a7290df2d0c54c8f57165d0ebe99083ae90db05b4821486988ae04f2118c2312731219e2c586910ba5219676b938c90c719447e84861903617da09ec61b0b6614a409e485f87de25ac07e8f73087521762c386fd0e82029c759485b8c9a516a1c2c81b0709216601a8039007600dc6ca8cf1081e364a42bc60b0c891df63db877d207121562ce91a68ceb14ac33a47a38bce0caa0d1c1a302921fdc36b87a2847704440d781808033006411d485380322c0a0d4c0190351214600c8f5c909f0064785413d803204f2426c0192175212e00c9386909300649db484780324ee21c9c0190725211600c8f96907f0064848445d8032117241cc019205920de00c902e90670064815482d80323c92412c0191e85207e00c8f26903700647a8481580323c8224fc019093d202600c8eec8063006401840838032020a402c65503091f662d287d89003343472083ff1c751ad638880f2862b1ad418a47ff8ca6503a3fec19f1f611fde0a4812e8fe31854a6647eb82da3b6a34ac0390d2904ce0268132823f03c408f41df8212077a3f3c04d18c11f7e3248f34869b0d347f247db80722ea228cc5fb0a311f6630392fa8faf1934a51475b8b5a1d6a3e9c65521351c762d2871c8f9708748a6451d87de03421fbc5b90a3901c61fb80708e6f0d5c39b47c7843a4af23e2c0eb25c10fc627e83f08d97115c36547c38b1a46c23d9c22524d5155e32685568ebf181c83b475b87de4ed23acc5ad1df9052e32693a080370dcc9cd400f829644da003c3ff25ce1acc0558007001e006a099c0f702650b261ff82c88e7b39d40cf8d808a3b0d9c12c82130a3a0b0208bc30b060a045c994473982ce2d4238bc1971a991b7e0b790cf1ef51b2e02a8051098a183c25546c182aa054c31346bd87ba0e6c2a346b9a05241043cf46419ece40ec2c683ef0b5a13f427d8005253a0e1c21d945712d648e416b9270899300649d184c923f118ee00c8f67207609042d683ef201e10dc9f380fd07b23b9c2fa85ed162a132480884a88c433d9c81d82410b1a16b41f793d7082a03fc1c380051dde3d841704591886a10bc2bd457f836e05022aec15b24ce454228ed3710c2e06d4185442588a24fe2203c61d218510160ca813087831af439c80c5001e0e9a1c6c37707820e32079c03501e61a9a074c03501d21a6a1eac68509d50f1e30e84a5095604fc27643ad874a44c21d4c0db0b760d7483342c981e20eb2152c3c907a239e2148c295052638b2122cd651aba0a446b641d18c1e475a06cc029005a0622043c3731cad01d61e5838a80e7052c098407184ba0364051406f8e363e1479987b309ae016e2a6865e80873d647698716808300640418f970482190a01ec5892351007e18382a5061100767348d1907fe399200dc03b07fe0f248364019a9aa007400c88ab078e21dc1ea851d0bfa15f430b801f0bc2101c00d401f87aa14742fe857d0cb61eb43998fe3061a0064450801d11560f5428e85fd112e417c313889f096a3b8c22b8890803700641e3887700b6217c12783d50a3a5314192401980360f541e3805b003221740e88fe329aa21c418685f9075221b47fe8fe90f5a1e9c3998ed320be21bc01e82c9064a1784312852b003e3fcc2ae403d87aa0f1c02d801910ba53541868fe310e2006c1d4886d1fd20b0c01e80410b1e15fc122828c8037016c00c80410086006c372886c80370f5400c805b078e21747f1887129aa0c340e88343103e1bc4431857d1ffa1eb4399905f10de3b8c22791ad10cd006600c83c708090066212808703a23f8c021909f0682093c2bf87ff106e1ffc2d583c700e201bc00d801900e601d41b393cf031223bc26788fd11b205b425a8df88aff535418683d50bf207442d58ffd1fd21eb43d382c30e663b4c19285e10c4a14ac97544259fc620240ea8618810f0f1c043833c83a300740e843c787aa192400e805b00e201bc01e804300e601d419a83c710ea216c2c2824711ee15fc4608425122a13d42fe865b0f5e4e84a2b88d08aff00741e3881507aa0cd442d88ab00b621d4292d3b30dfa1ebc87243fd8f5e197a1e3c3fd0afe14941e387ca8aff185c7f1833507aa3d3c407857f0c32214c46388e911aa17e42c291c68aff01c47f1861700ea203c7a783d500b601bc039857f0b0a1e043d781d50fb21fc43f3824716b915fe19a83d510b22134428884f08a21b7a1fec7df0b56225c1fe81c910490ff630b83d51fc622842fc8335109216147a793cf07f9157602d881f058a206a292c1d5038e20ca25fc5790831101e02d885f0b560cfc1a68689104a138c27283fd8d82223200fc6130b56007c03a8525279e1bc41da43d5810e3e4a135cff90a72184434791e91fed021e13583d50d16021a1eac05b06763f6c135858b075716ac2e7431d86c23fda164c05b049e092c422426b803a24245b888aa84c719342ae403f849e4f82019c59908310076019803f114a007434880878cca0f5200ec31d0b22) (ReplayFast.packedGroup 6 0x207c48c838497af0cbc19e4bd5852e389a39ac0490e692f3e46a8dc897970dc47294bc7850a3fba5d5d0131b1a063467a4b6b98f62eaa5b2cb6503aa40c25b2ca0103922a82040c08122d52bfe57f8b6503162daa5e1ccfd031e3622148c29104892f068fd88fa977f063c6914835816202cc9664287838e075441a427984f20a1c2bd4bbb822206225dbc36103852ed63299378873b0f6c1ce4bb3812649f2315c599083518a631485d50c552ec60c78cea97530dc49d34af995f21b0a5cec37306de38da5ccc82508752e5e1ad8306972b15949cf4385870a00c25c8c63925352e360a7923c971700dc01d803519e51cd6026873496e303d45b843d787ae40da152c3c305492e1691d84e5243d2de62b394b896ef185c18343f588720fd41dc4b6381ea2d8a5b9c195033a37f21c7c0470072140c1e6838e81d303a47e2914894db06546ea47fd8ffa35c40cd8dde8e171c2c25548cb809e232a532ca6514da067c0ce8d4496e303c407b8d0a96df03c407b80eb19cd2db63088fb496d3013c07d808296c703ac07b8d6096af39142788e4096a30e5c0414239847208fc1774b4b833a44025a0c0f101d63392080c5630aea106a069c0d3020116d62da85288577097481982ba966f078c1064b2d829a076a53ace8709e23a3a39ac0471a951cc61b88a748e57051c0aa8d868e4713fc2b092f905dd049e02681268d9b4acc0a041a38212068a082c58d1ee1002e59b8cdf0aea158c32a8651196e13c46628ccf09ba11b41fd8c9508320f240058ca906ee0e2c39587230d9e1b348b78c0d030a024c0c98189022a490c5f9400b996e0f241fd80f70caa041424a86390c7a3364639822f0016303408a937a801705348b787350d92002c398838a820b2fcc08286530caa19445a08c0d030a1a4c0c98b2d17e52d065f9818b032a440259bccb717aa13c4662846f199d12561eb8495165f05742674b2d8c7a31cc31c8cd9045e2c0e30f926895fb17ac1834af98d9e490a56dc6530ad6158c32886930c72173254cc65309d52a5e33d8692952b15842b88418950f201447a4a81950238bc1128e1c9503089c1158e1894e738ac10f8e328e1706ac2524709844e4994384870b0d9e1bb4920812e8daf1b5c1884a6fa17a2b1a536cdc703363552532c199032e06546a44a59831a062c67c4a0f832e06546a749f592e624ac0b7898e92d727dc4fa81d5124925467448d3707fe39f2491cced0842349248fcd43084236c248ec2270456386a003c3c9000d1d8625a876128c1246e4c69029131d24661c88030922f1614123864907d2169c48b876d0ece1ebc7d585d92115245e2f185d7237d24562cf91a69227114482c94609223184c3bd490f82de3d6476990a51d451b7e1f286de8e5b1a3c396490d89f6465a3dac24b0f69242637e870110b60a6e138914b053524162c28b5691ff115c261847891fb0f3c64748fb8ae215a421d48f9804a04ec06e450f8a1e4b6c93c48f78092459c06280010d3523d6203932491e705547e148f1854e4bd238dd0850f4e1c6a477d33720f923a62ff909891cb051c0aa848491c7354c0cd8dc491bf16eca3b48d99b4a062c6fd48d5832a066c6ab48d39f72283a468c18b1b79233e0dd81bf01b6139a466c4f11c0d232e07e80829193232449a9435141123264648f6912f923260b3816f1399231e0298237010523160c58dc291871e8c3dc8f76918345b474547698c1e1da245fc03b007200d468348bd87ca4c0245dd285250e062245ccdcb03363562131c24b0b0e098a45ac58710b522ce2ce906e8f471c54794816d260a134c2ad87a28c8315342ec84d08c7718ec32094309163484c7788fe0915f0d440b790ae914b229452c48ab849e0d3c19448a594ca07544a848a18bee11d444fc38700090ef627e83bd18f92276326934a912f1e9c32f48938b6a096c1ab821721de1cdc7ba8099058122461258dfe911b08f412182ee9113160c8d59028910f034c16a943a910b0cfc7a048838a6a3b221d8c217076121fea1e847690fb187430d8f7290f709a491b487981e206340ef48778b1616ac34685c890eb0634a2a46c181ee189c31186c117bd21be41f8f528e37197c32e85490baa3d92264c31f0ce219cc79990e0876316cc89083b101b60d8c160825d04b200c409d9390865b0d3c87a431fa1ba0c7c264832d0f7e21ba18fc71b065a1efc7a08a9715fa3b543388b2d063e51e40e58a4890df19c4339860710f11c6e3df90ca89930cb43df90eb0f6221ba196c7bf0ce6169433886071daa0c9c11490eb1e8221fc19681d515f50cb63df871b225619cc2d28ed5064e08a487581d515b629e439b8aa4864f21ec19686650cce174c264887b066e1efc7a0898110ea0c9a264c87b0cce199419687bf1e821c6c76a86710ce644ac30385a503aa174c4c08969136e201c4e2900503a2441c16d84c8875f05b484e43278f7e1c6c19385e7075d21c62f38326865b21f43df887710e2432c1964871910643ac27d86730b4a21c48838a84910743ac7a090cb152921de43d887d0f7e43ac7a0828f065a21dc59f8981220e0d5c3328c8690ef1efc875887d051e0cb427d8ed510ee0754570910715490cb63df90eb1e821c6c76a86710ce617842aa832d02da21fe43b89e890df19c4303886e90f71efc87487bf21d621ec3d8886f9e82)) (q (ReplayFast.packedGroup 6 0x14765eb833d268e19540d49159034e33b204fc58f066a147408882ed0312027c049828c8a3b18f428e8c39201914762308e0709ba2b6c54a843488c72b7c57b8ae5030e2a821b6cbd7067a3854230846508b2118c9f18de725a649c49ab851d25160c6c1b64e15865e4d1c0d491b29c0f0a247f04dffa0ae3daa6fccd4d172210f26f5c4dd1c9915b65508af7069e29da1b6ce4f26fa0db456c45658aca15b42e4485588a221526f3c4dd1d2d37861d28912904b2a4c57b834115990e1641283849bbb4ae4a244ddb969e05b4566486b91da242c4358ecb11011286250830690f3382c7378e5d06de21e26ebc221045638a26e9cdcb2365373625c84b315c12a5600283871529372e41f83329b8f17d44504d2b89e234aa6dbc5ed0c8d14fe29f853d01050fd61fa8db725e110f62b2856d0b990fd62d6843d25e214e41fa4dc18a72409a21ac6110bed0a8e21a82a2951f37040cc8a8e9b8337f40cf8d5896e737045b98dca8c6b18d42fb4dc58ace15bc2e64dc1833206546ee48799bca21e46984dbf9cea06746f54db787b210e26dac08b162d36c65418a9127ca2a226ccc3531b3123de2be93d08d37180c59d4003a2ce23dc34d86bb000644926bcc955096a252a6bbc153028e375a660cd771af132ce6608cb283bf03dc0ef4cc189e233026bbc4f11aed18b631685f69b53519c8ee4da5a4aa0d441a9895a924716144914da19cda13c47344d998bf2434a6cac5fb0c49364e5288a6311de297a6c8cef11f7936363089458912316144484d8b840a27626c3c2f128fd35f62c192b09ae7094c0184d6d89ce3a5a6b0cf2b2391357e74684f11d0935768148f33063d356e29c93a89aaf0d140b68eb49aab466c4ec4d5395be2b9457b93e515e9354649b893b0a5a24e2557cab508862aba6a7c58f1e8935362b2856d0b9d33e62d68cf92075352e93880bb012e10f26a4c4dd1a8649c48074d47a01a4b4c4684d399b86063c69c4d4598122e060c68b809a87137423694569a7f33dc2378c4e9a6b0aa42e74ba997524052681c22d044a087c70a4cf79a06363c0c68cf69a07063c0c58d029a5f16a4692cd05293d24266e991011b31052e0a589089a4716ac9964bcb972a0a3412b83848037006c5e593a686db39d41b68e629a3f2d841db8b549a2b0f7c2e64d0b9a1606740cd8d6c9a17376c0cf8d4c9a0f341c0ce81951bf5341e6e481991bb534161ef85d087b70f6c20b4cff8ad215842e5863f23cd33e6151843a99eb013c02a843899e735f40cb8e0c99e339841b78e7295e70f945794ced8a2222c2675c2d905b6020a673c33d19cb0b7416f808299c33e24a2746418cbe190432e40cf8b5e033c864405ba57e0d1426493370f72134434e805a99b340ec31c8cc78b1a4ffa662c341289d03460688565200932fe7fe857d0fae1eba65cc387020932de02881bc99573cac796865c8edf42143b74ca98f460d14614c7b909911c0e14a8702924715f4452491f89ba30ea315c3ef0c551c462378e968557247c0c7892285430a84155857a8d7f1c4435f45638ac615d420c4a0f9852366a45cca0f11710f063c683c10da9328668f818f1b5132766d8818f1a4910160848404950f30ec54393e290a30cdc0c2409b8b22026c181425984b221421dec4fb07793266050818881a316b40684c738b16174a11dc099047510160a38404823f063c08f409b813631ca5e0cbc119092e5e30b8b968e570534395450f847a143a2a0c5ad299d08062a082008deb03ac37a4bd18b5e524a387c2270e1d0b5616a8bd0992f407c7274c95831a2dfa649c28903dd32468d78184991f22340414c7fa4f631fa646c34328e5322e0e19347022a00c25f0c04d008e35ca165c04d17c103b614a80ed01923f2c1654c1d810e307471c4c8783624632642c5710ad210f263fcc1f1db931f62dd941f25dd31ee07580f51ac90dee02a803110360dec23d4c759d0a34cc1ff8e7a98e70ac474e4bbf977e36ba003c0f1000d31a61448ee100f2081a5cecb9d1c620dc472a4c63867649c2630c4fd09f615c42b4948a98bf33346278ccf23010b560c58c0885a70b54169808298b701440de87ce98b3054c0a38dd891a323447064c57841e069c2b185750829313e699818d1c1921be43791ae989336d40c78d28840308048bd4c419c2606546f54c3b9a6e06347084bbb81262eea61cc33d181f0a241774a5994b2303c6c84c3799fe063c6c54c35844e088470b4b4181ea2d02619c3db03c24a0421d4c318f1e0862617cdd5033a38e2614c18f1a1d308e695818f1b6d305e60b8dc0983f166413e857a983b0dbc7194c1b88e2105a60bc18b1c2118ae2cc862b08da1062607c18f1a0930162cc825305190aa61548f7c97ff2ffc50f404181fe0102600c06d00d2133a2afc6690abe4f7a5ffca15142e28848238a1097ab0a0c9ac4bcf979e356c0cd8dcc979f065c0ca8d5091c7238c0cb81951a8d29b65368df291ab38140c58db48e2f36dc0c58e0685232f3c46a8716848b0a441228bd51c692ff6199833c97f3366c0c58df297eb38340ca8de697e72fcc492858512792fce49d893512620bac49e4bef9e9606125f6cd15031e36825f5c3ef0b2e106a25fc567097d07b60f6913897d33d2c19e4be39b7e063c69a4be1809237825d8cbb11a7d2f7e686818f1b31083e2b0820e97bb) (q (ReplayFast.packedGroup 6 0x276c3b28f330b3a1d4c3df8f6b280a3c640968967067e233a0a5c4db139a022c4d1409f8402277c4f089c10c0e027c0c984cd099607344a7858505a6139c4e68a9512ce16941238991280a0b140a542d3813e080426681cd13be253c26589c10ff627844be84e7139a264499b89052052259c4d18ceb19b1073610088b505a607344be42d38996133410087fb19ca27844e08607013e12c427389cd11da16b422889a320521d9479987530f7e120c196839f12ce0da406d90c9110a276a100c86b04022bdc45a82d314d608a459d84db169e2c642288fff0ece1dac37e8f8527662a4c8778acd1bb64e12169c86b040222d404f82290996133457b8b3b09b6139c5a78b1908a23ffc3b58f85039a242c5668ddb271a0b4c549420190d62d8459d88b5013e08043158bab08e214445aa85fd09ce2d3c9eb8d448c5721ac5e58a6b0402032c59d88b5013e139c31585ad0caa18bc2c6935319b118be3178ce697970cd45e54d45a08a2c62694c63925d518ae5b08b4f08a218aa593ce05031a34a2100c86b04020cf423080cb236518ae5a78acd1bb64204593420188c221ac06591b3013e080426e862b09cd31be3d88ffd16a908064358b610996133459d84dd121602cc6ed8b4f0106114410084d316aa3ccc3d88ffc90d731bc114886b0d2211bc19c858b116a027c26d846109ce16b4a088de698df35144358655013e31bc6c5858d09ce16b466c93d70eb647748fd927a9b1731bc6a2886b116a027c3178c3b19cf49c49ac80bb19ce139a317c62f28022eac2328847235d31be26584cd1a8a21ac45a809f1b1637fc2738d4318de33626ffc46f08c250046f3caff2365362e23784611a8a21ac32a88b5013e18bc6c59271280216342738bc11b5233626c5caff235d351643588b5039921ae6a2809f09ce1a442d68c731b8621ac2c582290ca222d426d846108de50446c5486b8d22162c7ce84cd1bce0b5c4358ce49bcf16b49964d4597960cf2673cd4d28921744014853929112f2e04f84e7116a339c5e588ed899613344768cd899cf22d404f84e719ce18bc31c863d1bce37fc6a281a7192b32546034dff89ce16b414192ea9bcf30e45d54ce789ba13342658cd9258e339a2b6c56d27da4fda6e1c6070c0a2cd26c5caff086935263328baa91972cc430388ca99ff2b9456f808b15a933d65388a8911de2a0a676cab9155640a455f4cb794e22a240c38a8297d72b9456f8aa11e0a29da169c36305a50b763dc86a30d3a0b72169c0db05a52f2e26e8cd3182e33545e54b83868a47d43394a959e260ea40298cea91972c345318a89280a50249d948b5813e438c64347d98c0e3d9482d8549112d1bfe5a68f0515210b4e2dd82d3219118de5a784d30dfe2c622b1c4db17d50b767fe8b46817318dc196409f9e06027c05c89c1139a158c4f086070ff6264426684cb0fb20b746758691129e259c433903d280a091c2d289db13461ef427b88b48fb3278430387fb13220b0c0c989df05ba33ac4a789670b0a501412385a502970d243de90870bae052a2b1c165017227044e689e10ff6264404f84cd099633ac28e8966817302e404f8691045240f45ea846f0ac633da16ec2dd19ca232c65b4563817208a423784610d2240f404f8bd50c22158c2dfcbd3031e2e0a2b1c58b0d2219448d793790b7e2db228ec3490fb102e628e809f099a132c2b180b9152a30ec637c0ff18aa461c6728f6726b131569639222952b13744768d48817316b426584cd0c5e318467a8ce51a924ccc05c8bab19ce19540d345638996133428e809f0ac634fc93881c1116f0d6419e451d8a3a1c3404f84cd099622dc54a8d43201a33345e5c46508692a5697280ff229e23b69638ce4916f132c266851d013e33b42b1c2d719ca241c46b890b11da181c9f98f648a3b027c2e2862f099a132c2b18cf519ca14722b1c1650ac651bc8068471082e31d458488b7161a2c6467593f32851158e230846d09ba51bc20c8a950ac646bc9548c9897231c4469c4adb867a07ec17748c5918a384a455c33b25a52156332900c8c6f3adc455409f8c6e1a44114809f1322325c31f85d0813f18dc81e809f096211bc67b9289038206f4096885505e6325a42acadf15ee2b9456a860708a237fc7ff4637813e064c56d870d10aa264464b8cff0c6e384c72780f5034e4e546e1485595b6027c5c8903b0b1a3fb42e884b10a5618fc42a4b918c22315256dc4cd096218f45c88adb13c226444e089df139a2e743038451067e19c43dd8f1b0ea6268c2418cc7073e26cc1b483a513b52b6e31784cd1722027c62a8bcb0b1a118456d85cd0ad217da62ac4dd179723446668ccf034d0db662a837318dd03467fe89d8813f027c4c880d10d2208a42308c970c7e0db2068c09f132227840b289df01a2393c1b88e751d6a0cbc4be40d1813e264431e80d117ae2e72068c63d013e277c4c889e102ca03444be832f17390346a4d8d8a813f132c26684b1013e1a44114858b08c23fb41b6852b0c7e151442a80d1230e22ec197934690ab325c56f8af715ca2bc442a8ad886db162c34886510b9615a421a409f9796027c1b64ced96da18cc28e4bcb813e163c7f68ced08e204441768335005603640c494890042024c5e54ced813e33b42e8863f201a0cd461c4ced88c21c342e8932d0ad2461204fc62f013e) (ReplayFast.packedGroup 6 0x159c0f683631b860cfc10c8a891f662a322b3c1ed007e0cfc1b185671ff214e46c341ed83da1a6c30c82d3104a153c2a485850b0615f46a9930301c1209630c82d30e8a17e4412859d2966354a412cb3523922d223a2c5f91d86085c99394430f361a743a24789963e32ac59847459ffa196c2c288a48d3707b401f918d1f824ea402881370897461c2e380cf819e0cf210cc2c7227a241412785830afa176c10c41ed8d36370c0f686190bf2112c546859d0c5615b4967462b8b0a160c2be8a4f14f63af4545444b8bf20b1c482834f089507b601f918d24263f049d4831b0ada014409b853b230e37042e185c703da07ac19e828d016618ac65b469b807e356c30c8567069e36c22b3c6190bf236c416389050897093c2c1857d043321b4070ca63161a3af45a3409f8c3217e44368b4e807f00fca4080e1007e270404f86190962277c2fc836728fa13944d989cd08a241144d182190d36276a10cc59f074a4b2477d919913b106a630b813b908e21ba070c0e1290200fa070c03f013e0afc04081a902760d842d586f10666159c12d8261035a038468a8b2f037504ee01f8367007e1bc419e809f007e163c2d5947d0c2e04ec7c882d7036a345422584ce8277027c01f81a90d36185ca3e8653057e300404082190e8a04ea10cc1bb24b2086209dc1b5027620cc0d3916917551d162c785ab170a06ec0ae84cf0506345234dc61720e6133c0ae844b82c20c1a1edc0bd1dba1034208858d012e10521c2c02f0b1207f42bd8ebb07f106a6225817f013e30040d4803f06c2194c15f80810c3251f430b81af21c60c2c18381a702c2202419a91af099e213c9e292d308c2206c1ed901507ee0b841c28bb117be0a5453d8a91208e2a22225c03f06ce00fc04f85ab01b200ac15f808127a61bc430b81af21c64a2c19e8f910896086610c830a889744849658809060d0e1696a8b3116722a0c52f8b350bf2422c123858528bd00fe04f86190962064c169803f13820e144e68991066e0e8e4f0845112fa0d1487587bb0f721d4c39987151ed6112c0b8817309060e7c3fc87f5067623944a7812f04961b4419285db05c6188c34b852b07460e844ed93af136518be19b897c88970d1487587b91e521e221c2c03f013e18644ef89c113c201c69f289cc807f027c01f844b0d361b9431782bf1802020419d82e100e21d14238815f05da04a4427932307091b962c5865117aa02d414184db207a025c6d4889f08291a6e34d82bf01020a0c19e933505c1112e01f809f08961954372858b0672209431bc58b057e300431b46e58896027c30c8d530d260d64476444b807e027c225858b0dca209631785ad1a2a133c0af87459a922962372c44b0b16194415f8c010dca18de05e8edd211e136c01380250c6e03bc42688b48dcb0cec225c0810d263414267815f08951a6e3498a5908de30ea23dc4f70cc1112e349833d14b2305c996828908da1b9469744418bf2418c87842d38bfe1a6a0d6c25b287100fe1698337035a0b4c04f803f057e02041b1833b05c106b601582d3013e00fca37858b057e30040d6844127ae4d0408888aa8883162c04f86690b8e1704a378651032611ec20f8441035e438c5b78bc125be509c93e8103022221fc80a8c4917c6133c2b683d102860a3c22587490e8a1b1c3698fc5024203240978d3a88830364015858b0ca2027c2208c610ada509c088901488f7036432884e725162154238811118ea0624a138b0501320cb65cd8ba6835b0b4c04f803f28de0b0c2c5865102ca11b423784db0cca21ac2d681ad05ae036c23d832d1e2a058416b85ad01b200ac0b28bc10b924de48bb92ef05de0f84a0e8883104a0d1455c8abf11662602412cae515be2a8456a8af114ae114427b859d0496161c44e447ba5361722220c0db1916506424a8440835b51bc47b403f85a6162c04f82bf08f606c40d6803f0cd220942d6900f1a2a453c267815f10a92096169858b013e00fc15f88250c6e0cec4424825813e0afc169847b0362162c01f8669067e05948a7885508e231d458c8aab06c63b3465b403f813e0b4c23d81b1067e162c3328d05099e05848028c970b9e16bc01f447b85a6162c328809f057e209423d863701de22ac2d693d707de31fa455c58b0cd2139c455885488f70b4c2c5809f104a19a432882bf229e25442d68d15099e057c077901525be15b493e80db1f2211ea4a8c2bf229e139c42a847105d231d45ce8ad4904b0b4c2c5809f057e199468284cf02ba401441248f78ada3c52412c4e71ec64fd223dc87f08f64054267856d02c216bca3a850f05dd15b62b6882485a7027c30c82d30d260cbc6a988ed28de21ac6a193e305d233c2476cd0520c2307245ac4e711a118be2738d3e85a7027c317833d0b1e1a4c04088b505a63af4a3788cf9a5e173a45ac69302ca0afc8a793e308e2254484f8b1915aa2aac58b949b162122162738d468c6f11c40af8df9082918be19e809f09ba18bc2368081213e18dca2b886b89ce2e4231bd46f1a5e4cb2317c09f0d2518ae47b82c689b3057c1eb432d96762b345a78a6b08a2092c31b42d398364f8a100cddb16762d845a790f108a2462a01fcad915ca2b7c5508a7707d2114401f41cd849e0d0426c409fa8f6080404f899113c2270430388b509621a4481e89cd134611441f28c7309a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc3d687a70ea63d64769825f0dfe2cc447388eb15ca2c8c1a08cc50c064e3447293ad05c60b940b58661043216142be80e08433169c12786490eda0f9c34b86d1025e121ca68821884bf05b4110854d09a9033e55c8abf019e097a0d4c1a904de206a14ecac90ecd09be383821503560c2a12fd1c71565088632d87a71eb205b426a84d30ab6179c38942198cb61e9c76987ad0ea61ebc380824f10da0a749d6944f16622c8c3b685e10846121a108d04b168d0736591814b82da4802068cb3915962d345488af5165205b422883e90399017e068833700be27844be8991068a270430389cd0ce211443dc8f2921be017c4e0803f13c203444be89cd0c0e26441a286710676159c30c8193074612dc4a784510f761d4c47287bd0efe1fe43fd87f5029608444b383b513b62bcc4d1884b13b214b43c5924b073e1d6a108c6710f7a1c043d28f830e4a088407592b481a3017c4e680d113c2270430389910422253c10c87a71d42416ca028165266a259a10cc78113bd084619a80d180be277c068894f0b0a25f43fd89e113220d143da89050b3a168c4b389db076226ca068c05f12fa277c4e089e1139a26441a293370f5240a43dc89a30d3a030e75e80d080bf017c19b82dd01862cec02f8b61042229ac2c28b4f06ba4cd4549824715ee0b1410c86190d2617e435b9377165602947b394570a560e1c1cd8d1e84332d8412f8ffd0431097e5a78b610b0a032c48586550f5e1e9c3bc86fd1eb209c41379461014a07c45959457007a4b649eb838716aa098412f85fd2712206c239852b05de18c47b3435d81862cec16e8211169e11445b08a6b02ca134c1ae8f330c321ec4811435d89a63ccc8cd8c6e85bb017c19b80c316322cec02f8b61042229ac57b8b4f08a20b7499a852515250b765b08b1902ca4d74111cf330f624392108c33500bd061e32a903b25b2477412f8919097d030e02f8337018600fc3c9805f0caa0cd40c3885304b605f41ae83f129224cd496c83e107e6088c0b2821105ba2ce43ba8b4c85bb16143c487d91646168c81c92b105ba186429d83928423152452f41878422061c3ca8541169a2a442288247058a50143de87b90dfa3ca4268854d04e2063423145418b0a197c2a087a6830f29dc2d2818688972ce45a68a67165108465348a63149e16947b240c380be0cdc02f803f0f260cd4061933502ca084459c8a5f16623d7c3c042118a92112c2aa859d0b461a6c82d87d90df62c5c1088b288d372c8c39b8b488a9329a43ec8a6281871a6c46587950a82030c3d385490b4a197c54847959672297c8818a828f2717fc6e18d5b0c311dd622884d71e661efc81c8f7726222c923a2c45128c23ffc582469b94ee169467f466f831a4dda2a0c6071d4219b42d28a8908a24212231c4630f4e1e04548942b1699118e3038ea120b644cc336444b8c0e19b406187b9169a1a743c043afa69a0c2a108c21126d50b4e1ac88471ba618447e4418795ca3d9457a40c39eca36d204fc30d1f79017e04f803f00be2b3455c8abf030e136c114861905a60cec5289191158a17ec55c80c3076a1ef44c087790efe14b4a64938919722aca169c4db15422b343038a710b4a50143de86fd067646445288ac527f650a20c3c05f159a2a8455c860719da3ccc3df940514e2030e4408f77207226041d88ab280bf027c01f869b0c32017c59d8ddb169e114457b80c309b60cec535919116aa13d42c08187076a2d6c296844b020a3dcc3ad418784962bdc2b68a93075e0b1438c86fd0fae09c4a608b2a81872d3c065865116324d743b3876b0dfa3e149c2938d14d62a4c3a280d480bf1a6c30c82d3013e030c26d803f23220cec02f858b0ca20d8c1da8187068a2b7c5728a5715de2bc40b685fb0a5a416c3be877515b232e49c4418785a6017c2d78c81030e05b46fd9379284e04448b141879662298c5a38b490496160429694030efa444c1f08b23073e237a02fc56d17d633d42d2824f21ea19bc98187b90df6298c5a3871500bd030e04f858b0d3618641698651030e0cec23185af06c615041a28d931902030c9d88d1888c715b465b85a5049e33fc33793031b261bec9d98b0c830f027c2c5869b0c32118c2d783630e8a15041a28d9301861994a088d1a8187030c05381871619150644d8cff0a82168c1d88ad888c70b4c2b68cb708c6169412793030cde2c3437d93b30676364a06ac363262a510c7c882230426035406d881b06fa11d23a2c5af05ae199499645598c9e156237fca89150629fc0b68a66876b186c24785270b6a0ec41ec8f8d07691a6e04f803f0acf1a447e0454195e2167467f444b96762d3c2288b2b07d21edc3c984d68653163480787950a8107b62f68dc6813f112c04f8acd1572181c565836303da18643a2832883db0d8c44081ec86530ca44c0444b813e29c45668ab90c0e2b2c550940522061ee4528869d1ffa2b141028ebd0c323a9455543299eee1a8c55f42018c0e15f484340cf8b0615f455594531589027e04f8b39019e08043498bd1067908061b1890703db00fc7e093a92006112a067c6ff16c1027e067833f03da0d8c549824f013e08043d38ed31bb60ca2100cffd16aa466c8728b18819f07b410081ed121600fc57b918d1f824ea409b85c7230e376c5a78865019e2a4a10cd19b16a90806100861883db) (ReplayFast.packedGroup 6 0x16ac16f85c908120bba432c46923411ff6691823a8fb30cd411d93e31876044432985ab0b1e509a2b3c4dd0b32159a3cac489202d08ee19d823b14b230ec3ca8865120508ee48082770b1e0cd419d823b09ba1f643fe92d912051ff65ed818f171110262bd94270812008c89783df108908ee480827f05ae163c19d833504ca4f8c174823b0ffa064c0d881ab1cc238946f48e73028e1c223fed3e3022220141b584eb150e508c3fe848911552406480858f067630ec52c82ed051a15dc26e903b1207101c27349018676240426e903b09ce4cb42b584069203163c19a93e305da044414685770ade509a47fc335030923f643b8f4d0b9d23b62c585ab11da4ec247bcdd714e523be2c685ce91db16ac2c689030b9d23ae246944891cf17fc84948df9a2a2cba1d7c3af060d06b632a81ad0b8a15ea050c0a1030522ae74891611155232e0c78cfa915718644558a271486232c52248cd8fee33ba465c5a51af922d62de85c30e2d22ce5d8819f202922ae68589fc913f2d940b68a16913b163c2d591ff26b5102e37d927b081519e633b867917690e3e5b8838e91374d5c0598b50910b05546bb48839b8a1484a24488189d24b5c2764871a8ae0fbc7b98cf890cb219426e486f8b5616b4276486b8c3a0c223fac81b0fe914c62cc936d08e64f52208c0ef0821009e81d8c55016e1374013802505aa14c442640b7a04240ec05b4865a8ae11cc9eb483990720cca429d1d314b1213e6fb818d1a25211e6b58788904b13c4a06818f1b752006695818d11991fd61cd84788fb311cc0888c9908311f0627894251c151ed65ed818b18251c2e22b84c30e16458c47f839709b91ea6307927509551e9670f8e3504d234623b6c76d243d1e56609818d17111e4e705818d1a611e461e783d11cb51e2e01d80391c411e2629190268817102c1be47038e0635a21c7cd651c76392c70c8801071d1e0e67e818d1b911dd627d85a90e251db615b944324e11d166d9818f1a4d1bfe02386fe8e3713c41e483c31ced1c5e32a93da8e27187440793788dff0a5482946fb84fa0a2c2bd4417882e2de4649869b882e207c41a46619bf618c60c68d188c5738240c68d2c8c2713c46dc818b1c11183602380028bcb36bc0c58e028bc704fc3b445dd99d2063c69e45d789e223f22dacaf92545159e2398418823703fc08d840c8823104423e455983aa017a2abcb3319522aea2a4cb0f11de2ab22a0c717265e308a294c24b0c9e1e0a292cdb9031e34b2175cfa505d61e6c2a693c28a3f14ac1cf93c51301135e1f48a6e897f186c29592ca896f11442ab447b8c9616941238f0088c717e4831444b8caa13ec2d9860d0a521834775883f0bed10b66f8818d1a1910a66ce818f1a21108e5d5832f20290fc62d69271201e352a1f3c02f07710ef6a528920876b521449043b18b3e0e943a1877f08522d7c48043a38f0243c48728a5c84c7092c9b586fb1eb23b4c3c8425987ca096413143938f824272191cfc1231a12c49e3425f8b46097a16ec53b16d9097e1f4816d04bd09662eb8258858317e4311426f8c3609ba14ec60708a21c6a137c5b50761097e99b94c31705038695f834500de3abc77f80e084b3178c2ee85e50ab2135a10cd2c302d73c3c878413b8bfe43d206ac4f5197d017e02f86f1007e26cc4e0805f02d627341f4821913b60fa422883610c2e51f406a813a84330d847fb8619139a11443fd84fb0c2624444ef90471346514c4ec8ffd0f4e3d6426b81650423372c8d7416b807e26cc4e0805f12fa05ac4ed948106ce3fdc30c89df0bf2273482289a3042216142be9447129d08461f484510bf210b43d687a71eb20c8c26b416b80be520401f805f13be0d9c01f805f13823fdc30c89cd208e268ca2989d901a315f435b40cf87ee0d8430b88471eaa46bc7e4881a807f00fca40805e807f033c01f8b5901a2017c1b08b39169a11442d586f10c2e3a6c594813b07d203560b281ab09ae0a7418540d1807e033c5ac805f15962d340b68b390c12241c2d583670de23fdc59480d1089618641f483a50b3e1d9c3a1877f0852147ca6480bf04122d4c12c82c0807f017c30b805f007e0d847fb86190bf23d3c09d816501aa2cc458f865d07d2428a06ac05f007e0d847fb8619027605942fc80d508a24124269413b9f9204ea06ac05f007e0d847e48f55108e3fdc30c8f4f019e16ac3298b49164646bc878881b107e1ebc1c2877f29922d1a01fc05f043217e401f8ab9039a2cc201fc16b00be033c10c85f90de20d9c2d58e9b0ca600fc1c981cd16922c8c06a8211061a0c1c0da8f910679035632484dd161a07b406a865d0b060f8ca478a62839b412412f416b80be033c10c85f90de205ac1b3865304de180c1c981cd061a0c1c8ca812d04120b745a48b2315120e942cf8341267a0ef422785f687272afc559835d88a2473a0e6c5f9039a084416ec16d04422194315421196922c8c1d291150a5a14ac10841cd8cba1e9c7ac87450dfe07345a4847b161909be55c8b31150605b4432416b95ca41240b54219a8f61862067c05f019e184c27d86530de217dc22c81a926220342067c05f0c2613ec06791af03533d541b085b10c2606a20b5cadf28c22b62067c05f28f6033c30c40e190e24dfa067c61309f616ac32981930de217dc22785f9019e1164988865d0bf2)) (q (ReplayFast.packedGroup 6 0xcc45eb82bf18021184945881b1762108c5df8b7705ce07bc06793eb18922f7c21082950e6100365d4800c80af009c19e80130d2619dc8d792a906622f5c2749309014240240c1841f25b251244268773116a021426e85890b8a078402b82e911ea006c6858bfe80af2dbc5d8842317c62f7c23e8c491716011c14a80c707a208b41eb86bb02861aa2009c027002604c402b81b924e2025452c82e91e210256098803f004e015c938801314b230ec174846f24e206e40da880110f1015e0988095027e004c01380570516025c30b82aa812f23b452c4057826200fc04a801301760cdc81e84e7012e061c17482ed00ae2f540d186672009015e61d8793109e11cc2348157117e17dc1808c3500ae12cc25c8dcd0aae2d1202bc1d300ae0754a464187982e29643338bd5200902ee0988095036e01440098027067a2ff42b7857904c220fc05d84e7050a214c0948186850b125421d40bb804e0cf409880132802247a04bc15d092a4a6c6ee4095802604c404a81bb004e40f445b4095802604c40dd8027012a138c1b0867f067a0aac1d54095880e04c401383a7075e02ec05e8097012a0a1433382a50af50ebe1d58131007e004c61d846f10021e4a1d5c131007e004c0138a59017a0afc3e08540874f04c400981bb004e22da155c5f708d2468a0b3c16902ce2a7a098c2ab0262009c4768131002629644328c3a871f287c50a84b514310aae098828b8026009c86a833c8263101c2754013880e004c08882ab02620a2c19b855f08d2199c2fb867d284d0a2e1458130859739ac2788e6e82630aac009812b24de044417682e9004e0b2c19b903d265e04c4333838d89ce16b4a134131835e06c42738193083e04c2165c2ab035e06c4009812b24de0bb41748027067a0cc4273841f05964b6426e42cb83260eac09842ab90a213ac145c013025649bc1748027172e0cf2098ce251ce635fc69b8e61059637a2009c01302620cdc9ee81848263004c01391c10679004e0138013026240f49974131871e004c19b802b0cce0a2c0d581b102621c4c3ba861d0b5e0eba098c013207a0e3c0098667066e139c2d694270206008c9bc828b007e00ac06c81ab004e04c44128540826316b40c9846d01020afc2e485cf25360f7c8bb884502860bbc1038501194230dc64e812f24120e32009c38f004e0cf426e83310026103c3ca92d909cd004e013833d06620e3c26e828b035606bc0c983fb25b2139c23f849909121cac5b78c23193a30dc15583c308921d2439486d3074e004c098428b871e061419b833105150eae14292d2871f009c9f1946f265e4b4c03c88ef0ba216a435e9356862306c485042cf98a208ac63541a5837649c407a41a39d2200fa07ac42d26c2198468387830292068c6808ded04d21c22000ca75045a330462c8295034a03d40008e590f221bfa02cc47102be133c26c929b077e1cd445f8b41150231641c782d1291a01643d242cba5221afc93242a58b5a139a142c285007d0a2e26e92d909d9016654087031a2100365d8901517be0a5402c822b001a069207ac22b059e1ac418840b78922237a02ccbdf04562d0445982cf0e0a1b4c3fb8bc2804f0cec01386930ca616ac05b80f504fa016207ac0b70676009c34985ab0b1e0cd433b8bb50ca62a5c145857b09ba0fbc1f980f5285a17dc234881b03f64c6456d8c0511e20bdc9e5428b816e0cec01386930b56163c19a8677176a194c54b825304ae137407a942d10c103d62fb90c308ce515c27440b78676009c34985ab0b1e0cd433b8bb50ca62a5c13280f505060a2413e86fb24f64bac14582e9034e044c2fb8383016e138c272803f285a102c1fc812b0166105c21f88c7077e0a940da8b571502006c3c582cb240d0a965ab8a8100361e2c5f0920685170cec01386930b5619dc07a827d0ca61bec141858f25d649ec19a8bb5152e0a2c272942d0816303c2fb838307f202cc15281bb0eda202420842a5a3060bdc20b428b8676009c34985ab0b1e0cd433b8bb501ea0a0c9a7865304fa1bec54b9181057a30e42ae85f714ca236415290a909120a2a152d18126b64a0c145c371143227ec14a8cc081eb0cec01386930b56163c19a8677176a194c54b8bab05d2069c07a84e304ef00fc11dcb2709e218aa07acbab016f23d41834059881a1372013c23b05160a0c1d58277067608ec1448283004e0ba426e840f08de02dc23f840718ba30b465e8c9b18f2332c07a837302a600e411283c909e2226402c40b789ba02c405b4027854a09dc19d823b09ba103c3da879506760a9411d827d05160a0c01384e6854b09dc19d823b05120a0c19a8093030a13740c481b1035e2eec20780b317662d8c0118859187211e40b083d7016e12243858bdb18ba2ebc6448cbd191e127c681814d06e20a9437f40b7816e139a13bccd5080e099419d823b05060a24145827d04ee0ba43ec87fd0326335401f84e7083e164441a8deb1cc235fc540837301da39cc0db889a906b0fbc74884711069226e6bf8de91c2231ec62c81a08ffb401427647d984ee08ec204c335177509de11d8335182e4dec08c8cd51d8a0cec66a83350476305c61c937b04ee00fc273840907de008c60f83170632226a204d14f050b0afc748427791fe305a11dc7d9047621943fe8277050a09fc3ec823b066a0cec52c84dd0ca6) (ReplayFast.packedGroup 6 0x306200cc00507920f2c65640038032131400c8003004e11bc666402781f2009c00c800308de325402b8c86804f15842b480cf0032000c2e68005070e17b45ea846f18ad000e00283870ae2158400191f308322dd407a4003803213e427f80030126046c07a4003826200642628003003217b42b4802715fe044c18881af01ad046e31e80a998d20bba013c003003217b427c80f50c7a0bbc1448d9080070064262811b0b7e006408d8c6109f613f4a4480cf228a048431e8135015233240138009000a0e1c9158cb518e2329c66b8ba717e21084117819b000504d608d8131a4322f4a090ccdd0237006426280f8822700141c385710ac247cc20c8b7481f303d434784ea81eb537c067c0190c72033c2378cd281af2f0434184e6819f006405bc6390c7e15a42b082ef286e173a02cc289175900660228059003203e418d8db70bda17d46618c85222e129401f932523ca0cb458f40198032325405b80450bda0ba4322401980b201142f685f5003235d40548055095e479466188d68033016402280cf1b6e17b42fa8cc301d200fc25284a9222e006406b8c8481d317b42fa80e900324c9404884a5190a445a074ccc30bda15a42b885f509f613f4254929d086e47948a288b9145d033e174804480b301142f6805901920c6c322805d0d22031a064c4091e19016618d8059192a17b432280b78cca031a02cc5f103da0c6c2f686450cca02dc18d8db7008a04ac2b9805900a200640db9187015a2ff205bc31b0bda19143478045025204ac18d8db70bda191427f84fd16ea13ac28b8031015e461a051c0cd1889007e07f811b2155004e014929c8003007c0008013016e1b9419b833b0bda15c42b9923315fe0ba400c80a3059a06d407e9441060a0b841b5824110ed02de000801f0142004c2b4856100ba02d633285ce8027007c00085710bea15cc05b943701920a0ca3780b5067a49c45fe8025036e0bcc93682ef02b2004c962835b28920f1a064c001003e031c02b40b7803e00042b485730ac2028402e80b70152033c06480b1803202c426e40cf803e0004050804481932ff454b85ce816f000400f80a1018e0172050c5690ac202da02bc5ed0bea17c464a90e31141007e00085ed0ad2158402b801f05d2028419d868d0ef60c4457f836511f9028600f82e900ae00042b980a1047e03bc063828328de03fc19e82e106be2ff2063c005070e15c42b080bb88321372050c01f05d20b9c0008005070e15a42b084fb0b9a026e7748044803f015c00085ed003e1a3454b8306812f01b40358b14803f00042f684fb09fe007c5fd800080af000400283870ae2158402b809705d2026c3498665082a2f548f9409b97b2062c0c78c1128de2e1a04bc001297a015e0008bfb0d26199402b82e901dd015e0008bfb0d260cdc2b4947500ae01662f691f7046e0c2202bc5ed0bea13e4183830906d60acc355823711f62c5427783df0955009e0a3815317c9004e0db9324801b18742fb849b060d000601380010ca23e6a000c01300b2000433b90c280030164013800d24e200040098693066e198c6a482e905da015c78892710d26352402b88f50e9d015e0dc88f500ad0166006804f0002004c01380590cee19ec04b866504220cf204bc01300b219ec013800d24e200045d582e905da025c0da84e50d1a2ff492d81a4812f004c02c86770002009c0069271175617dc17682e90cf6025c3319271175623d4274842f054603d204bc04f1b960cf202cc027001a49c400080130d260cdc3318d4905d213ac0da81b90136139a02bc36b0c3a21ac99184ed0226014c157884c801b101c0008013001a0cdc54b86930b560ccc33b90f30af246bc6e5806b00a2014c033942d09d206b45328821258e2dd4122400d8026009c19e868d00ae00fc0098027067a198c332800100b21b9427386370b5a4ec41f78f7125b235bc006846b0c26235202cc01300ae00fc013833d0cc619940008d4905da04ac0948097037650b411d8081057e125426780590b820b849918b9909cd025e0008013004e0cf43328d490256015c331827701020afc2678fd700b30a9468a40578026009c19e868d09d500062038013000202640d78ee510a2009c19e86930cee46ba006d44911064a746e2400180ae0cdc00986630cf2025c332802700024b4c15f8bbb08ed000602b83370026198c33c80970cca003423b82e9022204ac93784eb032606c401f94270b7a170400d8b5716de00046d0400d80ae0cdc00986630cca009c0c28193036200fc0068111284e0bb417485c103aa438c02c400d8362064c15f808121c619e404b8bb1008e21fc267814302c210a400685c70b820b845f18b6f18924b7c147822f07a206242738103083e032407486bb0d8e1b4c09088cc812f04641c6400d801a10a204aca4514120d1450c405780261a4c02b81ab004e2f5c04a82e916ed025600986930b56009c19e8331012a4cbc969840d057e104204ac027067a004c3498677235e015c01f81ab0b562f5c04a80a109ba119c1fd858d0e2e073c0c9866b064206a42158097017613c40ea83550e3e1b1c36980c711963612063d2a3026a12046d540bb96de17740ea83550e421cec3a2871b08921084690818f1b59028662484f10a49025e68b84f117d90256013833d00261a4c33b91af08b2015c272817f0356))) (q (q (ReplayFast.packedGroup 6 0xc1ed4295800610d2149c0031b510a36001862c8517000c6c64285800633e213cc00304f10a060018d4e84ef000c1504267800631fa130c00319210966001928e848b000c5e3423f80064de211dc0030d9908de00182ba845b000c47a42258006509a10ec003080d086e00185908423000c3e9420f80065242103c0030ffd069e00181a683f3000c76241f5800621320f9c0031ddd07be0018f6083db000c96f41e980064c520f3c00305690786001846a835b000c96c41a980061d620d2c00324f5068e00182ac833b000c17a419b8006128a0c7c0032185061e001918282ff000c8ef4179800646ba0bbc0032301059e001837e82b3000c8634157800646820a1c00322b104d60018fd48263000c77a41218006126208dc0030911045e001857a8227000c2fb410d82ca4cd207fc80f00bd03e6001910681eb3ebc4e440ef8b1a174a074c003236d035e3368f770c0e2712066c16d04b1032e1ca8206819305a49b78ac0818f059c44f40bb868a25ea05bc5850b06251a05ac9e90efa26e2058c601061e14bc31240a38bfe17e4756931681433ebc51c409b8086225a04bc16911a502160458a1080f7000c31a40639e7625a2030c5ff287d017602c8c8d06a225ca02cc92b068a24a202bc0032519011e00191b2808b0d241a789728023051c008403b816614c2013c5ef022d005664581c0802306743844009809e316a002c6090849000e00a8005070e083c00a802701de0054658815f00223344001800509f213ec01d8ccd23f63294004844307fe2dfc944804511f626dc4dc852d136900260028377002a32c466883cd001215a42b0838b0b9a1bcc39787470d66112420f842117461d749448c0705922dfa01dc0151962334400285690ac2173401d83ff17aa2dfa01dc0030c3213e427d8b110a5a2c4a008c0150012000c002803b070e13e427d8c1500b20f7c0238c5324fe231c10d823d18da47b461e815300960174168905300ae47bc1478011020a487a02ec015000a0f246584057802a30f40258c53000a00ec168905304ca47bc87b8010808f000c516402780ba005600a8047008a009a023c003012e015402885ed0bea13e427d84af1802479447088db11ba14b466b404580060002013c04f00aa23ec001809709f213ec4058803100e1fa42968b6a802b000c01382e900ae011c00a85691986186463b86650d262fa40018045004e0ba402b8015008e330c30c8c770cca15c4141856680af011400a85c719b9011e2378026808b0184063802708de15a42b085cd002a330c0138d750bda17d4074805f094a04a488b80631909009e0238085002a01ec02285690ac2015c02280030bda15a40138bd70d121a4c66e40858676031c03dc04701fe13e427f8281002a000c2f685690ac20a0c02285c90cca1a4c19e82ef21824d9a022c003182a0112023c9ff17f6199402380c680b3000c94f4047808e13e427f8058808f0bbc002838709f6026a013c005070e15cc5fe8239004e1c8a00ac0150ad2158402380578cca1722023c015008e015c06380030ad215cc2b0946f0b922a5c5fe4057808e0a0c0634015808e000c605807b0482305402282e9002a0cec372833702520b84a5e9441246620ca00ac0470006305400084f90b8e47e402282e91e92276429582c3000a015c4ef857d1ffa1ebc3bc86fd0a1600544a781f3010a09c40038cba810b13e44ec857d000618642aa824704964ac44b3897d21e6032a00ad4370b8e0a0ca5d8014808f011c030c5690ac202d202bcd75018d011e5fd804700c2000c2b98a9700ae2ff2030c005070e15c42b08b751aea106202bc2e905da17b42b98561051a02c4183404793fe000c02283df162a08dc27d84f9014249fc8a14027847e17b42fa85f105e6442441b4019868a260a00ac00519762e1c05180068023314c61e82931745000e0028387002a083c00880150032009c001943717aa18e400284f9196230946688b7f0a060ffc4d24027802a334a00cc5610ad2173400a80110c72334a00ac01108de005403085610ad2173405b8010802b004431f863d29bd00462f881ed008a004418d85ed0c8a1a4400283870ae2158406480ba802317c40f685ed063619146db85c7063601141768f490006187c0028009004e0044094801524a2001c6108c651806312c43d83730629005600187f90ff6015c0428814802317b418d8645008a0044176802700123d240019271002a330c0668019000a00ec02386a90d763db436e86650ae649340cb808d224e0cf45fe8321067e19ec0bc817501960c9c1f4810d1e7d00562f6831b0c8a011433280111b6e0bb401380090a563d24001800509f2277c4ec87770a0e253c4ef85850ff213ec4ed8019000a00ec2b98fcd256a064c7fa8bfd01d219ec0654011808a0c6c1768027001200647a480030ae61584132828d014a035c0948063019a0064002803b008e1aa435d86a50dda3db436e86e7249a099c0cb808d03f207d492b91270a0a004400a81e70b4e05dc83686f50e7d035e13285ed063619143328db70a563d240018005007613e44ef89d90ff215f42fe87771eda1a9437386ed066a07d44be899103d2079ca17834303b9033e274836109cd03365cf84f11741028e615821d1885015e00c80030c3e001401d86a51f4e3efc656929716f5009e05180cd044a) (ReplayFast.packedGroup 6 0x393c2368e3d0792438c6ea818508de366c075892f011211fc24683c11c7d022627582bf0b6e453c0f992d2806f00a46f980e31c8e39342378a0f01be393a014c03f18ba00a407880eb018900a672680e31c8e11bc727816517f2366c8b786c31f8a1b3c3648037007e3174721804b0052022404680c5881a343a014c03f029a00940628d6709d210c471f8133033237541ea82f30051012e0718e47004a11fc248804a818b038c7238025007e3e7c0628e3f083e4b72071c0e3004a00fc0ad893481c7393c258803f01c64074072800124ea0982071ce4d1c9e037c6f98bf90002390c2348c5d007e08b46ea8e4f004a13c42eb88c908fe13ac305817881bf00fc87d811901330984000403f82aa02646ea8147007e359c0c98e4f035e37cc08480df0da204ba06fce4d08de1b1401f8d671c9e06bc06f8df2813300fc04c404b828a375201fc0e31be6012c726810308de366c01f85088207390c723803f01d6064c27883cf11e611fc02f403f81c637cc0258e4d020611bc7238e43028e064c27883cf007e11fc3774103832616d46cd40e3817e064c0b280e3020e37540de81090206067c1748e1b1c6600041138b028207041c6ea814701d606840c981071baa051c07581db03ba038c08182e91c65040e0838dd501c603ac0c981990daa0bb470d810322b5076e0838dd50326076a0ddc14701d60d9c0d08153883e139a083c22f01c6054c0b280bf18ba38e40dd82971c520c0472684690225038e0a9808d02ca03ac0c98d9b17f2041c0718dd501be1b0c36286d90dc6393c0ba8b2d036e3e3a0edc6e10d9e0662071cd9b03b6038c36841db832606620a9c1930f8a1aec3698153033237520a9c21b05f609d410d87c51f8a1b840b280eb017e064c0e0830105ee38cc60e815303b63934000846f0c8909d610d87c51f8a1b840b280eb0326366c5fc8b2d04ea0bdc60e427585f6086e05f821b06c60ada117c1b71c9d086e71487c50d761bdc3e38e1b06c2067e0b282ed17f106660a3912882ff0f643c4852307cd0556723815502b713c4721415598ba050610e805e824f11fc1eb4103888a390a04cc0991acd03961748a0e81bf45bc6cd4099836a393a048c22f024d01f624584970225012e6ea81ab1c9d00960128a6d1c9e0c4461740259c9e064c012849b01ca317409c817e80530bec47b40259c86064c0728141004a012c014807d1ace065c0cf8df3062238e203ece47079e13c407b815b1c664c946cd803700ee01f403f814d18ba037406f841f086238fc247804d01220bec1588301183a086c04c822f123a394428683db0a8d026607b8d9b006e4d447e683fb2512283a048ce3f11ee3ce2025c19301ca050403b8051009638e40cc819f1be6359c04c904f20ca0ae4018404b804a391c1e780f7032603940a0815b264a366c01b807700a2053417d8e2911ee012c3538f6d0df21b240488d67032e0c446f940919b36053408180910132283c13a8df282070374018828f166d039608a8df3033238e417f8c5d030d00960c9815505f2393c71c8e3321c649b42488df3004a040c08782fb032e366c5fc8e2911ee359c025840f082203943c784ee882310c47218e3f07862e32207c0f71c850be60aa82f31c7105560cc8df321c6393a0a6cc5d02aa054c0a3814d1c8e38cc6ea8d9b264a0be42458112881b05dc6b3440b8272187426384a8881326a456b840b161610243dc87a3161d102e56b83210a9110261a286731e823b542d28b1b160e3d5c53e4279930205b40b78938834b16341f785ad2076069413c91dc808b01144c3834f0682266a203c68f0ba63e74329910e87b7404412c43d7a54a1e321e5c46320450efe02884a684c3098430583af8c1e13aa103c457040d0eae271805e874f0f841074203840600f21cac00113b9097e7698ea12525048675e89a28237138c27081cd027e2cac5a78619231a0d8c549811b16c203545aa8205122e29aa08dc31b0ca2048408d86910f51073618a81cc84330fa42c285290f4e422a0e6c25f09c608645b08b4f039a278210cc4e104322c8c5948ad91aae26ca1c6cbdb028a2fda10cc61f000208644ef425f89c2138c2fc831516522d345b08af504be277a1c5cb0915a607544cf43778b523edca4a85ca83bf3ccc34f8757240213cc0ef8f6a86c325741aac96506ee0d544ad832d12e20d144b3831f1e66016c4b79029207a257a1aac32d12e2259c4ad805b12de0d84196897112ce256c02d896f06aa25843288345063e1d5c799821d12c640a4898895f073e136c19d875a870b115c307811286ab0d541bbc96312b60cb44b8896700b60c544b743618d2225b21aac95b065a25c41a28967063e3ccca30432d8b2a0d544b28361065a25841f491c5124e138c4b1845106ee0dfe82484d0865b259c378832c86c30d541b083778d1a25ba1b0c96512b616544ae865d0f4e010ca3e892686ab259c9ee832da34a2572193c451121d0c56328821c860f4ef402f43058c0e3c7c2288f8a85eb01844e5860313e10abe0c982af11a10b462c682930f850b3612b8d72859335040cb8d8e857717e48dc40979f72261c04b8ac2846308c490942b584620c22152c5ab054a5042157d32511710ab64e8873712c900360b4816d1419000e001800c803f000c00f42ab800621c2152c00311390a8e00183848543)) (q (ReplayFast.packedGroup 6 0x26d429683ca80d327ac4e88067924646b2028c00902f216ac32987f100a220e202ac96b03aa0b141b040539fee0004343405188be013e0f68182804706941554021a40213541f2838a8013060400480230042013c033818300a2014c963829700124d1c19f81d5112a521c4454053809e0084011818300aa014c0348ffb1e8e139a034c04f001200840118183268e0754027833f00ce05940c08895077a223a033c055121600240ea88ac80a3013c028805f00460084407818880a34024027c009009e01441578009009e014405c81f30336013c0298fdd00aa0604034806700d601b44208821107a239c41341f380a2013c02a81f311721b2c27541f3850e002205cc009009e014414280b90337000445c40b983e601540c0806900ce01ac03688411076208c41e859d0bf202e441082512826207205cc009069e093c436883080ab0024027805100aa02e4000868f179e080405cc0550012000434793dd050d01569b283bf1e0616c402a804f00a20ac40de88b90172012c41d883d096a39fc415821b033620c2158c06900ce008c010804f00a201ac0368183176e22ea0c0c1810012229c0ea89068303008c19b802105620604027805105720adc3488bce857300241588286856f0024011833700420ac40c0804f00a2000445c8287850e209a158c009009e019c034806b066e01b445d8051055f06f414bc28500010a2e3b784f28173013c02880b884c30c54275425184a20b5c2d79024845f181c9fe41f783ee1abc3e3421ba58e20a205cc1bd117220ba004c7e104360cfc004881300a6013c028822f04c21f741b3836310320d842d28285101617fca02913d01721ef43dd85e702ca0cec3808753037a1f547c18725061a21ac3fd81bb215a1fb2130c359043508be10d802300423b7c3e780091026013c028822f10160a2c13087dd0f9e086c02a881906d6123c40386050b3a41543f9428b84360024409833906ae1f543f08067009e0144035836105c20b14471428580a6014413ac61106360c22130c68b179d08be02887cf009e22e410d822f103219ec5e7422f8012204c3e783370fba086c19f90eb0f721c543d587f28437086c01180210312013c0288a65285a1f3a10dc7e104361f3c9a3942d02ca1fcc117880b04c23fdc40c426184c21fa42d189211e661efc3368607101e1fb2117c22f103217fc13083b50fd1098602983a909c20d8428e87ec8477168c26b422f8b62138c27288070ff61fb43f48609096a378210dc04f00a208045324009801208bc3f44009801220640f988071eee086c3dc422f8012206465587f284374b1c3f1933f0fe508060c9900883e7015402985a92241002632b81f3040200241b3942c8403195ca3e81f28013195c3fd81f30b62201c00487ed0c1213940d887f30fd23fdc1d2880b096a244a0f9c7cf2012013c02881f28013008c010804f00a200243e7818303e729945e788b90d1e2a5a004c0230042064c3f884e3031200220f8c5a31121077681a865e83b70fa42ed85e706fd06be305868b0c89067e814864d07ca091c783408181020afc170419ba0521d943a994832261056e8988787073e0f84a5841558bf627920a6c58d0d1e3c0c305865309d242a42038284828b1c643de912a82674a4c49541079336263c989897281cb081c276403f867600fc4be894f0496264418a80370686017c4e080e5207a273446488bd134500fe18a805f01ca041c01f89e0820f03946c18991062a2734072805f0cd613ac1f28339129e161c4e08037069639d43038cdb08f6041a08fc58b0cd1041e1ab896681df073407740e58ca2050407241038ece1ef439340ef901e25f2072c68d009603944e640eb81f22702072c9e1262618ba071c4cd0475038662f82ae81bf22e411682c881133dfc32d404b8096291406f8f030c32286404489f70b5624d430b93711e9621cc4fe8a09148616142fc866f2931037e0258a45126a000434785ab01be435c50440df8096291449a80010d1e0224190833d0452025614584611f8102260258a450c2e28cc49a80890002186450c804b148a16ac4398689148643c43d38ed3009629142d5893506ca3d2c4fe9393141102260448a33145e012c522872d147a3c0c347858f0ca613a419d8a430bfa411451381a5011b03bc155408981120cec5214089809629145198f0308fe28ac1f4872d147a3fdc19f89350afa1fac07c8a088097012c19d833501122822025c04b1412023430c80951486037c51e80e113fa17e432a8893147e1674100821d145d03864fb85ff2206286206fc9f7012a290c30c858501be27f42d292b081bf16244fb8095148618642fc866b21161e9c750804b141207bc34985650a6a3ddc51f409580960cdc504408d8096282419b89f71486161404a8a3d011a0ff204ac04b1412037c04a8a2e81bf183c062c45702f1025652185fd239228ca046c9350a2200f48cd838703e22174513404b809602265218321119228cc0708a1880970c844fb866b0ca2025410e88c914660e4c517403f86b61a1201bc05f126900a60cd84ac804b39340718e4708de366c72180251a1e03c401b803f08da38f41e483ff023e1d1c727804b09d2107c2244025807e31740bb8e4d1ace00a46f9803f1c9e43ec08c831104c2009420f8880804b00a46f98e4301c6391c01f8025006e) (q (ReplayFast.packedGroup 6 0xd249f88335129502fe4df89c107ca19ac20f85a3258608ec08184431e62139c3dc81650e86109c4e48f29017e065c3288fff00b2113c0e0805703790b364df898d0c960cdc4bc8345028a092c2a890eb0ef21ee438a83250bb605544e18581058226bc2d193c08583136c2d683ef0ac61b943e142b9937e263403083490572270c0aa8eab07150ae64d785a500c219b43de898d0e020d247c180bf058a091c37e866b09ea16044df885b0716403c275819327150ac62d5868d0676252c15893df00a90ac64c682c5069a26fa058c6f1137e3eac4d7408f80b626fa044cffd0f4e3b4c9c687ad0e661ebc3bc85fd068215f4044824f0b4214b405887df076e142c04783790d2908361c8800881e7083437c80f281d30d6c0744261a3460982074c1f301d108461f78210855f06e46af4287a6e21e3c34682871b460abc15c82b0850f1e3c15782b1050e139434682b9941a072c55342878f1e0abc15c82b114820a1c55e42b98d1e1a3456742b18f1e0abc3468aca855f0abc1588653043a2ae2157c2b903960aba15cc2b91b461e3c347858314163a943d787a70e823d649b884df1406281c1f1844309aa21d402c42b985622adc1f2878f0d1e2aec75287a71eb21ebc3a0858309aa0ae4558944512f10ae61588a9d0de2072c50242b185720ac40ea82b905620b044bb86f10593072c02c42c185721e3c14d868f13050ae64be83d3056f00049b842b185621e3c3478aa485632a8414d8a9b0de22804157c1c912e50a8e1be83f9070611d214dc5f9096a41e2143cac107f62abc3b08ab4850b3c3c47442718c2a0004439425189be21a2126c33f1fed09264c083451329047662f88d1023a037a122c5bb110d01b603681f883bb110c3b0415b8bb617544a0415986c604fc8734133897652fa071c80f00b102ae14683d90a461274887408b898a038a02cc059127a02ac3d38ed31d42015449f808b026624a2085c5a52119022e02c893d00aa24fc05587a71d42022c1b094a71255022e02c893d00aa24fc05587a71d423ddc449893880b3016419d892480b3016419b892880b30164496892b0ca2015449f808b0b3a24e4486844f046a24ca045c24b00b224b42c38055127e24ac1a2914107ca24ca02cc055127e022c19b80590ca2012c26d822902aa24ec10e893121d61eec3a98733126644c47d2839f0a56505c6a8408b821624b4045893702b21a4416e41598216176402a893f127605642d2859d06c23b0c49c4159925a015449f89331ffe3b44563408b80aa24fc2fd893b10ce24e42ce808a8217055449b85fb233e24ea045c65100aa24fc2fd893b070a24cc0458930815702ac872892c81571e047fe828680ab0564128861700aa0d6c19e405580aa077421984df015624e43478251127a05644928585009624cc32f87ad0ea624c449d8bf3296e44c2055c1dd0866137c498893304a224f40ac89250b0a015432f87ad08a2192405593730bf2056a055c1dd0866137c498860904a224f40ac89250b0a24cc32f87af0dfa1e9c7ac87870ab652b41f683eb0aa61144269877f111224b43e487cd02160914171869902ae1acc01380ab041209c428d82c30a56331a122c165125208660f9817883bb094449e8159124a161432487c90f9a24bc0ee8939126646b41f4865f0bb2114c22a87af0f4e08649c18f59049a0924a3284d483bb1c1c329821d09d1056619a815882b71a3c49d41599256056c1aa861703ba24b432985b902b20fcc089932b00d107763298113089e24cc128893d21ca1e9c7ac8ffe82b724a4499804b00aa094449e868f127643c43d687a70ea63d647698157198a113c2f081db125e07740ad845712610776497805504a224f4347893b21e21e9c7ac87ad0e6617e43e487cd09be0dfc7ff89310a9a12d436081dc80ab194c14285b705460fbc02a824520750156128828505460fec8c4804b127a24ac49984df1262107c49285850f021ebc3d386fd0e023d643c3855b0aa61e3c1ea836100aa0cfc14d42ab858a4e2c7c142a3a3120a14128893d09be24c4499888912590a5e2fc82ea850b081c1424287926e3af4492428589d24622128c61700961a342d58683067e40f44968933062a24c481487650ed61ccc7c282510e5a24ec19d8925066e21dc494852b04960c942ed8fa484a3162c34691a3126640f449685ab0d021a0c18a893120521dac35084e90ca60cfc49582510226118493a830d06ea4012128c93700961a34499903d125a0c5449890290eca1ccc3a9893b226217ec7d2839f0a564f146a8400980120b3210dc0091731080600487f483eb002434d41f38012372a0f6c0090a7d066e0048ce480830024020418980122f720c1c009230d060600481f482ab002442540b980122122041c009107d01b6004845c80d7002440f40698012206a018c0090061019e004808280a300248e0868f23b20004329867b0cee05e42c680510302113c19a868d0b56060c0d68117066613a41f083f3105a05940d582a307ee0c2c033832d0412085405c806d0c0601ac0aa85a700d2311c4e74183801220fc0bc4181801220fc0d6805f09d1055630191db0eca1d4c39983ad226201a41cf93c50a563e94160815480db274c4f189ef00da255205ccd79096a274c4f189ef00db26e42c086b680cf26fc4e48067135d01ae4a489bb136e) (ReplayFast.packedGroup 6 0x32ca008cc5f001b00340da8ccf001e00340da88d1027e043c0da92712512017c6af805508e24c640fa400d801a463400081be801b003c008800d251203ec938833b066a031490f83ef00ca16640c5826726ae02bc06580c905fa0782065cc3905e2365a057c00f018a487c93892890b3201941f780fb04ce4d5c13e81a305064574008818b001a06cc10480c910b24d3c2f288d51b12087c1e18147015d0326174830708e20aba062c00f00220d8c0064065801e004400681b9199d003619f927104ca05dc91d8c630caa194c14782b3012e003461f915d184e1f2c32c81f6801b03240064011801e30240328176801f0314008800f00cb06e47064011818a003c70681b5231a0002007c0c5175630241168dc91a020bb41748ded1bea019400780cb085a38141b9822701e2051c0248035181252341e78e090022069a065c2a71ef9003e03280c517560ba46fa82ed1bda089c604822d1b923404702800f1c12069c0088df101fa08cc153861b24c5004611380f1028e012401a837304d2523400883c307a237ec7018e0f0566124c0bf4065818a2eac1748df505da37b46808c09045a37240a380491bde039470481a70196107c7028065079211c47004065844e03c401a8065291a1f6c3a681d5014e111a065c1e51b92089c07881470092381406583c30792380c700849320f503966e48def044e340407881470092003c70281e5044e0f3c065c0f30f660a3c7be8df0801f34040788dc9083e003c70184311c1903165d582e90242313c06280eb01962eac5c080f71e3a06e421880e48243313c00080c5037203ac06591230c8903de0d9822c81d7031462781b9000219fc1d740cb975611940628b81034e015c065936101d611fc62781b90cfe13aa075cb2708e204840a4804901ee101436a92bb044e0bb407540c5818a2eac17680eb05d24d84113812d019606d4627412d832604b40849269037e187c00040c597560ba49b082ed01d6089c5c0822d1a0e032c318836f018904860c68d1c81d7063468440cb831a33f2062c10902921b5c3fb400d801a28e2061c1cb006d02ee05d89d6815f0424024819501ee4aba009c3ef0736412c06180af0be611e4a2b853b07e249c406294491dba123400940af873602bc03b9457211e06b2057d04b0a7a0e6c2c993d51d7607f406191cb00ce02bc1008069052a03162c993d524e20fbc15f88eb07e1030e06184db0b260e6c8e5904b08d20e64a2b853b07e204ac4fc90052232044c33b869281870e6c082402f805e032a02ac301034d00fe2328056806f030c01b8991139a00fc062861900aa278447487b90e2a1a7486c833512f901560388361007e00dc0c9865303d201541af93091f222f4404e937100d219dc0bc40558ca60314061897d043a0152062c07106c203141e989e0818b273401b80c5262625f2062c0eb0186273401b825f132100fe4e68991006e030c4a780c513c2048430c803f1382097e99c888904be1ee201fc03f01f225f2090c285204503160388361007e25f412d894f01860d7c7fb83330c32059481187a71eb2048406289c08243273403883610186411c8ed83a7134500fe01f80ef86420cf2038c2b900e2115c077897d132200dc1a3812113c2169406186190bf217fc9f8894f04aa163c09d87bd0e8600fc34986550326273478d89a3035a26cc27680c1217e39d46c0839f108634d420e83c680e304844f080c30572186403889c0857304844f085a5006e264406189cd26621ee478d825f8d3a0b72090c1211382030c077897d00a2268c44489cc824303bc4be80c58c2a0312077c0ef040e00dc4f09313139903be4c880c301de27842d282c7112215f42c1894f02422762077c0c3064200dc0c9803f00aa182c34786531f820c6c135900b07b6069c1848adb186100de4c882cd12fa03bc0258037057213844d983ab13c22734061825f1e621e9c16ec9a31ffa3552166c04b101e00da077c04b006e0ae40778618857300dc025880f059a0d844be82b913c200dc0258991068a0d8c641821c859b0b3430c80370bc6012a166c2b913c225f41a78037009600fc061861f0bf217fc09d8457120a1874205813f0f761ee44a784a90e661a7425884c30c4641340cd852b134607e42b5946a857351f402542b18096075402c410b82161c74a10410389ba11f2061c03f13bd02fe29389a681632434293848f02b209bc1c0930e811f17e430f90f10f5a1d4c3998fa50a56023c882861b25960e7c89889d6811f43c43d687330bf23e94295808f209626b2047c88913ad015602180370c3226442fc8055129e092c84587a71da63de44e64055932217e41a189cd208a0c9c4d187a70185010e05f89c912f2263404789cb0b5601544e3868f0e5a4f7c4e180591ffa1e9c02189be80ab02fc4e48979131a023c4e589bf21e21e9c02a844f02ad01567ac80430162015205fc08f139626344bc80bf06c20ac44d786f100b2072c4e040bf811e29044e5408f817e023c04ac2290d220252047c9c912f2263404789c081ab03541b040bf938e040c05f838b059a0baa05fc2dd12f2040c4df861f0c960f9436f8059017e26bc19d82b912960d842c3824b04de271427b859d1d4e3dda15cc2b905d70cec4a542dd866e040e4e089bf1392263416485ff0bf242cc0b2898d00b625e499a83610b4a))))) (q (q (q (ReplayFast.packedGroup 6 0x26619b80c6809f01045118a11096202643488a1f0dd2284c2d6858b0ca2016400080a1020a313c42a8111009d041604c8691008201640008a23142212c450f86e914260cec1f840a18cca0266508858b0cd20164230846f01322f542e7886f0b5a3a2c2218a12813334e404c8a58808301042c5868d234640f4237805901d629648508052811b023429582968083288450b80a10a56041450d857d0bfa3ff43d68733022628547d291c7143e284c34786330081044e50b8a21020a286c7fe87a71eb21eb4399857d014214ac25884c5143e0aec06585df143a3eac1288a12820b02842958a2109621cb429a8a1f143a180422040a18ca6028407bca1508ae185408940a19442023450f868f0142182c3968a13143617f4020408d942e0a5c8238a112096286c7fe852d0f5a28743a994d3278901062628a150e1a133426580f700820414508858d011904165109045142d03de2628a151442285c66c9045142103d60cd932c81e3049c02f40a584ba08dc0f382bc813f163420c4079817201e44ac91a301ed01e603c88a5013e05544ab409f817201e4452839b020a25248cd89550bfe514c4a9904b0a5617e4961877d0f76252c399845720fd01e605c80a50a0201e41148957124617f48e48f2f1ffa252c4a487a71f023a847bb895280f3255428080b901e22524082933327ae1d6c1c38079128621f407a89570dca251466383450a561aac896809f04c103d685b894480f302e40788949020a0e5c3ad93d70b5a0fbc280858d0caa045c07180550106039403c8cc70a8e148408940f1806e168c4aa85fb014a2b1c3dd87b90ea61ccc34e8ffd12ae1944078821d129503c689883ad1f4a0e7c25f895281c706949eb40a5929a02e42c680f107de4f5c7ad80a5139e038c4eb80f513a608a44ea85fd131e422c9bb87a706c23a847698211252625ea07ac94d01e202e41f78f5b139e16044c783ef1eb6273c096897b066e03d495889d4825b17ec85b834513aa05143bc82c081e3253405c89b101c6275c2d180f113aa08a401b89d3131e17fc96187bb0f721d4c3998715062a26fc25a833702aa25ec4e7824b068a056c06583251f4a27442f3852b0c36420c24140f1929a16144d880e313ae168c4c781f112f6195407892b113a503c68cd8385139e03c44df40e38172468c4ea865701ed02e605c84db01c6275c07bc051067902e607180f7028e04b44ac80b9008e184418d846108d2191c2958b932336279a05cc03713e217e484587af0f4e3d642c286550292083c1b0824716ba26f404781ad0172272a0a4c3e10f0e08744e5414789b6038c4f9812d80a203da087c16f21e23b5c3d38f59097903f602c80370396251207bc4db067903d632a85a50b3a168c1b089d113621634a3140e381ea038c07780f712f6253407c8047137e020c3038f090b464eec4d840f781ee03d407180f901fa466c4918f2f135e2f9c4da40fd829203d207bc10f06c200dc07a80e301de19ac4a1891712ee03f44bf85fd1ffa47243d380431d4213247bb8da501ee2602087c0f501c603bc08789430b0a3cbc4bb80fd12fe17f47fe91c90f4e010c7ac8ea128f23d5c7918f7704f1043e07a80e304b603e40238cab053a4eec4d740f581c603bc07a8585025a0d840878f2f028e260c4dc865504b606b20a3c5851e5e17fc2fc93e5282642cc2ce816521de25dc2998042821f04b41b0897b13a60d5c2ff85f921161eb43d387331d424c9c087412d8b4a04b4a0989d2825b1694a098983025a1754784412d8b4a504c8e4908b138e1e9c4078ea1219a016207ac94d12aa250c2ff85f927ca3ab4791894b02ca203c8e890ef00b2248c6cc836081c703bc26d898513aa038c09680f513de17fc10783e1273a425a07ac4db01de261407a812d89b603bc4c289d501c60d8409689ef028e27247d789bb0293011c04193ba828f136c07780f9130904b62d284db130a275401b8655024208744e441218bfe0c7c3ab8451045e41bc25a83ed090a051c084875f02ea449436d40e389b603bc4c2803713aa04844f785ff025a0d8407185a50692272456384b503be1efa096c4db024227bc19f80ef130a19544ea825b035a26ec19981650475038e1b0835301c5048626d80ef130a136c07a83610692266207ac58d0caa136c4ea821113760e1407a40ef89b603ba087cf7713a1031636980c481fb14dc00940238b1a008a07dc6f100b103de27086ac80c7185c03140d18b460e9418240a1814211fc20f84e91e0603447d78a4c81a3028423f841f09d23c0c6b094611e661ec406880f706d241ec2888ffd148d0346a308f330f621d9c3a18d610f3e28a47fe919b148d028623f841f09d23c0c51d90390f7a1ee43a1869d01a203dc3cf80a11449034651c836920f614447fe8a34814311fc20f84e91e06466c06880a11499034607d8a3b01a2291a07dcd611eee50cc51a40f7949628dc6b08a4881e718447e081a7116103c62fe84c080430fec01040eb8ca60a9202ec66b00b903962e28292818f031c4fa40cb8bf63cf2064c20700bd03160ca8198815f115c2054065899613340334055a11e0a82008c6530709003e2ff834f02d643d2006c00d18122e945c082d5032e1954328889f1f2a0ba41b6400d801e00340bb8653002213ac6674011801e00340bb8c090caa00444648001098a) (ReplayFast.packedGroup 6 0x1de43dc89a90e2a0c942ed903d017205544f18581024226e41f494ae82430cec32893d70b5a0fbc16840f3806a03be348833b0ca22db429d80f2800b114401b8035066e00144c1869110ce3fdc4c089870c0a0c7c3ab8322800b01e419d8337128600141b082c5006a00dc23f861f096a03bc4c3868d1cde02040124005866e00dc00289830242468c0778986824300dc19b800513060cec0778987050e02e44ba40ef863e048479985530f0d00162d78337006a11fc34888671fee26044c380050b3a25dc8378e7507c20f94275897501b619d47b3407980f200dc01a80ef20522624062899b063e1d5c3038097067625143268651064204bc3488671132e1ef4898839f017205543ad89930322262c2a88581009e4f02097d029207a2622077c0371e660c7c4cd80c58d1a506a04bc33b128a092c03cc33712e500d604b8035006e065c18f8f332052262481e86070d22265c25a81de806b04b404b8037032e0c7c799902906760d6401a8049048e05d2024c079128d00d601a8229012e065c01b831f1e6640a430386710f7a1bf409681930f721c543dd87330e021d5c19d8049018a0c949d6803912aa0d8c1b085a50fae0aaa062c229006e40a4325833b130625d4898839f0eb625dc1f485a302aa1e1427a897e809300dc0cb8097063e3ccc814833b0092250c4ba858102aa25fa024c097006e065c18f8f33006a08a481486070ce21ef437e812d03261ee438a87bb0e661d5c335833b064a00e40b5895502aa16044f14039896a05fa01ac0970c0e00dc33887bd0dfa065c228831f0eae00e4799833b09a2156c2a68035018900e60268049090d00d601c803504e61f42062c037012e03140778197045e05c418f8f3308a213441f683eb0ab6075c09681930c0e19c43dc871520521d5c335832505c61a5c368812f1ed612c425a8fc102b340f40ac40ef818a065c01b8097063e3ccc22884d10aa60f84a30902908fe0cec328833712ea25dc090859713063d9c81d85ad10ce090413b885f05c1031604b8037032e0c7c79990290c0e08bca30845101de1d5c7b5828b09060f0c01b81d9089203143a440ef8cd600dc19d84b5066e1a440b580ef1305065e4c7812d131e0cec04b80370c0e19c43de819713a612d40cc83610f761ccc3a986fd03260d644bd817f227906661b180c2832f263c0cb83630259065e19d898f04521a444a6865106c21c9418686110346191204bc09713ae0d9c0614097806e11fc19d81970332266c4ac809706c20b1404a89f1096a06bc27384eb036e06e40c981b3038e07446b181bb1ba107462d6858b1a2a133c0af8908838f266c19d895906c20b143328024836713ac0c981b9036e139c04081b30cca37940dd8d7a8367107c01b833b0ca2047c0728b6f1982449c35d80c51bc506be01b899b067625641b082c5035e020474986651abd020619d8080835f00943328e48834b3f040d1c4610529025e0cb819906c60d5c04b419983460d6c1b380c6832f114419d84d30ed63e140cb819912b242744c3419988a2134c3b58f850332068e1b3812c83330cec4b9909d1289065e1ad835929b106561b88024832306142768dfd031b04b4063406d84ae094c036417f83ae07642f385db090a120c313809106e600e401a826d0fa102462ed82e51f4a189c09780910da905d61b18360814f294c56880a71a6505be4de89ed074a272a0b5caad02b3102458e409982de02620a6c7150d3a33142ed865c824f185c7ec93dd0ca6055c18d8fc104d6049c23282b505dd052626293a8828f09bc0ac84e6828313dc2ce885a827b186c25a85ff04de16cc1b085a5158e0c143dd839f20d104ee0e481d51445033644989948187030c4c7402984c60334161859b0b9d009e058890d091e085c0148026825b026c061c0c30561049e30882f307b61e5c02b41138136008c0e48ae4820b18246f0406f8cba197c2ec85db0a9e01bc19540f79f1a0ee2075c22d05dd033e0b0863f2535028675392c28137071c15840999dae4f642a7809a811b16f42e18116806302e426e402f806200bc97c40858d1e215a038c4e7019e3fda029c3170632019a027c5a50b3a0d84058899480970ac401140418046010432881408083008c30c80c901fe2b9457b8af50bf2010456a91c91e62413456f8ad90f4e51e47508a770ada04ea020caa115ee2bd40208a7706c6012c75d805f05ce3c42025caf5154217e4577857d04422642020c5f9069e093c43680708047013c0208a170096014c50a8faf142602340c8870d143a008c2ce8084811b014c50a8a17009e012c348829d1441014e50b804f009602343488a2119561a8c0298a12811b012c03dc45720360744386807a8097013c50f866b0082285c0468a1527ca288402584eb071e40fc3328e8c811b013c50f85ff142e0c5451085f9216603e406340539f023ddc50e404f9446194c020804f1442162c34691a3207a03ac02c805321422964234808d10ee01ec0d7408d809e288434680590082162c81e80eb00a642843c98271071d013e32980f70096285c23f804f142205340468a1e809f285c8238a1f208a1cb42fe8a1a8083012c0278a21142e01045118059053a32ac3518a1514263ddc2628457143a000409e404f942e01045118651009e136c1148a1f00b2000404c8e0d0476061419881ad1425)) (q (ReplayFast.packedGroup 6 0x6e17680098636184417780270c8e0024002853922ca150c09580f7030600ec26e4009800a0c6c30880270c8e15142a180851f82171c177812b030600242ba8577282a2da4059944909ba139c667400986361844013864705de04ac0c180e702523f042de85450a8602142e383350c3e163c1328295047e11642348009282a045c5b480b3015a0a8c034841f07ea2a040f184eb0326017c5ab8cc1005215fc00d80ed1b4100a644280291bb21c3c6e740298342183470483cf1c09009e18d82ef02be009c265819a804f0c6c1778611034e15ac694870c801b201400640239d763d540be81fd03110076002833c802b061c9a4400785a6001426e8335006219541c284eb002a008c003801f003a072456f40078caa0e1419a8006803f072456c401d800a00745758aed14aa181c2d18f08803b3ebc56e4015800a0cd404d8030800f16342258328800b001400e80070052001418a8558800f001c30f80290326010400a8027003e001433280351189009e0028029003e0cec3288c4f11a249c40de81c1007e357a00ac0070c3e00a40c98041000a009c00f858b067619440b2802d023e0cdc06c801510aa0bb408882250b5a16f48b080a71e2e357c11d839d1c462b9a00ac0d900560cec3289271265e024c9bd8bbb002a04640ce9193015100b6003861f0052064c020801f000a0cec3328039005a34e201cc665003e00d623788c0805b136c997402990a20cec002809b0046072452b8113003e162c328811d09b6199419b8ad500522a82013c315066e009c0168193000e001419d81cf03a6075452d88a915da2aa4571816d02961e8c12584510c0612d43b587510f363e14242913101220caa016c13b0009009e0028af7062a017c04d401f800e187c0008004800f001c04a801f000a18640ea8b00803f001400ec0950729001e04a8619000e00140e48023003a0cdc552401d95d20014328816d1186042c57d80b114f1001e003861880331e3c093400783aa00160028315066e010a002c007003200143488996800b001400e80071336263c3268097067625140aa801f1326262c27a858107d2168c0504005800e00744cd898f000a0cfc04b833b128a11fc32889891236161c1f2876720de05042d28995004e0d8200fc01d000e266c4c78005006e11fc19d865102aa02e40d6899316f20cdc3ad85fb00ba04f47b9401d8d1a0066003898f000a0cfc01b80191f0e2654304824d132e12d46f0898b0b6e4bf200cc007000a0cfc19b899b00ba194402283610162013c4b98607131e114401b847f20de035c1f287bb0f7e1d4c0ef8323096a0562003c019000e06540024019806e0b24348868d003a001c00289f106920d142c58361130600642018f130a5602d200ec58b0d1a001401b84b50c3e001c19f847f0ca2007429585bd066e0114646836100b202940138665003e036c3758c7d268a3dcc94e86ab005a1454176837a803f11fc00f89d713da26f40b784510b3e3bea00fc005068a09244bd80d112ed007619b8005000e01141b085af0b99001e0028007003e162c34885c7006a00664f8801d003100d6002801f000e171c328833b01ca17042c5833f006e12d43328337008a0d84293803512b2275c4c389ed049600e44d6858720521d9c3b286fd0e66144c06589e680734f5c20d9173137a0f841d88755075900d6002801f000e171c02283610a4e194419d80e50b160d14124897b1eee03443dc89771e524db48148974803f1a34003c00508fe0cec00385af0b5216b42d592f706c2139c1dd834902de3a0a003c58b000e172200ec9d313e211441a483610a4e07bc87789e907c205943b18f76800f001419f800706c24bf419b8044800f001c1208005067e11fc19b801d25fa0cfc01b8651191a01640138547240a0f741ec88c109ce036ca248579225e4c2c109821a803b19440038337000a0b6c2c5833f08fe07b429e801d05ea323402c8053026e0c0c153829f0426045c1f081c309ce06040928163096202ec3c387650ea63dac5a5836f1b3d007697f8004800f001419f80ee800b00dc01a8039000a12c41654005800a263c00e847f006a00e473a84e70b5a162c7378007004a172c0678086800f00e401a8037000a263c00e89d71cde0cec23f8e7509ce16b430386710f7e1a7c3de8701129a19440eb804906c202042d282990452219c00f89d109e6346c105846d000e399a024c2d905b6019400e847f006e00144c789d7006a00e473a84eb03260cec4a6804913a500e6002801d13ae00dc4c7833b129a1a444e980c3066e064c01c897a809300e419b897a807312d430386710f721c543dd87330ea61ef437e824b02fe0c9200ec0350189001603c8037006a11fc19d858b01e6048425a80050cd239d473781cb08de0afc02c8da7207a075c09180bd0d86346c7e2941b09ce440420f8ddf252206d46b840058cca0484002868d006e03cc03c8451006a11fc19d86511ce2139c27585ad032604bc15f805527ae05ac2e3808101b600e48148235003a1d9c7348d1912b230cc37e84010496144a01cc60308a2193402489ad017e0c7c33881450b3a1d5c3dd86fd02b61ccc01c937282d70cec2c585cd1a2a4a6c0678b2f02560bbc28784a0825f368401b412181e6001403c84510c9a00d423f833b12aa092c06282f513e215440a28671046a) (ReplayFast.packedGroup 6 0x4a8418140438c2246347e0807d07b500fe0009406805702a461440258c22015200cc68f0031006e021801b001e263c4cd829d0075006e007803b003600444c780c724023ccc3d8806e80374f7400b800f006e1a3c4cb8603096a1bc44c5898f052e0414489852b296a265200bc03b001f009400782070085003e00e800f007e00d4012801300a6005c295804d006e12d40278039278a0e7c3018912802f003c0098053006e016400d85fb09ea00fc01a8603096a00ac02e80110c9e188c3cd87991e521d2c02683e908a244c48ed8f6b298e17a41d0817102e60b8c00b88e525590166007801300a600fc01a801d096a013c01c85352161013e3018519003642c429587b7122a1dfc2ec87a0807f009407d800f03260192012c037001e004c02980290bfe00441a2805d00aa0074012828f280a1ef43dd87010e6600fc23f861d009e14ac0c7856b1912337c1b581b7032606c45fb838d1826042409581d703b2016400d909f07ba03d202cc5fb1b2a188c18784b90711013e30e80290b4a42c400d858f06ee00e42968ce3043900fe009800f00a600a42ff8025280a1eec39987bd0e02169402a801d00220d14021858f007e14ac858801b0a5a00e430d8376807f17fc7d285db227900961b0800f0026015400e801100520d14029809505ae14ac012803f008618740c78c8906c6019201fc4b521d61eec39983730c51003e01b8013007e003c0278010801f00fc02a800f06c22f4400e403f8ca600740ab803f06c216e41b2932b0b1e0b5c0528068807f0a3c0e5803f00b1003e008801d04ca003c02d881713ce02244f680670142010a02dc2c700b615f44e7400f801e026a027c9f100b6274a01fc36706c23fdc2d58011025a4f340218341029a1e6c3a8819302ae1bc4227803f009e26e4a3081db19c1013e0eb85f9096a180c878913106ba3dac25b81d90fca024201fc1d713a61fbc2fc84b50c06152c241848503b20242009c01d00260044027803b0d1e00a41a28087063601349898059277a082401f852b0a721e7401c404f80261a3c0088205010e13140468059020e02644e78133221900fe0a480868027007403d8008802300dc009898700221bc404940118026261c01f804f130602d400885fd015902d601f857d015b1cb44bf401192ee004c4c3804f130600fc4bd91c70022010a027c97712f6013c049c12d12e5013e0098987007e024c5518042802700fc05689830bfe004c4bb80b9038a25d2009c0ad130600fc00989751d4a1e9c75080ad009e260a056c03f016a25d40568977017625ec3d38f1b07ca3d647bb878713023e0402140ad807e02d44ba8583015a168c33687bd0f721d0434e945111460e1c288897e817700fc05a90e512e902d601f919b12fe15f40568013017102b601f86070c0a010c4c08f8112ee3cbc4bd401392f600fc009897f0bfa3ff48e487a700863a847bb89811f020ecc4c180ad000a1d6a009d453233602d400940b9807e25dc2d1866d0f721a744bd8ffd1e56422c4bf8943233602d64c180ad815a1ee434e803f1d7a3ff44bf40ada58625dc027c03f0bf225ec8e48ac702f6010a010c9c7004202e43788b2102ae113c59991bd01590086518804f00422a1405a8abb1d720adc5a240b580422a1405e80b501761ee2010ca3100420e2c05687a71da61ce455d8ea1219a01445a24021809e28c459981690446008205ec6170002430205dc69d1e52013c3208b32816b28c45a28f77219a02d459f40b9809e2d1405c8abb015a1e9c7ac94a9166502e602780b90f721a743c0833514c102e632a8b451eee2cfc05c80b1150902e6a538ae0816b224c54240ad809e1e047fe90e514c22cf475e838a81533ca434e8640814f161c0cf40a1814227c48e1898713ae08740148055003a043c66f809b00b213840a389e701aa26f2050c4c51ab5026e050809b139502864f880290bf23af485889ad0a563a943d687331f4a00da04dc0551d7a218c10e4097851a015204ad1e10039024e2288fab0eca1d4c14b9131075a147a047c53b28fd0236307813f0bc64ea418d8f1d10d613842a1938f108d021e004805480cf00a404789f080630f7c0b08066800b00140184085800a3e52040c005187101e60028bd680cb0014803405d800a203202ac0050d25014e00289ee809f00145a1404d800a2752024c00512ad011600289c8807f00144c2403b800a266201cc00513d500d600289ba805b00144d5402b800a2042014c00513e5009e0028aca803700144f2400b800a1372004c02700fe002418d801b04fe0a2413d81fb040a18442668fad0c8e021429c802916e2002a014c005063618440148646804f0014004831b003609fc144827b03f6081430880271f82191c04285390a86060c073800b00530a54046845b00d64a04081400b800a0c6c2f98b671f5211e426e8f7307f600a45e68bbd17722f145e483cf04561f9c3a4800a8053187c0148caf18ce313464f8151045601341e292308053187c7dd8ca318d62df4167804d0786053c35a83128017113422481530015009e00481ff00ca009c31c870d2042069400c8d6c804f00240ff806501ce0c6c00d827f051209ec0fd86110c3e163c321868f004e0a540a1845908b611845c581812516139c7248e5f1b7a39ec74a8e810456053c18983cd009a3bda013c56b0b99))) (q (q (ReplayFast.packedGroup 5 0x44007801b066a01844c68021129617e481187a71d4250144df8361021a42ca008c00f0022263402e8037001e26fc01580a906921ee41b08f771fe22712008c05b0022004c031c05d0c0e003c00d829d129a3c242d2859d0559016e007801b04aa017432a801100260a040d6933b07c20d842d28f1f20de1ee44d0869d21c9004e02e829d1361004602e8d6120721ee434e90e51ffa26848cd89ce801f016c4c780f900ba004400788af0095003e02e866b002604fc0c9800f132e17e42ff847f21120154229845500b2087466a8ccb17ee0e34005807308e60fec3688c9b0de601d202ec06700ba081c00d405d80ba019c0358995131e00dc028898900e2263448d86b91e66262c3d886f11d4a0cd407e8997014e1a3c0314071840e019a035d1c300ce0144005805d1312185c329891b1e661ec47528997063a1a3c7fb8f0306d20f6c025833500e210c403c829080cf266c02ec12d006e003c407833500ce0144378831d02ae02dc02e83a280cf003c19a8359101e00dc32a89cb12b2019c2c287810c22463490987af0f4e275c00286fd1eb240a435b8787135a26f42ad858d00fa038c055875a80bb113c3d38f5900ba0e2c4d086b7133901767ff89bf13620a6c4e9405b81f2003a02bc04b219a19c47bb836106960332019c239111a1742012c001030a001a00ac0551ce9001e00f801500ba001c116804b004a2a3c179808119ed009600f800700ba08b40bb8cf6803f005402e821d0035005602e8007002a007c02b8218803f017400f8177000e08b467b8007002a007c0198037004a2302019c15d092e011c74f82bf21de23e200ac5ef000e017400f8177045a115c12c801521de01dc06e8cf7013a00dc6af800b08ce00cc002401f809633cc003804b151e017402b800b00962a3c00382ff21de017402d822d08ae020c22c825900fe01ac67b808d0826059c21c812d0392007c0608a7680d70cd4002405d8caa0634606400d80160032003c00700ba012c04888b9012e021c32981770b56163409a801d012601ac0fd8b94812710641068116810f012c45c809106d6024c1598274800f012c04a809726c6024c32a88b902ee02442c68007010e038420d82a9006e10f46a686391abd025e0058bf4812b115c3b480930c2a05e2049c0551881007e00f898a81232dcc0df804a811b062c6ac40898002012c2f585f3153213b426284ab08622e3a012c6170049021e32a81ad035218ec0418097198d01f66638ec126d901ee262808c80df064c07840658caa03aa02ec45b223d00c6121803080b7064c06f405988ae11fc09f81f917ee33541eb846f17b5013e08a811915fa) (ReplayFast.packedGroup 4 0x2e005940127c5007e2c688c51a724b948e98033119d003e02a800e80370d6419a86550c22011c45881a708d2357a00bc35900020c6c8e68047035607ca008c01d002201ec0044011802a000402a8011001e005402a80010036007c00b80551a0a000418c84cf19be087200fc01b002a015400e827f010a0b7c17793e3006211b42b2809f0015006e0008011002a01544604017810234e200ac01906ce00fa009c5750ad62e3c21d40118022032401240118c32004401380250326017c02a861d027e115c0e68012802300440128acd0326017c02a861d027e115c08d801380b212a2008c0110326017c02a801d0082187410e813f08ae2fdc037800117b602bc25482e90986066c9f740118c32012c05188c9157e0d4475a400f8e222302002c037000a012c00781cb007500160078017001e0134007803b002600a400d8361069216940088049006e529c3de870105320824002880f06b2484c0228055002a357427386210059006e00780130052195499a8165101e02c402290710071004e007803b025a081c00d8051001e00b4022804d006e0c74378805303ba00d2008c00f066a005a007c01100ba19ac00784eb003e059401b804b003604b4a65898d0ee2181c02b401180ba004c008866b00aa003c00d8335000a018c6b6401380ba)) (q (ReplayFast.packedGroup 3 0x61400380190b8e14e42a1854509da000c5ba81ad0112004c09c8b690306505406991350461000e0058335030a001c262801909da4ea42a1800306d600340448384801b0bec09c82450305000e18d800b0e9e484c0018139001a231c0598100801f15dc036400b802219541ac8f55001624340348083042a4c7417393be801700441ac8f55066a195400d85890016184418d9213040600f429d813103d600ba005c01b00220d6400b801501fe3d54407833500aa003c005839906523aec82583bb05ce08f40fe8023118a013c0c4401b802a004407f8017003601541ac8335001e002c00f81f31a724b940198d251181) (q (ReplayFast.packedGroup 2 0x195418d800f00f2463402188b10116023a007c655000e0e1407484ea801b000c005801d05da0ba432a8065172e00348e6832f000e0e14275400d80060ba400e800b05da01945cb804b0002015400380791b7d002600580550b5600045f7400380060cd4005802480070024262800b00960cd40078fc12752) (ReplayFast.packedGroup 0 0x2800d0016000c025800f0002001c00480790e7a49c469c400f803a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30152 : (runProg 6 (evenMask 217) (s30152,get4 s30152 0) p30152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h46 h47 h64 h78 h90 h91 h94 h96 h104 h106 h109 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s30152 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4027 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z903,(R Z4966 u96 96),Z903,Z903⟩,⟨Z1940,Z6266,Z1940,Z1940⟩,⟨(R u57 Z3001 57),(R Z7373 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4396 u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1114,Z5266,Z1114,Z1114⟩,⟨Z2198,(R Z6586 u46 46),Z2198,Z2198⟩,⟨Z3258,(R (R Z7827 u46 46) u47 47),Z3258,Z3258⟩⟩,⟨⟨(R (R Z384 u80 80) u104 104),(R Z4662 u112 112),(R (R Z384 u80 80) u104 104),(R (R Z384 u80 80) u104 104)⟩,⟨(R u91 Z1387 91),(R Z5651 u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2560,(R Z6775 u46 46),Z2560,Z2560⟩,Z3540⟩,⟨⟨(R Z646 u78 78),(R Z4821 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1700 65),(R Z6016 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2760 53),(R (R Z7035 u47 47) u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4056,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R Z4989 u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1984,(R Z6378 u104 104),Z1984,Z1984⟩,⟨Z3072,(R Z7542 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z219 65),(R Z4458 u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1157,(R (R Z5514 u96 96) u112 112),Z1157,Z1157⟩,⟨Z2233,Z6634,Z2233,Z2233⟩,Z3339⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z4727,(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨Z1447,Z5722,Z1447,Z1447⟩,⟨Z2647,Z6864,Z2647,Z2647⟩,Z3610⟩,⟨⟨Z716,(R (R Z4841 u78 78) u109 109),Z716,Z716⟩,⟨Z1776,Z6082,Z1776,Z1776⟩,⟨(R u53 Z2819 53),(R Z7139 u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4118,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5039 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2029,Z6442,Z2029,Z2029⟩,⟨(R Z3099 u122 122),(R (R Z7674 u46 46) u104 104),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z301,Z4510,Z301,Z301⟩,⟨Z1181,(R Z5564 u109 109),Z1181,Z1181⟩,⟨(R Z2268 u42 42),(R Z6676 u46 46),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3390⟩,⟨⟨Z541,(R Z4751 u78 78),Z541,Z541⟩,⟨Z1555,Z5809,Z1555,Z1555⟩,⟨Z2707,(R Z6898 u47 47),Z2707,Z2707⟩,Z3675⟩,⟨⟨(R Z755 u80 80),(R (R Z4869 u78 78) u112 112),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u4 Z1822 4),Z6138,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2894 120),(R (R Z7169 u46 46) u64 64),(R u120 Z2894 120),(R u120 Z2894 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4206,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),Z5162,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u106 Z2163 106),Z6502,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7729 u46 46) u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z330,Z4612,Z330,Z330⟩,⟨(R Z1229 u96 96),(R Z5622 u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2445,(R Z6710 u64 64),Z2445,Z2445⟩,Z3469⟩,⟨⟨(R u68 Z592 68),(R Z4773 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1595,(R Z5852 u112 112),Z1595,Z1595⟩,⟨(R u117 Z2738 117),(R Z6976 u104 104),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3733⟩,⟨⟨(R u16 Z784 16),(R (R Z4888 u78 78) u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1871,Z6178,Z1871,Z1871⟩,⟨(R u57 Z2922 57),(R Z7274 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4000 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4038 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R Z4972 u112 112),Z917,Z917⟩,⟨Z1955,(R Z6280 u46 46),Z1955,Z1955⟩,⟨(R u57 Z3013 57),(R Z7388 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4422 u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u94 Z1119 94),(R (R Z5285 u109 109) u112 112),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2216,(R Z6600 u64 64),Z2216,Z2216⟩,⟨Z3263,(R (R (R Z7839 u46 46) u64 64) u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u1 Z398 1),(R Z4670 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z5673 u112 112),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2581,(R Z6802 u46 46),Z2581,Z2581⟩,Z3581⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4826 u78 78) u96 96),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1718,(R Z6028 u64 64),Z1718,Z1718⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7049 u46 46),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4076,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),Z5001,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2003 u47 47),Z6394,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z3077 u64 64),(R Z7577 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z249,(R Z4465 u96 96),Z249,Z249⟩,⟨Z1163,(R Z5520 u96 96),Z1163,Z1163⟩,⟨Z2238,(R Z6644 u47 47),Z2238,Z2238⟩,Z3353⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z4737 u78 78),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R Z1471 u30 30),(R Z5736 u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2665,(R (R Z6870 u46 46) u104 104),Z2665,Z2665⟩,Z3620⟩,⟨⟨Z743,(R Z4846 u78 78),Z743,Z743⟩,⟨Z1788,(R Z6092 u47 47),Z1788,Z1788⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7151 u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4138 u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1030 53),Z5049,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z2053 u56 56),Z6462,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7682 u46 46) u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z306,Z4530,Z306,Z306⟩,⟨Z1196,(R Z5569 u112 112),Z1196,Z1196⟩,⟨Z2278,(R Z6686 u64 64),Z2278,Z2278⟩,Z3417⟩,⟨⟨(R u4 Z554 4),(R Z4757 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1562,(R (R Z5818 u109 109) u112 112),Z1562,Z1562⟩,⟨(R u53 Z2721 53),Z6908,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3691⟩,⟨⟨(R u16 Z762 16),(R Z4874 u78 78),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨(R u4 Z1831 4),(R Z6148 u104 104),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 (R Z2906 u104 104) 120),(R Z7184 u46 46),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩,(R Z3973 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4226 u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1088,(R Z5176 u112 112),Z1088,Z1088⟩,⟨(R u106 Z2169 106),Z6514,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3205 u122 122),(R (R Z7783 u46 46) u104 104),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4622 u109 109) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5629 u96 96) u109 109),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6726,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3475⟩,⟨⟨Z603,(R Z4778 u78 78),Z603,Z603⟩,⟨Z1599,Z5962,Z1599,Z1599⟩,⟨(R u117 Z2742 117),(R Z6988 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3739⟩,⟨⟨(R u1 Z819 1),(R Z4895 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u53 Z1885 53),Z6206,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2929 57),(R (R Z7289 u46 46) u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4008 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4043 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z948 91),(R Z4979 u96 96),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1969,(R Z6290 u64 64),Z1969,Z1969⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7394 u46 46) u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4434 u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1134,(R Z5296 u112 112),Z1134,Z1134⟩,⟨Z2222,(R Z6614 u46 46),Z2222,Z2222⟩,⟨(R u120 Z3301 120),(R (R Z7845 u46 46) u64 64),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4686,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1415 u26 26) u27 27),(R Z5687 u112 112),(R (R Z1415 u26 26) u27 27),(R (R Z1415 u26 26) u27 27)⟩,⟨(R Z2607 u122 122),(R Z6835 u46 46),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3586⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4831 u78 78) u96 96) u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u106 Z1743 106),Z6038,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2784 117),(R Z7067 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4092 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),Z5026,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2021,Z6406,Z2021,Z2021⟩,⟨Z3085,(R Z7640 u47 47),Z3085,Z3085⟩⟩,⟨⟨Z264,Z4478,Z264,Z264⟩,⟨Z1167,Z5533,Z1167,Z1167⟩,⟨Z2242,(R (R Z6658 u46 46) u104 104),Z2242,Z2242⟩,Z3373⟩,⟨⟨Z515,(R Z4742 u78 78),Z515,Z515⟩,⟨(R u94 Z1481 94),(R (R Z5789 u109 109) u112 112),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2681,(R Z6877 u64 64),Z2681,Z2681⟩,Z3637⟩,⟨⟨Z747,(R (R Z4851 u78 78) u109 109),Z747,Z747⟩,⟨Z1803,Z6102,Z1803,Z1803⟩,⟨(R u117 Z2843 117),(R Z7157 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4158 u109 109),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5108 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2095 57),Z6476,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7687 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z316,Z4550,Z316,Z316⟩,⟨(R Z1208 u56 56),(R Z5587 u96 96),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6694 u46 46),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3424⟩,⟨⟨(R u4 Z561 4),(R Z4762 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1569,(R Z5840 u112 112),Z1569,Z1569⟩,⟨(R u53 Z2726 53),(R Z6916 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3718⟩,⟨⟨(R u16 Z772 16),(R (R Z4878 u78 78) u109 109),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨(R u4 Z1837 4),(R Z6156 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 (R Z2910 u104 104) 120),Z7233,(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩,(R Z3977 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4242,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1100 u30 30),(R Z5228 u112 112),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u106 Z2177 106),(R Z6522 u47 47),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7791 u46 46) u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4630 u109 109),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u91 Z1372 91),(R (R Z5633 u96 96) u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u16 Z2472 16),Z6734,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3495⟩,⟨⟨Z618,(R Z4783 u78 78),Z618,Z618⟩,⟨(R u16 Z1614 16),Z5982,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u117 Z2747 117),(R Z7008 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3762⟩,⟨⟨Z864,(R Z4902 u78 78),Z864,Z864⟩,⟨(R u117 Z1903 117),(R Z6222 u47 47),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2939 121),(R Z7339 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4018 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4048 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z966,(R (R Z4984 u96 96) u112 112),Z966,Z966⟩,⟨(R Z1973 u104 104),Z6358,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z3039 121),(R Z7508 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4443 u96 96) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1151,Z5310,Z1151,Z1151⟩,⟨Z2226,(R Z6626 u64 64),Z2226,Z2226⟩,Z3321⟩,⟨⟨(R u65 Z431 65),Z4702,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 (R u90 Z1423 90) 91),(R Z5692 u112 112),(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨Z2634,(R Z6852 u46 46),Z2634,Z2634⟩,Z3594⟩,⟨⟨(R u16 Z708 16),(R (R Z4836 u78 78) u96 96),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1750,Z6054,Z1750,Z1750⟩,⟨(R u117 Z2789 117),(R Z7114 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4102,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5034 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2025 u104 104),(R Z6426 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3095,(R Z7659 u64 64),Z3095,Z3095⟩⟩,⟨⟨Z277,Z4490,Z277,Z277⟩,⟨Z1177,(R Z5552 u112 112),Z1177,Z1177⟩,⟨Z2259,(R Z6666 u104 104),Z2259,Z2259⟩,Z3384⟩,⟨⟨(R u91 Z529 91),(R Z4746 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u94 Z1535 94),(R Z5800 u112 112),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u120 Z2697 120),(R (R Z6882 u47 47) u64 64),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3645⟩,⟨⟨Z751,(R Z4856 u78 78),Z751,Z751⟩,⟨Z1815,Z6124,Z1815,Z1815⟩,⟨(R u117 Z2847 117),(R Z7163 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4178,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1062 117),(R Z5121 u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6489 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7719 u46 46) u104 104),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z323,Z4598,Z323,Z323⟩,⟨(R u120 Z1215 120),(R (R Z5601 u96 96) u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2321 u47 47),(R Z6704 u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3441⟩,⟨⟨(R u68 Z574 68),(R Z4767 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1591 91),(R Z5845 u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u53 Z2732 53),(R Z6929 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3725⟩,⟨⟨(R u16 Z778 16),(R (R Z4883 u78 78) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u68 Z1854 68),(R Z6166 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2917 57),(R Z7244 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4374,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1105,(R Z5244 u96 96),Z1105,Z1105⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6532 u64 64),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3245,Z7801,Z3245,Z3245⟩⟩,⟨⟨(R u4 Z353 4),(R Z4649 u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1377 91),(R Z5642 u96 96),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6747 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3505⟩,⟨⟨Z622,(R Z4817 u78 78),Z622,Z622⟩,⟨(R u1 Z1666 1),(R Z6006 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2751 117),(R Z7027 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3780⟩,⟨⟨(R Z890 u26 26),Z4920,(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R Z1919 u109 109),Z6242,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2947 57),Z7365,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4023 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4028 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z905 90),Z4968,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1945 u46 46),(R Z6270 u104 104),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z3002 57),(R Z7379 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z174 68),Z4398,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u94 Z1116 94),(R Z5278 u112 112),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R Z2210 u47 47),(R Z6592 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3259,(R (R Z7831 u47 47) u64 64),Z3259,Z3259⟩⟩,⟨⟨Z387,(R Z4664 u112 112),Z387,Z387⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z5652 u96 96),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2576,(R Z6776 u47 47),Z2576,Z2576⟩,Z3545⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4823 u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u65 Z1703 65),(R Z6018 u47 47),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2761 53),(R Z7036 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4068,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z980 4),(R Z4990 u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1990,Z6382,Z1990,Z1990⟩,⟨(R Z3073 u64 64),(R (R Z7561 u46 46) u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z225,(R Z4459 u96 96),Z225,Z225⟩,⟨Z1158,(R Z5516 u96 96),Z1158,Z1158⟩,⟨Z2235,Z6636,Z2235,Z2235⟩,Z3341⟩,⟨⟨(R (R Z466 u26 26) u42 42),Z4730,(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨Z1464,(R (R Z5725 u109 109) u112 112),Z1464,Z1464⟩,⟨Z2649,(R Z6865 u46 46),Z2649,Z2649⟩,Z3613⟩,⟨⟨Z717,(R (R Z4842 u78 78) u112 112),Z717,Z717⟩,⟨Z1779,(R Z6086 u46 46),Z1779,Z1779⟩,⟨(R u53 Z2820 53),Z7140,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4120,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5040 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2032,(R Z6446 u64 64),Z2032,Z2032⟩,⟨(R Z3100 u122 122),(R (R Z7677 u64 64) u104 104),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z302,Z4518,Z302,Z302⟩,⟨Z1182,(R Z5565 u109 109),Z1182,Z1182⟩,⟨(R u106 Z2270 106),(R Z6678 u47 47),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3412⟩,⟨⟨Z546,(R Z4754 u78 78),Z546,Z546⟩,⟨Z1556,Z5814,Z1556,Z1556⟩,⟨(R u120 Z2709 120),(R Z6900 u64 64),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3684⟩,⟨⟨(R Z756 u80 80),(R Z4870 u78 78),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u4 Z1825 4),Z6142,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2896 120),(R (R Z7171 u47 47) u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩,Z3907⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4210,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1070,(R (R Z5165 u109 109) u112 112),Z1070,Z1070⟩,⟨(R u106 Z2164 106),Z6506,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u94 Z3199 94),(R (R Z7731 u47 47) u64 64),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨Z332,Z4614,Z332,Z332⟩,⟨(R u57 Z1253 57),(R Z5624 u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2446,(R Z6712 u64 64),Z2446,Z2446⟩,Z3470⟩,⟨⟨(R Z595 u80 80),(R Z4775 u78 78),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u91 Z1596 91),Z5866,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u117 Z2739 117),Z6977,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3735⟩,⟨⟨Z811,(R Z4891 u78 78),Z811,Z811⟩,⟨(R u53 Z1874 53),Z6182,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2926 57),(R Z7283 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4004 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4040 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z924,Z4976,Z924,Z924⟩,⟨Z1957,(R Z6282 u47 47),Z1957,Z1957⟩,⟨(R u121 Z3026 121),(R Z7391 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4424 u96 96),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u94 Z1122 94),(R Z5292 u112 112),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2219,Z6602,Z2219,Z2219⟩,⟨Z3291,(R (R (R Z7841 u47 47) u64 64) u104 104),Z3291,Z3291⟩⟩,⟨⟨(R u1 Z404 1),(R Z4672 u112 112),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 (R Z1393 u89 89) 91),Z5677,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2582,(R Z6823 u104 104),Z2582,Z2582⟩,Z3582⟩,⟨⟨(R u16 Z653 16),(R (R Z4827 u78 78) u96 96),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R Z1734 u42 42),Z6030,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7052 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4080,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R Z5005 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2014,(R Z6398 u64 64),Z2014,Z2014⟩,⟨(R Z3078 u64 64),(R Z7587 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z250,(R Z4466 u96 96),Z250,Z250⟩,⟨Z1164,(R Z5525 u112 112),Z1164,Z1164⟩,⟨Z2239,Z6646,Z2239,Z2239⟩,Z3355⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R (R Z4738 u78 78) u96 96),(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨(R Z1472 u30 30),(R Z5737 u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2666,(R (R Z6873 u64 64) u104 104),Z2666,Z2666⟩,Z3632⟩,⟨⟨Z744,(R Z4847 u78 78),Z744,Z744⟩,⟨Z1789,Z6094,Z1789,Z1789⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7152 u104 104),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4142,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),Z5050,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2055 u56 56),(R Z6470 u104 104),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7683 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z309,Z4534,Z309,Z309⟩,⟨Z1203,(R Z5570 u112 112),Z1203,Z1203⟩,⟨(R u106 Z2282 106),(R Z6688 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3418⟩,⟨⟨(R u4 Z555 4),(R Z4759 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1563,(R (R Z5820 u109 109) u112 112),Z1563,Z1563⟩,⟨(R u53 Z2722 53),Z6910,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3692⟩,⟨⟨(R u16 Z768 16),(R Z4875 u78 78),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨(R u4 Z1833 4),Z6150,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2907 120),(R Z7185 u47 47),(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R Z3974 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4228 u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1095,(R Z5177 u112 112),Z1095,Z1095⟩,⟨(R u106 Z2171 106),Z6516,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3211,(R (R Z7786 u64 64) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R Z4623 u109 109) u112 112),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u90 Z1328 90),(R (R Z5630 u96 96) u109 109),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z6727 u46 46),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3488⟩,⟨⟨Z607,(R Z4779 u78 78),Z607,Z607⟩,⟨(R Z1603 u96 96),Z5966,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u117 Z2743 117),(R Z6991 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3741⟩,⟨⟨(R u65 Z840 65),(R Z4896 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1888 53),(R Z6210 u104 104),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u121 Z2935 121),(R (R Z7291 u47 47) u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4014 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4044 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z954 91),(R Z4980 u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1970,(R Z6292 u64 64),Z1970,Z1970⟩,⟨(R u121 Z3036 121),(R (R Z7396 u47 47) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4438 u96 96) u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1135,(R Z5297 u112 112),Z1135,Z1135⟩,⟨Z2223,(R Z6618 u47 47),Z2223,Z2223⟩,⟨(R (R Z3313 u96 96) u112 112),(R (R Z7847 u47 47) u64 64),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z422 65),Z4690,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1418 u26 26) u27 27),(R Z5688 u112 112),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R Z2608 u122 122),(R Z6838 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3589⟩,⟨⟨Z705,(R (R Z4832 u78 78) u96 96),Z705,Z705⟩,⟨Z1744,Z6040,Z1744,Z1744⟩,⟨(R u117 Z2785 117),Z7087,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3835⟩⟩,⟨⟨⟨Z35,(R Z4094 u112 112),Z35,Z35⟩,⟨(R u68 Z1002 68),(R (R Z5029 u109 109) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2022,Z6414,Z2022,Z2022⟩,⟨Z3086,(R Z7642 u64 64),Z3086,Z3086⟩⟩,⟨⟨Z270,(R Z4482 u109 109),Z270,Z270⟩,⟨Z1172,(R Z5535 u112 112),Z1172,Z1172⟩,⟨Z2247,(R (R Z6660 u46 46) u104 104),Z2247,Z2247⟩,Z3375⟩,⟨⟨(R Z517 u27 27),(R (R Z4743 u78 78) u109 109),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1499 u89 89),(R Z5793 u109 109),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R Z2691 u56 56),(R (R Z6878 u46 46) u47 47),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3641⟩,⟨⟨Z748,(R (R Z4852 u78 78) u112 112),Z748,Z748⟩,⟨Z1808,Z6106,Z1808,Z1808⟩,⟨(R u117 Z2844 117),(R Z7158 u104 104),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4162 u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5116 u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2100 57),(R Z6478 u46 46),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7701 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z317,(R Z4590 u109 109),Z317,Z317⟩,⟨Z1209,(R Z5589 u96 96),Z1209,Z1209⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z6698 u46 46) u64 64),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3425⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4763 u78 78),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1573,(R Z5841 u112 112),Z1573,Z1573⟩,⟨(R u53 Z2728 53),Z6920,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3719⟩,⟨⟨(R u16 Z773 16),(R (R Z4880 u78 78) u109 109),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R u4 Z1838 4),(R Z6158 u47 47),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 (R Z2911 u104 104) 120),(R Z7234 u46 46),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4243,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1101 u30 30),Z5232,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u106 Z2180 106),(R Z6524 u47 47),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7793 u46 46) u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4638 u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1373 91),(R (R Z5635 u96 96) u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6740,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3498⟩,⟨⟨Z619,(R (R Z4813 u78 78) u96 96),Z619,Z619⟩,⟨(R u16 Z1623 16),Z5986,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u117 Z2748 117),(R Z7018 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3763⟩,⟨⟨Z877,(R Z4903 u78 78),Z877,Z877⟩,⟨(R u117 Z1907 117),(R Z6224 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2940 121),(R Z7342 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4020 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4050,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,(R Z4985 u96 96),Z970,Z970⟩,⟨(R Z1974 u104 104),Z6366,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7511 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4444 u96 96) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1153,(R Z5510 u96 96),Z1153,Z1153⟩,⟨Z2228,(R Z6628 u64 64),Z2228,Z2228⟩,Z3323⟩,⟨⟨(R Z436 u89 89),Z4706,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u91 (R u90 Z1424 90) 91),Z5699,(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨Z2635,(R Z6855 u64 64),Z2635,Z2635⟩,Z3595⟩,⟨⟨(R u16 Z710 16),(R (R Z4837 u78 78) u96 96),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u106 Z1755 106),Z6070,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2806,(R Z7117 u64 64),Z2806,Z2806⟩,Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4104,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5035 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2026 u104 104),Z6430,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z3096,(R Z7663 u46 46),Z3096,Z3096⟩⟩,⟨⟨(R Z279 u78 78),Z4494,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1178,Z5556,Z1178,Z1178⟩,⟨Z2261,(R (R Z6670 u64 64) u104 104),Z2261,Z2261⟩,Z3385⟩,⟨⟨(R u91 Z531 91),(R Z4748 u78 78),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u94 (R u90 Z1544 90) 94),(R Z5801 u112 112),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u120 Z2703 120),Z6884,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3647⟩,⟨⟨(R Z752 u80 80),(R Z4857 u78 78),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1816,Z6126,Z1816,Z1816⟩,⟨(R u117 Z2848 117),(R Z7166 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4186,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u117 Z1064 117),(R Z5126 u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6490 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7725,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z327,Z4600,Z327,Z327⟩,⟨(R u120 Z1218 120),(R Z5605 u96 96),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u106 Z2391 106),(R (R Z6705 u47 47) u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3445⟩,⟨⟨(R u68 Z580 68),(R Z4770 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1592 91),(R Z5846 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u53 Z2735 53),(R Z6931 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3727⟩,⟨⟨(R u16 Z779 16),(R (R Z4884 u78 78) u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u68 Z1859 68),(R Z6168 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2918 57),(R Z7261 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4378,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u94 Z1107 94),(R Z5251 u112 112),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R (R u106 Z2187 106) u122 122),Z6570,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3247,(R (R Z7812 u46 46) u47 47),Z3247,Z3247⟩⟩,⟨⟨(R u68 Z361 68),(R Z4650 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1384 91),(R Z5644 u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6758 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3527⟩,⟨⟨Z623,(R (R Z4818 u78 78) u109 109),Z623,Z623⟩,⟨(R u65 Z1689 65),Z6010,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2752 117),(R Z7030 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3784⟩,⟨⟨(R u90 Z895 90),(R Z4924 u96 96),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1924,Z6246,Z1924,Z1924⟩,⟨(R u57 Z2948 57),(R Z7366 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4024 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4030 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z908 90),Z4970,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1948 u46 46),Z6274,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z3010 57),(R (R Z7384 u46 46) u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z175,Z4410,Z175,Z175⟩,⟨(R u94 Z1117 94),Z5282,(R u94 Z1117 94),(R u94 Z1117 94)⟩,⟨(R Z2212 u47 47),Z6594,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3260,(R (R (R Z7837 u46 46) u47 47) u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u1 Z389 1),(R Z4666 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R Z5656 u112 112),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2579,(R Z6778 u64 64),Z2579,Z2579⟩,Z3547⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4824 u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1706,Z6022,Z1706,Z1706⟩,⟨(R u53 Z2762 53),(R Z7047 u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4070 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R Z4994 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1998 u47 47),(R Z6386 u46 46),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z3074 u64 64),(R (R Z7563 u46 46) u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z228,(R Z4462 u96 96),Z228,Z228⟩,⟨Z1160,(R Z5518 u96 96),Z1160,Z1160⟩,⟨Z2236,(R Z6638 u46 46),Z2236,Z2236⟩,Z3351⟩,⟨⟨(R u90 Z469 90),(R Z4733 u78 78),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R Z1469 u30 30),(R Z5733 u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2660,(R Z6868 u64 64),Z2660,Z2660⟩,Z3614⟩,⟨⟨Z722,(R Z4843 u78 78),Z722,Z722⟩,⟨Z1782,(R Z6088 u46 46),Z1782,Z1782⟩,⟨(R u53 Z2821 53),(R Z7141 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3868⟩⟩,⟨⟨⟨Z88,Z4122,Z88,Z88⟩,⟨Z1023,(R Z5041 u112 112),Z1023,Z1023⟩,⟨Z2035,Z6450,Z2035,Z2035⟩,⟨(R Z3101 u122 122),(R Z7678 u46 46),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z303,(R Z4522 u109 109),Z303,Z303⟩,⟨Z1184,(R Z5566 u112 112),Z1184,Z1184⟩,⟨(R u106 Z2271 106),(R Z6680 u47 47),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3413⟩,⟨⟨(R u4 Z548 4),(R (R Z4755 u78 78) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1557,Z5815,Z1557,Z1557⟩,⟨(R u120 Z2710 120),Z6901,(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3689⟩,⟨⟨Z757,(R Z4871 u78 78),Z757,Z757⟩,⟨(R u4 Z1827 4),Z6144,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2900 120),Z7176,(R u120 Z2900 120),(R u120 Z2900 120)⟩,Z3950⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4218,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1076,(R Z5172 u112 112),Z1076,Z1076⟩,⟨(R u106 Z2166 106),(R Z6510 u104 104),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u94 Z3200 94),(R Z7772 u46 46),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨Z333,Z4618,Z333,Z333⟩,⟨(R u57 Z1254 57),(R (R (R Z5625 u96 96) u109 109) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2447,Z6719,Z2447,Z2447⟩,Z3471⟩,⟨⟨Z599,(R (R Z4776 u78 78) u109 109),Z599,Z599⟩,⟨(R u91 Z1597 91),Z5958,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u117 Z2740 117),(R Z6978 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3737⟩,⟨⟨(R u1 Z814 1),(R Z4892 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1879 53),Z6190,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2927 57),(R Z7286 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4005 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4041 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z938 u27 27),Z4977,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1959,(R Z6284 u47 47),Z1959,Z1959⟩,⟨(R u121 Z3027 121),(R (R Z7392 u46 46) u47 47),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4426 u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1125,(R Z5293 u112 112),Z1125,Z1125⟩,⟨Z2220,(R Z6606 u104 104),Z2220,Z2220⟩,⟨(R u120 Z3292 120),(R (R Z7843 u46 46) u47 47),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u1 Z405 1),Z4676,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1394,(R (R Z5680 u109 109) u112 112),Z1394,Z1394⟩,⟨Z2599,(R Z6825 u46 46),Z2599,Z2599⟩,Z3583⟩,⟨⟨(R u16 Z654 16),(R (R Z4829 u78 78) u96 96),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R Z1736 u42 42),Z6034,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7064 u46 46),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4086,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),Z5011,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2016,(R Z6400 u64 64),Z2016,Z2016⟩,⟨Z3083,(R Z7601 u46 46),Z3083,Z3083⟩⟩,⟨⟨Z257,(R Z4468 u96 96),Z257,Z257⟩,⟨Z1165,Z5529,Z1165,Z1165⟩,⟨Z2240,(R Z6654 u104 104),Z2240,Z2240⟩,Z3357⟩,⟨⟨Z493,(R Z4739 u78 78),Z493,Z493⟩,⟨Z1473,Z5745,Z1473,Z1473⟩,⟨Z2668,(R Z6874 u46 46),Z2668,Z2668⟩,Z3633⟩,⟨⟨Z745,(R Z4848 u78 78),Z745,Z745⟩,⟨Z1790,(R Z6098 u64 64),Z1790,Z1790⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7153,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4146,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1033 53),Z5056,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z2056 u56 56),(R Z6472 u104 104),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7684 u46 46) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z310,Z4542,Z310,Z310⟩,⟨(R Z1205 u56 56),(R Z5571 u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u106 Z2284 106),(R (R Z6690 u46 46) u47 47),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3420⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z4760 u78 78) u109 109),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1567,(R (R Z5821 u109 109) u112 112),Z1567,Z1567⟩,⟨(R u53 Z2724 53),(R Z6913 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3696⟩,⟨⟨(R u16 Z770 16),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R u4 Z1834 4),Z6152,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 (R Z2908 u104 104) 120),(R Z7187 u64 64),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩,(R Z3975 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4230,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1097 u30 30),Z5224,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u106 Z2173 106),(R Z6518 u46 46),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7787 u46 46),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4624 u109 109) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z5631 u96 96) u109 109),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z6730 u64 64),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3489⟩,⟨⟨Z609,(R Z4781 u78 78),Z609,Z609⟩,⟨Z1611,Z5974,Z1611,Z1611⟩,⟨(R u117 Z2744 117),(R Z7005 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3756⟩,⟨⟨(R u65 Z849 65),(R Z4897 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1891 53),Z6214,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u121 Z2936 121),(R Z7316 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4046 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z958 91),(R Z4982 u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1971 u104 104),Z6350,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z3037 121),Z7499,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4440 u96 96) u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1137,Z5304,Z1137,Z1137⟩,⟨Z2224,(R Z6620 u47 47),Z2224,Z2224⟩,⟨Z3317,(R (R Z7849 u46 46) u47 47),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z424 65),Z4692,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1420 u26 26),(R Z5690 u112 112),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R Z2611 u122 122),(R Z6850 u104 104),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3591⟩,⟨⟨(R u16 Z706 16),(R (R Z4833 u78 78) u96 96),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u106 Z1746 106),Z6046,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2786 117),(R Z7091 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4096 u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5030 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2023,Z6418,Z2023,Z2023⟩,⟨Z3087,(R Z7656 u46 46),Z3087,Z3087⟩⟩,⟨⟨(R Z275 u78 78),(R Z4486 u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1174,Z5540,Z1174,Z1174⟩,⟨Z2248,(R (R Z6662 u47 47) u104 104),Z2248,Z2248⟩,Z3378⟩,⟨⟨(R Z518 u27 27),(R (R Z4744 u78 78) u112 112),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u94 (R u90 Z1531 90) 94),(R Z5797 u112 112),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u120 Z2693 120),(R Z6879 u46 46),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3642⟩,⟨⟨Z749,(R Z4853 u78 78),Z749,Z749⟩,⟨Z1813,Z6114,Z1813,Z1813⟩,⟨(R u117 Z2845 117),(R (R Z7159 u46 46) u104 104),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4166,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5119 u96 96) u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2102 57),(R Z6480 u46 46),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7702 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z321,(R Z4594 u112 112),Z321,Z321⟩,⟨Z1211,(R (R Z5591 u96 96) u112 112),Z1211,Z1211⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z6700 u46 46) u64 64),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3427⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4765 u78 78),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R Z1576 u27 27),(R Z5842 u112 112),(R Z1576 u27 27),(R Z1576 u27 27)⟩,⟨(R u53 Z2729 53),Z6923,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3721⟩,⟨⟨(R u16 Z774 16),(R (R Z4881 u78 78) u109 109),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R u68 Z1848 68),(R Z6160 u47 47),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2914 57),(R Z7237 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4250,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1102 u30 30),(R Z5236 u96 96),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6526,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R Z3237 u47 47),(R (R Z7795 u47 47) u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R Z4642 u109 109),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u91 Z1374 91),(R (R Z5636 u96 96) u112 112),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6744 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3500⟩,⟨⟨Z620,(R Z4814 u78 78),Z620,Z620⟩,⟨(R (R Z1628 u30 30) u64 64),Z5998,(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,⟨(R u117 Z2749 117),(R Z7021 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3775⟩,⟨⟨(R Z885 u26 26),(R Z4908 u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u117 Z1909 117),Z6226,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2942 121),(R Z7349 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4021 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4052,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R Z4986 u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1976 u104 104),Z6370,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7518 u46 46),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4446 u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1155,(R Z5512 u96 96),Z1155,Z1155⟩,⟨Z2230,(R Z6630 u104 104),Z2230,Z2230⟩,Z3331⟩,⟨⟨Z440,Z4722,Z440,Z440⟩,⟨(R u91 Z1429 91),Z5706,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2637,(R Z6859 u46 46),Z2637,Z2637⟩,Z3596⟩,⟨⟨(R u16 Z711 16),(R Z4838 u78 78),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1761,Z6074,Z1761,Z1761⟩,⟨(R u53 Z2817 53),(R Z7124 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4112,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5036 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2027 u104 104),(R Z6434 u46 46),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3097,(R Z7666 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R Z280 u78 78),Z4502,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1179,Z5557,Z1179,Z1179⟩,⟨(R Z2264 u42 42),(R (R Z6672 u64 64) u104 104),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3386⟩,⟨⟨(R u91 Z535 91),(R Z4749 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R u94 (R Z1550 u78 78) 94) u96 96),Z5804,(R (R u94 (R Z1550 u78 78) 94) u96 96),(R (R u94 (R Z1550 u78 78) 94) u96 96)⟩,⟨(R u120 Z2704 120),Z6896,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3651⟩,⟨⟨(R Z753 u80 80),(R Z4858 u78 78),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1817,Z6128,Z1817,Z1817⟩,⟨(R u120 Z2890 120),(R (R Z7167 u46 46) u47 47),(R u120 Z2890 120),(R u120 Z2890 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4198,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),Z5135,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 Z2123 121),(R Z6492 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7726 u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z328,Z4604,Z328,Z328⟩,⟨(R u120 Z1221 120),(R Z5607 u96 96),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R Z6706 u47 47) u64 64),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3446⟩,⟨⟨(R u68 Z581 68),(R (R Z4771 u78 78) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1593,(R Z5850 u112 112),Z1593,Z1593⟩,⟨(R u53 Z2736 53),(R Z6967 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3729⟩,⟨⟨(R u16 Z780 16),(R (R Z4886 u78 78) u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u68 Z1860 68),Z6170,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2920 57),(R Z7262 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4390 u109 109),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u94 Z1110 94),Z5255,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R (R u106 Z2188 106) u122 122),Z6574,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨Z3254,(R (R Z7814 u46 46) u64 64),Z3254,Z3254⟩⟩,⟨⟨(R u68 Z366 68),(R Z4652 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1385 91),(R Z5645 u96 96),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6760 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3531⟩,⟨⟨Z637,(R (R Z4819 u78 78) u112 112),Z637,Z637⟩,⟨(R u65 Z1692 65),Z6012,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2758 53),(R (R Z7031 u46 46) u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3787⟩,⟨⟨(R u90 Z899 90),(R Z4930 u112 112),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1931,Z6250,Z1931,Z1931⟩,⟨(R u57 Z2951 57),(R Z7367 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4025 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4032 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z913,(R Z4971 u109 109),Z913,Z913⟩,⟨(R Z1949 u46 46),(R Z6278 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3011 57),(R (R Z7387 u64 64) u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z176 1),Z4418,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1118,Z5283,Z1118,Z1118⟩,⟨(R Z2215 u47 47),(R Z6598 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3261,(R (R Z7838 u46 46) u104 104),Z3261,Z3261⟩⟩,⟨⟨(R u1 Z392 1),(R Z4668 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 (R Z1390 u89 89) 91),Z5660,(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2580,Z6798,Z2580,Z2580⟩,Z3550⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4825 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1712,(R Z6026 u64 64),Z1712,Z1712⟩,⟨(R u53 Z2763 53),Z7048,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4072 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R Z4995 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2001 u47 47),(R Z6388 u46 46),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z3075 u64 64),(R Z7574 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z248,(R Z4464 u96 96),Z248,Z248⟩,⟨Z1161,(R Z5519 u96 96),Z1161,Z1161⟩,⟨Z2237,(R Z6642 u47 47),Z2237,Z2237⟩,Z3352⟩,⟨⟨(R u106 Z470 106),(R Z4734 u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1470 u30 30),(R Z5735 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2661,(R Z6869 u104 104),Z2661,Z2661⟩,Z3619⟩,⟨⟨Z742,(R Z4844 u78 78),Z742,Z742⟩,⟨Z1787,(R Z6090 u47 47),Z1787,Z1787⟩,⟨(R u53 Z2822 53),(R Z7144 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4134,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),Z5046,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2052,Z6458,Z2052,Z2052⟩,⟨(R Z3102 u122 122),(R Z7681 u64 64),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z304,(R Z4526 u112 112),Z304,Z304⟩,⟨Z1193,(R Z5567 u112 112),Z1193,Z1193⟩,⟨(R u106 Z2272 106),Z6682,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3415⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4756 u78 78),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1561,(R (R Z5817 u109 109) u112 112),Z1561,Z1561⟩,⟨Z2716,Z6905,Z2716,Z2716⟩,Z3690⟩,⟨⟨(R u16 Z761 16),(R Z4873 u78 78),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨(R u4 Z1828 4),(R Z6146 u104 104),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2903 120),Z7179,(R u120 Z2903 120),(R u120 Z2903 120)⟩,Z3954⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4222 u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1082,(R Z5175 u112 112),Z1082,Z1082⟩,⟨(R u106 Z2167 106),(R Z6512 u104 104),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u94 Z3204 94),(R Z7775 u64 64),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z334,(R (R Z4621 u109 109) u112 112),Z334,Z334⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R Z5626 u96 96) u109 109),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z6725 u104 104),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3472⟩,⟨⟨Z602,(R (R Z4777 u78 78) u112 112),Z602,Z602⟩,⟨(R u91 Z1598 91),Z5960,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u117 Z2741 117),(R Z6981 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3738⟩,⟨⟨(R u1 Z817 1),(R Z4893 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u53 Z1883 53),Z6202,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u57 Z2928 57),(R (R Z7287 u46 46) u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4006 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4042 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z941 u27 27),Z4978,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1968,Z6286,Z1968,Z1968⟩,⟨(R u121 Z3028 121),(R Z7393 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4428 u96 96),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1129,(R Z5295 u112 112),Z1129,Z1129⟩,⟨Z2221,Z6610,Z2221,Z2221⟩,⟨(R u120 Z3295 120),(R Z7844 u46 46),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4682,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1412,(R Z5684 u109 109),Z1412,Z1412⟩,⟨Z2602,(R Z6828 u64 64),Z2602,Z2602⟩,Z3585⟩,⟨⟨(R u16 Z663 16),(R (R (R Z4830 u78 78) u96 96) u109 109),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R Z1738 u42 42),Z6036,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7065 u47 47),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4088,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R Z5022 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2018,Z6402,Z2018,Z2018⟩,⟨Z3084,(R Z7639 u46 46),Z3084,Z3084⟩⟩,⟨⟨Z258,Z4470,Z258,Z258⟩,⟨Z1166,Z5530,Z1166,Z1166⟩,⟨Z2241,(R Z6656 u104 104),Z2241,Z2241⟩,Z3359⟩,⟨⟨(R Z514 u27 27),(R Z4740 u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u94 Z1476 94),Z5750,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2675,Z6876,Z2675,Z2675⟩,Z3635⟩,⟨⟨Z746,(R Z4850 u78 78),Z746,Z746⟩,⟨Z1796,(R Z6100 u64 64),Z1796,Z1796⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7154 u46 46),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4154,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5066 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2083,Z6474,Z2083,Z2083⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7686 u47 47) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z315,Z4546,Z315,Z315⟩,⟨(R Z1207 u56 56),Z5584,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2293 u112 112),(R (R Z6692 u46 46) u47 47),(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3422⟩,⟨⟨(R u4 Z560 4),(R (R Z4761 u78 78) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1568,(R (R Z5822 u109 109) u112 112),Z1568,Z1568⟩,⟨(R u53 Z2725 53),(R Z6914 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3716⟩,⟨⟨(R u16 Z771 16),(R (R Z4877 u78 78) u109 109),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R u4 Z1836 4),(R Z6154 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 (R Z2909 u104 104) 120),(R Z7211 u46 46),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4234,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1098 u30 30),Z5226,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u106 Z2175 106),(R Z6520 u46 46),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3233 u64 64),(R Z7790 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4626 u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R Z5632 u96 96) u112 112),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R Z2452 u112 112),Z6731,(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3493⟩,⟨⟨Z615,(R Z4782 u78 78),Z615,Z615⟩,⟨(R u16 Z1612 16),Z5978,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u117 Z2745 117),(R Z7006 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3758⟩,⟨⟨(R Z859 u89 89),(R Z4901 u78 78),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u117 Z1900 117),(R Z6218 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2937 121),(R Z7328 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4017 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4047 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z961 91),(R (R Z4983 u96 96) u109 109),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1972 u104 104),Z6354,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7500 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4442 u96 96) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1146,Z5305,Z1146,Z1146⟩,⟨Z2225,Z6622,Z2225,Z2225⟩,⟨Z3319,(R (R (R Z7850 u46 46) u47 47) u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z428 65),Z4698,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 (R u90 Z1422 90) 91),(R Z5691 u112 112),(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,⟨Z2623,Z6851,Z2623,Z2623⟩,Z3593⟩,⟨⟨(R u16 Z707 16),(R (R Z4835 u78 78) u96 96),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R u106 Z1749 106),Z6050,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2787 117),(R Z7103 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4098,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5031 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2024 u104 104),Z6422,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3088,(R Z7657 u47 47),Z3088,Z3088⟩⟩,⟨⟨(R Z276 u78 78),(R Z4488 u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1176,(R Z5551 u109 109),Z1176,Z1176⟩,⟨Z2250,(R (R Z6664 u47 47) u104 104),Z2250,Z2250⟩,Z3382⟩,⟨⟨(R u91 Z525 91),(R Z4745 u78 78),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z5799 u112 112),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨Z2694,(R (R Z6880 u46 46) u64 64),Z2694,Z2694⟩,Z3644⟩,⟨⟨Z750,(R Z4854 u78 78),Z750,Z750⟩,⟨Z1814,Z6118,Z1814,Z1814⟩,⟨(R u117 Z2846 117),(R (R Z7162 u64 64) u104 104),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4170,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1059 117),(R (R Z5120 u96 96) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6486,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3158,(R Z7704 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z322,(R Z4596 u112 112),Z322,Z322⟩,⟨(R u120 Z1212 120),(R Z5595 u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2320 u46 46),(R Z6702 u47 47),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3428⟩,⟨⟨(R u4 Z566 4),(R Z4766 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1590 91),(R Z5844 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u53 Z2731 53),(R Z6928 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3722⟩,⟨⟨(R u16 Z777 16),(R (R Z4882 u78 78) u109 109),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R u68 Z1853 68),Z6162,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2916 57),Z7243,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4370 u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u94 Z1104 94),(R (R Z5240 u96 96) u112 112),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z6530 u64 64),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3243,Z7798,Z3243,Z3243⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4646 u109 109),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u91 Z1375 91),(R (R Z5637 u96 96) u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6745 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3501⟩,⟨⟨Z621,(R Z4815 u78 78),Z621,Z621⟩,⟨(R u1 Z1663 1),Z6002,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2750 117),(R (R Z7023 u46 46) u104 104),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3778⟩,⟨⟨(R Z888 u26 26),(R Z4914 u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u117 Z1913 117),(R Z6232 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u122 122),(R Z7352 u64 64),(R (R u121 (R Z2945 u89 89) 121) u122 122),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,(R (R Z4022 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4054,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z976 4),(R Z4988 u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1977,Z6374,Z1977,Z1977⟩,⟨Z3052,(R Z7535 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z218 65),(R Z4450 u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1156,(R (R Z5513 u96 96) u109 109),Z1156,Z1156⟩,⟨Z2232,(R Z6632 u104 104),Z2232,Z2232⟩,Z3337⟩,⟨⟨(R Z462 u42 42),Z4726,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 Z1430 91),(R Z5718 u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2639,(R Z6862 u64 64),Z2639,Z2639⟩,Z3609⟩,⟨⟨(R u16 Z713 16),(R Z4840 u78 78),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1765,(R Z6078 u104 104),Z1765,Z1765⟩,⟨(R u53 Z2818 53),(R Z7127 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4114,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5037 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2028 u104 104),(R Z6436 u46 46),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3098,(R Z7672 u64 64),Z3098,Z3098⟩⟩,⟨⟨Z281,Z4506,Z281,Z281⟩,⟨Z1180,(R (R Z5559 u109 109) u112 112),Z1180,Z1180⟩,⟨(R Z2266 u42 42),(R Z6674 u46 46),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3388⟩,⟨⟨(R u91 Z538 91),(R Z4750 u78 78),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1553,Z5808,Z1553,Z1553⟩,⟨(R u120 Z2705 120),(R Z6897 u46 46),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3671⟩,⟨⟨(R Z754 u80 80),(R (R Z4868 u78 78) u109 109),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1818,Z6134,Z1818,Z1818⟩,⟨(R u120 Z2892 120),(R Z7168 u46 46),(R u120 Z2892 120),(R u120 Z2892 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4202 u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),(R Z5158 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2125 121),Z6498,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7727 u46 46) u47 47),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z329,Z4610,Z329,Z329⟩,⟨(R u120 Z1224 120),(R (R Z5618 u96 96) u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2444,(R (R Z6708 u47 47) u64 64),Z2444,Z2444⟩,Z3456⟩,⟨⟨(R u68 Z587 68),(R Z4772 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1594,(R Z5851 u112 112),Z1594,Z1594⟩,⟨(R u117 Z2737 117),(R Z6970 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3732⟩,⟨⟨(R u16 Z783 16),(R (R Z4887 u78 78) u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u68 Z1864 68),Z6172,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2921 57),(R Z7264 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z3998 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4394 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u94 Z1113 94),(R Z5261 u112 112),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2189,Z6582,Z2189,Z2189⟩,⟨Z3256,(R Z7824 u47 47),Z3256,Z3256⟩⟩,⟨⟨(R u68 Z372 68),(R Z4654 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1386 91),(R Z5646 u96 96),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6763 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3534⟩,⟨⟨Z639,(R Z4820 u78 78),Z639,Z639⟩,⟨(R u65 Z1698 65),(R Z6014 u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2759 53),(R (R Z7033 u46 46) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3789⟩,⟨⟨(R u90 Z901 90),Z4936,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1937,Z6262,Z1937,Z1937⟩,⟨(R u57 Z3000 57),(R Z7369 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4026 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30152 ok30152)
