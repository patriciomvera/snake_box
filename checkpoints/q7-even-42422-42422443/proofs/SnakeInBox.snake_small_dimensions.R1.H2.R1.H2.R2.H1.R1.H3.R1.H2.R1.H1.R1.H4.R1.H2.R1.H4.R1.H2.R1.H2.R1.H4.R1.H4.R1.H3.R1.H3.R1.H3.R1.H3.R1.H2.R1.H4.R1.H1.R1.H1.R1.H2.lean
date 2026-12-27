import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s36049 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359063) (lf 120958628347960) (lf 155653)) (node (lf 12550758539) (lf 1135001672419590188) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301325) (lf 9372081009808703979598) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958115) (lf 1044959922616074328) (lf 1958115) (lf 1958115))) (node (node (lf 11476787339) (lf 94563637493765) (lf 7010591500505180471332) (lf 11476787339)) (node (lf 12282388643) (lf 123151745499188) (lf 12282388643) (lf 12282388643)) (node (lf 8855446076609772716176) (lf 9372081019704308629600) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085498367650955440) (lf 1044956069225103372) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10201768068) (lf 1026932874152804428) (lf 999920076306759742) (lf 10201768068)) (node (lf 9224218816401005428890) (lf 9371954895824997842998) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138553499295948) (lf 1022439171136667668) (lf 138553499295948) (lf 138553499295948)) (node (lf 860217) (lf 936833394821169172) (lf 860217) (lf 860217))) (node (node (lf 15100813457) (lf 1144046255808168048) (lf 15100813457) (lf 15100813457)) (node (lf 125907840344261) (lf 9298086866831360507980) (lf 125907840344261) (lf 125907840344261)) (node (lf 59930430971973) (lf 1022439172210409508) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522847) (lf 7969714098252183502870) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3375461) (lf 1044939577490210878) (lf 1335443)) (node (lf 103915728511141) (lf 100061195714612) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929465414) (lf 1080987063388209236) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315693613) (lf 990873291277369356) (lf 7315693613) (lf 7315693613))) (node (node (lf 5301739535) (lf 125353251864628) (lf 990893084902883376) (lf 5301739535)) (node (lf 34638441930791) (lf 1144040757645852724) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775720983) (lf 1022407284762116108) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007219) (lf 8191029986742780477454) (lf 2007219) (lf 2007219))) (node (node (lf 5972893719) (lf 8926216276) (lf 1044956074325377112) (lf 5972893719)) (node (lf 16980091053) (lf 8412634134196832010298) (lf 16980091053) (lf 16980091053)) (node (lf 6376087631) (lf 137999447965728) (lf 6376087631) (lf 6376087631)) (node (lf 1139548161054703836) (lf 7010510426915794632724) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88255274414891845003001860) (lf 7527091331768779194412) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7896134315035445444742) (lf 9371909871923351961676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798886) (lf 1022435874480783408) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309873) (lf 8191183113528157863958) (lf 3309873) (lf 3309873)))) (node (node (node (lf 319495) (lf 3391859) (lf 990882088712699936) (lf 319495)) (node (lf 12819243151) (lf 1135009369000722484) (lf 12819243151) (lf 12819243151)) (node (lf 8191291231262545068174) (lf 8412724221582542372950) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211047) (lf 1044919785341386764) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956877) (lf 1026920779524898870) (lf 7674701319752812838968) (lf 9731956877)) (node (lf 105015642841239) (lf 8265060179407863906358) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653068439) (lf 137999045214222) (lf 135804653068439) (lf 135804653068439)) (node (lf 8389566565) (lf 7969714093854136991758) (lf 8389566565) (lf 8389566565))) (node (node (lf 14564139161) (lf 1080981567373705302) (lf 14564139161) (lf 14564139161)) (node (lf 17114325175) (lf 1080966172667183162) (lf 17114325175) (lf 17114325175)) (node (lf 6510338137) (lf 118757591375960) (lf 6510338137) (lf 6510338137)) (node (lf 8523849841) (lf 8191201126827155750932) (lf 8523849841) (lf 8523849841))) (node (node (lf 1384489) (lf 8412553061706957799468) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 9372081008709192351820) (lf 13490512069) (lf 13490512069)) (node (lf 7047258153) (lf 1044959920468590648) (lf 7047258153) (lf 7047258153)) (node (lf 3440955) (lf 999920073622405142) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1187973) (lf 3441021) (lf 8560145022098342395936) (lf 1187973)) (node (lf 1450157) (lf 1080977167783411764) (lf 1450157) (lf 1450157)) (node (lf 132505178595529) (lf 1144037459110920282) (lf 132505178595529) (lf 132505178595529)) (node (lf 1974385) (lf 7010609501709550452748) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 963872583764852794) (lf 7969849227131725791292) (lf 14161191059)) (node (lf 101717040758936) (lf 1080963973643927606) (lf 101717040758936) (lf 101717040758936)) (node (lf 123709622509721) (lf 1022405086275698708) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986798679) (lf 999920073085534222) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375612439) (lf 1035953267681312868) (lf 6375612439) (lf 6375612439)) (node (lf 103366442483872) (lf 8855446063959214129210) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709890961569) (lf 1022431475360464928) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211529) (lf 8560289130689348747284) (lf 3211529) (lf 3211529))) (node (node (lf 12416524453) (lf 8855364991469339918380) (lf 12416524453) (lf 12416524453)) (node (lf 13758980235) (lf 1008919572671840334) (lf 13758980235) (lf 13758980235)) (node (lf 1007725) (lf 1022435875822960708) (lf 1007725) (lf 1007725)) (node (lf 3375437) (lf 999889287565262884) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548899) (lf 3490135) (lf 882808891392950332) (lf 548899)) (node (lf 26941055082509) (lf 9298167914032467279916) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 1035945568885194836) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859787) (lf 693632417335984140) (lf 1859787) (lf 1859787))) (node (node (lf 7453250302387237781643) (lf 94566926204972) (lf 990895283120865316) (lf 7453250302387237781643)) (node (lf 837769598262853778) (lf 138546787336244) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6107619411) (lf 9372026978707803340900) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 5903624714399380570126) (lf 958515) (lf 958515))) (node (node (lf 118207768879251) (lf 1144026464464650316) (lf 990906280519008326) (lf 118207768879251)) (node (lf 4094124085) (lf 9371972910223507357750) (lf 4094124085) (lf 4094124085)) (node (lf 53332690034775) (lf 1022413882503069718) (lf 53332690034775) (lf 53332690034775)) (node (lf 1024123) (lf 1044919785878257684) (lf 1024123) (lf 1024123))) (node (node (lf 3422871587) (lf 1144052852877934716) (lf 3422871587) (lf 3422871587)) (node (lf 1026932878448541828) (lf 1008918473160163404) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076773038304280612) (lf 1022420480646676518) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309861) (lf 6789140491931134230550) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3539301) (lf 999907979262935110) (lf 1089541)) (node (lf 103915460010125) (lf 1026920777309929524) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300559) (lf 1080989262411497556) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177957) (lf 7010438364923710062604) (lf 16175177957) (lf 16175177957))) (node (node (lf 927820697673220230) (lf 139646432870405) (lf 8191291214212866113584) (lf 927820697673220230)) (node (lf 34638307680279) (lf 7527109351664846848054) (lf 34638307680279) (lf 34638307680279)) (node (lf 103367511432038939215151126) (lf 1022420478901846028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056419) (lf 846761401870942222) (lf 2056419) (lf 2056419))) (node (node (lf 3825475609) (lf 125353251864660) (lf 3825475609) (lf 3825475609)) (node (lf 69823216705591) (lf 927843783457488954) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523604055) (lf 138000521707568) (lf 8523604055) (lf 8523604055)) (node (lf 9335178535360133824700) (lf 990888684977258516) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1026915284114751620) (lf 819749696221659180) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486466157489704943750) (lf 1144026463994593356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608413863) (lf 846777891659677752) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473717) (lf 8191201127926667378710) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1368199) (lf 3539315) (lf 990888685782564896) (lf 1368199)) (node (lf 12819193999) (lf 963882476215304244) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092016033906830) (lf 9371954913417183887446) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927759) (lf 8560009903114404757516) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715085) (lf 1080963973643681799) (lf 8560145035292481929272) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 9298077847537477845046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 1022413881966198798) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852564533) (lf 6789140487533087719438) (lf 7852564533) (lf 7852564533))) (node (node (lf 12483518602) (lf 123154228576346) (lf 12483518602) (lf 12483518602)) (node (lf 12819308721) (lf 8486466146488078221370) (lf 12819308721) (lf 12819308721)) (node (lf 6510338081) (lf 16846127258) (lf 6510338081) (lf 6510338081)) (node (lf 1024113) (lf 990896381558767636) (lf 1024113) (lf 1024113))) (node (node (lf 7046766631) (lf 9371783753541599313964) (lf 7046766631) (lf 7046766631)) (node (lf 14027399365) (lf 1026933971449708622) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404873) (lf 1022435875286089788) (lf 132506789404873) (lf 132506789404873)) (node (lf 3350935) (lf 846764701211131936) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253521) (lf 3408255) (lf 7969930276531855818784) (lf 1253521)) (node (lf 1974449) (lf 6040485940) (lf 1974449) (lf 1974449)) (node (lf 123709085556937) (lf 1080990361923141722) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584161873) (lf 7674701295563557027852) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013756563) (lf 1008908580172857402) (lf 8191237177614407335996) (lf 12013756563)) (node (lf 11585104751533025091634) (lf 8412679167994082541622) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 119311374549144) (lf 828743701940862996) (lf 119311374549144) (lf 119311374549144)) (node (lf 17114783959) (lf 6789077440436839301140) (lf 17114783959) (lf 17114783959))) (node (node (lf 4228046863) (lf 1144039658604183652) (lf 4228046863) (lf 4228046863)) (node (lf 14161584323) (lf 8855464078357723643962) (lf 14161584323) (lf 14161584323)) (node (lf 8302034753247350751392) (lf 1022439171941974048) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326217) (lf 846761402407813142) (lf 3326217) (lf 3326217))) (node (node (lf 15637881001) (lf 1008900880974118956) (lf 15637881001) (lf 15637881001)) (node (lf 44535388872717) (lf 1144027563506221134) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007727) (lf 1022431477910601798) (lf 1007727) (lf 1007727)) (node (lf 3408207) (lf 828759098794639408) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 120958896783420) (lf 1335429)) (node (lf 90671650296583557193433100) (lf 9298185928430976794668) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854107422429315212) (lf 123151745499220) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023323630321834) (lf 990869992742436876) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5167751181) (lf 1144008872412823596) (lf 990906278237306916) (lf 5167751181)) (node (lf 31339638464533) (lf 1135030259721961524) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 9372081023002843512934) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 8191020979543525720078) (lf 811091) (lf 811091))) (node (node (lf 963853893275631750) (lf 113258758094926) (lf 8560289158177139441734) (lf 963853893275631750)) (node (lf 8389107771) (lf 9298239977124063477814) (lf 8389107771) (lf 8389107771)) (node (lf 53332690001999) (lf 1022425977131155478) (lf 53332690001999) (lf 53332690001999)) (node (lf 2072827) (lf 7969714097152671875092) (lf 2072827) (lf 2072827))) (node (node (lf 12013854883) (lf 94563637559340) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 1135019264605585484) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134705812644005) (lf 1022435873809694758) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260711) (lf 990883187553255446) (lf 3260711) (lf 3260711)))) (node (node (node (lf 565253) (lf 3506535) (lf 120960775831640) (lf 565253)) (node (lf 8707655931444491223180) (lf 918836583665713204) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131406606508239) (lf 1144040757645852756) (lf 131406606508239) (lf 131406606508239)) (node (lf 16980484325) (lf 792718206208180236) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473615) (lf 837769595174993974) (lf 1044956071641022512) (lf 3288473615)) (node (lf 93696104730988573316399126) (lf 8412553067204515938358) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748119) (lf 1022431474018287628) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 936833394418515982) (lf 1859763) (lf 1859763))) (node (node (lf 10805780631) (lf 139646433132549) (lf 10805780631) (lf 10805780631)) (node (lf 1564859) (lf 8486430117691059191866) (lf 1564859) (lf 1564859)) (node (lf 140202833862863) (lf 138001327013948) (lf 140202833862863) (lf 140202833862863)) (node (lf 115457101795695841518534718) (lf 7231952420594004721684) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10847144904496058220550) (lf 8855256905078282829868) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973286983) (lf 9371954907919625748556) (lf 5973286983) (lf 5973286983)) (node (lf 1908841) (lf 1022424879901212728) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 8191210135125922136086) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598033) (lf 3424633) (lf 990893083829141536) (lf 598033)) (node (lf 1071953479747289230) (lf 1035940071326974004) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62128917192783) (lf 9298194958719975735382) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 990883186882166796) (lf 16175194319) (lf 16175194319))) (node (node (lf 14027071633) (lf 1144014369836744758) (lf 8191246182614638837816) (lf 14027071633)) (node (lf 9076653868811560468630) (lf 8855364996966898057270) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 1022431474152505358) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 7010609502809062080526) (lf 2023543) (lf 2023543))) (node (node (lf 4093911061) (lf 131950455947354) (lf 4093911061) (lf 4093911061)) (node (lf 12685090977) (lf 1008908577555562554) (lf 12685090977) (lf 12685090977)) (node (lf 6510223393) (lf 1022407286104293408) (lf 6510223393) (lf 6510223393)) (node (lf 1729451534465237088) (lf 8560181044298291658772) (lf 1729451534465237088) (lf 1729451534465237088))) (node (node (lf 3825606697) (lf 8412634126500250615852) (lf 3825606697) (lf 3825606697)) (node (lf 15638077641) (lf 1144027563506171982) (lf 15638077641) (lf 15638077641)) (node (lf 1080992019110461640) (lf 1022431477373730878) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3293509) (lf 972865490777735200) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1646745) (lf 3539327) (lf 990910676015448096) (lf 1646745)) (node (lf 132503030833297) (lf 138546787287092) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579089) (lf 1144052852273938522) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507191877809) (lf 990899679556829196) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3556941843) (lf 1080966174210916410) (lf 990910677894496316) (lf 3556941843)) (node (lf 105016045559979) (lf 1026920777310224438) (lf 105016045559979) (lf 105016045559979)) (node (lf 1558312547588464722) (lf 846758102060990484) (lf 1558312547588464722) (lf 1558312547588464722)) (node (lf 16577650871) (lf 990874391325884436) (lf 16577650871) (lf 16577650871))) (node (node (lf 1288081172622131214) (lf 1144040758250029158) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 1613893) (lf 9371981919621785370682) (lf 1613893) (lf 1613893)) (node (lf 1013430876934635680) (lf 1022418281489170468) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3277079) (lf 936833394955386902) (lf 3277079) (lf 3277079))) (node (node (lf 3959775243) (lf 1144008871808499756) (lf 3959775243) (lf 3959775243)) (node (lf 12249124496039062568972) (lf 9371954909019137376334) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811051) (lf 1044959921408114758) (lf 811051) (lf 811051)) (node (lf 3244369) (lf 972874286870757424) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 936853186433122366) (lf 1597575)) (node (lf 90673421238059478307602444) (lf 9372026947921477763116) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 61028331806791) (lf 138546787336276) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584194637) (lf 6789068428839538032652) (lf 7584194637) (lf 7584194637))) (node (node (lf 918813498284261508) (lf 112159112134708) (lf 6936804525309719674918) (lf 918813498284261508)) (node (lf 93091568025196665124454420) (lf 1135032458745249844) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308434414017740820) (lf 1022399588180606988) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023669) (lf 7010438366023221690382) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 1144027563976278094) (lf 999920077514719312) (lf 1253401)) (node (lf 8389107757) (lf 918836584202731578) (lf 8389107757) (lf 8389107757)) (node (lf 52232909938767) (lf 124809334931478) (lf 52232909938767) (lf 52232909938767)) (node (lf 14020088513050675347516) (lf 6936714443421567451156) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 29140078370853) (lf 1080958476085526572) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023060679) (lf 8412679180088710447180) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074083391570215076) (lf 1022420481317765168) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457325) (lf 7010591492808599076886) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1613957) (lf 3539307) (lf 127558114033768) (lf 1613957)) (node (lf 11879669903) (lf 1008908577555300404) (lf 11879669903) (lf 11879669903)) (node (lf 131406606491847) (lf 1008923970718351446) (lf 131406606491847) (lf 131406606491847)) (node (lf 16980484269) (lf 936833394284298252) (lf 16980484269) (lf 16980484269))) (node (node (lf 5435957261) (lf 100064484294710) (lf 7969840217733447778360) (lf 5435957261)) (node (lf 101717107859607) (lf 9371783759039157452854) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 1044959917515800588) (lf 119311441649815) (lf 119311441649815)) (node (lf 1024117) (lf 1044919785475604494) (lf 1024117) (lf 1024117))) (node (node (lf 12416393365) (lf 117656804606038) (lf 12416393365) (lf 12416393365)) (node (lf 2089151) (lf 963872580610719802) (lf 2089151) (lf 2089151)) (node (lf 139653010940110) (lf 124807858569286) (lf 139653010940110) (lf 139653010940110)) (node (lf 1148555360443547838) (lf 8560117993903508357140) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12282290339) (lf 837764094328520748) (lf 12282290339) (lf 12282290339)) (node (lf 7047028805) (lf 8855473095452583051340) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498665) (lf 120958627897400) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277113) (lf 8560226081394077073430) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1187975) (lf 3219847) (lf 8560136014899087638560) (lf 1187975)) (node (lf 1450033) (lf 113255335444532) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461164236816) (lf 1026943867054456922) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1958119) (lf 8191147079233580695564) (lf 1958119) (lf 1958119))) (node (node (lf 5570207763) (lf 927843786745823290) (lf 8191327247407931654200) (lf 5570207763)) (node (lf 3825639449) (lf 100061598613558) (lf 3825639449) (lf 3825639449)) (node (lf 6510288981) (lf 1044959917650018318) (lf 6510288981) (lf 6510288981)) (node (lf 974903) (lf 990900779202691086) (lf 974903) (lf 974903))) (node (node (lf 156134677938188) (lf 1135030260326170720) (lf 156134677938188) (lf 156134677938188)) (node (lf 104466222612656) (lf 1135009369000984634) (lf 104466222612656) (lf 104466222612656)) (node (lf 123710025179345) (lf 1022420480244023328) (lf 123710025179345) (lf 123710025179345)) (node (lf 3449251) (lf 990910675210141716) (lf 3449251) (lf 3449251))) (node (node (lf 11879653543) (lf 7896134299634698403884) (lf 11879653543) (lf 11879653543)) (node (lf 6107537483) (lf 8486466157483194499150) (lf 6107537483) (lf 6107537483)) (node (lf 1080992019110232232) (lf 999903577525436478) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3227975) (lf 828752501724872740) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10403029131) (lf 94566925893676) (lf 1044956070567280672) (lf 10403029131)) (node (lf 3691421747) (lf 1026938369496236084) (lf 3691421747) (lf 3691421747)) (node (lf 8265082710607389065360) (lf 9371972933313251541088) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085498367919587536) (lf 8560226075896518934540) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 83418980840614172431630340) (lf 1144016568994218042) (lf 8560289152679581302844) (lf 83418980840614172431630340)) (node (lf 105015911211163) (lf 8412724203990356328502) (lf 105015911211163) (lf 105015911211163)) (node (lf 139103322218701) (lf 1022431474555158548) (lf 139103322218701) (lf 139103322218701)) (node (lf 974905) (lf 792718206745051156) (lf 974905) (lf 974905))) (node (node (lf 270353) (lf 1135039056553410672) (lf 270353) (lf 270353)) (node (lf 55531042086981) (lf 927853679062138956) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892579) (lf 1022425978070679588) (lf 1892579) (lf 1892579)) (node (lf 3490077) (lf 1044919786012475414) (lf 3490077) (lf 3490077))) (node (node (lf 1400995) (lf 8855401020266358947884) (lf 1400995) (lf 1400995)) (node (lf 121509793849485) (lf 9298194954321929224270) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941731) (lf 1044959922079203408) (lf 1941731) (lf 1941731)) (node (lf 3391829) (lf 846777895350665272) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548869) (lf 3408215) (lf 999900282681540664) (lf 548869)) (node (lf 1417261) (lf 1144008871808548908) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 117653784674388) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056431) (lf 124809469722718) (lf 2056431) (lf 2056431))) (node (node (lf 13624270987) (lf 94566926155820) (lf 7231952429390097743908) (lf 13624270987)) (node (lf 12282388627) (lf 125351037190196) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 9298194966416557129828) (lf 1728595) (lf 1728595)) (node (lf 1085497268139327664) (lf 8560289126291302236172) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1237015) (lf 1035940073407561804) (lf 8191327254005001420868) (lf 1237015)) (node (lf 9224227823600260169882) (lf 8486529194683838267446) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16913244364) (lf 1044959918052671508) (lf 16913244364) (lf 16913244364)) (node (lf 729145) (lf 972862191840198676) (lf 729145) (lf 729145))) (node (node (lf 123156108083344) (lf 1144052852273938437) (lf 123156108083344) (lf 123156108083344)) (node (lf 918844288368394372) (lf 9371873843126332932172) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 59930430971941) (lf 1044959919126413348) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178789) (lf 990879889018322966) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3424613) (lf 120959433654340) (lf 1597587)) (node (lf 97318390243469) (lf 963870381587218484) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 1135030259721961556) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389501005) (lf 8191020978444014092300) (lf 8389501005) (lf 8389501005))) (node (node (lf 9731956875) (lf 126452763508788) (lf 8191201142220318539824) (lf 9731956875)) (node (lf 34638441930775) (lf 1135039055815114804) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106488855) (lf 1022408384273760268) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 720660612304338958) (lf 2023651) (lf 2023651))) (node (node (lf 2214797333) (lf 123151745449989) (lf 8560289168072744091736) (lf 2214797333)) (node (lf 138551150198956) (lf 8486421110491804434490) (lf 138551150198956) (lf 138551150198956)) (node (lf 8523604059) (lf 124805576867876) (lf 8523604059) (lf 8523604059)) (node (lf 1139548161054703804) (lf 990883187419037716) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 774711505958748292) (lf 7600878308063751618604) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8486430125394151096454) (lf 1026932871938129996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563297027211302) (lf 124809335144496) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326257) (lf 7010609507207108591638) (lf 3326257) (lf 3326257)))) (node (node (node (lf 581639) (lf 3424627) (lf 990883188224344096) (lf 581639)) (node (lf 16040468623) (lf 1144016568389681204) (lf 16040468623) (lf 16040468623)) (node (lf 8781587041621250719886) (lf 8486511197877514797142) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523751535) (lf 7010483400919983849484) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805715087) (lf 1035927978779656246) (lf 7969849224932702535736) (lf 10805715087)) (node (lf 100617327796375) (lf 8412634131997808754742) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 1022405085873045518) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566549) (lf 990879888481452046) (lf 8389566549) (lf 8389566549))) (node (node (lf 102264984453258) (lf 1135024762768031830) (lf 102264984453258) (lf 102264984453258)) (node (lf 12819341497) (lf 1144016568389894202) (lf 12819341497) (lf 12819341497)) (node (lf 53332690018337) (lf 124809066528856) (lf 53332690018337) (lf 53332690018337)) (node (lf 1040497) (lf 8560136008302017871892) (lf 1040497) (lf 1040497))) (node (node (lf 2751782949) (lf 8486340038001930223660) (lf 2751782949) (lf 2751782949)) (node (lf 14027399367) (lf 963883575726997582) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404901) (lf 1022421581634715708) (lf 132506789404901) (lf 132506789404901)) (node (lf 3473723) (lf 8560289131788860375062) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253509) (lf 3473789) (lf 990899680899006496) (lf 1253509)) (node (lf 16174686381) (lf 1135020364117164084) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353743) (lf 1080989262411497562) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913489) (lf 990895281510252556) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10403111059) (lf 963872583899070522) (lf 8191210156016643063868) (lf 10403111059)) (node (lf 1531963) (lf 1144014369366638646) (lf 1531963) (lf 1531963)) (node (lf 123159866687688) (lf 1022407285298987028) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986798647) (lf 693636815919431700) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228128783) (lf 1080989262411497479) (lf 4228128783) (lf 4228128783)) (node (lf 4765294659) (lf 9298167921729048674362) (lf 4765294659) (lf 4765294659)) (node (lf 123709890896033) (lf 1022435873407041568) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227913) (lf 720660612841209878) (lf 3227913) (lf 3227913))) (node (node (lf 15637749925) (lf 9371873825534146887724) (lf 15637749925) (lf 15637749925)) (node (lf 13893198019) (lf 1026933971449757774) (lf 13893198019) (lf 13893198019)) (node (lf 893003) (lf 124809335308356) (lf 893003) (lf 893003)) (node (lf 3440973) (lf 1044925283839049764) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539287) (lf 891816090647707708) (lf 77978150488493595035746308)) (node (lf 33538393350157) (lf 9371954890327439704108) (lf 33538393350157) (lf 33538393350157)) (node (lf 8117504253868195217548) (lf 1080981565829988436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859755) (lf 5903597691702104670220) (lf 1859755) (lf 1859755))) (node (node (lf 1155085) (lf 1026915281966759980) (lf 8191201135623248773156) (lf 1155085)) (node (lf 31339638579237) (lf 139646433181748) (lf 31339638579237) (lf 31339638579237)) (node (lf 6107586627) (lf 9372081021903331885156) (lf 6107586627) (lf 6107586627)) (node (lf 974947) (lf 7010429358823966933006) (lf 974947) (lf 974947))) (node (node (lf 118209782161559) (lf 1144026464598868044) (lf 990910678565584966) (lf 118209782161559)) (node (lf 68723570860085) (lf 8855473083357955145782) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690034767) (lf 828744801452490774) (lf 53332690034767) (lf 53332690034767)) (node (lf 1040507) (lf 6789122476433113088020) (lf 1040507) (lf 1040507))) (node (node (lf 11208532131) (lf 819749693805723692) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878649892996) (lf 1026932871938080844) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076771388835266596) (lf 1022424878693253158) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162407) (lf 6936714444521079078934) (lf 3162407) (lf 3162407)))) (node (node (node (lf 106501) (lf 3408231) (lf 120960238960720) (lf 106501)) (node (lf 130304812884109) (lf 1080963973643681844) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609573945543) (lf 1144039658134208596) (lf 122609573945543) (lf 122609573945543)) (node (lf 16980517101) (lf 990874390789013516) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187857) (lf 139646903238708) (lf 990910677089189936) (lf 1187857)) (node (lf 34638307581975) (lf 837769591886659638) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038389123694614) (lf 1022421578413490188) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056403) (lf 855768601125699598) (lf 2056403) (lf 2056403))) (node (node (lf 5972959257) (lf 131950321729620) (lf 5972959257) (lf 5972959257)) (node (lf 8523341883) (lf 7896134307331279798330) (lf 8523341883) (lf 8523341883)) (node (lf 8523604047) (lf 101165405331512) (lf 8523604047) (lf 8523604047)) (node (lf 2089087) (lf 8560081965106489327636) (lf 2089087) (lf 2089087))) (node (node (lf 1026915284316102788) (lf 8264961094718503436332) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1646665) (lf 8486511192379956658252) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 1022420481854636088) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506485) (lf 8560136009401529499670) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1630343) (lf 3252619) (lf 8560081971703559094304) (lf 1630343)) (node (lf 12819161231) (lf 112156226453556) (lf 12819161231) (lf 12819161231)) (node (lf 1712209) (lf 8486529212276024311894) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 6936714439023520940044) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879456909) (lf 1080963975187660854) (lf 990899682509619256) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 9371864823832450269238) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 1022418280012775438) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852433461) (lf 990888684574605326) (lf 7852433461) (lf 7852433461))) (node (node (lf 102264984453258) (lf 123154362794074) (lf 102264984453258) (lf 102264984453258)) (node (lf 12819308705) (lf 8855401027962940342330) (lf 12819308705) (lf 12819308705)) (node (lf 6510288977) (lf 124809469182046) (lf 6510288977) (lf 6510288977)) (node (lf 1024097) (lf 8191210134026410508308) (lf 1024097) (lf 1024097))) (node (node (lf 3288670245) (lf 918828887621337132) (lf 3288670245) (lf 3288670245)) (node (lf 14564270277) (lf 1035941170838667342) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404841) (lf 1022439173821022268) (lf 132506789404841) (lf 132506789404841)) (node (lf 3547567) (lf 855771900465889312) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384593) (lf 3441023) (lf 990906277968871456) (lf 1384593)) (node (lf 132503030833321) (lf 123151745450036) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178579145) (lf 1135033558256894042) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584161841) (lf 7969849200743446724620) (lf 7584161841) (lf 7584161841))) (node (node (lf 14161240211) (lf 1026922978548154426) (lf 7969885255928744820796) (lf 14161240211)) (node (lf 11585104751533025091626) (lf 8855401025763917086774) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1008925627905540248) (lf 1022418280415428628) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783927) (lf 7010438369321756573716) (lf 17114783927) (lf 17114783927))) (node (node (lf 6375530511) (lf 1144039658738401380) (lf 6375530511) (lf 6375530511)) (node (lf 13624729795) (lf 9371972912422530613306) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714764448) (lf 1044959918857977888) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227925) (lf 855768601662570518) (lf 3227925) (lf 3227925))) (node (node (lf 1400875) (lf 1026915279752036396) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386436) (lf 8412724217184495861838) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909387) (lf 1022435875957178438) (lf 909387) (lf 909387)) (node (lf 3440975) (lf 846773497304154160) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 999902481704796220) (lf 1138823)) (node (lf 90673421238059478307651620) (lf 9371972904725949218860) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898083468) (lf 125351037190228) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 8190993956846249820172) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835723) (lf 100064484048948) (lf 990910676283883556) (lf 112711552835723)) (node (lf 33538661720085) (lf 1144037459110920244) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972254741) (lf 9372081028500401651824) (lf 48933972254741) (lf 48933972254741)) (node (lf 811059) (lf 693636815516778510) (lf 811059) (lf 811059))) (node (node (lf 7896026202252887867526) (lf 1008919572671741957) (lf 990910679236673616) (lf 7896026202252887867526)) (node (lf 4094074925) (lf 9372026953419035902006) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 1022431474689376278) (lf 6510338135) (lf 6510338135)) (node (lf 2089211) (lf 990879888884105236) (lf 2089211) (lf 2089211))) (node (node (lf 8338730055520019054755) (lf 94564040212524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 1144026463994544204) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474179749) (lf 124809335062566) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309863) (lf 7674638250666331865110) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155205) (lf 3539303) (lf 999917874867585112) (lf 1155205)) (node (lf 8707709976289488486540) (lf 927843783054671924) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609573945487) (lf 1135039055815114836) (lf 122609573945487) (lf 122609573945487)) (node (lf 15906676941) (lf 828747003227209740) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957263) (lf 837769595309211702) (lf 8560289146082511536176) (lf 5435957263)) (node (lf 101717107957911) (lf 8486340043499488362550) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110881991) (lf 1022435872064864268) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 972862191437545486) (lf 1728691) (lf 1728691))) (node (node (lf 12416393367) (lf 139646903238740) (lf 12416393367) (lf 12416393367)) (node (lf 17114325179) (lf 8855364999165921312826) (lf 17114325179) (lf 17114325179)) (node (lf 140202699579599) (lf 124807321698366) (lf 140202699579599) (lf 140202699579599)) (node (lf 140203773386943) (lf 7969822183543728963604) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88859811120682653817520134) (lf 9297978762848117375020) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028807) (lf 8486529206778466173004) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243941) (lf 1022425979412856888) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506487) (lf 7969885235038023893014) (lf 3506487) (lf 3506487)))) (node (node (node (lf 335897) (lf 3449251) (lf 7010609512704666730528) (lf 335897)) (node (lf 1071961176731369614) (lf 1080976068271767604) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 101553310987325458780586000) (lf 9298239994716249522262) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1974511) (lf 7010555458514021908492) (lf 1974511) (lf 1974511))) (node (node (lf 14027202705) (lf 1144014369970962486) (lf 8560181064089500958776) (lf 14027202705)) (node (lf 1515577) (lf 9298086854736732602422) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 1022435872199081998) (lf 5973401685) (lf 5973401685)) (node (lf 1040503) (lf 8560136005003482988558) (lf 1040503) (lf 1040503))) (node (node (lf 4093911053) (lf 138547391594586) (lf 4093911053) (lf 4093911053)) (node (lf 12685025441) (lf 1026922976333479994) (lf 12685025441) (lf 12685025441)) (node (lf 123710025212121) (lf 1022408385615937568) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162371) (lf 7969930269934786052116) (lf 3162371) (lf 3162371))) (node (node (lf 7046832169) (lf 8855355984270085161004) (lf 7046832169) (lf 7046832169)) (node (lf 15638143177) (lf 963883575995449422) (lf 15638143177) (lf 15638143177)) (node (lf 1080992019110461608) (lf 972881979761164350) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3342661) (lf 120957017735200) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646761) (lf 3244417) (lf 8191327234213792120864) (lf 1646761)) (node (lf 16174686377) (lf 139646433132596) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353737) (lf 8486529217773582450784) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856721) (lf 8191237151226128269324) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3556974613) (lf 1135009369605242938) (lf 8191327249606954909756) (lf 3556974613)) (node (lf 105016045559963) (lf 1080963973643976758) (lf 105016045559963) (lf 105016045559963)) (node (lf 1558312547588464714) (lf 1022421578950361108) (lf 1558312547588464714) (lf 1558312547588464714)) (node (lf 1144050110474928310) (lf 8191029990041315360788) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1288081174635479062) (lf 1135039055815114757) (lf 1288081174635479062) (lf 1288081174635479062)) (node (lf 55530505150531) (lf 9298239979323086733370) (lf 55530505150531) (lf 55530505150531)) (node (lf 827491) (lf 1022420480512458788) (lf 827491) (lf 827491)) (node (lf 3326231) (lf 972862191974416406) (lf 3326231) (lf 3326231))) (node (node (lf 1417387) (lf 963864884297777196) (lf 1417387) (lf 1417387)) (node (lf 12249124497688531337228) (lf 8486529207877977800782) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 614443) (lf 1022435876628267088) (lf 614443) (lf 614443)) (node (lf 3293521) (lf 120958091477040) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1204363) (lf 3539291) (lf 972881983452151870) (lf 1204363)) (node (lf 97318390292621) (lf 9372080991117006307372) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523106831) (lf 139646433181780) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194605) (lf 6936642381429482881036) (lf 7584194605) (lf 7584194605))) (node (node (lf 918828891447050372) (lf 6040223749) (lf 990893084231794726) (lf 918828891447050372)) (node (lf 93091568025198314593222676) (lf 1144039658134208564) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 84671791390732) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 7305586271203111387150) (lf 2056437) (lf 2056437))) (node (node (lf 1677910037) (lf 1144027564110495822) (lf 1044956073788506192) (lf 1677910037)) (node (lf 12685107373) (lf 7896125300132025040954) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451415) (lf 1022439171270885398) (lf 69825364451415) (lf 69825364451415)) (node (lf 139104664527069) (lf 990882087907393556) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 55528894308389) (lf 1135001672419278892) (lf 55528894308389) (lf 55528894308389)) (node (lf 118211393151171) (lf 8486466156383682871372) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892455) (lf 1022424879364341808) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 7305739397988488773654) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1105927) (lf 3285391) (lf 1044957169676255326) (lf 1105927)) (node (lf 12819243175) (lf 1026922976333217844) (lf 12819243175) (lf 12819243175)) (node (lf 122609439662223) (lf 1080981565830021206) (lf 122609439662223) (lf 122609439662223)) (node (lf 15906480301) (lf 972862191303327756) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288604689) (lf 963870384741597238) (lf 990895284463042616) (lf 3288604689)) (node (lf 135802102669479) (lf 918834385179476022) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 1022398488803180558) (lf 135804250415255) (lf 135804250415255)) (node (lf 958565) (lf 6936696425724523053070) (lf 958565) (lf 958565))) (node (node (lf 14563877013) (lf 1008923973335646294) (lf 14563877013) (lf 14563877013)) (node (lf 12819325111) (lf 102260621869114) (lf 12819325111) (lf 12819325111)) (node (lf 139652943757518) (lf 114359544864848) (lf 139652943757518) (lf 139652943757518)) (node (lf 1148555359906676926) (lf 7010609506107596963860) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 15503515811) (lf 7896044227642150830124) (lf 15503515811) (lf 15503515811)) (node (lf 5973352521) (lf 9371981929517390020684) (lf 5973352521) (lf 5973352521)) (node (lf 7584161895) (lf 124809335210040) (lf 7584161895) (lf 7584161895)) (node (lf 3309881) (lf 990910675344359446) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1253511) (lf 3375485) (lf 7674701306558673305632) (lf 1253511)) (node (lf 1369121227708629008) (lf 113255738097716) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 123709085573325) (lf 1035951066443415642) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718415) (lf 8560081960708442816524) (lf 17114718415) (lf 17114718415))) (node (node (lf 10134659219) (lf 927843786880041018) (lf 8560262128882793775160) (lf 10134659219)) (node (lf 11511025036863824265240) (lf 1008906378532257846) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 5973385241) (lf 1022399588717477908) (lf 5973385241) (lf 5973385241)) (node (lf 8523800679) (lf 990906276760911886) (lf 8523800679) (lf 8523800679))) (node (node (lf 156134677839884) (lf 1144037459580928096) (lf 156134677839884) (lf 156134677839884)) (node (lf 104466222612640) (lf 1144016568389943354) (lf 104466222612640) (lf 104466222612640)) (node (lf 123710025179297) (lf 1022421579755667488) (lf 123710025179297) (lf 123710025179297)) (node (lf 3514795) (lf 8560262109091584475156) (lf 3514795) (lf 3514795))) (node (node (lf 12416524455) (lf 927836087278747692) (lf 12416524455) (lf 12416524455)) (node (lf 6107553867) (lf 8855401038958056620110) (lf 6107553867) (lf 6107553867)) (node (lf 1080992018976014504) (lf 1044959920871243838) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3260743) (lf 846766900234387492) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11476770955) (lf 819749699107340332) (lf 6789149506826970382372) (lf 11476770955)) (node (lf 3959857203) (lf 1080981565829988404) (lf 3959857203) (lf 3959857203)) (node (lf 8855378520966094717072) (lf 8855473106447699329120) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1085498367919587504) (lf 990910674673270796) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 83572884127876) (lf 112159112200268) (lf 7969885257028256448574) (lf 83572884127876)) (node (lf 9224227824150620029098) (lf 8486511180285328752694) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553499295948) (lf 1022435872601735188) (lf 138553499295948) (lf 138553499295948)) (node (lf 7986683961) (lf 828747003764080660) (lf 7986683961) (lf 7986683961))) (node (node (lf 794657) (lf 1144046255204073477) (lf 794657) (lf 794657)) (node (lf 97926090784102505085681668) (lf 7896134317226884448332) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859779) (lf 1022431475628900388) (lf 1859779) (lf 1859779)) (node (lf 3522845) (lf 7010483406417541988374) (lf 3522845) (lf 3522845))) (node (node (lf 1532075) (lf 1008900880974168108) (lf 1532075) (lf 1532075)) (node (lf 121510062301381) (lf 9371981930616901648462) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056429) (lf 120960775381080) (lf 2056429) (lf 2056429)) (node (lf 3424597) (lf 855785094605422648) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 286739) (lf 3424599) (lf 1044936278955327544) (lf 286739)) (node (lf 24741897609229) (lf 8412724198492798189612) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 1008923970718318676) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958091) (lf 127558584336488) (lf 1958091) (lf 1958091))) (node (node (lf 11476885643) (lf 94563637493767) (lf 990893084097576996) (lf 11476885643)) (node (lf 12550824099) (lf 126450683035700) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 9371981942711529554020) (lf 5839167571) (lf 5839167571)) (node (lf 958563) (lf 5534689832924518449166) (lf 958563) (lf 958563))) (node (node (lf 5838921751) (lf 1080976069815566412) (lf 8560289157077627813956) (lf 5838921751)) (node (lf 1548349) (lf 8855464076158700388406) (lf 1548349) (lf 1548349)) (node (lf 138553499295948) (lf 124804905746454) (lf 138553499295948) (lf 138553499295948)) (node (lf 7047159865) (lf 120956615032852) (lf 7047159865) (lf 7047159865))) (node (node (lf 2617548835) (lf 1144052852743716988) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 963882476215369804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139018789) (lf 1022413883576811558) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 8191075027137100775446) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 3457381) (lf 1044942876025094212) (lf 1597603)) (node (lf 103915728511117) (lf 100061598367796) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644899552838074382) (lf 1144037459110920276) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389500973) (lf 8559955859918876213260) (lf 8389500973) (lf 8389500973))) (node (node (lf 13892722831) (lf 131950321729588) (lf 7969849220534656024624) (lf 13892722831)) (node (lf 31339772698647) (lf 1144046255204073524) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641372183) (lf 1022413881831981068) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023635) (lf 792718206342397966) (lf 2023635) (lf 2023635))) (node (node (lf 3825410069) (lf 123154228576340) (lf 1044957174105440350) (lf 3825410069)) (node (lf 1564735) (lf 8855355991966666555450) (lf 1564735) (lf 1564735)) (node (lf 69825364418639) (lf 124805711085606) (lf 69825364418639) (lf 69825364418639)) (node (lf 1139548161054572732) (lf 7010555462912068419604) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8412490009117514285188) (lf 819749695819005996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 1035940071327088716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777063) (lf 1022439173015715888) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375413) (lf 7305757412386998288406) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1171591) (lf 3473779) (lf 7010555469509138186272) (lf 1171591)) (node (lf 12819194023) (lf 927853678659469364) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092566125297806) (lf 8855446079352376918102) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211023) (lf 990879888347234316) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879456911) (lf 1080963973643681797) (lf 990896383974686776) (lf 11879456911)) (node (lf 135802505322647) (lf 8486421108292781178934) (lf 135802505322647) (lf 135802505322647)) (node (lf 8191327264458147414166) (lf 1022407284896333838) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566517) (lf 8191075022739054264334) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403070090) (lf 1144031962022789206) (lf 10403070090) (lf 10403070090)) (node (lf 12819341489) (lf 963872580879171642) (lf 12819341489) (lf 12819341489)) (node (lf 6510338129) (lf 14765211747) (lf 6510338129) (lf 6510338129)) (node (lf 1040481) (lf 7674701299961603538964) (lf 1040481) (lf 1040481))) (node (node (lf 3288670247) (lf 8855274919476792344620) (lf 3288670247) (lf 3288670247)) (node (lf 14564270279) (lf 113255738146894) (lf 14564270279) (lf 14564270279)) (node (lf 128108608659657) (lf 1022424880169648188) (lf 128108608659657) (lf 128108608659657)) (node (lf 3506491) (lf 792721505682587680) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384581) (lf 3506557) (lf 7969885240535582031904) (lf 1384581)) (node (lf 1450153) (lf 1144027563506122804) (lf 1450153) (lf 1450153)) (node (lf 123709085573265) (lf 1135032458745249882) (lf 123709085573265) (lf 123709085573265)) (node (lf 7584210993) (lf 8191201122429109239820) (lf 7584210993) (lf 7584210993))) (node (node (lf 12013723795) (lf 102263507599418) (lf 8560145037491505184828) (lf 12013723795)) (node (lf 34638710399027) (lf 963870381855916086) (lf 34638710399027) (lf 34638710399027)) (node (lf 1008925627905540248) (lf 1022408384810631188) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986667575) (lf 5903633724897170210836) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375612431) (lf 1080989263955099748) (lf 6375612431) (lf 6375612431)) (node (lf 13356277955) (lf 9371954898024021098554) (lf 13356277955) (lf 13356277955)) (node (lf 123709622460577) (lf 124809335013408) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260681) (lf 792718206879268886) (lf 3260681) (lf 3260681))) (node (node (lf 12416589993) (lf 963864884029325356) (lf 12416589993) (lf 12416589993)) (node (lf 13893197963) (lf 1080977167783510094) (lf 13893197963) (lf 13893197963)) (node (lf 892971) (lf 1022439174357893188) (lf 892971) (lf 892971)) (node (lf 3457357) (lf 120957420388390) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3178841) (lf 936852086921494588) (lf 1138821)) (node (lf 33538124849165) (lf 8486529189186280128556) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707800064226900869260) (lf 1135024762163740756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056395) (lf 6493893502061884063756) (lf 2056395) (lf 2056395))) (node (node (lf 5167489035) (lf 1135001673023848492) (lf 7969849213937586257956) (lf 5167489035)) (node (lf 33538930286629) (lf 1035951066443415604) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107586579) (lf 9298240003512342544486) (lf 6107586579) (lf 6107586579)) (node (lf 974931) (lf 7674512145478718750734) (lf 974931) (lf 974931))) (node (node (lf 118209782145171) (lf 963883579015348302) (lf 8191327255104513048646) (lf 118209782145171)) (node (lf 4094124077) (lf 9298194941127789690934) (lf 4094124077) (lf 4094124077)) (node (lf 69825498701915) (lf 1022420479572934678) (lf 69825498701915) (lf 69825498701915)) (node (lf 1007707) (lf 7010483405318030360596) (lf 1007707) (lf 1007707))) (node (node (lf 11476967587) (lf 837764092583641132) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 1035940071327039564) (lf 1630279) (lf 1630279)) (node (lf 130307766132933) (lf 1022425978204897318) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211559) (lf 6936723451720333836310) (lf 3211559) (lf 3211559)))) (node (node (node (lf 172037) (lf 3424615) (lf 999913476821074000) (lf 172037)) (node (lf 6936768500368374268044) (lf 1135007169977434164) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967751) (lf 1080990361923141716) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177933) (lf 8191029985643268849676) (lf 16175177933) (lf 16175177933))) (node (node (lf 1140973581) (lf 139646432870407) (lf 8560262124484747264048) (lf 1140973581)) (node (lf 93696104730989123407855654) (lf 837769592289312822) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110882003) (lf 1022424876948422668) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056371) (lf 882790198889971726) (lf 2056371) (lf 2056371))) (node (node (lf 5973155865) (lf 131950455947348) (lf 5973155865) (lf 5973155865)) (node (lf 8523341879) (lf 927843783860142138) (lf 8523341879) (lf 8523341879)) (node (lf 123710025162959) (lf 124806919045176) (lf 123710025162959) (lf 123710025162959)) (node (lf 8523735135) (lf 6936804515414115024916) (lf 8523735135) (lf 8523735135))) (node (node (lf 1368103) (lf 8412535047308448284716) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 8855446073854818779212) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394278) (lf 855785090914435128) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522869) (lf 7969849206241004863510) (lf 3522869) (lf 3522869)))) (node (node (node (lf 204817) (lf 3375481) (lf 7010591498306157215776) (lf 204817)) (node (lf 855780697633505422) (lf 1008918473160097844) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 53331750412365) (lf 8855464093750886432854) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194343) (lf 990882087370522636) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940557) (lf 1135007170581987382) (lf 7969885253729721565240) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 927841584836886582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 1022424877082640398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549861) (lf 6936804512115580141582) (lf 16980549861) (lf 16980549861))) (node (node (lf 102264984453258) (lf 125353251864666) (lf 102264984453258) (lf 102264984453258)) (node (lf 12819243169) (lf 9298122885732774887482) (lf 12819243169) (lf 12819243169)) (node (lf 53332287299617) (lf 138003608715358) (lf 53332287299617) (lf 53332287299617)) (node (lf 8389533793) (lf 8560172037099036901396) (lf 8389533793) (lf 8389533793))) (node (node (lf 3825541157) (lf 7896125292435443646508) (lf 3825541157) (lf 3825541157)) (node (lf 15638012101) (lf 1080977167783460942) (lf 15638012101) (lf 15638012101)) (node (lf 132506789388489) (lf 1044959920737026108) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195205) (lf 882793498230161440) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1646737) (lf 3473791) (lf 8191291205416773091360) (lf 1646737)) (node (lf 11879686289) (lf 125351037141044) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353741) (lf 1135039055815114842) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129454063665) (lf 990896381021896716) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7748434236364146507923) (lf 1035930177802911802) (lf 8191246184813662093372) (lf 7748434236364146507923)) (node (lf 11585104750433446281258) (lf 9298122883533751631926) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 123159866572952) (lf 846758100450377748) (lf 123159866572952) (lf 123159866572952)) (node (lf 16577781975) (lf 7674521155976508391444) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375858199) (lf 1080990363466727526) (lf 6375858199) (lf 6375858199)) (node (lf 14161600707) (lf 8855473085556978401338) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714698912) (lf 1022408385884373028) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162391) (lf 882790199426842646) (lf 3162391) (lf 3162391))) (node (node (lf 3959791659) (lf 1080958476085788716) (lf 3959791659) (lf 3959791659)) (node (lf 12248998395249496195084) (lf 8855446074954330406990) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 909355) (lf 124809335324742) (lf 909355) (lf 909355)) (node (lf 3457359) (lf 855780696558911536) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 1044938477978583100) (lf 1204359)) (node (lf 90673421238059478307651596) (lf 9371981911925203976236) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1695823) (lf 126450683035732) (lf 1695823) (lf 1695823)) (node (lf 7584194661) (lf 693635715870916620) (lf 7584194661) (lf 7584194661))) (node (node (lf 112711552868493) (lf 102263507337268) (lf 999920074561929252) (lf 112711552868493)) (node (lf 93091568025198314593337380) (lf 1035953265466703924) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308436063486623812) (lf 1022395190134030348) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 679987) (lf 5903633721598635327502) (lf 679987) (lf 679987))) (node (node (lf 963870386017198214) (lf 1008919572671741959) (lf 8191327260602071187536) (lf 963870386017198214)) (node (lf 68723570810925) (lf 9372080996614564446262) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510338127) (lf 1022435872735952918) (lf 6510338127) (lf 6510338127)) (node (lf 2056379) (lf 8191075026037589147668) (lf 2056379) (lf 2056379))) (node (node (lf 1351717) (lf 1008900880973856812) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 963882476483821644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229124) (lf 1044959919260631078) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375405) (lf 8560081966206000955414) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1220741) (lf 3457387) (lf 1044953871141371992) (lf 1220741)) (node (lf 8707709974640019669132) (lf 102260219002932) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405666967695) (lf 1144046255204073556) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906676909) (lf 846761401736724492) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731789) (lf 918834388467810358) (lf 7010609525898806263864) (lf 2214731789)) (node (lf 105015777091751) (lf 8855274924974350483510) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653084887) (lf 124809334849548) (lf 135804653084887) (lf 135804653084887)) (node (lf 9224480056518695862450) (lf 120956614983694) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563877015) (lf 139646433132551) (lf 14563877015) (lf 14563877015)) (node (lf 1564855) (lf 9298086856935755857978) (lf 1564855) (lf 1564855)) (node (lf 123160269340878) (lf 138001461231678) (lf 123160269340878) (lf 123160269340878)) (node (lf 1148555360443678942) (lf 990893083023835156) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12282306727) (lf 9371765739143089799212) (lf 12282306727) (lf 12282306727)) (node (lf 5436416069) (lf 8855464088253328293964) (lf 5436416069) (lf 5436416069)) (node (lf 7047274597) (lf 1022431476971077688) (lf 7047274597) (lf 7047274597)) (node (lf 3522871) (lf 990900779739562006) (lf 3522871) (lf 3522871)))) (node (node (node (lf 598057) (lf 3473785) (lf 990895282852429856) (lf 598057)) (node (lf 1071961176731336846) (lf 1135019264605519924) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 101553901283135817486237712) (lf 9372026971011221946454) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114718439) (lf 7674638245168773726220) (lf 17114718439) (lf 17114718439))) (node (node (lf 1204243) (lf 918836587491065914) (lf 990906279579484216) (lf 1204243)) (node (lf 3825655861) (lf 9371873831031705026614) (lf 3825655861) (lf 3825655861)) (node (lf 48934106603545) (lf 124809334865934) (lf 48934106603545) (lf 48934106603545)) (node (lf 974951) (lf 990896381156114446) (lf 974951) (lf 974951))) (node (node (lf 4093812749) (lf 139646903238746) (lf 4093812749) (lf 4093812749)) (node (lf 12416589985) (lf 1035930175722438714) (lf 12416589985) (lf 12416589985)) (node (lf 123710025212113) (lf 1022413883174158368) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326211) (lf 990906277163565076) (lf 3326211) (lf 3326211))) (node (node (lf 7046897705) (lf 9371864818334892130348) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 8265105228598277226574) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 1022435875420307518) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162439) (lf 999887088542007328) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7379454317793767374980) (lf 3342721) (lf 8560262115688654241824) (lf 7379454317793767374980)) (node (lf 16174686353) (lf 117653784674356) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353681) (lf 8855464099248444571744) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057660081) (lf 990900779068473356) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5704458261) (lf 1135009369739460666) (lf 8560262131081817030716) (lf 5704458261)) (node (lf 103916399648923) (lf 1135007169977729078) (lf 103916399648923) (lf 103916399648923)) (node (lf 1558312547387064394) (lf 1022424877485293588) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 974953) (lf 8559964871516177481748) (lf 974953) (lf 974953))) (node (node (lf 1318945) (lf 1135039056419192944) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 9372026955618059157562) (lf 46734412161093) (lf 46734412161093)) (node (lf 843875) (lf 1022421580024102948) (lf 843875) (lf 843875)) (node (lf 3375389) (lf 120956615049238) (lf 3375389) (lf 3375389))) (node (node (lf 11611234467) (lf 8265105209906579554348) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301387) (lf 8855464089352839921742) (lf 121510062301387) (lf 121510062301387)) (node (lf 109412288176133264657432618) (lf 124809335406672) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3342673) (lf 999895884635029552) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 120959031001150) (lf 1335435)) (node (lf 95119232770189) (lf 837769590141796404) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232238784527) (lf 1026943867054456916) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389501029) (lf 7010429357724455305228) (lf 8389501029) (lf 8389501029))) (node (node (lf 918828891648401540) (lf 8926216244) (lf 7010609516003201613862) (lf 918828891648401540)) (node (lf 1499191) (lf 1080990361923141684) (lf 1499191) (lf 1499191)) (node (lf 48934106587159) (lf 124804905664524) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007267) (lf 7969669057857863204878) (lf 2007267) (lf 2007267))) (node (node (lf 2214797335) (lf 117656670355540) (lf 8560289163674697580624) (lf 2214797335)) (node (lf 16980091067) (lf 918836584605384762) (lf 16980091067) (lf 16980091067)) (node (lf 6376087639) (lf 1044959918186889238) (lf 6376087639) (lf 6376087639)) (node (lf 139104664395965) (lf 8560027921910960783380) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 55528894341157) (lf 1144008871808237612) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 8855401037858544992332) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273252903) (lf 1022425978875985968) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244337) (lf 7969822184643240591382) (lf 3244337) (lf 3244337)))) (node (node (node (lf 122887) (lf 3482023) (lf 6936714450018637217824) (lf 122887)) (node (lf 11879637135) (lf 1035930175722176564) (lf 11879637135) (lf 11879637135)) (node (lf 131406606491791) (lf 1135024762163773526) (lf 131406606491791) (lf 131406606491791)) (node (lf 9298240007367613317292) (lf 120956614967308) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5436088337) (lf 963870384875814966) (lf 8191201146618365050936) (lf 5436088337)) (node (lf 135802102669463) (lf 7896125297933001785398) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976631447) (lf 1022399588314824718) (lf 122609976631447) (lf 122609976631447)) (node (lf 958549) (lf 7010483402019495477262) (lf 958549) (lf 958549))) (node (node (lf 12416458905) (lf 1026938371845161046) (lf 12416458905) (lf 12416458905)) (node (lf 140200551866551) (lf 1008908577555513402) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843297) (lf 124808529657936) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 7969840197942238478356) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15503646887) (lf 837764094731173932) (lf 15503646887) (lf 15503646887)) (node (lf 7047094345) (lf 9298239989218691383372) (lf 7047094345) (lf 7047094345)) (node (lf 7584161893) (lf 120958628094008) (lf 7584161893) (lf 7584161893)) (node (lf 3359035) (lf 8191327228716233981974) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384583) (lf 3391869) (lf 990896382364074016) (lf 1384583)) (node (lf 1369155862660448272) (lf 1008919572671742004) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 132505178595533) (lf 1080987063388209242) (lf 132505178595533) (lf 132505178595533)) (node (lf 2089199) (lf 990893082486964236) (lf 2089199) (lf 2089199))) (node (node (lf 10403094675) (lf 102263507550266) (lf 999920075904106552) (lf 10403094675)) (node (lf 12416639145) (lf 1026920777310175286) (lf 12416639145) (lf 12416639145)) (node (lf 103971162662587912732344344) (lf 84672328261652) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523800663) (lf 990910674807488526) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214780943) (lf 1144037459715145824) (lf 2214780943) (lf 2214780943)) (node (lf 104466222547104) (lf 8412724206189379584058) (lf 104466222547104) (lf 104466222547104)) (node (lf 123710025113761) (lf 1022424878290599968) (lf 123710025113761) (lf 123710025113761)) (node (lf 3383707) (lf 999920073488187412) (lf 3383707) (lf 3383707))) (node (node (lf 15637749927) (lf 8265069181109560524844) (lf 15637749927) (lf 15637749927)) (node (lf 13893214411) (lf 9298122896727891165262) (lf 13893214411) (lf 13893214411)) (node (lf 909421) (lf 1022425980218163268) (lf 909421) (lf 909421)) (node (lf 3293511) (lf 972867689800990756) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13624254603) (lf 837764097616855084) (lf 990888686051000356) (lf 13624254603)) (node (lf 3959873587) (lf 1135024762163740724) (lf 3959873587) (lf 3959873587)) (node (lf 8855446076609906966672) (lf 9298240000213807661152) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8892402629997261095088) (lf 8191327223218675843084) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 83572884127876) (lf 112159246417996) (lf 990910678028714046) (lf 83572884127876)) (node (lf 9224227824150620029082) (lf 8855446061760190873654) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15034196172) (lf 120956211978260) (lf 15034196172) (lf 15034196172)) (node (lf 958553) (lf 846761402273595412) (lf 958553) (lf 958553))) (node (node (lf 6509830161) (lf 1144046255673950320) (lf 6509830161) (lf 6509830161)) (node (lf 97926681079912863791333380) (lf 927853679464792140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859747) (lf 1022435873675477028) (lf 1859747) (lf 1859747)) (node (lf 3408159) (lf 7305631311597431685142) (lf 3408159) (lf 3408159))) (node (node (lf 1400971) (lf 1026915279752085548) (lf 1400971) (lf 1400971)) (node (lf 114912724033677) (lf 9298239990318203011150) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941707) (lf 124809335472216) (lf 1941707) (lf 1941707)) (node (lf 3473749) (lf 936849887898239032) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 548883) (lf 3473751) (lf 855787293628678204) (lf 548883)) (node (lf 33538393350181) (lf 8855446056262632734764) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306960629901) (lf 1026938369496236116) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958059) (lf 1044959923018727518) (lf 1958059) (lf 1958059))) (node (node (lf 13624369291) (lf 963864887317676076) (lf 7010609514903689986084) (lf 13624369291)) (node (lf 12550824083) (lf 131948912263220) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 9298240002412830916708) (lf 6107603027) (lf 6107603027)) (node (lf 958547) (lf 693635716005134350) (lf 958547) (lf 958547))) (node (node (lf 84023517546404981246148614) (lf 1135019265209892940) (lf 7969930297422576746566) (lf 84023517546404981246148614)) (node (lf 33539064504365) (lf 9298185933928534933558) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 1022405086409916438) (lf 1826911) (lf 1826911)) (node (lf 13872483031964266987576) (lf 999883789604470804) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 2885984291) (lf 1144052852273938439) (lf 2885984291) (lf 2885984291)) (node (lf 1026930679425286276) (lf 112156226519116) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076773038304280644) (lf 1022418281623388198) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260709) (lf 8560009908611962896406) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 120959567872070) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 1008906378532012084) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858300615) (lf 1035953265466703956) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315497005) (lf 693636815382560780) (lf 7315497005) (lf 7315497005))) (node (node (lf 13892706443) (lf 138547391594548) (lf 990906279042613296) (lf 13892706443)) (node (lf 34638307680295) (lf 1144052852273938484) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038939215151174) (lf 1022418279878557708) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023603) (lf 828747003361427470) (lf 2023603) (lf 2023603))) (node (node (lf 5972893717) (lf 123151745449991) (lf 5972893717) (lf 5972893717)) (node (lf 4228341815) (lf 9371864826031473524794) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 124806382174256) (lf 6376054863) (lf 6376054863)) (node (lf 1139548160517701820) (lf 7674638249566820237332) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1026913085091496068) (lf 7896026213243641315372) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486466157489772093574) (lf 1080976068271882316) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805324288167) (lf 1044959919931719728) (lf 135805324288167) (lf 135805324288167)) (node (lf 3424565) (lf 7969840199041750106134) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1237127) (lf 3506547) (lf 7674638256163890004000) (lf 1237127)) (node (lf 11476983951) (lf 112155823800372) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092566125265038) (lf 9298167937122211463254) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735143) (lf 8191075021639542636556) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940559) (lf 1080963975053443126) (lf 8191210153817619808312) (lf 14026940559)) (node (lf 7010591510958326464662) (lf 8855355989767643299894) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 1022408384407977998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852564565) (lf 8560009904213916385294) (lf 7852564565) (lf 7852564565))) (node (node (lf 12483518610) (lf 1144031962157006934) (lf 12483518610) (lf 12483518610)) (node (lf 12819341473) (lf 8265105217603160948794) (lf 12819341473) (lf 12819341473)) (node (lf 53332689952801) (lf 15235514522) (lf 53332689952801) (lf 53332689952801)) (node (lf 8523751521) (lf 7969849205141493235732) (lf 8523751521) (lf 8523751521))) (node (node (lf 3825541159) (lf 9297996777246626889772) (lf 3825541159) (lf 3825541159)) (node (lf 15638012103) (lf 1008919572671791182) (lf 15638012103) (lf 15638012103)) (node (lf 128108608659625) (lf 1022431477239513148) (lf 128108608659625) (lf 128108608659625)) (node (lf 3522875) (lf 828750302701617184) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646725) (lf 3383707) (lf 990900780410650656) (lf 1646725)) (node (lf 1450129) (lf 117653516222516) (lf 1450129) (lf 1450129)) (node (lf 132505178595473) (lf 1144039658134208602) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856716849) (lf 8560136003903971360780) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161207443) (lf 102263641817146) (lf 990899682778054716) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 8265105215404137693238) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123159866687640) (lf 1022413882368851988) (lf 123159866687640) (lf 123159866687640)) (node (lf 17114783975) (lf 6124994653782087483412) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375858209) (lf 1135032459349426276) (lf 6375858209) (lf 6375858209)) (node (lf 13624713411) (lf 8486529196882861523002) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976714764496) (lf 138003474546720) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293449) (lf 828747003898298390) (lf 3293449) (lf 3293449))) (node (node (lf 15637815465) (lf 94564040474668) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 1135020364117262414) (lf 1679437) (lf 1679437)) (node (lf 909411) (lf 1044959921273897028) (lf 909411) (lf 909411)) (node (lf 3490125) (lf 999890387076890662) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 972880883940524092) (lf 1204357)) (node (lf 59926403915789) (lf 8855464070661142249516) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132620) (lf 1144031961552699476) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1663147) (lf 7674485122781442850828) (lf 1663147) (lf 1663147))) (node (node (lf 5167521805) (lf 1144008872278605868) (lf 8191210142822503530532) (lf 5167521805)) (node (lf 33538930286613) (lf 1080987063388209204) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134467) (lf 9372026979807314968678) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 990873291411587086) (lf 974899) (lf 974899))) (node (node (lf 819738705199775878) (lf 113258623877198) (lf 999920076843630662) (lf 819738705199775878)) (node (lf 68723570860077) (lf 9371981917422762115126) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338139) (lf 1022424877619511318) (lf 6510338139) (lf 6510338139)) (node (lf 1007675) (lf 7674566191972782178324) (lf 1007675) (lf 1007675))) (node (node (lf 12013838499) (lf 918828887084269612) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 1080976068271833164) (lf 56630687948871) (lf 56630687948871)) (node (lf 134705812644037) (lf 1022431475763118118) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227943) (lf 7969741119849947774998) (lf 3227943) (lf 3227943)))) (node (node (node (lf 303109) (lf 3457383) (lf 1044949473094860880) (lf 303109)) (node (lf 8707709976289488486564) (lf 1144014369366392884) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858267791) (lf 1135033558256894036) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177901) (lf 720660612170121228) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731791) (lf 139647037456436) (lf 999920075367235632) (lf 2214731791)) (node (lf 93696104730989123407855638) (lf 8264979114614571089974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 1022425976460066828) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 891797398144729102) (lf 1859795) (lf 1859795))) (node (node (lf 10268893333) (lf 138547391594580) (lf 10268893333) (lf 10268893333)) (node (lf 12819325111) (lf 8265069188806141919290) (lf 12819325111) (lf 12819325111)) (node (lf 140202833862871) (lf 124807187480636) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523604031) (lf 7010591491709087449108) (lf 8523604031) (lf 8523604031))) (node (node (lf 10846928731713944436742) (lf 8486322023603420708908) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5436416071) (lf 9298167931624653324364) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 1022421581366280248) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408183) (lf 990896381692985366) (lf 3408183) (lf 3408183)))) (node (node (node (lf 335889) (lf 3408249) (lf 7305739403486046912544) (lf 335889)) (node (lf 1071961176731369638) (lf 1026932871938015284) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62127843434573) (lf 8855473100950141190230) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114734831) (lf 8191093036038052151308) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879587985) (lf 1135007170716205110) (lf 990900782021263416) (lf 11879587985)) (node (lf 9076653869361651826838) (lf 8412643139197063512118) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 1022425976594284558) (lf 1777753) (lf 1777753)) (node (lf 16913440996) (lf 7010591488410552565774) (lf 16913440996) (lf 16913440996))) (node (node (lf 2214764557) (lf 131950321729626) (lf 2214764557) (lf 2214764557)) (node (lf 12685090993) (lf 9371909862027747311674) (lf 12685090993) (lf 12685090993)) (node (lf 6510288929) (lf 127558583795816) (lf 6510288929) (lf 6510288929)) (node (lf 925793) (lf 990900779605344276) (lf 925793) (lf 925793))) (node (node (lf 7046766629) (lf 918828888023990316) (lf 7046766629) (lf 7046766629)) (node (lf 14564335817) (lf 1135020364117213262) (lf 14564335817) (lf 14564335817)) (node (lf 132506789388457) (lf 1022424880303865918) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260741) (lf 936836693758705696) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1384601) (lf 3506559) (lf 8560226086891635212320) (lf 1384601)) (node (lf 16174686381) (lf 131948912214068) (lf 16174686381) (lf 16174686381)) (node (lf 123709085556881) (lf 1144046255204073562) (lf 123709085556881) (lf 123709085556881)) (node (lf 7583965233) (lf 8191210129628363997196) (lf 7583965233) (lf 7583965233))) (node (node (lf 1220629) (lf 1080966174076698682) (lf 8560181066288524214332) (lf 1220629)) (node (lf 11585104751532957909034) (lf 1008906378532306998) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696389844703002698) (lf 1022420479438716948) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16577781943) (lf 7969669061156398088212) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375858191) (lf 1144040758115811430) (lf 6375858191) (lf 6375858191)) (node (lf 8338874188302428700867) (lf 9298194943326812946490) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976446263456) (lf 1022413883442593828) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211543) (lf 891797398681600022) (lf 3211543) (lf 3211543))) (node (node (lf 3959775267) (lf 1135001672419541036) (lf 3959775267) (lf 3959775267)) (node (lf 12249124497688531386380) (lf 9298167932724164952142) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811083) (lf 1022439174492110918) (lf 811083) (lf 811083)) (node (lf 3490127) (lf 936845489851727920) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335431) (lf 3473755) (lf 882809990904578110) (lf 1335431)) (node (lf 90673421238057828838834188) (lf 9298239971626505338924) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232238784583) (lf 131948912263252) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389533805) (lf 6051198665889813790732) (lf 8389533805) (lf 8389533805))) (node (node (lf 774698310208405636) (lf 102263641554996) (lf 8560289139485441769508) (lf 774698310208405636)) (node (lf 93091568025198314593337364) (lf 1080989262411497524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308436063486623764) (lf 1022398488668962828) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 111830139851395718072385586) (lf 6936651389728249266190) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 963870385950048390) (lf 1135020364721520718) (lf 8560262142076933308496) (lf 963870385950048390)) (node (lf 8389107765) (lf 7600977394952135344186) (lf 8389107765) (lf 8389107765)) (node (lf 8523620447) (lf 120956346195990) (lf 8523620447) (lf 8523620447)) (node (lf 2072701) (lf 8560009907512451268628) (lf 2072701) (lf 2072701))) (node (node (lf 55528894275619) (lf 1026915279751774252) (lf 55528894275619) (lf 55528894275619)) (node (lf 118211393167559) (lf 8265105227498765598796) (lf 118211393167559) (lf 118211393167559)) (node (lf 9003074085041039229092) (lf 1022418282294476848) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440941) (lf 6936804516513626652694) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1351813) (lf 3506539) (lf 122060555894878) (lf 1351813)) (node (lf 8707709976289488437388) (lf 102260621656116) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609439694991) (lf 1144052852273938516) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980484301) (lf 855768600991481868) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288473613) (lf 927841587722567734) (lf 7231970454783723536440) (lf 3288473613)) (node (lf 105015777091735) (lf 9297996782744185028662) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110881943) (lf 1022439170599796748) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007157) (lf 999883789201817614) (lf 2007157) (lf 2007157))) (node (node (lf 10805780629) (lf 139647037456468) (lf 10805780629) (lf 10805780629)) (node (lf 17114325175) (lf 9371873833230728282170) (lf 17114325175) (lf 17114325175)) (node (lf 139653010940118) (lf 124807724351556) (lf 139653010940118) (lf 139653010940118)) (node (lf 1148555360443678910) (lf 8191183112428646236180) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 15503532199) (lf 7527109346167288709164) (lf 15503532199) (lf 15503532199)) (node (lf 5973286981) (lf 9371972922318135263308) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498697) (lf 1022435875017654328) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178809) (lf 990906277297782806) (lf 3178809) (lf 3178809)))) (node (node (node (lf 79791760605869320014184452) (lf 3187075) (lf 8191201133424225517600) (lf 79791760605869320014184452)) (node (lf 1071961176328683662) (lf 1144026463994478644) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 101553901350691461298454544) (lf 9372081014206750490710) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040911055) (lf 990888684440387596) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 918836587625283642) (lf 990910677626060856) (lf 1543675923)) (node (lf 3825639465) (lf 963870381587464246) (lf 3825639465) (lf 3825639465)) (node (lf 6510288983) (lf 1022439170734014478) (lf 6510288983) (lf 6510288983)) (node (lf 974935) (lf 8191210130727875624974) (lf 974935) (lf 974935))) (node (node (lf 156134677938196) (lf 139647037456474) (lf 156134677938196) (lf 156134677938196)) (node (lf 855787295642878112) (lf 1080966172667232314) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123710025212065) (lf 1022418281220735008) (lf 123710025212065) (lf 123710025212065)) (node (lf 3416479) (lf 8560226080294565445652) (lf 3416479) (lf 3416479))) (node (node (lf 11342766245) (lf 927836086876094508) (lf 11342766245) (lf 11342766245)) (node (lf 5302231115) (lf 8412679181188222074958) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 120959030550590) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3211591) (lf 1044923084815794208) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597722763) (lf 8926167047) (lf 999920074293493792) (lf 9597722763)) (node (lf 1466419) (lf 1008923970718318644) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966728) (lf 9298185957018279116896) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132506789224625) (lf 990906276626694156) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5704687637) (lf 1144016568860000314) (lf 999920076172542012) (lf 5704687637)) (node (lf 103916399583387) (lf 1144014369366687798) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696389844703002698) (lf 1022425976996937748) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 974937) (lf 720660612706992148) (lf 974937) (lf 974937))) (node (node (lf 270361) (lf 1135039055815114759) (lf 270361) (lf 270361)) (node (lf 55530505183301) (lf 9372080998813587701818) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876195) (lf 1022424878559035428) (lf 1876195) (lf 1876195)) (node (lf 3473693) (lf 999883789738688534) (lf 3473693) (lf 3473693))) (node (node (lf 12550774955) (lf 8412679162496524402732) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082829) (lf 8855473096552094679118) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958125) (lf 1022439175163199568) (lf 1958125) (lf 1958125)) (node (lf 3375445) (lf 1044931880908816432) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597579) (lf 3514795) (lf 999903581216423998) (lf 1597579)) (node (lf 103915460059277) (lf 918834384642424884) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232104501263) (lf 1035951066443415636) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315693645) (lf 7231790286609372577804) (lf 7315693645) (lf 7315693645))) (node (node (lf 1171471) (lf 6040223751) (lf 999920074696146982) (lf 1171471)) (node (lf 34638441930803) (lf 1135033558256894004) (lf 34638441930803) (lf 34638441930803)) (node (lf 52232775721031) (lf 1022405085738827788) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007251) (lf 990874390923231246) (lf 2007251) (lf 2007251))) (node (node (lf 3825410071) (lf 117656804573268) (lf 999920078051590232) (lf 3825410071)) (node (lf 139100906021037) (lf 8265060181606887161914) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364451407) (lf 124805308432416) (lf 69825364451407) (lf 69825364451407)) (node (lf 139104127525053) (lf 6789149498030877360148) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88253503491431971867082756) (lf 6863008545114027376684) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023109831) (lf 9298122895628379537484) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798918) (lf 1022431476434206768) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260721) (lf 990893083158052886) (lf 3260721) (lf 3260721)))) (node (node (node (lf 188423) (lf 3359091) (lf 7010501426313609642016) (lf 188423)) (node (lf 16040468647) (lf 1080966172666970164) (lf 16040468647) (lf 16040468647)) (node (lf 8781650092566125297862) (lf 1144031961552732246) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 999883789067599884) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 100064484343862) (lf 8560136028093227171896) (lf 5436219409)) (node (lf 105015642841255) (lf 918834385582129206) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976533143) (lf 124804905680910) (lf 122609976533143) (lf 122609976533143)) (node (lf 958517) (lf 7674566188674247294990) (lf 958517) (lf 958517))) (node (node (lf 14563942553) (lf 1035945571099918422) (lf 14563942553) (lf 14563942553)) (node (lf 17114325179) (lf 1035930175722389562) (lf 17114325179) (lf 17114325179)) (node (lf 53332690018385) (lf 138002669191248) (lf 53332690018385) (lf 53332690018385)) (node (lf 1040509) (lf 990895282047123476) (lf 1040509) (lf 1040509))) (node (node (lf 8486322021408760414342) (lf 8264979109117012951084) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047159881) (lf 9372026965513663807564) (lf 7047159881) (lf 7047159881)) (node (lf 7047258185) (lf 1022439173552586808) (lf 7047258185) (lf 7047258185)) (node (lf 3391803) (lf 8560262110191096102934) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646727) (lf 3416479) (lf 8191210140623480274976) (lf 1646727)) (node (lf 11216124826914660876304) (lf 1026933971449659444) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085573321) (lf 1135030259721961562) (lf 123709085573321) (lf 123709085573321)) (node (lf 1958095) (lf 8191183108030599725068) (lf 1958095) (lf 1958095))) (node (node (lf 12013707411) (lf 102263641767994) (lf 8560289150480558047288) (lf 12013707411)) (node (lf 12416639129) (lf 1035927976699134006) (lf 12416639129) (lf 12416639129)) (node (lf 123709622509769) (lf 124804905730068) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800631) (lf 8191327224318187470862) (lf 8523800631) (lf 8523800631))) (node (node (lf 4228128791) (lf 1035953267547095140) (lf 4228128791) (lf 4228128791)) (node (lf 104465954111648) (lf 8486511182484352008250) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709890961617) (lf 1022425977802244128) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178761) (lf 1044956069761974292) (lf 3178761) (lf 3178761))) (node (node (lf 11879653541) (lf 8412643133699505373228) (lf 11879653541) (lf 11879653541)) (node (lf 13758980291) (lf 9371909873022863589454) (lf 13758980291) (lf 13758980291)) (node (lf 893027) (lf 1022431477776384068) (lf 893027) (lf 893027)) (node (lf 3342663) (lf 120957286170660) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10403045515) (lf 918828890909671468) (lf 8191147092427720228900) (lf 10403045515)) (node (lf 12550856883) (lf 1144031961552699444) (lf 12550856883) (lf 12550856883)) (node (lf 8855446076609906933904) (lf 9372026976508780085344) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1085498367919390896) (lf 999920072951316492) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10000416900) (lf 963882479503720524) (lf 8560262132181328658494) (lf 10000416900)) (node (lf 9224227824150619963546) (lf 9298167919530025418806) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16913268957) (lf 124809334915092) (lf 16913268957) (lf 16913268957)) (node (lf 860249) (lf 855768601528352788) (lf 860249) (lf 860249))) (node (node (lf 15100813465) (lf 1144046255204073479) (lf 15100813465) (lf 15100813465)) (node (lf 97926681115941660810297348) (lf 8855365009061525962828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 124809335046180) (lf 1876069) (lf 1876069)) (node (lf 3473695) (lf 7674566193072293806102) (lf 3473695) (lf 3473695))) (node (node (lf 12550758563) (lf 1080958476085837868) (lf 12550758563) (lf 12550758563)) (node (lf 130306960662733) (lf 9372026966613175435342) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941675) (lf 1022439175700070488) (lf 1941675) (lf 1941675)) (node (lf 3490133) (lf 972878684917268536) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p36049 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39b67368f49029e417294ec14f1c794a6e32883dd08894a667ae814f1cfd4a5e023804905a14a561bc9022a527004c00a8144a523194422e867e88cf1944233867e8f7b09bc11b475d8eba1ef238cc7090e314a3e13781f704614a363d48799907a1e62945c3db22614a263288463088d4a1e32884630cfd4a16326867aa507122428d84f08fdb20f43f652819f9249fe0a78e34a4fb33cc655814f1ab549ee2b28182a4f30a54412c825107a1ea293bc033006e098c0f982308f2f084c41188530f2d49d6303867ea2bf457c34b52738a5a15ba938c19d1ae549be0e18d94a4db19442318678a4d7193c39b5269865e0b2a933c65323ad20b641688530fd5499641e8824a4c7191c2cf476390961d8c02b526188ae48fe91f8056a483015c920819ea4bf208c4298860a4bb04cc03a476d90ae1db2924c13d2491210642f88410d2d496e4ce925986162722286d2590a12142c2868bdea4b349645f885191891496628d851f17a9495e5f085251871495623a8074a4a701140248250a4a30384127524f8db61b8c58a47b190a61ec2926c6c91087214c4218696a46749349198c3ca49b146c2928be6a37f1b6c32384c9098e141c1c68731237e167a8dbc6e1094e46dc2cf524b827e49260678074a48f034403a52458cee0d82921c7f7092d49063c287608ecb015c3b2880ea47f1d8c42587f0a47b0d3c33d523b92d225ac03a5239818e01d291bc14100e948d6134835e82931c540a3c1490036051a919c51f17b909d613a827300e948c6131922f8ca6094a916c11f025a12a227bc2eb244a13da915c2d10592038c0998110a453072c0cf43e1850e0a141f051dd8e2619748ee52278e1a09f417784f1244b1f1c3e5881aa4471c4c37386550e6d47e68fc8736900b214c402516f8e1e45ba910c7cb0f8d487e130824ea43b0984129482f907a20ba8d9c5f523661f0a899c70f2265486e8aa885aa433122428484eea42f1c3c28784f2a41f1c5490751b98aea46e290ac0c50151484e1c7859ea4231c5418e81fb0662483e17d86a10e4548363158722a41702441bc83f0a41312fc16852078e2a09fc1978302a40b11742215203879a01d28a6c7150e4a1c9c350914ca4031d9402b47bb903a1eea8ffc489095147f62d485d68ebb1d743ca51fb8c5a19e2265c7150c9e132a8fcc6a705f547de09e82e0a3eb194c33f5141863a450241ac8350be947ce3278734a2831c5439387250bfe1a848a0485d8ca6093a3abc75710b9475638a81fb23a947c60fd86109023219c40851ef80da01c40c151378e2a1c8c3509136a3db0e7c89451eb8c56194433c51e98c9e1cea273c0e3022d138e271807109cd479e38a84cb86661cea262c4cb0d4a13128f2c6510c21478e1f283e3004d168e2ba85a2a3c315e432b839f0dda16ba8efc6e90e69477619f8736a3b70d0439b51d983ba075c2cb51d784d219ea8eac33105fd206640c912d22d1474e137867a8eb71d6c40c51d190be204a1f0c3e107be009a23ec47d1025473e0118144a39b16cc2d051bfa37e21aa8e5c57b0afa009a3f2c83d0fc9451627c9144a393186c22791c787ae02441f751878c76461a8e2c6330c21470e2bb86cd0c62165a8e0c1fb04a546fe429882ca37b181c301831d05f546ee190916aa3730e3c2d151b7905e20f440351b58bea205c8d9c83d106946c6137822ea35f04d408751ad89de46ae1f791a99022219c3f050b38cde19a485951a79022219c42d51a58cb206fa8d1c65922f146864cc899d0e82266a3b2c83b0ec9467e14186b501ce0b2a8cec3650745038601b81d70316069a04bc033044a025a06fc0e101be1ad28cdc10f0de204428ccc07d03fa18428cbc035020144a63779128a32b0f0c216847aa3271a9c35984c2a32312b425a86b4a31f152c3378456a31b00d409c8074a317062c0d1436b80960dac1ee83a0a31307640eb822ea30f1c540fb8610a30b195c1ee8610a30701240ed807481f7037409c80faa303012c1e38074a0df19ac337906ea2ff037407d517da2f6026431d822ea2f700cc04b478590b21e12008c049002145e60eb8049031606fa8bbc04903b600460df801100e91f5642b87d4a2eb11a403a51738e121ef43e2875d0eb6216c40c84f109e61a1c2f18718a2e3197419c8736a2971c3c1ec914b0eba1ef4408916f85da1a5427a514b8eea1f848a58158a2db07dc11a822f060201e406580988eb306741898758a2d71c4431886cd0e4545a638586df065a1cc28b3c3d100e945968b1871910b61d743de883f05ce17c434b51638bbe17948b0c69705ce457e42188530f81457606d80fea2b71c2c1959143227a1cc23acc3790d8e02442b9858b10461d643cb87e3227617cc1f8515980d2139241bc7e70bea1d6c41b51578cbe11228aac8670f7911f63ab886888ef11dc036847ca2a71c540fb831b05fd44ee313913aa2a318e41908232a29f03dc24b514d8bfe0bea8a5c55107dd452631b84fc8b2b15dc2ca51478de21ad28a2c6370e4d450e385832b061a07b4175514186620bea89fc313033a03dc78c513d90d21efe42f87bea277024410b51398e8a323a89bc1fb05f544d61e685d8a26709f417651318e1a121c277512f8e1a0baa896c75b10dd44ae0488158a25315e432c81bd0b5d449e375873c8ba714441eb838f084117462e880730ba5) (ReplayFast.packedGroup 6 0x4bce2918af2a583116c1ee843ea15b174c9798b1116161b5428388cb118e2bcc97a8b130c8e4bc497c873110da21ac434882f100a474497e8aeb0a7612249608b0b0c8e116c31b90aca5fb141c29692fb95a24a2c57052f9864a0cac1ac92f7863a2ad297ac507161614c42978ad1074e2bac324838f09122bac57084e909a6458c38090cca5e72c2c46588c70e7e2c4c298852f06724bc456883a715d60d7c1c7855b0aae433c381910aa5834b0456352f184ce099403a45d38ba64baa40fc3d9103d4bbe2d8838d10894bb632e91dea5d72bf4974c74525cf2c4c972c33925bb197439d52db8cba1cd2895c17b2255174e2e98afd25b64b7429b52e3892a1ffc41352dd95fa174c96d8aeb15e61224275874b09ae2c448b8869925af2bcc57e92d715c21af496e8ac725c346b440a87fb092a0de4582863125bf13f439052dd95c218dc391831d028e28ac8cb80f71e054b6e29992b28ba72bf42e992b38e8a2c4a2e9cb0b15a2192457e92d725b22bac1d3838f09d6135c86687012566458a226c44d0ba54b663749170a5af141c28b85130a2a2c4c57592c715a14b5618e916aa5a72ad4968c27b10854b3e43491d1259b46b457052cb8fda205a964c6370e454b1e32d91dea2471c0489152c5896613aa961c48925830f6427752bf8cb614c439a52bd83be06aa958c1e70ba94abe1ed84eea51f1254941c7fb102949fe1ec84f2a4c71d843d0825ea493030c03a522d898a130c248810ea4570de42c35229819e060a869caeb161614c41d38ad115e60e3c24490d30e06458a913c1e70bb1486632d87348fd71fac40284a688831814220521386ca0e928fcc27b1086205427850ad95d614a458586e10aea476c85686cd10a6445e2da8b04a1b71d4c3aa50ad95d614a458586e1118a476c3668ae10ba22c1427484850b6a134c3a290db215a458c88b81d1245a462a8edc723237f0c741908ab522b626c28dbc4f9158e2b8457991ad87b244c28c7c70b237d462e02192b0a2fb010c95744f78e1e13da8b7c70d235945b638a916ca2cb1c248b251638aea46da43ac3d922dd219e193922690bf4a5c9154859806e462a42bc03322f917862f0916290a71b8490948518e2647e2425c3bb231d174e32485d290931c4c8ed484782a249fa422c57524c51ef631787bc907f18bc947483d83ca492241dc70b2505207e3869218900300bc914410180660402175c70f05d5161e2b985868b3f15d42cf41a1805e06820cfc02f033d0df6018837c86f700c41bd437f80620dfa083c03f020d03e601680f8836301040d841b3808206ca0d7c041035d0e4e0218392872b010c1ca439180860e422d0c5750b411fe642f87f88ecf219c3b347db90ce20023e7c83b0f9d1e4641d87908f0f20ec3c3479f90761e7a3ecc83b0fb51e3e425878e8ed7212c3b547cb90961f623dac7cb0f691eb63e587ac8f031f2c3c0477b8f961dea404c81f10111ffe40f87fe8fcf207c3f34779903e1de241ac83d1069208e42988508f4f214c3d347fb90a61fea3e9c85310451f263e487d28feb1f243fa481d8f9221d23efc7c90fbd1e8640e87a08f2720743c94789903a1e223e6c8590f991d4e42b87528f17215c3c5469790921a5a41cc8470d2d1da642286968ecf20fc34b45f5907217d202bc76900ad1d863b380568ebf1d8402b47558ebe015a005c75500154aee1bc861f0d8e0fc40458235032a162a3e3c7c70f964ae64388730a39b19042ba91cca56f148c19582e90d2a1c2c17585f30d1e17b439888691027217c40984ee85cf1c3c17342ef8e1e0bba174c70f05d10bb638782ec8e631c2c39844f38e1a13ca277c70d09dd13c638684f089eb1c3427a45898ae616222c5c5730b151d663138758a5530114954529f8c5e4a7a8d7c047235d49ae389926aa42b011490a529b88ba4a6a948c62d252148c60f99230a3d31c4c8f4520d8e2248328f9c71323e5479e32e91e6a3bf1c4c8ef519b808e466a8d2c0492349025e0658096a3b315dc8ec519d80964672273c04709cd4516388914481f700d407d517f806a45fa8b8c71322e106fe02481be874b012c1d243a980960ea21d1c04b07450e8602583a0874f012c1d347398e261ce239bc7130e6d1cee389873a8e6b1c4c39a473d8e261cf2893c713224d069601b81a486071c5418147258e221c9204dc033013502660198098832715f40c9436f8af60dba07fc03501fd16be2bc85aea2bb00d48ae4111808e0442089c0470225045e0238116822b011c08a40a9808a02a204ec033013903f601a80fc821f011c08745978aee165a2d6c5790b5916ae2bc85aa834700dc0d141ab806e06aa0d3c037034d06a601b81a8870b00e41c2438380720e0a1c4c03907110e1e01c8386871700e41c542fb8e2a0bea17ec71505f90bfe38a82fe86031c5418045998aee1662394c7110e511c9e38887268e471c4439147218e221c82955c04525554a9638492a4a5431c2495052778c5e49da95ac333028d4ace2428ae08ea71d4c00552b1817e4abe1d792608107020c308436d874a15ec1b686b4a55b182c10081ff0d6a44b62478491004d1fbe385864b08461cc489687eea557031c21492a9810602a2953c1fb0676094a952c70d0e1e2d62109c621033a084a951c5170a46317a950c70d0e1631c294fc27108cd3d2683185852081)) (q (ReplayFast.packedGroup 6 0x231622f84cf078a0f4c21f8ae107ba4c22253c0a121f64c4a1cbcb0b0daa0e9c8db80a108be43ec03892c7072e137c589922d0c8e1cfc34c8b1123b617dc2fe843e814346dc58588c511922b4429092eb15d6129c0508b10a5d72c2c56886d50a4219242ba92eb16224c1498c8b12a60b43ec97652eba1f61cfc9768b12a5d30c5c38c51b795fa43ec97447c986f61f2402b44a7871e192437085750912062442985b5160a46dc40a880515c2134c25352e78c621b3439052d78d76161a966c6130c6e161c1bc8ac6a1f7141c58590fb1626191c36d87450e7e2bf45888ae10d7a4b342968af315d612248dfc4d3237e4b468a2916b158e174c58252cd8a0e2c4c36d864715c215d4568930315e50e0631983810b2944464208868a1f7141c58590fb0a5e14c45758af315a21b84244881387b619241c781890b3e1bfc2538813100543ee2838afd25b21d2c58890fb0cb62bac57984890e1a2bf426b8b0b0dc20e9c038857515c2138c35e92d70d321cdc515833323f22ad2882c75b107143ee28383a700e601c45858ad105c22bac1c7864915fa1d2c58884d715c2138c24291630b621c042da90cd160a0f04465c63126091fa68b58723160a18dc3638ac70ba70de494743a78ba6109446587e91616441457592e716161b542e9842511961fa487d87e926222c2c2e987e9119610948828aeb15a20e9c1c791110dfe4c8c8865105a20a45de97692cca20b1b5497690fb9626191c39f8b11237e2b848a2916b158e2c141c585b506f2441283ac0e31f7f04cc08748cb8fd24baa2eac44b084113560f485d4884b07a42ec40a181422b820c4c3db0912204c41540a1871e19241ed84890e1a1b842ba86c32262205c40a87ed105e201442184250842214c2d184a701420ef40e4818909aa1d843c981ae8fd32c2c2e9907526362bac37085070aea1fa458986470e7e2c4487d8af309124c8c57084d30d7a232c037813d0266176451592d11f7e16d458286310d9a476a465c8c711964bc432f84891616191c37085750d7a4c848bb8a2b25a2093c0f981fb13622ad418387c6a1f72c4c3238aeb0dc2141c568838f15c2134c24284a722c6200c2da91d1236e2c123f4c5d320ea4c6c5758b0b0a622bcc56883a709120e3c991932f265a04cc3f4833921f6134c57050fb9f6605a487d532f80d607940ed83390cba093c12a81fd01514cb658588cb118e1fa404f83390cba4bc4995c25304aa07e40df47e98a622b443248af307b6141c21288130fd14ca624484d322624c9e2539325900a2052991c14109d14c86990886923a220ea990c6470dc2232c4638731064a0cac55a865f25e202948e0531f8bc61c6298ec7a10ec14b46385832506621cc455a92d110d54c6e2838b0b0aea14b42978ad116262bcc32486db0e7e2c4498cd30315c14c3e09c80fca6071c2c35e928b090e205440d875b10864884437827721a61cc4192832b156a4bde0fd82faa20f4c3427947c786561f1c95b50758ba62c2c57e930f00de04f40998141220e17643a5874516222c4c2998aeb09ae0ce47df85b5160a45ac18e814702f63f427dfd0751f7e057c87f51078ba64c3c0a0813d00d22bf45858ad108fe4c0c57583a7071e135c97b9106a61f2bf4983874b0e8a2c44589853309d64c3c98ac69922e14c3e5758af309122bf426b92d6a60f4c0c29a52f78aa2152c832511781be03f2827c7610f4209722e9d117209e174c97b8aeb25cf14a497352f7a58e4b369798b128ba7445c82793070ba601bc58592cd15d61b842ec90df224604fc57084850d7a4c545889301158e4c3c90c8b130c8e4bdc398886d10d249948e891b7160a4c5e2da922b8c3e48aa987c699261e2bca98ad04f222e4c4e39f8b132623196c19c873aa1bf1c0c37f90dea247448c86c530f899e04fc9808ae126132b1c35e9309251f4a3c8d6530188b64bf627c856ca59f037407f52cd961613849638b130daa191c39f8b1102fe15bc97b845b0e622b1c9678af2a22f445c568852115e5445e2e9806f260e413c2ec8ad11616445c57583a7071e43443809110a22f01a427092ed16261cfc588817f0ade15ac27c847aa09f141c98385d300de2c2c2ec86d5209e14c45898af30c8e1cfc588817f25ee1cc443491d10f7e434c8a292cca1a70c1418e9300a09f2c2c36a85070aea2b4432492fd15d60e9c8278b130e7e2c440bf92f70e6221b4434882f23a2214c8db9116a09f2c2c575838f0c921b5428390d315e61bfc380848907b6129c8668807027e04d43f6904f1f36057421252fd8daa141c2978b1315e61cfc588817f25ee1cc443491d125f94bde192832b25ee0d6a986d1a70e314c2e3128718a60f4c0c57e85d300de17643a28b1322e21a645758af309122bf43a58b1109ae2b8427186bd260e2b1c40f88150ff61254984c37106f22c143188594a60f18dc391831d028e3ffe7ff870120690bc6182832503d60bc48978ab48edb041c3b68754a60b1b342ca530395fa1d1496c8b12a6034adc55a51b78d9a18c48db8720a5ff18dc39052fb80fe485297cc07f015142b62fe87208ba742b457985d30a46147458992ed15d5174e5798b0b0daa42b42e988cb118e4b9458986470e7e2c4497892f90e6221a48e892fb25ea4b369668ac6a5eb197c22d84f907ba451431b84450642103c05380a522f5) (q (ReplayFast.packedGroup 6 0x43863ad8865102a1c3436184870e32177c312884321c20c6c983c73f1431438619786f721c145ce197827f060a4bda254d37309524d8429989f9a65e13c2343c48909e112a614e868710364884254832704fa0ba4177830503da45ac8b886990dd21c8c31b863913a627e4507922d13d912a640a8805053a1a1c98293070a6614c45a581050dca12248b984a8a60f2054402829d0d0e4c14983852f16822d2c99793758dca4d4a983d2d90a694c16199831d260a4c1c391537381424dc63759170a6df1b54421536d83e6094a9b5c1f30c214da60ce8294a6cf121c278536586f2162a9b0c4f109e6121c1ed8bcc85eb0bd435a486784fa0c9c433535f87b2485a371c0a10dc61a1c9728c9318da1c34619911115451b8e34386e326be4d829b1d1e30c214d860508b57064e051c80f833926254d7e371868723ce4c4a3f9c7a10fe54d66547911118411b8e39f935901421b6461a84870e121b8a9aec45b07ba2ad632b8ab4a6b717bc27753498d8a18949a453598d0e4b929abc077004d45ce26b8b608d0f028415892a10d0e45cc6368c9318a6122441d8aa304f21afc9a65173856245cc989c73f18dd45ce15886870a764a84050917326ad461e5c7911114a545ce8c39313220a45cc95b8b4b147e122441d86c52699461e281932f07ba13c43ad886510de45a42ee863f0c8e4ba454e8a6f0af21b0c8c392f30e314d5e62a84890dca1b8e27888150eb62194371468785621a1c637873f18d94d56198826106b94ba636292e88d0f13fc29682b101421a1c6498bfd0b460f6c9a8c86923a213ca343c4ff0a5a0ac405093510d0e121c9aa875b179a0f6c279535590ca21bc61a91690b4617749748a60a6a34a8405084f1102a1d6c432886f0db24d442d186e2a6a31cfc5ff46e3a6a22a922d1c64b22d10ac627f8553014214bc29885a318da314c5fe81050dca12241ed84ef102a1ec440284ab071a0e3c64686e7244619542d78325066606b45b9827d0561168e05086e31876041437285a316ae09f4193814706220ba43e087b1055e0ce4418c7032035168e372810517ca0ccc9118c690c920e3c9aa85a3106220242558485182d4d5619981ad0cba45c40fd86a704ae093c97d83028dc71b8c0505353820a4cd626984a8a20b09f499a46e38dc61b6438486b9265e13c440a8805220a2d045a5810509a647fa371d32f0666488c37184f0989f188c98646e38dc61c2440a875b100a2194627935184f21b1442185df25d1313e3718a6114f62a74082838f09551b8e37186e5189d4d3e097810e90cf206c3ad922110de0bbc2f691689033219c27885ed1031444624386df04f21b2c9a684ef0bd617bc8889168a69b1b7c40a875b108621bc2f39168a6971bb42d65349862a1c629a3c5750dc6210a9a2c31715494d0e1938b74a6831d2c39f8c7ea67f07b41879132a20b09f4882533d822e139c07282fca6771d9c42d533980e601bc27653378e962d8299ac279147d4cce08291fea20b219c27885f122094cc63078232a65f12242438c0aa65b041437291fea64709f41745321a2e60ba298dc13502294c669898aa306122dca989c317062228fa988c7ad0d2d4c26035806f03054c1e2fb85ff10a14c1634c86a10e6e181c17d52ff8cba07ec42852f3a5e60c5c1898a16a5e72a8c18c8998a5a701b41c2523fa34e13ca8bbc069090143ee17981469f7b3ef40ae8edea1a704c40874aeb862e4bfa568c27b05d928ae0f682ea8fd3197c308445583ee0bea1d3d23f08a90bc603d917a8143028417884d116260e9c294917715d50e9e1d38a2b01420bc457986b70d3e1a642688b1325a62c443668ae1160a43ec56887e9099e134c575839f09851fa624385d325ea2b1a1d3c0a105e2134458992f31456028417884d116264c145888af324322b1c5708487235a205c40d92652442434c8b587230fd22c1437f83a6a60b028417892d389a24c1a968c865236f1de40ac4ab5873e10fa515cafd01420bc426892b286d30da41c144d18dce195439a42f1814246dc17886b70a0e2ad457e85310a5a2c4c5798aeb0e161b74244873f16221b345158ae1160a134c96884d10ae60c7496987c0a3f30cc497b4ab58d6e141c3a58b110d9a28ac58287450ae62c4c911853306662bac5798ab509121b5c38691f8a5c31f2c3f842f1a36e4c1458882f10a6214b45898af315d62b84283883b10364884268c4890d7a134c86992d085e32bf405091b725662b8457e93051622195c2838579244614cc5758af3091213443f482f10d7a2b1c57092e115e50bc638883dd0c6e184417887c50eb613c2982d3050a624c1e39f8b12a60b1d2c57e530382f64bfe07b8156a5d703dc18b84990e321ffc43247fd86f212541f587e50ff946de05091b7094e14ea966c809107148b635d848909a6174a90cc4f925fd476e1e985aaa37f195437385af0b5607742ed51b7a60e14bc5898af315a2141c87dc64b0da61cfc5888ae125164c0c40d857324422c14869916a96170cc417d48c98396413a051c1fd0146094a462d225256d129e19c9222874f1b1c96643978cbe10fa050caf321f602841cb851d0a462bac9638b12872f2bcc05091b716161b541cb8aeb0912129c58883a71626191c57086bd237d0e9e24483a7236e117c87d865b24321cec34c88c50ade2b8426983470fd1) (ReplayFast.packedGroup 6 0x4fc60c68610a7df034c24053ed880212029f5c0cd08fd4fa632e82410e754f9e2fb8605081d4f9631d936aa7c701cc035847ea7c31bbc32c81bd0b590fde2fe860f045d0b3e1fb84030c210b1e16786a7058d4f7e0f483d30bb54f7609380d70946041a9edc01900e94f661fe80cd003e02629ebc82f0ed14f562c68384a7a703a435a4591831e069a06fc1e30042037c15ec591034d0ace15e82b30d690b0e16186b4a7a301e404c53cf810a05129e6c0df01fd4f2e607874318154f26152818503654f1e37487368b1f163c1c353c580ee030405453c38d621a8c16653c180f6033404c53bf83be069a9ded1e313c1480e01c9202800f480402b87710fbe041c0038390a7770eec2a680bd24c14ee6244848518314ede13e9164a76b0eec6fc53b39bd636442ce8e00a7631af435f8a72a75f44b426352eb8d8a4baa9d6c6d522c94eae35984c6a4270f0490953a9830a067a111c22303494e9e68182931b054e961c684aaa7471c5413f9146a74304ec8cb539f83ee0bfa9cec13f09ca01b40c1539b863a48b40fb86a106014e5e1438300a4934924129533d81920272989c13102292f960fd920693c3195c308471b80f2051216bc07f02890ac616b9313273613e45d38c170aae0ac4637831d22d6318c38d89e104fe0cbc9bd939693c330ec18e80a1065a04141989355267a2a1c4ff83131f451c6e16b9313063a45ac631939b09f22e9c60b82b118de1c2c2968be50c960f5c9ce886d22d2278405086a10e360cbc9c0937b03fe06a29cecba7063a45ac63183790c3e1b1c2b992650fca20d42c583f1032a081438d922d13fd4e6e16b82b118de1d1462e531385ae31b41589312a7331e9c14b538d8bfe0c0219ec0f7052d0ac698282d709fe14bc2988be518da0ccc158827f067a4dec543882b13fe1d5c9a44c6984fe0b2a19ecc3b04fe1bac19e938d229e488c42f863f18d206b437091b88e372e9c4a786a10e3645b49cbca870eb227fa9cac31d27214e4e19f81fb23ba1a9c181539184fe0cbc17e538f86324c2a9a9c48526a54c2e361930aa71b09fc19e9111229d4e2e30f9364a71307ec181538787b20fc29c2c0f709314dfe4088774a6fb2a3c63a819d140d4bfe19f92fea6b306f4168532f81c60442956c279055d453e375833d0e6d4446303830294f70c140ca829a93f318e4391468984fe1ad2254c19506e2166216bc4a905ae27e453d855709f21a2440b881510361f943fd877b244244448a7830506424adc4e28a3f16822c9404880f702b5453e40d9221102a1fec40b87e524ca051c8b592ad256e453c8b9c30914dd453e8b98c4d14a62a5c8a7861f06f21bfc2c3530380d203f2956cb41164a2da424383d9255944460a38c35177e121c1ec9303060a0c848885303a2d63224956c6c70c3e0de424c83f101160554940522d8c72461e190872294f727e453d937d09e213cc34684870bd62d0453783090f8d29ee4fc8a7aa2e71b2c8b9514f890e294c2e98a9694f7206c910877b14f60c141909111256e2d845a09303147d44465ba8aa514322c2e13d81ed05d929ee27e86371036488440a87fb0e461adc8a78a7b189a2d845a0817b090e2c2a626c309256d2c2e40d877b102a1fec07b849702ae0c2426c8b6094f71d1454749f993f213e4344831d22d61c3440a875b0ff621bc9bf92ad265e2c2c39186a10d6e4d640509187269a29ec13c8a6e94f729ec07b8499092e0de42698c4c94f729ec529922d152d2c2e18e85ff270202848b485e722222c2a9c1c09107e1444636f870d04ee210c8b991110d9230a28b9d17314dd461e3869186a70309fc19782faa55b0c748b5937f0eb621bc29689e10d4247e24f0c31d22d61c4439192ad0c7202842d189e1179a2fd45bf875914c14dfe40a87fb186a32245df84870d8e0de424c90e181ee2a924fcc9f921c14ab613f832f0de24a5c17e82fb04024ab40078144a1c34ddc050937d0e1a43829bed36718694de632b86ed073e16aa4fcd37713f202829bbc31d26c309fc9acc32f25ed453e63f8c35154a121c8a4c4d9229d27e618e914913f14c1e0ce86c90b1145ce3638a9693f345ac40a870d0e461adc36c89f921c31d149ac49f98e1a30d46448aa5090e15cc3f8c27910850b5e16b87f092ef17cc17747f189fe1a269b0852d13f10b5e25482d70d1213fc2a985570a5a206c91089770eb6219440d9221102a20140a387f10d720c4495b8719186a31542f284d30dae44bc8ff815f1fa125de5b98c9326324ada371c68f0e611a26371875b10ca20543fd84ff0a5a1a24629848918662a8c35f84d3229d1a2613f832f26f61a2498342d78eb621bc25485390aa60b5c4bb8b7319262ff4195937692ef1d6c432881b24421ae43f883110e324adc2f282ed12e709ec55247f18e7e2dd216bc53d05ad1a269a4873f15490b5e371827f065e4dec3ad886510361dec40a87a70ff6205c3f6850307ce1a248708c9312ee25cc5fe8c33142e192c1ed848715464bcc36580f702ae125c24c817902ee058c1db842308b21fc43b182d703320a6a870c27f065e4dec87086b90e32189498350e184fe0cbc9bd92f28d1309fc197937b0eb621bc432937921c21a24347937d22e61c629bec5dd0c4a1cc450c537b863611529bcc75b10de324c5fe93778c964dce3698730a1c345cc870873f1869)))) (q (q (ReplayFast.packedGroup 6 0x6140d75549859e0262aa3c015001e04ec1e78074aa8b0f1403a5543882a4f12aa0d49f227154fe2b18182aa7b14f40c1553b9fd603a48fc8146a9a30334a6855398866031c05455378ac2060aa9ac42f0151514e2b0813f09d908de1e99452845b08b42ff8236aa6707cc42b53f7820e4fdc1ca5453827e540a2d2c5a50ca6176202ac01b22f5014e02a805328a51f3e3e784dcaa630504170552f837e46942d5552d8b5206faa95c3cd070d54a61e383a4a8b7068ca2d81a6aa4f19a422c5525880a0262a91c14107a613a2a90c0c90131547e064917a86cb0d941e08382a9cf4dc432e92232336093a299c6e90a66539aa8ec3af0721546e0f48074858b14d429b865b0dd61cda160c2c1058a1ad21d0c3c50741546603b80c10131545e06d8110aa2b078c8c0551380f2215aa88c00f002a01d2a87c00d002601d2a86c06900da13b23e4c04306c61f22a85c1e90bad542632b85acaa0f12dca834859879e04d425b84e483af075c42c439386c616741c942718c5e09c2a83c135265d5416060917aaa0700cc0648074885310a421a8610aa030eb41b1839106f61f343eb54e78cb61cf2963c533258d090e314926c847308e412186108433071ca7342118422179410c54ff8aae060aa7ec135096e04423ddc7610f760b6aa7dc7930365039e25e80e7022153e621d83a0a2b301b48ac41a1838606140d047d988764be2001c7d92402000c1c8516781a6459a423c8471c2953de36681a6a30f18e434e9186a9eb08bc11a80cb013153ce2518d1ca313462411d82cb037d53c603f91ca8a9b350c2a68d3ca9d7182ca7554ef808e01249e14ceba9a635c46d5829319d553b60578cd0a9d708d49df8232a9d333840938d62984f16ec61354e785420b6a5dcc5790b7a16d45dc83791859533e2bb8579152a16ec54b54cda99a379c1da8df8a4df533c9378d82a7530a4c9d454e58256048c67d54e38aee0382a70d15d1a05537e01b80330469537630585770afa069c11753bf8aee15f49df54db827613b2a6cc0bf01623342a6bc3cb070d53561528a20a9a7534c677828d19c5534e14782911ae551861b19460a9a3100404c54cf839e07246b654cd877a0ee46ef5241830a4902a65cd2f02a2337aa64c0b5017a32c2a63c40507115306a608ca9029e33baa60c151298153160098059013133963008609087e339468054c3a94608baa60c153192d52fea5f8da7038a3652a5fc1d303923612a40c3c5290152f6a5e8d631ad214fc6b054bda97a37cc2a18df6a97b15342a38dfea97733ec2a68cf8a97305041e284ec99cb15e46818cf919ce33943368cf7082e16745fb4b7f97ea2dfc1bc8bcc89ab198426a54b7906a1f0c17654b589263402a59c5630e4152c667984931b9d52be09b9196a95b0ba4a55c15729531de43e25461893e5182a53ca970b6a2a72a52d17f00b651a28bec41722f9528e2bb857d24ad5286a4f8c730b7a31eaa4fc5b50b7631d2a4ed1550f49526e00d8098a93334b4691829119bd525e2c28d5ca92b010c01f8d10a927006c07e4c098aee15e460485b5180d524635186af0af215ec26484c708560e8aa47d48f0dfe1c046db548f9b821c0c70054839aca37d42a68dfca8ff51fca41548d8be613d2a45c5770afa078c0d35489a506125aa43cd5d0926358a138c2710cfd52162bb857b070d520e6b0854b1ac552062bc857b09660e92a3fc54f0aa237caa3ec3fb28f70f241c2547984d607a433d5469806a51a2a3bcd831a060a446e054758272465aa39c8690f7e0ba2a38ccb5029e33faa37c1bf049d4fb606693eca63b4c7412d546d9bf219bc6d3546b819a11e292bc1e1034d1436395850d24ad346e6f78dff0946346a8c5c41b231551a606e80792395519e34e8720a8cb206c91082e8a8c7034c23f47298d9a1ca28fec3c723f91d963b284dca8c30eec29f84170722517e9708452a8bb17dc2ff8252901f1f64407545b8c6a1652a2cc1350972515e1e284e8a3fb07748fe545586ca0e1aa29c4dd06fe1f3e3e7880ea337076c0df42c3a3360b0c0875451819645eaa27c28503fe0beaa26c59903c61652a25c13b22fd505635d9414a14739948458209214519d67628f8502d2417a338c6750ce21842a24c48909dd511e1bc9422956b0f7422e8ab4a88b04d427654438c9e50ea627cc4f25851a0e13a86818d0617dc34054418c5a11b433c543f8aea214aa1ec131022150ee1998736a8731ba439c543782660452a1ac39f0dda130aa19c635046550c618e9380a30b15e48c246898e2a1a22a17c5c30c9a19e28efc64f23bd50b637f8494a85714bc26854298a621342a13d265102d5096a1083f0a847161c1f594218fce209aa0fc1e3035550761e6838aa83709e43b35419871e458aa0bc1ed05cd50562de8586a4f704ec2725139a27231ea4f0c0d124f50426010801b02124eba1b5c3a507420dac4f0541381ce039435a541180ee03048bd8099278a4f961ee865f27c9503e0fc81bb281b196412744138bee1814206440b882617f420543f9880e0fe4308540b850a07fc1805409826e03f2a03c59d0361501609981db05720b82a01c78b035d500601580b90ea94ffe2ff860f081d4f561e6862d27a94ff62ec93fb8c52175a9fcc55f0cfd4fde3ef8772888f0a442498a6c8883110422353f58caa1cf29f9c06f09d5) (ReplayFast.packedGroup 6 0x57e2b11c81109e958863e0961f89ea17bc421561da0024b3c79a561b890e584cafc56198dc2210ab0bc5750daa4762b0ac4d3092d584e38788151036210c91085f105dd46ee0c4943ea24f00dc019822c868319741a09126a25f121c1ec91bb225d583e00f960ea66b1b5c99a561187ba103ab07c023029958363498834ac1743541f48e5c8fe31b643f850558122189c10a4e639e7e398c0a79054ac13134c62b56078c4e20d2760cf8102d63b02b02c15520a9580e7618f8302d641da772cee51e2a05ac7445601890e148495755ff83f60bfaafecc870b6a3232afdc33f27111ebe3d782aea84f1b1c1bc94272bf3121cafb52bba4ca1f9495d4e2582a2054c71255f787b213d2afad199013153d6a7a8079046957ce3b38820a84f509c2c555f181960272af7c5f70c0a1022af5c6c70c2a16f4243837907b257ac2c355eda6c22bdaaf5d42709e9515eae895d30705473e00f91cea6b3015c3fa8452a3b713a4a2b91daa1b30334aa74007849e001c12650cd837a50326dec6ef26b136e66de8db90ecd3e7686c8f9d094a4332af4c5bb19094f4e9e98144abcf435c79a84932195579611995190499578e24384f4abc308cca8c936cabbf0d942ca83c7289929fe2698a7eabbb02a499555db83ae1662aecc24f242a095a8c9d193235e1332aebc01f0151575614295b306055136a2685d90b29574eae88073079a068c2cb51d98e1a121c4205135a3b2165c89a8598aba31664a2681a2a53718b432883dd253610fca829455081917d61ec85f5106a488440b8874ab9f1d6c27955cd80f2026aae5c1e9078e176aae4c26f2b8f18bc33f55c5864e2b8aae1c27d0912457c99152ed8a5e4bb2ae0c2590d0145d62379174ab7f18bcadec1f7045d502ead9940aab7718ac93586990e4552de38794b6ab7307a42ed55b78c5618e44f655b583e618bc30855b3803a00840a2510787b2441aad8c7270e4a17dcad7c6990e6d56b630f8615171d56ae91686990c72193c8f9826f0aaa19faad4c0910626392aad3c63903ee483aad2ca6907b2291a92ac47324a9554e2918c16a9bb09ecaa9541784f60c1ca0b54798d921f0c3e092650f4e16243808294984f16f461353bd8af24ef28c7c575231d00061d88000a7b700e49ed437b876e0dea3e4c3ad0f914eee2fc94dca6a704ac9dd41898a420622994c6d726514d36385934c86db012c1b6516f87b245ba428c63310a104260318108a51f1b949a948198a4620623e3c5230f8d448e243928e8ba71b1c2e950dfa1be448a977c27d25dd1f3e02387ce87270ee41c945a583ba16929d4c1c32751501e317947883930724a0353fd87a64ff2158c5070561219e2918866a6ab0c6c9aa484b817e212a2c9c1e30b250af60f182bcaa2f04bca8b48598ab22162ad1c1e92a6154b60ee952ca82b1854a0a54eb8bf253aaa1fc649287d163e1e6858e8447077c11145a38a56168a422c6db1089040609b8100aa0b01dca82559d826e45faa2ac3c128a950be1e59484a7eb1b9c9fa519d87824672977c1ed06520b9a8ddc7c50eb613d2429c3650b5521462e1942f07f616522eec5e30c261794ace8c1d0bba27a431286270c36308c5c48c210d9a4834182831d182229ac59e827b05da1f0c3e2882f0eb613cc27a85070d1a122460291df184a147c5e3865108ba0f7455a8679087e4bbc60f45dda376308c30b8c212b46309432785dd167a07dc18d833310a117762ee87c32376308c30b8c212b46309432785e50622569417383250e6e1bac8998ada8bbb46ec61186171842567460e861304de568c612864f0cf6170c60f862317124a445e385b10bbe1774417885325b23012ad2c27b14d5568e8dd95a18e7e308a8ddd59d23763072acec6210c3a27a4611922d0d3256748b88c24ab3b187c5c4861d18461854610862113d230441379291178e29ac2f185e50da6147cace8b3d04f60c24279959fa44a0bb2acec6130642178c2ee81f7241e0c94279959b88fa1cc2424c6eb1091566637785aeab2f0f4c2765209a25206f4904523783ca48daacac1df0345564e1e886772b23079c2ed558f819a0272ac6c3cf09d1203e32f93c4800f197c97c4003893e14fc001880f09b9000e24f84170721000602184a3000e000c0008771020d562e063843325f156262fe84448b27164c0d353db88da11d49ed8382ab0f032caa755858c0e183c224558381a2060aac0c0cd08024f42abfc13f0305278609f89e0aafb318439f8c5ea37f46fc2e855478276551c07e557b8bee181c117516783ce459aabcc087010a1842abbc1f9004d55d621980c708f155ce32883dd2ae318b43085247a93a0a5a3e7c131248d0dee3e7837aaadf1ba4935556d8c5a0f7411c929aaad70f5c1f5533ba5d209e499d55698af615e435786a309862f7e1e183a284ab09545ef8521187d0956293851d17d1093612a860704992b4e569853115fd1ca63188728aacf07cc130945d0465559619a82caaac7197419c81fb04a60d4c42855618e8631f2934c27f24d1557e32f8442aa9b5534204555d84fe0cbc9bd555b8af615dc0388386aab3030c97c555784d248baaaac6a10595554e18482e8aaa30324aa7c07922f5443631681e70cee480c2044edf9dbe445420d910caa9b18ec8bd840aaa970e3c2da916286cf0e0c1b28367087d4f4e07593d2835f)) (q (ReplayFast.packedGroup 6 0x1ce4911873716c2134c2838b5f0c7e196c2dd9419165d080627b828b0de25b7c07b96e128624c14aae827f063a08040ff895b12ba282c89686891e3231e2b70c4f70de245c45b256df94724c145494f1985fa513c9678f18ad9b148c27844f78f521c3417184f709c65b3419b96dead9b1ea427b84e305c61c34b6696dfadbe1b4c41c8a7709a6146c0a3853720655b7e3868c4915261b5c41c56cdad7213de19a87a9090e1c3414596df2dba1b4c41c96e3151e5b8418284f6949b121cb0095f909e22974b668a4cadc71ea4b6f87432db95b86b6084fd05c6051c1958523200e407c18685392db6265227bc321132a07b427b56df8de245c2b6ec70d15265af618496bcadb709bc94856d98bde13d2b6bc4d30a3a40cab6ac13703055b36283929b88ba4a6a27bc32b0a461f1c2f584f6ac1b0c340f6861b2c194e565b2955d27295b2e03c9520a72b138c1458a9316ca282c62480f706264e5418e84d3259e3cf2b43c0f704f620960ce9307104a0a623d4c7a926e25a1ab2ec65108ba5974a2a8408a8e7192c195852b28e61cc2a4ec27b03da0674176949d05315aa61349290ab8302441bc862124ca1f943cc922b07e641542d8844b2b811ea6b65857f05162a0407b87a916a250c49ca955d063a07fc96789fb1e3306a462dc19d06263c623d4c28b18ba18ac54080f72d961af418487a913f60c8462e86bd2d960a2c3158a8101ee0c243d489fb04de5b3439596c109fa4a441719689028e14e480947a984f607b4310819d05321ea493287990b125aa410985b118b6096494256d384d247d2b68d143295352a40ad56cb85165b2c190871118ba316431593f18aee1b3497384fd04d2194c33f83fb07ea16649f895d0ad9f1b5c92156cd98c25a6c62e56cbad960a2a921c6bd090a134c3b39242ad97317462c86cd24195b2631c87268b7f0c1c2df56c78c421da2b62c843102a13bab61c497250613baa16c60f04a54d9630f9365245606542d8957b0cf51da613d8307282e0674a3c45c186f250b491545bf84f607b4369870b0ae618840ce87690d2e49943cc87ad260e084c10b82950b8216fc05b82d985b2413ab60c62b0e4d5afe17696b3a2aa2082145c33505164dc464096bf16c655745048a91062603dc27f8c5f090e1d0c63e86bd2d66205440d87fb0f4e1dec24b815b0e06587414d826928ea082479456bf85164dc464084ff05c6051c195901ca36b46d4b0056a78b8619ea8b0cdd322c10a2e19a87490e7e1c2435e84ff2d7e5b046308b65090e09fcaae8a0b15264e3c18c80f710c2216c43296a70ff61e9c3bc84970e06134c37b829b18921bc41459475069e3ca4104815aad831bac93587370e722d8432d85072aba2fb2b5fc73f0e124dc4630831115265af624386bd04f620e407b86f70df25aee24b963fac7e0a5ab5cc6eb0e6e1ce432d8534ad6f09bc1ae4839890e03dc35e827b061220e427a85f30bde457c17656b584d20932b59cc5f25464d9ab58c4ff21f95abe3038232837306e416456ad8c5e08cab55c26104664f149b656a98b6a4c1a145c2cb059245740eb8cfd1e6a3c6c1458766ad4f0bf49678f3e97db31745478bed140e4a2c8d3934898871af45468c4301ee5852a5cc4c729721332b52c5bd18e520e613d86bd102a206c3ad87fb0f4e488424b829705da1bec2f88838ad4720449b35329871e4ca2b50c1f304c24332b4fd15505d9574eae9966700e95a7606180a8ad371bac19b926aac730a04b1c5699ab1e57c433f56978c561c82b4ac27d251e1214b298802ad2713f439448538c9a214aa12c743140d214e2e188530b290fde30f83790c561c44329826326d607cc1ea83f704660654045942526c95a462948c38ad1f147c9455679a18651d47a356538e1e1efcb29565d88ba5974b3c46898aee1b34344568d88fa4abab45d1d910d15a26b44852b0a462f82b44cc610a422fc2b43c74318c15a165408a930a3e29728f8c65323e156d632995b4ad070f2c2765681898e131424783a2aadb55b49485577898e131435586af0922123c0259576acff1b342cc567d8d3a1c8ab3dd49d29b9594eb298840aaef55dc30856798c5a1174b08505d9daa3ebc0ae905cacef1174b3ac3dd081959ce1e4838aace306b4b21566f82aa38bab14d59707a658a2a0dc6d9283559b632a85aaa6d718e48c3936aacd70f2c1c556698d9a18c42cc5667807200dc2cc450b8a164a2a2e9c4870ba558562429614accb121499a56638372093ab30c5750c920f6c41a565f821a1244076536f8aea4dbab2ed5050885596e8cc809aacb3216cb2bc8112bf1459613e86c322c95836b0682ecacab1b0c3849619890a5862b29c5f10d260b9a8b2c48522c90df62c2837caad70de4ab5565181ee22aab27c65f088952c6a588dd4ac9b146494551658dca4592b25d1551022121cb1b56498b624f82b23c049009616ba9dbc6d9276d59161ec83eeac8719042dd86d50b41590697c8252ac3315d4b0c549b80d2526ab1fc7ff0f5555de0fe9576ac7b113cab5466386f21b1c2b983d90c3249943f288352456198c1f5563b892641c2b1cc283004d58de27a85f305d5585e35e9616ac6b1f9c3d556338be60bb2b18c8110f4950561bc9414ac5f06f416455cba7c2572c894562d8ef6055ab15c0712c5301bc2ed5627abf24dfc0ad5625ab3e) (q (ReplayFast.packedGroup 6 0x213e26984870db21af48ec87671086213c3fb8815092a59341b8944d2ba2165403683d1003a16c48bd8707081a0b541ee8a5c8d132eac57d84f70db21af43444bab949a2becb6e84f695f70a7c27b89fb0aee1b3457d916b17560c14916827d0d7a2fac16a80f7052e1e948aa832729b92fae13e86d9064e45825f0cc7b188a31645474bab8e221ba49e68a81028e03dc1938efe95f7293463049fb89ee09f436c8a4d08e21af45f0908109c627ec63c8c751882488c26985d118e6527cb0b90ff1056213c62e964293f742045f0848709ee09f436c8a4d08e21c3c14f86bd0ae6476442187671056213c40a882117e2488c2e889fb0c6e2eac182832115f618542de8beb2266134c38382d50542590c54651338e1e20e453b4bab8e461a6439c850709e127ee2e884e30db21af44fd85bd282a2e5c5d584d32c86317487f4bf1890e09f435e870f0db215cc42188150f822fc2840cbe10db2293427b86bd210231e4344c6e90e72141c344508197c2121c27b827d0db22934387829f0d7a15cc42187c1102a4b645f8c4870e22580427a8bf10be60f5432f913326d60c345054c5d85421c1a62cc0f70aea490a5f5c4e304fa1b648b090ff09a61da44fa4be197c2293423884f718c2316491185bd0ba2051c193902097c311c462e4b47abe6505257dc70f10722a3a526c471040229343a18afc949b11c427b829f0d7a09f43a18a4d0d9a45ac9168305140e2a3c34b82d501ee491a526c74309ee0ca4238829f18ea293419094252d8e2a3a526c47109ee0ca43a18a8f05aa0c2407b90b528ea3cea4fdcc75175a26fc63d4697861a4bba238c4f70e1e080434b84710b7f289c57d8aef0daa20e2238c201053e4c5c315871127e213dc36c8201053e4c5c34b86610e1e1af44fd85bf107211c22dfc5bf09ee1c3c5f549fb84fa1c3c5468a81090e4d1c40a8a4c93bb03dc92145bf840213dc38786d317c2080414f93170c561c449f884f706522d1c27b832904020a7c98b86970c56277416a82690ca6499c948867f283e16fc23584872a1631644fd819d21012776369872b2d522772994c5b50c4220928b0c4e30e1e1af453b8995090a134c0f69160a62f0c84137835d06b204f41708dd383c255eca034c398f620ab234bc4f70e1e0804911869716022a4c36c8beb9072318234bc4f70e1e0804369869717c3289c41c8aee922b09bc9b246978d2e0a7a428c85109f9244e2438485187116fe369866109ee1af45f08c4f122624542df49dd86525a1452e8dd3150116fe5f585bf13b9376601081429baf0c841ae4c4f8652147c6e94be189ee09f4369870f0d7a2a0462c82d50ae60c245aec0f70ece4c5a34bc62b0c9a09a433f84f706521b4c91186bd0d2e11745a3c14709fa407234bc32904fa14e4b448dd90d2e121c5408be1165f0c24a394697865209f438786971086488443587310bda0bba27bc4f724462d7c5978b6125b22d1c5ae92e5090a15d41008aaf0db21af4283937516a2201c401882f23b20a9cb214b5d853e080455784f725b22d1c26984e30e565b7c16a80f72cf12cbe14f84f70e56080455786bd2b7655bc1828b472dbe121426982d504f203dcb5d4853865a2aba27bc201155e2d941968b6510a613da58fc529251d214e5b28201155e1b6451c827916a2214c5af86472c2e21a4573c5230e61214e5a88201155e28e413c86d90d7a09a42918487269a46b458f864d28324a445ae8b2f0ae65a2c2d142e58d324832154c62b0d9a214a14fc2011bae0a7c99a948d15fe0aa410086bd23d2488cab782e515f52b061ed932885cb2b9c2838aef090e14d42788269102a4a44b2a8ac105ca313aa46cdd7064e0a7a9adc86110b6210c408935aa66b080419396e285531d2457e429f9bae080435e8aaf0db25ac45a884872c0e193c8f4948d2ade141c154829f168e4cd426988030fb64744426964d235a1c1c5978b1f0b625b9622e91faac0f581c5b156b1ad622d8ab71d2a515fd5b861889164ad4f09340ee932aa83318a4b5353b787a211e29a0c749268136b61a78daca75b45e412752a58e7e2c026ebc201254a50646eb8b6316a25b845574dd789fe375c10086bd275a2bfc62f86d9090e210cb0987c127294eb610086bd0e7e4eb458093b718c14eb63a486bd24464eb423893b7890e0c449db53ad84021af45778afb090e0c449d656e1a91a5ac639f8b64a91b2d8c9118b5f2c2e200ca4696078e922d82a46c4872ade47a45a3850726e911c662e956f23d2138c61c850708e15066100941904fa2d8c3a4873f16c22d94ab784e3168e134cb585419955e09ec5135395a91a0bba992d2cf01fe0a1c17e51eb8b6247aa98bc7a5052d47fe082851d23fe4c9427852cd8e1e07b41eb96069ba7192c398886923a25a3a4dfc6bd262d1ea62918689864e09f43878487051613bc2f985ef22be0bba238c27d09a6121436c86bd064e4dd46e992cc85170c9c13e961284030cd4145937704021ea4291847089ef1d0c5b04471851613dc51c80f704021ea4243870d0d7a4d9c40b881510361fec3d3877b092e12641b8874316c218ac23883050642056c4df808b01222c7cb3b8b2f0c960f6c381829705361a4c107c205041e20d2238c62b0e4e13f4134865306b20d7433f82df08e2060a100c4f70f52121c1458201272a4c14b4d86eb168e) (ReplayFast.packedGroup 6 0x29ac388832913d217743b493f1183900963a18c4f004a0d9453742ad855a17d21b2c2d50e86313c182827d13da305c97787c30f8245843f287a718520a543668631032a48642cc8b8f06e20abe1ec862727050ab639684f2804b17843a18c4f060a0ca436c827d0c561a2416a802513ce220444282e90f8248843d387b1104621c414a82ad1e32070c4eb8463250e49b41a2834f06a616c4860904d26a61c1a012c6d9189e178434482d50c561a442418711060a0ca4395827d05c60a7497787c1244245843d387b1104621c414a82af032a040c42884891e321a5c2bb86cd0b2e166490c85b10b8617341b287070706133c011802505121ad437984c50a0e14b4398864717951a5e13e830525de45843158c4f1792301c943852d04b20d4c98086971715214697787c30c56304c3669219170e2fc431f8651259a2f12344c62b060a0ca44c88a6925de12249108a6710e22964943852d04b20d4c9808697148d17866d68c4f0e8a1a2453586d9060a09f419485e10e8a313c38789e925de1da43e08c1d26de1b349738851183d1a263448dad8db20c1413e83290e86313c38789ed1b5a305a344c62b19e20c1413e83290db2594c4348c4f0e1e29643448f1913ae36b697787c12c26587a344c2d50db20c1413e83290bc2313c38789e725de1da43e08c1310864dbc6d686891829296652c8f1914d136b61a28dac9793313c182827d13ae2f248b092eea36f0e7c2665161833a1884a3c4c4f989e1d1442751378ca25b92840c62b24cd313e8408c4f0e7e1b6438791370e8620e455151378e7e44ce3a18c6ca103313c182873f06520b8c191826f0c5e4a1c99187c10f8a1e9c3ad875d151258045314c4f860a313c67e4f198c96147c3984cfd8d7a1b6413e870f19fa1f043e287a70eb61d743a18a87090e587a67ec3292645313e3158c4f19e3118cb694c4f860a0c84315832919e21c7427c8cfd26461b643e187c10f8a1f943cc87a70eb61d746dc8c4f2bf229126dcc99314b6292c0f680910c4e44ec1eb84a907e133f61948bef0f824c8a5f7c6bd0db21e9c3ae8bee99e30ca499192e70d7a1b6413e870f0f821e9c3ae8cf10ae6210c243947314b533c65418c4f14bd2fbe194827d0e1e31ec421848713262a0c5f78a4a98f715cc2f88a83225e293a5f5d67b0ebb1af413e8bea8d2f07b43ae869698e731741b04c65a36e1f1262fd51904a13176035806905c11d763ae9054987318b4b694aef8c525b4a557c1f3224e18bc32996d324ce08bc9298aae8b5716ac39f8b58955f078c92a45ab84021cfc2d54a0188da1a022d5ca8905aa1b6435e874318da0ca413e865304d216ac500862f03e64a1c1198be7278a168c128886b035a30e22d5c32904fa505c18387c124421e9c43882950b4606745f38c650c524a1a1ccc5c90dda19341cc85aa944f14b49ae429f83ee50ca100c84f04022bbc3868c5d144e0a7c58093052d7a2aba14fc70d0402213c14f86d310720cc45574c5d853e0ce442782012dc5316616a92ac968f1af42b98b469887121c36c84d323fd2fc634b81ed0122189c3e187e50f32415489d8259032a19fc2cc844b06e20fca5f7c69703da57043e14bed87ba5972427c29f0662213c14f83250d7a0ce45b2827d17da2a4a5a8c65f26d5213e14f8331109d2a062919366909f1b6414f83250d7a213c13e8bed0f522a02427ca3916a209e4243884e97db0b5418480f72cf60a5a5f5c2d517c303dc184829697570c2454845c18d7a1702546c6d909a614749994a77802a2a3252ec27d0e1a0a2cb10939481cb039408b49dd8c5e19ea4acc30f267e486c38c46898c9a50622c9c1f50b250f863d38294853f080414f83e10d122bfc9828b010e862bf418e9317241a45ac4d586a1144e256457c468987c20a7c10086890e922bf4265926b0a0e1a9c9bd89ab15de244e9c796a310b51a2610083e1254914ce35e961487c30a7c35e86d907c24c1452e83050a662a4416a827901ee0a5c3d284ff18be1c3424386888a670a7c1f086d90e1214cc26593f50e921ce454786e904f22f82299cbab053e29741f085070e120c6c18286bd0e9214cc48989dd10c2216c3fd8805188615d4a0d928f14ed277638486d90d7a1c649c785df132a27d413c89dc9757488c1f04afb8cba4872546c05b01f9297614f92ff07c114ce299956f17d927ee0f2918c87c30a7c1f0831d2b4e27ec549827905aa0a7c1f0831d0d7a282c99280f7062633c414b8ced0f4a506c2438c6093f70a7c1f0831d289e4c943a195a722d606a44fd8a4d8c5644da4fdca8f140e44fc63a495981ee3c62427c523109d0f8636c86bd2afa1c3424383e1190213fc54982d504f203dc18b82970f4a1a26a0d8db928ea33f21f0c83f2afa1cfc14f87150d7a07ec13486531522094c12782d504f203dc1f08baf2a321a242bb862924ce19fc2e680c7085211e2344ca9101c21a2463b43e1952209a44ac83e125220c145f782972c625a3a238c0f71eb90f860fd865304d2494c31691f907c211c2427d34d09e10dbe1cd836e907f4d04ab08c8089ef13dc97446898eb220fc50445bf827a060a27bd39910c111c638a91f90d6247c214fc20109ee1c3c526829f1602488c2df429f88e213dc387829f0db209f44fd86cd0c622bec5d5922325ce48b427e86892266213c2ba88391519))))) (q (q (q (ReplayFast.packedGroup 6 0x7fcaea410980b604228afc3352d414436363938a9e3318b4b3b4dfb8d8e48aa6dcc621260d301e18f95a697d70f4c212418f831e495a5a3c6c526752a161308c0694eb01ac2ed48518c424c1c0ce9278909f16d464447e7a62a48b227dd29920ed05ce8d986bd02e61d2c3a48201221a37ec27d8bc906221f9c8b08b9489f713ec5d347e78c460d9227dc62306220d9638c91d910b505ce6fd910d02e613ec8d981730a0637ec3f3910d05c60a745e48c3d09a6051c4288f75263640c20b9d10d1bf60d944278beb02e50d966fd87e7221a2f241b2848517d629d21b2cbeb04fa1b646fd87e706ca2f2488686bd0e1e29d45f78f190f82141c9b784d115090d96330830506120c34add832506c91f9e8868dfb168e31b43a782010fce12149768c3c8fcf2d1c8d985030fce1af436c827d0e1e0b8c0a38bef1a8a457a5a3d10d168e213c3a7921c968f2d1c242910d1bf62fac9768a74968f49b49238beb24da1c3c13e86d90fce4a945a3910d1bf646cc35e8a8322d61b343188bef06421f0c3e087e50f324dbc6dc942915094a9688691b317d6292a936d10d243b2fac54347e7a21a37ec8d986d904fa1c3c182830924da12143f392d918791f9e8b58a8714961864541921d06f25054963882714b61f9cb1e526d951245ac5438a4b168e2a0a923c74f109d37ee88680251bf5490e184830d133937ee5f58a8a98730f44aba44fb8db246cc42784d925b2138c35e827d0e1e30f427d84851bf621044018c38a43b2a0c53a8485168d44c639c873b0d3217dc3914843890e4d6c38c85df0bc6210c40a9130a43718b4327846d228a486433f83452b5d477e373966ca3672fac8d951d9a2aa2fba5f5c32717d5474e3878838a36f11b4207840b27ce0f7ca959440a36746cc3a58201236e443418892ed22c229d28dbd1b30e9608043a480250d2e2a928d9d10d236646dc4278173864e05ec0b992d914e946de8868a89101646ce8868025151545ce9488534901745c434c921882e7121461c81050a26202c3c08172a2cb11b433f5161864e459289ec69718dd443635e86d92183121c52e45f1902a206c42192210be20bb2826c62d0cf2443433f4f19864e1af436c96949a2f37ec98d8d1692b318944ac4dad860e286a67ec46d18f7193cae44c4f8b7616d454b4c398a264dd25f8c6312ccd2fbe13e832705d129761938a5c979314bc8ef4b8187865a023dfc6ed236d13be3df91d109dd2d4626b8c0c95cf18bc32991d294b3194422149778ca24d8a277c97709dd289e13789ef8c5e4a1a4ebc6bb04fa0b540ce9417060e0f843e044a9895244ea48ac71116a1219e78c851f2d1921460828c3c855b07a49fe4025855a1cfc3a28025109e308a2d5c1f32bc10096156873f0e860ca4171802518da16ac5de885126324c8a428c73f0e861b6491086f310e2314c78c8bfd144e32343238ae68b570f642d547a98a0615b22d5c52310ce13ca012c025061a0ab439f86d90b56214432884632b9227bc35e87a890a31a5c2d582ad0e7e0ca436c827d10a20bbc2f989151e32147c9a8491597022f3c35e961a90a316ac3e288510eb62452012c6970049245634896d8804b0ab401282e30a06051c80845ab855a1cfc3a2802505c616ac60c4851855a1cfc19486d90f824884438885118323c645e74851855a1d1401286d904fa1c3c17186bd0b56121c42143f78c5e2962156c2ad0e8a0fdc427830914d50fde156874307ee45cc0128743055a0fdc8a283290db209f435e830914a6586c543475d861a0c244cc43f7804a0ab41fb830d0612483434e862b228a45ac388899104de296407081f32da6194cada92ab04a10fde01282ad0e860ca436c827d0eba0c241b2d20d0d6e45148b5870f10a215cc1b283f7090e210c40a939487ef483435b914513260fdc52548519506586c527475d861a0ab63a18745004a0ca436c82ad0eba213c610891510a221a248ad6c1182213f44f48f1904de4a445e3475d855a00943a183290db209f48a2891505aa1afc3ae95b729ba1f043e292210f4e1d6c438829513ae305c5c783d92aa613ca4ebc19514b2279c78c8cf113ad2966137822d2af62fc23aec9150eba0ca4a6e4915855a1d0c19486d904fa24544c88a6f04de165c174913d14b124560129145055a45ac3a183290db209f438786bd18f64c8c1b2c7c30f824994421848722d6264c5258a83150e18e448a42ad804a45ac3a2827d25de2f2497787c50eb600948b5827d228a0ab48b08bef17160d946094befa5de1d763e087a70eb90ab697787c50eb62fbc5368a4714d215cc1564befa5de1f041018bef19f9301e0f9822e97e308bc9e095c8979748346104bc9979245844278a6a9793213c60e40258e8a0092440c65f26d921463df93228ed314a461e472d83e6194c131824e8de7488443887c50eb6122428d87310bd613ba34bc46d187100960128c4f0e7e308c34b87431866313c01283050db209f44f7826f0c5e4a1ca398bce8d2f0094171868984060c8a2f0c5bb287d165e315928686cb0f64156869109e900963a18745189e0c143878321004a1adc34286bb0d7e0d9438f8a6b243229bc5368991148e56945f881ed25de189c31f91b286cb4b9c390862b152d009619087430e8a313c012836518410ab60f6870f07b2189c15643658c56313c3a28321004a) (ReplayFast.packedGroup 6 0x8044924367879a0d9a46bd639228d196e022804b1f6e5954474966711ae236c22092890abe23c43a188f90cb64afc22486992159235e47396672caa23a47db964d2ca6486446f852111ad594e34c869f2c69235e46b84870d7a133cb2991aca2334464770841b221d599e47a8fb70e7e4b9447c565d88b61102b2ac53d2ca9596632d83dd08914816328804b008a0f749024fb79f6e595602d805f09d9594e40a87fb092e03dc44b564f8caa1b9cb23564d80b6017c2744fb780b6017c7db88db0a5a13a27dbc5590aa63edc2ad804b002a004c0229645029a3ad2b22c15d20ce106c8354fb7809601140238fb51f6e106c74f5643878a0f3c21f563d8a624b72a8ac0372a2958d6023804b09992f6e294852b17b5464e3539192ac5f098411856218a562ccab0dc6f105021ad28cac099013a18bc8cc44278786465423d84270c214d3e06d934eaa8b012caa24c6598ba0d5a515c30d01223194515561587fe1842515c30d1455421e1899086a41309fc0de8be51b7a482416490f182664cba873d0e71e7e124c878561381d20512b03c53125c95816190914496bb1c3424386cb16b957ce31283190e31578618f8726abab14bc39c55c198ba0d7a730c14f1cc11bce989835e8a37146c24486f309de0bbc43485ed8bda1cc2adbc85b102257daad7c3dd2c9d52a613d80f729520bb2ad3c3c30749569619c9234a3731b848dc559b8db61cc2568c30915a155f629084f287e7141c97243ed87e6178c1f655618af215dc2eb554b8c465912a8dc86324ca36e28fbc1db23ed487e0f9921ea93f07a4170548d850a07fc1815459a332025aa20c6c506264e3c07b886128671e9c14d52d1a5a24d22843c19d210d46e632491b8a84b1b2c07b8298a72f03fc9679396a833188c974521f8cba487aa03c079004d4ff619096c896cf0cac5b353f18c92552a9ccd39915d94fa6588817316e54e660b98b4ca483010492051fb8c9e47ea9cac5b5287d4e2e176869509e14e0e3a48c16a6eb1a5c612536b8e9230d29b2c3c707454cee0b38158a66b37ecb2b8820a36b0f6c8da4edd9d86156c76e5323962605cc5ba530796ee05cc58a45158a2a2fa2981c33724454b0e0bc808f02b121162da8844959b2b340128b2ca55f2cf40128adaa537148c2948c02a51f194421f528b962200945b9525f89b208028a4d1ad0ba6205c37f92651bf5440e1cd843e9a2f1a5c0504c87861a26ca5b8c74318652dbe88081631dc12db62908b4896cf14ac3984b5f828e4f440fb8232840b17cc1024b5586f218749c396590e320554afc928309312d26986928a967f175c3404499890e0de424c4b31adb64a6a371c70b0c960f5c41a87c310da1b8c17347878f0e1ee2591c51d25852ace6fd925f0e312a3619c926a947b1a8434c962e938736f4a2c91288e5b1cb43178263036a19ec33f83d10bad213631691d88ff320bcb3847db8e86321a2cac51b2b3620ea1c5cc290b6a30b2121d14916de090c3a48b6c848745245b782430e962d7a121c24307162d9c3148b3f22922dbc36189c3169212145468b710dae134cb4d8ab3251e200c3ed91d10ff221345aa84950d320dc42ca85b10e0e0b5451e4a8da2921cfc5b749c3a292270c5b74243a2922dbc9838b5f04862d244e1cbc90e7e2dc2121d30716be141c1c58b67093614a42938b7116624c0c121438ba2922dbc59f874b0e7e2d7c5b88bc92d36193c5a48ab3071657244e18a8d22922dbc59f88030eae4e3a1c5cb3f22922dbc39f8b710e962d7c5e48b4909a615fc68b855f0aaa118c236847316622c8c1c5852706f2440a5aacb3f17924afc5a48b55166212149574d17a2922dbc59f874b0e921cfc5af8b6d16e22f24b4d8b491566345c546ca8d16a9345e8a48b6f0e922db439f8b712d362acc3a58b5f17922d240828b3f09a6345c8a48b6f0e922db44018b3f0e7e2dc43a58b5f17922d2436b84850e124c8c51e5149a66a2db48a492e716ce16f42e8814720714cd68a48a3d266a2d7c9738b67167e5b0419089c30eb21a5c5914205840a0fc299aca3d229205ec99a87210e4e1a643a7874516da2dc4935969b068e0d0c55982d520a14cd68a492e716ce2cfc31b86392669452659f933b16be2d540bd935d10361dec8a48b6726ca45aa8a4cb3f26762d7c5aa935d102a1fec24386c7229228f29b2c30502ae03dc51e533ba6762cfc27c8b2316aa121c8d68817102a49943fd93650b822d9a9b2d16b060a1b3459f922d147a270c9b1c0f70122589a99dd33b16e2148c5aa533ba6762d52983c5150a26145c598930716914d762879366a6b70f141d2535383f2093a9a8c26f2d594d1e1e8951aa67714742908b49258e2cc28b7c627012245ba99ac9c30eb22c8a285c50b01ee121ca44532384f21b2c4205317889e14848165307a58e2dc2981c5c30c521944231928727d2110422283e32a5149060e19240a6030894ac352ef87b2189c04883ef076a4e1a966c28706054ab6ae695f11fe54a9600f801d28ad4a661ee845d081149e600d9302a4db0c4c42840038762000a1f0d349062a06741f08860a48f02fc72b47e983f61fa2915c4890a324aba90ed635052d317e32981f304c6317c11951658c5a459224ec49d0e0d47c61ec88349ba7470c0eb85ac84d709ac6e951d98e2a47c21bec3b906f946ce0a79604a2c3)) (q (ReplayFast.packedGroup 6 0xc441214dd59b5e376c38194e107a6375292dcdab1b9a1c0ca7083d31b91475eb8096c923ae37349d3925b06aa5a146b5528da60e30da92dd6c923ae5c046e6869d0bf21c8c30586b10aee528c6c1822f23f2496a8ebd28d2e0e1ac4b80860b06920bec12c869d0bf21c8c1698577277e53bc8eb8c8916ea2a94130830b04262862b83c5f92d92180433d884eae0b1ac48fc53a7ad92475c4278707274e379ca42970380e201cc17053a7a9464e9ab51d36b186d4e9eb6491d7109e3804b8096a3274d5c06383919b2ddf1804305834f2ddd475eb6491d6adff16cc6e656fd8aee15ec34e921907115beeb7e8de8a76b5bec6af484fa51a15dc2bc884f191d0efe9da83bf077a37ca9dad3b51c0151f62bb857b28f95bf66fc859d1b1d5bee6a9859d1ad55be61dc83bf1bc1466e2bc857d233535e66ee85851af15bde6be849319c55bd66568cb30926325a9d3cdcd274e340c2498a72a90f521c67056f38926340a94bd2971ad55bc690c809cabd357a46d056ef8686093a924cc8924922a92a77c577154e2ddc13094eead9315e42bb81e90e0e175c92cc07105c148f65658b9302e62c9a383c69d0e0e48f490691d72d9207a4b2a9258a3af18042fc91d6ad6736e4b599416addb0f4ca7056eb9a3e5a860a78cdeacf307a4b2a54e183ce5582a52c5770af259e450941a58aee15f40d2523dad9248f40f487070bf25954b6952598c0217e41a7867ea47b5b24a70870724b2529491e96eb1b995296b6494e10e0e182ca52923d1b9a4e0418754a5ad921c1c30585f904de48f4a615259ad921c1c92c923d8c0217e491e5259ad925384383860b0d6215dc6e694a31b064964a5283012362496e18796a1154d0c3e187925aa363182c2fc91b0861f0c541878a42a4b35384b6494a31b06373430585f9197208d41068a1b133a4e0492c56eba9464e9c5534ca9995237141f48dc6add349dc44756e7993e35541048d50adcb341465f815d1a3d5b7e6918d2704123272b6ec3d32ac15b66036806b2ac15b263838269066a1c1c35186b1059218042bb85f90af219fc33d83d103ba175a679cd751b5e0a4467956bd866a48d2abec3db2af90e161fe8384ad5b15e42bd84b907495a566b685851b155a362da896ea9c316c438386010bf2538433d567b862a49c2b3cc5b5142953861348706a92f16d461853c38d461ac4165823b27854a5ea4b8d508e0f1c1c94692970d461ac42bb857d29c25a04b3d9187035259e2b3dd2972d02538435186b10aee59ec16582c901c24574a3b567bacf65a0494b8707065e2ddcb46834528da451ca47855f1c095a36b4094e106123732a77d6a114360c1c6b954e1ad024a5ca7786a30d625a54b568353068a35ac165968d29c15ab62be96ad230e15dc0d48d83133a18043058da7041232e419a96bbaa0a094ab56d67b154d5a56b3d8aa72cfb17e4b3e5297acf61c1c2bb85f90af21a742e8928d252e2a9c3919187133a528c6c1869d069e51b46d3874f04122a4c65c92192b1d4a5e383928d0af215dc2e882df05ba59ec35186b12d2a0d0c1a7929728da5ab48c38985228e38148ba8502ad5b0d446b594a31b0615dc2fc869d2d421c84b518d03029e353cac08cb8ad4703ec6a756958af215dc2e88707251a528c6c1967b0bf21a746e693a72d2a1c8cb50cc8b033a286ab4ac60b0bf2461c11a898928d2353ab46c57d0af6053c6a78cb900f2038c0198026ad0b05446a7944b1a0559ee3a48706acf351dc8ae9564acef103428155e999ce124c6cd53658af215ec9b2528d8b7a15dc2bc95e8844315dc2be8221034b077c0d25249833a2862109c27b0d9207b40ce8213251a0a52411c6090aee17e42bd83c9081e0e22383c577191215e4647860b0bf215f4924870727022dd4b3c836105ba208c0d39676acf3182c383938116ea15dc644857d04ca09840d28a19154a0c1c938482385a62a9435d85b5060e09ec42847078af215dc2e883050aee32244bd897f0af2323c358967b05a659e41a1834f29462a9436a86bb0b6a360c0cd8da7033a02ec50c937b230e2dd4649827b0c3a1c6427b886310c203cc932882324c6161c1db8706acf70cd49248577191226044be8579191e1a8c35882cb0b6a35ac6ed816319b2353ca78c0e329e149262bb8c89130225f42bc8c8f0d461ac40ba96792cf60d1c1a982cb059204c4b4085b5291e3704b4281b50c02182c924568b8186094ab42c3530af2323c2bb8c890b6a369c0e8897b12fe0eac1e78df9017e413c0928d032a2e137c8f756818aee15e42e8567b8c164e045ba8577191215e464785f90d3a16d42e88dcd0e460c4464956798aee32242bc8c8f0c1617e42e894a3154a16d46c18d6b033a0d441aa9677845e2862b38c28f05224222b36d50d079e11fa904c6f124122f940fd865304d2093c8da81b52b164be4b69868100da4fea870d0e11869237e46f888eaccf26143a5895aacab0f44ab05589ab1215442a79112ab431d2c3a795fcab1341c42a5906aa6832a6c2da8aa0a54f2a9c07b8c368c0f17fc303867aa47730d42de8c2aa4731d2455351b58ca64a9a41fd1470e8a20fa8a3d0ad26821d3c649513f8e8a0804ad050ad840230927dbc5750c9246d2478c3cf247123a6045815a91cf17dcac448db8e8a236a46fc06300c200d401b8067115648ec89f893291b7) (q (ReplayFast.packedGroup 6 0x2fc05980b91b36333465687db044622bc6e28d7704064ea208dc3b31bbe046c05f80b31b3608f466643b387562aca08dc3b323360ae4687811b1a0a00b43b1879d1a6609746cd43b3a3360ad46e782b91a1e0ecc6cd823d1a5d0ece0e594a31aed002601686010c161dbc004919b05720ad4699829d1a0a343c1d98dcf1b36094c08d80d702da057c0838de51aba34dc24d80c32b161f646ef8ddd017e4f743af8de103a6548c6f340099b161354687811b19de00b402083b30ebe1e340048dde8f1b02fc05e8c751b35002626a83b31a1e362c3c687d70f360f3c1e183d11bc237746f384a30392167400483948f37362c26a8d0f023633bc01680410ede0ecc3af86a30d621aa42bc869d1ada3784a48836d1bba1e6c9ee4d6d9b161354687811b19de00b4020876f07661d7c0a08daf093635b46f2855909c936be06b811b020e1e6e1558dcf06921e6c6cd43b39a1e15e42bd83ab156659e46f383b31bba0e8c215842f1bca05ac6664ab38aee15e48eb44d59b5e373c26a83491b3513566d78dcf09aa1e6e05d925a89ab362c0e28daf1b9e01043cd802d09aa49c43af44d58aee15e41d58ab309aa379a938c12324b70d2c6ae51d7aa1653326eac3491b9d097605f866f04b936be6d786010c160c9412744d589aa09726d7c355069e35746d5c1511b8933be2bb857d038607146bb8d9b0442088c6778cac9adb126c2bc857b094212946f0935b1bb934ce0f285790afa06fc11d82b9047a373c6878d2f82d23332682c041007e362c15c8d0e99df05546e24c7586aa3572587cccd008a343469b4ab387565be41d996ad1bb9207640e94e107a625c63818de0915f01dca28481d8e02379a3edc077012d1e8e192873d0f2f1cbc06a4707815e02ec66445b78e861d1463a42318e7e1f6a07cc1dd2ca9035606a83250e0e16dc2bb80d501f21e8c40e832523ae1c1c300860b0bf215e41938a4304862acc3cb826104624db4a8c93c512e244dc2d98b748f2f1c1c06a83250f4603e41938ab3148615dc40e91d70f2e272240ec32716d51e8e07c80d5064a475c30586b10aee15f417d831b035222bc3d18a9b103a25c2457c0d5064a1c1c2db47a381aa03e430586b1064a0c0c17d831b23ae1c1c30085770af22c3c1518cef115622bc9a087a31a3a0d94a78825299df0b5407c4b0f8afa15dc0d491d70af235c46e09341033a5292559c6010c1615e48bc93bf049d25c66e094770546457468e45b78c02182c2bb85790b6e093c13485d08f2f067440e87968f4737041508d948f2f35c46c182a10b6e35b207cc7070aee2c2407c9187136a188455987a304b217e434e8723060a0c744b88a2f157236e40f6879681f31c1c58a87a304d203e2559c7070af22c3c2bb85b516111e8e06a83250e0e180430585f90af2207412791790b6e19ec6c180f912e22c5206ac7a30e0e15dc06a8b090c02182c2fc869d15661c8c58a80f90cf619fcb2a81e3045e26d4b3d8a2e95671c1c06a8ab301f233bc58a4ab3860a1c1c2bb80d516121aec2bc8b0f0b6a1e8c30085f9156619fa4b8c7070aee25c45844ab399de2c5430e874b160211b45658ab315c533be383857701aa2c248c3831d136a28bcb638ab892e3461c4da819d145d1e8e06a91d70f460d144b847a38e0e1a742fc8723162a15e458785771612475c2da925b01f209bc4da8315145d03e63838749162503562bb857901aa03e41a28269103a1e8a4b8cdaf0e0237521b2c5790afa07640df40f98e0e25c406a833119de03e4182857714862a6c30e86c106c903e667780f9154d25c640e897099df182c300925323ae1c1c2bc857d19de45746828251037e16dc037917f103a353a682cd0d1a66092c6824d0d806a15f42bd807f01ba009a679c2f3064533be8eb8cef2916207416a8dc099df03548eb8cf321f652624b8c6010c16093c2db8dda909f143c990481d8bf216c4933884e8f4717446ed40f981f2475c06a8daf068e355c2bb91870afa06a41a285790f4617444278dc08f47475c6b88d97039602ec38b866104ba1e8c40e817b0ea103e616a80f923ae1c1c300860b0aee15e49a08ddb1baa16dc12740f981aa0c7416a80f88ed7053c65045b78af215f4173c1dd037d03e606a9187060a1c1c300860b0af215f434e8a43133a09f40f6834505ce1f143bc80f9011654140ac825102f606fc549806b2de103e68c3899d0afa15dc0d481472dbd035634e85f912e249c439197051a5e4c1c686870729a6366406a80bb1ab204c49d3810e81ab475c6d58d2f260e3434a698d9903a2290c06a879d2472097206ad1d71b56534c6cc81d10e0e4d3c6778125115a22a42bb876b0b6e1d8c6e683ab02e6558407c806f01aa043aa69c577153609a4b4096ff154916de4548a9b0b6e1d8a983cd2f23ae36ac38385770af215f41528d89037e07749a08dcc9a5f475c38385790afa4c1c6c481bf22f201bc675917f1a5d4c1e8eb8dab0e0e15dc2be82a51a1a4e9c087806f025e069ca6952718d6259f48fc8dad9a5a2a9c1888a429a5b0c5c1848b76861f0c3c5bb8dad154d34166928d05054a34b24b8c5792cfa324498389710af228542bb8c850afa06a49388aa092e315e48eb8dab12de25c438386010c1617e42be857b04c208bc11991791b12094415280771a1a009c9d3c0e31a5d4c1e2bc86b123f2) (ReplayFast.packedGroup 6 0xe146bb8bf7001251f41df8d7119ea27642298de3070a04ac169919d1b1637c402b87f519be33dc07d8d3899bf51f466f81392a4e496a66fc41519f2337c22c841b0cda32ec97d8ce6a33b2fdc004947d077e35c467a89d91bc60e1409585770af600b402b87f523ae531c004947d2a4e32c2229cde3070a04ac169800928fa15dc2bd9485071201c420294c91be2015c3fa84531962053c92d4df1805e00ac6f84de39b1a34cca4a4d778156377ca6480772a4933d66bb8cf5197135de0048d7717ed35c60048bf70aee15ec6b88de3233a531c65c519d80122fdc6b88de30aee15ec1c484051b8332cc3828ca69ae337040e981d5039e365c9df8d709b8337040e881cd1b4e4efc6c14de39bc633d61c28009029e340c67a8d4e9bc746741c28de300122fdca3e83bf23ae0e1405a802b001215dca2a947d0aee15eca42838900e20f9c92d9271008652548ae8cf6a4e3015c3fa9526a4b733e48bf8d3ca3af053c1c2519d870a00245fb947d233a053ca5d49d993b200228cec38500122fdca3e948500e245fc2a6519b83d2480a6f8cca12946329a5fbcbf71a5d37be2bb85790b7a16ec4b040db808e036a5fbcbf7001137a605d80b51949363602180411b19379e4118dec9bcb30843a48c229bc704ac6f0c1291b6d377e05e94ec9bbb307c2da8c1c9b9f08045354d7f9c0253cc6f84cdb8aee15f45ead309034d2a762bc94cf0b6a16f454e43a787ce0e22168cd5b1aa208f46a9818519c21a8c357860b0d62341c07682d105564c04a018d5905f61e0c14993a9061a28721c2c38500122f541d34bf583d246325eac00919b600245fa8bd5285e1a8c30086090d5e15dcb7e85570e6a03545fb9455098610fc6cd4bd5a85e15dc2bd8bd52a5635fa5eacbd517ee373ca824dd5863647e26e7c2610c02182c2fc948f06960d4412794e3045d3716334946c97ab17e43048bd49b631bfc6fe4daf898e36ae098818297eb2fd40044d9b8e7e48cc6ff86ff1c0d35fe66c86ff19a535763518601069a1cda666c55d199934de2bb857908da174233bc5770af219dc9584d338572466a5eac40f17a9208e6fe84a31a3116e633f85d0870b00241c283a7a85e16e21c2c3a7070a002441189d98aee5152411c009104651f469e809f1a72106ca428d390c120024a3e8601088650bc6a186a30d5e01b4038953d29fe130c6a5849f13b134be6978dfc917b0a9445e4385813e002430086090af203241c28d33233a484c222852d2ab6060a699c0091a6600242bb857b298e50bc2bb857b2a5634dc5ea8d5d1bfa0ebc05983e7007a15dc2be8e051b36069c6bf802f039e5214a5791ef19fe14f409393589b3701cca424d8b801235de2bb857b298d34de2bb857b1a6e0e246aec385080a37d269bc579082a467420d8d3397aa10146f64d1b8c0215dc2fc85790ba2538433f4bd58aee15ec1c443858aee15ec1e48384874f0e9c6998bd50236002469b8e0302d634625eac00917aa208e411948497ab027c00486010c1215e4a3e8445233a2f54587cb0f1bee106c6f74bd5801250bc2bc919d0d5e1a8c2618d6d1a22276435186010e6a1d1406a49d980122f54b7e89d89a23344468d49d98c161ac42fc8bdd1aba0c4418c83051656276417d834d046534466bb849f094234426bbcdeb094a34526b6c131265d35762bb857917ae2f645ee861d0d821c6443192650b6a161a699c3a7013e002435186010c121abc2bc8d691a6611146b0919d083a357ca178d63297a130c24f856f17a934de2bb857b00f2101496995248237011c071811a9a6751f46b243a780120e9c5fac3c929090e9e69980090aee2fd4a2a8d37074e336e8f79484874f1824300809f088600f42bb85f90af6155c2ad9485071254ac02f83ab10460f9c33c811b01c6336c68e8d111a26345401681270cd2106c05983a69a6f1824300809f08861a8c3578103285e132435186010a7650ec0a34bf5801250bc5fa4bf78aee15eca954bf5801216e669b9484874f15dc2bc8bf517ee16e41d34d37879a35ac37f8d629a67002467ac0dd19e934be37f8e0499eb521403880fc961f107420f8de8801334dc5878d5d0012567467a4d0f8d461abc023804b09913436022935689cb0f3c2724d058192060a587c00919ea45745874cef88021412587cd0f001233d40ae8b0e999b04dcac14cad8aee15e4a5040db81b6472a63ad49322f51e463c887b895671004ac74971819245ec40ec01b28111e8e2fc94668f370114686478d8af215ecad3476f880213f226ac0c3030500263b7800909aa0d7c3b78d5d02a2371487d8d368edf1dbc0048db10f36378a3b7c76f195a03240048db1030604fc4b8476f829e05546ae8dc5068e002426a814f1aba1e8c3c693090c02182c2bc857d037e1dbc19a968a8f47378c0a78d5d001236c43cdc56112e11dbe35186b1030604c4ab244d5801220746d8411b8afa15ec01994068013002408d8d5c8767187ca114009801203441a58dcf0b7e1a8c300855d0f46379208dcd370012053c65695811bc500260048785005a046c6c5804109aa1dbc6cd81c50f3635740918ddf0cde0ecc827479b8ede046c1a5878d8c02182c127476f98ea1dbc66681631ba91dbe1aa8d5d0ede1f6c6d5476f8236362c0048785294635dc656876f069e37123b7c20d275113566ef85770afa)))) (q (q (ReplayFast.packedGroup 6 0x4f0c152808f158906862c28b0282fb036c055957f079e02d405b80ad015e02ac00483710aee15e46618d55008a1c1c1df823d276a05f491b8037252e257a0becd6b0e02355a06dc0b5015e036c0be85650abe35920bec0b7017202bc35186011ac2367c2ad8df70e6a0354397834d1ba1036e05a80b9015e00241b886a30c02182435785770bf21a7406d84c9098e14bc29680d5080a4d942068d611bf2155c39081c881b702d405b80af01b605f40d982210342341c125c5631a3108866b185631bf906ce00483710d46180430485f90822116c27c85630aaa355439a83bf1b3603520d0c53d016e02b4057804d00a200242bb85790342330c6aa8d5f077e08f41b184a3276a0e545cd8c4b0faa0de440684dc83431a8c300855d0ac61cd406a8e0319aa002494d8d4709261e6c67f417d81b602d405680b9015e18043048d6119a237d42ab843f01564be469e40db816a02b405c80090af215ec3c695290752344c6688df31bf210ec6fb84a11a7a1e6c67c8493181102d60578c9f016a32bc06d817d196202cc0d08c9482fb15940be41a1816a32bc06d81a1015e327c00483710d46180430485770bf21a74383840d196202fc65281b3078a158439a872101aa538465c81c98cf22ee411841b380120dc465b8c990d461abc2bc857b1966131c2509529197232743cd96f5181106860578c9f0156157465880b3192a1f6464e417d8f1a04be1e1949081b702d465785790af6036c65b817d0f1a04bc1d4417d816a32bc06d8cb7290202bc64f85790af647bc1d19491025f10ec65880b31929036e05a8caf015e327c05586a30d5e141c06d957f098d036e35186b10d5215e434e91ef06d902d664c80b5192e035c06d8c9d025e05ac64a412f894a00241b180af193e013402880ab25f210541c8816d0fbe32ac3b9824b020e328c152834b194d036e05a80af193e32dc06d8c95025e32c405f8ca5047a328c0d0817d0aae32d20d0cc97193200241b8813d027e4efc65393c32dea328414894d482fb02bc64f80ab030504be65b80db192a562c64e40db996e02bc64f80b3016232c4652812f01b632d2097c3bf197204f409f8dc081b702bc64f80ab29fd02d664c80af193e04dc05a849b094a128c65b8cb30ab6036c64a80b309ca32c206dc49b015e327c0d08cb1017e32946ae8536816b02d465880b301b6325205ac0af193e036c64a80b1194a02d41df8cb9192a0e3435186010c121abc2bb85790a0e107c266844917ae16d45ec40db8f36327205acccd196d02be05a80af01b6532464a812f193205f464e41a18e0e32bc24d84a5094632dc6598559079e49ea0bed58b02c232da097c0b501b60884a6483bf197202bc64a823d19461c1c657859d02fa0114a78812e82fb00242bb8579006e257c2c28ca0825f02d464e80db844202f40978ddf0fb6011411e8dc71b1e036c69e857d0aee088c6bd946919f24ea4101958681b702f4097857d044215dc1118d7b1bbe08f46c7818500ee1f6c027878301b6344ca01817d054a37441a48db481b700cc08d80db299505f602782ab280504be05781c9025e334c11083bf0dfe3362097c0af0392150c667800904420efc66c857d0aee088c6628585006602ac2bc83cf025e32f439e8cc70b3a258491b93c319960a94581412f879e04bc00480af0392150c667836304420efc66c857d0aee088c66285850066014405586a30af2011c09a923700ea332c0ec8cc70b3a2fcc0be87d106fa0f9c23d885923e61f7466b80d50a4a0e520bec185009e1e4c3c481b305aa0682097c0af0392150c110857d0aee088c66280330c021824224876b10b200cc0e4857d044215dc11180af198a150c3b58047082a333c00483bf19b2161402880ab19a605f41bf8cc703b234cc03a8ccb025e111c65d437f80120d8c2c283930fae1f343cb837e82fb117c23080af039208841df8cd902fa32b23b5c415015e333c0048221077e33642c286a30d5e15dc65e876b079e117c66984c9094605f4620476b815e32f4004836304420efc66c858500a202ac2bb85790ed6334ca4884a30722312c49e87d70b3a1f34663837f06ca076424993c300ea04e465d476b815e32f400485850442013c05585770af21cf466383930b3a1f744b08793246e4f24665473d80920d9491b93c28a8702bc0e4840508561cf40578221039200241df8cd90afa15dc1118cc50b0a0f0c202842b19ae5ab4669854319a63364004876b0f2f124c8ae8cba8ed715dc2bc8c1d08c6309c614473d99ae058465e4707885e10120e4c1c904421b7e13095868a3700241b88d790b3a5a52229c6df04fa146a0e4c0770442072490a44058af215ec5ef41c984420efc35186010866352c0e482410e7a1e5c6ed41c98afa08842bb8223082a10bc11e80091a4a348c69c8393030a1f743c981c8877f0f4433b43a786c60e42110c0bb0e0e37a405e8d9f044205849e284331b490886684811b1a4d0026004942f001215dc2bd952b00122fdc2bb857b298e08821c2c5770afa52fc111926e84430e141df83a719ea073c6b881d3080a5304110876b19c51016a518d6e877f0e9c6b8813922fe353ca5181cf1a450e9e6b883a7077e04e48bf8d42877f0e9c0048bf70aee15ec67d8389080a475c65943a780122fdca3e838502ea51fc00485770af60e9c0048bf728fa) (q (ReplayFast.packedGroup 6 0x22ec26985110a0a233445f851d0ba622d427c90308a234dc432e8061001a01943a488c70672581c13492232bb91426031800f022622c447082a789a604147b94011a6e2018c033853d09da0044153866d02e622dc28484a711851426288848509b21422336c48509b24dc446c85110672488c4768509a7e21d2c28242a7854e4b6447042a7a6e205cc96c88ba80234dc49638011117605cc470401189b219b4472850926e222c436b8063001e4b1c089806100ca019c19c9223002223b4999810510063eb47c782a72c2d19b626c937100c60184019803700ca019c0b983392446004490f887b1c763f74104874f1fe209a4463451b919a05cc47945058a0a05cc47583a511e5141646083a5119913de27b939309ee141419f81fb0a350df618f837c8a371974031806100ca019c91180110a36095a2a1c257244606fa292c8cd05aa229a28dc00f05ad141632e914e89ef24cc27b9361060a0194031806100ce05340fd94312aba2614447930b10b620449b3895489ef234449988ab05aa09e4032806305c21af401a851b2ca23cdc28284f7006a00cc70c806300c23cb4a7f852489ef0c1418e831b09ee2612292c1531e15146e468893311560b54032806305c20cc401a800f021e5944797816d1dd1141601a96511e6913de447862509ed1376468893302e623da230d45d2da50e463a1897484970984893414d849601d42838341072211840a685230a0e0d04290891923da143c4ad898509ba13963a4897c89bb09a4231928727f61a020a6c5070682092c03a839108c2148c287852112b6053448c44618a4614744a2414d849601d4a88950f088e05341c885070a460d041d28969126647b401c92f51212175cb46837920490e963668bf08723141c1a089550a56145c4878949074a0e42223c14517c90e963a1894f072b09a42cb439386420df21c8c34112aa1cfc4a9437d83e618e4a6f424b8a0e0d040238045009644a41be824b123611048ab83dd0bfa255c485851d0a1e251c4ae86f1099a594c2318369289a260449b95eb12d5092e283834104960df61be837f8a4614ac488437d8a0e012c02284410a46145c4a584630e862542168c5231271092e290895683930c6c0a141a18cda0ef4827417d8dd64afa05ac21b05e102ae19b95d4809f187ca234005809e001405580b5197a5464a82817d1a1202fc68984011a3105f62bb857904de174205ac04f016602c468983bf1a1102ae055804f000a02d468980b3017e32f46849505230e34742bb857904de036ead08cac816b02ac057804f1a0e001405a8401267a461c28240b5809e3462055c0af009e341c125804f000a02bc68380ab1a3a00241b886090bf2344c0598cbd2a3210242b086ff1a2902ae057804f1a0e02ac2b08d18815702bc0278d07000a00241b886a30c02182435785f90af215ec1258d13016632f4a8c84090aae131ca94843f2789013e002804f016a05f405585630aca523c1e886771a6e546406d40ab800a02d4168958f0802541406d8005016a0b44ac78401015645ec00d817d009e15dc2be8223077e4f0c1b2957f025e50243c681a1039236ea168c04f015655fc16880b5025e1e346fe8ded10460df41df8e0524be30221bec04f06fa17e43058cdb045d0df605a812f0f1a0b44004804f000a08946d18dfd1bda02c44118cd52a320f9c1be8493295e33fa1bec0092a865402168d187016a33bc002417d809e05f430585f906aa0d44a61417d800a02d4ac784012a0a013c1aa80db9b4602c466a40b5809e00140be82d1016a036c357860b0d620134076834b06a20db617d814685a300241b886090bf21024a8c8df50166335205ac04f000a02d499e81b3a30e140a05ac17d009e001435186010aee15f405a8223036613e42b085570e6a03541a98ceb04820d3411042418e7e29c2110c6a30c021cd406a800906e252c439794b51bfd06ce05a93c306ca001402786010c1606cc457834d04ad06ce8c384fe816b05f4027800500661abc35880b5009a54140769187278a13fc35186010c1217e42bc857b0ac2155c0a39577087e0e94039831b277505f6a57804e81b70d5405ad4d9199202cc6cf404f800a02bc02785770afa02d406d8d61016602fc6618d55009a1e6c111824105a1036e00280b5015e56046b240b5815e347a028c42b08090136019857d0af63432002c0b5016e036c0be81b3025e1e340028d9d1a1202dc6d084a3015e355405596d5016e02b466480ab00120dc4af4808f1a4e540420a92f8800b02d405680af0442001414e836506aa341c6618d53055609046ad4005844202d405680af000a08f41aa8cc2800b08840d983bf02fa04bc3c680af009a0144027800906da0d546b18d53276a357c1b184a3072a4fdc3ee800529f50db611080af06aa341a110c1b302fa0efca4741c983920a943828d94825f1a8c357812f099107266db82a51b21068600485770af20724b7b925f2766068470041c98aee15e456e8adf1442146ca3b41b382fa02d405b80b9015e35846cf83551b6a1c0c6f9417d816a02dc05c80af02fa35846cf835503660f1405a80b902fa02dc6cf8db529c21c046fc41b3816a02e40be80af1ac202dc6cf83552dda02d405b80b91b3e02b4668823d2df602d405c80b71b3e02b4668823d1b1e344c00483710c1217e420685791b6a) (ReplayFast.packedGroup 6 0x371244ec57d2c3522663258b6689331b1c24c48958a3a4cb241cc6cb107120b6183882c8e0f187ca1343e5818e54d21d3c3ad074d02261f2808883870cec38341af838606ba247c6e92ba90dbe247836e91270ce490f480d86722032141c2832cbd223e19a8265036a0932446c26f063656fa445c70f2b8522260f996aa91071c3cb06487f83e6579243ec709168d21ee31691b690f3098c5574877861a5b4242fc48923fd21663168bec90a31b24428483984f62f8219ec6cb067920b6364949c904b1afca0d47f18d7e1fc2331c70d0cc500060908000904711cc9ed47c980621f22406c1f315f51f7e00683d303ce492a3eec2b91f7d1f5e1888bee8fab1bb4b2347d187ba557a3e6c5f70bfa110a3d7c6532da609a42ff92528f37058c0b48f7e8f2f1a6434f84c88f27391483583e920c51e260b1815f1d41113640f92cb08990ace89b929103ce117432883dd087e55b41e39560821f10f421b861081cf04cc07382b3021e045426094128ee7172c942476ba55602a423f84790102194cab8470b801a4d1a33bc12505220b6a2fac1cb035d167e036806b0bb1161e36b8645071e16ec292c59f105a108228dc26126da09348d1957a842730ac13d81ed060e084cb5f8db88427084c61b9349060e07b413d969f10b5084e2d88307185648eca4b862b0c9a19ec12c87010425019e13c82d500cd029e05880b71c2102260fe80a70111141619d8653088f07ec12742cd8c7208b4119818d034d08ee165823b05990e96006804724b90e4e361930d2bc50e462e4867886fb389c0ae8e08842f183c206414d891213d20a5c14b0a96153c787414b9ea6154478840bd829e38c2033c6c926d1019638685f480c718ac327867a80c318ac33f40399e4a394c0a79044806f03dc299403584f2174a019c6c70c425a1a014c6272415004631596d2801b004439f8033001a00a41c9887f10f20e4c441863700221b4c3859211111220e443e4033802200344469277072100360148011001a241c46d86970ed500361d2802900221c2c00689290da62284019831d11d620e44a64033805200341d28901228a1e22007c331241d0036006800f0f12451444c400f801a018c0308035006600dc0328067033a316c18980f71c9602f40a788b9207a42240a694ff211500360068011033a22643c486970a49003618e8011001e003444c400f863a0e94008806500ce003c46e88d501ee00e42ed869711b500e601a803721023c742de88ee801f0c1435d86210022009413d800f11f622d407b8825265216c49f08902801f0c74008800d801a13e446d400d801e003401b814b1fbd00a628d837d0726085c1bc802900c600d401b803900ca111c43d817310fa0c74170887905aa3cc48418293216d111e10b8029088e1d644494447842e05cc1bc80290022018c03282e1088e2254198831d25ee1a849068524888f00dc01c82d5088d0df628d821700520e940318065118214141be82e11142222c16a8035006602443b94447833a420a10bc029117202f6008802511ba0c748fc87430d4248344954029888e0e94494861f00ca018c0308067029a00a49bb88dc805324841ec8877002200d40198029001e0034171814b09e6205c40d87e50f321dec3a1892b24ee220c04892ef061a07b41f78159042a385410b80bd02462322223c06500ce0e9401a8039088e22744a680f70eb20de444492770cee176c7a6444780221b4c1d2870b001e00342c388a11072111c475458780ca018c0308067029a46b440a87fb102e499435e83790c3e26fc2c384990b6203dc9f088a28f13236c0084783812203dc710476d8e061c0489045258e86229228dc51b00221dac93b80911119146e008913f00ca018c03080670a3605344978035006600e429284d312861db471184931ce51db628d80110da624bc296891712a6121c433832506561dac90488f28a4b0194031806100ce146c0a6892f0d7a149489189528a4b0194031806100ce146c0a6892f06f2259c292806300c200cc00680671cfe39ec274855b0ab214b425984b7122e02a471596451c21149600880330a4a39f42aa876c8a4b00442af876c8a37146c292477381ee3862292d13f0021146e497852500ca018c17088a70a3600d407b8f348a3724bc28d852500ca018c17088a700221e0c3b5877304d2158c198835e8f0700d401c80f71e611dce008837912ce1db6577876b8e861cfc4ba473d807e1db2383cbe504fe47b40de86ef10bd1a261cf85d68cef253c2de894c8cdb18a42cc45d38ae64932288c20b20fd142690b85f3271513de311910689cb154c39a44dda8ca13c2125d0632c763c4a089cf4920f1004627b801111ee22ac13d811309ba24cc12589850a125ba42724509802224cc27b84dd022623dc455827b0d12092e45583050d7a0e9419089692ca2223c3109329104a59244b74113802213dc47b811300ca092c4478933006a00ccb2888df1c360e9404889852cce24243a4869712f9044e182824b11560c1c447401189ee0044007800d0285004627b801111ba044c492806300ce13b49b888b9064e142496c891c8a134dc4031800f021e22e426b810506723eb2089d371117209f436c8063001e019c976811309d2247419381051242122428e8f7309de1c0c3d7401180224dc4031806704024bb4274850902e6))) (q (ReplayFast.packedGroup 6 0x328632e873699332e149638b78992f1224993922a992b1b2c9c24c5f827a034438544f189121474278463583e615dc31a8610801b0114006421d843a312e0c681a2810b01fc04282529883030ca7c843b2bad302616a80a097ef3a947e2815d1ec92fce7768f0f02ba3a325f8c44f22dd1b7636e852922b52fb677f8fcb029e38da5f0c191037d27d64d5810513e92f7e7e9815d1d692f66337904e8aa33f542a8902c97af15142a48fce9773400c78382911fc12dc613d827d145d2db62ba864100c9270680b901907d238da062c0c500e914464e08511189214746304b679c46397c1488e4e96ab0f7432b84429693011c02482c695bf03dc56f4b478122186c0f683d92bf2220e40b881b0fca1e6491083ef20aa199c4414819890e206257dc04903ba01d2577c0f715c705ec9ae962d10352b7e0bd94ab05d92b16988942490ef03dc43b4aaf8eb22d02174c3092b9e0ba2526c3310ba9284e0aa81531e292846143814488cb119422f8074941f17f42fb8045009611223d6c6c70d962a6a288c5232d2108368518511040e083472c45118a22393a2eac5d51c86414c0aa8f0c8bab17540a887ac941b15442a7911485df09f40f682ee940b39947a0814f20ad26fe19589be93fb43a47a0849321e527de186844c93d708342c2844c85d70bac4e249df82da3da24ecc9d90cde19ac81749d99fde19a47fb49d18cd642a2032c30d00c9084e53989f104262d0a4dfc9bf1601270628b85130a1e30fa4dfc32716c926b60eb81ab04ca093a4cbc4fd25cd261622596d28a1b145c286497d81e6436a4bbc0911321254e1d6926291a33ddc0ae8eb680cb07b4313806490ef024443b481f955209e45184807946e09e455646e1957209e4521424984924aac308445181ee20b2226c44d13820cc4228444d889a1b845094451889a284c22889c10dc325dc4fe45d59cc23cea228c44d1426114418e873f142111469b0844d142626b401287430e7e27045078a11063a2932226d2d913ee27f49b889ad0dca4b94283872b09121134502853112fa23444ef8a0d020a28441ed8649071e46ec0c484ab0b6217844038a0f0fda17544a9444da6e226b426b844d13be225440191d1103e2744b54874f141d113626b91710dce283424492e50a0e1924226838f13a21b848b1844b08a216c48fd8a0e92fb129c50948d193be48ac35c88d1102a201436b84890a42041414584ab13820e3c19f9223141925de4f5832b0a464d9c40d922129ba265a468d37113591f4e199848e80cf16cc6dc400f80ce4c1418e916b15162a6c007892514ae29cc1ec87d30c722674afc87e3902e1f9401447d3a60a019c0078a73124a295c18e916b15362a2c39187d30d42267446881950e0d1f4e0339305001e249452b8a8b14e6121c1ec831d22d62a6c01487e30fa61fec2e0400f863a4c140338977001e295a4bbc3e712ce4c140338a9312eb1d3c5524967863a1fa627e96c080cf0c748b580668f5b3c340a98e1c8a171d3c580406780ce0cc46034067a60a0c744b3806718ce0c4c3d6892918dd019e4b3850b04f2019c16a86d9260a0c741898c2b01ee2d7467694751b51019e4b385730a161c343f48487104a1e9418980668fd3259c2858279260a0c7416a91f90d42483491d88aa8a174c1418e850b090e4d84571450b8a164c149bb8ae28a17259c98293771612142c49287591595142e584819d0d960354580925f12ea2b2c31b850b15aa0f743f4497586f24b8c886496f81ee125c3fb881126b925ae189936292cf4c145098a0312ce282c49289d513e203dc24c8969acae1fda4b3d30514261b2450189670a7a27c4287925f09e203dca444967890e27c2414c7250e4e1a849c647ad8b7a36e441487ad00ce57b21f6d42107d9258618983e7040640f499e95a892bf19640fd833b037a2f940e1895babb201fc12b495780e245da3a6c74d1549174e13d85d292ab07940f0822c92a718ac327867892a30ff41c1494f819a08744a6d1992a91252e01580b724011f6606187d8929319bc05f84588b0f113c2c345e78bd6179cb62494581ee589a0d0c1d303411a560fd833104a50bae1898a3e85d321bc3e282e90d2a0baa4a1c69505d124ce94884fc925f4a44280492b863a28fa007c1fb0c6e003a494c1fb0c56003a2f6c6472b350bae26e82eb0d1e17b2492c31d228924861ed83932c021794acf491d8c5619e248cc2750cfd245e2d39178895302443f2879909520fb2487c70d23e1242604d9279013923c601780310d92162a3f5c6532b911b86370838f0c9214641ed84890fd61082006c00d11e1241e006954491af003446b4683801a1a0a481c00d12ed2406006963891f700348ba48f7801a49523e7c00d0f9d23ce006923691df00348b348ed801a4ef2475c00d275d2396006912c91c3003497848df801a492a41ec00d107909d6006827491bb00348f148db801a472a46cc00d23052356006918091a300348b64027801a009a03ac00d00e92336a7b8722918f0c5c96848c38d8e2d52421c70910852306058825a917f08046f248bb8e7e2dc245cc6b3232522de0179240916b187cab548b18d862db2102c5e5040922be10092ae8b2b1b742ca43e18d8a0f82455c6c924d9229e3618b48914b18bc62f48a38d86430242fc6e510bd1fa638a87e881571ba405548a18896) (q (ReplayFast.packedGroup 6 0x7ccb1746498ca61cb2292c6490a4914262878508834302fc0d04f0b8e1a3eda77cc2f306bd2dbe5ef814705ea0bcc2568b6e9a6b35340b38d3496df2dbcb01816702c23eba77ac16102ca3a7a17ac2f5028d2dbe5b790769de7059475a4515ad12145c28a4e69a33239a2776c74321593b4e021803d1db13b1e850829120f9385e0218e169d7f034423f442d885a1332457c8af21591116304860108890bd638a82f49d73390c104903e9d5b0a8c1508f909cd339a48bd49d1a166274488e43cba5ce0f2c1ef966a9d43197ca16955e9b4336847a74915a78a5464a8283dd12293a362fb85ff049d3a2e782901102a23f4a742d15305e20c0a72fcf3f1e6a0a3478d4e198c2a186c22642ffa2a60bc417f4df79fa640dc0b08f749bc70784a984dd187a651342e8441f883e44225d5c3d3244d2d8e5d58b629b8f386483c43a187424b926e2c7390e761a9c8884bf997f20f6c635437d829e0df26b7cff30cd635ba20fc41f1db5349667a866f017933d67808df71f9d33666538bf70cd633622c7cdc51f890e861d0944b19e90e861d08cf50b1e377caa7458f89c6156c67a83a100f2051c0a280e90b1e4c0419984548b1f0ccc18d835c874333d495a8cf50742138c29881472b663a12212d371037d0e862128cf50e26198427185310ab2154c8e793e708160e841b883cb0012371c6e891bf0b1e16346924dc789c614c467a91cf0742477c2ac84250aa64f9c0a3914f27fe56cc6e381bf0666095a692c6e72af2378a275c4eb19bd333672f8f92884b10940a38cf489d733340a78cc8884b1984271855b06661094298855309d633d4a8395b31d0a3492212d22307a6489c2124d2586663494667cccf1cd93a1691192f925f601ac9b8865d03f651ba692cd250cd233b273ece7d06b5383605c80bf0166383273fc285004d39f6980835e9c3f387c82d4e79803653f26a1d22326e2350a739ce7317ad39d619c8bd687bf102c31b92e7081e0f7c1c34e73868a047246dc09311b639a631d821f0c2102f605e8fc490871b0c4214e679e1205547204e658c7608ca731cf711d6205a480c4e618e9e2d8a72ac7490e9e2bfa67ac4e30aa6156473083390cc2488c6e88e5519ea19a48154e618ab64e726d4cff30cde40aa67ccda91fa533de3378cf899eb369467a4ccd99ee19ac6664e5f8cd63ee22a1d3710cba150a668c437047113ae1e7855912ae13aa212d223084a0d7a664ccd10cd6332272dcb8716f22e148dd8b8c9c5b39247164e4b9b4619bc6fa4d239a463f3208ecbf71c9604747154e59844a57c272ad371263539263378e489ca70f3c2404e4b8cde2fda724c669216138b6853866b2235320e8488c831ea938ae3378fce9b3f32ac7e948a1a8da22843358d9e99bf41bc66f4e259f0605a47614da59b4a408270fce69029e3d1210bc5ff042d3876129945d042d386e769841b21dd36a66d490109c333d7c0a78e809be337c48244db7828e211a6a9cd53015135e66db8d789c2f00fc7da4e119c223c2205dc0bb1c23053c7204df7829e38e26afcd5f1d1d37c672b814f1e5137a62fc8609081137962fc86090821378e38993d291b71ac435788da9b8f01cc6e34ddf80da01a42744dd187a617646e3c06f09d12f7e5ef8f749b8b3d940b08ff499574a747824847908e32acb378ef6817b02f477c4dc19c66053c77d4db79c4a399c0a78f429b6b01cc9f94c9dadd6327cb508c9c9b53054c71e4da79c56053c7784da582be3de2667cccf02c6357a6d0c14f1ce9367600e81a69b3317e430582348437086c11386109b23553404c4d8f8bfa4cc26c5c5f72d5d35ee6c58d7b1e25362e731815302a238826bdd1b31c8935e682c8f1702aa39226bbc5bd0b762eca6b7cd6f1fad35c69fa865d06824eb26b7d29d1ebd357e0a78e109ab707b4a5b4c858ae615d4642418d831a06a26a9c01d010251ba6a1c65d265534e67cb90b505564262627c661189e16f454a4c838522435235ac5bb0b7a320a2c8c02d006200ac70f42bfa8b6164435a4289805a00bc0158e168323064415f82889a6f4a5cb73844c994b00241168ca51b32369c4f58d6e9a4b3b1c6928f86817702ec7954d27878a4b12692c16920c1344e15182ab21352f5e5eb8d1291b703b446d4cd999b23ae2691cead02ba3db268ec1651d25345681681611ee1344e7e58ea302d23d8a686c15f02c2407a35ac57d0d69076602481d900e934266848f8905263e5a684c28f05223e2a506c5491419341e9638cca818b01140624bd797ae058c0af8e9299f319a47ca4cf79cb619a472a4ced99da3afa67acfd70cd23f3a676c79b20b5339e02280c100e9338e2dd96a499bf411c334904a99a33cac3348f26999f33446678e8491171b9444549898e921d0c4c44cdb9d0e3bdc0ae8ee2810707f40418250823b3ac40ae8f70817702ec77a8f1d1e9a3d4408e81cb0f9133660b2815d1f8533560b2815d1de5334e0ae8e2c99a305740b18eea999f057c7454ccd8cde39e2665c6610e86451a664c66f1ead331e31692988a2b143c28a4cc58bf218242064cc3998642840e59084998707340e8907c912b135c44a48b9850e22e265ec10518b132ee1008c20908f32ac0a9884699631bb42644caf81224e1a655d2811df92f5e7b58fcb02ba3aaa2a8cbd70aa1329e7518f6302d63f52651d30906c1) (ReplayFast.packedGroup 6 0x31ba7c9c317062228ca7c8c4a1093e3ed24a1c9432c6d204e24486d70a32204a362c6c5062e1c6443e885b1f1f17bcb114f8b8c723e2627e87269f0f1b1427b4f8582064e92363c5bd1b71013e363804e8a4b0e3c2924f8384f61afc2f8c70f0be1394e37f87012185391e13491b9287e06b42d88e8d24cd2b7e3618ade9b8337047e3440980fa10226d0cda120cd388e729867e9a033c240a88fd6996f532c6ac4a138622185c3618718940b35a4680814f196d0a1690294c483ff28145098e4702a2388a0c9c1ff050a064a7bfd0f90e0242f27bec31d107d338e67195409ef30c0c1914f6f8942127c7be4f639f9605b47b14f6d84de2772662c00906e233125a8d0511e260a4482044d989b22d4276bc1e103453ace26b8eb288ff01c4034847e9d6713645c24dd9a03a376475a4a0d941a3aca31ac63503e64942506ca0d1dad3ace50690730a8a41a22e7c7450e96286a2e6c5cf0b9a01d2748ceb3203605a47b94e318a9e3a42704ce09016202b47184e099d4a02dc7044f539ea63f527abc3cd15f53d5680f81631d6d3d4e6868f771ea3059c7b54ed78a9615048364e918a823f52712ce3b201e082c7f84cd599aa3a423aec75d21ed384e0fb935099a7391c6698e129a6b3b5c7d8815d20bd0d5e38a833104c247e41ab822d1b1e362c31a818e900f080469a47478e8e201a5b1d0ad0e8632ea4cacf51062e0c644ca415f82be389482e49bf96c60c4418b8a3890a726fc4298b649ea328241898a90859f0334167958e9e9f1d0c60b42cf85e20b3a3dec26f0c5e1ef4119895503ea069a3aed07702a23d72175c75d05d53d0e9678d7a9e773cec7a14f4d86122cd27a4c0cd27a129d60368a749e8b26d419389c89e874d0c0504f3b865a0282798c1bd058d1b0636186c10d8a29b2796d58b1e5707ec19895569e4f0cac1968ab69e4b0b7c16e80749e470c644c64f1b8a9e37f22e9c70f0ba53c5e78b85410a9241c278bd11f0a9e41da78acf4b218e0a448474ec59d8a05a47c24f11a64630d2787c62f23c93b0e0128173186933de328845d19ee4a426d3cda71f05357e6af8ec29e1b0b3c33f4e519ca23c8c0a790429deb31fc5b0802515f93abe16a88aa9ce739cc7ea4ea78ca20182739cf071cd3053c71f4e538c9a2cfa57fcaff05aa2a4259fcd1d167d392e3a2874b186d38ae30085f91a3619e23b5c0c70ed5379632795c69bb305a47ba4dd18ca65a9c33d4d6f9ece3a9c0ae8fc69a6b44fc612415f9a6a057c0ae8ed49a6b3ebc0b18e9e9a3b0f4c1e786809a0f06d41634d05802a004c0228047028a5b9267bc2390885337e022804b0881336602380450491333624396c299833ae48224ca78bfa181433f4b558c5a19fa56fc6c514d51f4613c884287eb0fd433f474784fa09ec51246e384f62b7a25ac01d1bb111de13c833c823b192c31381ed282e1b8c910868b257102ee05d811d0d4618041a2873701aa1d1c776411d88ee2d5408e80bb06a60c74a8693a10cbe12d40a387d11cb2367a3e8c71107ba18dc7348d04896b1c4438f84b5096633443e884fc896b13f41ee82392b5d11de23b84b522e214e423bc0bb068a50e423b4b6f8736009a5aad2d91995163e27f840e8493580c77a8fc102ba3b8208ec249023a100e18e81468493198405d83cf28c60d141a993ef07ba163c08e87110c6e072208ec11d0175072611c8bd6823b19841e78d0728c502ee05d8403023a198445083cf27da4e845aa81c9049213b25aac3cf28a507260e48d4e8b1f0f3ca22458d809a5b9208ec661017650bc34e85f90af2374205dc0bb023a04fcacb411d81760474acb82498282092217ac39f16a9047633080bb07a6100c08e93ed2b2e04d42c78e72848b08045c4411d81760f4c3308ca72c5216345b7959702820d7c03785d9026a1bb46608711023a0bd412291710a7109168f08245021d33068b88cca994f2dbc05d95970cc204d4b14950d080613f4319840d086a39ca5b7c0bb2b2e19841e9806f0bb258a4a8684032cda394c96391e10c660fec665871d0642576a480c8dd072d2346757815d1edd232e65388d102c234722c7c91509fd10d61ee92a885eb240417a43ff9a9a059466042f59c56163a0e4c66b017902ee20181c9079e13b40a094530176092687d835e817719840e483cf08064fb4a2994db2a1a59b4276806f028204d4124848107f60f9c27f87110e3a232c66c8bf7095a12d425982bf0cd61d3c7eb8201017509261e78481086a0ffc27f87110491072617a8b6f2a1a276407181c92a9d2dbe17a915d2a1a55fc27544778e9e3bb217ac477080612d425689d909fe1c7417a447793a211dca86957f02c2337a0e4c07903910926124835e88ef33dc666442d9a6a3482201c4031c96100c3d18661079e341c004837127d6379423b440388060f4c33095972c5201bc97385d919961bb48b844039c5a35bc330966d079e13b409a813f258e54342408b6f1996100c1ee87110e4239a434c869f08592dbe33083cf0902100c1ee84b5086610c4734869b16dd35be1e784ed027e05041af813b21f635ba68ac0e30e3534161e5840a9203163c3378d1488a7240416543298652114a45cc70d2cc11b8613f88b88cef2dc437042ef864e0bba26ac13109a907360e68676918307144604951826e34121f1c3c912a10dbe1f1836e8e5b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x253c2808d9f20023fcc8f7883f19960744317929f0ca23ee46d595c7086610ac053902704be1e743e583a720463d6e2c983471bb1164e11685930465253e049894f19470c84651908c920714e448183211eb64a7c41f4f5b8a72240c190915d028e5b544a78501107e1944ae3843317bd253e8608538920752bc1b04093828e024c389894f1eb654147ff832312060d441a1922321863174066969b2d720a0c375859f0e6e18045eb80e729fa1c7485e50c39ffe240c1a18f5b012645ec178801d29cd42f6ac489d91975240e7ad8fff2a0a024c4819309068e350a7ffcf5b129e024c0a38e8f1e661c4c1ae8e8b066e1ccc62e82f1013a0fe434e8cb72592266a7adc0931eb624544064ffd99763ffc2a587031ff93d6e0498713028e13fc6a3941110193cce06485be9de3051c27f8e8a9d1f0ce41ac494fa8ea253a4a8d56f22e5253e4a8890381260a1619c835e812714e4142930923de254406485bf2afe024c99e82f1252220fc3888637230a17641cdcb63211e0ad679987031eb5024e14280c91b5655fc4a885370a72051c15a8711122a48b48c393fd0d321a7c35084fd0992197c07684010736024a15ac285019236ac29c8147056a0d1c41f92910a0254646ec42b58a72051c41f92910ca22774317867f0a020fdca458d49129d0a1629c8285056a0c8c48180552a0a14dc0a390bd16c6423c7478f1302ba153c77884b71eb142f602a950515662d8c847814b216f12dc66d49039d4e4a44ac74285856a14e40a383210456087c41f9291050a42dc280801d003635246a389029213006c07f42b58a6e14e40a3836106ba24248b590c300aa3a2c5598ea7217a47849bc82b52111430e8b5891506c2051c9fe947509fa5b6c20082f5217b174468089d9227216d42db8c88921314e40a390bd12123a2c861850092132424861d291107d42f629c8147217a3a2c28090c1adb620fa85ec3610a724c3c00d883f216f4a7c9488098a16b312c8e281aaa167051c27f8dd89df73bec7fc50b1a6f25a4c2ed50a985d6401a658c501133640420fac39f1961024e04983dd07f2110c0fa804b004d429e78c8538a14b302405090a3864e28fa850d1870c7255ec8cc509d977a1cfc5df509b9d1a47627a5cf4b029e417a84cd01716b542464ec8eaca11f1d3c3a290e0a11b45ac166508983d249642ed508381ee3ce618996269e673ccc37f8f389e4745ac2e88d010e023c8c7fc507fa1b24bf4ae64bad825e51fa229c6f108a5281e0fb82f092c31d0c3a2937d151e281c4b08baca0fb1d3c3a18b6518c2282c5d892430f293ab6175905526fa3f6a69ccead1a723e8c152909c9e033c047e84ef59dea41563a28a1918de2dd482a8bbea0b702f46e08cf50cde1e3a460c7451e211e3e77a905b0e8a0b5458941b1838a23040d8878f0f3941e63a48743251938467088fd6a0ef3c4439f906c9f8f1a7c35586a50d5e4f327dcc6810cf6194423c4dc78e02371a4cac9950b9e0c4c5204f5b8e023d6a580cb150e962c027cfc5ff24e93e4e32888e70cfd3abe3a2874b19163abc58a4e6b9cd64294104908c9f1b11b42814f4d8e22461c05ac0cb01693bee71981551df53ab669c82a305423e3205ac0b52be901568cb80ff00d20152689cd131d5a3e7a4a6c0cd12993cf67e381531c653c7e7748f1f05563cba791cefb02a23f1a781c12d024a3cf276cc14f1dd5298e7c98f4d14c509b69e8826d2b9923ae262804b11d5249e34f84c292470804491892720d1107e1dd83af2215105e20f8417083a3b62780cf03029e38ea4e3cf012019266e4cd89c71e4538767dc8b36931726344c881731315104e2098e1ca0e30c24189899e831f4dec0c795bca0df078c0d14f019f9e05447804d019a024052836d3e9186541a61dd87648213465c07f93a10211298e7c98a6285cb0b948f94fa9a1e6128c7d440b5819602d41fc4e4f833a393a26ec48909b9419e0368098a0c31d0c007505d8daa474a4f9c9f301222e52512ca69146e05cc512505b8e8a25d282ccf5920e2053c73d502583ee0c6c812939f2d964d4282ac30d03da0244313914aa0a71d143a58c5694831d145204f2386223c8a520c74b154d266e4e3899b1481271e1898309062e271a821d043140531966328319062e2672828c49f094a3e9a3a6c74d154d412e04d809d2b1e3964b4c801f003a01b403586810c9a515c2eb50479e6a41440a78e5c9f0b3e145f650459b3e0bcc736504381222ea281fd0e10a6540f6adb9418806b1b9401a502f8e862ef2812c31b2d6d2b163658313158931965538313143509b61368c6495cb03dc666487595ca05cc601479583da41543ca881122aa21d2441c61b03da2c8c1ec8091110501961ec8065061a1a1280bc17315ed29ee0128ad88cdb1b348b58a7b0cd93fde1ed83d9162d3fc62448bf09fdf125c7eec6fb107117c6184827b0d9617c27e1c5751f612b162b9819d15892d1e1868b468d175b1c4ed46858d0a1a2a7dfd39918191ad635a95fc9f0b1cbc739499b86120c344cd4dbd970a05cc55e470984f61ae418884890dae3e0c384931f02991a468948f851b791a2e348868b0d2617c427a4fb997a205cc56a4fb184f63ec27dbc07504ea1dca7d2d0ed21d612847d2470990b6204443087090912587a7dac74317f93ec607b96ce9f5b1d245ff4f958e92) (ReplayFast.packedGroup 6 0x1e8c32f94588297089404b807715662f5c25b8b63211e052a0e4c06303920dbe06796d48393051c0e490012742164a0e4d15d03920bd41ad836906461c4403181470e3e45c496c86a30a6a33445eb41c9828e4e840e485932001072629b853905ea0d6c1b4832300c60dbc0a3871f011213f48ae93a10e220f7407f8a770046114c4578bad03910dbe112805485eb06440318147069a0d141b781f91d16032c1b4809d2a0a2acc20382f50e261ccc05a869d08ce32da17ac1470a7214dc17a8f23107d0dbe0318345064a06441b793a104c20ce420844678e46266a208d15d04b214e429b883f1f8e253c8b581f520fa163a1fdd00f1fa2054c71d439b8a7214dc41f894f1f150dbe02a836984c2018a142c5352ade14e20fcc34d068a211a0c8c26900c5024e78c83dd242633da031c36926e20da43898093050a051c03181f906a2327405e8d9f06862fb40c8836f0e3a039c1cd8cf507f64f8c23f82e087372fb433780a125b20e6c780854b064e2d821cdcdb52a610dbe1b78e550e920c9c730436f81420c9c99b8b7286d3024c142814700c607e41a88d9f06862fb40c885390a6e20fc38e82c505be20fc3888c9d01ce0fec5f682c5050620fc3888cf501120da4780854b16c50da669384ad2d063a8444e836f008a009a162cf3b0e9e214a0fcc191050a018c0498147108e16fc1a580d118ba0b1437881f924461cdc2cf8d8b13b20bac80a86ff2a1a403a0fcc059028e211c06180d1261214e441f908d22d629d44ec81f92151064614280630126051c0c88369108e367c64e834307361c4c4a8926b2ade140434c853500c2039c1fdc43317ad0e6e14280630eda0da698485bf027a0ad4b4d82e0850b51d403141918c9e194429c40a79eda57241e88bf480c7024c053806306d20e6c1fd8191050a03441a392230b3e1042215c7010e0640d2208d50d08550646053809300c60da41cd83fb064601640a385390a6e064406880c3068e10442cf8a7505ea265a208c1f91ff61c0481041f993b2197c79d808904a63a840fc828316dd064629b8539014e024c031836907360fec191814706be367c38e8191018e1e721fdc14706c20d6477d80d1064a104453a916b107e0cdc1fd441193b20bac38090148737018c053839b064618ac233853525b214e21cdc063014e0d841ac86a501a20ad43998b5486d3240c03142b581a21a0465380c300d601b429c853708ce2964314868880c7029c0498411056a0da498491ef2afe0e6c03184810b320d1c91185d90855166624081471df616648b585db13b20bac3c7c703201d018e1cd8369056a029cb4d864f0d4a0c8c1a3806300c2488c9db84332d4d1a963f48599828e32c21cdc3692afe47bc98482b5073616641a392230bb210ac75f84331a8510ae0a3842a8b333a3c15a442b93b23ff21fdc14713363fac806866f109d0e6e15a833912a10da614282b58822029c0a385390a6e1f2c98491ef1b5655fc0c188c112660ad4240839b068e0da421d83fb0d661a9416584fd1dea4b9c2ed89d887f707d41fd84c90bb23fec37889d90f1d0da64608369028e176474886ff0e0640121fdc1f50992176437889d91e750da69bc91e103ea0e7cb1581d706d21f34b3f439b9182051c858916b0bb206ac84842b5814e14e4460871123de4c2429b863707ba0ad4218842b025e42d43cb872107f616642ed839a856b14e446086370e2214dc5b1908f056a17648c291e1048e0bd24a7c6370e4645ac34c869f099210aca2a96749267029c29c87cb2afe23046d585370c563a9c948843308563e241a389330d3e4b7a499c8c10c5607d426486f11ba123060a38323133620fc948850120211f2e29b85390822029c049814706c20d7c6cf83230e3a0644219876d0f3b14dc0a38b63211e1e7485b8f008f3b051c2a78ef68edb14e40a380931266367a0c8c711193a3704753905b05061c043818e111e020f4c8c8819123c24ce42ec4411adaa0d7c19c84108b27051c23cc70320611046b6a835f064a029c1b0832322ba024c0a385390a6e3f1c9d081f508f210442c992e71fe617442c7866b2071164e04980a72daa0d8423c841109f9163e89c8ef520aa1bc463f8ce3231d104629b915d1f8e14e419193a103ea1c440a3863707ba03fc8cb8a770046008400d807100de17640d191c3070e1044206871d086604bc46b88af17ee05ec460866b1fad11e629b915d1f8e14e405396d506c20c8c9d0862b1d4e4a4421584c90d324b7a053c093028e328c3ce858f0a02029c4a78d9f20023fcc0688de5205619bc98c90110e020d1c911859f2071029e0498ca30b1e14043ce81470f96367c8008ff3261247bcabf80a7090240ac3b6866f0bb24c6491183472021029e6cf8183023240047f981d11b5647bc10186611bca18bc3278f6d2aea11e475a80a7085600f48138f5b0b22254c811458f8f3a024c651863b0b26163c66580d1068e13fc7dc484f814230248828a87151e2a8c4278a3e8b1f18ec1b08d8f01a2163a2c9c94f0c761e740498ca30b26332c8f78dab068e254427f8fb91d7e10cc8594fb9ac224f9c9e385349997024c4a78ca3028e13fc6cf45938c76328c0a38d8b1b1e13fc7f990110822164c4ee8e670cd64c624a7c7cb120701a48cb47cb8f3a5b54142479d8126328c10181470a7214dc20a849b1206)) (q (ReplayFast.packedGroup 6 0x1356314862d27aa51ec34042fb8e8a2c0217cce5501410a1669183b7075a2344832409382520a1203cc09300f21ac4305806305f20c0417d90d90c0217e4ac385790aee553c035806d0bae19f426a88a105610bee03c806305f21ac430582fb0666461c41f85378c0246c4137948b13b9135600483712b9a43646f442f980c60c7403c86a30c02018ca1d807905f2024c30586b100c6135418183450c0217e46a38ab30cfe20fa26ad5050c020bcc98091c085f30c6c031407980f2135418e806280f301e417c44d580c6150c03c939288ab4cf404e95f12b810fe63278f0c80f3024c03c80630e2a135498480c92d965544503863b0636115496a95e10e360fe4ad98287237a069c1a6885688ab018c04984d52aa20c6c03c85430666584c22a44d58126018c29b854b0b320c7498281f527fa135415845998a96024c0318543066639f462e954f26f603a438d454b8126018c38a94112aba0cbcac3954f00d6350c031832f01265574ac3835d063a150e41f853780c6024c38a94110b3107d6ac38c732a9d024e0fa86b10126018c305833106051356830883e83eb024c03191d509aa018c18e883f03ea1356049939300c507d60fa809305f3475403142b59e7a3fe2142c11f025a3e020fac539050a0d4c0fa82b51b5507d6328828506a6018c18e809305f24c241a88be5291a0c6c0d187151e5607ec052824f08660c0c087957f17c21a0413b86b30c5207d42d884d514823abc2e744d589aa3fa47b389f51c6608247ec44d595fe1cfc58082d515250a16031831d05f2135429b834f050914de17c923489ab024c0318d9f04d20d7c987843d850e4e2217cc33100c50a1649785388297530464f8d5902aa3382043c0870289024e0a580930d62182c03182fb063a0a1428086010d4600241b882f90e6e20fa17cd443214d0a1614291ef26120d44ab08e0505eb1c046dd4285a59e0726a388d648297018c049869d05e617e43918063012600241b8814b066614e441f8f190879052e03182f3012618042fc8f4323de4c241a684d52ac219ea049c06302960724ad9854b23de4c2417a80930eda1e6c96a93050bb614e429b937926c206fc0fd865f04ad024e8f791cf0e2a10f404985391e320a1427f42f58a9647bc0e491cf00c61c5419982f90a72150c41f92d5070e13f431b83dd081a0bd4b0a45438a8610f22a5c1c90296018c2a5879b260a003c3a28b628f3713fc0e4476d85ae0a1c97b454b887a150c134835c850b4b541c340938c5a488cab780930509150e38a833305f255cc29c443d92ce14020e4c14b00c610f40e484d5229a4bfc41f44d5a61205d41a6833305f220fc8a892d5001e1c9c0d5863712c1072613481c9087a052c031930906b204f417095831f3e4e020e4c14b2d82018c709843d2b3a0ccc4ca81c8887b3d0c0a5c54306a64c2403182f305ee1354aac843d049e052c91195b3084913562a1814b2ac6018a0a5c14b1efa018a0a5c06305e60bdc18e871509aa052c28044d58a860d4c98491ef00c60bcc26a864f24461044ac5956289ab19842a1835106a6567403182f7063a0c6c38a85992b16030c3ec84d52ab2043c340957f030618a4a0f8119082a385c66182890eda2904641854b21ae424c1488f588edb1a9420f92610172491a352d1130b4f1c0c86a45999e56018a2a1c5a722fe037416b95b30b32018c17982f7063a01bc2a1883e8d13387c5f9879b19da053c70745a780c60c7427f8063063a166441f95b305e60bdc91185a70d120d3c82386a52b1222fa352cbab1b8d1a2641f94e706bd169e41f958b02be4b649b884e68b33018c179831d09fe1664134835f0d02169c40395890282565a2d3c68103d25a6c32792232e0610422cccf2d00c5164e970845684e318bc32795f5019a09c22c7c5350e0642fa29ac7010dfe42e2256d5c90d021934a85447fadde504412644679ed2057475444398dfe1c0c864442b880251aa208c68127f619fa203c3ad076e37aa1cdc0c304990da6141901a85eb10c475f42838e063fea113d50d2afd07264038e4b1e7e03dc52041918cfe1a0405ac64d0bad025e2d385d080fb0cd44574063828e018c03e8355069e025ca3a8846812f018c03e81e5069e0d540658097016a0da404e8ef1262a4b220a5d573050902d609c937105c1025e03180cb00fa0d3c1aa81470a720da48bd809d00364c3c74584071de21c44964869d0cbe02d203ec063028e064417a81c9012e47bc1a980cf2afe01f477d814b2446489c215414b80fa025c03180cf2afe36ac1a9819104b2051c29c8537029620fc8b5894f257a41f4756414b80c6025c1a9807d019e55fc6d58191073501f60318097019e4c2417a807d0e26488c6ae941106d245ec178801d0cba02ee212825680fb025c03180cf2afe36ac1a981910a7202ec8bd82f1013a01f432f883f0e224b2431b869d0c2102ee29b8539044e20fc393922d1e9a10e43cb409785ea0d6c0a581c9028e025c5f68dc103224dc485287031e0202ec1d0414b83920bd40a3809717da32746cf835b0322018c29c8537107e0b14388871d0e3e2d24141814b097a227446e82390f39052e0a38bed058a0b1c11e879c812f018c0c882f506b607240a580970036051c20892d926e2045a208c35b012e01dc5eb414b9cb2089419186370e22051c29c85370296) (q (ReplayFast.packedGroup 6 0x6ce06981b283eb001449741b3879e23ca006c1410019046e5038d8503a2361a051cd4f0a9a32b202bd50b06c1001600285f90d3a046c3918057077e180435185550e6a03542af80a28237001402b83bf0abe0d3ca474057800a17e43008057023619ec239956100de465a0d2cdff0e0636fa08dc55f0af215dc2e89475291d028e281845b2ad2366a02bc0050ac6180405191650b3211d402b8361000a158c08d85028147157c30086a30aaa1cd406a85630bf21a7405180cb0e46046e18e81471939032e39f85790aee174400488bb0d6a265a051c401019a015e0d9809c800b00149d080570d46180400284e501aa15dc2fc85790d3a028cb76867901961c8c08d81238e7e1ad208dc6010bf219e466280091bf232e41f480ed8e7e40ba065c6010d4613942a9856101aa0d1404a40a79c0e1cbc6ed40a380ae1a8c300800509ca154c2b0814b01460d7c87d8c9c814703541a18095940a1cbc93e4057800a4e840028057012a158436f8856812b015c00285610d46180427285f927f20d842bc85770ba2228434e872301aa182c358809512c208c498c8301270207d204ac00500ae15842fc83610c16530a02bc0052742182c35880571cb24c04112834509f23de202bc0050d46180427280d50aa615842fc93f9009a228402b835f012a028c83f8cf2814700142a986a30c02139406a85f927f201344508057012a541422280090aee029c27c80a316fd029e2bb85790e7e1ad46a740958aee15e48c382290e7e1ad4a3b8aa280af180430583432d760c6c0a380050aa61a8c18d918702820134450800906e2533430085f927f2139406a85610a7a182435490770a060b741f388db012a241c03a8d33087e363426f838519ca015c5ed81231ad1028e69e8d4b083a32fa026c6010aee17e42bc85b8800b17e434e8005009a03b4391404d809a51d4065404d800a013464e85f90d3a100c391404d89f2461caf884590bf21a74391918701360274af886010686028a002c005023656740028557009a03b430586b106020694053834d13361804351873506ca0352053c6010d461cd406a85770bf215e433f84590ba2528c1a58ca51142029c45f873f040e285a0d2c0ed29d5046e0268601000a1a8c2ab873501aa03b4a75811b034a0d341aa822119d6090208dc6010d461cd406a85f90cfe11641a58348809b01348ae860b04461ac4026811b06021abc00281310c021a8c2ab873501aa17e42bc857d0af6095ca8f95050036111408884c307464d9403986790346266c118c577151e08c21b2cdcb0e5e370a12bc6010d461cd406a82572b920d341a4c2211175013611180050c161ac4026836d06960d3422c404d800a155c111804d12e2098412bc60b0bf2530c22c4223800a03b61a8835308b1013635786a3098e180439a80d50d6215e42bd80ed009a11141d48d11113a1cfc5ee4005800a2342053ccc500120dc42bb857919522a3c6e68d7717690016002915d000a029c065d48f1a3601c48cb40a784ae0014a3483650c0217e405386790aee15f4111800906e21a8c300857906921cdc06a873f04621ad46d29296814f095c002946906ca032c09c85770c0215e42e880a718e90d9630585f908b2528c11795052dc9001612b80050236215a002c25706ca00144a983b50d46180430586b10aee17e42bc857d0716088cac382030a6e19e43ed8ceb23122a742c688b68fb7561c358834926f6051a29bc5770af214dc2e8438b8c0215dc2fc85790cfe174445087db0716254437f8dc902a233ea1c5c5770af20e2a3edc5790aee18042fc867f0ba237342c6cd6b02a2340a1b2c25710ad0afe249876484af2344300860b057e51d48ae84590fb64f0c1b2834504ad116630085770bf215e433f85d1291d0afe2b786010aee17e42bc8503057e4c0433f85d111420ac40a342bf8c161ac415f822514b10afe1f38953076a14f400483710c0215dc2fc85790cfe1744450948f057e1634699838500ae01044b196951b29015e2bc85770c0217e433f85d1114224f4004803100ae1fd422c8d3c8b1b1abc35880ed0b192c0602d805903052a66688891e94e329c452a837915312bfe2b0957e951f00246b985851b99296619183450605281e0e381c51b2d24ce6cc80090aee24ca15fc00906e21a8c35786a90aee1a740f082be93eb3c6c6b249dd8a9e37224cbd6f31c01265625f811492c315f476b493d815e358405f8d54923f00242bb88ff123e0de449e4407880e002245bcd73116e3622481c9031bc2358a1dac009076a0edc6f94953a9ca53a24a8c00906e2521a4a7cc19179e30bc8dd8c0c8a8f380c6fa85471ac924ce6a88d59193e27ac6b5492f99de461c5594903825a04ac6ab48d180120dc430485f92ced23068ae9519119522fe6c0872f1ae92276587852b19ad215ea658d1e8f2b0c343ca448180be016424047d98fb24052142c2011bb9024e142809290a70334200919481272fdc6b78d2303a2024c427c031209d1fa674481551c1516762ce893e8fb339040a98fd68f9b01d41cc81be8f3b1e743e5c11b1a8d1e768ae81c88b3318042fc85990cf51e6e02f805d2ac11ace30085f90cf60d7c2ccd6790cfd02068f0940d01025a722a5d45d1ba1150e3278410886f54a42e588d4847310dc3288433047219fa05dc26501750fd631683f50c21) (ReplayFast.packedGroup 6 0x146464b4005800a017c02d803109da0022018c0050f360254004c0cb000b00140268e050012029c01886010bf21e8c02886790cf60f3c13988de80a315dc2bc80da809b029c0268008808309143a58b908013029c02080a300120dc40028de9029600c2020c0a3000a029c01896d900825b5467f4041800a014465a85790aee174433080091bfa0edc09380d507d237d41df965501f2368c0e080b7008103560028dfd0012124cb6c80310d461abc5c48eb300f236ba057c73f1721029e00280a71c0a02bc04ac031000a1a8c30085f90ab6159439a87a30cf2025406a40af800a36c2053c00500120dc408d80af1bd2029a08dc5790aee1744018856507a638aa053c0050012014465a80af1bea0fa40288031295e001465a8dfd001233fc6a38493024e055405340af8062317c09140a7800a1a742bc85770ba25a5c29e857b171a2e2c5c886bb0c3a1c64431882f014e0e34a94884517920352053c0051bfa00c40048ded06c60dec24d8d6d1bcd014600280312d96351a018cd050061013699c96dc808300146c980411b46213c0044031800a35940578051009a00241b884e32a1a4ce424d803100ea0f3c6f480a68063002400296dd1c0a0ee401885790afa046409d8141026a33fc6dd8d1901ae075439e829d054a06fc6c940a7809a15e42bb800526725b7470282852a1a029caa380790a8d0146002804d0af215dc02889f50509014602880051c090146002804d00120dc42bb85790af6174402883e71bd211ac66383bf2cf203e41d189f51206046c1008c1f178e04a41b187c9071e02bc1bd8d62825337ac3818db280a30144b3c8123800a37f43818dba80a301340029483048a15e42bb857b1aca37f46fa80af02560144a9483c723fa126ca70950b1b26281c4914051800a0024026820107d232d435186af00a230143e584c880a300143ce8de6809b1a8c3578051009a032c2ac96352c99032e687879b0096012402380050af238146c98ded1bce1672026c0510f3618042fc867902460144002800906e237a4065804c80a300143d18050824700143d140518c02014409186a30ab21cd406a80050bf2025423181291c0a19ec0d982f48253002400284051bda0eb402186611aca02bc01896ed2cf259546d18dbb038204a4827412380a2032e06586a30c0217e433c809522e20352065c6010aee17e42bc96ed0b71029e0028d4727a2072204ac5790aee174400281231c0901460288095000a15c42fc836d24cd028e0028d2e80a31a8c30080510e6e43ec0028d4680a300142b5857100a24574097809508c614ea04ac0050aee15e42e88d2e80a30354002856b0ae214f4065846300a20efc697405181aa032c4a98051080e001400480310c0217e433d965501f207046c6853b093635946fe8cff015e0afa002c00500b2016c04a9537014e028c0028d0f012a012c023855709f22a62026c04700961e6c687891f1afe37bc02640a38146029e04a8b010009028e04a800500be1a8c30085630aae1cd47158989009902566828004809b343c3cd804b008e15dc2bc894112ca25b42da8d7e800b0254026800506de06940518221012a013410380050bf21a74391823103ea523c2fc869d0e4608c406994a313f6088c1e180a6834b02541a780a30442523a051c221012a013410380050bf21a741df94e1078e028c39180a706de52f2053c6a30d5e130c300873501aa545c688873f188d028e3048095077e081c30094e1078e10fc35182210d5e130c39a80d5000a0d3c28681a4812b17e434e83010e460254051822106a2523a051c0a3044202540268207000a1a8c30085f90e6a19ec06a915d02121e3468887450e863112051c221012a013410380050c0217e433e94bd195a35ac0538dcd0146054ca348cb8814f00142fc8601012a19f41038221297a32b4351873508b203541a180a68443013410380050d461abc27194db078a45742664095840e1a8c2bc85770ba247cc30085f90cfe5954037804d040e0014351810922fe14446a5404d844217e434e8723009a0d4c04a4221812a013410380050d4618041aa93bf0e6a0d4c6758a41044101362fc869d009a1c8c114404d812a081c00280090d4618042bb85f90afa08a48c3873501aa013433d8347035222fc05385850b6d08a610380050452013604a8005009a052e9849654812b0d240a58257040e0d241a286010d461cd404a80d4846318042fc82308693095c1a483652b0e215a1b2c005040e095c1a483650c0217e48c381f5046319e411843658d4618042fc869d2dda0efca5e87350e46201a1a4c005040e095c1128ab3260254142228d3d1a961a8c30087350a8a5a2212bc207000a1a8c30085f90d3a1cd412b83490e460d942bb85790ba20db6b3c9244845317e4300867b04510d262fc8601069219ec002820704ae1a8c39a800906e215dc2be892f06da461c0d48d37040e0014502854916c50db62fc860106cb19ec41f43498af215dc2e886b3064a001410386010d461cd406a8301230e0c743a282011b9e2cf460e96c713d10c0600284fe84af18042bb85f90af219fc2e888a10afa08c48c38577035215e430086a30e6a44e42e880d50b6e1d142da937d1b0508c630082298d461cd441f4223801215dc6cc893313ba153c7008cb313d635f2110d3bf19d6373a103c00500f1)))) (q (q (ReplayFast.packedGroup 6 0x52e091855525ca052a1e7c7491739052e20083cf0296048c281846d226510061e7814b18e10d262958348879f048c7c6814b06af1cfc7ca4329818e4be2136cef906c1052e09185550296140c22d846f08d211b4200826d028e0ca41ab86f10842148c1e744218de2300429083cf821239ca1abc147251a148c73994750af50ca60a383291e4a0d5c919857a86af0d5c739915d075b0cd40df432986520d5c1d6426d8246140c236846908de116c0a58555079e09b42108523088a1d6c7da886f0e86168c5884421888630da1e7c3cf1e4a112c2109233065e0d7c132895f0bb2437a210c35718ae3004649844507b6191440b87ed12be10841c78c90879f15f49198445102a1ec41e7457d98ae2c546218c368af740cc3819002800b001484d4579800a214a2bbc00512990fd600283f487f300141fc4271800a09c22a7c005222d0b0600282c08437001410d42cf800a0b3a2a6c0051e1d152600295f48a8f0014b2d4083800a020a073c00501cd043e002810e8a6f00144264535800a1daa28cc00528b1109e00284268a1b001446b44e5800a4f3226ec00523b1136e0029578899b00149f244c9800a56d2263c0052ae512ae002919888530014214447f800a19c222cc00528250b0e00282c288a70014a08436b800a0daa06fc00501bd108e00293a2880b00148cf4403800a18421e7c6d30e862c445518c53065a32f20a5c73f0246140c200846d08d211bc22d8555084611b422d81471b5a052c2298403079e39cc378810882970954819840502962dd43848c5488a714847d64423880206641368403079e0c5c1ffd23915490f3e3a480a1154a2ffc36c82790a42210a0ccc255079e10140cc8c352aba244c50c43cf860a31940ff81f7272d066612a8405186a028462a819915490ee604f842287470ffc690426d84fe0cbc79286f106be0b24165810b03b1066637287d08247066413681230a060e8c60c8b5902e64dc457a43a38ade0e8c9b8852f079e0ee43a48d1687731a5c1dc43cf90ea2d121dcc3b90e922d5a1d1cb3b0d720e8c1dad37115b10e8e4ac89e718f64e0a0ccc12326e2048c19991610ade14c40cc429b98860282136c1230a0615bc14d826d26e2141c2988445102a201440b882f0a5e14f47df83a327720ce48b8869724461b441da8b0d0bc22c421dac10509560e3c1218173185d0e8e5ee8bcf18862b4a14dc1230ade140c14d869726e214bc29891710da20e8c1da957d103648843eb87491682310c5a543a387460ed63a480a087470ed445183a2876b2f0c594828b891213c437286b905150e8e6218b2a853715bc136c531066645849b8819986664e4c1d183b482470664281829b079e066414d81230a0615bc291852d088a1a5c3a1826c888b55f49b38bce876f043447542b191d259d214dc73f03330ac461b8c71024614f42b785070a5a30041ed960103322ddc40a87a7186e1af42438aa7254e17c441c820f8df633320cccc3718e23004b00881b0ef620543d387fb102e0f6c28386bd090e261c4c192a1088a557455392a71436319464a8ccd02ae056c1db84db0e0605e419e829b0d26066410787630c8a21cc3a84445986e31c4221cc012c02205458a87a7186e2a9c16a847708734d5463242b185623e54203c6970a050ac62b78503024614b420386970a0e10145ff82b116ea0c444b98920880f1a5c9b54403986a185c20144058c2e100c48993670eb6219450992e914864d548d0440397a229ccabe83bfa34e4ba2091c50302461cfc1df83cf8e861a5c63643bf8ade048c39f8743077e1a5c62943bf90761a5c136c75b10de206c9108507056209b45b94123877e048c6388c57186e1af49dc84f1102a1fec9538496877f0efc3a4913c877f15bc3a48507077e20543fd8697186a40fc62a43bfa6ce13c46074329877e190c6298b73065202821dfcf270b2a30345a6881915d90ee619396e08473001432885ff0c1e08e21c5c38b1af10ed619992230cba07ec05dc0bb23810e2e15886690d11035618d955d01aa47520d9c1b30ba9008e07f919700460e2a11cc23908850eb658a8b770cee31c46d68c57064e1372111c22306ad0e8e97d95c125f10e36637851d18a90e2e0388382870b211ca8c8ea886df134c29980ef1e010db678087031b810d968ae947501fe2f5c1af801b24290d5e62b851d18e10d262948bd286030cd434842f58872394c87f42bf8a6a163c87a428599b6124c691427398de2bcc0128b5684db0cac01291430bda028450b915f1919095e28384f12afa13cc1ec8b830a5a2e82122cfcd1f9e0fa471742319752113c5f4422999aa3b92111c5230ed108865708ec31681081e1038ec102ca058474e42079f7a41ca0d9c1b303fd0356198831b04da03520fac9d903ea340472c8e1083eb19a44ec89c71cb233d20e4cfc902c23da20dfcf531ec634347a841b382ce05bc3f48eba834b2e4c5e891c913e1052e53f8a7282772cdc2278b26825f074498e412b825604bc0b3816f1d4504be7aa8fd4825704ac7e581651d5504ae7aa905e8253546423f940517ad048eb048c36822b546408a88ca822f3d2c7374115822a526c08b411b9692114a07cc30d1105036e66f890081ab0c6c1ab40cb8636384a053c0bf17b1028e0ba8cce812b06344d640518bd2179a026ce8d10fd00c6193888a8013) (q (ReplayFast.packedGroup 6 0x2aec184922d06420b548078ff90d9a1bfc844901483bf1f9c4db411d828e4dc408e41a5931a00dc4dd413b8b7a0eca08ec11d090e57e40d2917106721b4409d85f113150696afc8815090e1c343f3898b133e03dc16a87f119ba51d4695411d87b21f9c4d2898b13720c2435f868500624b644f240f982e6310c9768b1a81eb05cc4d0405182964c14011c14b00a2077c27c80f909f203d40d281470c5613e408e8023042a273c525830d04f61b4ca398cf116f90856195821501ee0c2413d94dd0f821f143fd87a70ef220e40ad82d3011602443698025006e0db4a3989a913e6276c378852d021108561958661113e264c44d82e922860244313830d03da28ac36987c302f205dc8ad87e50f3217ac1f8821522760dd446440238c5613e458e89bd146e024407b875916a645ac366904b0045047659d823114d2279c5c3832b0612047412cccf1178906965ad8c1b01f2280c821830d03da52a454540f98c5648b413783210d9a0d841fb87bd04d6233400e94d107d903d60a382590a4603d412c81470552148c9b3881b2442121c0a3862b09f203e435e81a5189a0e2c55496d3066a1554231958f06ca3e120d2ca312286263a07cc52326ce206c91088150f4e1fec24381a501ee1b2c64a8c4d09320e2c1b880f90d9611344cf866d05a65af20d2c8170fca148c0d2802987b226340488029055e0ad451d42a98a4613e415480f58c5613e4916826f06421b341b083f701ea1ef413588cd0aaa00741f6d06709590aa629182a91632272c8a1830d0f8a1d6cb6684f30d1a17ac3e342a98a460f64279881b2442205c3f2862b055231344dc80910c4e26141f742a9946a450c4c84259828e13e412c82a907da2c9c52b830901ee09bc190836128ea3bf21f6c2a904b213e4afc881b244248b413783210d9a0d741fb8325032a1c1c54d94dd16d50aa612c84f907da2c9c4ea81ed090e1c349d88a5701ee2b4413d91d3105a1f049b786d1176e0aa45dd43ed84b213e4afc88150ff6121c9d883ed01ee125c07c88150f4e27247ee85f087db57e440b87e507b226740488627005232bc15a8a9a84b313e45a1825914e609ec1848b93245a09bc19086cd06ba0fdc6158325032a187ca3c94dc84b32d0c5c9862b13e2019418681ed0f2a084c539863f15a2096436687c30cfe112c254438b84f24d32180c46323d50ba6283852b0ade118c52d41df83be014215ac62b22d61b340948305209638ec24996268463141c295856f08c62f120efc14b029b0c744944129a39e56cca2b40f981223ce207acfd52026054c0a88e3f11823c1a06ac27b01ee52b2066c31f0199008e01180212b6603fc70a4023aba2515c01191cf1c290336a05863903ee4e6ca7a88cd00d6077c5af4051829613e4028855501aa03d407c8147247a2ea45938b932dae2e8437880cd14ae04248e986f71e01033638880cd2b1e4f0431c922d084e249a07ac147029a08c407a8b57182e04a41908a8710ee27fa094cc1722d659cc631837920120c2454340f588960f6407a8305064204a424395f91036488495b89c50a4645ba094cb412aa629bc19582e881eb1b4c0a3844b22d603d48b583d9025257e4ac793c1102e18e495d827796d2474c54b40f5828e554c61495ad01e908c661a8c6f16ea121cafc8817102a206c93287fb244208c41908aa51432095e0f68ad0846330d48b585c1191105363a18147029a306c5ad9017088a1bc4118832115160424559904301ee3852118c44b22d604a4633808b282a0de41f6414d8c32051c22583d9029a04a419093b10462121cafc8817102a1f943fd87a707de02444e4899d23a603dc7f74231968627c403286650f2904a68b58128829b0f64225871101160334ac793c107de18e491687e1084e1a6434f8811098657e40a68c0e82530fec37f87030fb20ad41e895b881eb0f64279857b102e1f941f7808b28ea39ca06ac0510aaa13e406a80f50251083e291914882530c7400781ff0e5e293207ad5812736563a06ac31d259e4752028c56f09f203540a380f500a203e607c8743174d03e63a18b8f164a1b4c8e98a5280a303d42b7871100a21d0c1398b57066a0cac09d901b13fe1c0c18680911ff6401c71b834f02510146283874324fe205440d875b100a48844378051004a028419a813b01f2069640d9221256e450c8a4830522d6113207cd14313d90146369850716821af424380f90c96191c0288b33048609dc2968b4b163e0c0405040f98da61cc4192914902762da44e2916b01220c144a2892a81eb15bc07a923d17522c9c19a82570276206c4ea922103da2b4452b40f58ade141c07c8f11186a31bc5ba897f12f60cd412b8487102e1f943cc813b14320c340f692ef01221e548b79627227602fc07a88c8827709846eb40f98ade186407c8c1b16b61c3c22284550a5a280c1188be903da34ec8e3864507ae20da07cc50707b213cc40b88150fca1fec3d3845501f21af409d8b47133a474c41c80f7041d04ee243850707162d3c4e4852d027645ba07ccb43034a27c429680f9181d1156916826106421b344ec836106ba0cd484444458e1e30fc2698d411f622a2a1c5c0371485035627c871125aa0c7406a833123f247549b08455264a0d6c35080e721121db41c544439f4a41447d44421866637120e4c1c920251006a8b943706d9) (ReplayFast.packedGroup 6 0xc7c8a280cc875f00a42b443a7875e0fa4a2f83a68297155c2a9814a87db47548fc826106620214b09407d863a5b02018ca6b07da308c18b8adf00fa30940188b3d03f61c542ee8c110a464ba43a084f710b630845c48811098e55f45e343ed80622cf418e807d184a00c459e91f90d421d0c5e5407d80622cf49828c2300f2132c3a48c20806329ac01883ed0062201c0188c2506560b8c457807d183e1bbc1fd83b313d10fee10183fb2d8e307203ec03100fa0fb67768c2080fb30440188c250db6191c17187c706160c1c61189e90e2201f410a4031a5b200c4610969b15b63014193803118425a6c56d810508d227a4a0b82b50f810f3e3738a8c806300c4213832715b500c635f827b0e1e45c496c93710da21b9c6028adb183e15d432085bb07da16840d6889313d230441838030873746a445a43018cb206f42d695991e6207a41e3883d027a0e6c46a41a59492069455e830116f60f3c5d085a310d2474422a41a5834a2c6c1e78ba10da62e148e98b94834b06949bb8b9e8603292423781a5173e101c5cc8301019a2732203c46f034a4b545cf430188de07ec0d28b9f060250c455e4301879e2e840d28b9f080e09e43a182d5173a0c04455446f879e2e843698b1b172a2e148e98a4888ab0f3c5d08b9515022e121e7c1a5173e4c1458d93711b7906961e7873f1742101c23789cd034a581c5bd41a5834a2c6c0f686250e7e2e8422a86eb0dce2af45cd933f0f8622e45ca446f8e7e2e84234c7130672085222ac73f22e22e820d2c73f1742101c3a48b9d0666132cb1e90250a0e2dec5ca83db247e0692222cf2b2da64aac26e4407880e2e7c3a58b96880f2e5c2039305163636f4213c0790681101e3a28ba08803486427c846d22ca1b3443d95ef0d021934a9583cd003e175c035917a87671934190916b07650fee32685c31ba50fce31587112432451427c91650d9a146443d43ef91ee24621f6c82f10aa20cc3da882b0d7e0b5408e849d10810f162dd91ba81f3154c2ab80f8876718ac388832127fa09bcae387730af20b321d6c62b22e25b4c97286990aaa5a5a1cbc62b2d3609a4840833925ca5b4c61c854a871b0cacb63438b862240421bacef71e0e0594743436f89461284868436b89be138413a43659f3e09420ccc2af03320d041a4c55300510a9e32f92c08367553c742419980520abc1a48ddf0abe154c38b850306ca1c54197955d27422f948e7954f054e1cfc0d982f706ae0664b2e88e7078a0daa153c43525f2257c15343658e2e140c6ef8553028e0eb409a811109d20d9419a812a86cb006c21a80a90cbe590a1a4c0290abe0abc13496bd2a461a02157c02905d2154c972873f099e1d2415780a08687076c00342ef8662568c1af42e98e2e101a15ac7b102390aa6154838c855f315442f8c6e8553148c2948c3a854f4d6c1cb42718d420b22004c38f0011095612a83490a460952135c9af1346204c4d3402791ba440c01342158fd61324955923083bf305c5ab817315e506964e693491491047636c8c58822b1b0c13d830b0e320e4c42d85f32d3d03d65e08749177d014653d8b3a805300a40a5802300a203e407a811501f22f240a3811d2d3621d208ec70f2d36134c5128d411f6104560a5802300a2051c07c871109f218ac0d2802901ea2f245a2969b2b5628dc3a38aad137a03dc36582d5062658fc1b740f597922cec601969b14d22b6418483270db22fbc08287c10f623162014c14b0046014407c802909f22f2408a811d2d3613e4ad5823104d603d208ec4f92b5608544e5411596322c6cb4d8c43155100a60a5802300a203e401480f9022a051cb4d811c834b193c1389698823b57e440d9221102a1fec315864f179213e438895ab0a8e04741b78a2303be269a08ec32705de53744c54115828e5a6c315864f179213e438895ab0a8e04545338ad713ca0c2416a8327012238cc71a83431c6d04562448b230dae045451090711f05045636b848910be1bf452e4029822a57e440a87fb102e1f945e484f92b5600a44b581a4822b1c34315864f1792051c27c871116725a6cad5848909e228d455589b90a8e20540488c9b0fe103e607c84f9022a2c745c3870f02e62afc98180ab14962e947e18b94822b4dc427c80f9022a04740a38173144a03dc18481df13520c848078efd0e0651d47fc41df8612024409dc1ed2951047656c83270db22894a6e87c10f6231640818105180614bc37492c7098a15bc2688b80822b2d5c59d811502fa0d0498180ab165a141c1218b4507ae161a08aca3701ee1af4556874705aa045459683d7089e04744de922d0d9a2d4c1bc813a823b0c4c90e91c8822b2ab40a38531258e04545a28401054d03e627c811d03be085407c81ed04d6294c118861b02fa4c0c5228f0b14a109ae0f68ad10f8a1d6c1f9936681f303e49b88aa8842b2c6452381ed15a21f143ad84f12afa32620efc11d03be019418681ed0c7e212410a8b472c4a441405042158f2a07b403280910c4e581c10a82ef15a2288210ac3d90f861f143f2875b07de55f43338bcc83bf024431383d903be121cafc88170fca0fbc225856f0a0e14c48418a3f17e228ca0efcb4125da4b94b038b390a0e3fc4594411d823a051c27c937103be085424382310d9645c434c86d1245a29744d0423182e6287a10aca471396))) (q (ReplayFast.packedGroup 6 0x1082224c31d08431d0460c4407880e0c741ce44178e8a00c2203c407050e47e2203c65306624754134808502890fee9068f4e87df1d3c60b43df982e0f5e3a78030873b1cfc60c405196760a741ce805118350e765348c1907be0c9c1ce89e7282e1f043d8938317920474601439d873a1d245c38c171792193c137862f18f63db46019287089616c43728bc507ae149c29284a718290f7e60c839f8e9600c21ceccfd27050bf6ac893df06c107fe0229129066a270c86684af073a1a8435681fd03fd06ee29681ba836f19342e581b7269508e627084df003214b423192910f5200642cb41bb873e06ea10dc30305fa0d4c7cf42178662098428d84530add03a6263845d043608e410b4013802603a21a4c01306910ebe00983ae870f004c1fd438380261372180c01306010dfe00984068297004c0a542af80260aba013c013004d0dae009836a8047004c011437d80260fba014c01300510666009819885a3004c62f42a780261f32142c0131f6d09d600985cc84c7004c79242458026119211bc013233508a600987de840f004c38541ff802614320a7c0130d05050e009904c8127004cae94075802623ea02fc01311ed0176009950280b7004c11b4059802623ba025c0132405012600988ec808f004c47240458026238200cc01304e9005e009918c802b01d4009c01300f20122009c01503fe01240228017008e4a4c5ef85530aaa0164009801900be13e404c838314ee3c0466d828506fa091447e4015802e004c00a8145008a011c73a40178092155c2ae8017002600540a28045008e0ce46ec4017802600540a28059002e0064022804700ba017c0ff92e727fa016c1c385db22f60f7c02592951bb240ac4b2834d1c91016e00b892d0e8624da025c017120a1d0c48540498126012c0248cdf00b6016402280470306232c53b8cd92b02050a049c0130092012c66f8015008a011c0a288cb0ac640da025c049141e337c02580452b0a011c0a784c500b200540098229054e0264103964f028a232c2b1963d08420d341a382330126005c4a088ff127e24e44718b6d110d081e0258047029e131410382d1128d081e02580490452337c0a78047040e158c7c8910b094a3eea103c14f0096011402382071ede127c25081651d3508a6024804b008e053c2628017090208a4294851312b908a649d8517128d01260258047029e131402482290a3a149c4884229921a148449c4049808e01140098015028a232c025814f098a01248198f7720523f9c75b84a302d2407c1a58335117a400a0ffc017131208a44c0414f80b601640ff81830aca15849728013002a0514022804b088240dc1bf814e8453005c39f898912f107fe02280472526232a0a7c4171235032e0b48f768127012c0239031204e128c7ba4017829e024c00b855d0f5d005e049814f002e15943d74017802601640a781ff08da026404985630096011c26285b9068e112400b822908860c4418c85c311f2032c4484229889208a400b41ff8096011c262814f008a4a242dc80930696112400b85c103fe08a639f894683ff012c02285270b6e1c0c76f414f80b601640c18093a526024a0a1c0150026050c022804719a608a40ff814f05e619d2128c1611d79024e0228047119601e4022804717be011402388cb0aaa1eba00bc0451e56005a01dc7450401005e02d8059002a004c02e85b904c609a4329833522f6050c00b88f51166196c03080fd05c2225c16a836d2a7e400200bc5b9066a112400b88d302e624da00bc05b00b2005c0c18045002a004c0a1804700f2232a00bc04504d2012432982510bfe005400985b902860164131917b066a198402d804b0076005c023805d00be5b4c30385d51046068c17096690bae1f542d7958d0d323824a5980928bab233c01288f484c707cc131865324a5170e02580470a523f0488784a3223d16de02580470b6d167630f859c8b831cfc19c891a86cb194c1b245b980920114b5a45b786de3e82224d69b0c9e593c022805d04d20ce499540e981d239fc0a14417882e4462214c52b0a4231c2124cfb51801091e2958523159906ee2db81bb0f7e04d4acb937883774de4acb84b10922478437686572c8e04fc123843f03762372123c6ab26f247842248ab50ce6091c27e8248848f091c21444498d564de48f086572c56255c1ee86330892091c20145b7a6f20f4c8f081dd0dda195cb2384e108ca01d405284408b5b12e42204481808a012c66f96590901168636596188473515411c459d890e0f643fe43498aae0d222ccc7130cba0ce440681f304c222240878d71045d16568ae87968977197c34a44aba03e0d1c7ea4089895602221bac0c32da9020e04180a882a7232c8ae837482a33f54809815102a63c1c71f915d08a6232a1c2c1c91f92404c8ae838488ab115425d931a870b05941c2458d80f2132a2c3c07925c915f607190d28af30eec09687608adf08b46c58d8f0c6915a61e88afa8a8f037416b451983d223521b7c36f1f3913be03c911e89bb06040bf80748993188c3608718843718b41ee8651252212ac10d9450895b39cc87d81fe8247048c2b844a984862ce459d91bb1651127600f951e88df299454588a714e511a660592c7179911662778802823b041408e445588b246ba203d2c70a620e841fdc0290ad508061008030863f) (q (ReplayFast.packedGroup 6 0x3252005c3d9126a30dc9c3808f07d6022c04683bd01b21f143ad95f7164649fc9af957d091612346078c2500160c4c3fa8c2708ad036631c8ad103d60c8411a40af839e24d40c38025033e010406c91550b0a066c0cb8583005e09ec364857f0ae61c340ea87670916123405783d904f60b8c38b830b075a0bb443181f10fca1d4c1f583f1077a500408c80f30a06051c8cb8f0483ab204434695f6839f061cb2b80d9a2aa20445c98ad10be6578a020c0410be6073c40880d92bc62e4a06cc1cf22aa204402081ef03e217cc2f2818704f6067c01286c90afe595c49a8931015e0c2c1d6886310c2219493287a70ef2162c14c829506ee0dcc09281d501b21d4c3aa8943011e4cec7c340d981b213d2057d155102230dc18489430c7255f4ae28321015e2f420e7c04103de07c42f2818704f6009436488210eea1e94108858b11e244341bb8373126a0c2414c829501e603c40ea875325861d52020c187004a15fc0e784870912008c60783d915a21f143ad927f00820c4ca4b41cf839e061c1ce8210875b0c2c264439dabee489456842118f4a09ec5c983092849073e0c3915515a1067e0c3857f033e084c0e789d508a22c9a0e7c57f033e084c0c38759033e2724012857f042616c42da8173142a4f844da419f804a061c364800f18ca067c5c989d51782121c07b8621033a4ba4a2088610ff61c1424b419f8c3e067c24383790eb24bac50d419f926a24c44f88c3701220674a0c88c710c605dc3f287992a9606841084025830e067c5c980f7004a27544168205164e03360a68bc0804b067c5c981cf0c2a061c01280cd17820c5c4588b830cbe0e1618d83ec804b2e4c59391d302e61b54012419f830e0e14243819e8627141c2908bd109ea120c1894385839e19840c3857f0e9230dc0a682131686051c18483212022405427e85d1069248b480983850d3e14742908561181e50d45e84313837650d20e7c187039e30d40118313186e08144f8862f0d9209bca0c831710b6204427b957d0a1e2f449438c248627073c61a857f029a084c19083f701c222920e7c187039e2efc189839d178203dc0078b2723a620b436a89d507662eea1cec61d062e081445889d504de27bc5c14313a4be073c5d88487030e1b244b74205aa364d220e7c487030e067e1bc8dfb104e1ffc64a418794ae29cc99a8a5714e6061c40b95f8830f16c42bf8a730f5a187c1bc83d9115222b493287e5221a0fac9c381cf01720ef410281870f0a1d7c4b4819e840b29cc1bc861f0fca0f641f5844b0ae6243c331863f154a24744618aa6833f121c1bc8499024e12520c3c187040a067a107c31d066207ec9b0920f06b20d748fb8e8c829b41840a6892504021d1400740e981d214e20a6c39d22820d241cb92d5019a0c74a0581a9001e05341d6820f150e294c4cc8a97090e0f643f195f6841f03dc107844d18c6148c1898f40841f03dc62d89ff041e274a1d6c9ed14de30a4aa98313033a422a1cec00f12ce1d1465d43998d7a1afc35d8a6c872f4e84a57802887231ba403c91f286fb357c0b784fa855f1c0478441b78e8658143a790ac83131a64aaa40af8cbe0cd413085aa80fb4d9c27983d900450106287803118f21c1c5d840259596457c5dd4023804a2e4c011833900821d3c9118031171a581c2dd8e5a8083009496c8b92804b1d0c011c041171e008c0128b93075a0e5a012cb8f008218ac012832b00f900960128abb015e2c640db8189171506de0118b8d0c8e010436a916b060a1f1c0284189971e291c0128abb015e2c640118b8d0b6a5acc4e5826f0e8a2e3c0208a4704f6008c5c686d50062165c5978b78815f010452392d5065e557418e94311716272c0c69086804b01045c7862b004a01f62228b188083008c5c68b8f008202bc5c983391792581c5c28b791c8e06240284023971e01f45c9802307320abc01881b707060df45bc864b0a560e442258475073a2aec0129169163221b40288f2b0fda0f6c1dc439d84c65af21c8c2690c9a0184057437d8376118c93942af80fa1d145c9407d80461bb4546402380460f3c5c94023815e2e1431584170766272c142817f00221cac2318b790c961b7458c807d0abe008a142c2af0c9a0a14035837c855f1934239839080a30fec1578c1b04b201441da42af873a096653482590b0e03e418283fb16760c844f38b0b0f8620bc12c960722e24b641d68bc50dce300c2038c1684b303e418283fb1676306c36987450e8600c460b862b14d209eca39825881f303e41fd8465055e4dc460d42af873a03e607c96c1182e108407c96c1182e1ca460985bd07f62cecad893fd064a29a4b5989e681f303e401882af0e8a306a1efd41f21010abe15783fb167645ac60983ef15b212941ef95bb14d20c944eb43df81f20f7a1f7c0f900625a6c1f744a5855e1f9c4f342af89fe03e607c82af073a306a157c2af183111960288ad8855f0fec59d86b90e92305cb4d8bc915b20abc4ac856318f6279a07cc465183612041fd80f925c9120619c95ba88cb13e41fd8b3b0da60d247a78a69061209ec0a3832b28e6401c1c28bc5069a165a224cf9f05a2181a210c74318350fee1fd800f18320fec60d833f22c207ec3a48c1709963cac134858d2726488c29892f910ba01ac21244078bc230521fdc407182e11248fc86a107f6) (ReplayFast.packedGroup 6 0x846038915d1bed07fe9d0857083df4e8403841cd903a5a7208ccd131f5e0a94862411187a62bea07ec355200103be09b843d01f901c60388f051c7a055480880ef1b3e030c1a983511fe64004088811920720f4c1e683d12062408c205902b09260fa401141199b3e38f4782815520220d4438090008223074405b8015020e3f7c0e682090f6e1ee43c5879f0bea097c7f2866b03dd041e0f180d78e0240e2038cf051c7a055480880ef1b3e0464098813d1eea400401f80d703fe041c3b8807106a604447f940718422367c09f903100e235241dd83b12056409c2178534842305fc6cf41ff9b3e04fc81881311eea01c424d84a1094640dc620902683df2bec81c40ef83de03bc04581552022367c0618351068e07fc800901d03060a8c0988f7483ff03bc045829d1b3e07fc8188155042240420ffc53d01de022c0aa90111b3e00b42b2855b205640dc1a98351068e02e47f99001203a19bc09281d102da3dd498984b922fa409a0f7c0ef011605548088d9f1d6a07fc10c90310ab640dc0b781ee843303bc04581552022367c108c3510e0640020ffceb51b3e0d1c80e816f00f240da0f8c55d206d07be1a3901c83d7071c0c2828d10021e1c16d40e781ce1a6415c81db0fba2654a4f80212a5d06be15082190f2206ba0eac2bb122d073e9ec83e28387158cac140d383ca0f2406983a4835b079c025419fa1c63e8c0b58ed08337066c0cf816102ca38a42298e98833f34d42298e6e8337417c7bd8e4302d6114c75e418fa18e05ac767418d8d4e153a0c3d01f02b73aac0b58f6a822307444a54025804a30aa074c34925c9019e1cd968e8083158c014403595364b9c5534031801600d40a3806700f200c402084ff1a9240dc2668514806315fc0058031006a00940338079215a051c24387ad0e220acc28a9367206e20543fd80e90aa238c47ea846b085639a424b40e9844e036692f903280cf002c34b803080833194018800b0afe13fc03c88590a2a010201ac00f0e2a00c4005857f0d2e03a427f8b310a2a00d4632804180824b3c81b4041804a3d7423892a70c3a11ba01ac1f7111a0c6c9cb940b17aa1d72018c035029a00c45ba800b006a18dc3888041004a121c2bf85730e1a06dc4e4819d00ce2cdc1ee865f080606342de86c71042209455c8335019a17440a38fe2819b4f8437795cb1e6247b4b158a3d080a0442033c03100160094020803516ea06dc4e48067102e5802033d2650d8d00d60208031004a121c005806716ea2ddc30a80350c7634b407b92e925d60e4c571886506e20f6c5b28779166e025622d82b0806b2ddc30a84870e1a27241879349040a0e4c43085b10b660f6c1218b3727c24de455c8035169d019e00580670c7615fc066406781b2187404a8041004a019c0c389e280cf18740ce8315269208141c9886310c216c41ed92650f4e2ffc0338bfb27c2056c56a4187877e580206cc095008200946498c0101b2557450d895f2c02324440b926500cd036658a8279004a002c06c8c910cb20e1450d819d0afe00943d692a718ca0a64b18960081b32c5413c84870afe1eb42b9870d249e16cc3b388211b72036450d415b84f2509204ac65f0e2a002c26680410afe00940ad818717ca0cec0e185d10b7a1d2450d819d012a4a9c9678f1c830f121c2b9870d0b7a061c41288210e9236e450d4187936a081458a415b890e15cc3868a1919264d2410285b510c2323c3f881c3162503ce3a68a9281b318ec066c331063609840c7835880832a940188a43029a48e2018c031004a121c2bf87ad2486010413d80f7015e1e943fb833d0e06125a020caa5008200941718147001615fc2de81730e9e42b451784f920721744b158a75232e018c1e981ff09d1018e782903109261c0c811823720010106018802507fe114450c8041143500c61718147004a00c40318aa51926187408a4063804a0b8c0a380311b5a002c31d8063154e4a9c13d80af0eea1e940ad94250116065439640af90224554b1995e280c718542bf87ad022a1c64458839310c6216c53285f3105e4554b25865f05da07cc1308325049e1a3c5b881ad037a473455040418c2a0452018c2e30016581419090ad00c6143c809830912e90096005857f14e600941098b43008230dc0a38031186a58141eb403186121c44b02832101d200c42879012808301040128b4314e60c2c30e800b25d2216c40891550a124dd2020c025168629cc185861d0afe084c0058c3504c2051c974885b10224554abe850917a23094266845b1a5219bc69f402594e6002c012814d186e27c430e92e9040a216c2d8881109e255f46078bd126f230c42d99137186900960a68c370c3a1c54539800b25d2216c408957d099a2f42005c02f033e00942d8800b15ce30d2005c02f00162d0c0c38025004616c42d98c310082216c4088b23181e4de4abe8bd080830534a0c8c36805f00bc1bc8187008220543fd80d8808357e4017c4870016067c01285b1030e2c9c38a81f7005e1604057960109ea13c45c183d5174215349bc8040815f1d6c43292e9019901065dd85b3177d00be0058b27090e061c06c87f7102200bc24392eb019900be2f184f4801700940c380410b0a02bc3fb800b01b22e4a005c0af10b61fdc3f08025008216140c381970b0600bc0ca819f0afe0eb400580d9890e))))) (q (q (q (ReplayFast.packedGroup 6 0x6642b641138ca60fca07fc17f0302000c13a868081bf075406f930e81e30534973808f004618dc9fe87210d3203c48b8821281e31d141008697011902d69d080b50ad615c4068c0ff003654e4a5780f0811f4ff404740b5840201e478b408f87ce00ac0ba808f00ab01547a18cf880ab573402a8e8a811f0c740a3802b02f605d41f3820100022f7c8ae8cab2b1e026c2b68e790ae102363a18a6f13da30a41c68b40805702d4046811325ce0244226808f00560f9c00180d10cc25b041a881f1038e3fcc8009295204600f40e8897706ee0b62068c00300024b9c0cb89ed0352034475a8ff30cd640e4a0f962b0ba23f7c2b4859b1fca06140d8420f8aba01e20d4c9ed000636a20cbd2e7089a0f9c1bc90232cd650741084113811a051c001820e811b02d4046811301164b3c18e8d7a822702d4046808b063a33e2046c0b5011602340008d9f01e345745ef408da5ce02d4048844d01160f9cb0784b5035241041c4879320c6044c1bb837906e6564c82481cb01220234047802b12ee4b3c44281971e2603c44be40b587ce02d410c8e452b9a3f4a10cc2e3267a051c71e40b587ce4b9c05a822104324cf40018e570cd619bc7408e7705a23974b1595830aca1c0c73d42199c8a563c956866f20d502d61f392e70c5602d4722800325ce0f9c31580b51c8a52bc71096c103e2086418e83511cba08a414883df1c9908a651a8379147502d6ac795f1013a5a64340806d00d602d2110c14d25ce271451f8aaf16d10866831933d1ce1082e167809d019215c20f8d41d2ce61a0206ac30901a901f63e2875b00f907be19180ce83d7040c1b741cda08a35ea0e3c0011d690636350818c835b2f241c8408989b602220d0c6ef0601067e2f78684826f157c02040cf86b2000c1ad40818102093205ccc8b006231c2001c269069a0d4c00180b9019e4dc417c80792261033e05c8003026e000c1a9883f22d6033c1aa834d030655fc098962b26c206244fc82010e9e0bac15f4137826e4acc57e41378e86142a090c2fb2dc503ce0798311190d03ce4cf8319156d02e605c8137033d02e61348003069a47bc05c80f3244e488c41f40f386a645acac840b9819e000cabf80b906aa0d3417a40b981e60a741a98355069a02e409081c71f2d048608181691a7208f476640b981e6048419681ad0526098414e835306aa02e48b5800f03424c4c95e8d09055605a483d823d1d9106b6196835304d2000c0d6874f15260c9c97f8a38835b2a9497f90a281e70484001835304d206b414781cd25fe0cb400780f2839b04840d6828f04d2000c1938a390e9e28fa0d6c29d06a606b40e3c57d262647540d041ad86a60a8c38087031f5608a47d341a1800609a496c82c482430484098819f800648a2090c121069a0d547978003019e55fc3818f4682430d5400180cf02423ba4abf87031ddd04861aa8003054601e40b68f36823f3c7c08f8f21054a3baa08fc2a305423b9a05bc69904e1016689883492b61011698c87431b59000e130826906a60d34001916b228a01640228349029a0bac96e8743005f490c1098b6b005e2d6a022c04502fe0d4c001919704c2451499e8355069a45340a384791df501160bf835300060114067834d09be2bfc2ad95b1229a1c9c2fb85fd028e590c12a903680b305fc1a98003008a033c1aa834d00b2137c57f855b045256c439385f70bfa3dfcb21825480b30d4c0bf8003232e0984132916b04d2033c1aa834d00b256c48a682bf035a23542e890e72252084c3a1822080b30d4c0bf800304ca45ac1348355069a0d240a68147057e033c46a85d1225203f498990d30dda12442614003a95e02e4067826502fe02dc02c81ad045216c4134835306aa0d34001963d091e4b9491192ff0692051c873894f071612a2001c003020f439c06dc8bb2d45000e0bf88d50692036c8098ff9201a3bf4807900920163c0c2498363000503f680989df200d036e1a48147289e4d848fc857d050e1b8422180db279655644fe819f02da05bc74b40b984c209a41a980b8816f09841348353016e02e64cd92ff25e61d0c63240b782fe01141a980cf06aa0d3405c84df15fe156c05b8d6d21763dfc38090e502da3eaa05cc35306aa0afa05bc26106a60d548ea899b202215842c7900e807f1fcc12e40018002352422940019c7a00ac038915d1eea00fc0f780c32daa06847f280b91fe602dc0e2800106960d1c8009011023e0a9410581eb1fbe4c741d581070705000603881ef026e524c05c8ff300e207bc0d08fe5203a45747ba82ab038a38f405b80c32daa5a7420a800101fa40aa08cc66f1e7503f68ae8f7501fa0484818855b02da40da07ec0fd07764e848184001882a15942178001206103f605b853d007e00ac98e809126b205b40f8902a817301c40f781a11fca030c09b96d522ba3dd401f8e3d00560d4c1a6835501fa4044aff8119058e047c0e3940900365a7402282610756117c83887bb017240aa0d0c23d018604dcb6a915d1eea00fc71e802b04320734818855b022240dc0d0811f20020d2c0b6901c839b00ac8ae8f75018604dcb6a8ff3016e0864815853d007e04840d08afb1eae0f1c811902709460e9c20a81cc834340ac7f981a1207108662b28569042340c437f903883df01c448481ee8003000481341ef842254e40f7857100f1) (ReplayFast.packedGroup 6 0x260048ae9025e06b45824009825a2c1c3a58008825b04bc58281330012144c584864f09ae14f424d817b00f20b9439d8347025904ce3a2800995f22bc40978b0502522c249728add09a61b5c0978b0502522c242988acf0012129c581412f825e1d24583412f8e862c24330874f15f22bc40978acf258e0dfca1485312c7a2ba41d0851d0696174486f412f8e861d3c57c8af1001e2ac432283db025e2b0cb028a29089a38644fb827b033e356a097c7430e9e2be40078af1011e051c09b8349262d04b62719072825304a439f8b06825318ac0948cf1159d04a65788add090e1b4c433832b029a2ac2073d58b00fe0f9426240df8266039a049c26908010226287927f26fe44aa040c13d00b501d627e808e808f02c4097402786424cf438f871d068e13f42ab8561029a051c0e1805b00065b4c040812d004e011c32f807513b217441b395d12cd2062c9a9407582523c42023c147048e3c4491e8e1d089e4c5c8218e38804f000c02d81c309fa15842ab83210e3e5b4c09683470e3a02040a681470e2201d401080df0de2024c0138047003e515c2e889d9020e1cbc17a4047ad3a011c161824c804f197c044802681270a040dc407580ea09542e895df012504b60a681470af5024e32f843f06ce183cb3195d080eb01d486f40818e22016c0018093037a1bbc0d08081080a50f2049c003281e5b4c99e8181029a016c04987430251024e0a38f1113b204b42e38092825b48f40a38213283a42644e080311e8a2d1c5b54129828e09cc291857a820f31bc0188c88820343ec0a38c07025103860ad816d02de3a4a06fc6f127560b2a066c16f02da3a7a05fceb502d63dd2041c0510a3a1484234407b825a04947ac407593b20aa202ed10102d63b5202dc02b06a20a349b08146805702fc0648f33010601ec01582d1046e146402d845300ee54649e284350432052c6c8405b80060d2c126805d017e03240158237019a020c02d807b06a20d2c17f800305c24dc4022835101920d2c799940502024c3c00d95332a3d017605f80c9005608dc066808300b601ec02e835106960bfc7998003043a01d4070818b280a171421282530c06037c022810181fa052c08340758696000c126402b80f602fc066808300ba0d441a58f33000601d401581ab06a20324799834b05fe069c10e818303ae038408081b10a36220415c80db049203f4731814b0ab6439c74883c10dfe386a0d8c4532a321a6c1c04183849a203c127407b81060d448b581828057000c05f80cd01060d2c1a88f3300ea01ec06482ff0056069c1f3805d075614f48068fdb1fd6072c01f894883571c4c2298d4280f702fc064834b06a2000c99e9519013255ec03d8252834f276498c407580ba032417f800313c2070c03a8245079215741e1933d2a324f0404c93fd003a069ca2e822e834f516c34c869f0e72130c12a81d4819b02fc7998351000603343408a0100be4cf40f083f6819b02fc7998003089203241a8834b03d20b4413a82370a32329c0668557251e4f149174183817e3ccc0648351228a00ac6ce8098819b03246c88143003a4cf40d383f6817f020c05f82e081070b74066806b03c24c24041802b86a2000c388802b228a4cf48508098819b0b74146408380d60d441a580cd05fe020a066c2e103d231741a8834b12aa0464aff899a805702fc1a880032e060b8462e930903b607a44aa9145232e0464066802b13b20534175402ba2d6070c23d88290e4a00ac34c9508819b5b040e1814e817f0d441a5800305ba060c0d881f3019a423414781ab030202fa0d5c34b06a20a3c16e908d22d606ac2df807914ea401c7ed901313b21cbc924428f80b2109a066d37103620d440c180cd069620fc0c09567017d07ce1a88183038640420d8c2dd0362017cac141b1800603341a58460830703341a893910696000c0f9945d049a266c39381bd22d6070c230829305d503361a8939105ba0d2c00180c303064dc414781f3133645ac8a29197019a5a740fe90cd0056017c0d8402b9336000c0ba82eb0ba2276473381c3005635da066c99b0e22091475382eb019a0a4e2e889d8851f0a4c1a8834b000607cc147429386a20b7406181830696000c02f8f9f0526155c42e82b901f90a4e1a89010851f030c05fc35103060d2c00190111fd6401c08c81c315fe155c11b8519201a403c80980bf0cde1cbc50c8e352012402c04894608233404457f900f0dfe4052041c3510696000c03581e12612076c0f482dd049a3a349338a85051e046438992dd0cba14c4041428f8006266c17587270386276208cc0010006070c08c428d8696000c0a381fb05c208ce035834282333fac8038119201907ce0f982330bf615ba0fbd671210a0a4c85d404da3aa013406481f72a2609c4aae813d03c20b82143d55d009a03240fb827106964e7c6f1951284e30cc406742619f82427c15290dc84bf2a2c16a8af68493092439f8fac809b08b414f81f701c23994198804c84bb313ca53423d852208244cc42358c5a10320a1d5ef028508a61d1815084430d2403c42198c1a180c122843e8423567407d826c83e3051c18d955081eb1cfc9a240ed81da03d20eac045202506c631591f483534cf4a8f86370811066697383cb093a535a005c00b176d063e0c78f98832f00a42b840218036008437883b6830b)) (q (ReplayFast.packedGroup 6 0x257c64840d981d21d243a18009162a044c5bb8c710e8603a4004955d04fe0cbc0768c6502161bc43a1800901d216ec2cd80d90e924a9c08681750102055c16487f90eed0436330835f05be51d40868137025a3d7a086c661032e2fac664410b81d21d0c00487490cc2042a076c7430e9203a433080ed0012042e62b80db254e14cc94184f081db1d0c3a480e901b21984004955d14362a9c05c80db0de2000c13f832f0e2a4d845f28267069e4c04967823b05920434085823f028a076426d84df0c6600a43c180ec825b167c10341138e8603a4004874918e21b543308aa723a6036a074c0d925da03a43a180090e92044c0b9812d0672488c617412da5ca0364074811302e614c43a180090e92166c2dd894e82271d0c0048749022503a63a48743001203a4089c74f25ca4b6419c937115a62bb49118b0d078a2bd2074c0d90e8600243a492d90672581c91180e904862cd45a683c516b103a619c922325b20e8406c92e5053a141cb03874300121d2497f939303f6458418284e7239e0ea4074811317ce2f746218bce82271b643a4811318a229f461e857504f20b545ae8c0c82270414089838f18d62fe454f870d0912512416a88151a161fc2089cfb30e063e6a074c339069e539a06cc74f0401032e9458c92818b138426f836b029e568c13640bd8b265472057c1611db101d60b68da680df40dc818853f205501960c380cb1d6d01860f58f9d1f42127c7cd4059a7420e5ca57856a80af00cc41f403b806613fa01ac335019d00ce01d8008805f1d0c0044027889a00c4501400f826e5b4a004c057006a009c0178009011e00a409b803307ce003c1cb814703ea0f4c02c95f103f2079c09581bf026a031202cc14700b219bc8168cf51f9e0594a8c8eb080b302f47fa8fc52a3205947524057806a1984013802f0012023c014813707ce003c190916b072e051c0fa83d305f900d6013802f0012023c014800b026e016401a832122d6041c13486811a3a0ecc02b4059804e00bc004808f0052133c005800f16ea2d0c5ad82690b2e1af41ec8a43166e148457240358012002c02c8c35143202440f6830d006901660178009011e002c09b83e70c5609a433f92430c7e193402c8a0304b22a2c821813a80b301944ce8a1520ba27c2019c033001208041a4808e804f003c0178147004d00be0198200804f002404781370022003c0058009011e15840bf813700c2000c1f38081072e0164013916b1df600bc3c7405980160c84846822d22d6078c02c40618012023c001803300160f9c38896cb267a0324a9083210c7248b42a4801d22d655ec10082bd026e1a0402cc9d9020d00ce004853d006500d6a548aa480670f9c03a400b8b0e0024074808e8013003c0058033006a0024030805900de13e49738b5280df109c556405980c20164182800900de109c1008aab15de2872037c14700c2002427c92e701e22ac451d80f706823c14a5780d103fd018600486d90b0e451427c830525ce03c40a38b5314760b5413c8d4516b90026004817301e213e4100814700de0962004c0090d9a48642c3400980b20c84182839900c200242268427066e0d0405781ed243214bc0be930301e2051c2e880d9150629e454a825d2376297a06cc27b01ee0bb43e087a7052e0b4c0c4915d055d01668a2916b084e002201ac035164228c48b592e7060a02bc40f8aa905aa008c19e87ab0ffe00dc96c81a4806b00d4190802302e6016497380af143e268412b87c10f4e20e455f86f923a502be2138349068101660b9803506421c3c527844d001209ec12b8427260602ac3e08bb30b42069201ad16b004605cc0048337051d00ce01a802300162edc019916b060a295c13d80af175100d6005803300b21c5c06c914509f20c1401a92e704f630ac057c0af23a61e9437c883881b3002c0198059001e051c100806f80f2143c0bd8fd5044e018e040857a80b301643668c6680b3096490c8201245a490c50181ed0dc62a2a019c00b001e2dac5938b5b0d9a4864007814716ca01e4287817b1faa089c06c8b428017003c005803300622d6a019c0330b0e2c7402c969b02fa4c0c0558b25162e090c0d285bd237501660198587163a1c3435d8573103e2aa436c8339091e488cb1e81a504862c5c24493d7272900ce2bf8061101601e410084d1048617440a385b50e9e2d5c287903a801715fc007800b0066016403792192c0a13e434c80f1028e05cc03180a106824c0c28385d10106121c9b39039102a529c37a85d281072a1c22889fe80c716f40a3857f20721744b158a75285619548ed919700c501be2bf842700f2080426885d1028e1d3c26880a102e6020c61685b520750166019805926e208c4011405980de0164972852f034a008c36b827b0e1e12148e98ac5139d0166190833900b101be1008427025d00ce2bf80610c5609a4327867b0b625a6c2408023060a0c840b9823100662682030c2690c9e0184315867b07a206b4388921b09c601e426882e523d2175ca85832121f60d1c03782cf232e0db2005c00f001604b4018811304d201e49488515028e0144545925f01ee40cc9d08f06825b00c45d4400b8afe04b40058ba8825b04b40188c6e825b00c40db8a03025a2a2a097c02302e61d3c563412d84f61b1c0f683072d7d04a60048b09025e2c14094874515f1) (q (ReplayFast.packedGroup 6 0x1df430e92650eae4b5c2c487192be60dc40ca83051406050c1fb4047801205d46388c6d02e21b4c3c0887122d21cc444c96d315ea0c945ac945d04fe556410d4041801214bc2968be70e7e2fa2017c009097e12dc296814b0a7a00bc9e28d150082157409880c90006011c8188eb5204e3c148158ff31b5200b4093918b0382074c0259038808f002402080030aba00bc68a852d278a12fc25b814b093614f4021d0311d6a409c8158da920460ec4059841b00d10106004814b0a5a00bc9e284bf1da6345404584b70a0e126c29e812308963f4c81890271e0a05dc0bc83b1005a073c811849306c61d941bd805307b249fc30f91aa805f002425b814b008200bc823870320b100be004814b0082367c0a381cd0a5a12dc09183291abe35ec87d8149097e368402184c10936037c82c8e51076201542c88163005e39141258127015a011a02ac0d30499011e6bd853d0eca07141a78df0808302040048041096e052c23c90008083002400184bf096e12f4081852f0a5a052c24d81472ab215f421180812aba0cbc05b81d70aba1a946618ed3051215740ba85071c1a107c02090d7212642ac76e8e7b00f6082402340418a7a0104834807b024e3cd2020c00902ea4d9c367881b01fe1e041248171083600ce38190ce805f359c789859509c900ae004802b136a1cfc4d9402b935200bc01589ab067e479c97692230a6209aa017c02f01b226c2017c00901e600ac4d589b30c9e2f2413489a70d7245944d0862301d226a2015c0090e9626ca005d5b3028a038c47540098066002c00440118cfe4fe4020400f8dd6077a004c01100b200ac0a68009001e148c01780d9168229bc1848054805f1b4c9b388150ff61d0c13b86d3005e4524529402f81ee474c24c8b24802300bc0084059805605340a380590012451427c9605060a03c42438f0500c603dc06c8093147d0166017804f872e52bc0ff402f829a04dc9fe8009005e013c02c86b7026e00ac386800f0da6019c041807d14622c840118b25090e118c2398475162e3fdc07b8ac50a3e333440f870304c65872041c0590d6e00ac007914508b611b41828b332c422d0451f8b6907b65a3c572819d01ee2054381943280fb04dc0474067938a11b404789b6809f0364033800f00fa023403e86d30056013c22d91d314c1013e03e86d300b21adc225802b001e474c529804f152d01f609b802b08da5b041828054809f0f642ce86ff009d019e09b807d01e21b4c007844d0056112c033808301b2474c4cc4083805611b48e9898e80fb00ac007807d0da6020c536889908fa5802041c6d303da192c01583db0e1a15cc310883510da226203ec02b0656192c28f9417244221c49b94059826e01f496780d100b101f603e8565026e1c8431c9219029a563c089407d801e4864b3981372d2e00ac03e814d0aba036408381470a4640da03ec14d0e4218e42fb92190e2203c4125820b028e32aa034c36301790156291807d256d00ae034800f029a00ac5a98101029a26f4134840101aa0142015c0090da601a4007802b089a450c91088710e862264631839517c500ae004832b001200ac034812f001e1d0c02a8099029a051c0048d9f17da211c1a4871f068a12b4028852b01064a1c3458a5a80ab00ac0048743029a051c034805502320274b63808f203a273c07c89fe80ab01a48a2809d00a904660a6814700d204bc04c809d1d16023c80e8a87149603e61a28400813b0534034812f001e13e4014809d2be2014403580830c56388a04cc39703fd00ae034812f001e00ac2b08199011e06a40a68009081604b2015c02b00d2003c07c834b013103e60a6834716a626f48a280f901ab2c743ac8a36813300ac03482e3028e0c940018347228a03e499e8175295e3bec04c87031c49026606a899280570534004812f00561d0c004832b00222d5a015c17f028e00ac7fd8147106101a6b02812f001e4ff4099839706920c7c0a3832100d236dc0c08003059a08b40f18135023101a60288147122a01a400180d9150e03dc0a94069922a0c8491681470c721c4403480990a920074abd82bd119a495c039836128a60afc09ac9d9150e0c245ab406980d601a4064836106ba0b8415b88ca826718e4097800f245a5724190826f07ee362c34082bd03c600748338190825f04dc007814d00124ff4047812d08da014406c808398c6020c5ab412d9746292c4e7838d1639044e0a38d9e821b582c865410181b22d5a031c8c52d99003e01792e7072e0d2427c86cd22d618c4004800f06420404952809b00c6554c086852301ee2e9c4ff80911c29018e739856100c5043618289991256294c5438a6f03da0cac897400fa5ce18c4007410b88522f9c2918c0081db1a041e385a903ba1694208400b8e56002a026c31b009903a698684f081b303a43a180090e920364638404d870e000c02640d981b21b64074874300121d243308aa704f20b5406d848701da042c23b40ed8cc21d0c3a480e901b21b6400480ed16ee2a9c13c82d508720024001810d060a0134632410d81022a9c06d92a7295e33a45ae410b96ba3e3c3d240ed81b20a743a1800901d20b8c83c40d98e860024074866101b61d2406c8c91162a03b48af874301d21d240048aa716ee2c5450d832304ae1f043d3883905a600d2076c7490e8600240748b1501b2) (ReplayFast.packedGroup 6 0x1c0484b8f61047a3a0a00fc15b068e156c2b0856500060204989801f220243740b0868113a202841518fc082c30f4c09f84e8803f156c2b0813f000615940c0814d02b60d1c00f804905ee01ac0ae83d315f6001a0aec6811c5a0aa2038c181027e0f4c57d838303c6064a024c06b206e095406c82a900e23e4a00fc15b068e000c0a8806b0e2a06042ad85652a9e547c22982f1291a007c00d804904aa4c4c2ad806482b70204138407d80fa00aa0abc26902fe10dc3404119823208020a9c0cf01020d720a8c31b050d029613380a50975031e0a891dc817f119c7e4405d80ba3eba05dceb5015305bc80e4073817e40da036cfd31de640da035c33f001d007619c800f994201ac96e850726e2488c247963d01b20074050813b001e01b41218b3316962b045a0406d82e602ea00ec01d04d201b200ec26926e24b74911963d0a96054c06380a90aba00740fe94e72b4901b69b8865d244658f403680731aa6350a0a9c65d244619fc2a1868103ba3a3205dc28b181501ae2c3963d0dce1a9c32e81fb2bf602ec03f92f92bb201ac8b08424817745840fd865d0dce02ea03ec09100f9054637386a7066619740fd95fb0b0e58f4ad98151084a256a0a8c06b04ca59020a7c7150a5a0aca01ac73f010d004e04f803500260d1c0a7808f02961d2c3178c61030205fc13a82850c91053e1a3835115ee097c5ad8147064e3fea01ac0130636280c54585b1013e052c3a58c61030205fc13a820518cd004e5458003013e0c5c04080352816475419891f926c215f48e78af71a72004c0ee91a5010900d60408a8b013e0c5c0a38ff9006a097a0a6c14d030245620a6d57f13c2013a024c44111ce01249ad4077886a102c03b954c829703640a4c3570139050e6a68150827b05ac12840d587a6050400a40cb95261cfc06a40098012032a085c009021502e600480b881b7002406d413b801241b209cc00914e104d600482228243002409041338012298a097c0091b5904b60048a40824f00244cd41238012414a08cc00909b1044e00485ce82070024b584101801226fa07cc009048103d600492a281e7002463b40f18012322a076c00915e903a60048c7c81bf002455140d580122a42069c009190103460048bae8193002462940c580122c4205ec00917f902de0048bc08167002464940ad8012286a051c00916e5027e0048c70813b0024636409380123232047c009064502360048a2c81170024553408780122a22041c009177901f60048ac880d3002452a406780122822031c009142d016e004863c80b30024619405580121402029c0090d9d011e80381671f91011609f8110808707dc72f4041801241da019c00901b241da017c0090a05005e0a48d48800b0024296814b002e00640048017000601042ae814b1b520024020814b000a00bc00b80330a5e1cfc6ec834706620e2c5ba4041801200cc00b855d000a14bc0a58507028e07ec0bf80030662016c129945d01b20d5c06786050d7203d40f8840f09ee4272019c009002e14b40a5801900663cac0a340338012052c29680170ab600642ae849b0a7a05fc001818101fe1a041b291fd1eae010a00cd5590001005e0048005005e14bc296814b002e002406c824906ae1cfcabe86b90eb62194af98a1926aa011a00bc009005e14b40a58019008e09a4795844506624f141af8e8d18ba5c0c0ed92f9002e367a002c009005e14b40a5803304d20104002805500a61c5479581fb06620114194835f060604e40c64053828e014c5ef4055801200cc0028041005e14b40a5857127420114023c14700022f7a022cf2b278a0732002c0090066052c29e855d0ab605fc0c08045006609a42ae8ca70d0206040bf8331000a011c8b081dd054d011624d8147000209a434083651eae03b40214041801200cc297852d02960c940238045162a0c9c0208b76808f0024019802f0de200642ae80810fd649a40f7401980125af416f82dd0032017c0914045801200cc296814b1e4e0106795800100a60104aac80c48033194c27084df0966156400c91290cfe0ab43404041ab1655642b84033801214bc29685070066133c06d80d904921af463683db15ca2a8a019c52f0a5a00cc00480d9049201146368c9316e6192c36987c68067002401980d918d900ce004802f0a5e14b40a580d904922a8c64983db066200cc04080410de231a2020c0810142302419690c48067002406c85070a5e14b41248c93066207ec017814b02464d54019804701420cb40208fca808f481c020c32902bd00ce004844b154600cc58886f1240e09fc16590d9065203ec05140338da60cb42d187ef10d6057415a402fa2ba002425f84b7029600bc813910b1a2a36840408032805f002425b814b008200bc2b891130262016c2d3402f801214b425b8041008e00bc0a5855d00aa367c8188f0500a2073c249902280ab00242ae809f005e052c0a481472b66345407181cd1af64f3c043832501b201541af80df0499015623f8a8706360d3c0b1959516a1011e004814b008e15740298eb51a2a357a029d58b0001011e2b8902b2ab23b6a020c009005e010425b852d0296112c20d84190ae2000c0238da90cde556476540478012052c25b85710262000c0ba802f0082040c297852d0a0e0604023873f0d720d5c34080ff194e05c42d88c670efe)))) (q (q (ReplayFast.packedGroup 6 0x1346a6801a809b036405d8003003617ec30187130022013402a80730a29006e00180d90176030c57f80c50102026c22981270036403c3818efa824f023c1a3813a8177000405d409181b2024205dc0c50136404481b8347017504060628013007d031603c80c5011e0d1c001800f02c2220403c83490001031603c809b0692404204dc305024e036404d8101018a01e2080c09b01b2049c1828101018b05fc0624101807e026e09380d901360c142cc812701b204cc0a68101025e145c03c8305028504ce06c8127060a04cc0b1812f0a56050c182812701b205840b1c09b0b31058629c80050a75055e7638f288253312c0eb81288013055c004414f829e0022008c01100110576224800882b708d40044151a46a00220a6ca27001103fe07f80088297086c00441498472002209fc445001104f6174800882770854004412990ba002208fd28f001104763f58008822b135400440978cc2025a088c3f50011016602c8008820f1044004410584d20022081cf2b001103de653800881e72cfc00440ed9a3a0022074d5c70011038e663800881bf198489a40db8a6e002206bc5050011035663d800881a3181c00440c98d2e0022062c8790011017e02f8008817b19845f540b3a50e0022055d231001102a62e580088147172400440a18ce6002204ec6530011026e3178008812b18b400440938c520022048c46d001101ce22e800880d7118c004406388e6002202dc66100b5013633f8008806f1a04004401d84d20072010c27f01c9007606c80098042002496c804c8013008401b8009003a126c03980a10516018c035839e80e70cdc039408383ca08ca02cc71300b101ce00796b880e305b409e406f83d2035202cc62d07f10086010805880c700745a04059803a30d2026c01d181500de028801d803a1d2c004401d803a008401b401d803a080201bcc6f006e315402c829a806f002439f8063006e013402cc487001208040838aa521c20c5c02c903d16ea2efcaae8633143218949c792eb116221941b88bff0ef20252031c04d0291016608a830b04f617942f182ed244a578a020c3610066033a01bc04d008209cc0208715006e2a1c004938f10c21e9c18c80a1181211da01bc03713fd015e38a80368083013402084870142013400486d900ae148c552831704f2302436285df16b9015e38a80090e7e244c01b8a18809b4bb41004037aaba0c6c10b40218e7e002601080b3001200dc374807925b5008639580570013037c35f8009013a00dc05580b30042133c02c848701ee125c9418072804300dc06f80090de201bc0028387004204240408003030205fc86f857b028e56cc005871b04fe0cbcaae906f00fe0b240318b670ad23d5c048841301050026062806f006e01c40598009013614b41968093070e0134001818102fe018c04090df0146302406f40a3a006431c2be82f32aa21314a8a820c812700dc037809d0376016404984870bda21a48e88072813702f403880b3018a168c43491d1013a0164243807280e300dc3e9813a80df027401b85210a4602cc96380bc806f032403780b3013a122406f96cd102a1fec01b805880df01bc9b880c480df0a7403880b3018e0074074806f014501ceb66809c80e30cb40648529020a037c08e87b31012599402c406f814209f4064809d064e144c24484591129014e93f86870349013e0898a0a80670ce41348331066a00ca024d4370de5010e3a2872f06560cb43958057024209a439f8103236a1414aae844517ca01fc0eb80cb00ce18b4314809b00f2034407980911c9d00fe0218049007600fc8f793090f9e4754808806f02010126021813123de13b2021c03b000201ca01fc3470076071c05490368037006c8ae8081068e0dd42b180c315fe012401f816d1ee23d9c7b980431ec900fe1ba856301862bfc01f404986ea158c0618aff206640b47fa8043200500fe80c8fed2036010c7fd401b8092457402780fd03920d2c7fc856301862bfca04801b2a76403c01f900c809f01248ae837503910126a57830508a601242a38cf8809352bc022d3a1005200ea021c81d007f0744b4e8415007e212a018c02506bd00ae0968a92804b01e49728024804f038c16b402584d2015a00fc013044d006680f8f0720063f9c7f08bb9024a06ba009c5610026020400c813f09d20f4c0a380d72001006600f92ed0026156c2b08565006600640a380010b5a01ca00cc56109be0e0c00c888e803f158400981470ab6159407f80530002005c03984b108aa0b0405d90368027000c0a88081295e15942b0855b0302012400f802500e241bc022806b0e2a3d7486e90950522009c07f805308aa098401580131442244c046402781b2438439f80de804b449438090dc803f1594027801f0092137c1c1800302a21c540c085610aca020406d868101fe172c022807120de014c22a806b004a04a400985230061004e009873f01d90096012801307f600d407b811f068e010a012c523006202e40128a9b004e321431284870db221f206dc0490006054403580d90296036c0508523090e1b640598a19154a18943624049803e137c1c18081065e09fc37881b50591007e0ad8347000605440c0801f04fe06cc00f815b068e02040a6800302a201ac0c0855b0ac2159409f80491ada0b1c08881d70d0238b40ae90af21ba) (q (ReplayFast.packedGroup 6 0xc94008950500c74b3c03a84fa80b7018c0248325008600c4169804d00b600ea02ac11100a9016e063804701b20484015813f012609e41f0874b18f10126192805b009201f40004049800a016c19280490036022403b405b80b60604009817f064a07ec00095b3000e00f4aac8067026e01141738afb01b2028a033c0710acd018e19281528077019c01d807300c60c940028001010f007403ec1fb070e09b4041953080cf00ec0398063064a031c09a806700ee01fc03e8dd52a0a051406e808701130074ac580d9069200dc1778570810f13ec014813701b20414177803680fb019c1928073007601dc03f8a1080ef031c00091532a0a0d2429d8d9f08660262033c07300c607ec192807700ce0c0a03bc063007601cc19284e700220d240af403b80e601ec02b8025009e01cc063807700f601e401d92cf09f501ee03c800080ef03d405a4073864a007c8b081fb00c6016400180c700b60004039810b026a197c25d84c5088e039ca96804480b70c9402b916103f6000c063871500f2083c0b0834902fe060432f84bb021e111c01f80159eae0b9c57d80770b8a016c00a4073818e018c0408325019e007c18280570006000486f959d2aa216c48378073065a02b404580d905aa09e409f809310a203c2039c08d16ce036403e8103011e036a031c32517ca01cc0318069804e00f2031c01f010209fc06382cb0de204d4031803b023213ba031c0c703f609fc5f2808105961bc409a91612aba341c0d18189058e007caa8959d0006473c4af871507060eac031820f02c20d2425d843b021e036409a82890006032407f811501720e6400c807b1c2e022403480f9010e04e438191228113330c0ab80a71905018e044856701b2018a044c02f21be032404b863301bd01ce5f292cf00e655749b08305018e03640238043027e027c0698095011202da039c1fb2aba2f94192801d009e01cc04182df00de02461c3801d018e0244085813501b20522048c38712be13ec09b80d9027e024c079406f818e0584019865f014a065c223806f11b1006e192801a809f0c94a828d150037006c027407397ca0074136406f81b203b2027c0c709760584027406d820a05742df938118b9019e0728bd680cb15c4a918036807f38b401b403d81b2040a019c03321f615741a4803d1af602447a4403d8aba00f2019c0052b1615741a4815f01b243c40a84023803a0d7a010c0bd09d50066af3810d0045005605480a30029004600d8066801f10bc1e18534800301b4000800f01de005a007c01100da003c0328453000200fc009801920363bfc71b8155200e0d441414019800201b4007801100ca114c00c803f002605b47b98e271dc6055407e83510e063d9a00cc001002201b4007806508a638fc783803f0026055480983510af5003e0368001002e0084036801722a6523401f800f000202048ae8003030205fc903827f0bfe03640a580d1016615a483782c900321bc412a402183f60162008c715002d000600080210c0610b42fd8033002200fa010c01700420cc40954021804201cc01f4021802e114c01f8021026e367a010c021007e026c1d784b9066201ba04dc02108a606fc01f91e70066367c739802f1a4a053c0554021802e07ec010806d8662005a010c1bf00420c0a01fc03f00760006000806c811f4aac07b407181b201aa037c6e12711006e00d80711d3205947bd406581c20192033c04f1a6901762a0820080b315f496690d2809f1e24762404d8636005a023c04f02261cfc033404581b200da020c05d019a3b840b48fc0807b03ec020402d86fa39b200bc147002d006e038816702de3a5200bc017003600ec016401b802e00ec00d8045011e08946d4803c8037005c022876f0002006c022804d002e1dbc036403d802e006c0268045020a00f43b7802d011e087c023951900d9011e3b7805907fa038c28a9036807b006c01b803d008e010201ec01700360134022803d141a0802023c11d011d00f6ad1806f0182011a00bc04d008a006c00b80b1005204dc0a0803d01b203b401b81e92b46339c023c8cb056e04aa01ec01b0162026c1a78033008e00f2008c0d9002102c600d80170082023c09b80d90239005e00d804d008a005c229806c809b01e41a4801700360114283803d011e087c112822b00f20014058804d0a0e00f4047811d00f20d24283803d011e01141128da881631c4c00787330aee03a41d08196809b15dc2188160808b006c0228d9f009a006c0228847011e367c73980b1007502d6069850f013d02c66cf813701b203540a680ab827a042a026c3490099011600d8045016901ce9d08386808b006c022404d803600ec6cf403d8036026c01e802d0442415a01ec02d0036026c0bd803d108e01341148349040101366988452807b00b400d809b22ba4e840e4802900f100b600d809b19f23a2c6a4915d08a602fa00dc003013601cc02680bb0102006c01e816b1ff23fac7b481d1016245740988efd038600b4092900d083a1514337926107760404807401b813601cc00d8ea880e7013400d80bb0102023c1a38003003e038409881c300e63ac4752866f015501ce0b78368809b006c05d80c5010205d404d900320263adc047803d0406000c00f84ab1fea40cc0b481d101623ddc12d915d02621e8478381c3005a15e4816401b818a) (ReplayFast.packedGroup 4 0x8840028064801b002438a8453039a0d2409e809080170cbc011955d00d20cbc163827f05961bc400480c700065544ace817f0026060406c800b008a03dc7ab815b005e006438190fc8017083c2b1806b04aa4402004c325018e1c540fd803b001e55745f29361060a009435c80090a0e05841a48033000a0294aa7800b02ea000c0bf80811ada12ec683810f0c2600fc38c804b10b6219420588110ef2014c0ac904300a22bac01a400b801e0024012832517ca007413682df00dd0026007802512be2f94aae803b00121bc4084800b003a013c006813d026e00a4010826c8017003c00486f1004a2f94009800b00fe00f2004c00f004a2f948e7803b01b20022006c00f17ca5574192804f001a00b48ae801a801b009c031400997ca041408180d7036a023c004838704da00340c2400982fe0604aac82450012047a012c00f17ca473c192895f018e009403c80d9013a040c06b8085004e06d40a280eb0056144402191ef0102007c083813f0142437a021c715001e07ecaae8be500f20364012809d0206009c02a807080570c9437894b90235003e00e805b003e020402491ef26120c940fd8059018e1c5403c803d0002030caac80070cbe0364047803701ce003c0218121005601cc16a806080e7048c6244037820e00dc2d4811e80e3))) (q (ReplayFast.packedGroup 3 0xc063871503f6003c0268033003a004c0bf8181000e01140b091610976005408740138016031c00980a502c1004e000800f000a007402680092a9e0844736400f803a054a005c0010006021c00280010026002c03395588017000400280030afa0102002c0d9019200ba000c07b000a0d24000400580124072001cbe500d20cbcaae8009018e001403c800b00065544ace8081058e075c00f80471cd6003402e8f14801b04b4065400b81b200141978031020a1c54034800500f20cbc00884530012066caae80c705ba03ec08b8039015e011c0948eb8800b01a4197800b01020b7c16e80fb01b2041402f800d0022) (q (ReplayFast.packedGroup 2 0x11c057808302523302005c007000a00040018079002241d413640078002000c2be80050012031c00380c318ba0032003c01f0002000c2be80d9000a0024063800b05ee0d4498491ef00f20034aac808f000e027409f803701420bd2006c079031e048416a800c80170364002806d019d001600580050002) (ReplayFast.packedGroup 1 0x2e0cc400e800706ba0004003826d000a01e4005871508a6000417b800701b2015c0018009018e41d407d819b022e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36049 : (runProg 6 (evenMask 217) (s36049,get4 s36049 0) p36049).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 29] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h13 h14 h15 h46 h60 h64 h78 h79 h87 h90 h96 h106 h109 h124
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36049 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,(R (R Z7349 u13 13) u46 46),(R u1 Z5 1)⟩,⟨(R u117 Z1069 117),(R Z5170 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1965,Z5752,Z1965,Z1965⟩,⟨(R u117 Z2742 117),Z6682,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4149 u106 106),Z7513,(R u65 Z213 65)⟩,⟨(R u121 Z1276 121),(R (R Z5390 u90 90) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2082,Z5852,Z2082,Z2082⟩,⟨(R Z2910 u128 128),(R Z6879 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4490,(R Z7791 u46 46),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1498,Z5493,Z1498,Z1498⟩,⟨(R (R Z2398 u78 78) u109 109),Z6158,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z7062 u13 13),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4720,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1750,Z5661,Z1750,Z1750⟩,⟨Z2572,Z6390,Z2572,Z2572⟩,⟨Z3467,Z7197,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,(R Z7368 u13 13),(R u65 Z31 65)⟩,⟨Z1113,(R (R Z5317 u90 90) u106 106),Z1113,Z1113⟩,⟨Z1998,(R Z5770 u106 106),Z1998,Z1998⟩,⟨(R u53 Z2760 53),(R Z6744 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4290 u90 90),(R Z7639 u46 46),(R u15 Z290 15)⟩,⟨Z1346,(R Z5411 u90 90),Z1346,Z1346⟩,⟨Z2196,Z5974,Z2196,Z2196⟩,⟨(R u121 Z2934 121),Z6914,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4558 u106 106) u109 109),(R Z7844 u46 46),(R u4 Z555 4)⟩,⟨(R u96 Z1541 96),Z5526,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u15 Z2416 15),(R Z6236 u13 13),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R Z3205 u128 128),Z7098,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z888,Z5090,Z888,Z888⟩,⟨Z1813,Z5679,Z1813,Z1813⟩,⟨Z2635,Z6474,Z2635,Z2635⟩,⟨Z3550,Z7245,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3835,(R Z7407 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 Z1163 87),(R Z5338 u90 90),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2025,Z5796,Z2025,Z2025⟩,⟨(R u53 Z2807 53),(R Z6777 u13 13),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4346,Z7699,(R u68 Z361 68)⟩,⟨Z1379,Z5447,Z1379,Z1379⟩,⟨Z2234,(R Z6040 u13 13),Z2234,Z2234⟩,⟨(R u57 Z2951 57),Z6941,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4608,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u87 Z1597 87),(R Z5547 u106 106),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u64 Z2460 64),(R Z6273 u13 13),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨(R u64 Z3266 64),Z7134,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z970,Z5109,Z970,Z970⟩,⟨(R u68 Z1848 68),Z5707,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u60 Z2681 60),Z6526,(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3593,(R Z7287 u46 46),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3876,Z7459,(R u68 Z164 68)⟩,⟨(R u96 (R u87 Z1210 87) 96),(R Z5369 u90 90),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2062,(R Z5822 u109 109),Z2062,Z2062⟩,⟨Z2859,Z6839,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z422 65),Z4386,Z7736,(R u65 Z422 65)⟩,⟨(R (R Z1444 u90 90) u124 124),(R Z5469 u106 106),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨Z2275,Z6110,Z2275,Z2275⟩,⟨(R u57 Z3013 57),(R Z7031 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z712 15),Z4676,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5568,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2493,Z6326,Z2493,Z2493⟩,⟨Z3352,Z7170,Z3352,Z3352⟩⟩,⟨⟨(R u68 Z1010 68),Z5144,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1907 117),(R Z5725 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2723 53),Z6610,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3671,(R Z7317 u13 13),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3722,(R Z7354 u13 13),(R u1 Z17 1)⟩,⟨Z1088,Z5176,Z1088,Z1088⟩,⟨Z1971,(R Z5756 u106 106),Z1971,Z1971⟩,⟨(R u117 Z2747 117),(R Z6715 u13 13),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z225,(R Z4158 u109 109),(R Z7527 u46 46),Z225⟩,⟨(R Z1282 u90 90),(R (R Z5395 u90 90) u109 109),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2095 57),Z5859,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),Z6886,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z523,Z4510,(R Z7819 u46 46),Z523⟩,⟨(R u14 Z1506 14),Z5498,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2402,Z6186,Z2402,Z2402⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7066 u13 13),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z825 1),Z4732,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1763 u106 106),(R Z5665 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2582,Z6410,Z2582,Z2582⟩,⟨Z3495,Z7204,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3783,(R Z7380 u13 13),Z35⟩,⟨Z1119,(R Z5321 u90 90),Z1119,Z1119⟩,⟨Z2007,(R Z5775 u106 106),Z2007,Z2007⟩,⟨(R u117 Z2780 117),Z6755,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4309 u90 90),Z7675,(R Z329 u79 79)⟩,⟨Z1353,Z5419,Z1353,Z1353⟩,⟨Z2212,Z5990,Z2212,Z2212⟩,⟨(R u121 Z2939 121),(R Z6922 u13 13),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4566 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1566,(R Z5532 u106 106),Z1566,Z1566⟩,⟨(R u15 Z2420 15),(R Z6248 u13 13),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3209,(R Z7114 u46 46),Z3209,Z3209⟩⟩,⟨⟨(R Z915 u90 90),(R Z5094 u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1817,(R Z5686 u109 109),Z1817,Z1817⟩,⟨Z2649,Z6493,Z2649,Z2649⟩,⟨Z3568,Z7254,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3841,(R Z7430 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1169 87),(R Z5354 u90 90),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2029,Z5801,Z2029,Z2029⟩,⟨(R u53 Z2818 53),Z6791,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4355,Z7703,(R u68 Z371 68)⟩,⟨Z1389,Z5452,Z1389,Z1389⟩,⟨Z2239,Z6054,Z2239,Z2239⟩,⟨(R u57 Z2955 57),Z6948,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4622 u109 109),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1637 96),Z5554,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u64 Z2464 64),(R (R Z6280 u13 13) u46 46),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z7141 u46 46),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨(R u4 Z980 4),Z5114,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1857 68),(R Z5711 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2698,Z6550,Z2698,Z2698⟩,⟨Z3613,(R Z7297 u13 13),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3882,Z7474,(R u68 Z168 68)⟩,⟨(R u96 (R u87 Z1217 87) 96),(R (R (R Z5374 u90 90) u106 106) u109 109),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2067,(R Z5828 u109 109),Z2067,Z2067⟩,⟨(R u64 Z2876 64),Z6850,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4396,Z7745,(R u65 Z430 65)⟩,⟨(R Z1470 u13 13),Z5475,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6125,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 Z3037 121),Z7042,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4690,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u65 Z1694 65),Z5573,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2502,Z6338,Z2502,Z2502⟩,⟨Z3359,(R Z7178 u13 13),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z1016 68),(R Z5150 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1937,(R Z5731 u109 109),Z1937,Z1937⟩,⟨(R u53 Z2727 53),Z6630,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3682,(R Z7332 u13 13),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R (R Z7358 u13 13) u46 46),(R u65 Z22 65)⟩,⟨Z1097,Z5181,Z1097,Z1097⟩,⟨Z1975,(R (R Z5761 u106 106) u109 109),Z1975,Z1975⟩,⟨(R u117 Z2752 117),(R Z6727 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u14 Z248 14),Z4188,(R Z7553 u46 46),(R u14 Z248 14)⟩,⟨Z1302,(R Z5401 u90 90),Z1302,Z1302⟩,⟨(R u121 Z2125 121),Z5868,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2926 57),Z6898,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4524 u109 109),Z7830,(R Z541 u79 79)⟩,⟨(R u14 Z1510 14),Z5504,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2406,Z6206,Z2406,Z2406⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7077,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5078 u90 90) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,(R Z5670 u106 106),Z1787,Z1787⟩,⟨Z2601,Z6430,Z2601,Z2601⟩,⟨Z3503,(R Z7223 u46 46),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3791,(R (R Z7388 u13 13) u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1125,(R Z5328 u90 90),Z1125,Z1125⟩,⟨Z2011,(R Z5782 u106 106),Z2011,Z2011⟩,⟨(R u117 Z2784 117),(R Z6767 u13 13),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4314,(R Z7683 u46 46),(R u4 Z340 4)⟩,⟨Z1367,Z5425,Z1367,Z1367⟩,⟨Z2219,Z6006,Z2219,Z2219⟩,⟨(R u121 Z2943 121),(R Z6926 u13 13),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4585 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z5537,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2435,(R Z6256 u13 13),Z2435,Z2435⟩,⟨Z3237,Z7120,Z3237,Z3237⟩⟩,⟨⟨(R Z940 u23 23),Z5098,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u4 Z1827 4),Z5692,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2666,Z6502,Z2666,Z2666⟩,⟨Z3575,Z7262,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3860,(R Z7440 u46 46),(R u4 Z154 4)⟩,⟨(R u87 Z1178 87),(R Z5358 u90 90),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2038,Z5809,Z2038,Z2038⟩,⟨(R u117 Z2835 117),(R Z6814 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4366,Z7715,(R u68 Z378 68)⟩,⟨Z1393,Z5460,Z1393,Z1393⟩,⟨Z2243,Z6078,Z2243,Z2243⟩,⟨Z2999,Z6992,Z2999,Z2999⟩⟩,⟨⟨(R u14 Z664 14),(R Z4636 u109 109),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u96 Z1644 96),(R Z5559 u109 109),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u64 Z2474 64),Z6294,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨(R u64 (R Z3288 u32 32) 64),Z7156,(R u64 (R Z3288 u32 32) 64),(R u64 (R Z3288 u32 32) 64)⟩⟩,⟨⟨(R u4 Z987 4),Z5132,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1863 68),(R Z5716 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2713 u124 124),Z6578,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3639,(R Z7302 u13 13),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3886,(R Z7479 u46 46),(R u68 Z172 68)⟩,⟨Z1224,(R (R Z5380 u90 90) u106 106),Z1224,Z1224⟩,⟨Z2072,(R Z5837 u109 109),Z2072,Z2072⟩,⟨Z2895,(R Z6859 u46 46),Z2895,Z2895⟩⟩,⟨⟨(R u14 Z446 14),Z4408,(R Z7759 u46 46),(R u14 Z446 14)⟩,⟨Z1475,(R Z5482 u109 109),Z1475,Z1475⟩,⟨(R (R Z2318 u13 13) u46 46),Z6131,(R (R Z2318 u13 13) u46 46),(R (R Z2318 u13 13) u46 46)⟩,⟨(R u121 Z3041 121),(R Z7049 u46 46),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 (R Z727 u13 13) 15),Z4708,(R u15 (R Z727 u13 13) 15),(R u15 (R Z727 u13 13) 15)⟩,⟨Z1712,Z5580,Z1712,Z1712⟩,⟨(R Z2506 u128 128),Z6358,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3427,(R Z7182 u13 13),Z3427,Z3427⟩⟩,⟨⟨(R u53 Z1043 53),(R Z5156 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1949 u46 46),Z5737,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2732 53),Z6646,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3691,(R Z7338 u13 13),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R Z7364 u13 13),(R u65 Z27 65)⟩,⟨Z1102,Z5189,Z1102,Z1102⟩,⟨Z1983,(R (R Z5766 u106 106) u109 109),Z1983,Z1983⟩,⟨(R u53 Z2756 53),Z6737,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4266 u90 90),Z7578,(R Z276 u78 78)⟩,⟨Z1313,(R Z5406 u90 90),Z1313,Z1313⟩,⟨(R Z2161 u46 46),Z5962,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2930 121),Z6908,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z546,Z4550,(R Z7837 u46 46),Z546⟩,⟨(R u14 Z1520 14),(R Z5522 u106 106),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2412,(R Z6218 u46 46),Z2412,Z2412⟩,⟨(R Z3183 u46 46),Z7085,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z875,(R Z5084 u90 90),Z875,Z875⟩,⟨Z1799,Z5674,Z1799,Z1799⟩,⟨Z2611,Z6454,Z2611,Z2611⟩,⟨Z3531,Z7239,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3809,(R (R Z7393 u13 13) u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 Z1158 87),(R Z5333 u90 90),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2020,(R Z5789 u109 109),Z2020,Z2020⟩,⟨(R u117 Z2788 117),(R Z6773 u13 13),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4330 u106 106),Z7692,(R u4 Z347 4)⟩,⟨Z1375,Z5430,Z1375,Z1375⟩,⟨Z2224,Z6022,Z2224,Z2224⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z6930 u13 13),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4592 u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R u87 Z1588 87) 96),(R Z5542 u106 106),(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z6266 u13 13),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨(R Z3260 u128 128),Z7126,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u87 Z954 87),(R Z5105 u106 106),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u4 Z1834 4),Z5698,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2670,(R Z6517 u46 46),Z2670,Z2670⟩,⟨Z3585,Z7281,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3868,Z7451,(R u68 Z160 68)⟩,⟨Z1182,(R (R Z5363 u90 90) u106 106),Z1182,Z1182⟩,⟨Z2056,(R Z5817 u109 109),Z2056,Z2056⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6826,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u1 Z396 1),Z4378,Z7724,(R u1 Z396 1)⟩,⟨(R u60 Z1410 60),(R (R Z5465 u106 106) u109 109),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨(R u60 Z2254 60),Z6094,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z7018 u46 46),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R (R u14 (R Z676 u13 13) 14) u46 46),Z4666,(R (R u14 (R Z676 u13 13) 14) u46 46),(R (R u14 (R Z676 u13 13) 14) u46 46)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5564 u109 109),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2485,Z6310,Z2485,Z2485⟩,⟨Z3333,(R Z7163 u46 46),Z3333,Z3333⟩⟩,⟨⟨(R u68 Z1002 68),Z5139,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1879 53),Z5720,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2717 u124 124),Z6589,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3645,(R Z7309 u13 13),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4126 u90 90),(R Z7484 u46 46),(R u65 Z206 65)⟩,⟨(R u57 Z1239 57),(R Z5384 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2078,Z5842,Z2078,Z2078⟩,⟨(R Z2906 u128 128),Z6872,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z464,Z4420,Z7766,Z464⟩,⟨Z1487,Z5488,Z1487,Z1487⟩,⟨Z2388,Z6146,Z2388,Z2388⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z7056 u13 13),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4716,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨Z1729,(R Z5653 u106 106),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6374,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3456,(R Z7186 u13 13),Z3456,Z3456⟩⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),Z5161,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1959,Z5745,Z1959,Z1959⟩,⟨(R u117 Z2738 117),Z6666,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3708,(R Z7343 u13 13),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3718,(R Z7350 u13 13),(R u1 Z7 1)⟩,⟨Z1076,(R Z5171 u109 109),Z1076,Z1076⟩,⟨Z1966,(R (R Z5753 u106 106) u109 109),Z1966,Z1966⟩,⟨(R u117 Z2743 117),(R Z6690 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4150 u106 106),Z7514,(R u65 Z214 65)⟩,⟨(R u121 Z1277 121),(R (R Z5391 u90 90) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,Z5855,Z2083,Z2083⟩,⟨(R Z2911 u128 128),Z6881,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z493,Z4494,Z7809,Z493⟩,⟨Z1499,Z5494,Z1499,Z1499⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6162,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z7063 u13 13),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4729,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1760 u106 106),Z5662,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2573,Z6394,Z2573,Z2573⟩,⟨Z3488,(R Z7198 u46 46),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,(R (R Z7373 u13 13) u46 46),(R u65 Z32 65)⟩,⟨Z1114,(R Z5318 u90 90),Z1114,Z1114⟩,⟨Z2001,(R Z5772 u106 106),Z2001,Z2001⟩,⟨(R u53 Z2761 53),Z6745,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u87 Z310 87),(R Z4294 u90 90),Z7649,(R u87 Z310 87)⟩,⟨Z1347,(R Z5413 u90 90),Z1347,Z1347⟩,⟨Z2198,Z5978,Z2198,Z2198⟩,⟨(R u121 Z2936 121),(R Z6917 u13 13),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4561 u106 106),Z7846,(R u4 Z557 4)⟩,⟨(R (R Z1551 u78 78) u90 90),Z5527,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u15 Z2417 15),(R Z6238 u13 13),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3206 u128 128),(R Z7103 u46 46),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z911 u90 90),Z5091,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1814,(R Z5681 u109 109),Z1814,Z1814⟩,⟨Z2639,(R Z6478 u46 46),Z2639,Z2639⟩,⟨Z3551,Z7248,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3837,(R Z7419 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u87 Z1165 87),(R Z5339 u90 90),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2026,Z5797,Z2026,Z2026⟩,⟨(R u53 Z2808 53),Z6784,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4350,Z7700,(R u68 Z365 68)⟩,⟨Z1381,Z5448,Z1381,Z1381⟩,⟨Z2236,Z6042,Z2236,Z2236⟩,⟨(R u57 Z2952 57),(R Z6942 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4614,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1633 96),(R Z5550 u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2461,(R Z6274 u13 13),Z2461,Z2461⟩,⟨(R u64 (R u60 Z3269 60) 64),Z7135,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨(R u4 Z973 4),Z5110,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1851 68),(R Z5708 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2693,Z6534,Z2693,Z2693⟩,⟨Z3594,Z7290,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3877,(R Z7464 u46 46),(R u68 Z165 68)⟩,⟨(R u87 Z1212 87),(R Z5371 u90 90),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2064,(R Z5824 u109 109),Z2064,Z2064⟩,⟨Z2865,(R Z6844 u46 46),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z424 65),Z4388,Z7738,(R u65 Z424 65)⟩,⟨Z1447,(R Z5472 u106 106),Z1447,Z1447⟩,⟨(R (R Z2289 u106 106) u124 124),Z6114,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z3014 57),(R Z7037 u13 13),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z713 15),Z4679,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u1 Z1663 1),Z5570,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2495,Z6330,Z2495,Z2495⟩,⟨Z3353,(R Z7173 u13 13),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z1012 68),Z5147,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1909 117),(R Z5726 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2724 53),(R Z6614 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3674,(R Z7318 u13 13),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3724,(R Z7355 u13 13),(R u1 Z18 1)⟩,⟨Z1090,Z5177,Z1090,Z1090⟩,⟨Z1972,(R Z5757 u106 106),Z1972,Z1972⟩,⟨(R u117 Z2748 117),Z6716,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z228,Z4166,Z7528,Z228⟩,⟨Z1290,(R (R Z5396 u90 90) u109 109),Z1290,Z1290⟩,⟨(R u57 Z2100 57),Z5862,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2920 57),Z6892,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z529,Z4512,(R Z7823 u46 46),Z529⟩,⟨Z1507,Z5499,Z1507,Z1507⟩,⟨Z2403,Z6189,Z2403,Z2403⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7071,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5073 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1764 u106 106),(R Z5666 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2585,Z6418,Z2585,Z2585⟩,⟨Z3498,Z7205,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3786,(R (R Z7384 u13 13) u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1122,(R Z5323 u90 90),Z1122,Z1122⟩,⟨Z2008,(R Z5778 u106 106),Z2008,Z2008⟩,⟨(R u117 Z2781 117),(R Z6760 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z334,(R Z4310 u90 90),(R Z7678 u46 46),Z334⟩,⟨Z1358,(R Z5421 u106 106),Z1358,Z1358⟩,⟨Z2215,Z5994,Z2215,Z2215⟩,⟨(R u121 Z2940 121),(R Z6923 u13 13),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4574 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u15 Z1569 15),Z5533,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2421 15),(R Z6249 u13 13),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3211,Z7116,Z3211,Z3211⟩⟩,⟨⟨(R Z916 u90 90),Z5095,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1818,Z5688,Z1818,Z1818⟩,⟨Z2660,Z6494,Z2660,Z2660⟩,⟨Z3569,Z7255,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3854,Z7432,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1172 87),(R (R Z5355 u90 90) u109 109),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2030,Z5802,Z2030,Z2030⟩,⟨(R u53 Z2820 53),Z6796,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4356,(R Z7708 u46 46),(R u68 Z372 68)⟩,⟨Z1390,Z5453,Z1390,Z1390⟩,⟨Z2240,Z6058,Z2240,Z2240⟩,⟨(R u57 Z2956 57),(R Z6978 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4624 u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 Z1638 96),Z5555,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u64 Z2471 64),(R Z6282 u13 13),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z7142,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨(R u4 Z982 4),(R Z5128 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1859 68),(R Z5712 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2699,Z6558,Z2699,Z2699⟩,⟨Z3620,(R Z7298 u13 13),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3883,(R Z7475 u46 46),(R u68 Z169 68)⟩,⟨Z1221,(R (R Z5375 u90 90) u106 106),Z1221,Z1221⟩,⟨Z2068,(R Z5830 u109 109),Z2068,Z2068⟩,⟨(R u64 Z2877 64),Z6851,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4398,Z7749,(R u65 Z431 65)⟩,⟨(R Z1471 u13 13),Z5477,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R Z2293 u124 124),Z6126,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z3038 121),Z7044,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4692,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u65 Z1698 65),Z5576,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2503 u128 128),Z6342,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3415,(R Z7179 u13 13),Z3415,Z3415⟩⟩,⟨⟨Z1023,(R Z5151 u106 106),Z1023,Z1023⟩,⟨(R Z1945 u46 46),Z5732,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2728 53),Z6634,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3683,(R Z7333 u13 13),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R Z7359 u13 13),(R u65 Z24 65)⟩,⟨Z1098,Z5182,Z1098,Z1098⟩,⟨Z1976,(R (R Z5762 u106 106) u109 109),Z1976,Z1976⟩,⟨Z2753,Z6728,Z2753,Z2753⟩⟩,⟨⟨Z264,(R Z4254 u90 90),(R Z7557 u46 46),Z264⟩,⟨Z1305,(R Z5402 u90 90),Z1305,Z1305⟩,⟨Z2151,Z5871,Z2151,Z2151⟩,⟨(R u57 Z2927 57),(R Z6901 u13 13),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z543,Z4525,(R Z7833 u46 46),Z543⟩,⟨(R u14 Z1517 14),Z5505,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u15 Z2408 15),Z6210,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7078 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z859,(R (R Z5080 u90 90) u109 109),Z859,Z859⟩,⟨Z1788,(R Z5671 u106 106),Z1788,Z1788⟩,⟨Z2602,(R Z6434 u46 46),Z2602,Z2602⟩,⟨Z3505,Z7232,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3792,(R Z7389 u13 13),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1126,(R Z5329 u90 90),Z1126,Z1126⟩,⟨Z2012,(R Z5784 u106 106),Z2012,Z2012⟩,⟨(R u117 Z2785 117),(R Z6768 u13 13),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4316,Z7685,(R u4 Z341 4)⟩,⟨Z1370,Z5426,Z1370,Z1370⟩,⟨Z2220,Z6010,Z2220,Z2220⟩,⟨(R u121 Z2944 121),(R Z6927 u13 13),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4586 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1583 96),Z5538,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2444,(R Z6258 u13 13),Z2444,Z2444⟩,⟨Z3257,Z7123,Z3257,Z3257⟩⟩,⟨⟨Z941,Z5100,Z941,Z941⟩,⟨(R u4 Z1828 4),Z5693,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2667,Z6506,Z2667,Z2667⟩,⟨Z3578,Z7273,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3861,Z7444,(R u4 Z155 4)⟩,⟨(R u87 Z1179 87),(R Z5359 u90 90),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2052,Z5812,Z2052,Z2052⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6820,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4368,Z7716,(R u68 Z379 68)⟩,⟨Z1394,Z5462,Z1394,Z1394⟩,⟨(R u60 Z2245 60),Z6082,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 (R u57 Z3000 57) 60),Z6999,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4642 u109 109),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u96 Z1646 96),(R Z5560 u109 109),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2481,Z6298,Z2481,Z2481⟩,⟨Z3317,Z7158,Z3317,Z3317⟩⟩,⟨⟨(R u4 Z989 4),Z5134,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1864 68),(R Z5717 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2714 u124 124),Z6581,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3641,(R (R Z7303 u13 13) u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3889,Z7480,(R u68 Z173 68)⟩,⟨(R u96 Z1226 96),(R (R Z5381 u90 90) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2073,Z5838,Z2073,Z2073⟩,⟨Z2897,Z6860,Z2897,Z2897⟩⟩,⟨⟨(R u14 Z452 14),Z4414,Z7760,(R u14 Z452 14)⟩,⟨Z1476,(R Z5484 u109 109),Z1476,Z1476⟩,⟨(R (R Z2319 u13 13) u46 46),Z6134,(R (R Z2319 u13 13) u46 46),(R (R Z2319 u13 13) u46 46)⟩,⟨(R Z3050 u124 124),Z7050,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u15 (R Z728 u13 13) 15),Z4713,(R u15 (R Z728 u13 13) 15),(R u15 (R Z728 u13 13) 15)⟩,⟨Z1718,Z5582,Z1718,Z1718⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6362,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3430,(R Z7183 u13 13),Z3430,Z3430⟩⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),(R Z5157 u109 109),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R Z1950 u46 46),Z5738,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2735 53),Z6654,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3694,(R (R Z7339 u13 13) u46 46),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3741,(R Z7365 u13 13),(R u65 Z28 65)⟩,⟨Z1105,Z5192,Z1105,Z1105⟩,⟨Z1984,(R (R Z5767 u106 106) u109 109),Z1984,Z1984⟩,⟨(R u53 Z2757 53),Z6738,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4281 u90 90) u109 109),(R Z7584 u46 46),(R Z279 u78 78)⟩,⟨Z1314,(R Z5407 u90 90),Z1314,Z1314⟩,⟨Z2189,(R Z5965 u13 13),Z2189,Z2189⟩,⟨(R u121 Z2931 121),Z6910,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4552,(R Z7838 u46 46),(R u4 Z548 4)⟩,⟨(R u96 Z1528 96),Z5523,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2413,Z6222,Z2413,Z2413⟩,⟨Z3201,(R Z7091 u46 46),Z3201,Z3201⟩⟩,⟨⟨Z879,(R Z5086 u90 90),Z879,Z879⟩,⟨Z1802,Z5675,Z1802,Z1802⟩,⟨Z2613,Z6462,Z2613,Z2613⟩,⟨Z3546,Z7241,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z88,Z3823,(R Z7395 u13 13),Z88⟩,⟨(R u87 Z1160 87),(R Z5334 u90 90),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2021,(R Z5792 u109 109),Z2021,Z2021⟩,⟨(R u117 Z2789 117),(R Z6774 u13 13),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4334,(R Z7693 u46 46),(R u4 Z351 4)⟩,⟨Z1376,(R Z5444 u106 106),Z1376,Z1376⟩,⟨Z2225,Z6030,Z2225,Z2225⟩,⟨(R u60 (R u57 Z2948 57) 60),Z6936,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u68 Z587 68),Z4596,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u87 Z1590 87),(R (R Z5543 u106 106) u109 109),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z6269 u13 13),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨(R Z3261 u128 128),Z7128,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u87 Z956 87),Z5106,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u4 Z1836 4),Z5701,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u60 Z2671 60),(R Z6518 u46 46),(R u60 Z2671 60),(R u60 Z2671 60)⟩,⟨Z3586,(R Z7283 u46 46),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3873,Z7455,(R u68 Z161 68)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z5365 u90 90) u109 109),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2058,(R Z5818 u109 109),Z2058,Z2058⟩,⟨(R u117 Z2846 117),Z6827,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4380,Z7725,(R u65 Z415 65)⟩,⟨(R Z1415 u32 32),(R Z5466 u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u60 Z2258 60),Z6102,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u57 Z3010 57),(R Z7023 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u14 (R Z677 u13 13) 14) u46 46),Z4670,(R (R u14 (R Z677 u13 13) 14) u46 46),(R (R u14 (R Z677 u13 13) 14) u46 46)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5565 u109 109),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2487,Z6314,Z2487,Z2487⟩,⟨Z3337,Z7165,Z3337,Z3337⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5140 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1885 53),Z5721,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2718 u124 124),Z6594,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3647,(R Z7310 u13 13),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4130,Z7490,(R u65 Z207 65)⟩,⟨(R u57 Z1242 57),(R Z5386 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2079,Z5843,Z2079,Z2079⟩,⟨(R Z2907 u128 128),(R Z6874 u46 46),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4474 u106 106),Z7777,(R (R Z487 u78 78) u90 90)⟩,⟨Z1495,Z5489,Z1495,Z1495⟩,⟨(R (R Z2395 u106 106) u109 109),Z6150,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R u60 Z3062 60),(R Z7057 u13 13),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4717,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1734,Z5654,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6378,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3458,Z7193,Z3458,Z3458⟩⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),(R Z5165 u109 109),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1961,Z5746,Z1961,Z1961⟩,⟨(R u117 Z2739 117),(R Z6673 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3710,(R Z7344 u13 13),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R Z7351 u13 13),(R u1 Z15 1)⟩,⟨Z1082,Z5172,Z1082,Z1082⟩,⟨Z1968,(R Z5754 u106 106),Z1968,Z1968⟩,⟨(R u117 Z2744 117),(R Z6694 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4151 u106 106),(R Z7518 u46 46),(R u65 Z218 65)⟩,⟨(R u121 Z1279 121),(R (R Z5392 u90 90) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),Z5856,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2916 57),Z6884,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4500,Z7815,(R u15 Z512 15)⟩,⟨Z1500,Z5495,Z1500,Z1500⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6170 u13 13),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u60 Z3072 60),(R (R Z7064 u13 13) u46 46),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u1 Z814 1),Z4730,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,(R Z5663 u106 106),Z1761,Z1761⟩,⟨Z2576,Z6402,Z2576,Z2576⟩,⟨Z3489,Z7199,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R Z7375 u13 13),(R u65 Z33 65)⟩,⟨Z1116,(R (R Z5319 u90 90) u109 109),Z1116,Z1116⟩,⟨Z2003,(R Z5773 u106 106),Z2003,Z2003⟩,⟨(R u53 Z2762 53),Z6746,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u87 Z317 87),(R Z4298 u90 90),Z7655,(R u87 Z317 87)⟩,⟨Z1349,(R Z5414 u90 90),Z1349,Z1349⟩,⟨Z2207,Z5982,Z2207,Z2207⟩,⟨(R u121 Z2937 121),(R Z6920 u13 13),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4562 u106 106),(R Z7849 u46 46),(R u4 Z560 4)⟩,⟨Z1553,Z5528,Z1553,Z1553⟩,⟨Z2418,(R Z6242 u13 13),Z2418,Z2418⟩,⟨(R Z3207 u128 128),Z7109,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z913,(R Z5092 u106 106),Z913,Z913⟩,⟨Z1815,(R Z5682 u109 109),Z1815,Z1815⟩,⟨Z2646,Z6482,Z2646,Z2646⟩,⟨Z3563,Z7250,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3839,Z7425,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z1166 87),(R Z5352 u90 90),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2027,Z5798,Z2027,Z2027⟩,⟨(R u53 Z2809 53),(R Z6789 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4353,(R Z7701 u46 46),(R u68 Z366 68)⟩,⟨Z1386,Z5449,Z1386,Z1386⟩,⟨Z2237,Z6046,Z2237,Z2237⟩,⟨(R u57 Z2953 57),Z6943,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4618,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1634 96),(R Z5551 u109 109),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u64 Z2462 64),(R (R Z6277 u13 13) u46 46),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨(R u64 (R u60 Z3270 60) 64),Z7139,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨(R u4 Z976 4),Z5111,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),(R (R Z5709 u106 106) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2695,Z6538,Z2695,Z2695⟩,⟨Z3595,(R Z7295 u13 13),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3878,Z7469,(R u68 Z166 68)⟩,⟨(R u96 (R u87 Z1213 87) 96),(R Z5372 u90 90),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2065,(R Z5826 u109 109),Z2065,Z2065⟩,⟨(R u64 Z2868 64),Z6845,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4390 u109 109),Z7739,(R u65 Z427 65)⟩,⟨Z1448,(R Z5473 u109 109),Z1448,Z1448⟩,⟨(R Z2290 u106 106),Z6118,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3015 57),Z7038,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z714 15),Z4680,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u65 Z1689 65),Z5571,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2498,(R Z6334 u46 46),Z2498,Z2498⟩,⟨Z3355,(R Z7176 u13 13),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z1013 68),(R Z5148 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1913 117),(R Z5728 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2725 53),Z6618,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3675,(R (R Z7328 u13 13) u46 46),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3725,(R Z7356 u13 13),(R u65 Z20 65)⟩,⟨Z1093,Z5178,Z1093,Z1093⟩,⟨Z1973,(R Z5759 u106 106),Z1973,Z1973⟩,⟨(R u117 Z2749 117),Z6719,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u14 Z237 14),Z4182,Z7534,(R u14 Z237 14)⟩,⟨Z1299,(R Z5398 u90 90),Z1299,Z1299⟩,⟨(R u57 Z2102 57),Z5864,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2921 57),Z6895,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z535,Z4520,Z7824,Z535⟩,⟨(R u14 Z1508 14),Z5501,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2404,Z6194,Z2404,Z2404⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7073,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5074 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R Z5667 u106 106),Z1765,Z1765⟩,⟨Z2598,Z6422,Z2598,Z2598⟩,⟨Z3500,Z7217,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3787,(R Z7385 u13 13),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1123,(R Z5325 u90 90),Z1123,Z1123⟩,⟨Z2009,(R Z5779 u106 106),Z2009,Z2009⟩,⟨(R u117 Z2782 117),Z6761,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4311 u90 90),Z7680,(R u4 Z335 4)⟩,⟨Z1363,(R Z5423 u109 109),Z1363,Z1363⟩,⟨Z2216,Z5998,Z2216,Z2216⟩,⟨(R u121 Z2941 121),(R Z6924 u13 13),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4576 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u15 Z1572 15),(R Z5534 u109 109),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2432,(R Z6250 u13 13),Z2432,Z2432⟩,⟨(R u64 Z3219 64),Z7118,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z917,Z5096,Z917,Z917⟩,⟨(R u4 Z1822 4),Z5689,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2661,Z6497,Z2661,Z2661⟩,⟨Z3570,Z7260,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3858,Z7435,(R u4 Z152 4)⟩,⟨(R u87 Z1176 87),(R Z5356 u90 90),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2032,Z5803,Z2032,Z2032⟩,⟨(R u117 Z2833 117),(R Z6802 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4362,Z7713,(R u68 Z373 68)⟩,⟨Z1391,(R Z5456 u109 109),Z1391,Z1391⟩,⟨Z2241,Z6070,Z2241,Z2241⟩,⟨(R u121 Z2977 121),Z6982,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4626 u109 109),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u96 Z1640 96),Z5557,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2472,(R Z6284 u13 13),Z2472,Z2472⟩,⟨(R u64 Z3278 64),Z7150,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u4 Z984 4),Z5129,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1860 68),(R Z5713 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2704,Z6562,Z2704,Z2704⟩,⟨Z3633,(R Z7299 u13 13),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3884,Z7476,(R u68 Z170 68)⟩,⟨(R u96 Z1222 96),(R (R Z5376 u90 90) u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2070,(R Z5833 u109 109),Z2070,Z2070⟩,⟨Z2878,(R Z6852 u46 46),Z2878,Z2878⟩⟩,⟨⟨Z436,Z4402,Z7751,Z436⟩,⟨(R Z1472 u13 13),Z5479,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6129,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 Z3039 121),Z7047,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z724 15),Z4696,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u65 Z1700 65),Z5577,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2504 u128 128),Z6350,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3422,(R Z7180 u13 13),Z3422,Z3422⟩⟩,⟨⟨(R u53 Z1032 53),(R Z5153 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1946 u46 46),Z5734,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2729 53),(R Z6638 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3684,(R Z7334 u13 13),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R Z7360 u13 13),(R u65 Z25 65)⟩,⟨Z1100,Z5186,Z1100,Z1100⟩,⟨Z1977,(R (R Z5763 u106 106) u109 109),Z1977,Z1977⟩,⟨(R u53 Z2754 53),(R Z6732 u13 13),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z270,(R Z4258 u90 90),(R Z7561 u46 46),Z270⟩,⟨Z1310,(R Z5403 u90 90),Z1310,Z1310⟩,⟨(R Z2157 u46 46),Z5954,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2928 57),Z6902,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4527,Z7834,(R Z544 u79 79)⟩,⟨Z1518,Z5508,Z1518,Z1518⟩,⟨(R u15 Z2410 15),Z6214,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7079,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z864,(R Z5081 u90 90),Z864,Z864⟩,⟨Z1789,(R Z5672 u109 109),Z1789,Z1789⟩,⟨Z2607,Z6442,Z2607,Z2607⟩,⟨Z3527,Z7236,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3806,(R Z7390 u13 13),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1127,(R (R Z5330 u90 90) u106 106),Z1127,Z1127⟩,⟨Z2013,(R Z5785 u106 106),Z2013,Z2013⟩,⟨(R u117 Z2786 117),(R Z6769 u13 13),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4322,Z7688,(R u4 Z345 4)⟩,⟨Z1372,Z5427,Z1372,Z1372⟩,⟨Z2221,(R Z6014 u46 46),Z2221,Z2221⟩,⟨(R u121 Z2945 121),(R (R Z6928 u13 13) u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4587 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u87 Z1584 87) 96),Z5540,(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z6260 u13 13),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R Z3258 u128 128),(R Z7124 u46 46),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u87 Z948 87),Z5101,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u4 Z1831 4),Z5694,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u60 Z2668 60),Z6510,(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3579,(R Z7274 u46 46),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3862,(R Z7449 u46 46),(R u4 Z157 4)⟩,⟨(R u87 Z1180 87),(R Z5361 u90 90),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2053,Z5813,Z2053,Z2053⟩,⟨(R u117 Z2843 117),Z6823,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z387,Z4374,(R Z7719 u46 46),Z387⟩,⟨(R u60 Z1398 60),Z5463,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2246,(R Z6086 u46 46),Z2246,Z2246⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z7005 u46 46),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4646 u109 109),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u96 Z1649 96),(R Z5561 u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2482,Z6302,Z2482,Z2482⟩,⟨Z3327,(R Z7159 u46 46),Z3327,Z3327⟩⟩,⟨⟨(R u4 Z990 4),Z5137,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1871,Z5718,Z1871,Z1871⟩,⟨Z2715,Z6582,Z2715,Z2715⟩,⟨Z3642,(R Z7304 u13 13),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3892,Z7481,(R u68 Z174 68)⟩,⟨(R u96 Z1228 96),(R (R Z5382 u90 90) u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2076,Z5839,Z2076,Z2076⟩,⟨Z2901,(R Z6865 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u14 Z453 14),Z4416,Z7761,(R u14 Z453 14)⟩,⟨Z1479,(R Z5486 u109 109),Z1479,Z1479⟩,⟨(R (R Z2320 u13 13) u46 46),Z6138,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7051,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z758,Z4714,Z758,Z758⟩,⟨Z1723,Z5583,Z1723,Z1723⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6366,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3451,(R (R Z7184 u13 13) u46 46),Z3451,Z3451⟩⟩,⟨⟨(R u117 Z1056 117),Z5158,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1952,Z5739,Z1952,Z1952⟩,⟨(R u53 Z2736 53),(R Z6658 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3696,(R Z7340 u13 13),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,(R (R Z7366 u13 13) u46 46),(R u65 Z29 65)⟩,⟨Z1108,(R Z5313 u90 90),Z1108,Z1108⟩,⟨Z1986,(R Z5768 u106 106),Z1986,Z1986⟩,⟨(R u53 Z2758 53),Z6739,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4282 u90 90) u109 109),Z7588,(R Z280 u78 78)⟩,⟨Z1341,(R Z5408 u90 90),Z1341,Z1341⟩,⟨Z2193,(R Z5966 u13 13),Z2193,Z2193⟩,⟨(R u121 Z2932 121),Z6912,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4554 u106 106),Z7840,(R u4 Z551 4)⟩,⟨(R u96 Z1530 96),(R Z5524 u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u15 Z2414 15),Z6226,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3203,Z7093,Z3203,Z3203⟩⟩,⟨⟨Z882,(R Z5087 u90 90),Z882,Z882⟩,⟨Z1805,Z5676,Z1805,Z1805⟩,⟨Z2623,Z6466,Z2623,Z2623⟩,⟨Z3547,Z7243,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3830,Z7401,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z1161 87),(R Z5335 u90 90),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2023,(R Z5794 u109 109),Z2023,Z2023⟩,⟨Z2805,(R (R Z6775 u13 13) u46 46),Z2805,Z2805⟩⟩,⟨⟨(R u4 Z352 4),Z4336,Z7694,(R u4 Z352 4)⟩,⟨Z1377,Z5445,Z1377,Z1377⟩,⟨Z2228,Z6034,Z2228,Z2228⟩,⟨(R u60 (R u57 Z2949 57) 60),Z6937,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u68 Z589 68),Z4600,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1592,(R Z5544 u106 106),Z1592,Z1592⟩,⟨Z2454,(R Z6270 u13 13),Z2454,Z2454⟩,⟨Z3263,Z7132,Z3263,Z3263⟩⟩,⟨⟨(R u87 Z961 87),(R Z5107 u109 109),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u4 Z1837 4),Z5703,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u60 Z2677 60),(R Z6519 u46 46),(R u60 Z2677 60),(R u60 Z2677 60)⟩,⟨Z3589,Z7284,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3874,(R Z7457 u46 46),(R u68 Z162 68)⟩,⟨(R (R Z1207 u23 23) u32 32),(R Z5366 u90 90),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2059,(R Z5819 u109 109),Z2059,Z2059⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z6835 u46 46),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4382 u106 106),(R Z7727 u46 46),(R u65 Z418 65)⟩,⟨(R u96 Z1425 96),(R Z5467 u106 106),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2264,(R Z6105 u13 13),Z2264,Z2264⟩,⟨(R u57 Z3011 57),(R Z7027 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4672,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5566,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2489,Z6318,Z2489,Z2489⟩,⟨Z3341,(R Z7167 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z1006 68),Z5141,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1900 117),Z5723,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2721 53),Z6602,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3649,(R Z7315 u13 13),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4134,(R Z7508 u46 46),(R u65 Z208 65)⟩,⟨(R u57 Z1248 57),(R Z5388 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2080,Z5848,Z2080,Z2080⟩,⟨Z2908,Z6875,Z2908,Z2908⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4476 u106 106),(R Z7787 u46 46),(R (R Z490 u90 90) u106 106)⟩,⟨Z1496,Z5490,Z1496,Z1496⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z6153 u46 46),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7058 u13 13),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R u14 Z773 14),Z4718,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1735,(R Z5655 u109 109),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6382,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3462,Z7195,Z3462,Z3462⟩⟩,⟨⟨(R u117 (R u87 Z1065 87) 117),(R Z5166 u109 109),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1963,Z5748,Z1963,Z1963⟩,⟨(R u117 Z2740 117),(R Z6674 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3712,(R Z7347 u13 13),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3721,(R Z7353 u13 13),(R u1 Z16 1)⟩,⟨Z1087,Z5174,Z1087,Z1087⟩,⟨Z1970,(R Z5755 u106 106),Z1970,Z1970⟩,⟨(R u117 Z2745 117),Z6702,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4156,Z7522,(R u65 Z219 65)⟩,⟨(R u121 Z1280 121),(R (R Z5393 u90 90) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),Z5858,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2917 57),(R Z6885 u13 13),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z517,Z4506,Z7818,Z517⟩,⟨Z1505,Z5497,Z1505,Z1505⟩,⟨Z2401,Z6174,Z2401,Z2401⟩,⟨(R u60 Z3076 60),(R Z7065 u13 13),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u1 Z817 1),Z4731,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1762 u106 106),(R (R Z5664 u106 106) u109 109),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2581,Z6406,Z2581,Z2581⟩,⟨Z3493,Z7200,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,(R (R Z7379 u13 13) u46 46),(R u65 Z34 65)⟩,⟨Z1118,(R Z5320 u90 90),Z1118,Z1118⟩,⟨Z2004,(R Z5774 u106 106),Z2004,Z2004⟩,⟨(R u53 Z2763 53),(R Z6748 u13 13),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u87 Z323 87),(R Z4306 u90 90),(R Z7674 u46 46),(R u87 Z323 87)⟩,⟨Z1352,(R Z5417 u90 90),Z1352,Z1352⟩,⟨Z2210,Z5986,Z2210,Z2210⟩,⟨(R u121 Z2938 121),(R Z6921 u13 13),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4563 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u15 Z1565 15),Z5531,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2419 15),(R Z6246 u13 13),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R Z3208 u128 128),Z7112,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z914 u90 90),Z5093,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1816,(R Z5683 u109 109),Z1816,Z1816⟩,⟨Z2648,Z6486,Z2648,Z2648⟩,⟨Z3566,Z7252,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3840,Z7428,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1167 87),(R (R Z5353 u90 90) u106 106),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2028,Z5800,Z2028,Z2028⟩,⟨(R u53 Z2817 53),Z6790,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4354,Z7702,(R u68 Z367 68)⟩,⟨Z1388,Z5450,Z1388,Z1388⟩,⟨Z2238,Z6050,Z2238,Z2238⟩,⟨(R u57 Z2954 57),Z6944,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4620,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1635 96),Z5552,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2463,(R (R Z6278 u13 13) u46 46),Z2463,Z2463⟩,⟨(R u64 Z3272 64),Z7140,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u4 Z978 4),Z5113,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1854 68),(R Z5710 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2696,Z6546,Z2696,Z2696⟩,⟨Z3596,(R Z7296 u13 13),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3881,(R Z7470 u46 46),(R u68 Z167 68)⟩,⟨(R u96 (R u87 Z1216 87) 96),(R (R Z5373 u90 90) u106 106),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2066,(R Z5827 u109 109),Z2066,Z2066⟩,⟨Z2869,Z6846,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z428 65),(R Z4392 u109 109),(R Z7744 u46 46),(R u65 Z428 65)⟩,⟨Z1469,Z5474,Z1469,Z1469⟩,⟨(R (R Z2291 u106 106) u124 124),Z6122,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 Z3036 121),Z7040,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z715 15),Z4686,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u65 Z1692 65),Z5572,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2501 u128 128),(R Z6336 u46 46),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3357,(R Z7177 u13 13),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z5149 u106 106) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,(R Z5730 u109 109),Z1924,Z1924⟩,⟨(R u53 Z2726 53),Z6622,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3677,(R Z7329 u13 13),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R Z7357 u13 13),(R u65 Z21 65)⟩,⟨Z1095,Z5179,Z1095,Z1095⟩,⟨Z1974,(R Z5760 u106 106),Z1974,Z1974⟩,⟨(R u117 Z2751 117),Z6725,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u14 Z243 14),Z4186,Z7536,(R u14 Z243 14)⟩,⟨Z1300,(R Z5399 u90 90),Z1300,Z1300⟩,⟨(R u121 Z2123 121),Z5865,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),(R Z6897 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4522 u109 109),(R Z7827 u46 46),(R Z540 u79 79)⟩,⟨Z1509,Z5502,Z1509,Z1509⟩,⟨(R u15 Z2405 15),Z6202,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7076,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5076 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,(R Z5668 u106 106),Z1782,Z1782⟩,⟨Z2600,Z6426,Z2600,Z2600⟩,⟨Z3501,Z7222,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3789,(R Z7386 u13 13),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1124,(R Z5326 u90 90),Z1124,Z1124⟩,⟨Z2010,(R Z5781 u106 106),Z2010,Z2010⟩,⟨(R u117 Z2783 117),(R Z6764 u13 13),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4312 u90 90),(R Z7682 u46 46),(R u4 Z339 4)⟩,⟨Z1364,Z5424,Z1364,Z1364⟩,⟨Z2217,Z6002,Z2217,Z2217⟩,⟨(R u121 Z2942 121),(R Z6925 u13 13),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4582 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1580 96),Z5535,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2433,(R Z6254 u13 13),Z2433,Z2433⟩,⟨(R u64 Z3221 64),Z7119,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z938 u23 23),Z5097,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u4 Z1825 4),Z5691,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2665,Z6498,Z2665,Z2665⟩,⟨Z3574,(R Z7261 u46 46),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3859,Z7437,(R u4 Z153 4)⟩,⟨(R u87 Z1177 87),(R Z5357 u90 90),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2033,Z5807,Z2033,Z2033⟩,⟨(R u117 Z2834 117),Z6803,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4364,(R Z7714 u46 46),(R u68 Z377 68)⟩,⟨Z1392,Z5458,Z1392,Z1392⟩,⟨Z2242,Z6074,Z2242,Z2242⟩,⟨(R (R (R Z2998 u90 90) u106 106) u124 124),Z6983,(R (R (R Z2998 u90 90) u106 106) u124 124),(R (R (R Z2998 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4634 u109 109),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u96 Z1643 96),Z5558,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u64 Z2473 64),(R Z6286 u13 13),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z7154 u46 46),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨(R u4 Z986 4),(R Z5130 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1862 68),(R Z5715 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2705,Z6570,Z2705,Z2705⟩,⟨Z3637,(R Z7301 u13 13),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3885,Z7477,(R u68 Z171 68)⟩,⟨(R u96 Z1223 96),(R (R Z5378 u90 90) u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2071,(R Z5834 u109 109),Z2071,Z2071⟩,⟨(R u64 Z2879 64),Z6853,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z440,Z4406,Z7752,Z440⟩,⟨(R Z1473 u13 13),(R Z5481 u109 109),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R Z2316 u46 46),Z6130,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 Z3040 121),Z7048,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 Z725 15),Z4706,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1706,Z5579,Z1706,Z1706⟩,⟨(R Z2505 u128 128),Z6354,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3424,(R Z7181 u13 13),Z3424,Z3424⟩⟩,⟨⟨(R u53 Z1041 53),(R Z5155 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1948 u46 46),Z5736,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2731 53),Z6642,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3686,(R Z7337 u13 13),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3738,(R Z7362 u13 13),(R u65 Z26 65)⟩,⟨Z1101,Z5188,Z1101,Z1101⟩,⟨Z1982,(R (R Z5764 u106 106) u109 109),Z1982,Z1982⟩,⟨(R u53 Z2755 53),Z6734,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4260 u90 90),Z7564,(R Z275 u78 78)⟩,⟨Z1311,(R Z5404 u90 90),Z1311,Z1311⟩,⟨(R Z2159 u46 46),Z5958,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2929 57),Z6907,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4546,Z7835,(R Z545 u79 79)⟩,⟨(R u14 Z1519 14),Z5521,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u15 Z2411 15),(R Z6217 u46 46),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3158,Z7080,Z3158,Z3158⟩⟩,⟨⟨Z873,(R Z5082 u90 90),Z873,Z873⟩,⟨Z1796,Z5673,Z1796,Z1796⟩,⟨Z2608,Z6450,Z2608,Z2608⟩,⟨Z3530,Z7238,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3808,(R (R Z7392 u13 13) u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1128,(R (R Z5332 u90 90) u109 109),Z1128,Z1128⟩,⟨Z2018,(R Z5788 u106 106),Z2018,Z2018⟩,⟨(R u117 Z2787 117),(R Z6770 u13 13),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4326,Z7689,(R u4 Z346 4)⟩,⟨Z1373,Z5429,Z1373,Z1373⟩,⟨Z2222,Z6018,Z2222,Z2222⟩,⟨Z2946,(R Z6929 u13 13),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z583 68),(R Z4588 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1586 96),Z5541,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z6262 u13 13),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R Z3259 u128 128),Z7125,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u87 Z950 87),Z5103,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u4 Z1833 4),Z5697,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2669,Z6514,Z2669,Z2669⟩,⟨Z3581,(R Z7279 u46 46),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3866,Z7450,(R u4 Z158 4)⟩,⟨(R u87 Z1181 87),(R Z5362 u90 90),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2055,Z5816,Z2055,Z2055⟩,⟨(R u117 Z2844 117),(R Z6825 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4376,(R Z7723 u46 46),(R u1 Z389 1)⟩,⟨(R u60 Z1409 60),(R Z5464 u106 106),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨(R u60 Z2248 60),Z6090,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 (R u57 Z3002 57) 60),Z7006,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R (R u14 (R Z675 u13 13) 14) u46 46),(R Z4648 u109 109),(R (R u14 (R Z675 u13 13) 14) u46 46),(R (R u14 (R Z675 u13 13) 14) u46 46)⟩,⟨(R u96 Z1653 96),(R Z5562 u109 109),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2484,Z6306,Z2484,Z2484⟩,⟨Z3331,Z7161,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z999 68),(R Z5138 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1874 53),Z5719,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2716 u124 124),(R Z6585 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3644,(R Z7305 u13 13),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z3935 u106 106),(R Z7483 u46 46),(R u65 Z202 65)⟩,⟨Z1235,(R Z5383 u90 90),Z1235,Z1235⟩,⟨Z2077,Z5841,Z2077,Z2077⟩,⟨Z2904,(R Z6870 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u14 Z459 14),Z4418,(R Z7763 u46 46),(R u14 Z459 14)⟩,⟨Z1481,(R Z5487 u109 109),Z1481,Z1481⟩,⟨(R Z2321 u13 13),Z6142,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z7053 u13 13),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4715,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1724,Z5586,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6370,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3455,(R Z7185 u13 13),Z3455,Z3455⟩⟩,⟨⟨(R u117 Z1058 117),Z5159,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1954,Z5743,Z1954,Z1954⟩,⟨(R u117 Z2737 117),Z6662,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3707,(R Z7341 u13 13),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3763,(R Z7367 u13 13),(R u65 Z30 65)⟩,⟨Z1110,(R Z5315 u90 90),Z1110,Z1110⟩,⟨Z1995,(R Z5769 u106 106),Z1995,Z1995⟩,⟨(R u53 Z2759 53),Z6740,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z281,(R (R Z4283 u90 90) u109 109),(R Z7627 u46 46),Z281⟩,⟨Z1342,(R Z5410 u90 90),Z1342,Z1342⟩,⟨Z2194,Z5970,Z2194,Z2194⟩,⟨(R u121 Z2933 121),(R Z6913 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4556 u106 106),(R Z7843 u46 46),(R u4 Z554 4)⟩,⟨Z1535,Z5525,Z1535,Z1535⟩,⟨Z2415,(R Z6234 u13 13),Z2415,Z2415⟩,⟨Z3204,Z7096,Z3204,Z3204⟩⟩,⟨⟨Z885,Z5088,Z885,Z885⟩,⟨Z1808,Z5678,Z1808,Z1808⟩,⟨Z2634,Z6470,Z2634,Z2634⟩,⟨Z3548,(R Z7244 u46 46),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3833,Z7402,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z1162 87),(R Z5336 u90 90),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2024,(R Z5795 u109 109),Z2024,Z2024⟩,⟨Z2806,(R Z6776 u13 13),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z353 4),(R Z4338 u109 109),Z7695,(R u4 Z353 4)⟩,⟨Z1378,(R Z5446 u109 109),Z1378,Z1378⟩,⟨Z2233,(R Z6038 u13 13),Z2233,Z2233⟩,⟨(R u60 (R u57 Z2950 57) 60),Z6940,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u68 Z590 68),Z4604,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u87 Z1594 87),(R Z5546 u106 106),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2459,(R Z6272 u13 13),Z2459,Z2459⟩,⟨(R u64 (R u60 Z3265 60) 64),(R Z7133 u46 46),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨Z967,Z5108,Z967,Z967⟩,⟨(R u4 Z1838 4),Z5704,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u60 Z2680 60),Z6522,(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3591,Z7285,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3875,Z7458,(R u68 Z163 68)⟩,⟨(R Z1208 u32 32),(R Z5367 u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2061,(R Z5821 u109 109),Z2061,Z2061⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6836,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4384 u106 106),Z7730,(R u65 Z421 65)⟩,⟨(R u96 Z1426 96),(R Z5468 u106 106),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2273,(R Z6106 u13 13),Z2273,Z2273⟩,⟨(R u57 Z3012 57),Z7028,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z711 15),Z4674,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5567,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2491,Z6322,Z2491,Z2491⟩,⟨Z3351,(R Z7168 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z1008 68),Z5142,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1903 117),Z5724,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2722 53),Z6606,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3651,(R (R Z7316 u13 13) u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4142,Z7509,(R u65 Z212 65)⟩,⟨(R u121 Z1274 121),(R Z5389 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2081,Z5849,Z2081,Z2081⟩,⟨(R Z2909 u128 128),(R Z6878 u46 46),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4480,Z7789,(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1497,Z5492,Z1497,Z1497⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z6154 u46 46),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z7059 u13 13),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R u96 Z803 96),Z4719,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1736,Z5659,Z1736,Z1736⟩,⟨Z2560,(R Z6386 u46 46),Z2560,Z2560⟩,⟨Z3464,Z7196,Z3464,Z3464⟩⟩,⟨⟨(R u117 Z1067 117),(R Z5168 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1964,Z5749,Z1964,Z1964⟩,⟨(R u117 Z2741 117),Z6678,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3713,(R Z7348 u13 13),Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36049 ok36049)
