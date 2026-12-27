import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s19327 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 123157382692916) (lf 155659) (lf 155659)) (node (lf 91277957880799342247591950) (lf 17181081620) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 14430134419) (lf 2072827)) (node (node (lf 5436088337) (lf 1022431474555158548) (lf 5436088337) (lf 5436088337)) (node (lf 1531963) (lf 8560136014899087638560) (lf 1531963) (lf 1531963)) (lf 6510338135) (lf 3195173)) (node (node (lf 12416458905) (lf 140752723771472) (lf 12416458905) (lf 12416458905)) (node (lf 11953940565910847266882) (lf 7674737348549831868472) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 860233) (lf 3514795)) (node (node (lf 1035923583082487970) (lf 1153018271159943182) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 112713566560397) (lf 15570108510) (lf 112713566560397) (lf 112713566560397)) (lf 7315529777) (lf 1884262))) (node (node (node (lf 598033) (lf 123158993305676) (lf 598033) (lf 598033)) (node (lf 1450033) (lf 1153040261929697302) (lf 1450033) (lf 1450033)) (lf 972894631594852500) (lf 2089087)) (node (node (lf 3422724115) (lf 15234973722) (lf 3422724115) (lf 3422724115)) (node (lf 8389107771) (lf 17181179936) (lf 8389107771) (lf 8389107771)) (lf 123709622460577) (lf 3359035)) (node (node (lf 4093861909) (lf 81373255860236) (lf 4093861909) (lf 4093861909)) (node (lf 12027736550504451858498) (lf 7674701321951836094524) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 811051) (lf 3359091)) (node (node (lf 11879653543) (lf 114358739402766) (lf 11879653543) (lf 11879653543)) (lf 52232104501263) (lf 13651122103079349665842) (lf 123159127523406))) (node (node (node (lf 13624254603) (lf 9298086866831360507980) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 8560117997202043240474) (lf 1482805) (lf 1482805)) (lf 119311441649815) (lf 141304291885280)) (node (node (lf 10182981059645284720658) (lf 140752723378208) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 140200551866543) (lf 17181229094) (lf 140200551866543) (lf 140200551866543)) (lf 1876069) (lf 3227975)) (node (node (lf 15033704600) (lf 1153009474932572172) (lf 15033704600) (lf 15033704600)) (node (lf 5973286981) (lf 7674737355146901635140) (lf 5973286981) (lf 5973286981)) (lf 9224444023323630321834) (lf 3539325)) (node (node (lf 1400995) (lf 6051252713483388846100) (lf 1400995) (lf 1400995)) (lf 1071970524325265550) (lf 1024117) (lf 138553766936676))) (node (node (node (lf 9961593105863934074890) (lf 1022407284762116108) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 9002857885867424759972) (lf 8560027928508030550048) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 123709622509781) (lf 3195149)) (node (node (lf 1677910037) (lf 15235219512) (lf 1677910037) (lf 1677910037)) (node (lf 1441185969645944864) (lf 108863462883376) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 108203214782563847118798886) (lf 3277145)) (node (node (lf 1351717) (lf 127552744914956) (lf 1351717) (lf 1351717)) (node (lf 5302231115) (lf 127556637229126) (lf 5302231115) (lf 5302231115)) (lf 1040495) (lf 1474612)) (node (node (lf 15906349221) (lf 8560081965106489327636) (lf 15906349221) (lf 15906349221)) (lf 123709085573265) (lf 974951) (lf 7896044228741662457902)))) (node (node (node (node (lf 548883) (lf 9297996781644673400884) (lf 548883) (lf 548883)) (node (lf 105015240155303) (lf 87970996813846) (lf 105015240155303) (lf 105015240155303)) (lf 48933972254741) (lf 208915598835820)) (node (node (lf 11879456911) (lf 1022408384944848918) (lf 11879456911) (lf 11879456911)) (node (lf 105016045559987) (lf 8560145022098342395936) (lf 105016045559987) (lf 105016045559987)) (lf 8523604055) (lf 3227943)) (node (node (lf 221195) (lf 1859678) (lf 221195) (lf 221195)) (node (lf 117111747322053) (lf 8560181064089500958776) (lf 117111747322053) (lf 117111747322053)) (lf 128108541542568) (lf 3506533)) (node (node (lf 1384489) (lf 828740403070435342) (lf 1384489) (lf 1384489)) (lf 130305886822541) (lf 1657385143260282928) (lf 116560715481146))) (node (node (node (lf 1646737) (lf 126458199326806) (lf 1646737) (lf 1646737)) (node (lf 11879702697) (lf 6936696432321592819738) (lf 11879702697) (lf 11879702697)) (lf 1098997070629994644) (lf 141304358953199)) (node (node (lf 10403094675) (lf 1022407286104293408) (lf 10403094675) (lf 10403094675)) (node (lf 8389107765) (lf 6789194543922755797030) (lf 8389107765) (lf 8389107765)) (lf 123709555343520) (lf 3522875)) (node (node (lf 4093911053) (lf 5903651734897633214476) (lf 4093911053) (lf 4093911053)) (node (lf 127008023044291) (lf 936852082894962748) (lf 127008023044291) (lf 127008023044291)) (lf 1941731) (lf 3408249)) (node (node (lf 12416524453) (lf 1153040261392826382) (lf 12416524453) (lf 12416524453)) (lf 100949364644899552838074382) (lf 2007251) (lf 139651802185806))) (node (node (node (lf 11476885643) (lf 8412679181188222074958) (lf 11476885643) (lf 11476885643)) (node (lf 33538661720085) (lf 107762474844186) (lf 33538661720085) (lf 33538661720085)) (lf 1108004270019068102) (lf 3195139)) (node (node (lf 116560313360530) (lf 1044959919126413348) (lf 116560313360530) (lf 116560313360530)) (node (lf 139650796044462) (lf 8560118009296671146032) (lf 139650796044462) (lf 139650796044462)) (lf 130307766132933) (lf 3375437)) (node (node (lf 2617548835) (lf 7674638245168773726220) (lf 2617548835) (lf 2617548835)) (node (lf 7047159881) (lf 7969930296323065118788) (lf 7047159881) (lf 7047159881)) (lf 893005) (lf 3441023)) (node (node (lf 12550758563) (lf 7674566191972782178324) (lf 12550758563) (lf 12550758563)) (lf 6510223439) (lf 8389566565) (lf 98967723868206))) (node (node (node (lf 113259362508938) (lf 15234859020) (lf 113259362508938) (lf 113259362508938)) (node (lf 9002857885867424645268) (lf 7674638256163890004000) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 123709622493385) (lf 3260687)) (node (node (lf 2214797333) (lf 15235252284) (lf 2214797333) (lf 2214797333)) (node (lf 4765294659) (lf 127555160834096) (lf 4765294659) (lf 4765294659)) (lf 9076870068535266394310) (lf 3440987)) (node (node (lf 12148056227) (lf 666610816484802574) (lf 12148056227) (lf 12148056227)) (node (lf 13893214411) (lf 8560262142076933308496) (lf 13893214411) (lf 13893214411)) (lf 7449927759) (lf 116560312827956)) (node (node (lf 1062952877965000868) (lf 8560117993903508357140) (lf 1062952877965000868) (lf 1062952877965000868)) (lf 8265082710607389065360) (lf 17114783975) (lf 8265060175009817395246)))) (node (node (node (node (lf 1335435) (lf 8486511179185817124916) (lf 1335435) (lf 1335435)) (node (lf 96218744414351) (lf 101165136543766) (lf 96218744414351) (lf 96218744414351)) (lf 119311307530437) (lf 1711436585663037500)) (node (node (lf 14026940557) (lf 1022435872735952918) (lf 14026940557) (lf 14026940557)) (node (lf 105015911276699) (lf 108862389141536) (lf 105015911276699) (lf 105015911276699)) (lf 53332690018385) (lf 3244331)) (node (node (lf 12483518610) (lf 140753059471464) (lf 12483518610) (lf 12483518610)) (node (lf 1026932878649893058) (lf 972878680890736696) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 909421) (lf 3359083)) (node (node (lf 7046766631) (lf 1153025967741452302) (lf 7046766631) (lf 7046766631)) (lf 1062963875027697804) (lf 958547) (lf 139650460008506))) (node (node (node (lf 109962438312080) (lf 139653412798566) (lf 109962438312080) (lf 109962438312080)) (node (lf 3959857203) (lf 90170288537626) (lf 3959857203) (lf 3959857203)) (lf 48934106488855) (lf 1153061709118619886)) (node (node (lf 12013723795) (lf 1022424878290599968) (lf 12013723795) (lf 12013723795)) (node (lf 139100906021045) (lf 101166210285606) (lf 139100906021045) (lf 139100906021045)) (lf 827491) (lf 3547567)) (node (node (lf 270361) (lf 6493974566855176880140) (lf 270361) (lf 270361)) (node (lf 1035945575462789314) (lf 17181409340) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1958115) (lf 3187075)) (node (node (lf 15637881001) (lf 5903633724897170210836) (lf 15637881001) (lf 15637881001)) (lf 131405666967695) (lf 2023603) (lf 126458199326806))) (node (node (node (lf 1207006482650996746) (lf 8486466160781729382484) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 101716973740181) (lf 118757591285786) (lf 101716973740181) (lf 101716973740181)) (lf 1108003719927611542) (lf 3547567)) (node (node (lf 1252047977019793426) (lf 828759095103651888) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 4228325409) (lf 846773493277622320) (lf 4228325409) (lf 4228325409)) (lf 134705543946405) (lf 3211601)) (node (node (lf 3422871587) (lf 103363488743436) (lf 3422871587) (lf 3422871587)) (node (lf 15638012103) (lf 1153040265016705092) (lf 15638012103) (lf 15638012103)) (lf 16980484325) (lf 102266258800686)) (node (node (lf 11476967565) (lf 6789140490831622602772) (lf 11476967565) (lf 11476967565)) (lf 5436448785) (lf 16980549861) (lf 8486313017503677579310))) (node (node (node (lf 1140973581) (lf 140752723214348) (lf 1140973581) (lf 1140973581)) (node (lf 3825639465) (lf 6936804522011184791584) (lf 3825639465) (lf 3825639465)) (lf 977398781112287384) (lf 3211543)) (node (node (lf 5972959257) (lf 1022431477910601798) (lf 5972959257) (lf 5972959257)) (node (lf 14161600707) (lf 103366441533496) (lf 14161600707) (lf 14161600707)) (lf 1908841) (lf 3244383)) (node (node (lf 15369412773) (lf 5903651735997144842254) (lf 15369412773) (lf 15369412773)) (node (lf 13893197963) (lf 17181573200) (lf 13893197963) (lf 13893197963)) (lf 17114718439) (lf 138550545711156)) (node (node (lf 1062952877964951692) (lf 104463537258516) (lf 1062952877964951692) (lf 1062952877964951692)) (lf 1008921229187940496) (lf 7986815033) (lf 9298122879135705120814)))) (node (node (node (node (lf 1597603) (lf 125356808634426) (lf 1597603) (lf 1597603)) (node (lf 7010555477762724118670) (lf 104463671476246) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 119311307415701) (lf 9445872513900345131196)) (node (node (lf 7674638256168252850316) (lf 1022413882771505178) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9224227823600260169882) (lf 118757993938976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1585320401457315920) (lf 3277107)) (node (node (lf 2214813717) (lf 78074720927756) (lf 2214813717) (lf 2214813717)) (node (lf 1630279) (lf 127555697705016) (lf 1630279) (lf 1630279)) (lf 909411) (lf 3408241)) (node (node (lf 3825606697) (lf 1153029266276384782) (lf 3825606697) (lf 3825606697)) (lf 44535523139599) (lf 974899) (lf 125358016593996))) (node (node (node (lf 2885902347) (lf 8265069188806141919290) (lf 2885902347) (lf 2885902347)) (node (lf 12148170899) (lf 6936804518712649908250) (lf 12148170899) (lf 12148170899)) (lf 103367511432038389123694614) (lf 1148555360443678910)) (node (node (lf 7748434236364146507923) (lf 15235022880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 103365233573926) (lf 1564735) (lf 1564735)) (lf 1876195) (lf 3260741)) (node (node (lf 794657) (lf 7674566187574735667212) (lf 794657) (lf 794657)) (node (lf 5436416071) (lf 118760007204926) (lf 5436416071) (lf 5436416071)) (lf 1859787) (lf 3416479)) (node (node (lf 3154468875) (lf 5903651739295679725588) (lf 3154468875) (lf 3154468875)) (lf 936862535504150670) (lf 1859763) (lf 126458870415456))) (node (node (node (lf 112159850864778) (lf 1022395190134030348) (lf 112159850864778) (lf 112159850864778)) (node (lf 103916265447573) (lf 6789140497428692369440) (lf 103916265447573) (lf 103916265447573)) (lf 6510288981) (lf 3227913)) (node (node (lf 117657945956498) (lf 1022435874480783408) (lf 117657945956498) (lf 117657945956498)) (node (lf 4094042145) (lf 104465416306736) (lf 4094042145) (lf 4094042145)) (lf 9003074083391570215076) (lf 3490133)) (node (node (lf 11476967587) (lf 108861046964236) (lf 11476967587) (lf 11476967587)) (node (lf 14564335817) (lf 8560226107782356140102) (lf 14564335817) (lf 14564335817)) (lf 2072813) (lf 117659421818926)) (node (node (lf 12685025421) (lf 91269397528596) (lf 12685025421) (lf 12685025421)) (lf 114912858317001) (lf 16443547829) (lf 123156980039726))) (node (node (node (lf 2214731789) (lf 15234875406) (lf 2214731789) (lf 2214731789)) (node (lf 12416614568) (lf 8560118000500578123808) (lf 12416614568) (lf 12416614568)) (lf 190221820510282) (lf 3326231)) (node (node (lf 14563877015) (lf 1022435876628267088) (lf 14563877015) (lf 14563877015)) (node (lf 55531042054213) (lf 855785090578890808) (lf 55531042054213) (lf 55531042054213)) (lf 7047274537) (lf 3408225)) (node (node (lf 1324114368224616482) (lf 87970459942926) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 12249124497688531386436) (lf 14496284760) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 17114718383) (lf 1736788)) (node (node (lf 26941189316623) (lf 114359142055956) (lf 26941189316623) (lf 26941189316623)) (lf 14430150867) (lf 1693418338862825528) (lf 102266661453876))))) (node (node (node (node (node (lf 286731) (lf 126455917625396) (lf 286731) (lf 286731)) (node (lf 91277957943850287122169870) (lf 5903651740395191353366) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1744981) (lf 2089211)) (node (node (lf 5436219409) (lf 15234924564) (lf 5436219409) (lf 5436219409)) (node (lf 11584834534455804051498) (lf 1153024869437767712) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6510338127) (lf 3227941)) (node (node (lf 14563942553) (lf 15235481688) (lf 14563942553) (lf 14563942553)) (node (lf 117111747289283) (lf 7969885253729721565240) (lf 117111747289283) (lf 117111747289283)) (lf 860201) (lf 3391845)) (node (node (lf 126455112851618) (lf 7305739393590442262542) (lf 126455112851618) (lf 126455112851618)) (node (lf 130306155323589) (lf 2097246) (lf 130306155323589) (lf 130306155323589)) (lf 7047094321) (lf 2064508))) (node (node (node (lf 1188989886728962064) (lf 116562057658446) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 401455) (lf 17181098006) (lf 401455) (lf 401455)) (lf 1098997070630109332) (lf 1720444884563640414)) (node (node (lf 1812127763) (lf 16845586458) (lf 1812127763) (lf 1812127763)) (node (lf 68723570860085) (lf 140748226543648) (lf 68723570860085) (lf 68723570860085)) (lf 141302345441441) (lf 3391803)) (node (node (lf 4093861901) (lf 1153002877862707212) (lf 4093861901) (lf 4093861901)) (node (lf 12027736550504854519879) (lf 8560145037491505184828) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 614443) (lf 3424627)) (node (node (lf 12416524455) (lf 8560226076996030562318) (lf 12416524455) (lf 12416524455)) (lf 100949364644900102929465414) (lf 2023669) (lf 125358150811726))) (node (node (node (lf 10403045515) (lf 8486466156383682871372) (lf 10403045515) (lf 10403045515)) (node (lf 33538930286629) (lf 7674692296060883664922) (lf 33538930286629) (lf 33538930286629)) (lf 135804250415255) (lf 17249059040)) (node (node (lf 117110136283283) (lf 1022408385884373028) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819316910) (lf 1153049059096592422) (lf 12819316910) (lf 12819316910)) (lf 57731139018789) (lf 3260743)) (node (node (lf 15033704592) (lf 7674584201973245181964) (lf 15033704592) (lf 15033704592)) (node (lf 7047028805) (lf 891820484667686980) (lf 7047028805) (lf 7047028805)) (lf 1941613) (lf 3359103)) (node (node (lf 1532075) (lf 6493974571253223391252) (lf 1532075) (lf 1532075)) (lf 1712209) (lf 958565) (lf 138553901154406))) (node (node (node (lf 1216014783430656015) (lf 1022408384273760268) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 9002857885867424759956) (lf 7674593220167616217120) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 119311441764553) (lf 3244301)) (node (node (lf 2214797335) (lf 1044959920468590648) (lf 2214797335) (lf 2214797335)) (node (lf 1441185969377509408) (lf 114361021104176) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 131407277777095) (lf 3342681)) (node (node (lf 1315079681179164706) (lf 17181016076) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 630859) (lf 17181491270) (lf 630859) (lf 630859)) (lf 909391) (lf 102266661453876)) (node (node (lf 15906152589) (lf 6936804515414115024916) (lf 15906152589) (lf 15906152589)) (lf 123709085556937) (lf 974935) (lf 8264979110216524578862)))) (node (node (node (node (lf 548899) (lf 8265060178308352278580) (lf 548899) (lf 548899)) (node (lf 97318524477583) (lf 96767089967126) (lf 97318524477583) (lf 97318524477583)) (lf 12544308436063486623812) (lf 1711436585663037500)) (node (node (lf 14026940559) (lf 1022413882503069718) (lf 14026940559) (lf 14026940559)) (node (lf 105016045559963) (lf 1153025968949411872) (lf 105016045559963) (lf 105016045559963)) (lf 8523604047) (lf 3260711)) (node (node (lf 483355) (lf 15571116136) (lf 483355) (lf 483355)) (node (lf 125907840344261) (lf 114361557975096) (lf 125907840344261) (lf 125907840344261)) (lf 1049465172316979368) (lf 3359079)) (node (node (lf 2751782949) (lf 1153022669206519822) (lf 2751782949) (lf 2751782949)) (lf 1062963875027697860) (lf 1657384043480219696) (lf 123157785346106))) (node (node (node (lf 1384601) (lf 139652339056726) (lf 1384601) (lf 1384601)) (node (lf 11879702673) (lf 87971265249306) (lf 11879702673) (lf 11879702673)) (lf 1761367) (lf 141304358953151)) (node (node (lf 12013707411) (lf 1022408385615937568) (lf 12013707411) (lf 12013707411)) (node (lf 1024061) (lf 8560081975002093977638) (lf 1024061) (lf 1024061)) (lf 140752589619360) (lf 3350935)) (node (node (lf 4093812749) (lf 6936669403027247153164) (lf 4093812749) (lf 4093812749)) (node (lf 127008023109831) (lf 8560226102284798001212) (lf 127008023109831) (lf 127008023109831)) (lf 2056429) (lf 3424633)) (node (node (lf 15637749925) (lf 9530228750) (lf 15637749925) (lf 15637749925)) (lf 114912858300559) (lf 2007219) (lf 117661971955796))) (node (node (node (lf 13624369291) (lf 8486466157483194499150) (lf 13624369291) (lf 13624369291)) (node (lf 93091568025198314593337380) (lf 108861986488346) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 972895731106496662) (lf 3227907)) (node (node (lf 116560313385109) (lf 1022431475763118118) (lf 116560313385109) (lf 116560313385109)) (node (lf 17047216302) (lf 1153022671488221232) (lf 17047216302) (lf 17047216302)) (lf 134705812644037) (lf 3457357)) (node (node (lf 2885984291) (lf 96766418878476) (lf 2885984291) (lf 2885984291)) (node (lf 13490512069) (lf 936856480941473860) (lf 13490512069) (lf 13490512069)) (lf 8389501029) (lf 3473791)) (node (node (lf 12685025451) (lf 87970862596116) (lf 12685025451) (lf 12685025451)) (lf 5436465169) (lf 8389566549) (lf 7600869301964008489006))) (node (node (node (lf 113261375783055) (lf 16845471756) (lf 113261375783055) (lf 113261375783055)) (node (lf 1515577) (lf 96767761055776) (lf 1515577) (lf 1515577)) (lf 123709622493337) (lf 3326223)) (node (node (lf 3825410069) (lf 1044959920737026108) (lf 3825410069) (lf 3825410069)) (node (lf 13356277955) (lf 17181311024) (lf 13356277955) (lf 13356277955)) (lf 9076870068535266394278) (lf 3473755)) (node (node (lf 15369281699) (lf 1153002877996924942) (lf 15369281699) (lf 15369281699)) (node (lf 13758980291) (lf 1153040265822011472) (lf 13758980291) (lf 13758980291)) (lf 8523735119) (lf 117659824472116)) (node (node (lf 1062946280492531852) (lf 7674692292762348781588) (lf 1062946280492531852) (lf 1062946280492531852)) (lf 941365585509941392) (lf 17114783959) (lf 8265069182209072152622)))) (node (node (node (node (lf 1597579) (lf 112162668904506) (lf 1597579) (lf 1597579)) (node (lf 105015105904783) (lf 828744801116946454) (lf 105015105904783) (lf 105015105904783)) (lf 119311307530389) (lf 141304224719037)) (node (node (lf 11879587985) (lf 15234940950) (lf 11879587985) (lf 11879587985)) (node (lf 9224227824150620029098) (lf 114359947362336) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 53332690018337) (lf 3457327)) (node (node (lf 12483518602) (lf 140754334580840) (lf 12483518602) (lf 12483518602)) (node (lf 1026937276696404162) (lf 8560262128882793775160) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 893027) (lf 3457387)) (node (node (lf 3288670245) (lf 7305793436785970806798) (lf 3288670245) (lf 3288670245)) (lf 1062962225558880396) (lf 958515) (lf 113263388508236))) (node (node (node (lf 1138699) (lf 7600977394952135344186) (lf 1138699) (lf 1138699)) (node (lf 11289668610479358230546) (lf 91269800181786) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 52232641372183) (lf 9445881521099734106302)) (node (node (lf 14161207443) (lf 1022425977802244128) (lf 14161207443) (lf 14161207443)) (node (lf 16980091067) (lf 8560118003799113007142) (lf 16980091067) (lf 16980091067)) (lf 843875) (lf 3178821)) (node (node (lf 6509830169) (lf 6789122472035066576908) (lf 6509830169) (lf 6509830169)) (node (lf 1035945575865450695) (lf 1044938474623057980) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 2056431) (lf 3219847)) (node (node (lf 8560118009301034123428) (lf 6789077440436839301140) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 113813078204559) (lf 2056403) (lf 138552827412566))) (node (node (node (lf 9731940491) (lf 8486529212276024311894) (lf 9731940491) (lf 9731940491)) (node (lf 103915996995749) (lf 10335535130) (lf 103915996995749) (lf 103915996995749)) (lf 1777753) (lf 3383707)) (node (node (lf 152837887819799) (lf 1022424879364341808) (lf 152837887819799) (lf 152837887819799)) (node (lf 4228259873) (lf 8560136023695180660784) (lf 4228259873) (lf 4228259873)) (lf 9003074085041039229124) (lf 3244369)) (node (node (lf 3422904355) (lf 1153024868095590412) (lf 3422904355) (lf 3422904355)) (node (lf 14027399365) (lf 13154107460) (lf 14027399365) (lf 14027399365)) (lf 15906676941) (lf 112161863598126)) (node (node (lf 12684976269) (lf 7674584206371291693076) (lf 12684976269) (lf 12684976269)) (lf 6510223433) (lf 16980549845) (lf 9297969756748374245422))) (node (node (node (lf 2214731791) (lf 1022405085873045518) (lf 2214731791) (lf 2214731791)) (node (lf 466985) (lf 7674674284960909033504) (lf 466985) (lf 466985)) (lf 1008925627905540248) (lf 3227927)) (node (node (lf 5973155865) (lf 1022435875957178438) (lf 5973155865) (lf 5973155865)) (node (lf 14161633475) (lf 1153024871048380472) (lf 14161633475) (lf 14161633475)) (lf 7047274597) (lf 3318163)) (node (node (lf 1026919682362613922) (lf 84671925010446) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 927853687049044106) (lf 1044949469739335760) (lf 927853687049044106) (lf 927853687049044106)) (lf 16040911055) (lf 1523770)) (node (node (lf 1433647) (lf 107762072190996) (lf 1433647) (lf 1433647)) (lf 5839167571) (lf 7986683961) (lf 8486529190285791756334)))) (node (node (node (node (lf 106663500726410) (lf 126456320278586) (lf 106663500726410) (lf 106663500726410)) (node (lf 8781442908838841073806) (lf 114359276273686) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 134704738771093) (lf 1153060609606975676)) (node (node (lf 1204243) (lf 1022420479841370138) (lf 1204243) (lf 1204243)) (node (lf 1548349) (lf 1153040262600785952) (lf 1548349) (lf 1548349)) (lf 1585320401457315872) (lf 3309875)) (node (node (lf 2214813709) (lf 5682263784414951669772) (lf 2214813709) (lf 2214813709)) (node (lf 56630687948871) (lf 17181376568) (lf 56630687948871) (lf 56630687948871)) (lf 909387) (lf 3441009)) (node (node (lf 7046832169) (lf 108861181181966) (lf 7046832169) (lf 7046832169)) (lf 52232238784583) (lf 811091) (lf 126457528238156))) (node (node (node (lf 9597722763) (lf 8412643141396086767674) (lf 9597722763) (lf 9597722763)) (node (lf 12550824099) (lf 7010591495007622332442) (lf 12550824099) (lf 12550824099)) (lf 119311441748167) (lf 141304359002337)) (node (node (lf 1220629) (lf 16845635616) (lf 1220629) (lf 1220629)) (node (lf 4228341807) (lf 1153025969352065062) (lf 4228341807) (lf 4228341807)) (lf 1892579) (lf 3342661)) (node (node (lf 6509830169) (lf 87970325725196) (lf 6509830169) (lf 6509830169)) (node (lf 5973286983) (lf 8560262132181328658494) (lf 5973286983) (lf 5973286983)) (lf 1859755) (lf 3441021)) (node (node (lf 3959775243) (lf 6789095454835348815892) (lf 3959775243) (lf 3959775243)) (lf 8781587041621250719886) (lf 1728691) (lf 138553498501216))) (node (node (node (lf 1171471) (lf 1022398488668962828) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 6936714450018637217824) (lf 101716973625493) (lf 101716973625493)) (lf 5973385289) (lf 3260681)) (node (node (lf 117657945956498) (lf 15235153968) (lf 117657945956498) (lf 117657945956498)) (node (lf 3825606689) (lf 8560145030894435418160) (lf 3825606689) (lf 3825606689)) (lf 1892455) (lf 3424599)) (node (node (lf 12013838499) (lf 114358605185036) (lf 12013838499) (lf 12013838499)) (node (lf 15638077641) (lf 1153035867104346182) (lf 15638077641) (lf 15638077641)) (lf 1941709) (lf 123156980039726)) (node (node (lf 15906349233) (lf 6789194534027151147028) (lf 15906349233) (lf 15906349233)) (lf 123709085573325) (lf 16443416757) (lf 126455514972206))) (node (node (node (lf 3288473613) (lf 1022401787740766228) (lf 3288473613) (lf 3288473613)) (node (lf 12416614552) (lf 1153022670414479392) (lf 12416614552) (lf 12416614552)) (lf 190221820510234) (lf 3490077)) (node (node (lf 10805780629) (lf 15235416144) (lf 10805780629) (lf 10805780629)) (node (lf 55531042086981) (lf 8560145035292481929272) (lf 55531042086981) (lf 55531042086981)) (lf 860261) (lf 3440993)) (node (node (lf 1324114368627277863) (lf 1153012773601722382) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 12249124497688531386380) (lf 17181638744) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16040714415) (lf 1753174)) (node (node (lf 34637904994319) (lf 118757188632596) (lf 34637904994319) (lf 34637904994319)) (lf 14295916739) (lf 1693418338862694456) (lf 112162266251316))))) (node (node (node (node (node (lf 548875) (lf 139650057355316) (lf 548875) (lf 548875)) (node (lf 91277957943850287122137102) (lf 84672461881366) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 48933972369477) (lf 2056379)) (node (node (lf 9731956877) (lf 1044959918052671508) (lf 9731956877) (lf 9731956877)) (node (lf 11584834534455804051482) (lf 7674701306558673305632) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 8523620447) (lf 3309861)) (node (node (lf 14564139161) (lf 124809066037336) (lf 14564139161) (lf 14564139161)) (node (lf 125907840311491) (lf 108863999754296) (lf 125907840311491) (lf 125907840311491)) (lf 128108608659625) (lf 3424613)) (node (node (lf 126455515512999) (lf 7674674275065304383502) (lf 126455515512999) (lf 126455515512999)) (node (lf 114912724033677) (lf 17181769832) (lf 114912724033677) (lf 114912724033677)) (lf 1657385143260479568) (lf 2080894))) (node (node (node (lf 1253521) (lf 139651802185806) (lf 1253521) (lf 1253521)) (node (lf 401449) (lf 1153049058022850582) (lf 401449) (lf 401449)) (lf 9002984002601856041108) (lf 1720444884563640382)) (node (node (lf 3422773267) (lf 1044959918455324698) (lf 3422773267) (lf 3422773267)) (node (lf 8389107771) (lf 1153049058693939232) (lf 8389107771) (lf 8389107771)) (lf 141302345375905) (lf 3440955)) (node (node (lf 2214764557) (lf 5903633720499123699724) (lf 2214764557) (lf 2214764557)) (node (lf 127007486189767) (lf 7674737350748855124028) (lf 127007486189767) (lf 127007486189767)) (lf 13355938164704931299370) (lf 3252619)) (node (node (lf 15637749927) (lf 1153035863346249742) (lf 15637749927) (lf 15637749927)) (lf 100949364581849158054887438) (lf 2056437) (lf 126457662455886))) (node (node (node (lf 11476787339) (lf 8486529206778466173004) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286613) (lf 103364428267546) (lf 33538930286613) (lf 33538930286613)) (lf 118211661586583) (lf 17249042656)) (node (node (lf 98966248267922) (lf 1022431475628900388) (lf 98966248267922) (lf 98966248267922)) (node (lf 139650796044462) (lf 7674674293757002055728) (lf 139650796044462) (lf 139650796044462)) (lf 107598678076773038304280644) (lf 3293511)) (node (node (lf 123156108083344) (lf 90169349013516) (lf 123156108083344) (lf 123156108083344)) (node (lf 5973352521) (lf 8560181070686570725444) (lf 5973352521) (lf 5973352521)) (lf 893029) (lf 3383707)) (node (node (lf 1400971) (lf 6789122476433113088020) (lf 1400971) (lf 1400971)) (lf 5436465229) (lf 958549) (lf 139653412798566))) (node (node (node (lf 113811198713999) (lf 1022425976460066828) (lf 113811198713999) (lf 113811198713999)) (node (lf 9002839869819446395028) (lf 91270202834976) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 119311441764505) (lf 3162383)) (node (node (lf 3825410071) (lf 140752723574840) (lf 3825410071) (lf 3825410071)) (node (lf 1441184869865881632) (lf 118759067680816) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 128108608413863) (lf 3359067)) (node (node (lf 10773348927599102173218) (lf 5903624714399380570126) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 647243) (lf 140750776680518) (lf 647243) (lf 647243)) (lf 909359) (lf 112162266251316)) (node (node (lf 15906349197) (lf 7674674278363839266836) (lf 15906349197) (lf 15906349197)) (lf 123709085556881) (lf 8523800663) (lf 8486340039101441851438)))) (node (node (node (node (lf 1161964990027153418) (lf 7896161325630509187124) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 105015240155279) (lf 7305739397988488773654) (lf 105015240155279) (lf 105015240155279)) (lf 12544308436063486623764) (lf 208915598835772)) (node (node (lf 10805715085) (lf 1022425977131155478) (lf 10805715085) (lf 10805715085)) (node (lf 103916399648923) (lf 107762877497376) (lf 103916399648923) (lf 103916399648923)) (lf 12913288357932668993614) (lf 3309863)) (node (node (lf 102264984453258) (lf 2097379) (lf 102264984453258) (lf 102264984453258)) (node (lf 125908377247941) (lf 936849883871707192) (lf 125908377247941) (lf 125908377247941)) (lf 128108541313192) (lf 3457383)) (node (node (lf 3288670247) (lf 7674692289463813898254) (lf 3288670247) (lf 3288670247)) (lf 936861435992506508) (lf 974965) (lf 125356808634426))) (node (node (node (lf 1646745) (lf 126459138850916) (lf 1646745) (lf 1646745)) (node (lf 97318457376912) (lf 720660609083113498) (lf 97318457376912) (lf 97318457376912)) (lf 52232775721031) (lf 141304358887615)) (node (node (lf 14161191059) (lf 1022413883174158368) (lf 14161191059) (lf 14161191059)) (node (lf 8389107765) (lf 1153018272770555942) (lf 8389107765) (lf 8389107765)) (lf 140752589553824) (lf 3375425)) (node (node (lf 1279055281669750796) (lf 84671790792716) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 963883583378350274) (lf 118759872987196) (lf 963883583378350274) (lf 963883583378350274)) (lf 1941707) (lf 3449251)) (node (node (lf 12416589993) (lf 17181032462) (lf 12416589993) (lf 12416589993)) (lf 131405666967751) (lf 2023651) (lf 123159664394326))) (node (node (node (lf 7453250302387237781643) (lf 8265105231896812109908) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593337364) (lf 8560181047596826542106) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1108004270019068054) (lf 3416479)) (node (node (lf 1237015) (lf 15235072038) (lf 1237015) (lf 1237015)) (node (lf 4228358177) (lf 7674692308155511570480) (lf 4228358177) (lf 4228358177)) (lf 134705812644005) (lf 3457359)) (node (node (lf 3422855203) (lf 7674674273965792755724) (lf 3422855203) (lf 3422855203)) (node (lf 14027399367) (lf 8560226106682844512324) (lf 14027399367) (lf 14027399367)) (lf 7315693645) (lf 98967723868206)) (node (node (lf 11879669901) (lf 8560009907512451268628) (lf 11879669901) (lf 11879669901)) (lf 5436448841) (lf 8389566517) (lf 7896017207143898185774))) (node (node (node (lf 113261375774858) (lf 124803965763596) (lf 113261375774858) (lf 113261375774858)) (node (lf 3825639449) (lf 8560081971703559094304) (lf 3825639449) (lf 3825639449)) (lf 1008925627905638600) (lf 3277077)) (node (node (lf 5972893717) (lf 16845881406) (lf 5972893717) (lf 5972893717)) (node (lf 13624713411) (lf 140749300285488) (lf 13624713411) (lf 13624713411)) (lf 9076843046387410583718) (lf 3490139)) (node (node (lf 12148088997) (lf 82472901722126) (lf 12148088997) (lf 12148088997)) (node (lf 13758980235) (lf 13959413840) (lf 13758980235) (lf 13758980235)) (lf 8523735087) (lf 123157382692916)) (node (node (lf 1062952877965000844) (lf 103364025614356) (lf 1062952877965000844) (lf 1062952877965000844)) (lf 1008921229322190992) (lf 16577781975) (lf 8486430111093989425198)))) (node (node (node (node (lf 1335443) (lf 113262180548666) (lf 1335443) (lf 1335443)) (node (lf 105015105872015) (lf 1153022669743390742) (lf 105015105872015) (lf 105015105872015)) (lf 117112149942421) (lf 141304224653501)) (node (node (lf 14027071633) (lf 124804636852246) (lf 14027071633) (lf 14027071633)) (node (lf 9224227824150619963546) (lf 936836689732173856) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 53332689952801) (lf 3162419)) (node (node (lf 102264984453258) (lf 5903597691702104670220) (lf 102264984453258) (lf 102264984453258)) (node (lf 1026937276964839618) (lf 1153040264211398712) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 893003) (lf 3285391)) (node (node (lf 3825541157) (lf 7674728318260832927758) (lf 3825541157) (lf 3825541157)) (lf 1062963875027648652) (lf 974947) (lf 117661435084876))) (node (node (node (lf 1006739467) (lf 8265060181606887161914) (lf 1006739467) (lf 1006739467)) (node (lf 12550840499) (lf 96767358402586) (lf 12550840499) (lf 12550840499)) (lf 103367511432038939215151174) (lf 1153061709118619838)) (node (node (lf 12013756563) (lf 1022431475360464928) (lf 12013756563) (lf 12013756563)) (node (lf 16980091061) (lf 1153022670817132582) (lf 16980091061) (lf 16980091061)) (lf 811075) (lf 3195205)) (node (node (lf 270353) (lf 6936696424625011425292) (lf 270353) (lf 270353)) (node (lf 1646665) (lf 114361960628286) (lf 1646665) (lf 1646665)) (lf 1958091) (lf 3375485)) (node (node (lf 3154468899) (lf 7010438369321756573716) (lf 3154468899) (lf 3154468899)) (lf 131405532684431) (lf 2056371) (lf 139652339056726))) (node (node (node (lf 13758472331) (lf 8486529217773582450784) (lf 13758472331) (lf 13758472331)) (node (lf 103915996995733) (lf 127553684439066) (lf 103915996995733) (lf 103915996995733)) (lf 5973401685) (lf 3178761)) (node (node (lf 118207768879251) (lf 1022425978875985968) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094107697) (lf 1153024870511509552) (lf 4094107697) (lf 4094107697)) (lf 9003074085041039229092) (lf 3342673)) (node (node (lf 87650737709102135901454371) (lf 104463000387596) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14564270277) (lf 17181474884) (lf 14564270277) (lf 14564270277)) (lf 1941733) (lf 113261375242286)) (node (node (lf 12685025445) (lf 90169885884436) (lf 12685025445) (lf 12685025445)) (lf 6510223377) (lf 16980549813) (lf 102266258800686))) (node (node (node (lf 3288473615) (lf 1022413881966198798) (lf 3288473615) (lf 3288473615)) (node (lf 466969) (lf 7969822190140798730272) (lf 466969) (lf 466969)) (lf 1008925627771322520) (lf 3277079)) (node (node (lf 10268893333) (lf 15235334214) (lf 10268893333) (lf 10268893333)) (node (lf 1613893) (lf 7674701319752812838968) (lf 1613893) (lf 1613893)) (lf 7047274597) (lf 3342687)) (node (node (lf 1368103) (lf 6493974567954688507918) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 140751447769168) (lf 1679437) (lf 1679437)) (lf 16040911023) (lf 1671244)) (node (node (lf 26941189349415) (lf 108861583835156) (lf 26941189349415) (lf 26941189349415)) (lf 696403) (lf 7047159865) (lf 9298185929530488422446)))) (node (node (node (node (lf 204817) (lf 139650460008506) (lf 204817) (lf 204817)) (node (lf 8781505959783715651726) (lf 118757322850326) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 134704470204565) (lf 1153060609606910140)) (node (node (lf 1543675923) (lf 1022431474957811738) (lf 1543675923) (lf 1543675923)) (node (lf 4094124085) (lf 10738188320) (lf 4094124085) (lf 4094124085)) (lf 1585320401054597152) (lf 3391797)) (node (node (lf 4093911067) (lf 5903624713299868942348) (lf 4093911067) (lf 4093911067)) (node (lf 12027664488512367419458) (lf 140749837156408) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 909355) (lf 3457393)) (node (node (lf 7046897705) (lf 891790797853736974) (lf 7046897705) (lf 7046897705)) (lf 44535523106831) (lf 811059) (lf 116562057658446))) (node (node (node (lf 10403029131) (lf 8412679170193105797178) (lf 10403029131) (lf 10403029131)) (node (lf 12550824083) (lf 7674674281662374150170) (lf 12550824083) (lf 12550824083)) (lf 119311441748119) (lf 141304291885280)) (node (node (lf 5704458261) (lf 124805307940896) (lf 5704458261) (lf 5704458261)) (node (lf 8523341883) (lf 891803991993270310) (lf 8523341883) (lf 8523341883)) (lf 1859779) (lf 3162439)) (node (node (lf 10805772432) (lf 720652912501719052) (lf 10805772432) (lf 10805772432)) (node (lf 7047028807) (lf 127556100358206) (lf 7047028807) (lf 7047028807)) (lf 2056395) (lf 3473789)) (node (node (lf 10994520702000933650442) (lf 6936669407425293664276) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 1071971074416656526) (lf 9224480056518695862450) (lf 139653010145376))) (node (node (node (lf 1215997189231337482) (lf 1022399588180606988) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 103915996881045) (lf 7674584212968361459744) (lf 103915996881045) (lf 103915996881045)) (lf 5973385241) (lf 3293449)) (node (node (lf 14362542231) (lf 1044959919931719728) (lf 14362542231) (lf 14362542231)) (node (lf 1441185969646010416) (lf 1153025970023153712) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 57731273252903) (lf 3178841)) (node (node (lf 12013854883) (lf 118756651761676) (lf 12013854883) (lf 12013854883)) (node (lf 15638143177) (lf 1153040265150922822) (lf 15638143177) (lf 15638143177)) (lf 1957999) (lf 126455514972206)) (node (node (lf 15906250893) (lf 7010555462912068419604) (lf 15906250893) (lf 15906250893)) (lf 114912858316945) (lf 2023543) (lf 7527109347266800336942))) (node (node (node (lf 5435957261) (lf 1022413882368851988) (lf 5435957261) (lf 5435957261)) (node (lf 12416516248) (lf 7674692299359418548256) (lf 12416516248) (lf 12416516248)) (lf 190221015138330) (lf 3457315)) (node (node (lf 12416393365) (lf 124808529166416) (lf 12416393365) (lf 12416393365)) (node (lf 11953868503918762827842) (lf 1153025970560024632) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 7047258185) (lf 3473761)) (node (node (lf 127005338427555) (lf 7674638246268285353998) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724082885) (lf 140751984640088) (lf 114912724082885) (lf 114912724082885)) (lf 7449944113) (lf 1835104)) (node (node (lf 34637770711055) (lf 9932881940) (lf 34637770711055) (lf 34637770711055)) (lf 14295916691) (lf 1693418338057388088) (lf 113261777895476))))) (node (node (node (node (node (lf 286739) (lf 8486340042399976734772) (lf 286739) (lf 286739)) (node (lf 105015240155307) (lf 6789122477532624715798) (lf 105015240155307) (lf 105015240155307)) (lf 48933972369429) (lf 2072701)) (node (node (lf 10805715087) (lf 1022405086409916438) (lf 10805715087) (lf 10805715087)) (node (lf 11584834534455803985946) (lf 104464342564896) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 6376054863) (lf 3162407)) (node (node (lf 1269787) (lf 140752723837016) (lf 1269787) (lf 1269787)) (node (lf 125908377182403) (lf 891813887597920312) (lf 125908377182403) (lf 125908377182403)) (lf 128108541542600) (lf 3457381)) (node (node (lf 126455515504802) (lf 101164599672846) (lf 126455515504802) (lf 126455515504802)) (node (lf 130306155323533) (lf 140753058463838) (lf 130306155323533) (lf 130306155323533)) (lf 1657385143260479536) (lf 112162668904506))) (node (node (node (lf 1384593) (lf 139652204838996) (lf 1384593) (lf 1384593)) (node (lf 401425) (lf 6789122479731647971354) (lf 401425) (lf 401425)) (lf 1098995421161226388) (lf 1720444884026638398)) (node (node (lf 10134659219) (lf 140752723329050) (lf 10134659219) (lf 10134659219)) (node (lf 499765) (lf 8560181053094384680996) (lf 499765) (lf 499765)) (lf 140752589619408) (lf 3506491)) (node (node (lf 4093911061) (lf 82472767504396) (lf 4093911061) (lf 4093911061)) (node (lf 127007486173379) (lf 108864268189756) (lf 127007486173379) (lf 127007486173379)) (lf 1958125) (lf 3375481)) (node (node (lf 11879653541) (lf 972855591146553358) (lf 11879653541) (lf 11879653541)) (lf 100949364644900102929465358) (lf 2007267) (lf 138552290541646))) (node (node (node (lf 13624270987) (lf 9298185946023162839116) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 104463939911706) (lf 31339638464533) (lf 31339638464533)) (lf 135804116066455) (lf 3162371)) (node (node (lf 116558434312338) (lf 15235055652) (lf 116558434312338) (lf 116558434312338)) (node (lf 17047216314) (lf 101166881374256) (lf 17047216314) (lf 17047216314)) (lf 107598678076773038304280612) (lf 3342663)) (node (node (lf 123156108083344) (lf 91268860657676) (lf 123156108083344) (lf 123156108083344)) (node (lf 7047094345) (lf 1153030369411907652) (lf 7047094345) (lf 7047094345)) (lf 1024109) (lf 3408255)) (node (node (lf 12550791339) (lf 6936696429023057936404) (lf 12550791339) (lf 12550791339)) (lf 5436465225) (lf 958517) (lf 139654889193596))) (node (node (node (lf 95667176464522) (lf 1022431474018287628) (lf 95667176464522) (lf 95667176464522)) (node (lf 9002857884217955877012) (lf 6936768493214165762080) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 123709622509721) (lf 3244303)) (node (node (lf 5972893719) (lf 1022431477239513148) (lf 5972893719) (lf 5972893719)) (node (lf 1597507) (lf 11811930160) (lf 1597507) (lf 1597507)) (lf 131407143297191) (lf 3391835)) (node (node (lf 1315106070263562277) (lf 81373390077966) (lf 1315106070263562277) (lf 1315106070263562277)) (node (lf 614467) (lf 118761215164496) (lf 614467) (lf 614467)) (lf 8523735143) (lf 113261777895476)) (node (node (lf 846773498378748044) (lf 101165002326036) (lf 846773498378748044) (lf 846773498378748044)) (lf 1008921229322191048) (lf 7986798679) (lf 7600977388355065577518)))) (node (node (node (node (lf 1204363) (lf 8412724202890844700724) (lf 1204363) (lf 1204363)) (node (lf 131404458762415) (lf 7969822184643240591382) (lf 131404458762415) (lf 131404458762415)) (lf 12544308434414017740820) (lf 208915598770236)) (node (node (lf 11879456909) (lf 1022431474689376278) (lf 11879456909) (lf 11879456909)) (node (lf 103916399583387) (lf 7674737335355692335136) (lf 103916399583387) (lf 103916399583387)) (lf 1843297) (lf 3162411)) (node (node (lf 10403070090) (lf 2097403) (lf 10403070090) (lf 10403070090)) (node (lf 954875284611965122) (lf 118759604551736) (lf 954875284611965122) (lf 954875284611965122)) (lf 128108407095464) (lf 3539303)) (node (node (lf 3825541159) (lf 103363622961166) (lf 3825541159) (lf 3825541159)) (lf 8707800064226900869260) (lf 958563) (lf 138550948364346))) (node (node (node (lf 1646761) (lf 139653278580836) (lf 1646761) (lf 1646761)) (node (lf 1466419) (lf 8560009910810986151962) (lf 1466419) (lf 1466419)) (lf 52232775720983) (lf 140204310388927)) (node (node (lf 10403111059) (lf 1022418281220735008) (lf 10403111059) (lf 10403111059)) (node (lf 12685107381) (lf 7674674288259443916838) (lf 12685107381) (lf 12685107381)) (lf 1153045214162190496) (lf 3522881)) (node (node (lf 1318945) (lf 6051252709085342334988) (lf 1318945) (lf 1318945)) (node (lf 1035941177416278210) (lf 127555966140476) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 1941675) (lf 3473785)) (node (node (lf 15637815465) (lf 140747018584078) (lf 15637815465) (lf 15637815465)) (lf 114912858267791) (lf 2023635) (lf 125358687682646))) (node (node (node (lf 5167521805) (lf 8412679184486756958292) (lf 5167521805) (lf 5167521805)) (node (lf 103916265447603) (lf 114359544709146) (lf 103916265447603) (lf 103916265447603)) (lf 1108004270018969750) (lf 3514795)) (node (node (lf 152833727062034) (lf 1044959919260631078) (lf 152833727062034) (lf 152833727062034)) (node (lf 4228325425) (lf 103365904662576) (lf 4228325425) (lf 4228325425)) (lf 128108474179749) (lf 3178833)) (node (node (lf 2886000675) (lf 101164465455116) (lf 2886000675) (lf 2886000675)) (node (lf 14564270279) (lf 8560262135479863541828) (lf 14564270279) (lf 14564270279)) (lf 8389501005) (lf 1425454)) (node (node (lf 12684976293) (lf 1153009475469443092) (lf 12684976293) (lf 12684976293)) (lf 6510223437) (lf 7852564565) (lf 8412526041208705155118))) (node (node (node (lf 1187857) (lf 1044959917515800588) (lf 1187857) (lf 1187857)) (node (lf 466997) (lf 1153018272367902752) (lf 466997) (lf 466997)) (lf 1008925627905638552) (lf 3162391)) (node (node (lf 3825475609) (lf 15235317828) (lf 3825475609) (lf 3825475609)) (node (lf 13624729795) (lf 7674692312553558081592) (lf 13624729795) (lf 13624729795)) (lf 9076870067985174806694) (lf 3162463)) (node (node (lf 15369314469) (lf 675618015739559950) (lf 15369314469) (lf 15369314469)) (node (lf 13893198019) (lf 127557308317776) (lf 13893198019) (lf 13893198019)) (lf 7449731119) (lf 126455917625396)) (node (node (lf 1062952877562298508) (lf 1153024868632461332) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 1008921229322158224) (lf 7986815065) (lf 9298086850338686091310)))) (node (node (node (node (lf 1597587) (lf 123157785346106) (lf 1597587) (lf 1597587)) (node (lf 131404458745999) (lf 103364159832086) (lf 131404458745999) (lf 131404458745999)) (lf 134704738771141) (lf 1153060609606975724)) (node (node (lf 14027202705) (lf 1044959918186889238) (lf 14027202705) (lf 14027202705)) (node (lf 9224218816401005428890) (lf 8560226086891635212320) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 53332287299617) (lf 3227955)) (node (node (lf 102264984453258) (lf 7674485122781442850828) (lf 102264984453258) (lf 102264984453258)) (node (lf 1026937276964864197) (lf 12348801080) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 892971) (lf 3375473)) (node (node (lf 7046766629) (lf 882783598598979598) (lf 7046766629) (lf 7046766629)) (lf 1695823) (lf 974931) (lf 123158993305676))) (node (node (node (lf 1812062219) (lf 8412634134196832010298) (lf 1812062219) (lf 1812062219)) (node (lf 12148170915) (lf 8560081968405024210970) (lf 12148170915) (lf 12148170915)) (lf 103367511405016791359471638) (lf 1153061709118554302)) (node (node (lf 14161240211) (lf 1022435873407041568) (lf 14161240211) (lf 14161240211)) (node (lf 138551150198964) (lf 7674692302657953431590) (lf 138551150198964) (lf 138551150198964)) (lf 811043) (lf 3227973)) (node (node (lf 6509830161) (lf 7305631306099873546252) (lf 6509830161) (lf 6509830161)) (node (lf 4899528773) (lf 8560226103384309628990) (lf 4899528773) (lf 4899528773)) (lf 1958059) (lf 3391869)) (node (node (lf 3959808043) (lf 82473304375316) (lf 3959808043) (lf 3959808043)) (lf 1071971074416656582) (lf 1859795) (lf 125359358771296))) (node (node (node (lf 13758505101) (lf 9298194966416557129828) (lf 13758505101) (lf 13758505101)) (node (lf 99517816152213) (lf 17181130778) (lf 99517816152213) (lf 99517816152213)) (lf 6510288983) (lf 3211529)) (node (node (lf 10201784466) (lf 1022431476434206768) (lf 10201784466) (lf 10201784466)) (node (lf 4094107681) (lf 7969849220534656024624) (lf 4094107681) (lf 4094107681)) (lf 8707908163813707907236) (lf 3424597)) (node (node (lf 11208532131) (lf 107761535320076) (lf 11208532131) (lf 11208532131)) (node (lf 15638012101) (lf 114362497499206) (lf 15638012101) (lf 15638012101)) (lf 16980484301) (lf 116559910174766)) (node (node (lf 11879620749) (lf 8560027921910960783380) (lf 11879620749) (lf 11879620749)) (lf 101553310987325458780586000) (lf 16443547861) (lf 112161863598126))) (node (node (node (lf 5435957263) (lf 1022431474152505358) (lf 5435957263) (lf 5435957263)) (node (lf 101716906541208) (lf 101165807632416) (lf 101716906541208) (lf 101716906541208)) (lf 6375956507) (lf 3293463)) (node (node (lf 10805780631) (lf 124807858077766) (lf 10805780631) (lf 10805780631)) (node (lf 46734143692867) (lf 104465953177656) (lf 46734143692867) (lf 46734143692867)) (lf 860263) (lf 3375457)) (node (node (lf 1324083581899038754) (lf 7674566188674247294990) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 44535388872717) (lf 1153049061915164752) (lf 44535388872717) (lf 44535388872717)) (lf 17114718415) (lf 1687630)) (node (node (lf 34637904994343) (lf 8560181044298291658772) (lf 34637904994343) (lf 34637904994343)) (lf 712787) (lf 1693418338862825560) (lf 9298194936729743179822)))) (node (node (node (node (lf 335889) (lf 117661435084876) (lf 335889) (lf 335889)) (node (lf 8781505959783715618958) (lf 8560262110191096102934) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1098997070630109380) (lf 1139548161054703804)) (node (node (lf 1812111379) (lf 1022435873004388378) (lf 1812111379) (lf 1812111379)) (node (lf 499771) (lf 127554087092256) (lf 499771) (lf 499771)) (lf 141302345441489) (lf 3424565)) (node (node (lf 1812111373) (lf 6936642381429482881036) (lf 1812111373) (lf 1812111373)) (node (lf 12027736546106405347394) (lf 1153049060304551992) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 811083) (lf 3482023)) (node (node (lf 11342766245) (lf 1153030365788028942) (lf 11342766245) (lf 11342766245)) (lf 52232238784527) (lf 679987) (lf 117661569302606))) (node (node (node (lf 11476770955) (lf 8486529196882861523002) (lf 11476770955) (lf 11476770955)) (node (lf 837768498751226002) (lf 101165404979226) (lf 837768498751226002) (lf 837768498751226002)) (lf 135804250415303) (lf 17249059068)) (node (node (lf 5704687637) (lf 1044959918857977888) (lf 5704687637) (lf 5704687637)) (node (lf 8523341871) (lf 1153040263003439142) (lf 8523341871) (lf 8523341871)) (lf 1859747) (lf 3211591)) (node (node (lf 123156108083344) (lf 8560009903114404757516) (lf 123156108083344) (lf 123156108083344)) (node (lf 5436416069) (lf 140750239809598) (lf 5436416069) (lf 5436416069)) (lf 1663147) (lf 3506557)) (node (node (lf 1433771) (lf 84672327663636) (lf 1433771) (lf 1433771)) (lf 1071971074416623758) (lf 2007157) (lf 126459138850916))) (node (node (node (lf 1216014781417381898) (lf 1022401787203895308) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 6936804533563976614036) (lf 90170691190816) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 103971162662587912732344344) (lf 3326217)) (node (node (lf 1253401) (lf 1022431476971077688) (lf 1253401) (lf 1253401)) (node (lf 1441185969646010400) (lf 107763951239216) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 108203214782563847118798918) (lf 3227993)) (node (node (lf 8338730055520019054755) (lf 9396011020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 13288325190) (lf 1663051) (lf 1663051)) (lf 909415) (lf 138550143057966)) (node (node (lf 12684927117) (lf 96766955749396) (lf 12684927117) (lf 12684927117)) (lf 123709085573321) (lf 1040503) (lf 7600896323561772761134))) (node (node (node (lf 3288604689) (lf 1022420479438716948) (lf 3288604689) (lf 3288604689)) (node (lf 101716906541208) (lf 103364830920736) (lf 101716906541208) (lf 101716906541208)) (lf 1558297153620230170) (lf 3178789)) (node (node (lf 14563877013) (lf 1044959922079203408) (lf 14563877013) (lf 14563877013)) (node (lf 11953940561512800755778) (lf 107764488110136) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 7047258153) (lf 3490145)) (node (node (lf 95668787273890) (lf 96766553096206) (lf 95668787273890) (lf 95668787273890)) (node (lf 114912724082829) (lf 1153049062452035672) (lf 114912724082829) (lf 114912724082829)) (lf 7315726417) (lf 1867876)) (node (node (lf 91277957943850287122169894) (lf 127553281785876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14430134467) (lf 1693417238545760312) (lf 116560312827956))))))
set_option maxRecDepth 524288 in
private def p19327 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10c0344c3787b60da41db4bf786c62fda61ac5790e6d1c262bc86368daf102c36b87089867153c3044c318aa6175c18684d2985f154436d47338b82153c3998bf59796182255dc08b00d524ae2bb87368e8b155c30b4739812a04fa399c3f706c611e2398c36508f11cb605780d68e57171422c85f68e4b112c224840101ad1c8617d84c48e3f06bc286471d8aee18c238ac08900d50ee629a83b88e170bac19846478c8e192a381c4550bed1c0625c8aba8deb03ec5e146f38bce2fd2192c57306491abe24586ae8ddf049c49544c58962131226fc4b309bd138625984e08dc71ce438145a18e8a168236cc7450e151ae638a86b88d171c5434546698e2a19a2361c7150d85197e392865e801b1c9400646b78e4a1ada344c7250d1119ce39286728d831c9436046d78e021b6233dc7010cf5149638f852482ab1c7c0aa46d58e3e1c72363c72d0e551a7e396869e8d771cb436b46ab8d561bd235ac6ab0d751a6e35586e28d331aac36a46978d561b1a33ec6f30cf91a36379868c8d0b1bcc34246498e66192234ac7330d691a3e398868e837b1cc40de46478e62191a348c7310ddd1a1e39886868b431c842d042338d3208ca347c695046519f634d82328cbf1a5c11941bd8d1e06f232ec6910379055633e81548047197c01146578cba008a32ac6570045192e32a8022801b192c00646498c920032263c4b1098d1c4e2bc87128e6f180c39b4bc5833e2f120a1c60102851c4625c871097b318045ec4bbb8c0a2eea31ac6030c6918de30186368c63180c31846398c0618e214cc6050531186e300861a82bf12fc0af44ef897613ba26ac4b909a913b625d84ec89d712ec27544e9897613a2149c60505250a563028294852f181414b44d78972135a26cc4b909b1187e300861e8c3b180430e46198c02186230bc6010c2d191e323800c985b019c02280470a8130ae19884bd05e216f2501c9251362047c5014af387fe100400d404d8a7614e40268bda95ab2a0c57982db15a930a600b800f06e5309e04583ab184b011c0344c23890a1eea55dc4bf0a7605cc0f54991932207e455d4bcd80260dc45e64c2192aa27c40928a86983f040c0a34c1d823204944964971820a09da4b2c971122a047c4b249f393e6292408f8956983704e43dd4c198b92152c3054c1786ca2e225c9c1b7172530560e585408d9b1c7c36646238912188a49ac92b126a047c514492b823204944954c138e82194416e4c11887616f2607c2310495303611f85bc919f062c4674c0b8a6e07aa604cb970d59301e09c8aa28e0f1c7c3834c058c06181410682c88cb31c9432c80228d03008c34081628e0b1c14396873a980708240c04c018dba19be398866e97ff02740684ba38c062e8a5fec0f901ad2f3619883c08e471cb439185a08d3b1ce434e46658e621992330c7330cc11a0634086568cb7008c32d86e08dbf1b7c39286d28d071c943414429811600c2089c10500610446089800f0221108621085a9085118ce30185e90ae218ca36dc60117991ac639686da8d531ac4354470d8e3e1c325fdc52d0a4e0edc24f844a97f32e5c39a4bf787ee120423c4bf58636137a5f9c1ad04fd2fc61b4838a97df196c0114bed835614325f4c46117d11c4e30282c10c6d149638985248e6f17ac318464d8c9a1cda28ac5150c1d2fae30281c7058215e431c85b105312fa61fc844c97cf16ac2dd84228dff18140e382c10af20a4c2d886388dcb1d14372464f8c9e1bfa237c5d3084511b6236802d08dd113e1fd83fd0035112e22785af08952f961b8836f00352f8e25d8573065617b42774be186d22f4a388c1a5033e1352376c4bb097e0602329c6530e2214922b5c64f0dd90fb624583650ad616342c8862307da11e2373c7390dcd0db61b6836b00350fb61f686e697bf005c08742f38b7a012c17980b700352f76104822c97b712f425f801a8d971c7c3654bd98aae18725ebc58717ab1cdc39c871897a7156c5db43258a5a12ec5e984d5064a168c2744bd38a5a0da41b784d509ae175c1874bd1897217442a884d4979f05740c34bc9897215545db474397921d0a5e6c5d30c2d2f2e3728bc98e8a1cd2349c71f0d252f1e0bf857503052f160bf85750d792f0e5de80c48cb71c5432d4bc185d60cba134c19f02ae05ca12fc25f0b5609a25dfc1a1041205fa5dec0ad015616f25ddc23505252ee62d885bb0891139e25d84e70a812ede30281c30a812ed62b98bb386d215025d2c1bf17492ec605480c4975f0b0c2bc82c6975b000c0ca8162975702a45d4c0fd01892e9e080813c974b15d410d4ba38c0a0b1a5d0c4bb0c0617a42de4b9f80b2156c0f446818e661a0235ec19f0d792e7608081448d7b055c0c146a1834600c2308c7310d790f8e1f180308a27144c30887350ca61a8439082830a421682289c5130a2e168414187230e5a1a925cdc57b07812e5e3a286a08e8f2e5c24c43ed8c9a1d1a1f3c3e700520fb2269c4b909a52e6633987250ccd1abe2b583650c46165c23c46518ca21aba5cbc5090ded2e560b88b9189720c3426c4593850a164c5c846a38e8e1ce43514b9384620a0a5c8c2870a2e182a5c7c3570a1909ee33287310d9d09e613d802b04f12e3622b85e31717171c13785fa97130fd423c45098e8a1d0a0a1c5d30c3d05060a080250285141e283802f0a11) (ReplayFast.packedGroup 6 0x229c08d8870902303d46ba4701856a15646ce8d8b10aa204445c84b9097612fc3808147005a00ac07d81730a162214400481190aa367415a88e1097212ec40884f504de203a408c26f102121566c58d9d056a12e425d85591b0e36a445f88551b16156415a8d871b5213dc45f4da9897212ec0d8850b005a09fa6c5c2b504f2362a482c4b9097e24126c5cd971b160ad4483c12f1b12241a6c5c2b503b209e46c54da789ee215627d88549163130c4584da581c603426d1c6b90ce921460ec8d8c909f12e425d885109ea213a6d0c5ad0b6e11326cec2b5097212ec2ac8d9d1b0e1c0460f8147005a00ac2858d9f9216241e48185f511c1239648889070bea23926cec1391171366e25c84bb0a0d366647d84971205238e47788c70986242a442c8c9110a091c4714d97897612e4283890a9b2b03f40654d9386a602441c283f09b2321a4092888291bb238c16d88dc9b1f21f45d888989b1b22e46c5c8e105b6236a6c4c8b910d2049408d88831ad22282482c1a902e5225647b8905086222526c3c701173936160d882769b0702a46c0c03d17b51c060138093011a1c026bfc09707dd35f62e8861e9af715842ef8624992b176464a465b8cb6117a360c34509220e6c18e86c107ad35e60ae823e9aef15542694d75814e03126b9c3fd01b5111e07c8441088d35c61758312888f0d3c2384445888a111c2de4d6f814e03d406d4d6d8ba61d12276c1a1035e13b2134c17304d206ac2754c5189de31442744d6b89b206ac26947e7879e0f243f34d6981fe2ec26a1c5c31a85359e0438c489acb024c60f4d63897617b4654c3f919511bce25986f29ac3182462385f69abf0cac652862308a213bc5fe81a51abb00540bf4a8594d22a141678a729ab70c641e183b68db31b6439a4623865617b422445e58bca188a6acc55503d92ed625d8bb49723175c5c846e38dc617da393c5f70e4e137a6abc577076d355611c8bbd04cd1c8e312851d0505101e34f86c70e46093420385fa9aa717e46a8c6c70e35303e1378c0e9a9f1c1c3754d4d86ae0c42604cc0905b92fc61ed8bf0972b156c5ca4d4b8b62098269fcd3f0e9535262a38c8099bb33743a44d4789f6131c6a2c6e30bf1350e27d84c48dc71b8c3944ca78e0e329a6a0c1030e7134fe36a85869a7b0c342134c958aaa325269dc3e707e2022c1e040d5802a003c06a8cce9a632ef46984d39848e058a059c0b3016216f269bc03b010a016467480671a6b0da42bd8d1c9a67005463b4395872a14b41c641c98476072414b4d3181f6031a697c55509a934b633780ce9a5701f432544c989920e0c18843bf8d2e19e21dcc3b9077d34a62b886389a47348c2864d27812e0fc2692c09107dd348e0158472996b00ac65a4d21819e001c0bb4d1b8206321c68d4d1f8a4e14d41c84d1d8ab6327a68dc10308e51ab635682de9a330d742864d17820a09f2279c4f302f12f5e2a38bd69a2b0cf432c4d13812e0fbc688c02f0459191e2a382ac83730d1c2c181ff040a06d40dc80770c8d343e296853f03d134362ac85d50c3d342e1bf83870a8134260d88ca29a0f03b404e8d0588620342681c411082e16f2680c0b5007a0a36146811499ff02d42de415b82b605ca12bc257018933f6266817299f7067c0bf4cf9899e143a67bc0a9018d33d601e805899e70bac642832c8997132c2874cf182f21a1c33f4cef829205e2676c03500c133ae012847299d300ec042806899cf16542ce8ce58c4a1a8c1414ce381220162670c1a702e52f5e5eb860899bf038c66b80a30cce19cc068400997de008c33a869701a2002418e4cdd8d8e17e266dc07500e629a266cc0fd04b209fa66bc03700bd25d6040807712e9335610682ca980b02241068c05185933360138ccc99a7009c012827e99a312343558678999f2bcc2264ccd804a09f2385c34b0e15332e0a4816299930a9c16f4cc38386330c6584cc781fe032a662c1c30529330e2d58296998308f414b47438e86183206ec0f701b932fe043806a997b00f40874cbb817e093265cc247126532de118829d050932d6012822c9967041c14b4cb18ab20acc30c4caf82ea0812656c2ab0a9e183a655c0af01b132a62ed85bc994f05842634ca58ae617b419584e899470d742874ca18baa186210ec1bf0439327e0df8540993b15e4160863899370a342de4c9987b631861b4857318c10ab62e682ac992f03d406b4c9582e213525cac5d71729324e2d08734992319643334c8f805e00ac23a4c8d8a7e07b2645c0f901b93226013802b027d0bce316862b05e62eda643c029028932161fc84229907040413e4c818556183a63fc02507e131f611a826298f70a2c0884c7983c2150263bc0f701ad31d60b88c738aaa1362638c02508e931be2bd854098db0a2c1634c6b83860a4a634c2350b79319e2a585c90c113196022806c9777070c5dd4c638786318619583b698bf17a42b886308d831b043694c5d8e86182a62dc2eb06592fe63058bf9050931662b885e9069e0d742744c578ae217a427784e918ab06942874c5385360a4a628c1a502fd0ab6156860a989f0bf435a8022989b15442e886169897170c26247278db21c9a624c04300cd311e3268728988b041423a4c438b8613d42fc4c418362143261fc04300d91c8614d82948a9b15343904c3d81a230ee337864a9873)) (q (ReplayFast.packedGroup 6 0xef2733c5b10c71398e4ef8a35023e252a1c4c38107121502417c82f0c7d39761fa8e64947b28f44a6811b14e5396651f8a771c87046c4a74d47996a024a417c6db0ab20acc0e186051cba08d45dd85d5052e389c6d5816102e2171472c8e43015202dc13185dd04d620bc2a28d469c871b6c2ac810f1c8600f410781ec9cb3070c11a82971b5605b42018e6319ee3962732c36308f9398e0128cb519ea07b272ec2b31c8e09e472e8af09cc30acc0e18559052e16ac30f4e5f9b86016272ec2a7100936ae6d5803d03dd396e17685409cb309f41314e578aae2fc26a7c5cf0a8a13ec1fa82fb06c613146a7847c9bef37dc14b4e558aca161a729cd7d0c7d2f7e0098bde9ca3008c34c83d69c9f00a4016813c9c9b178c22a85fa9c9729ac4ef811914692c4651f8a770232279a581c9e7147e047c4a743298652006a049c0930279283e5888a0f08662c0a025c04b007a0e4257fcb0f13ce102457f4e49856635f2723c26f10092ff65dc8bfd08a139166b5850d09a534fe3888b8f89aa2e3c26c4ca78aaa075426a84d906ae1c7a3a5c4fb0b86151469f8d7b04421d2c65381e89c8718042ac85410096043a720c3510a1d352e2d18d4a9c7f088c69f45c989f637fa263c54b0b92131a6ffc5651bfd38f62ad839287cb05a40af43e387ca0f8a71dc1c303d138e671981c899bb33746bd4e378362143a69fc5610a8a35ec27d8d3e99431cd428e8ca09c6b0d441964e33802200540874d539aa6161a717c011038236aa62ecc5d0c4933ce1a68cf280130cec0044db5832a36d2627c337189d36a66d487849c2b0d1470a4dff8a8e37fa180c33b0601325e0538c969a3306c468c4d2386ba348a265c34d0995339e28c8ce69c4b15c47174e2181ce389201bc077006d014603d80509a0b039c6824d9d8316367269cc1951a71310e2f08c4282ab12dc0aa4e1d86a23872264c35b099133f60d58cfc9b9f040c6e74cf9835633e2665c18b1995350e2a28d428de715a43794cc38566330a676c07119d9336e03b8cda92eb020c4ba4bff81c22ffa601c1a1180502160428e209ae30d2c6b84d298bd234a263ac5d918e938c62ab814298b70d2c62d4bc582ae2f125e0c34b178138be2f48c5097270a741118b9298270aa41118c130c8d339611c8e0a9963190c6584c0f8b8e303a604cd1d070207aa5c9c2bb18122e4a650cb970505145e15a8ca08a23144428b8ce49c5b0d7423a4113835a044a715c3450106192a714c35908e1389e2ab861e882b105420e85bc9c4b10c4711c0a301a1388601d8ce90af6019a004c4310011387e073865880c300140304e1d89ca0cba70dc39f00c5386629683bc9c2f06b465a827c9c2b12441cf83d69c2702246244e1198ae141a707c5270a6e07a2024c04b00921502706c04b06e537860488de09c1708dc00d4e09835e143a703c09707d533ee0ab8cfa98d318146344e05855209bc60c8c471885380e11b823917c938065ea85889bff088c2c34dfd869a0cba6fdc7b5090e1ea2683c0fb027933ae66b80a31a0d087e0148cea8433087c29b8218840715941014df98aee15e42b887ec9afb15446be4df78a5e187a6fac55b07150e361c683910aa635c2189c4bd09720c4a6f9c087187137c61878dd905da0eda6f7c6671b5d33fe1968dc7066102de05b8cfe9bdb141c5c8c553172137561cd8dd49bd700ac013813c9bd305240bb4de79a1601626e0c33f17dd00de01b8dc09bcb0d341d7832c9bc70c8c34b80229bc30e1402c4d8586b6155428741f1820a36120f3c1e70a5e07c26d1c3bf0641341e5cc80ce860310241748d071b460c026efc3210d2e19e40684ddd86a20cc26edc08d00b13766175834b061d375e2f58db89bab0ce418e4035806a01c402f4dd38076021402c4dd18aee18da6e7c359094211ca6e6c03d173d031e5de80c69b970ce41cd83d69b930bb41884c4f85d2313a6e3c57309d5371605b8114975709645d54dc3807e01042a04dc1873a017a6dfc3f908a136f6046803087570eac1d885409b770d6424f83f08d7f0cdc174831d05fa1a5435f4db98aee18e26c7c3b906d20edc68f857b1b1d2e4e14e82bb172536de2e0860a9a1b0ad468643b587660ed42a04cf986ae33e26dac1490d0a058a6d9c68d02f105960c5814902c936c61a08bee9b5f00dc02e46ef8dde246c08e891e9b5b17542e881729b5707a40f7808f00b1337e0218bda91d701cc66f48a591d604744524da9857a1dca467c07310ed2326070809d019d226e44d88cf119136761248cca9b2f02146c7c03b00cd338625c84bf19c1230e07a80a7018d051e07d81469137065c0c888c290ff0524340487b90fe049c08e887a90ff21fc08c889a8db715642d386db0c3d219e03c808110cd362e204884e9b0f0224106822c920b096c4824d75835a09f26a8cd510b0d300633a80d08e0300b438048a78b06236a36dc2b504f21b6a380c02f04fd1b6e38085a70ab21b6c45384a30c2d241e07b813c914f238448184bb0972141c44fc5f51215221607d80ca90e3039c217885581a22146600845e8d8310b436046db8db623823a2c0a901911b6e45c86db10a2364236dc8b9056a365c38086db0e8a241c2fa81d91b06227c05d849f01fe2ec46c7858311391d1608d885110d11b6e15a85a70ab21d1436d80cb0192009400780a900b2) (ReplayFast.packedGroup 6 0x88c2b284f10a0217d42f88589081a027c05e85e909e215c427581750aca34a40bc82b900ee06e432b8151896a002c33e85a0817b20fc64a8806807320142e583f50a8e182439a873d0e1a1b5439d86c7091e02842fd83750dca393410080bd0bf217fc2ca845b08ba00e460b84790a362f5c2c28225044e394201cc8050b960fd42a386090e761aec1ba87410ca21cf436a87070e6a11dc40d8d29057205442b18bd70b0a194c1128227007238ac01181bd0d6a002c0a584c705560bfc16f8119081d05462a3823302a2162a119c48f044a089c747864a817b172c2a386090e761b1c72683f50e6a1cf438686d50bf61b9405e8c17040902f627885cb0a8e182439d86c71c9a0fd439a873d0e1a1b542fd86bb0e8219443668477040a206c2b885e91a5213a415c83190e42158c2818501044e160c1d28daf0cce196422e80bd0819081610283691029080640285cb0a8e182439d86c71c9a0fd439a873d0e1a1b5424780a10bf61d0432886e50d761a4c2e48dff0446159427885010b1208041ba83f50b96123c60b847906ce0aac172808102320f5c20786d30d6e0bfa100c151073e206c0bcc5710bd234a427582b9195d05461ba848f0d9e020415582e481430dd42e585470c121cd4372873b0d761cf436a83f508fa11ec291835f0a36147c1b3836502f202842f185f10be62f5c2c2840b044e0cfc36740a187ea0dd42e585470c121cd4372847d0a46146c28f836706ca028423d86c106be1cec36386b10d761cf436a81510e062f5c2c282e30bed05461ba83f509f614042fa82050816103417f86b30c2219bc18f88c9086d028613785cb0a8e182439d86bb0e7a1b5434987350b9237fc11185010bea17c42c4840b081a168417f80a10d2a1ae411986d102a20f5c03b820082f3172c1ba86c10a8e182439d86c70e7a1b547268179040a2f5c2c285ff05c7089c22d86ce840b13c427d820482f3172c2a386090e761b1c72686c10d761cf436a86930e6a17246ff82230a02140c2c4848d02f21bc42d086b70bde0bfc20541798d9e123403b86f104021a240a88178845f20142e585470c121cd439d86c70e7a1b5438683f507a2041c73685fb0cbe041c1fa8beb045e1d3c08381c30b96151c30487410ca21cec35d873d0daa37fc11185ef05c60464206422f820e172c2a386090e82194439d86c70e6a0fd42fc84fb045e2fac3a7422f9cda070c11187e5057234a414c82950b5608bc2d0882d04f2329c46847e584461c8615582dc85c70b8c17282b90e4117ee259855f09ee178427087dd1bfe16840a8826f04e602940bb868b04650f460da855b06ea20142e585470c121cd4372873b0d761cf436a83f5091e11f423d835f0a36147c1b383650bf61b041e88dff044617d42c4840b07860bd41c543d19bf21f941e88bb68d83151c304873b0d8e1cf436a870d09ee178426f8bd70b0a17dc11386c08bf7156c1ba85cb0a8e18243a086510e761b1c35d873d0daa1cd472687dd0bf6177464e87e50b9237fc28085ef08160bfc74786b28fcb37e45db84bb0fb517ee3ee8e4d03860dd42fd85f90b42116c27884fb045e081411185890fca020436747e585c60b9415c8c528fbb13dc2f085f88d9f0f5c24686910d9d08166fc8603040a1f7468e84bb097220fa3eec7df0fc232943f242059bf208145e983d18b5a3272102cdf917a62f2425d87f2836b201410281b50ee609e408385cb0a8e18243a0865117d61d3c11182ab07a2197e137876087a32b1c57882e503b2390a0dac1070b96151c304873d0e0e06d4736881308063a2c30188190faa12e473d8c750aaa15e40df8e5a840b172c2a386090e6a1b9472e8205080609e43fd826f017e3a12102c5cb0a8e182439a86e51cba204c15786ff0fba041c73687d5036b041c73682410b96151c30487350e761aec39e86d50d260fd42e48dff0446159427884f70b12325441f88370ae217a427583d1078a05d441d8d29194a0ae441e81ff040a178c22a8521007206d402f85a1081a199c050865e8fbb172c2a386090e6a1b9439e86d507ea100c72e847d0a46146c42287dd0b9237fc7418836908b1cf430181c317760ae4315862d1cfe1f5c36a86930b9237fc11181ff09e213dc0ba84eb10893a5e1a38c909d2b2ef40644c0d802e00646064e9385a229aa143c2bb036e0a1a748c409153132ee1378cba9d1f1a4424647038b8a1c0a746c47d0a460a1a726c5c51c9932ee1188cba9d170bec6a14c0f853a303a540c2d505b62a02744c57b076d1c0e2f187029d0f02dc08a4e6f805a3656015850e905f0f142c2481d95e236544f6421983460862402ce6f080620744178e4704f2201405f810b1d0b28fc3a289e6905f39bc686863e903b39bc417881c9c8313ac72084ee9d0713c464a43e5846e0f92740c5710bd213aa734c5771cd1101e2e2840687cb07041f241ef8a5a14fc0f74e6986d239a2604c1bf1cfe156c0df84b918ea05c46044e7f8972155463a8e5b1cf539f66948506822f004c08b4e7b98ea32541ab830e908f15242a288469cf30f6c1b483909cef1e3c15d875e822f005c08b4e7593da25440928a7e905f39bc4174e73825629fa176c2ed06e539c6111875e8ee30a9c3b84e6f8c761e0a513c121144d39b60e18235055e0a5a5ddc2af177511fe1b2847e9cd713dc2c34e6987b6))) (q (q (ReplayFast.packedGroup 6 0x131c120887f01062f5a2e7c81d17ea1dd42a6c5cf0a992fd627d881c9727311c6db4b89801a18c2382c81d0baa16fc38287828e4f13d439347058a9613ec63385610bbe1cf439d87350daa1b1c28485870bf20b3c6bd45cf8e0a173a417c4fb105d2bf662a84ee89ff13fc0ca84c6957317543c1498f959e263c0fc8ab89223044467a81c303d905e60db817891a316a42d184509193141c5c346278ac2189a42ac5790baa168c41b863082eb05d42c24847864e3142422c00d18bd0d461a881ab0a1d20fe2b98d5e907b33ec0b68e40907714dc31c4837801a191240ec5d90efd1b662f0854709ee3582050c54701421b6430443e38bae0c341ca8d6b07c51936326860e8d13062c43f46738ce61a246904819811208b240bc2b30fbd205607d8bb090270b4c57e480f801e0094062480b838e31ba403c3f7090e1cc22fdc4b90bf520160928e7290070afc71f480180ee38523fdc0771c3518d62f586348b9f172c61942ff8c020bfa2a6c5cf0a991f962a388468fc3128c6b242f38c0a0bca3efc55902850fa61ac83e886cf17a41b347db86aa11c23e1c631175e18d23a1c02918e11c8e2b183c90b091c862af85848aa3180c2f585bd08a2035e5dc80f90166035a0dcc5510ba211642e286bb0d8e06e237ec4f70f8506e60dc872a8d6f17b435b46f9838205fa378c2eb06211b9e2eb8d768dc70f242c446d781ce21521e5c3cb07451b46211842708d20c42347c6010d1d1b3e1aa84268d970bd421345178ab2145a24cc45709311b061fc84610c451ae622c877c8d6f0cac22846b58bda15d427543058aa60db4182801a8d67070c6ac46a58bda1132182c30507151a462888c5c8d1f15ec17f468b89ee1ee2341c0111c490ca619484ee8cfb12c46498c6686c306dc1b0465d89f61b8c6a144df89ee137a2f2c5610bc9192602481148bf712ec28389108adf00f46ed43618ade0d84329417986ca05e22f9c53703d917c62848b970e4517be24487ac8b932fd460b45a18bd616f2129c2530b79166619585ed0ae631422c5ce67053115f60d68c828a3b158428e456d84de3322290c2ab0c19101e15e85df04de08c414e8521080e1a943a487228a431484673451f8ada0afc155851d8e86189228dc7bd09161e8228cc35508e913a6226844b07fe0cba26bcaa116360b6c57544b784462f5a25ac0291a2111ee5508a01024a258a21bc2ab055e2cc2207c26f182510360e18298881718ac316837b80923a1a1b1c12b125102fe006840b017e11642018363027209e41bd826f0ff50dee5878a77183e040c014847486c70fd422c85c5079e0d8c2a48139093a1bf437d86f90d961aec373837b081a047c72e40bf881e09e4119840302163a1405f8800881f100c322840f101620d41378436881f103c3224479856631aa21bc0bf054e0acc40e440f902e156411982790566070c30f840f0b5632cc6a7440f9afa2bc4153880e881700341e8cd0d0c890e96716835d1b290d9e2b884e885ff156436d8c9e85ef088c72a42e384460b8a135c4590b8a3a2c27d826b0e0e165c39785f685cb09bc5c942e38aca162213ac5eb089109ae2e282fb0dae3a2a119c26f100108be3808c44840b12cc2b483650a4906e60dc840a8403029456341bd823e24ea0dcc4f105ea134a006c8050c0e003431f41b581d610320bcc56f0a4905d61cd84de82ab335c0778e96801b201400681750b96151c150860b0e7a1b5439d86c702aa0aec15c85cb0542151c305873b0d8e1a7c35d8d290fb615e465d86391006168c2d885eb10520fcc22a8e4d0e06103413584fb017609940b8882c82ab157c0aa4175900a00342e582a10a8e182c39a8167972e1b941fa810b1d19055627b87dd059e161a0a9c53f03d505460bb81098d1619d205ec55f1cd502967498ad88143157c27b85e109c1027e2aa84d680730b3c16d8a86801b06d4402822f0072123c05080bd04ea09cc13785cb07ea151c30487350e7a1c3436a873b0d8e17ec1ba87410ca21b94301881b0ae234a415c80a5013e161c2c5851b17120544006409f8b960fd42a386090e6a1cf438686d50e761b1c2fd827504e609bc35d83750e82194435884fb0a0217d42f8840b081a027c084881b0ae217a427884e90632140427d83750a8e054c2c485190ac616841028437019e19dc338867d0d2a002c17f4153903634a415c815181020aac17041098046195c35a815105fd029625d827504e609bc2e583f50a8e182439a873d0e1a1b5439d86c70bf60dd437286bb044e05d4381800d182e11e41af851b1a3a16143f08c630fbd00362e585470c121cec363870307ea1aec39e86d5014a116c2fb840b081a166419f82f905ee161428e8563001a1bc4246400d813e1a0c344816702f604240aa800c814b11dc2e585470c121cec363870307ea1aec39e87070e6a192c01186590cae195434886b50d0a05e42f98e8f0ac606e405284b5096e0bfc207809f02121922052c5a10ca602940a9868e837312c426385a1029a058a0bcc4770b96151c304873b0d8e1c0c35d873d0e0e1cd41fa85f708161654084848d0ac6194c32e800b0296131c17f41758b960fd42a384fb0a0217d42be864b0046102c35a82ff096a00140058367037a194a05ec27504e609bc2e583f50a8e182439a873d0e1a1b5439d86c70bf61aec34985c91bfe) (ReplayFast.packedGroup 6 0x3c624d8868814f240c01b88fb11de12e425e8529093614e41c88311066a0c5420180a71b3203c436f845f0dc220040408bef033a065c4708905118d200647784b9097a14a429c839106220d5c48546df91de12e425e8529093614e41c88311069623d42168908893723bc36f849b0ca600dc47d8883024e23a40ec863c8dbf360c36f82790dbe00dc12c88a1023a23a236fc49b1b3d1a661a283d70dbe117a24dc03711de0d5c097849b036206bc6c6466b8862196a13dc081119d00de47788b904f600da2edc4a50c8909ee13d85da8bab12e425f8c8902e500de01b887889eb028c36b43bb8b6e169c21143098a6214e41de413f920610c444940a78b6e12e425e85a7062a0c441aa842280b70234683404d811a040c09e403791722154477803700b614e425c8529097612f409f8bc104f60c2419a835306aa175402683910136029c18a8403190e123c44689030dae224a184c539097214a425e83110722025418484a1183d0c262db83130b4e108c2948539097212f41888897072109ee25c84bd005a00ac0128103062609ec188413f8a7214c402d83c10a7216b425c8529097612f41a5870b009a0c441c883db07ba04fc08180d4806f016c47785310a7212ec3298037077a2f0201bc855006d09ee2db85a70612108c07d8030806f14e447786530a62016c1dd88310b5a16dc48488a90c161124450803706ea23d447784b9097a0c441ab8903097212ec2168849109613d44854037806e23c4479889504f6200201bc8fb006e19ac34c8801120522a647789090ca6023425c84bd11520d541888375114223d447d8077006e19ac34c8dcb091e307a454c5a70b6e12e425e8423062a0dd448188a111ea23ec400827b006d225603b8cd69063194c25d8397178220c2329c4b9097a0d4c329485580b623bc29885390976215445c8895007a37841de8bc1106216b444a88a70b6e12ec47785310a72016c01e8de1077a2f0422888a91163242447a8433112522a6298853900b60ef43cf489591de14e42db84b90a5212f42d385d506260c442118391112312846a04831906223f41ce88f6911b2254448842d085e2232448c8f308662242453c0af1b01215648488ef1172215444bc7391113129448648558a72016c29884bb077a2f04418860b0b6e16b425d8bc1089202a425c8529097e12f448188f5085a212c5ed804b062200bc1ab890b09ba060c4664831873e0e84478482f81fe0d64239482b814e2f6a39cc0fb0e71131625d84bd09891bb60d0820b0dd9209e0cd8d14904b02345d3481d8b72169c0ea826319c11cfe0c781768e4f161c5ea845c8e2f04e43de4705810e341a36cc4bf097a010c054801a8d770a2c15b46979112225c26e888c8d2322cc45584dd117d1a0612c82788c9f193c46c467d835e126a33dcb930bf1198e2f08e048ca70e14188460b8832182a151c8b11151092e11882a30495193e43e840911a518f6453890a8c170d5418945f791ba22fa2edc087027917662518c1e8bab14e42db84b90a5212f42d3835306aa0e4421183148b9f02bc66f459d8e86166e1ac83ee88530d64214451f8b82147a2cbcaa116e212545c1459595422dec24b8b708b23149c70c458f86ae37c2237c3f908dd157655081250236280467b8a568a9f2db44d5839d16bd15364d283a116b5152e2e086d88a272dd45b2839d135d14462bb83690781142e6b6847489ff0d3c1ac83b689d715540b58e2e89c316c45fe431f8ab62fc2030c5590c3d008e01186590d2e199c030831e898f1cd43728e6488ff0fdc23f44c5869a0cc225bc4bb0bda0cac2b986b70b7a13bc0598d788963166c2c785950b3a144a24dc4bb0972142a22ec5470c15101627784eb05de38d21ecc12d19f605fc0d1826087ab04b413382630352320a17cc307084d0ab6064874519810a962a782ac82cf167c2cb859105420af428886911942182a0a6c2a502cd04b655c881d025a15940a6412d85f204b438288550e9d0d860a48cf119950be62ed8778836b317c464414b89620d8438b814a82c7178c18d85690e4d053627d85bf096d04b609685db0e0a209a0a5c563105d04b638285d50f8e2074633814d0b2e13842e7881d0a962fd42df873d0e0e131417c873b0d8e1c0c35d87050bb217542d1812d0aba158c0da88310c7a1df435c85ff09fe058c3e2814b0656329427781a50a1e0f641ae8b6b16ba0f546f141638ac61c14412414b8e0a20aa096c73d0daa2fd440e854b025a161c2c280830e0e131c0c9814d0b2e16fc26282f90e761b1c39a86bb096209040da86570d0a052c1b286528297064c0a58162825b05342cb8bf50e761b1c39f867b0c9e1aec39e86d50e0e1cd440e82410b7e06d42a585870b0a020c2638193098a0be42a686590da60f5c22c812d0bfd06d622e81b50bfd04b62a585870b0a020c2638193098a0be42a684b10cb2195c33186d30d0a0b541eb82db02c62eb424d814b00a2194c23b812c829b20742a58bf50b7e1cf438384c505f2131c39d86c70daa09042fb85f9080a13fc33e814d18262f5c2fb845d0b0a020c3404c1397ea16fc270873b0d8e17dc35c85cf0e0620c63828563104a20ac64c883089c3157c2df881d0e761b1c5fa873d0e0e152c2f084c50bee117417c86d50b0a17845fa873d0e1a138439d86c70b7e20743838c4309fe)) (q (ReplayFast.packedGroup 6 0x3c66e18de68007388419d8c3a80030634339866700ba000400180f08433044c10c4285834e0982101c59f050907fe2938630836f206c24781110282042c09c8a2a82ab0aec15084b1036e151c2b282230c1e1cf439a87410d261b542928b970ca2080c0ff82e305ee0a1c17082dd00ee0e640c881548dbb2a4408e8b268db30d4c1f546d78c1e2f2c40346cb81ce03b44db46c58c0a0442335c0e70cd51aa64a58ae306ee2b7a2dbc5b70d9600da2d0c6030b411a9e10f8dba830315e42b881808c3336b430c469981ca033a2e1c0e708620e7434c40bf8c4202fa01dc0ff007513862dd84e082c7170c0b145cb8c422e222e4c5cb0b911736302880a8497173412544058a6a10121b0c18b06c11a5e31088448143170405045d5811617520a8c33702a11a460c58de88cff04b463e467d825a31a2130c12d04c1099e096826684c704b4131467b825a33f20c9c19310fd19762f6883e8797158c1e540a58b86197201cc0390149194e2ef8cdc8013039c004464f825a3552002c0e1013a10cc0028c008c9b0ddc546408587b630dc1dc80851a3d18f60f081cf076911461968be508a1099609682648c23022c1f7405f872e120c28d401f81fe007c01d40058cd21b0c02f80050639182e03e865689e7052427981648bb701c432545d5875e01a228cc41901fe14622e7c05903ba370a2bec029004e14322b5c33f068e2d1228ac3fd021d12661e78bf709021b9437b849889cb27bc0928952898b131454582cf14f5131616d88128987039c0728b0e8943039c068449b879e0f1441c447d8d4e1aa42b587410a2a11f20acc55903ce07b40ac817288a30cb467f833109c60ef2224c64d0e310e462ac8616829715140a5438f84de29da00ec01d132a265c1cd8992869710245a942498b820924123867a864329641248a70862b16ec21342a38b4616bc21341bd939606f4515427b951a3a444e5421d923e271c08d89bc828f178427b872a828b311c2ff413f9c3a08242728019030103d61a586f0818f082c0d08818814f2f1c10e817e809f1c7462f83328077331c09680c68043180430282b6803f104c20d85bc803b00745a5839d168500761d0839f1681001e00e801f111200740378c1f003e00dc17a85b70b4e107c6d084c5120623d409f8007062a242c35c884e800f00740038021003e14a429d81e90b72169c39c82630ba9001e00f8da1098a00dc17a85a70b6e107c00e800703b2236c48188f500ea04fc43c8dd306ea00ec2048739110500ee01b884d0d7e120c4844021803a007c444806f1739007e003803705ea14e4294838b1ba623ec03b8878803b00ec45c400790d201ec05380f5028a3684262800711aa222c03d88d9086200ec456806f028e01ec038887500de00dc17a887d0c9e047c02788990d7e0e5c61c400784f6029c4348071007601bc00386ed173a21ca003c27b028a0c5407a8da1098a00ec00e8021003e00dc151857d116e22ac34888b305d210c41908ddf0d8a001c6d942a3828a0c5407a8da1098a12ec34b888d105109ee0a2831501ea00ec13d88af116e17d445f427b8db60c542ed88e4828b03d4053886900f601f401d806f006e0bd42db85b90b4e22d446b88f9173a237c0a280fb084a220440e82650812231412387fe81eb21a403e80f5120201f401d88b500f61f8446b40f580de029c60f886900f601c401d8873115a0e4401d83150dda1a4445f88b3110e0d64037803705ea16b42db84b9097622f4228843310a60a8c08981a7103a03fc21440a790d200ec05380f5094222e207ac07d007622d42518900814f16b42db844d10d203d4053838f120609ec449438f806e0bd429c8529072509ee247807b00e200ec00e8021006e12e425d888910e622b445983150dda0ba421886910642210c429861105f61b7422f40a781ea123c434807100fa00dc17a85310a7214a41c7888f10ee23e447e83b7004201bc0538c39113903d6247886900e201f4010803705ea14e42db8529097612f42d384c51bba0e3c447887711f223fc47e842f014e227436c84251b162202053c42f006e12e405186d70f5e0bec3ca403b804200dc03c8073014e00ec4338859062a1bb443788630722219417484dd01ea217413d885f0146112419083bf1b4911261c88865086621b213dc0370722219417486d910b621b42198da317fd03d603c803b00e621642e7803b00f2029c03988590dda218c433831510de0e4443284dd006e16b42db84b9097609ec07a8d6f089210a40d3849a84f701e401d827a89372184261882c84f7217c08c885a8077029c040849b04f6076437688e7119600ec30581d7118a360c6ce88808c17020424d80a703b2239c08e889c8077020424d80a704f600ec5ed809b03b219fc305888f114e20ac43d460b803a34b224dc07310f2126c1c8c3af0721126e0538315014e1bb424d88cd1216137447a449b814e075c01b82f511c612e425d882c872312ec25e8dfc862b0d6c33e415185d20c72078c151019d029e03f88da806f00dc47780a70c1603c43298d9081e303c46cd863d11f50c4e19e8bee81e323bc053860b006e36440ec8883006e049c47440a78b6e169c47780a706a60c4c211803701e2046c0948903114223a45d588e1113e00dc2db85a711de029c1a983130846046c450812911d22eac097867d1b19) (q (ReplayFast.packedGroup 6 0x325444686cf16de2ba416d886502322902447ce4b183a20b242eca93153e21162c18e4a906b08e40a9828f0c5a126c15b8bc917a6127c229876684730a3c316849b08d2180c0ea81db0396150411c885d0e4d08e664a8265047208dc18a836d1b911c9e147862b0936127c3018453056e0a2468183950dce1d9a147c11708d234a4199828f1c22222c38f85d70aaa31cc39381eb060e0adc0e28ce504c90a3e14781d50946127c3f8428f822e0a3c39382b704ca16c431c852718151c9e0e1858b0a4e07aa147c835082e34a408b829b0442329c1478e6d04ca16c431c85790d9e1c9c59e428f9a5220d420b8ca70396045c24f8453056e162c68f8766822f128c234849f051e07842aa81db0ab6211435d828b04ca045c1888314908b34a417cc5070fe10a3e24d846905f20c54151887f1a522114445828e90ff180c35d862d0516099412980491b89211617c88358dce127c18a84a308a634a43f881d504ca0e543b3c6cf0ece2dba17cc49b08d2180c2088c5b106a33e470882f9051e1aec31681b100923392147cd290e3e07ac1478110906b105c208849b0c0620d4316862b10e60dea41acc5b06ce105c251849f0fe2329c3fbc7f50d9e2cf41688b188feb1b3c54f47f18f161f5c3ecc87d15091f5e169820089bb383417684dc85f3175c17c47d18bae0be400d47cf8bae34ba10dc57904351f3611187c88f971f5c1e787d882a714b40a944dd87f6109a190c41110fe0c42011cb2116562adc5778b29164a27ac4c681f701d60cf426e83a100ea008a0a2c83f04460c840a287ca8e43211454b872114e62a3c4bb888f106a298c075833d09ba008a190c7ef0fea1fc40b187f684870c844e089c50486271a3e5c7cf0f961f440b187cc848f091c4e4488f952a25dc1d08a8e90af13dc27d8856848f29cc1238a5c911b21f4549488b86ba2fb2444c87d10e922063b38880909b175c0b5844f084d020e42680828ad714042b58b59066e2d32070c0e1136203944e247978f261e5a443c2d305b62bea044c0890de208a4033806b0026011c441c3311aad220643386cf0666268c5b98b590742198a42fc2db10bd213603f884c81072134041807b127121a65b7849517011efe1dc834f10cd0f4e1e986cf152d010e02183bc8f171d6c56c47278dbe1c9a3adcb3d0b062cd2367c4fb09ee1efa166cb2b059a2cda2b5c3390ad5126e2d385b6862b16ac18a414b8f2e1e2c3ad87a102961eda1e9c49b0d9e1e4c434879702961e821e6c3d3079a1e5a43fc4bd181921f65358583153d21ee013857d0a1e17a42b884ef0bae0bc243cc2230eaa0f143a9487785e231cc70848639ce205143a642d990c62bbc16c8ac48ecf198c1e2876690eb29a453982d514f9219e2bb83bd07720dbc198479b87422c023b3c79b0f32058c3ca46638f4e1e943b386630f45211643389c8906b20d442240ef8f5a178c05287b681d303a4077403785ea00dc0ef81e503a613546e4854090e7180c3158871851216f2437c6291a0520d6041883490db06bc01848698f320f3c3db48679386160c4e6486593b6160c4f4486385ae0b6c566486195020b5c569485f93ca04944a6485d86ce216e177832c8bb7176c3328cec832f065c52c4859832a06745304855834200c2429ccb9125d0c861908245048e296a427c84f13d2065c4e8484f832a06744eb40e181d603a40708a068e7f052439f484d909a01e40408948909b24c403e8a6890972f945cd4071909621340384793879e0f243c9484d80fa01dc48a4071927201c44bb484b80f2020403989168fdb113c21380b90fd9212656482d115b503be07780e313651afe21986be908b336c4ba897c9087276c4ee82d1138520fe53689e1023228da41cc35d08e51c9e73b85470b821c9a0d8c12d03622e8428647e984422b5416c82d514f50d5e2d8835719ca0bac1838afc8fcf180c2b8804900351b3e3f386cf0fd105a60b4844e906b01d44bb4833814621c2418c60301b618ac059482d8b0627e2178cc5b065a0bc4213482b9922335c01a891a833702441f8418d905620b40cd818d156520b64158aa903222b22415c18f033a06645554829841232d2191c4311a0a0efc19146ef841606840bf44e1847a1382154c21d02521bba0a2c5c1055209bc0a28db6903b0484091891c843b24d410e481b82161dca000c1f9000100161d080049033245449e8937123a24944948933074203ac675476d82721db2409cb7112c60ddc5aa480b8a260e7c1cd899e90030b6416d8aee8fdb0c0c00d47eb80ae00c23dec36d17a51e461598bd88e8f12e42aa854084a704b412946b9815232f227ac3450d7213d239cc5ab0b76107a1dac1cb03b60ed2395ca8713e20464523423f802208fa390c97714c607e453447198a52185a37bc10b0f211bc604480308d47042c3c545ef8d4617bc3de46ed92be294c08f89fc847f003c11f46e1834a00c2313c7470c4d1b7e2b285630abe1fb2149c29307c308f408743df87c20f7c01846cf878a1faa24dc49b106a0f2441946a3890a12043da46938426309c2a04673825a08d41588df6850708c414e82828c4b00b463f41b1835606c4132460f8a920f3c390459f8d9e108a258c2bd0c4a1a8c65b4399837e1be20d4c1ad0352079a130c261046e05fa17bc30f0622175c21142dd870a0c3a143c09103a2) (ReplayFast.packedGroup 6 0x33d46e984eb049e009c666857d016e18ac053825f006e008c093882d1085008e0c68acf0b06008a039c46b000e128c10d8073001611a424d81e300ae08dc6878381054600c40cf84050a0e0dce367825f953e2cbc09389fe846f2f4c08841e3800e086c039800b08d2180c67a8e33004e078c11b846909461b3c12f41e3807a126c0e881e302e6150409684dc84bf0dcc666825e86e7009c2878cd3153e0a4e4308b1884cf299c2c18a7c80e700f429b862d05260442005c21b094611a424f846b091e126c00384030c06023c0eb81cd03ba21b467a828f06ea2e440a5837319560e2418a826719d200c45f9818901c215ac3678a9f0016020403989a28017196432b865516de1b4c342869507ae007417e8c4f00162a9c4fb8d3916110dce0478cf5007a127c30185350c5237d420b8333816e043a183c52d19190bfe29385f2849f113c3e8423798ae2f7c196421b800e128c0f8c1f11cea04a4093892083e3272c402893a83d72cbc094896081d32a7c52a811913fd038607480e0839f11244e6893f023e28ba0dbccf9109906c62aa839903d5052e1a7833281df073c63c40839a060e52003c0070ba618ec04181df01de106407f8c7308e631640a540ef8106077c0ec80070c76087c2ac86db102e174c30180ef0c5a370c02c8b91029631641788c56829718ec10f859b183e114c0a5416381f220c2077c63b043e166c60f8d290222348c5e886cf107e07c43ad4083800e343436d85d30c0603bc3158083018703fc5e1408381de18b406180070c76087c2cd8c1f0ab234342e9845302c6020c0d88237037e0bfc0f58279184a058410d86bd18b20a3c17884f1036e1db440b8e4b0b8e0b6c2ff87290d3a303c3b94237800e03bc40b82c2836f272c40c811f1455058e077862b0c5a001c31d821f0b36307c2ac86db0ba6180c22981d50396061c2a08209045210145c7814b9a461fd436788690f5a1e843dc81630f6d03be003863b043e166c60f8d0d0db6205c2e986031a52348c077841901fe03145de86e7072a18a461482ff0d9e052c43483d281df001c31d8d291a46030c10f859b183e205c077878b046e13dc0db87b8846f20fc0f8c2d3153d06c607c84731ae6167a077c0070c7634a4691821f0b36307c2e98453194e061c2bc863905461b3c17a8a9f10d203ba0c3ccb5096a11ca08bc5590db6205c2e986030815030e061800681b313dc3c040c3902e0442003c0070c8900de0c6887d0e41001e229846b093e11a425180370836104c20c800703b207940ef8c730186096412a8ba10a0e036436785f681b32e8430185bd0c561b3c0a28507151229b41678a78818703145d882b7002e02ac674840d065a2e844398e110a720e2c4404007806e1064209841b0946127c06c825904aa097463a8007018614a429d81ea81872e8428386030b7a18ac08b80c2828b141c08bc6cf01b7221c42440c38a0e1f62003c03701b2045c20d841304aa2e8420c8c750a0e127c23483330ad609740618259094611ac0a284bf0a6216b431c80db1806226c45c80070262192c44988a1116219bc71141459742141c30185bd0c561fda08bc2af02210366209841b094611ac0628bb1056e02ac2068d8910e500de234811703be051413c812d049e00dc43b8411036100de12782af025a074c0f281d9093611a4301828f01b221bc01b40d9992a11a409684a3093e11ac2138ce907fa061c06c8e4b0d9e2dbc0f8887900aa015c3f686a107c907c610d81b3999a1a820c3c03d1b89051608b81df03ca076424d84a308d2180c0a28187025a099417888771c222e441838ce51b8600f42bc862d0d06392c169872a830f051408b81df03a607940ec849b08d2180c15b81870bd215c469485410512101468181a510ee175c28741878936128c234849f0a0e15f428685d7172235ac69f8cf51ba6104410d88730d06392c43c81f0828b045c0ef81d303ca076424d84a308d2127c2358603051e05140968c9504ca08dc18a8d01006e15e431686cf030e20fc0d9875b0062015c43c82d315090516234811703ca074c14781df03b2126c24f846b0c06114c0a2841709aa00dc31485791a062f3c0d987eb0ecd00de0e98389006d0a3e3018e8106ce216c2734145822e0a8c15b8c9d0dce07940ec84a3093e114c1478e4b0d9e2dbc2c08144851f0a8c18a849b0946127c43f87f083e30b6c1698af4822f126c2348603022e0a3c0f88d191c6e093c2f48d0318e90a3e08b828f04f20abc251849f06e604444478449983a27fa1b9c11110b90a3e08b846b1ae907862248588827f17f42c685fe822f126c2348603051e18b431581e1027e08e408b812d05e2315c0b8855518ea09940f581c506ad045e08b828f0c5a18ac0f0813f0936127c30182b705820a2468183950946127c1b9472785b628f2341c4a3093e2a4c43c8a6a8473141c44585d70aaa31cc0a981eb060e340c5db81c5035f339415b413f893611a4235860310da07540ed81cb1c1206bc38f887b045615042eb8b9118e604fc34182ec83c30a3c08b84a308d2127c11c81e106ce0bc462d812d072a0adc160837386e6392c43c885e86e7128c24f8a9310f2392a0f0c239051e18ac316849b094611a424f846b0c0620d40e781e10a821c9c129816d07f610441ca8373008e02640184835893e128c11c8117106a))))) (q (q (q (ReplayFast.packedGroup 6 0xadc0ae8d4d1a120c54132415d8e8e31d40e283571a05050e2bb84f11b720abc64e828b17921f942298e4b0446218a09fc3710766315c28286f1036e054a08bc71f04710386005800700e2126c31d846908d604c4301811706ce0c9c6e383b50c7a038415b812d192a1b442dd81b304c9038624f80e0822f002c0038db90c7611a424f81310c06045c6ab870b062a1b9c615812d0d761b3c0e7411780e2002c234849f08d6001c09881170112054a08bc371093618ec3018117056e05a41294117893e0754070cdb9055e0a2c13c81dc80e3001c0058469093e11ac2bb886707720ef42f4837100e20c1c0f781a7018200c46e3822b19f501c6005849f08d2001c433863b0262322c2bb83bd06e214b41dc83271a5217a424d860300e203040a98e0901b7175c26c84111a0621cc0d740c199f221341a840718aee0ef41b88d290bd2371c038812d055e380c5d0844f02fa0b0a038c5e91b8e34a42bb83bd00e2126c1cb84030c061aec15b8c9d051233ec681832504f203840e780c1183a213c3bf84fd1056259a005c0070aee002c06d80ff105e11cc1a784ff07720da46e940db8c06001c2bb821f0016126c0ae40d981b2036a005c00b01fe11cc4178c59083220e437381310fea1b3c434877c80c704a4496401d94fe24ec0918a2a8017001c09885770c06114c24d801d06d2156c69a84ff072615042398417061a0c0c0e281c10056037c08280f90a1e006c6ae800b1d020bd40e5818d00c617743158c210fae30847408a6b014a088c16787f309ee29e2031c09b0c0602dc72581cf1b4e140411381390c9634b4501401d80161a9c003813107a200742d185af0c5617a4151859f1a4609e43858d571b92329c3f8401d87a21a9c24d800702620e5c6dc86450286174c08b8163032e0d7441c8d230056136c287813f0362061c41481f3041a205c00e8c1d0eda09bc09c86a313750076038801d079a018a0d8c817028606c40a9868f1c96078c60e813904460b6c3f1810b1375078e00e82230f95007600e8a63048e0d820cbc0071b72191408b83d10d4e04c40cb8187041208346e387be832f050c0ee40c1839e030442c8196818303844b28a03151a0d0c4158bef0cb202743368667018200d442941dd9c96073c2c187271525057632281458ba6156430f8dc303a62ecc02c4143820a1c04239406381c2259403186670cb209cc53b413f8ba6156430f86db0aee180c67c80ef06e2213209ac3691c7904c62518d1a81b70b6443a40d9908a097a039c1e700e6014a054c03d0a29029e0d088550456098204ccbb1081a0ada01fc0b70516192200ec9d314ba04944a1400b8fbe1912003c6030016106c20c8007097215543738d6b09b20d7428685e900a5001e003800b08360184322803f000e002c20d8061082603fc20c8603093e11a4251801d097617a462b8ba100a62ef419681e71a1e03140098251014e009c02b850f11120a4c27d87a30f5e1e643e084870e65007625180070a0e0074674803680e714a429d81ec80a703fc5de8257003d007628384a3007e002c07f841b000e180c3fa86cf121600743158bbd003e03141288292803b128c24f800b01fe141c003841b007e11a402987f50d9e0b3420c809908a6052c030840300e602a4018801d00aa1f9406d8861043204fc36f88791aa100760c48059014e0dd4687816d003902a666681448133141c01b4053976202a465e81e7013205b4018403f800e002c20d80610c8a002c209841b08d2382401f8d2917423a040ae8bbe807f00fc67487e1093e002c07f84691c12001c20c803f011e215402987f503ba075c0a5863b0442180c22986cf114a00c408982290dbe01cc06c8dc300aa18b43f285870e361b1c09f82d705a22c8a06cc46901fe00c40c4863b093e106420d84030c06016405383750a6a0dac06c862b177a007c70580c481b318e46a5801d8cc604d40988c4f003901ce36e8a4c80a7023c5d880a9007a33d41f2836d014d00fe2348e090fc2001c01bc6cf004707ac54f400b800e002c0118d7d0c89008e005821f0b36001c011803718b2315c23982f118b60cb4015812d002600641778173014e079a01bc00b043e001c01f8c1f043e00dc69186cf01d100de01b8cf4807f307c0f840379c621912011c7e10016001c0f881dd02861912005c0070c0611ac234800b0bae15541788023006e17a42b883670a0a13bc018803f03da079c0e281b6807f155424d8dc300ae13ac1278c2907321d1a01bc00b0bae11a42aa8e45061a008c003821b006e15f44458059007e07a201bc00b0bae11a42aa8e45061a086c23580230c06325426a81d102de00c413f805305da1d1c2bc862d0d06036406d402388d2002c2eb82f10aaa128c2358007004617a42b88d2906ce14142778031011e0f8c2758bbe8047175c2aa871f09aa075c0f8400b8016128c234849f08d6001c10d8023006e315c1788c5b065a04b400982ef014e009c2878072814f37d402c40739c963a04074858300e6334c3504073900221d201bc023001618ec251849f000e141c72580e90b06215c155826713d604645214023843607342348e0903ba0a3c251800706e5002e234846b0936001c301821b007a002c03985d705e2008c2f483670a0a02dc018824f00ae13aa011c5550bae00f42518469093e126c3018e45061a) (ReplayFast.packedGroup 6 0x169c38c42778a6614f41e042738ba6313430b84271b92149c07a83b684d327d4525811f12b1099e195857c84bf0e940d842579c5a06c20eec4c503ba2b72129c3b906123042128c6130c8908e632186450c0617ac31686130c2a00fa11bc6051935045630080b7007a0acc08a415f8a7e057c5f2422b8b6a16e40604229967e2c741678aec83df175c69e416999d2365c6e983690d1d058e11582290061054e0b18153139604744df415382c6049c0a9416393da29fc08c8a4482972b445998583165103a60b180c10a5614f41c540d992be294c08d8a9c8107193449d404b8936076405b804b051a020a04cc16901b2160c44689f9024a256a02dc0e9032d001e4b38919023e25ca002c00700b6001407f814b08e20d5462f80990e3a168c2bb84ff0a5a134c0de41d1811631220d9caa112c6046c52b414b800a10640038c5f0366023c0a541b384a6001c62f81b31a32135a0d9c005000e317c20c814b8dce06f206dc647188e2e2a02dc007000a016c07f8e2918be036c139814b08a606cc28b80ca80b7001c06d805b18be023c0f7405b800e001406d805b0832317c047827704ce09a202dc1d100b600120e8c237000e317c06d808f03a207bc13341d1800a10640038c5f01b6023c41781d104d108de00280071ade10646e78c5f0296100c40981ff96e2288c5c18b6316aa0e6c35f40db800a03fc06d800718be026471481b083d7186c30e85a303fd036e0038c5f01b607ac618823881b7001c62f823701b60d74691857d051d036e00380050836106462f81b106b206f462f80da8473317c0de4237800a03fc0038c5f1b9e094409e421b989a141c0d841d786ba391428340e1846e2d5a04fc3850db100166458004811f0d7438f400584be00140478293000e317c04f871d01c2097c002808f0c06001c04f871d0b5a15dc2e7409f84be0014149800718be075c0f5821b095a0e140ec809f06e5086e00381d704be00140ec8c5f03d60a4c2368c3106e5075e003800504be0a4c62f8277095a11b469181d70f9e086a070c0e1070a0f6c10fc2a308d9038625680e11b1d06ce11c8256800b0a4c12f800718be087c0d98359000a052c1d6804f075e1c2c5e682a300b239a42364005800e097c149821f18be180c0d98359000a1c742bb85ad1a6e14445e68058800b06cc1ac800704be0a4c10f8c5f19d20fac0f5800483670a4c0038c5f095a06ca149c04d04bd08e6405854d0a250386070846c800b0e145008b8515422bac4d68a2317062d8c11c807f0009087e10f80910959036606c8a9e851f0fac256427786b2381a139c1cd0e121c52134c6e70435099e25684691c0d09863498c2c84bf094c003847a84af1e9c2a587a484a7373c081800718be04f404982518afa06c2127c4e51505091e1c882b68487151c700845c825304a4093892284730d0c19e8b46846f0e844d0421d94ae280408f896284371b3c0988b7682d7126c2eb80b70f9e05ac12742198476006a104c4190fb507be61881bc83d70d7404c850d035637b20f1c55b03a615020eeca6f05a22b2a0e8c82f08320e520e7c55b03d9000603a800082df01d40b7409f83ae027a0e6c20d0e29072e3f48ad514de0b5c56541bd8d9e2e120dbc41b018106ce69181b196e22bac2c18b84835f0d641f84197949e27e408c8a92830f2804550811914ad06064fc895b023e293a021ce33021e2f94021416f81ca0002031c88b1bd9007600e806312a2046c5224063823a018a0b4ca6b129604944ef41638a5214e41c540e99c96160c07440838b6e020a0aec6030665054e0908a2a800f001c23681438c42045a09fcd0f077904c63c98797078a1e8208bc00d0ef103664b0812513fd029e0c6865881330d74286802b08e1014e02981bc81130b4c57b407382ae0602038c1db1829014e60e89bf0236248201bc2a9043a20741b189b880170a7c155878e800f180c00385770016127c23480710836104c20c8037063e374c43383bd097617a45d08e03018500de03884190826106c005846908d6180c0448037097617a45d0807300a6030c1288c73014e3824740403780e2002c23480890836106406d8507026200da044c00b08d601c420984190836001c31d8469093e04c430180d910ce036c08b80c10c56022404c40c18182007a08bc4bd0a72220a04cc5770c7216c404c825905f1036e2aa8e4481b3180c25d85e91742030612a80c280e3001c005849f026215dc301849b00e2030402a8e6906d2156c61b80571a6a37d42a08411082e1c2c17581d303a207345d08c4919ca09e472587cd04860b6c1538a390232278a060c071000e002c234849f026215dc6e9886707720ef42f4832706e2016404780db1a1e03046e38157199a2f9422780d904d204b436840d98936180c2eb80b701b1036e03880070016127c2bb8dd3077a0dc402c808f004e14b41dc846910ce0c9c69485e9093618ec098860303be045c06d850e822f127c23488671a5215dc1de83251b920c5466682650c76127c35d8cd31c9603a42c18a9305b62c2a038c00b000e01c42ad8e7880e304c403881f081c31c2c1514071800e002c234849f08d604c403885a30c5617a4151870b1aae37246538153111605bc0b882770fe101c6038849b001618ec234849f08d6001c09885770c06038408b813f1aae03bc1da83270286)) (q (ReplayFast.packedGroup 6 0x5e20f0c4c7054905d62b184f702e906ee03e8e5082f3347c1ca870b186d059e0b382bd08fa164c5e581ee80430aac010405d863615a42f384b307ee121c1b281e10dd61ba4366870d0d620ea41d183cb0de610d421c857f078e13e470f8179040a199c0dd805c83c3121c0f041ef84063a320f0c10b08fd076e5498a4f0236256a0ebc2b300c106f629f858a836f0a3c3a741af88b2115c406419b8352079c12d827e832f039c07689b4830f17540098de4828b28ac54c8a09028a2a4454680a302a20efc25041698b5e107a0b1c09119e905165048a9108622a62098c7890f1a0bec3c340d7822a035c249849516cd045654c8a9d09222a4a082c1c10035035e5b6849716f103065508b7b09262e0a04bc08b07d1023e45d811b10d502264f88a47023e255201cc03914ee00e4044820080ff01fc535807b127501fe03f8079129501c613787fc80972f941de403f857a0afc3a8402187da183439a86e50a121aba00cc0190042359401f86db0a62191439b403f897212ec32185fb118204e46d34021807e0084025809700e2012c00c8d650042025c2e986010c8617ac6eb80c103b208e402940719ada174c1fc84630c2e09cc293852d051a10fc1db404b80e2006402580210c02025c06b85eb036e174c1fc85a1062a118c15a82b303aa1f3c19040718042025c2e983f901ae168400c808f1a520a242b886010bd606dc18a804b056a01c411f82ec80970084300809701ae17ac0db85d30032359401f85570096076402940d7803235940108097007e190c6b6859703b211ec20c88131041025e01086010032359408a81db03b20ad41598cc7012e17ac61a857904a20dec02940978c8611ea010c0190042119423180970262058c7094097812e191449580191aca00fc11083b90656023c08280d7154a0b5c60d40d787720cac2cb868a8043025c0108dd70c8200646b281d901ad008604b803f00320514320862d030e19042f5825102d20ee421d8020828b006404b892b19aa025c00c8d65007e0e5c2158145077211044d68a2314ae23ac550418783b630120b4c12d0c8218b43018252812f19140988097028b0a2c5d78737058d025e31a8096826300646b2864503b206ca010c02110e20ada08accb5096a11d206bc96308f603fc2ae409780be2e0a01fc01906b235fc6938369007e155c06b8dd7012e190c1ac850a81af18040988207041e150204bc68f196900fe00c83591afe05146eb864101ae349c1b48097053600fc1d783b111a204540478071194e1b3c489403f86b235fc6eb8d411a4e0da40c38097078600fa08ac5ed17c613b4089c20b045900fe08286410442114c0b48115007e044c55182d11639061e19585730781051600c83591a4e35fc1b48187028a19020c3c01906b235fc04b82d317c60f0c110845312560ae414d8169820a045401f87c70c4e1eea08ac54703c1035e1ac843d088603e422081150c0205a406b85bc82d3174c23a4131856605141624115912200641ac8d7f0262375c32081d9022a11ea098c44100320d646938d7f06d204c416581458c0624ac3168070826308345cd41158886230c20d890f018104162b0855f0f8903a64c881f703f625ea04ccbe51d11018e1b48c2480b7028c6d2404d86d2355a01fcc230f8d0066024803f003203e402d804d0e5a325c0c3405b803203e43968141007e06ca00cc019028a00fc0a0806300b610ac0d98dd31542288c5b88a57135a04c41cb88ea80b70064031803f06ea095c2018419083603a421f81fe8033018c0a0803f0132006402d846307f206c40c3847b0d8a33d468080270afa358c28785ed056e175c11b405b8282016a00cc09900c600fc626825f08c60fe42e98617084e149c1888013002e00640d88ca30a0e06941544099822a0fe40f7803f00c602640d88ca3020a141a04cc11507f207bc01f80630132044414581b11a1239f402f8228813300fc04c4115807e0504031805b8362016c7164063828200fc0318115035e009c66c84d6822b018c08a814582220abc6b4411580c60d6407f84750836106401f8141022a0f740d98387028a134c65281bc828b075c3708be2822b0d6401f81411a4a06ca031c063007e050408a835901321b1423d8d9306fe34940f182a3075a36fa08ac359033611ea082c1a517c502660a0818680c700fc1ac814108ea016e08284d6807f00fc024c4bb0972141c367890a807f00fc02d864300920fe42f586030282094432280c10526109c029819702d2018c09883b90aee099c0a240638c06018c1c0857103c50126321805b06ba38b41d2802b0a1a15c430185eb00761d0c0a082510c8a185404c80531c66012416c40999cbe078c0ef838109b1016e32185eb0c0602641fc8141007e0944060829300b5026601f86430c0617ac01d814104a2191404c811500b500fe01f83f90282190c12886030bd60a4c06082dc845708ac00f42dd884e364c029405f80be146c24287a8807f0d6423a859d01fe18941b481410c86094432286030aee17ac6eb855703c600fc02942d995e60a4a16bc5c117ad08ae2d5822a85a706845ee418b831633ba166c5eb0b95067e1a982dc80e7067c03942bb85220bca0b8c171107906460c884f2855317b41944293846e0442129c2531c060ef2147c2bb0ee50a36300828d0181095e07f8256851b) (q (ReplayFast.packedGroup 6 0x88c12841058566389a032c32b00c902f629b852f01160bca052c2f901ad0136417821e8017002c3c180a50ef20134002877b08aa02f431d869706fe2df43c080dd09ee2884381843303821cba05ec0a50ef201343bd845507e6178c00587830efa02f43ba826b079e1dfc0dc86fb0272127205ec77d017a002c3c185570bd215dc301832506521d3c082877305ca0c243b040bd814a1de4026877b08aa00142bb86030f0213dc0a3872f0daa183c3ba832506521d3c0db82c304462cec1e58ad6809b02943bc800b0f0615dc3018dd7059a1df405e878109ee17840a3872f0e1a1b542ac82010c1e0c643ba804d0a220f7413040bd8aee0b3449585eb065602fc032804d04ea084439240a580161e0c2e980bd0c761df4052877b1bae0cf41fc82b906660c6419581390f020b5c38786510ada1d8415883ba814b002c3c185770c06178c22b84990eea0da42ab8e31026a1dfc05282f503c60e4a05ec00b0f0624ac6b680050ef61dd424c877d185e317c38e837f0d9e141c0b480dd036a03d41c08b608017181c3c1857700160286050878080171e0c62f85470b8218243a086510e7a1b541ae877900161d3c69482b90c8a0aac11182e30d820b841e18005025e12a2005cd290f060b040058772814317042a386090e761b1c39e86d50e1a12cc2af84f70142152c2f080bd0fba09dc0ce858501e60d7c71585250d0e07d40a7817686bb188441b42778abe13dc1008d5b0b09070638682d6801734a415c85470502002c640810b0e6a1b945cb81ee820b0da45da81c1108e0412131c5770651086600f826282af2b0c07283a0821b158c37140f989061cc2070c0b504320432059c0e10a9d01961e68ca506ba2f8c0d281570d6e03e401880b30772019432e40b382ae1adc07c8ca51c5a17b42b9835d17c6069401883dd0852328c69d82770bae0dbc1b882dd01660f1c00d823b096d055e65283f91c5a0fe420085a9194a2f8c2b98211076e31842c7852d17ca055c26c8e6e842316cc2d48ca517c615cc737862506d2154c1e082eb04220e0a1e6cca506ba2f8c0d285730d8230dc2338ca307be00c41db83b90b1e14b4032865d19f616a426c43cb896a1c7a184c171056a0c221e3c12d19ca0b720e0c55b03820baa0ddc37703750f1621f822a877f325c061844c869b0d3469243bb8bd636e4701868f058506760cc819d0b0d0ed632f8e58876704e43be42b1856238e42ac8bbb057639b21d5cc7701ba17ac05941698b4605a21d4c85101a50e961a28d2a8743063c61e4399868a03cc32b438b885e034a1c4c42f092213d2189c19d06250e1e0578c76870b0e144c48b0d073a2c1a1c2c38513060e6c4c24385873e1e6a1b5c36b141d0e0e2b98be305d61c4437c4381886610b450f437f92560df600284aa86c71e441b1433d87f2174c19e437b8b82177c28e43738b4a16cc2114105838a04121b6c38306fa0baa1b5c431085e2c1a1b3c5c11ac10d966fd848b09121e7a0bec79d090e1eaa04cc40102fa02621b1c2b31c7215640e18cc31b5618640d3c027034e24421b0c2230fdd085e1fc827481232aec10b834a80930124048429380920a4a1abc049178508ae024822a83c701240f14237809208da1aac0491cbd0986024826082bb01240ae40ef809203ba061c04901850d4e02487e686a301243de434b80921a4a143c049050d0d260248bd2868f01241c443438092173219ec0490b41007e024801e8077012401d433380921542194c04917c10c9e0248e94864b012469a432380921052190c0490cf90c7e0248dc2863701241d540b7809202da18ac04908890c360248ca88167012405943098092193a181c0491a6d0bee0248d3085f3012468542bb80920aea179c04918590bc602486f485db01245db42eb8092150216ec0490b7905d638686d50bc205d216ccd490e6a14242f2877a809715dc02542d78bc20802073c10b01cd08062af84de82cf0aac3b840f1853a0802073c2a102cd010602080f08007039c001407780ee170a169c33b0cd50b3e19d8322858b046c4a3420392ba080c528411d8cbe0472154c5df0a3d0a9622b877a80db01b4407806a83fb00640024137889e07f2099c137026630f2127c5571cf108a62458af8823b04741144129849e04a44a0812b139d07f618685d7084903a60748add155a07f44c0416f94462b0458d8aeb02de26b2151c33b06822d1a14fc345068e2c4a078c38105d9024604880f08467391c2428232823b04740938a268527074c0f28540851f0d1441940b9880208f405c428d8b4616a4226420d92a20834522412195e2279c0908a3e84ff27f41a58b7884e72a1c08d895484cf294412dc95d02362a62070c0e107360e7c4cd42218116088212bc25b04ae2da41a18b4884bf0f5c12dc34504b504fe707813e84430ebc110425b867e0d1c5a7425786820d245a64253854e0a7c3fc411d937604744e2420f8db6083a102c2a70409094627b84fb0fe508fe0ec803884730d1432d42299472278c08c8a7081ab032c0648cc701a908861a683ee841f070c2ac82ff060e1502106c11f13d902267318b03059e0222103c3bb07121082102c29f05562022101c11f13f508062ef826f04620af42f886ac826b0c345c881df026907fe5358a350236252a092c9e714ee04944a741f780a60a2c610417987b6) (ReplayFast.packedGroup 6 0x292c2158337026500ce524892d0efa118424f8a4f072a0cfc1bb81bb090e1e52018c0630006331c20c8a4901fe28ac49681890852293c1ca849506ee1df43b2846904e200c46698e58805f294c5028a2b01c62944249842f09421df433a867909521aac04585d500d2292c225839707b60cec3b58795059e12345f784f70bc209c42e385670a9208946a9400380c6048c00e868102463964019825b01e6000c0318039011e325c03d80a301b2013421780d103b619d43be84930442046c02d802f06b6361c028405b8116325c1f883ef072e0ec40a2836d042602f2028ca9f00fe0c4a026c07b07120362019c0030246396403180ff0a32325c03d80a301ca0214019835908ea100c110811b05d20cdc026842b01a219c433a86950d8606e418e8375072e025a026c12300c6007428c808f009a08aa019c0630246023c00e822b01fe000c019811b087e0702019c12300c6325c03d80031cb200cc21980d88067076c00e8519010a0e5401980830032207a019c0e5003a020402d867503163702001c1231cb2023c00e803900c6024464b807b0146039409581cd03fe01fc0cc800303b60684019822b00a210ac21f811b01a20ce461d405186ca0362019c08f034206640e6807f04b600cc03e83990d1a047c16540338a5a149c0774003824600e40e681ff033201fc0318c9700f60394051808b157601a40f9821500260404019825b0006046c0c38dfd0856136c068810902f500ce0918063192e01ec01c808b00d200cc00781cd00fe07fc07280a3003a03fc062825d019e014403e412b8246018c0478091192e14b4293801d02a204ac25483c5076d054603181231cb2024464b807b01ca06442a1801d02a212b430a863e82a3018c0918c9703220e5c03d80a300720ae41e183af07b6046c06c8433103e1ed406884770cea1b0c0a883790d9214246bd4191872e048c03d80a3091e023c00e803900c618840d080d9075e046c2198cd101a1046e548811b12b104ae1d78bfb036501460ca86710cea19845f7833507d60dd4028812a823f07cc10a873f0201024608f8123011e007401c8063012206440d0c4a9095a18ac11541918072048c08f8e5900c6325c03d80e50146007406c836508560344165865f0cee07cc10a825d0d1a040439f807c82570b6c49d411f8072048c0478e59023e0074031812b04560644256865f058e19cc31f41918c5612b2095c4a9023f0ec41a580bd0635044e07f82088073018c64b812b023e018c09182730072096c0c88e5902260b4449d41918346336201cc11f0256018c01c8259034625c201cc11f0246031c01c4113823e04ac0918e59031601ec05186990cde03941d281db011606440d081128323048c01c418b832a066403e81d503fd05961a286750cde2fbc1d28081127504ae03187050039047e031870500c604ac00e82591cb2097403e81010482325c03d80a3023e1a6416886770d1a1a140c581650322136c2608507153d04ae09182790769048e3828062823f018c4aa811b0e0a2a1a080c2c514c90216546811b12ad01f652f811b128901ee493811b1411018e02981f500f6021c10e8063124226dc09180a3041a176410186cb174e050458184a50dda0604217807d068a30f40ca819913aa0754731406380f6047c02981f5124e0214043821d0bb2080c07681411c9e123c25286ed0302069c201840913e6018c6ec408580f6047c4ac8053010e08742ec82031c4219d433c86c30d36080c08f89590862033419d80ed00a60504727848f094a117c376844b0302100c204839b1baa27cc3cf82e7010a0c3a03dc053010e04f4029814100a626fc496821b02022c0c095820d0422080403d421b80a6040c10180f703c62812100c1990401084603e8a4f094a295a03dc0df00a603dc50289bf125a0274068867500f6040c1018101160600ac095820d187a17d46d88345067629544f98a4f04d2132c61384a5075e33cc5e08dd9048e2aec2ba834880f7014c4df80f7140a0274081820302022c0c06f892d02560834096821114620754731807b03321bb42178c3d0bea0d1419d834114aa293c13489f3099e0ebc6798d708423014c07b8a050206080c080816104ca16c42dd8a53085e11343bd4201946a06540ea8a3083eb021c48341e3885e294a0e2ccd30279018e031838c83830d3c23941b985d20cdc17e41b58bd62fa208cc8c31022107412a83151add03c62ef85c704de08c407884b10232093209dc26d02760b7a0d3c345085e0ea20cec5c7057a09bc32941779c7205ca0b4c1770d1a182a0a7c0650c45051e32f8b02822f0ff411e82dc820b070c6d58e39034e05ca02fc3690685015e5bf8a25085e2e1a01fc03f1a1a09e4723805f00ae0acc3c88e31022d017e01f82791c8e0b1c37b81111b5228ea02bc6430e2e050453d403f820a015c321877d007e050402f8c0680af041468681471c62015c16382790cbe36a41148776828f041468687790ec2101c3b94105820a16ac23c82b90ba20acc0e1855902731d2c3bf403f8c86180419282c9007e05041d98a8a80af180419282b3049e15641b4805703c615cc0ec81df07b6395c10d8613028e0c2c5c78bd1188200ac09e8138828f093c15981d90c020da40f18573064a0b24283803f167a094411182bf15b104e61648038826b07141b882ea825f)))) (q (q (ReplayFast.packedGroup 6 0x4f404380950066128c0018001102a005c1c3842b006a197c4f38b0b129e2b1c5ff86750cd2261c1cf81fb19d900d65088a0b124e25b450d8a1d008e06640fd8056802f32ac32f89e71616261c4a78b0f14220e7c01a809d085e2e64250401593e2286459c8af7166a065c56c809d085e0d140cc8c3c800300041b283b9011203140558017066215cc1de853f0532197c6d48af68003022440880c5015a0054352865f0306261c5638a111562130c00040038282128c019813d012a393c6f58dbd038a024c02a80591606398c02381990282060473184a30406000c715866504461fea02cc03301960b1c40b863e80ab37ac636863f1afa0562019c13d012a021c7278deb1b7a0714049805900c605042518e4f1bd6123c01988150cbe2c5c4f38b0b130e253c5878ac700aa0e7c07683450d7634a457b850d03f62c6428185da80ab015457840638282016424784a3027a02547278deb1b7a07140a380cb0806204432f8b17147e2844585828f161d017e5088b0505a62c3a02cce4f027a02540498deb18be14340d84057868a0e7c2ed4055801e0812027c0e90e9d011e07980eb13f500be0138cf502a5004e1568153020e004c3ab874d0ebe1d4c1fa81e08027263c009812712f229940fc8a6a8027277c4ec81f912cd00460e18011052e16ec2d8823d18ee003c046813d020611347278deb028218141818ba70b5639b417881c91cc22f9c01781731c762e7c2ad8013062e018c252813f065a02cc0278071162d00be0e18011052e16ac00786051cda16c4178808d027a040c5f385bb047a31dc2268e4f02820c0c03c8ba7039215540f4802f094a0a1c5e2816e805f155418184a7005e01641aa80130c5a2f1418784510596212c059836504fe208a017c05506090046007808d0022070c6e688250d7219fc0178e5300d1004603c800f005e2f7c0a084a5011a04f408180df104a1ae433f8e4f0ade0dd448381c31b9a1814181803d0c421bfc131862d0c5618ec67d83470022057403484cd051a130467f804f00ae011c573405792d225bc4d3899706022672027c65f15fe05f2023c07504ae123c05386d3008e01ec006817d0295011e023825f073a0e7c55e40478cbe2aba017c00f011a01e409e81030282209435c867f1c9e241c0e18dcd0c0a0c0c2b7803d0f22017c01780730dfe098c2b8862f09d2013c5988aeb021e38cc034809b016e04dc26884cd008e01b403a805700f62afc2fa8ab480f707e415382ab0fa5015e02b8a2502ae2c7a017c6050386003c2b78141011a04f4081805f1b9a2f14017405f85f2129a017c00f011a15bc03c8825120e156c165805f0c0a0c0c5d2813d0206393c5988aeb17be0cbc2258365005d01e60078cc5007a0f84635406d9332262c4d4896b081209143ff40699bd605da031c167166100be16a8b1c801f003c011802f0c7e2bac31f8b310c7e0b5458d400f8352320c011802f0c7e003c094402385fe1acc03180070c5617a401180690352320a034c6ff0a0e2cc457582d5025e2c7a011c1c3000e0bfc031862b039e072c0d48d1704fa12ac31285950ef9001e17f8631005e018c0e1864503ce1acc18381cf00d20a5c5ef86ff19f6001c25184a51ace393c6f583bd0a1e0c446418e81065e02cc00f82ab10820d84354401f95e22cb42fa8b2e800f0bfc318802f00c6070c32281e70d6601a414b82b90dfe33ec0f68605000e007c25481d100da01e401181ab1b0901e62788e81131e0942036c16702da05c46c2802305561bf2034c291047a08d40ad802b1bd6031401b40639cce31aa02dc05b18f6285a02dc0fb00b628446f5827c80b703ec04982d51415014611a83230cfd0136060877c808f0a8c5a8833716b900e6066836a800f07dc0f840038006001a019c63b0ef900c630183aa805f1814107401d8c0a045a008c373040d003e07e819a8013156c3018e69060639e2001c00300120c0c47686050c0636a2004c00317460c0a001c0630e0a00240018063003a003c12c8a3f14560b6c0638a348013000c031801d001e096451f825d146209044968a2b1146325c50280e314660024528822b002200bc52783af14a6292c21980d31b6a19da017c02f06720cfc5258a49087e044a017c0790d1100460a48a05032a28ac03c80e3005e293c0088339067e292c524843f18b500be1ac8611093e295a004ca05146606544968a2b00f2038c004802f149e022c55d81f30d221a1c325833508b601a455d8013008e0114019402f829206541a2801182d2064c0f98715146900264968a2b00f2281407183970012292c1d78a4f14a605941c5400f800624b45158079003a018c64b8a05005e004c0078047008a2ea406280c9147e00b407f840314a208040088031192e2814071806d0066293c24b823905a610ac1968a4a8067228c308848f05a6292c6f2832f08561ad4271865b05d60d042648a488023018c001802f001e2ea451f801114561bbc16d81fe80630e5c0188009149e0ebc525402f800624b4515807900c6325c502802f175203140648a3f004a03fc201806714a200cc0c781991466082c51a40338062293c2ea8a531496124c169403181c60d1424b81e30cb500be031809b000624b45158079192e294c0178a570006018c66384191492026c64b8a051456038c0188033091e12545278221105e) (ReplayFast.packedGroup 6 0x1c001400987920e9c1d180571bdd001e003877d1a1a00540078559000e18040a080090036005c08880110bde006408a83e70aee04d467182668033003c0038017002200142f74011822200240038141145a004400c4017802a005a00dc00f003d00560078007002a0ad40a080090036007200fc01108ae1daa00ec0070ef9006e54e848100221daa00ac0111a1a00240038141001e38c43be846d035e09e4009c65f14e9003e00e85bb0b6216ac2ac801302222f7c71980b5052208dc0e180e1007a07b400786ff06a6375c25a832f09c1003e00e85ab0026003c0884013800e0504686801d0b5616c42dd8015002600dc30d85590c02007c0e1823d04760a54270805905da0c7c177801a803f001c6868013028200241298011145200660858762802700742d580130721005630083be8027004c6868009000e050400e85bb0b6216ac300877d077e014c0e98019002a01545dc8115014a0eb41a64019800e009c00c846e803b3434003801d0efa17ac19e81410012035400f80230566044402981d903a6392c0128027802202fc3b440258bd6180430982dd07fe0cf40128115014a067c13d82230af21d5a012c0070031008e00f801d067a34342f5800701aa05040118c8f045e1d0c08e8559022238cc37f81c318d608b415d8dad03d1008e00f801d067a34342f5800701aa05043be85590c0200940118577026a054c719810f015e333a012c0070282035a011c007028218041f3815302221bfc0e18c6b1a2618b40528022803f00740f5800702820064026401d9a1a0024003814104f2190c551823314f500561fc833d0bd6001c3008e3103fa085c226846f02321ce2009c0070c8500461208279000e0ecc0a0838e801f001c65840098766001e0048111000e206c52b400986c6001e00087850012001c6be8d0d0ab20af43bf880309f61d2c0ce81bf0f9100260038d7d000234342ac80610fbe003c01f8008801f01842d585591afa070c23c82b9027100262df878d0bbe200c2a284fb0faa06fc3a58009026209bc00a40079a1a001c3b9829b0ec20af46bd87490d3e15840784009857a1d8a003c61303ad000e31f8645000318ec0a180010006001c3b040038c761e0c0a18001005e04b400182a10a8e002c3bd86d70eed001e017829d0b8e09bc11887830a8e36dc39e873b0e0e1a7c125824d02c202ec21082f51a861dfc2eb8d2f000613c412485e30ef5000600087728007000c0da40018002001c5dd865e800f001c0048001001e31dc06e8387016217ac41d8298801f002413c800109461294301800f0022004c00f85370c520a642d585bb089a0bc4211801c803f070c2c540138aee06f41de401197d6021c03580670aee01142c5400f9a52180c2478815001e021c6f983031bae36e40bc85af17be393c09e82f701be284458b8b0b161e2bfc0d3400f9a522f7c727800f1a52375c433400f865e112c00783850f3d002600380090022004c0008d29102235a43a28bb117be06d4016802b0662143400787b109ee2c62009c0010012001c31d8167024a08fc578401180122c4400080070c06004420685ab0b62030c1ab83271b7212a4012809f0e71004600480070769003e01c8a0f142610b4506400984f2001e5dd80018c5618b431d800100120a2c00382790cbe059c578400785220a2c1608603025a02dc0078007043201a425484b5196a381c01a83de801f38cc1a840098002002425482c10c761d3c1e182230aca1e0c2e0800d8556090a004c001058218ac3018621001a00bc01d875702a6014c11181d91c9500063168603094637ac6418009001e004c008865f000203ec2108b030242010414940118582351c00840138582351c009801185160042009c00f001237ac64184a30c56004c00080f7089a0076310865f003a2c5a009c00f110a002425184a50c5a123c2d480310b7637ac6418e4f0c06051c00981c3052d004e14981df03ca010426c865f0a1e28fc57f8b0f16162c5c508829f1065003e6f58c830c56180c0968013001d0076006817c802704b4018862b064208d41608009197e37ac6418e4f094612943168603091e100c18683fb065a39b41458e3301520f5402883d918a203ec683850d012601bc0c6828b00b6007c02f82d512fe2b845728ae30d5201da004c4a50c5618b4004812d002600740218e6c802704b46f58c830c06003e17d82af0cfd002600480fb00010026315863b0012001c160862d000232d4036800f028e0a2416081c30c06374c14981df03ca01241aa83b90052009c012808d09520684009802f88c20012009c471088e011c05c818502bd003e31d862d0c56002403682c10386180c008800f03920a5c6e9823d17ca012c3a383c1093e03d439c82ad002600bc0bf406d8582070c301828b0022003c6e98163007a164409f8e390d7205740828cfb0cf605ac0094069846a0abc73682190022003c0b184a8800f0b0413c8ccd1c2e0abc7368cf5000d018e6d48579036d0166316864280af0434413872280ab00642364047865601942cc844b1a6612a201ac1ad0509005e2ac8e610566392408240159a8a312a001cc971909000600081c50cbe2c6a000c1c50002197c58b40018282128c019813d012a021c0378e4f1bd636f40e280930006000440a8017070e005200bc093038a393c0a08deb1b7a)) (q (ReplayFast.packedGroup 4 0x159400d87770b820f24111800c801f1e1416c85c10556183439d86c70bbe003c2fc84f1055200843a787770af63294050400f80261df415582a90e9e00843bb857b06f60b4400780a0802718842478485003a2e0a007cca517c60cac0d2800f00ca0f7c225800301ee2a82003c0070e3900460018636800b000438480010c6a00142558001005218d400280110c66351c0158d4700022bac01486350c66088c3ea87590eba01743aa40078bd6004c000837d003e17ac06e82c1002600040118deb1a8e320c5758015000e10dc32f8033142a2c74235842f1629007e00980010e26004c00085eb06fa351c2d880130052007c00085e9005700ac0ee8deb030a013a015cbbb04f1004e3be85eb054a00ac1d98141153600ac0a0862b177609e41d98012805717ac00240298002374200fc01f187e0a62013c2c1004b000c38440238bd61dea007c00f008d006600c8b30803f071c6324007800e39c200ec0070c81006e00387828033001c15b40178bd600043e140158ef2001c0008aeb002a006400b87b28033001c0008c351ce2005e0008c5f0b8a088c2a3877b125630d43ae87550b9214840ba873c802b001c3c1800118be178c22a8aeb0c06152c111854701b61d741b3876f0af230243674011957632fc257400f829e2f8c19580988007) (q (ReplayFast.packedGroup 3 0x1cd43a08777000a1b3436a8b970ca2158c15c810d17f20a0c11385230276120c0044001801a1d8400d86470e761b1c0008b8d0ef9000600d82ab001a0a040008018801b001c00d82ab0022183439a86e5001a1dec403800b0eed0036006877907ea006c15580070022183439a86e50502005c3be80f90eee375c15c814c8023003c00d400d801a2e5400d8775195a1cd43728b9701ce00443c2400d801a006c155877f18321cd43728b9700230a0400d82ab021607bc15c8063002100363c280e70035001e2e0801a8007009c001874e800b00943a7400380060014003800c800b1df400282b90036103c21b8760801b) (ReplayFast.packedGroup 1 0x8003002100063b9801b001e0a04000877b002e1df400687610462001c00d82ab0a8e191c00581550e7a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19327 : (runProg 6 (evenMask 217) (s19327,get4 s19327 0) p19327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h32 h46 h64 h78 h79 h86 h91 h96 h109 h110 h111 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4061 u15 15) u27 27) u79 79) u91 91)
  have u66 := (R (R (R (R Z4062 u15 15) u27 27) u79 79) u91 91)
  have u3 := (R (R (R (R Z4063 u15 15) u27 27) u79 79) u91 91)
  have u67 := (R (R (R (R Z4064 u15 15) u27 27) u79 79) u91 91)
  have u14 := (R (R (R (R (R Z4736 u15 15) u27 27) u78 78) u79 79) u91 91)
  have u45 := (R (R (R (R (R Z4958 u15 15) u27 27) u79 79) u91 91) u109 109)
  have u56 := (R (R (R (R (R Z4962 u15 15) u27 27) u79 79) u91 91) u120 120)
  have u60 := (R (R (R (R (R Z4963 u15 15) u27 27) u79 79) u91 91) u124 124)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s19327 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5320 u27 27) u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1152,(R (R (R Z7169 u46 46) u64 64) u110 110),Z1152,Z1152⟩,(R u121 Z2125 121),(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z352 4),Z6146,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1447,Z7451,Z1447,Z1447⟩,(R u45 Z2402 45),Z3489⟩,⟨⟨(R u68 Z589 68),(R Z6670 u64 64),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1736 u2 2),Z7712,(R Z1736 u2 2),(R Z1736 u2 2)⟩,(R u60 (R u56 Z2683 56) 60),Z3763⟩,⟨⟨(R Z966 u67 67),(R Z6981 u64 64),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1957,(R (R (R Z7849 u46 46) u110 110) u111 111),Z1957,Z1957⟩,(R u56 Z2875 56),(R (R (R (R Z4961 u15 15) u27 27) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5447 u27 27) u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1182,(R Z7286 u64 64),Z1182,Z1182⟩,(R Z2184 u110 110),Z3211⟩,⟨⟨(R u1 Z395 1),(R (R Z6278 u46 46) u110 110),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u32 Z1504 32),(R (R (R Z7485 u46 46) u64 64) u110 110),(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2498,Z3589⟩,⟨⟨(R u14 Z658 14),(R (R Z6744 u46 46) u110 110),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R Z1789 u3 3),Z7735,(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R u53 Z2732 53),Z3833⟩,⟨⟨(R u68 Z1002 68),(R (R Z7023 u46 46) u110 110),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z1995,(R (R u57 Z2929 57) u61 61),(R (R Z5005 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5661,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1288,Z7351,Z1288,Z1288⟩,Z2224,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R Z464 u2 2),(R Z6346 u64 64),(R Z464 u2 2),(R Z464 u2 2)⟩,⟨Z1594,(R (R (R Z7629 u46 46) u64 64) u110 110),Z1594,Z1594⟩,Z2560,Z3645⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z6792 u64 64),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u4 Z1833 4),Z7797,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2752 117),Z3879⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),Z7068,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,(R Z2029 u111 111),(R u60 (R u57 Z2947 57) 60),(R (R Z5045 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z304 u3 3),Z5974,(R Z304 u3 3),(R Z304 u3 3)⟩,⟨Z1336,Z7409,Z1336,Z1336⟩,Z2269,Z3373⟩,⟨⟨(R u4 Z548 4),(R (R Z6518 u46 46) u110 110),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z7669 u46 46) u110 110),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,Z2635,Z3729⟩,⟨⟨Z864,(R (R Z6879 u46 46) u110 110),Z864,Z864⟩,⟨(R u53 Z1874 53),(R (R Z7828 u46 46) u110 110),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u56 (R u53 Z2808 53) 56),(R (R (R (R Z4937 u15 15) u27 27) u79 79) u91 91)⟩,⟨⟨(R u86 Z1120 86),Z7116,(R u86 Z1120 86),(R u86 Z1120 86)⟩,Z2065,(R u60 (R u57 Z3001 57) 60),Z5226⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5338,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1160,(R (R Z7198 u46 46) u110 110),Z1160,Z1160⟩,Z2151,(R (R (R Z3179 u46 46) u61 61) u64 64)⟩,⟨⟨(R u68 Z366 68),Z6182,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1474,Z7459,Z1474,Z1474⟩,(R u45 Z2413 45),Z3501⟩,⟨⟨(R u45 (R u14 Z608 14) 45),(R (R (R Z6690 u46 46) u110 110) u111 111),(R u45 (R u14 Z608 14) 45),(R u45 (R u14 Z608 14) 45)⟩,⟨Z1749,Z7716,Z1749,Z1749⟩,(R (R Z2714 u120 120) u124 124),Z3782⟩,⟨⟨Z970,(R Z6989 u111 111),Z970,Z970⟩,Z1969,(R (R u56 Z2883 56) u64 64),(R (R Z4969 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5476 u27 27) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1209 86),Z7297,(R u86 Z1209 86),(R u86 Z1209 86)⟩,(R Z2188 u110 110),Z3242⟩,⟨⟨(R u65 Z418 65),Z6294,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1513 32),Z7567,(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R (R Z2502 u110 110) u111 111),Z3596⟩,⟨⟨(R u14 Z666 14),Z6764,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1805,(R Z7756 u111 111),Z1805,Z1805⟩,(R u117 Z2738 117),Z3859⟩,⟨⟨(R u68 Z1010 68),(R Z7030 u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2003,(R u121 Z2933 121),(R (R Z5011 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5719,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1305,(R (R Z7373 u46 46) u110 110),Z1305,Z1305⟩,(R Z2236 u111 111),Z3319⟩,⟨⟨(R (R Z491 u66 66) u78 78),Z6394,(R (R Z491 u66 66) u78 78),(R (R Z491 u66 66) u78 78)⟩,⟨(R (R Z1603 u79 79) u96 96),Z7641,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,Z2598,Z3671⟩,⟨⟨(R u1 Z814 1),Z6823,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1838 4),Z7803,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u56 (R u53 Z2756 53) 56),Z3883⟩,⟨⟨(R u117 Z1067 117),Z7076,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u56 Z2038 56),(R u57 Z2951 57),(R (R Z5193 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),(R (R Z6014 u46 46) u110 110),(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨Z1340,Z7428,Z1340,Z1340⟩,Z2279,Z3386⟩,⟨⟨(R u4 Z557 4),(R (R Z6554 u46 46) u110 110),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u1 Z1663 1),(R (R Z7683 u46 46) u110 110),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2660,Z3737⟩,⟨⟨(R u86 Z895 86),(R Z6898 u111 111),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u117 Z1900 117),Z7835,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2818 53),(R (R Z4942 u15 15) u79 79)⟩,⟨⟨(R u86 Z1124 86),Z7126,(R u86 Z1124 86),(R u86 Z1124 86)⟩,Z2078,(R u121 Z3036 121),Z5251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5398,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1167,(R (R Z7244 u46 46) u110 110),Z1167,Z1167⟩,Z2164,(R (R Z3183 u46 46) u61 61)⟩,⟨⟨(R u68 Z373 68),Z6214,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1485,(R (R Z7470 u46 46) u110 110),Z1485,Z1485⟩,Z2459,Z3521⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z6710 u64 64),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R Z1761 u66 66),(R Z7724 u111 111),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u53 Z2721 53),Z3801⟩,⟨⟨(R u4 Z980 4),(R Z7008 u64 64),(R u4 Z980 4),(R u4 Z980 4)⟩,(R Z1974 u110 110),(R u57 Z2917 57),(R (R Z4978 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z5502 u27 27) u91 91),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R u57 Z1242 57),(R (R Z7316 u46 46) u110 110),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2198,(R Z3258 u111 111)⟩,⟨⟨(R u65 Z427 65),Z6318,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1533,(R (R Z7584 u46 46) u110 110),Z1533,Z1533⟩,(R u57 (R u53 Z2512 53) 57),Z3620⟩,⟨⟨(R u32 (R u14 Z770 14) 32),Z6781,(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,⟨(R Z1815 u67 67),(R (R (R Z7765 u46 46) u64 64) u110 110),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u117 Z2742 117),Z3866⟩,⟨⟨(R u68 Z1016 68),Z7038,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2013,(R u121 Z2938 121),(R (R Z5024 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z251 u2 2) u22 22),Z5756,(R (R Z251 u2 2) u22 22),(R (R Z251 u2 2) u22 22)⟩,⟨Z1317,(R (R Z7388 u46 46) u110 110),Z1317,Z1317⟩,(R Z2241 u111 111),Z3339⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z6449,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u32 Z1612 32),(R Z7649 u111 111),(R u32 Z1612 32),(R u32 Z1612 32)⟩,Z2606,Z3690⟩,⟨⟨(R u1 Z825 1),(R (R Z6844 u46 46) u110 110),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u68 Z1854 68),(R Z7811 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2784 117),(R (R Z4923 u15 15) u79 79)⟩,⟨⟨(R u86 Z1108 86),Z7084,(R u86 Z1108 86),(R u86 Z1108 86)⟩,(R u56 Z2046 56),(R u121 Z2977 121),Z5203⟩⟩,⟨⟨⟨(R u4 Z335 4),(R Z6026 u64 64),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u60 Z1409 60),Z7434,(R u60 Z1409 60),(R u60 Z1409 60)⟩,(R Z2292 u124 124),Z3424⟩,⟨⟨(R u4 Z564 4),Z6630,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1700 65),(R (R Z7693 u46 46) u110 110),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2666,Z3753⟩,⟨⟨(R u86 Z908 86),Z6917,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u117 Z1913 117),(R (R (R Z7839 u46 46) u64 64) u110 110),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2843 117),(R (R Z4950 u15 15) u79 79)⟩,⟨⟨(R u86 Z1128 86),(R (R Z7141 u46 46) u110 110),(R u86 Z1128 86),(R u86 Z1128 86)⟩,(R Z2082 u120 120),(R u60 Z3061 60),Z5283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5425 u27 27) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1176,(R (R Z7261 u46 46) u110 110),Z1176,Z1176⟩,Z2177,Z3206⟩,⟨⟨Z384,Z6246,Z384,Z384⟩,⟨Z1499,(R (R Z7479 u46 46) u110 110),Z1499,Z1499⟩,(R (R Z2475 u46 46) u64 64),Z3559⟩,⟨⟨(R u14 Z653 14),(R (R Z6727 u46 46) u110 110),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1765,(R (R Z7728 u46 46) u110 110),Z1765,Z1765⟩,(R u53 Z2726 53),Z3827⟩,⟨⟨(R u4 Z987 4),(R Z7015 u64 64),(R u4 Z987 4),(R u4 Z987 4)⟩,Z1981,(R u57 Z2922 57),(R (R Z4996 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z192 1),Z5535,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u121 Z1271 121),Z7343,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2215,(R Z3263 u111 111)⟩,⟨⟨Z436,(R (R Z6334 u46 46) u110 110),Z436,Z436⟩,⟨Z1553,(R (R Z7593 u46 46) u110 110),Z1553,Z1553⟩,(R u121 (R u117 Z2538 117) 121),Z3637⟩,⟨⟨(R u32 (R u14 Z774 14) 32),Z6787,(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨(R u4 Z1825 4),(R (R Z7787 u46 46) u110 110),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2747 117),Z3875⟩,⟨⟨(R u53 Z1039 53),Z7053,(R u53 Z1039 53),(R u53 Z1039 53)⟩,(R Z2025 u111 111),(R u121 Z2943 121),(R (R Z5037 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z5954,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1326,Z7400,Z1326,Z1326⟩,(R u60 Z2254 60),Z3353⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z6474,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u32 Z1620 32),(R (R Z7656 u46 46) u110 110),(R u32 Z1620 32),(R u32 Z1620 32)⟩,Z2611,Z3713⟩,⟨⟨(R u65 Z843 65),(R (R Z6865 u46 46) u110 110),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1862 68),Z7821,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 (R u86 Z2788 86) 117),(R (R Z4928 u15 15) u79 79)⟩,⟨⟨(R u86 Z1116 86),(R (R Z7103 u46 46) u110 110),(R u86 Z1116 86),(R u86 Z1116 86)⟩,Z2057,(R u121 Z2981 121),(R (R Z5215 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z6086 u46 46) u110 110),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z7442,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,(R (R (R u45 Z2316 45) u46 46) u61 61),Z3430⟩,⟨⟨(R u68 Z581 68),Z6654,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1726,(R Z7702 u111 111),Z1726,Z1726⟩,(R u56 Z2673 56),Z3759⟩,⟨⟨(R (R Z941 u3 3) u27 27),(R (R Z6942 u46 46) u110 110),(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨(R Z1945 u46 46),(R (R (R Z7843 u46 46) u110 110) u111 111),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u117 Z2847 117),(R (R (R (R Z4956 u15 15) u27 27) u79 79) u91 91)⟩,⟨⟨Z1135,(R (R Z7159 u46 46) u110 110),Z1135,Z1135⟩,(R u121 Z2112 121),(R (R u60 Z3074 60) u64 64),(R (R Z5313 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5322 u27 27) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1153,Z7173,Z1153,Z1153⟩,Z2136,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z353 4),(R (R Z6154 u46 46) u110 110),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1469 u61 61),(R Z7452 u64 64),(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u45 Z2403 45),Z3491⟩,⟨⟨(R u68 Z590 68),(R (R Z6674 u46 46) u110 110),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1743,Z7713,Z1743,Z1743⟩,(R u60 (R u56 Z2684 56) 60),Z3776⟩,⟨⟨(R (R Z967 u67 67) u91 91),Z6985,(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨Z1962,(R (R (R (R Z7850 u46 46) u64 64) u110 110) u111 111),Z1962,Z1962⟩,(R u56 Z2878 56),(R (R (R (R Z4964 u15 15) u27 27) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z5454 u27 27) u91 91),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R (R Z7289 u46 46) u64 64) u110 110),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,(R Z2185 u110 110),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z6280 u46 46) u110 110),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1507,(R (R Z7487 u64 64) u111 111),Z1507,Z1507⟩,Z2499,Z3591⟩,⟨⟨(R u14 Z660 14),(R Z6747 u64 64),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R Z1790 u3 3),Z7739,(R Z1790 u3 3),(R Z1790 u3 3)⟩,(R u53 Z2735 53),Z3837⟩,⟨⟨(R u68 Z1004 68),Z7025,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z1998,(R u121 Z2930 121),(R (R Z5006 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5675,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1299,Z7356,Z1299,Z1299⟩,Z2225,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨⟨Z476,Z6350,Z476,Z476⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z7632 u64 64),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,Z2576,Z3647⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z6800,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u4 Z1834 4),(R Z7800 u111 111),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2753,Z3880⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),Z7070,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,Z2030,(R u60 (R u57 Z2948 57) 60),(R (R Z5049 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z306 u3 3) u15 15),Z5978,(R (R Z306 u3 3) u15 15),(R (R Z306 u3 3) u15 15)⟩,⟨Z1337,Z7417,Z1337,Z1337⟩,Z2270,Z3375⟩,⟨⟨(R u4 Z551 4),Z6526,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z7674 u46 46) u110 110),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,Z2645,Z3732⟩,⟨⟨(R (R Z885 u2 2) u22 22),(R (R (R Z6880 u46 46) u64 64) u110 110),(R (R Z885 u2 2) u22 22),(R (R Z885 u2 2) u22 22)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R (R Z7829 u46 46) u64 64) u110 110),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,(R u56 (R u53 Z2809 53) 56),(R (R Z4938 u15 15) u79 79)⟩,⟨⟨(R u86 Z1121 86),Z7118,(R u86 Z1121 86),(R u86 Z1121 86)⟩,Z2067,(R u60 (R u57 Z3002 57) 60),Z5228⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5356,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1161,(R (R Z7234 u46 46) u110 110),Z1161,Z1161⟩,(R Z2157 u46 46),(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u68 Z367 68),Z6186,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1476,(R Z7460 u64 64),Z1476,Z1476⟩,(R u45 Z2415 45),Z3503⟩,⟨⟨(R u45 (R u14 Z609 14) 45),(R (R Z6694 u46 46) u110 110),(R u45 (R u14 Z609 14) 45),(R u45 (R u14 Z609 14) 45)⟩,⟨Z1750,(R (R Z7719 u46 46) u110 110),Z1750,Z1750⟩,(R Z2716 u124 124),Z3784⟩,⟨⟨(R u4 Z973 4),(R Z6991 u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,(R Z1971 u110 110),(R (R u56 Z2885 56) u64 64),(R (R Z4972 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5480 u27 27) u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1211 86),(R (R Z7303 u46 46) u110 110),(R u86 Z1211 86),(R u86 Z1211 86)⟩,Z2189,Z3244⟩,⟨⟨(R u65 Z421 65),Z6298,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 (R u14 Z1516 14) 32),Z7576,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,(R (R Z2503 u110 110) u111 111),Z3613⟩,⟨⟨(R u14 Z669 14),Z6769,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1808,Z7757,Z1808,Z1808⟩,(R u117 Z2739 117),Z3860⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z7031 u46 46) u110 110) u111 111),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2007,(R u121 Z2934 121),(R (R Z5012 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5720,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1310,(R (R Z7379 u46 46) u110 110),Z1310,Z1310⟩,(R Z2237 u111 111),Z3321⟩,⟨⟨(R (R Z492 u66 66) u78 78),Z6426,(R (R Z492 u66 66) u78 78),(R (R Z492 u66 66) u78 78)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z7642 u64 64),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,Z2600,Z3675⟩,⟨⟨(R u1 Z817 1),(R (R Z6825 u46 46) u110 110),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1848 68),(R Z7805 u111 111),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2758 53),Z3884⟩,⟨⟨(R u86 Z1104 86),(R (R Z7078 u46 46) u110 110),(R u86 Z1104 86),(R u86 Z1104 86)⟩,(R u56 Z2040 56),(R u57 Z2952 57),Z5197⟩⟩,⟨⟨⟨(R (R Z332 u67 67) u79 79),(R (R Z6016 u46 46) u110 110),(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,⟨Z1394,(R (R Z7430 u46 46) u110 110),Z1394,Z1394⟩,Z2281,Z3390⟩,⟨⟨(R u4 Z560 4),Z6562,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1689 65),(R (R (R Z7684 u46 46) u64 64) u110 110),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2661,Z3738⟩,⟨⟨(R u86 Z897 86),(R Z6900 u64 64),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u117 Z1903 117),(R Z7836 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2820 53),(R (R Z4943 u15 15) u79 79)⟩,⟨⟨(R u86 Z1125 86),Z7131,(R u86 Z1125 86),(R u86 Z1125 86)⟩,(R Z2079 u120 120),(R u121 Z3037 121),Z5261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5419 u27 27) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1169,(R Z7245 u111 111),Z1169,Z1169⟩,Z2166,Z3197⟩,⟨⟨(R u68 Z377 68),(R (R Z6218 u46 46) u110 110),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1495,(R (R Z7475 u46 46) u110 110),Z1495,Z1495⟩,Z2461,Z3540⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z6712 u64 64),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R Z1762 u66 66),Z7725,(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R u53 Z2722 53),Z3806⟩,⟨⟨(R u4 Z982 4),Z7009,(R u4 Z982 4),(R u4 Z982 4)⟩,(R Z1975 u110 110),(R u57 Z2918 57),(R (R Z4991 u15 15) u79 79)⟩⟩,⟨⟨⟨Z175,Z5521,Z175,Z175⟩,⟨(R Z1256 u27 27),(R (R Z7328 u46 46) u110 110),(R Z1256 u27 27),(R Z1256 u27 27)⟩,Z2207,Z3259⟩,⟨⟨(R u65 Z428 65),Z6322,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u86 Z1535 86),Z7586,(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u57 (R u53 Z2518 53) 57),Z3632⟩,⟨⟨(R u14 Z771 14),Z6782,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R Z1816 u67 67),(R Z7766 u111 111),(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R u117 Z2743 117),Z3868⟩,⟨⟨Z1018,Z7042,Z1018,Z1018⟩,Z2016,(R u121 Z2940 121),(R (R Z5027 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u86 Z257 86),Z5802,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨Z1319,(R (R (R Z7392 u46 46) u110 110) u111 111),Z1319,Z1319⟩,Z2242,Z3341⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u27 27),Z6462,(R (R (R Z518 u3 3) u15 15) u27 27),(R (R (R Z518 u3 3) u15 15) u27 27)⟩,⟨(R u32 Z1614 32),Z7650,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2607,Z3691⟩,⟨⟨(R u1 Z828 1),(R Z6847 u64 64),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u68 Z1857 68),(R (R (R Z7812 u46 46) u110 110) u111 111),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2785 117),(R (R Z4925 u15 15) u79 79)⟩,⟨⟨(R u86 Z1110 86),Z7089,(R u86 Z1110 86),(R u86 Z1110 86)⟩,(R u56 Z2047 56),(R u121 Z2978 121),Z5206⟩⟩,⟨⟨⟨(R u4 Z339 4),Z6042,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z7438,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,(R Z2293 u124 124),Z3425⟩,⟨⟨(R u4 Z566 4),Z6634,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1703 65),(R Z7696 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u56 Z2667 56),Z3756⟩,⟨⟨(R Z914 u66 66),(R (R Z6928 u46 46) u110 110),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R Z1919 u109 109),(R Z7840 u111 111),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u117 Z2844 117),(R (R (R (R Z4952 u15 15) u27 27) u79 79) u91 91)⟩,⟨⟨Z1129,(R (R Z7148 u46 46) u110 110),Z1129,Z1129⟩,(R u57 Z2086 57),(R u60 Z3062 60),Z5298⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z5426 u27 27) u91 91),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1178,(R (R Z7279 u46 46) u110 110),Z1178,Z1178⟩,Z2178,(R Z3207 u110 110)⟩,⟨⟨Z387,Z6254,Z387,Z387⟩,⟨Z1500,(R Z7482 u64 64),Z1500,Z1500⟩,(R (R Z2477 u46 46) u64 64),Z3560⟩,⟨⟨(R u14 Z654 14),Z6732,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1782,(R (R (R Z7729 u46 46) u64 64) u110 110),Z1782,Z1782⟩,(R u53 Z2728 53),Z3828⟩,⟨⟨(R u4 Z989 4),(R (R Z7018 u46 46) u110 110),(R u4 Z989 4),(R u4 Z989 4)⟩,Z1982,(R u57 Z2926 57),(R (R Z4997 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5536,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1279 121),Z7344,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2217,Z3293⟩,⟨⟨Z440,(R (R Z6336 u46 46) u110 110),Z440,Z440⟩,⟨(R u32 Z1555 32),(R Z7604 u64 64),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3641⟩,⟨⟨(R u32 Z777 32),(R (R Z6789 u46 46) u110 110),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u4 Z1827 4),Z7789,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2748 117),Z3876⟩,⟨⟨(R u53 Z1043 53),Z7057,(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z2026,(R u121 Z2944 121),(R (R Z5040 u15 15) u79 79)⟩⟩,⟨⟨⟨Z281,Z5958,Z281,Z281⟩,⟨Z1328,Z7401,Z1328,Z1328⟩,(R u60 Z2256 60),Z3355⟩,⟨⟨(R (R Z543 u67 67) u91 91),(R (R Z6478 u46 46) u110 110),(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨(R u32 Z1623 32),Z7658,(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2613,Z3719⟩,⟨⟨(R u65 Z845 65),(R (R Z6870 u46 46) u110 110),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1863 68),(R Z7822 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 (R u86 Z2789 86) 117),(R (R Z4930 u15 15) u79 79)⟩,⟨⟨(R u86 Z1117 86),Z7107,(R u86 Z1117 86),(R u86 Z1117 86)⟩,Z2058,(R u121 Z2982 121),(R (R Z5217 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z346 4),Z6106,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z7443 u64 64),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,(R (R (R u45 Z2318 45) u46 46) u61 61),Z3456⟩,⟨⟨(R u68 Z583 68),(R (R Z6658 u46 46) u110 110),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1729,Z7703,Z1729,Z1729⟩,(R u60 (R u56 Z2677 56) 60),Z3760⟩,⟨⟨(R (R Z942 u3 3) u27 27),(R Z6970 u64 64),(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨(R Z1948 u46 46),(R (R (R Z7845 u46 46) u64 64) u110 110),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u117 Z2848 117),(R (R (R (R Z4957 u15 15) u27 27) u79 79) u91 91)⟩,⟨⟨Z1137,(R (R Z7163 u46 46) u110 110),Z1137,Z1137⟩,(R u121 Z2117 121),(R (R u60 Z3075 60) u64 64),(R (R Z5315 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5326 u27 27) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1154,(R (R Z7184 u46 46) u110 110),Z1154,Z1154⟩,Z2138,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z361 68),Z6162,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1470 u61 61),Z7455,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u45 Z2404 45),Z3495⟩,⟨⟨(R u68 Z592 68),(R Z6678 u111 111),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1744,(R (R Z7714 u46 46) u110 110),Z1744,Z1744⟩,Z2696,Z3778⟩,⟨⟨(R (R Z968 u67 67) u91 91),Z6986,(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,⟨Z1963,(R (R (R Z7851 u46 46) u64 64) u110 110),Z1963,Z1963⟩,(R (R u56 Z2880 56) u64 64),(R (R (R (R Z4965 u15 15) u27 27) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5463 u27 27) u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R Z7292 u64 64),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,Z2186,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u1 Z404 1),Z6286,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u14 Z1510 14),(R Z7488 u64 64),(R u14 Z1510 14),(R u14 Z1510 14)⟩,Z2500,Z3593⟩,⟨⟨(R u14 Z663 14),Z6749,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1797,Z7748,Z1797,Z1797⟩,(R (R u53 Z2736 53) u61 61),Z3854⟩,⟨⟨(R u68 Z1006 68),(R Z7026 u64 64),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2000,(R u121 Z2931 121),(R (R Z5007 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5693,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1300,(R (R Z7358 u46 46) u110 110),Z1300,Z1300⟩,Z2230,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨(R (R Z487 u66 66) u78 78),Z6378,(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,⟨(R (R Z1601 u91 91) u96 96),Z7637,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,Z2581,Z3649⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z6802 u46 46) u110 110),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u4 Z1836 4),Z7801,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u56 (R u53 Z2754 53) 56),Z3881⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),Z7071,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,(R u56 Z2033 56),(R u60 (R u57 Z2949 57) 60),(R (R Z5050 u15 15) u79 79)⟩⟩,⟨⟨⟨Z317,Z6002,Z317,Z317⟩,⟨Z1338,(R (R Z7419 u46 46) u110 110),Z1338,Z1338⟩,Z2272,Z3382⟩,⟨⟨(R u4 Z554 4),(R Z6530 u64 64),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z7678 u46 46) u110 110),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,Z2649,Z3733⟩,⟨⟨(R Z888 u2 2),Z6886,(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R (R Z7831 u64 64) u111 111),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,(R u56 (R u53 Z2810 53) 56),(R (R Z4940 u15 15) u79 79)⟩,⟨⟨(R u86 Z1122 86),Z7122,(R u86 Z1122 86),(R u86 Z1122 86)⟩,Z2071,(R u57 Z3011 57),Z5230⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z5373,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1163,Z7241,Z1163,Z1163⟩,(R Z2159 u46 46),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩,⟨⟨(R u68 Z371 68),Z6206,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1479,(R (R Z7464 u46 46) u110 110),Z1479,Z1479⟩,(R Z2426 u15 15),Z3505⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z6698 u46 46) u64 64) u110 110),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1755,(R Z7720 u111 111),Z1755,Z1755⟩,(R (R Z2717 u120 120) u124 124),Z3789⟩,⟨⟨(R u4 Z976 4),Z6995,(R u4 Z976 4),(R u4 Z976 4)⟩,(R Z1972 u110 110),(R u57 Z2914 57),(R (R Z4973 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5494 u27 27) u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z7304 u111 111),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,Z2194,Z3246⟩,⟨⟨(R u65 Z422 65),Z6302,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u14 Z1519 14),(R Z7577 u64 64),(R u14 Z1519 14),(R u14 Z1519 14)⟩,(R (R Z2504 u110 110) u111 111),Z3614⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R (R Z6775 u46 46) u110 110),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R Z1813 u67 67),(R (R Z7759 u46 46) u110 110),(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u117 Z2740 117),Z3861⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z7033 u46 46) u64 64) u110 110),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2009,(R u121 Z2936 121),(R (R Z5022 u15 15) u79 79)⟩⟩,⟨⟨⟨Z225,Z5754,Z225,Z225⟩,⟨Z1311,Z7381,Z1311,Z1311⟩,(R Z2238 u111 111),Z3331⟩,⟨⟨Z493,(R (R Z6434 u46 46) u110 110),Z493,Z493⟩,⟨(R u32 Z1609 32),Z7646,(R u32 Z1609 32),(R u32 Z1609 32)⟩,Z2601,Z3684⟩,⟨⟨(R u1 Z819 1),Z6833,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u68 Z1851 68),Z7806,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2759 53),(R (R Z4921 u15 15) u79 79)⟩,⟨⟨(R u86 Z1105 86),Z7080,(R u86 Z1105 86),(R u86 Z1105 86)⟩,(R u56 Z2042 56),(R u57 Z2953 57),Z5199⟩⟩,⟨⟨⟨(R (R Z333 u67 67) u79 79),(R Z6018 u111 111),(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,⟨(R u32 Z1406 32),Z7432,(R u32 Z1406 32),(R u32 Z1406 32)⟩,(R Z2289 u124 124),Z3417⟩,⟨⟨(R u4 Z561 4),(R (R Z6588 u46 46) u110 110),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1692 65),(R (R Z7686 u64 64) u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2663,Z3739⟩,⟨⟨(R u86 Z901 86),(R (R Z6913 u46 46) u110 110),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u117 Z1907 117),(R (R (R Z7837 u46 46) u110 110) u111 111),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2821 53),(R (R Z4945 u15 15) u79 79)⟩,⟨⟨(R u86 Z1126 86),(R (R Z7133 u46 46) u110 110),(R u86 Z1126 86),(R u86 Z1126 86)⟩,(R Z2080 u120 120),(R u121 Z3039 121),Z5263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5420 u27 27) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1172,(R Z7247 u64 64),Z1172,Z1172⟩,Z2171,Z3199⟩,⟨⟨(R u68 Z378 68),(R Z6222 u111 111),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1497,(R Z7476 u111 111),Z1497,Z1497⟩,Z2463,Z3553⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z6716,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1763 u66 66),(R Z7726 u64 64),(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R u53 Z2724 53),Z3823⟩,⟨⟨(R u4 Z984 4),Z7010,(R u4 Z984 4),(R u4 Z984 4)⟩,(R Z1976 u110 110),(R u57 Z2920 57),(R (R Z4993 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5525,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1268 121),(R (R Z7339 u46 46) u110 110),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2210,(R Z3260 u111 111)⟩,⟨⟨(R u65 Z430 65),Z6326,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u86 Z1544 86),(R Z7587 u64 64),(R u86 Z1544 86),(R u86 Z1544 86)⟩,(R u57 (R u53 Z2524 53) 57),Z3633⟩,⟨⟨(R u32 (R u14 Z772 14) 32),Z6783,(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,⟨Z1818,(R (R Z7783 u46 46) u110 110),Z1818,Z1818⟩,(R u117 Z2744 117),Z3873⟩,⟨⟨(R u53 Z1036 53),Z7044,(R u53 Z1036 53),(R u53 Z1036 53)⟩,Z2022,(R u121 Z2941 121),(R (R Z5028 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u86 Z264 86),Z5838,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1320,(R (R Z7393 u46 46) u110 110),Z1320,Z1320⟩,(R u60 Z2245 60),Z3351⟩,⟨⟨Z523,Z6466,Z523,Z523⟩,⟨(R u32 Z1617 32),(R Z7651 u64 64),(R u32 Z1617 32),(R u32 Z1617 32)⟩,Z2608,Z3696⟩,⟨⟨Z833,(R (R Z6852 u46 46) u110 110),Z833,Z833⟩,⟨(R u68 Z1859 68),(R (R (R Z7814 u46 46) u64 64) u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 (R u86 Z2786 86) 117),(R (R Z4926 u15 15) u79 79)⟩,⟨⟨(R u86 Z1113 86),(R (R Z7091 u46 46) u110 110),(R u86 Z1113 86),(R u86 Z1113 86)⟩,(R u56 Z2050 56),(R u121 Z2979 121),(R (R Z5208 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z340 4),Z6054,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u60 (R u32 Z1413 32) 60),Z7439,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,(R Z2294 u124 124),Z3427⟩,⟨⟨(R u68 Z574 68),(R (R Z6638 u46 46) u110 110),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1712,Z7699,Z1712,Z1712⟩,(R u60 Z2668 60),Z3757⟩,⟨⟨Z917,Z6934,Z917,Z917⟩,⟨Z1924,(R (R Z7841 u64 64) u111 111),Z1924,Z1924⟩,(R u117 Z2845 117),(R (R (R (R Z4954 u15 15) u27 27) u79 79) u91 91)⟩,⟨⟨Z1130,(R (R Z7154 u46 46) u110 110),Z1130,Z1130⟩,(R u57 (R u45 Z2089 45) 57),(R u60 Z3072 60),Z5301⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R (R Z5430 u27 27) u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1179,(R (R Z7283 u46 46) u110 110),Z1179,Z1179⟩,Z2182,(R Z3208 u110 110)⟩,⟨⟨(R u1 Z389 1),Z6270,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1501 32),(R (R (R Z7483 u46 46) u110 110) u111 111),(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R (R Z2480 u46 46) u64 64),Z3564⟩,⟨⟨(R u14 Z655 14),Z6733,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R Z1787 u3 3),(R (R Z7731 u64 64) u111 111),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u53 Z2729 53),Z3829⟩,⟨⟨(R u4 Z990 4),(R Z7019 u111 111),(R u4 Z990 4),(R u4 Z990 4)⟩,Z1984,(R u57 Z2927 57),(R (R Z5002 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5553,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1280 121),Z7347,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2219,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R u14 Z453 14),(R Z6338 u111 111),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u32 Z1557 32),(R Z7615 u111 111),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3642⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z6790 u111 111),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u4 Z1828 4),(R (R Z7792 u46 46) u110 110),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2749 117),Z3877⟩,⟨⟨(R Z1044 u22 22),Z7058,(R Z1044 u22 22),(R Z1044 u22 22)⟩,(R Z2027 u111 111),(R u121 Z2945 121),(R (R Z5041 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),Z5962,(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,⟨Z1331,Z7405,Z1331,Z1331⟩,(R u60 Z2258 60),Z3357⟩,⟨⟨(R (R (R Z544 u67 67) u79 79) u91 91),Z6486,(R (R (R Z544 u67 67) u79 79) u91 91),(R (R (R Z544 u67 67) u79 79) u91 91)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z7659 u64 64),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,Z2623,Z3725⟩,⟨⟨(R u65 Z851 65),(R (R Z6874 u46 46) u110 110),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1864 68),(R Z7826 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2806,(R (R Z4932 u15 15) u79 79)⟩,⟨⟨(R u86 Z1118 86),Z7109,(R u86 Z1118 86),(R u86 Z1118 86)⟩,Z2060,Z2999,Z5223⟩⟩,⟨⟨⟨(R u4 Z347 4),Z6122,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z7447,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,(R (R (R u45 Z2320 45) u46 46) u61 61),Z3483⟩,⟨⟨(R u68 Z586 68),(R Z6662 u111 111),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1734 u2 2),(R Z7704 u64 64),(R Z1734 u2 2),(R Z1734 u2 2)⟩,(R u56 Z2678 56),Z3761⟩,⟨⟨Z956,Z6976,Z956,Z956⟩,⟨Z1951,(R (R Z7847 u64 64) u111 111),Z1951,Z1951⟩,(R u56 Z2866 56),(R (R (R (R Z4959 u15 15) u27 27) u79 79) u91 91)⟩,⟨⟨Z1146,(R (R (R Z7167 u46 46) u110 110) u111 111),Z1146,Z1146⟩,(R u121 Z2119 121),(R (R u60 Z3077 60) u64 64),(R (R Z5316 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5335,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1157,Z7191,Z1157,Z1157⟩,Z2140,Z3158⟩,⟨⟨(R u68 Z365 68),Z6174,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1471 u61 61),(R (R Z7457 u46 46) u110 110),(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R u45 Z2412 45),Z3498⟩,⟨⟨Z599,(R Z6686 u64 64),Z599,Z599⟩,⟨Z1746,(R Z7715 u111 111),Z1746,Z1746⟩,(R (R Z2713 u120 120) u124 124),Z3780⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R (R Z6988 u46 46) u110 110),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1966,(R (R Z7852 u64 64) u111 111),Z1966,Z1966⟩,(R (R u56 Z2881 56) u64 64),(R (R Z4967 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5472 u27 27) u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z7296,(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,(R Z2187 u110 110),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z6290 u64 64),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z7550,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,(R (R Z2501 u110 110) u111 111),Z3595⟩,⟨⟨(R u14 Z664 14),(R (R Z6760 u46 46) u110 110),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1803,(R (R Z7750 u46 46) u110 110),Z1803,Z1803⟩,(R u117 Z2737 117),Z3858⟩,⟨⟨(R u68 Z1008 68),(R Z7028 u111 111),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2001,(R u121 Z2932 121),(R (R Z5010 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5696,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1302,(R (R Z7366 u46 46) u110 110),Z1302,Z1302⟩,Z2235,Z3317⟩,⟨⟨(R (R Z488 u66 66) u78 78),(R (R Z6386 u46 46) u110 110),(R (R Z488 u66 66) u78 78),(R (R Z488 u66 66) u78 78)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R Z7639 u46 46) u110 110),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,Z2582,Z3651⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z6814 u46 46) u110 110),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u4 Z1837 4),(R Z7802 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u56 (R u53 Z2755 53) 56),Z3882⟩,⟨⟨(R u117 Z1064 117),Z7072,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u56 Z2036 56),(R u60 (R u57 Z2950 57) 60),(R (R Z5056 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),Z6006,(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨Z1339,Z7424,Z1339,Z1339⟩,Z2275,Z3385⟩,⟨⟨(R u4 Z555 4),Z6546,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1659,(R (R (R Z7682 u46 46) u110 110) u111 111),Z1659,Z1659⟩,Z2658,Z3735⟩,⟨⟨(R (R Z890 u2 2) u22 22),(R (R Z6897 u46 46) u110 110),(R (R Z890 u2 2) u22 22),(R (R Z890 u2 2) u22 22)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R (R Z7833 u46 46) u110 110),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,(R u53 Z2817 53),(R (R Z4941 u15 15) u79 79)⟩,⟨⟨(R u86 Z1123 86),(R (R Z7124 u46 46) u110 110),(R u86 Z1123 86),(R u86 Z1123 86)⟩,(R Z2077 u120 120),(R u57 Z3013 57),Z5247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5397,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1164,Z7243,Z1164,Z1164⟩,(R Z2161 u46 46),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u68 Z372 68),Z6210,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1481,Z7468,Z1481,Z1481⟩,Z2454,Z3517⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z6700 u46 46) u64 64) u110 110),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R Z1760 u66 66),(R (R Z7723 u46 46) u110 110),(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R (R Z2718 u120 120) u124 124),Z3792⟩,⟨⟨(R u4 Z978 4),(R (R Z6997 u46 46) u110 110),(R u4 Z978 4),(R u4 Z978 4)⟩,Z1973,(R u57 Z2916 57),(R (R Z4977 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5498 u27 27) u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1235,Z7305,Z1235,Z1235⟩,Z2196,Z3255⟩,⟨⟨(R u65 Z424 65),Z6306,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u86 Z1531 86),Z7582,(R u86 Z1531 86),(R u86 Z1531 86)⟩,(R Z2506 u110 110),Z3619⟩,⟨⟨Z758,Z6779,Z758,Z758⟩,⟨(R Z1814 u67 67),(R (R Z7764 u46 46) u110 110),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u117 Z2741 117),Z3862⟩,⟨⟨(R u68 Z1015 68),(R (R Z7035 u64 64) u111 111),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2010,(R u121 Z2937 121),(R (R Z5023 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u14 Z243 14),Z5755,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1315,(R (R Z7384 u46 46) u110 110),Z1315,Z1315⟩,(R Z2240 u111 111),Z3337⟩,⟨⟨(R (R (R Z514 u3 3) u15 15) u27 27),Z6442,(R (R (R Z514 u3 3) u15 15) u27 27),(R (R (R Z514 u3 3) u15 15) u27 27)⟩,⟨(R u32 Z1611 32),(R (R Z7648 u46 46) u110 110),(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2602,Z3689⟩,⟨⟨(R u1 Z823 1),(R (R Z6835 u46 46) u110 110),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1853 68),Z7810,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2761 53),(R (R (R (R Z4922 u15 15) u27 27) u79 79) u91 91)⟩,⟨⟨(R u86 Z1107 86),(R Z7081 u64 64),(R u86 Z1107 86),(R u86 Z1107 86)⟩,(R u56 Z2044 56),(R u57 Z2954 57),Z5202⟩⟩,⟨⟨⟨Z334,Z6022,Z334,Z334⟩,⟨(R u60 (R u32 Z1407 32) 60),(R Z7433 u64 64),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,(R Z2291 u124 124),Z3422⟩,⟨⟨(R u4 Z563 4),(R (R Z6614 u46 46) u110 110),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1698 65),Z7691,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2665,Z3750⟩,⟨⟨(R u86 Z903 86),(R Z6914 u111 111),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u117 Z1909 117),(R (R Z7838 u46 46) u110 110),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2822 53),(R (R Z4947 u15 15) u79 79)⟩,⟨⟨(R u86 Z1127 86),(R Z7136 u64 64),(R u86 Z1127 86),(R u86 Z1127 86)⟩,(R Z2081 u120 120),(R u60 Z3060 60),Z5266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5424 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1175,(R (R Z7253 u46 46) u110 110),Z1175,Z1175⟩,Z2176,(R Z3205 u110 110)⟩,⟨⟨(R u68 Z379 68),Z6226,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1498,Z7477,Z1498,Z1498⟩,Z2472,Z3557⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z6725,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R Z1764 u66 66),(R (R (R Z7727 u46 46) u110 110) u111 111),(R Z1764 u66 66),(R Z1764 u66 66)⟩,(R u53 Z2725 53),Z3826⟩,⟨⟨(R u4 Z986 4),(R Z7013 u111 111),(R u4 Z986 4),(R u4 Z986 4)⟩,Z1977,(R u57 Z2921 57),(R (R Z4995 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5526,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1270 121),Z7341,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2213,(R Z3261 u111 111)⟩,⟨⟨(R u65 Z431 65),Z6330,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1549 u78 78) u96 96),Z7591,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u57 (R u53 Z2525 53) 57),Z3635⟩,⟨⟨(R u14 Z773 14),Z6786,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u4 Z1822 4),Z7785,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2745 117),Z3874⟩,⟨⟨(R u53 Z1038 53),(R (R Z7049 u46 46) u110 110),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R Z2024 u111 111),(R u121 Z2942 121),(R (R Z5036 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u86 Z270 86),Z5855,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1322,(R (R (R Z7394 u46 46) u64 64) u110 110),Z1322,Z1322⟩,(R u60 Z2248 60),Z3352⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),Z6470,(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,⟨(R u32 Z1618 32),Z7655,(R u32 Z1618 32),(R u32 Z1618 32)⟩,Z2609,Z3710⟩,⟨⟨(R u65 Z840 65),(R (R Z6859 u46 46) u110 110),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1860 68),(R (R Z7819 u46 46) u110 110),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2787 117),(R (R Z4927 u15 15) u79 79)⟩,⟨⟨(R u86 Z1114 86),Z7093,(R u86 Z1114 86),(R u86 Z1114 86)⟩,Z2052,(R u121 Z2980 121),(R (R Z5210 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z341 4),Z6078,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z7440 u46 46) u110 110),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R u45 Z2310 45),Z3428⟩,⟨⟨(R u68 Z577 68),(R Z6642 u111 111),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1714,(R (R Z7701 u46 46) u110 110),Z1714,Z1714⟩,(R u60 (R u56 Z2671 56) 60),Z3758⟩,⟨⟨(R (R Z938 u3 3) u27 27),Z6940,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨Z1937,(R Z7842 u64 64),Z1937,Z1937⟩,(R u117 Z2846 117),(R (R (R (R Z4955 u15 15) u27 27) u79 79) u91 91)⟩,⟨⟨Z1134,Z7156,Z1134,Z1134⟩,(R u57 (R u45 Z2095 45) 57),(R (R u60 Z3073 60) u64 64),Z5305⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z5445 u27 27) u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1180,Z7285,Z1180,Z1180⟩,(R Z2183 u110 110),(R Z3209 u110 110)⟩,⟨⟨(R u1 Z392 1),Z6274,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R (R Z7484 u46 46) u110 110),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,Z2497,Z3566⟩,⟨⟨(R u14 Z657 14),Z6738,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1788 u3 3),(R Z7732 u64 64),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u53 Z2731 53),Z3830⟩,⟨⟨(R u68 Z999 68),(R Z7021 u64 64),(R u68 Z999 68),(R u68 Z999 68)⟩,Z1986,(R u57 Z2928 57),(R (R Z5003 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5572,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1282 u91 91),(R (R Z7349 u46 46) u110 110),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2223,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨(R u14 Z459 14),Z6342,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u32 Z1562 32),(R Z7626 u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u121 (R u117 Z2551 117) 121),Z3644⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z6791,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1831 4),(R (R Z7795 u64 64) u111 111),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2751 117),Z3878⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R (R Z7064 u46 46) u110 110),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,(R Z2028 u111 111),Z2946,(R (R Z5042 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),Z5966,(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,⟨Z1335,(R (R Z7407 u46 46) u110 110),Z1335,Z1335⟩,Z2264,Z3359⟩,⟨⟨Z546,Z6510,Z546,Z546⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z7663 u46 46) u110 110),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,Z2634,Z3727⟩,⟨⟨Z859,(R (R (R Z6878 u46 46) u110 110) u111 111),Z859,Z859⟩,⟨Z1871,(R (R (R Z7827 u46 46) u110 110) u111 111),Z1871,Z1871⟩,(R u56 (R u53 Z2807 53) 56),(R (R Z4935 u15 15) u79 79)⟩,⟨⟨(R u86 Z1119 86),(R (R Z7114 u46 46) u110 110),(R u86 Z1119 86),(R u86 Z1119 86)⟩,Z2061,(R u60 (R u57 Z3000 57) 60),Z5224⟩⟩,⟨⟨⟨(R u4 Z351 4),Z6130,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z7449 u46 46) u110 110),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R (R u45 Z2321 45) u61 61),Z3488⟩,⟨⟨(R u68 Z587 68),Z6666,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1735 u2 2),(R (R Z7708 u46 46) u110 110),(R Z1735 u2 2),(R Z1735 u2 2)⟩,(R u60 Z2681 60),Z3762⟩,⟨⟨(R (R Z964 u67 67) u91 91),(R (R Z6978 u46 46) u110 110),(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,⟨Z1954,(R Z7848 u64 64),Z1954,Z1954⟩,(R u56 Z2871 56),(R (R (R (R Z4960 u15 15) u27 27) u79 79) u91 91)⟩,⟨⟨Z1151,(R (R Z7168 u46 46) u110 110),Z1151,Z1151⟩,(R u121 Z2123 121),(R (R u60 Z3078 60) u64 64),(R (R Z5317 u27 27) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19327 ok19327)
