import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s38497 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3211601) (lf 1153018272636338212) (lf 90119)) (node (lf 11745452171) (lf 954876376337989660) (lf 11745452171) (lf 11745452171)) (node (lf 6107521035) (lf 1035940071327170636) (lf 6107521035) (lf 6107521035)) (node (lf 15638003880) (lf 7674638245168773726220) (lf 15638003880) (lf 15638003880))) (node (node (lf 13624270987) (lf 3424633) (lf 120960239206480) (lf 13624270987)) (node (lf 3288719401) (lf 9371783753541599313964) (lf 3288719401) (lf 3288719401)) (node (lf 101553901283135817486237712) (lf 7517012058) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992464) (lf 1153030365788028942) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 29139004497941) (lf 1144009971790233646) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716906541208) (lf 9298113871936450363438) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311441748119) (lf 1022413882771505178) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224719037) (lf 891800697216483350) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 157236471218190) (lf 139646903238756) (lf 157236471218190) (lf 157236471218190)) (node (lf 21475328048) (lf 918836585276473402) (lf 21475328048) (lf 21475328048)) (node (lf 14967054497) (lf 120958896332860) (lf 14967054497) (lf 14967054497)) (node (lf 3408159) (lf 140752253567002) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3178841) (lf 990895283255083046) (lf 1597587)) (node (lf 97318390292621) (lf 117654455762972) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 963883577471844430) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941707) (lf 999920072951316492) (lf 1941707) (lf 1941707))) (node (node (lf 7527046280383705464964) (lf 3408255) (lf 140752253845564) (lf 7527046280383705464964)) (node (lf 97318323159184) (lf 954857685714108460) (lf 97318323159184) (lf 97318323159184)) (node (lf 6107586627) (lf 9372081023002843512934) (lf 6107586627) (lf 6107586627)) (node (lf 2023651) (lf 1153006176934510612) (lf 2023651) (lf 2023651))) (node (node (lf 83573018345606) (lf 102263507681338) (lf 83573018345606) (lf 83573018345606)) (node (lf 105015911276715) (lf 1135002771931398190) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076770979996205891734) (lf 124807187529788) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884832075870) (lf 140749837615126) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 88253503491431971867082756) (lf 94564040146972) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115943860034904068) (lf 954865383100809274) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1153043565163249824) (lf 1022435876628267088) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 3359023) (lf 140749300826160) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1237127) (lf 3391845) (lf 140750240481328) (lf 1237127)) (node (lf 8707655931444491223180) (lf 1144040757645852700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 8486466160781729382484) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194605) (lf 1153006176531857422) (lf 7584194605) (lf 7584194605))) (node (node (lf 1140973581) (lf 9060614172) (lf 8191327255104513048646) (lf 1140973581)) (node (lf 33538661720085) (lf 1144008871808630828) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311307530437) (lf 936826794463068174) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389566549) (lf 990888684977258516) (lf 8389566549) (lf 8389566549))) (node (node (lf 14563942553) (lf 963883578881130574) (lf 14563942553) (lf 14563942553)) (node (lf 33539064438813) (lf 918833287546896436) (lf 33539064438813) (lf 33539064438813)) (node (lf 12765696389844703002650) (lf 140752723410980) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162371) (lf 104464343318554) (lf 3162371) (lf 3162371))) (node (node (lf 1035920284480454790) (lf 1135002771930857500) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127007486173379) (lf 1135009369001066554) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273252903) (lf 140753058463843) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522871) (lf 14765506720) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1253521) (lf 3375473) (lf 972880885953790012) (lf 1253521)) (node (lf 105015240155303) (lf 7527082324569524437036) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609439662223) (lf 1144030862041284692) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523735143) (lf 1153018271159943182) (lf 8523735143) (lf 8523735143))) (node (node (lf 7674638256168252850316) (lf 94564711235591) (lf 1153049062452035672) (lf 7674638256168252850316)) (node (lf 134702591025301) (lf 837765194242801710) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406036) (lf 124809334915092) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 206715971502168) (lf 999920073488187412) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 15944730714125) (lf 117656670388310) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916332548268) (lf 98963563429940) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825364418639) (lf 1044959919931719728) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195149) (lf 999900282681540634) (lf 3195149) (lf 3195149))) (node (node (lf 15637749925) (lf 963872580610506780) (lf 15637749925) (lf 15637749925)) (node (lf 7047159881) (lf 954875277229064268) (lf 7047159881) (lf 7047159881)) (node (lf 7047274597) (lf 720660612170072076) (lf 7047274597) (lf 7047274597)) (node (lf 3227973) (lf 999913477223727184) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548875) (lf 3375445) (lf 1044936279626416164) (lf 548875)) (node (lf 26941055131685) (lf 1035941170838618140) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198019) (lf 9371981929517390020684) (lf 13893198019) (lf 13893198019)) (node (lf 892971) (lf 1153018271025725452) (lf 892971) (lf 892971))) (node (node (lf 1155085) (lf 3539321) (lf 999917876880851032) (lf 1155085)) (node (lf 62125695688721) (lf 918828888023990316) (lf 62125695688721) (lf 62125695688721)) (node (lf 14027448525) (lf 1135033558256894042) (lf 14027448525) (lf 14027448525)) (node (lf 958563) (lf 999920073085534222) (lf 958563) (lf 958563))) (node (node (lf 83417800140907063963435012) (lf 963869285229969460) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 32439015923739) (lf 963865985285799982) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311441649815) (lf 1022431474957811738) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664527069) (lf 999887088273571862) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 2617548835) (lf 138547391594608) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 7822347331036307374138) (lf 14161584323) (lf 14161584323)) (node (lf 14832836817) (lf 140750105632828) (lf 14832836817) (lf 14832836817)) (node (lf 3178789) (lf 846766900637040676) (lf 3178789) (lf 3178789)))) (node (node (node (lf 172037) (lf 3342681) (lf 846777896827060272) (lf 172037)) (node (lf 103915728511141) (lf 1144031961552699420) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 1035941170838716494) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958091) (lf 1153049057351761932) (lf 1958091) (lf 1958091))) (node (node (lf 5301739535) (lf 3539327) (lf 122060556189790) (lf 5301739535)) (node (lf 483379) (lf 963864884297777196) (lf 483379) (lf 483379)) (node (lf 14295916691) (lf 101164465807372) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 104464343269396) (lf 2056403) (lf 2056403))) (node (node (lf 117657878806662) (lf 927853682350473292) (lf 117657878806662) (lf 117657878806662)) (node (lf 9224227824150620029082) (lf 7600896326860307644468) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973401685) (lf 124807724400708) (lf 5973401685) (lf 5973401685)) (node (lf 141304358887647) (lf 140750240268310) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6641602578041397330052) (lf 1135001672419213340) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 918844288368394372) (lf 963872581550260282) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859683) (lf 140752723771472) (lf 1859683) (lf 1859683)) (node (lf 3522863) (lf 14765457568) (lf 3522863) (lf 3522863)))) (node (node (node (lf 598023) (lf 3539301) (lf 990906279042613296) (lf 598023)) (node (lf 1433647) (lf 6641611587432091074604) (lf 1433647) (lf 1433647)) (node (lf 52232238784527) (lf 116554944168020) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389501005) (lf 104464343220238) (lf 8389501005) (lf 8389501005))) (node (node (lf 5435957261) (lf 139646432673799) (lf 140752253927494) (lf 5435957261)) (node (lf 93091568025196665124454420) (lf 1144008871808729132) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 117112149942421) (lf 1044959917650018318) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852433461) (lf 882806691967041556) (lf 7852433461) (lf 7852433461))) (node (node (lf 3959660571) (lf 113258624057422) (lf 3959660571) (lf 3959660571)) (node (lf 4094074909) (lf 927840486801653812) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 1022435873809694758) (lf 14832804045) (lf 14832804045)) (node (lf 3416479) (lf 999887088542007322) (lf 3416479) (lf 3416479))) (node (node (lf 2751782949) (lf 927840484519739420) (lf 2751782949) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 9371981919621785370682) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777095) (lf 7674485122781442850828) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473723) (lf 936856485370658884) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646745) (lf 3482023) (lf 140750106329148) (lf 1646745)) (node (lf 105015105904783) (lf 810742498443296812) (lf 105015105904783) (lf 105015105904783)) (node (lf 8191291231262545068174) (lf 1135024762163773526) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735087) (lf 120958628249614) (lf 8523735087) (lf 8523735087))) (node (node (lf 10134659219) (lf 810743599364210734) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 9297996778346138517550) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 140752723279892) (lf 1761367) (lf 1761367)) (node (lf 1007675) (lf 1153049057888632852) (lf 1007675) (lf 1007675))) (node (node (lf 10478020865789331144716) (lf 1135024762163740677) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 138551150149804) (lf 98963563511860) (lf 138551150149804) (lf 138551150149804)) (node (lf 12913288357382577635406) (lf 103366441852988) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3162383) (lf 1153024869035114522) (lf 3162383) (lf 3162383))) (node (node (lf 1400875) (lf 102262098051100) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 9298113888429124780108) (lf 15638012103) (lf 15638012103)) (node (lf 7047274537) (lf 846764700271607820) (lf 7047274537) (lf 7047274537)) (node (lf 3211591) (lf 1044953871544025176) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1153043561404153892) (lf 1335429)) (node (lf 26941055082509) (lf 963886874261880860) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 7896161339924160348238) (lf 44535388921869) (lf 44535388921869)) (node (lf 909355) (lf 936849886958714892) (lf 909355) (lf 909355))) (node (node (lf 42334217805837) (lf 3391869) (lf 17181671608) (lf 42334217805837)) (node (lf 91882494582086001678942224) (lf 9298077842039919706156) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027432081) (lf 126451354222692) (lf 14027432081) (lf 14027432081)) (node (lf 811059) (lf 720658413683654676) (lf 811059) (lf 811059))) (node (node (lf 117110136316053) (lf 98964972896308) (lf 117110136316053) (lf 117110136316053)) (node (lf 94905178115550791936065562) (lf 95665028546606) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 118211661586583) (lf 140752723329050) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345131196) (lf 8191147084731138834454) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12013838499) (lf 1144052852273938439) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 8486430117691059191866) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832771233) (lf 124809335308356) (lf 14832771233) (lf 14832771233)) (node (lf 3162407) (lf 101166882226224) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1220741) (lf 3473755) (lf 120958628528176) (lf 1220741)) (node (lf 130304812916909) (lf 138546787336220) (lf 130304812916909) (lf 130304812916909)) (node (lf 121509793800333) (lf 113257214672974) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056395) (lf 720658413281001486) (lf 2056395) (lf 2056395))) (node (node (lf 113811198713999) (lf 102263507337244) (lf 140753059168360) (lf 113811198713999)) (node (lf 12148170915) (lf 9371909854331165917228) (lf 12148170915) (lf 12148170915)) (node (lf 1744981) (lf 124809334849548) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 999887088139354132) (lf 1728691) (lf 1728691))) (node (node (lf 10268893333) (lf 1035940073407561804) (lf 10268893333) (lf 10268893333)) (node (lf 1548349) (lf 837768493448773684) (lf 1548349) (lf 1548349)) (node (lf 14564384981) (lf 15235514528) (lf 14564384981) (lf 14564384981)) (node (lf 140203773386943) (lf 1153040261929697302) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 810742502202318980) (lf 918829986595848220) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1630279) (lf 9371909862027747311674) (lf 1630279) (lf 1630279)) (node (lf 1859779) (lf 122060555444318) (lf 1859779) (lf 1859779)) (node (lf 3424565) (lf 104466222415932) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1187975) (lf 3457383) (lf 999920075367235632) (lf 1187975)) (node (lf 25841409253391) (lf 7822203208151649861676) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465358) (lf 1035944469373681748) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484269) (lf 1044923084010487822) (lf 16980484269) (lf 16980484269))) (node (node (lf 11879456911) (lf 783720896249823239) (lf 1153040265822011472) (lf 11879456911)) (node (lf 101716973740181) (lf 810743596478529582) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307415701) (lf 1022408384810631188) (lf 119311307415701) (lf 119311307415701)) (node (lf 138554908508340) (lf 140749837598740) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 6107127819) (lf 116557158760532) (lf 6107127819) (lf 6107127819)) (node (lf 8389107741) (lf 954862083760619572) (lf 8389107741) (lf 8389107741)) (node (lf 138553297895628) (lf 101166881726512) (lf 138553297895628) (lf 138553297895628)) (node (lf 3383707) (lf 6936768489915630878746) (lf 3383707) (lf 3383707))) (node (node (lf 7046766629) (lf 98962757812252) (lf 7046766629) (lf 7046766629)) (node (lf 5436416071) (lf 7822347340931912024140) (lf 5436416071) (lf 5436416071)) (node (lf 135805189808295) (lf 828743704692031500) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375425) (lf 1044942876427747396) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1812045835) (lf 3391859) (lf 17181425848) (lf 1812045835)) (node (lf 8781505959783715651750) (lf 7600896322462261133356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092016033906830) (lf 1135024762163855446) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 990895281644470286) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403111059) (lf 954858787440328750) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424645268) (lf 918829989012013102) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 138001461198870) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072701) (lf 7969687076654419230742) (lf 2072701) (lf 2072701))) (node (node (lf 10478020865789331144716) (lf 7516930053) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17047216314) (lf 9298194940028278063156) (lf 17047216314) (lf 17047216314)) (node (lf 140202699579599) (lf 15235514552) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326229) (lf 140750240301082) (lf 3326229) (lf 3326229))) (node (node (lf 3959808043) (lf 954875276826345500) (lf 3959808043) (lf 3959808043)) (node (lf 14564335817) (lf 8486466156383682871372) (lf 14564335817) (lf 14564335817)) (node (lf 7047258153) (lf 120957017620492) (lf 7047258153) (lf 7047258153)) (node (lf 3440973) (lf 17181671584) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 104465954029606) (lf 1204363)) (node (lf 90673421238059478307651596) (lf 116555749425180) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124496039062568972) (lf 9371900865823608832078) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 614443) (lf 8191201122429109239820) (lf 614443) (lf 614443))) (node (node (lf 112711552835723) (lf 3506557) (lf 7969930291925018607676) (lf 112711552835723)) (node (lf 97318457409704) (lf 927836087949836332) (lf 97318457409704) (lf 97318457409704)) (node (lf 6107603027) (lf 139646433362020) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 1153003977911222292) (lf 2056437) (lf 2056437))) (node (node (lf 954862087250813060) (lf 1144013270325116980) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105016045559963) (lf 95665028628526) (lf 105016045559963) (lf 105016045559963)) (node (lf 135804116066455) (lf 124806382223408) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089087) (lf 972878684648833046) (lf 2089087) (lf 2089087))) (node (node (lf 55528894275619) (lf 918828887084204060) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042054213) (lf 7896161328929044070458) (lf 55531042054213) (lf 55531042054213)) (node (lf 17248755873) (lf 124809335324742) (lf 17248755873) (lf 17248755873)) (node (lf 3440941) (lf 936845490254381104) (lf 3440941) (lf 3440941)))) (node (node (node (lf 188423) (lf 3277151) (lf 990895283926171696) (lf 188423)) (node (lf 130303739076749) (lf 138546787418140) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 1135020364117442638) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 720660612304289806) (lf 1941613) (lf 1941613))) (node (node (lf 7600842263877932630150) (lf 8926298140) (lf 140752253911108) (lf 7600842263877932630150)) (node (lf 837768498751226002) (lf 1144008871808548908) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48933972254741) (lf 124805308334094) (lf 48933972254741) (lf 48933972254741)) (node (lf 958565) (lf 6936714443421567451156) (lf 958565) (lf 958565))) (node (node (lf 10805780629) (lf 1135019265209892940) (lf 10805780629) (lf 10805780629)) (node (lf 8389107771) (lf 7822338320538517733428) (lf 8389107771) (lf 8389107771)) (node (lf 14564368537) (lf 1022408385884373028) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099197104318) (lf 1153049058022850582) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 127005338443943) (lf 95663551791132) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 1135009369000984634) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280644) (lf 17181728988) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408183) (lf 1044938478381236284) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1187973) (lf 3391851) (lf 1153049059767681072) (lf 1187973)) (node (lf 11142328842871013425166) (lf 783720900679024684) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 114912858267791) (lf 1035944470044786772) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211047) (lf 7674593210272011567118) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940557) (lf 837764092583575559) (lf 1153049061915164752) (lf 14026940557)) (node (lf 103916265447589) (lf 7527109347266800336942) (lf 103916265447589) (lf 103916265447589)) (node (lf 134705007206549) (lf 1022420479438716948) (lf 134705007206549) (lf 134705007206549)) (node (lf 206715971502168) (lf 1153024868632461332) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 12483518610) (lf 1135023663256404052) (lf 12483518610) (lf 12483518610)) (node (lf 103916399665325) (lf 963869282344288308) (lf 103916399665325) (lf 103916399665325)) (node (lf 6376087639) (lf 1022431476434206768) (lf 6376087639) (lf 6376087639)) (node (lf 3260681) (lf 1153018271965249562) (lf 3260681) (lf 3260681))) (node (node (lf 12416524455) (lf 1144013269854748700) (lf 12416524455) (lf 12416524455)) (node (lf 5973286981) (lf 927853680941187148) (lf 5973286981) (lf 5973286981)) (node (lf 9076843046387410583718) (lf 6936651388628737638412) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506497) (lf 1044943975939375174) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11476770955) (lf 3539315) (lf 936857586492899398) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 837764095402262572) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434513) (lf 1135024762163953750) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856913489) (lf 140750240202766) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161240211) (lf 95666438012974) (lf 14161240211) (lf 14161240211)) (node (lf 170427658059798) (lf 927837188266770478) (lf 170427658059798) (lf 170427658059798)) (node (lf 12617996333166656897046) (lf 124809334931478) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1711436586065690684) (lf 792721505414152214) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 6375563279) (lf 139646903238746) (lf 6375563279) (lf 6375563279)) (node (lf 21475328048) (lf 7600977394952135344186) (lf 21475328048) (lf 21475328048)) (node (lf 17248805085) (lf 17181376611) (lf 17248805085) (lf 17248805085)) (node (lf 3473693) (lf 990910675612794906) (lf 3473693) (lf 3473693))) (node (node (lf 11611234467) (lf 1035940071326973980) (lf 11611234467) (lf 11611234467)) (node (lf 5302231115) (lf 112156897656908) (lf 5302231115) (lf 5302231115)) (node (lf 15638249640) (lf 6936714439023520940044) (lf 15638249640) (lf 15638249640)) (node (lf 3408207) (lf 828759099465662500) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 155655) (lf 3244369) (lf 846777896021753892) (lf 155655)) (node (lf 12550758563) (lf 963883575726948380) (lf 12550758563) (lf 12550758563)) (node (lf 13893214411) (lf 112157703045196) (lf 13893214411) (lf 13893214411)) (node (lf 909421) (lf 990888684440387596) (lf 909421) (lf 909421))) (node (node (lf 11476885643) (lf 3449251) (lf 999913478834339920) (lf 11476885643)) (node (lf 62125695688745) (lf 7600977387255553949740) (lf 62125695688745) (lf 62125695688745)) (node (lf 12396716465226540220432) (lf 138546787418202) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 13577312605488510992432) (lf 990906276760911886) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 46731190542357) (lf 837768495663366196) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416516248) (lf 9371900848231422787630) (lf 12416516248) (lf 12416516248)) (node (lf 122610110881991) (lf 1130506870898262042) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304224653533) (lf 936836693490270230) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 157236471185422) (lf 139647037456484) (lf 157236471185422) (lf 157236471185422)) (node (lf 4765294659) (lf 918836586081779770) (lf 4765294659) (lf 4765294659)) (node (lf 17248805073) (lf 124809335242812) (lf 17248805073) (lf 17248805073)) (node (lf 3440927) (lf 1153043560733065242) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597603) (lf 3211609) (lf 1153030367398641702) (lf 1597603)) (node (lf 103915460059301) (lf 1035945568885194780) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849485) (lf 9298122896727891165262) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941675) (lf 1044956069225103372) (lf 1941675) (lf 1941675))) (node (node (lf 918828891447050372) (lf 3441023) (lf 1153043563014766652) (lf 918828891447050372)) (node (lf 1466419) (lf 954857686519414828) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 1144052852273938544) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 792721505279934484) (lf 2023635) (lf 2023635))) (node (node (lf 963853893275631750) (lf 102263507779642) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911276699) (lf 1144009971320356910) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798002144061472918) (lf 138001327063100) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304358953199) (lf 990895282181341206) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88255274378863047984037892) (lf 94564711235612) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289283) (lf 9298113878533520130106) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153043565163184288) (lf 124809335406672) (lf 1153043565163184288) (lf 1153043565163184288)) (node (lf 3408175) (lf 103366442352700) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1368199) (lf 3424613) (lf 990899681972748336) (lf 1368199)) (node (lf 8707709976289488486540) (lf 138546787516444) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 963886876006727764) (lf 1695823) (lf 1695823)) (node (lf 8389501029) (lf 792721504877281294) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288473615) (lf 138546786828293) (lf 8560262136579375169606) (lf 3288473615)) (node (lf 64324987297813) (lf 1035922479812231212) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530389) (lf 1022431474152505358) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566517) (lf 1153018271562596372) (lf 8389566517) (lf 8389566517))) (node (node (lf 14564139161) (lf 963883579015348302) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860077) (lf 9371864822732938641460) (lf 68723570860077) (lf 68723570860077)) (node (lf 12765696389844702937114) (lf 1022413883576811558) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195139) (lf 936836693758705690) (lf 3195139) (lf 3195139))) (node (node (lf 1035923583082487942) (lf 1144009971319816220) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023109831) (lf 1144016568390025274) (lf 127008023109831) (lf 127008023109831)) (node (lf 13208364209916567371846) (lf 140753059471464) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3359035) (lf 122058542678110) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384593) (lf 3408241) (lf 120958897029180) (lf 1384593)) (node (lf 97318524477583) (lf 7822230229749414133804) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532684431) (lf 9372081013107238862932) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449927759) (lf 846777894545358862) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 94567060504620) (lf 140752388325470) (lf 1204243)) (node (lf 103915996881045) (lf 837765194913890350) (lf 103915996881045) (lf 103915996881045)) (node (lf 9002984002601856041108) (lf 999880487781253140) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1024123) (lf 1044956069761974292) (lf 1024123) (lf 1024123))) (node (node (lf 33537051025429) (lf 117656670470230) (lf 33537051025429) (lf 33537051025429)) (node (lf 138551150198964) (lf 1135006070466101300) (lf 138551150198964) (lf 138551150198964)) (node (lf 6376054863) (lf 140749300326448) (lf 6376054863) (lf 6376054863)) (node (lf 3244301) (lf 140749837647898) (lf 3244301) (lf 3244301))) (node (node (lf 12416589993) (lf 102260621656092) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 954875277900152908) (lf 13490512069) (lf 13490512069)) (node (lf 57731273498665) (lf 990876589812301836) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260741) (lf 1044949473497514064) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 140749837729828) (lf 77978150488493595035746308)) (node (lf 33538124898341) (lf 113257214492700) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893197963) (lf 1135019264605814860) (lf 13893197963) (lf 13893197963)) (node (lf 909411) (lf 846777894411141132) (lf 909411) (lf 909411))) (node (node (lf 42333143932939) (lf 3187075) (lf 140751985377368) (lf 42333143932939)) (node (lf 7583703085) (lf 918828888695078956) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 138546787516506) (lf 14027448521) (lf 14027448521)) (node (lf 958547) (lf 140752253468686) (lf 958547) (lf 958547))) (node (node (lf 83418980732527781374738436) (lf 98964972716084) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104750433446281258) (lf 9298122879135705120814) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 135804250415255) (lf 1022435873004388378) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664395965) (lf 1044923084547358742) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2885984291) (lf 139646903238768) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 7896134307331279798330) (lf 13624729795) (lf 13624729795)) (node (lf 17248788697) (lf 140752723607612) (lf 17248788697) (lf 17248788697)) (node (lf 3195173) (lf 936838893184614436) (lf 3195173) (lf 3195173)))) (node (node (node (lf 303109) (lf 3359067) (lf 104465954111536) (lf 303109)) (node (lf 97318390243469) (lf 6711623708) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960662733) (lf 113257214591054) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958059) (lf 720657313769357326) (lf 1958059) (lf 1958059))) (node (node (lf 5301985295) (lf 94560953008135) (lf 127558114328680) (lf 5301985295)) (node (lf 417827) (lf 963864884968865836) (lf 417827) (lf 417827)) (node (lf 14430134467) (lf 1022425976460066828) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 936836693356052500) (lf 2056371) (lf 2056371))) (node (node (lf 1677910037) (lf 963882479369502796) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150619963546) (lf 7822257255745224917044) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973385289) (lf 124807858618438) (lf 5973385289) (lf 5973385289)) (node (lf 141304358887615) (lf 8560181045397803286550) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 774711505958748292) (lf 1144008871808172060) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 954873085387358340) (lf 8486466146488078221370) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 827491) (lf 124809335472216) (lf 827491) (lf 827491)) (node (lf 3309873) (lf 122058140024926) (lf 3309873) (lf 3309873)))) (node (node (node (lf 204817) (lf 3359079) (lf 1153035865627951152) (lf 204817)) (node (lf 26941189349415) (lf 6862972516317008347180) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232104501263) (lf 116555749474388) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389500973) (lf 936836692953399310) (lf 8389500973) (lf 8389500973))) (node (node (lf 5436219409) (lf 139647037456412) (lf 1153043563685855302) (lf 5436219409)) (node (lf 11363716799950764670996) (lf 9372080991117006307372) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 121510599237829) (lf 140752723230734) (lf 121510599237829) (lf 121510599237829)) (node (lf 16980549845) (lf 936849887495585812) (lf 16980549845) (lf 16980549845))) (node (node (lf 6107144219) (lf 1135020364721520718) (lf 6107144219) (lf 6107144219)) (node (lf 8389107765) (lf 9371873829932193398836) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 124809335062566) (lf 16980353237) (lf 16980353237)) (node (lf 3449251) (lf 1044923084815794202) (lf 3449251) (lf 3449251))) (node (node (lf 3288670247) (lf 954862082686615580) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489772093574) (lf 1135009369001164858) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805324288167) (lf 990869992742436876) (lf 135805324288167) (lf 135805324288167)) (node (lf 3506491) (lf 972885282389688388) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1646761) (lf 3506545) (lf 107764891713604) (lf 1646761)) (node (lf 105015105872015) (lf 9297969755648862617644) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781587041621250719886) (lf 1144031961552732246) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449731119) (lf 999900281876234254) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 837765197128482862) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759956) (lf 9371783754641110941742) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587159) (lf 124805308399638) (lf 48934106587159) (lf 48934106587159)) (node (lf 2072827) (lf 720660612841160726) (lf 2072827) (lf 2072827))) (node (node (lf 1279038238836817932) (lf 1135024762163740679) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551866543) (lf 1135006070466183220) (lf 140200551866543) (lf 140200551866543)) (node (lf 14967038159) (lf 124807187726396) (lf 14967038159) (lf 14967038159)) (node (lf 3195157) (lf 120959031001114) (lf 3195157) (lf 3195157))) (node (node (lf 3154485291) (lf 1135009369000722460) (lf 3154485291) (lf 3154485291)) (node (lf 14027399365) (lf 9371900864724097204300) (lf 14027399365) (lf 14027399365)) (node (lf 7584161893) (lf 104464343203852) (lf 7584161893) (lf 7584161893)) (node (lf 3227975) (lf 140751985180760) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 828759099599880230) (lf 1597573)) (node (lf 33538393350157) (lf 116554273030172) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388872717) (lf 954876376740692046) (lf 44535388872717) (lf 44535388872717)) (node (lf 811083) (lf 120958628233228) (lf 811083) (lf 811083))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 140752388030558) (lf 80999653353768227677749252)) (node (lf 97318524526761) (lf 9371864818334892130348) (lf 97318524526761) (lf 97318524526761)) (node (lf 941365585509941392) (lf 1135033558256894052) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 679987) (lf 6936651393026784149524) (lf 679987) (lf 679987))) (node (node (lf 810731505810817156) (lf 98963563118599) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104749883086422042) (lf 1135002771931217966) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 135804653068487) (lf 124805576917028) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513900345000124) (lf 1153018271696814102) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12013854883) (lf 783720896249823260) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 927843785336537146) (lf 1613893) (lf 1613893)) (node (lf 17248788641) (lf 140752723673156) (lf 17248788641) (lf 17248788641)) (node (lf 3309867) (lf 846773497706807344) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1351813) (lf 3490139) (lf 999900284157935664) (lf 1351813)) (node (lf 130304007577741) (lf 139646433181724) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 1135020364117344334) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056363) (lf 6936651389728249266190) (lf 2056363) (lf 2056363))) (node (node (lf 113811198697611) (lf 113258757996572) (lf 8560262135479863541828) (lf 113811198697611)) (node (lf 12148170899) (lf 94564711612460) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369477) (lf 1022439170599796748) (lf 48933972369477) (lf 48933972369477)) (node (lf 9224480056518695862450) (lf 1044923084413141012) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805780631) (lf 112157702848517) (lf 10805780631) (lf 10805780631)) (node (lf 4094124085) (lf 837768494254080052) (lf 4094124085) (lf 4094124085)) (node (lf 119311441764553) (lf 124809469231198) (lf 119311441764553) (lf 119311441764553)) (node (lf 9445881521099734106334) (lf 999920073622405142) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1368103) (lf 927837185984806940) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 102261293006906) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859747) (lf 124809469722718) (lf 1859747) (lf 1859747)) (node (lf 3473717) (lf 936852087324147772) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1253511) (lf 3506535) (lf 1044956071641022512) (lf 1253511)) (node (lf 11142049619144025096206) (lf 7895990184446622285868) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 100949364644899552838074382) (lf 116555749556308) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906480301) (lf 140748226936846) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940559) (lf 810742499852582956) (lf 999920077514719312) (lf 14026940559)) (node (lf 103915996995749) (lf 810743597954924590) (lf 103915996995749) (lf 103915996995749)) (node (lf 134704738771093) (lf 1022413882368851988) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783975) (lf 990895282047123476) (lf 17114783975) (lf 17114783975))) (node (node (lf 6107389979) (lf 116557158842452) (lf 6107389979) (lf 6107389979)) (node (lf 33538661785629) (lf 954862084565925940) (lf 33538661785629) (lf 33538661785629)) (node (lf 1826911) (lf 124806919225392) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 855780696558796826) (lf 3178761) (lf 3178761))) (node (node (lf 7046832169) (lf 1035926877187244060) (lf 7046832169) (lf 7046832169)) (node (lf 5973286983) (lf 7896134317226884448332) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394310) (lf 990873291277369356) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408193) (lf 140750643003460) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2885787659) (lf 3424627) (lf 120959433900100) (lf 2885787659)) (node (lf 8781442908838841073806) (lf 7822257251347178405932) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 1144031961552814166) (lf 1712209) (lf 1712209)) (node (lf 17114718415) (lf 1153024868229808142) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013723795) (lf 95666437832750) (lf 12013723795) (lf 12013723795)) (node (lf 20804157478) (lf 7896134300734210031662) (lf 20804157478) (lf 20804157478)) (node (lf 52232641470487) (lf 1022425977131155478) (lf 52232641470487) (lf 52232641470487)) (node (lf 1711436586065756268) (lf 990876590483390486) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1279055281468375052) (lf 8926396506) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 139650796044462) (lf 1135006070466281524) (lf 139650796044462) (lf 139650796044462)) (node (lf 139652943757518) (lf 14765457531) (lf 139652943757518) (lf 139652943757518)) (node (lf 3375389) (lf 990906277566218266) (lf 3375389) (lf 3375389))) (node (node (lf 3154468875) (lf 963882476215304220) (lf 3154468875) (lf 3154468875)) (node (lf 15638077641) (lf 963882477960216652) (lf 15638077641) (lf 15638077641)) (node (lf 7584161865) (lf 999887087602483212) (lf 7584161865) (lf 7584161865)) (node (lf 3457357) (lf 1044957170078908510) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335435) (lf 3473751) (lf 120958628446246) (lf 1335435)) (node (lf 90673421238057828838834188) (lf 1135023662652096540) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082885) (lf 963883575995449422) (lf 114912724082885) (lf 114912724082885)) (node (lf 109412288176133264657432618) (lf 1153024868095590412) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 112711552868493) (lf 3539325) (lf 8191291220809935880252) (lf 112711552868493)) (node (lf 797232803100295312) (lf 927836088755142700) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5704933443) (lf 1144052852273938532) (lf 5704933443) (lf 5704933443)) (node (lf 2007267) (lf 720660612706942996) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 1144013269854748679) (lf 1237015) (lf 1237015)) (node (lf 103916399648939) (lf 1135002771931299886) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798002144061571270) (lf 12349341795) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1720444884832075870) (lf 120958628315158) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 55528357437477) (lf 927836086473162780) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042086981) (lf 954865381624414266) (lf 55531042086981) (lf 55531042086981)) (node (lf 17248690337) (lf 1022439174492110918) (lf 17248690337) (lf 17248690337)) (node (lf 3457325) (lf 120958091526192) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3318163) (lf 8191201142220318539824) (lf 319495)) (node (lf 130304812884109) (lf 139646433263644) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707800064226900869260) (lf 1144027563506401358) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194661) (lf 6936669404126758780942) (lf 7584194661) (lf 7584194661))) (node (node (lf 927837190414786694) (lf 9060515868) (lf 1153043563551637572) (lf 927837190414786694)) (node (lf 1482805) (lf 1035922479141126188) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486623812) (lf 1022408384407977998) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958549) (lf 990882087907393556) (lf 958549) (lf 958549))) (node (node (lf 12416393365) (lf 1144026463994478597) (lf 12416393365) (lf 12416393365)) (node (lf 33539064504365) (lf 7896125296833490157620) (lf 33539064504365) (lf 33539064504365)) (node (lf 977398781112287384) (lf 124806919127076) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 9408965512754617893054) (lf 792721505682587674) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 127005338427555) (lf 95664222879772) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821735768226848774) (lf 1144016568389943354) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076773038304280612) (lf 17181671547) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424567) (lf 140750106132540) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1253509) (lf 3457387) (lf 104466222612540) (lf 1253509)) (node (lf 11142328842320922066958) (lf 9297942734051098345516) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 122609573945487) (lf 9298194957620464107604) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523751535) (lf 1153012773601722382) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879587985) (lf 954857687928700972) (lf 1044956074325377112) (lf 11879587985)) (node (lf 103916265447573) (lf 7600896323561772761134) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470204565) (lf 1022425976996937748) (lf 134704470204565) (lf 134704470204565)) (node (lf 25233883240) (lf 140750240251924) (lf 25233883240) (lf 25233883240))) (node (node (lf 12483518602) (lf 1144030862041055237) (lf 12483518602) (lf 12483518602)) (node (lf 139100906021045) (lf 963869283820683316) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364451407) (lf 936845487771353136) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293449) (lf 846777895350665242) (lf 3293449) (lf 3293449))) (node (node (lf 15637749927) (lf 918836583665713180) (lf 15637749927) (lf 15637749927)) (node (lf 7047028805) (lf 9298086866831360507980) (lf 7047028805) (lf 7047028805)) (node (lf 9076870067985174806694) (lf 7969669056758351577100) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522881) (lf 140750777221190) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13624254603) (lf 3252619) (lf 972886383511928902) (lf 13624254603)) (node (lf 1450033) (lf 8486340038001930223660) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 1144031961552912470) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913457) (lf 1153029266276384782) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7748434236364146507923) (lf 1135002771930857477) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716906541208) (lf 9298086850338686091310) (lf 101716906541208) (lf 101716906541208)) (node (lf 12617996332616565440534) (lf 1022439171270885398) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 14020088513050675347516) (lf 101165808402454) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6375530511) (lf 126452763508836) (lf 6375530511) (lf 6375530511)) (node (lf 2621500) (lf 7822338323837052616762) (lf 2621500) (lf 2621500)) (node (lf 14967087265) (lf 17181728952) (lf 14967087265) (lf 14967087265)) (node (lf 3490077) (lf 1153040262198132762) (lf 3490077) (lf 3490077))) (node (node (lf 12550774955) (lf 112157702848540) (lf 12550774955) (lf 12550774955)) (node (lf 6107537483) (lf 112157702963276) (lf 6107537483) (lf 6107537483)) (node (lf 128108541313192) (lf 8191093036038052151308) (lf 128108541313192) (lf 128108541313192)) (node (lf 3440975) (lf 6936768495413189017636) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 548871) (lf 3260753) (lf 882806693040783396) (lf 548871)) (node (lf 12550758539) (lf 113255738097692) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 1144026463994675276) (lf 13758980291) (lf 13758980291)) (node (lf 893027) (lf 8191147079233580695564) (lf 893027) (lf 893027))) (node (node (lf 13624369291) (lf 3473785) (lf 140751448506448) (lf 13624369291)) (node (lf 3288719377) (lf 7822338316140471222316) (lf 3288719377) (lf 3288719377)) (node (lf 12396716465226540187664) (lf 139646433263706) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 13577312605488510795824) (lf 8191327224318187470862) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 46732801155093) (lf 918833288956182580) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716906541208) (lf 963865983809404974) (lf 101716906541208) (lf 101716906541208)) (node (lf 122610110881943) (lf 138001461231642) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304224653501) (lf 972865490509299734) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1288081172219478030) (lf 126452763590758) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 13356277955) (lf 9298077849736501100602) (lf 13356277955) (lf 13356277955)) (node (lf 14966988961) (lf 1022439173821022268) (lf 14966988961) (lf 14966988961)) (node (lf 3490079) (lf 1153049058291286042) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3227993) (lf 140752253665318) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 117655261069340) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301381) (lf 9371909873022863589454) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958115) (lf 140752253452300) (lf 1958115) (lf 1958115))) (node (node (lf 918828891648401540) (lf 3473791) (lf 972891881472720976) (lf 918828891648401540)) (node (lf 434227) (lf 9298113870836938735660) (lf 434227) (lf 434227)) (node (lf 14430150867) (lf 127558583541864) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 101165808386068) (lf 2023603) (lf 2023603))) (node (node (lf 963853893275631750) (lf 1135009369605242938) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911211163) (lf 9372080992216517935150) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798001593970114710) (lf 15235268768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304358953183) (lf 1153024868766679062) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 99517413499043) (lf 1035922479140667420) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747322053) (lf 9371900854828492554298) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153043564894748832) (lf 1022439175163199568) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3440943) (lf 12752191648) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1630343) (lf 3457381) (lf 1153029268558086192) (lf 1630343)) (node (lf 8707709974640019669132) (lf 139646433361948) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784583) (lf 9298122900026426048596) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315693645) (lf 101165808336910) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957263) (lf 138547391594524) (lf 1153040265150922822) (lf 5435957263)) (node (lf 11363716799950764785700) (lf 9371981911925203976236) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 121510330785989) (lf 124809334865934) (lf 121510330785989) (lf 121510330785989)) (node (lf 7852564565) (lf 846777894948012052) (lf 7852564565) (lf 7852564565))) (node (node (lf 7969822190145161576596) (lf 113258623877198) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 68723570860061) (lf 7822347327737772490804) (lf 68723570860061) (lf 68723570860061)) (node (lf 12765696388194831515674) (lf 1022425978204897318) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293443) (lf 972865490777735194) (lf 3293443) (lf 3293443))) (node (node (lf 1035923583015338118) (lf 837768490630152220) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7896134315035445444742) (lf 1035930176393625658) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13208364209916567371814) (lf 720654015100207116) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3391803) (lf 127556100817000) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646737) (lf 3441009) (lf 999902483718062140) (lf 1646737)) (node (lf 105015240155279) (lf 810742496966901804) (lf 105015240155279) (lf 105015240155279)) (node (lf 131406606491791) (lf 117654455795798) (lf 131406606491791) (lf 131406606491791)) (node (lf 7449927727) (lf 891813890819145742) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 94566926385196) (lf 140753059414120) (lf 1543675923)) (node (lf 134702859460757) (lf 8486340039101441851438) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002017000365523092) (lf 1022439171136667668) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040507) (lf 140752253517844) (lf 1040507) (lf 1040507))) (node (node (lf 33537051025421) (lf 1035945571099918422) (lf 33537051025421) (lf 33537051025421)) (node (lf 138551150198956) (lf 1144013269855060020) (lf 138551150198956) (lf 138551150198956)) (node (lf 8523604055) (lf 140752723509296) (lf 8523604055) (lf 8523604055)) (node (lf 3260685) (lf 855787293628661786) (lf 3260685) (lf 3260685))) (node (node (lf 15637815465) (lf 102261292744732) (lf 15637815465) (lf 15637815465)) (node (lf 14027399367) (lf 8486457149184428113996) (lf 14027399367) (lf 14027399367)) (node (lf 7584161895) (lf 792721504743063564) (lf 7584161895) (lf 7584161895)) (node (lf 3342661) (lf 140751448309840) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 8191201135623248773156) (lf 1138821)) (node (lf 24741897609229) (lf 1135020364117164060) (lf 24741897609229) (lf 24741897609229)) (node (lf 927853687049044106) (lf 1144026463994773580) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007727) (lf 104465953816588) (lf 1007727) (lf 1007727))) (node (node (lf 42333143965709) (lf 3219847) (lf 122060556140638) (lf 42333143965709)) (node (lf 7583703081) (lf 8486421102795223040044) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 139646433362010) (lf 14027448465) (lf 14027448465)) (node (lf 958515) (lf 1153043559927758862) (lf 958515) (lf 958515))) (node (node (lf 83418980840614172431630340) (lf 98964972798004) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104750433446281242) (lf 95664223240238) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 122609976631495) (lf 124809334964250) (lf 122609976631495) (lf 122609976631495)) (node (lf 139104127525053) (lf 140748227002390) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11208532131) (lf 1144052852273938437) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 927843783860142138) (lf 14161600707) (lf 14161600707)) (node (lf 14832836769) (lf 16846127294) (lf 14832836769) (lf 14832836769)) (node (lf 3227941) (lf 792724804620124198) (lf 3227941) (lf 3227941)))) (node (node (node (lf 565253) (lf 3391835) (lf 882806693846089776) (lf 565253)) (node (lf 130304007577765) (lf 126450683035676) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301325) (lf 1135020364117262414) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859787) (lf 990873291411587086) (lf 1859787) (lf 1859787))) (node (node (lf 81605370723237347941498886) (lf 95666437472284) (lf 17181671614) (lf 81605370723237347941498886)) (node (lf 417811) (lf 8486466138791496826924) (lf 417811) (lf 417811)) (node (lf 14430134419) (lf 1022431474018287628) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 972865490375082004) (lf 1859795) (lf 1859795))) (node (node (lf 5972893719) (lf 112159112249420) (lf 5972893719) (lf 5972893719)) (node (lf 9224218816401005428890) (lf 7896044232040197341236) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 5973385241) (lf 124808529707088) (lf 5973385241) (lf 5973385241)) (node (lf 141304358756543) (lf 1153030366324899862) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 810740302977712260) (lf 810743593928343580) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 954875284410613892) (lf 963872582355566650) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 843875) (lf 1022439175700070488) (lf 843875) (lf 843875)) (node (lf 3375413) (lf 127555698163816) (lf 3375413) (lf 3375413)))) (node (node (node (lf 598033) (lf 3408231) (lf 990910677089189936) (lf 598033)) (node (lf 26941189349391) (lf 7527055302971760164908) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929465414) (lf 1135023662652145748) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315497005) (lf 120957017636878) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731956877) (lf 783720896249823237) (lf 990910679236673616) (lf 9731956877)) (node (lf 103916265447603) (lf 6862999539014284247086) (lf 103916265447603) (lf 103916265447603)) (node (lf 121510599237781) (lf 140754333843470) (lf 121510599237781) (lf 121510599237781)) (node (lf 16980549813) (lf 120958628298772) (lf 16980549813) (lf 16980549813))) (node (node (lf 50031738724379) (lf 1144027563976278094) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094009373) (lf 7896161325630509187124) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 1044959919260631078) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 140748227035162) (lf 3514795) (lf 3514795))) (node (node (lf 7046766631) (lf 963869282075574300) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489704943750) (lf 1144016568390123578) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608413863) (lf 720657313635139596) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522875) (lf 120959433703492) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7379454317793767374980) (lf 3539313) (lf 114361961480272) (lf 7379454317793767374980)) (node (lf 131404458745999) (lf 9371756731943835041836) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125297806) (lf 1035945568885309526) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718439) (lf 1044936278150021134) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013707411) (lf 918829990421299246) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 7822338317239982850094) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775721031) (lf 1022408384944848918) (lf 52232775721031) (lf 52232775721031)) (node (lf 2089211) (lf 6936669408524805292054) (lf 2089211) (lf 2089211))) (node (node (lf 1279055281468424212) (lf 1144031962022789206) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12819316910) (lf 1144013269855141940) (lf 12819316910) (lf 12819316910)) (node (lf 17114587351) (lf 12752191587) (lf 17114587351) (lf 17114587351)) (node (lf 3227925) (lf 999903581216423962) (lf 3227925) (lf 3227925))) (node (node (lf 3959791659) (lf 1144016568389681180) (lf 3959791659) (lf 3959791659)) (node (lf 14564270277) (lf 963882476483821644) (lf 14564270277) (lf 14564270277)) (node (lf 62129454227529) (lf 936836692819181580) (lf 62129454227529) (lf 62129454227529)) (node (lf 3342663) (lf 122060555944030) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 6936768496512700645414) (lf 1138823)) (node (lf 33538124849165) (lf 116554944118812) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124497688531386436) (lf 954876378217087054) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811051) (lf 140749837533196) (lf 811051) (lf 811051))) (node (node (lf 81000833945388945089052676) (lf 3441021) (lf 140753059119208) (lf 81000833945388945089052676)) (node (lf 97318524526737) (lf 7896134299634698403884) (lf 97318524526737) (lf 97318524526737)) (node (lf 1728595) (lf 1144040757645852772) (lf 1728595) (lf 1728595)) (node (lf 13651140117477859147826) (lf 7969669061156398088212) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 954846693886673028) (lf 1135006071070359604) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105016045559987) (lf 1144009971320176686) (lf 105016045559987) (lf 105016045559987)) (node (lf 122609976533143) (lf 124805711134758) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445872513899808129212) (lf 104465953898518) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8338730055520019054755) (lf 810742494416699420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505150531) (lf 9298086856935755857978) (lf 55530505150531) (lf 55530505150531)) (node (lf 17248755921) (lf 1022431477910601798) (lf 17248755921) (lf 17248755921)) (node (lf 3375405) (lf 104465417109552) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1613957) (lf 3539291) (lf 1044936280431722544) (lf 1613957)) (node (lf 103915460010125) (lf 126450683117596) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629901) (lf 1035941171509903438) (lf 130306960629901) (lf 130306960629901)) (node (lf 1663147) (lf 990874390923231246) (lf 1663147) (lf 1663147))) (node (node (lf 783705509597364358) (lf 116557158711324) (lf 999920076709412932) (lf 783705509597364358)) (node (lf 12550824099) (lf 94565516918828) (lf 12550824099) (lf 12550824099)) (node (lf 48933972369429) (lf 1044959917515800588) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007157) (lf 140748226986004) (lf 2007157) (lf 2007157))) (node (node (lf 12416393367) (lf 112159112429644) (lf 12416393367) (lf 12416393367)) (node (lf 4094124077) (lf 9297996781644673400884) (lf 4094124077) (lf 4094124077)) (node (lf 14564384969) (lf 127558583844968) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099734106302) (lf 140752253534230) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6912598055) (lf 954858784151683100) (lf 6912598055) (lf 6912598055)) (node (lf 98530627489893313900199942) (lf 1035930175722438714) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930430971941) (lf 127558584336488) (lf 59930430971941) (lf 59930430971941)) (node (lf 3522869) (lf 120958896832572) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1384583) (lf 3539303) (lf 140752253747248) (lf 1384583)) (node (lf 11142328842871013457958) (lf 783720899202629676) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 114912858300559) (lf 1135023662652227668) (lf 114912858300559) (lf 114912858300559)) (node (lf 138554371571884) (lf 7674584203072756809742) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 10805715085) (lf 837764092583575557) (lf 140752254009424) (lf 10805715085)) (node (lf 103915996995733) (lf 9297969756748374245422) (lf 103915996995733) (lf 103915996995733)) (node (lf 134705007206597) (lf 101165002678292) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783959) (lf 8191201126827155750932) (lf 17114783959) (lf 17114783959))) (node (node (lf 102264984453258) (lf 116554944118791) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570810925) (lf 9298113875234985246772) (lf 68723570810925) (lf 68723570810925)) (node (lf 52232909938767) (lf 1022425978875985968) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211529) (lf 990888685379911706) (lf 3211529) (lf 3211529))) (node (node (lf 11342766245) (lf 98963563118620) (lf 11342766245) (lf 11342766245)) (node (lf 7047028807) (lf 927853679464792140) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394278) (lf 1153002877862707212) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440961) (lf 936857584882286662) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597722763) (lf 3473779) (lf 1044942878038360132) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 7896044227642150830124) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434573) (lf 1035945569556414550) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718383) (lf 882809990099271694) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161207443) (lf 95666437914670) (lf 14161207443) (lf 14161207443)) (node (lf 20804157462) (lf 927837186790375470) (lf 20804157462) (lf 20804157462)) (node (lf 52232641372183) (lf 1022431474689376278) (lf 52232641372183) (lf 52232641372183)) (node (lf 14020088513050675347516) (lf 8191048005539336503318) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1812127759) (lf 7516930055) (lf 1812127759) (lf 1812127759)) (node (lf 17047216302) (lf 1144013269855240244) (lf 17047216302) (lf 17047216302)) (node (lf 14967087321) (lf 122058139525214) (lf 14967087321) (lf 14967087321)) (node (lf 3391773) (lf 8191291202118238208026) (lf 3391773) (lf 3391773))) (node (node (lf 90067113590792198824411146) (lf 112156226453532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15638143177) (lf 9298122895628379537484) (lf 15638143177) (lf 15638143177)) (node (lf 7584161833) (lf 1044923083876270092) (lf 7584161833) (lf 7584161833)) (node (lf 3490125) (lf 140752387833950) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597579) (lf 3490135) (lf 1044936279760633894) (lf 1597579)) (node (lf 97318390292645) (lf 1144030862041055260) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301387) (lf 963883576666538062) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958125) (lf 140750240186380) (lf 1958125) (lf 1958125))) (node (node (lf 774698310208405636) (lf 3359103) (lf 1153040264479834172) (lf 774698310208405636)) (node (lf 97318457409680) (lf 9371873825534146887724) (lf 97318457409680) (lf 97318457409680)) (node (lf 5704933395) (lf 1135033558256975974) (lf 5704933395) (lf 5704933395)) (node (lf 2007251) (lf 828747003763834900) (lf 2007251) (lf 2007251))) (node (node (lf 712727) (lf 954865384510095418) (lf 712727) (lf 712727)) (node (lf 103916399648923) (lf 1144009971320258606) (lf 103916399648923) (lf 103916399648923)) (node (lf 8191327264458147414166) (lf 15235219616) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210015244730478) (lf 999900282413105174) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 55528894308389) (lf 954857684640038940) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926090784102505085681668) (lf 954865382295502906) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153043565163249872) (lf 1044959921408114758) (lf 1153043565163249872) (lf 1153043565163249872)) (node (lf 3506477) (lf 999895885037682736) (lf 3506477) (lf 3506477)))) (node (node (node (lf 581639) (lf 3514795) (lf 1153024870511509552) (lf 581639)) (node (lf 6936768500368374268044) (lf 126451354222620) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132620) (lf 9372081009808703979598) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389533805) (lf 990876589946519566) (lf 8389533805) (lf 8389533805))) (node (node (lf 927837190347636870) (lf 126452897726492) (lf 1153049061109858372) (lf 927837190347636870)) (node (lf 33538661834773) (lf 94565517000748) (lf 33538661834773) (lf 33538661834773)) (node (lf 12544308436063486623764) (lf 1022413881966198798) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958517) (lf 828759098391920660) (lf 958517) (lf 958517))) (node (node (lf 14563877013) (lf 1144026464464650316) (lf 14563877013) (lf 14563877013)) (node (lf 33539064504349) (lf 918833286070501428) (lf 33539064504349) (lf 33539064504349)) (node (lf 52232909840411) (lf 1022439172210409508) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249067261) (lf 101165808435226) (lf 17249067261) (lf 17249067261))) (node (node (lf 783718705347707014) (lf 1035923578652311580) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127008023060679) (lf 1035930175722520634) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076771388835266596) (lf 1044959923018727518) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473719) (lf 108864403144774) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1384581) (lf 3539307) (lf 882808893406216252) (lf 1384581)) (node (lf 105015240155307) (lf 9371729710346070769708) (lf 105015240155307) (lf 105015240155307)) (node (lf 113813078204559) (lf 9371981933915436531796) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 7674638246268285353998) (lf 7584211023) (lf 7584211023))) (node (node (lf 14027071633) (lf 94564711235589) (lf 140752254074968) (lf 14027071633)) (node (lf 101716973625493) (lf 7822257252446690033710) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406084) (lf 1022431474555158548) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 25233883224) (lf 8560172037099036901396) (lf 25233883224) (lf 25233883224))) (node (node (lf 102264984453258) (lf 1144030862511161428) (lf 102264984453258) (lf 102264984453258)) (node (lf 139100906021037) (lf 98962758123572) (lf 139100906021037) (lf 139100906021037)) (node (lf 6376087631) (lf 124809335144496) (lf 6376087631) (lf 6376087631)) (node (lf 3326217) (lf 104465953931290) (lf 3326217) (lf 3326217))) (node (node (lf 11879653541) (lf 927843783054671900) (lf 11879653541) (lf 11879653541)) (node (lf 5973352521) (lf 9371873843126332932172) (lf 5973352521) (lf 5973352521)) (node (lf 1908841) (lf 990874390789013516) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 972891879459455056) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10403045515) (lf 3375481) (lf 120959568117830) (lf 10403045515)) (node (lf 3288719405) (lf 837764096207568940) (lf 3288719405) (lf 3288719405)) (node (lf 12396716465226540220488) (lf 9372081014206750490710) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856716849) (lf 7969885230639977381902) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 1135002772535476270) (lf 1220629) (lf 1220629)) (node (lf 12416614568) (lf 954858784554647598) (lf 12416614568) (lf 12416614568)) (node (lf 122610110882003) (lf 140752723296278) (lf 122610110882003) (lf 122610110882003)) (node (lf 141304224719085) (lf 846764700942696470) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 157231907782670) (lf 8926396516) (lf 157231907782670) (lf 157231907782670)) (node (lf 21475328048) (lf 7896125300132025040954) (lf 21475328048) (lf 21475328048)) (node (lf 14967054545) (lf 17181376635) (lf 14967054545) (lf 14967054545)) (node (lf 3522845) (lf 999920073890840602) (lf 3522845) (lf 3522845))) (node (node (lf 11745452195) (lf 1135019264605519900) (lf 11745452195) (lf 11745452195)) (node (lf 6107553867) (lf 1135019264605634636) (lf 6107553867) (lf 6107553867)) (node (lf 128108541313192) (lf 7674593209172499939340) (lf 128108541313192) (lf 128108541313192)) (node (lf 3457359) (lf 7674638258362913259556) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155659) (lf 3342673) (lf 120958628429860) (lf 155659)) (node (lf 1417261) (lf 113256409186332) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 1035940071998275660) (lf 13758980235) (lf 13758980235)) (node (lf 893003) (lf 8560081960708442816524) (lf 893003) (lf 893003))) (node (node (lf 7453250302387237781643) (lf 3506553) (lf 120960776077400) (lf 7453250302387237781643)) (node (lf 7583703087) (lf 7896125292435443646508) (lf 7583703087) (lf 7583703087)) (node (lf 12396716465226405969936) (lf 126451354222682) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13577312604388730732592) (lf 1153040261392826382) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 46732801187861) (lf 954862085975212084) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 8486466139891008454702) (lf 1531963) (lf 1531963)) (node (lf 135804250415303) (lf 1022425977399590938) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224522429) (lf 120957017702422) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10805772432) (lf 1135033558861054054) (lf 10805772432) (lf 10805772432)) (node (lf 13624713411) (lf 9371864826031473524794) (lf 13624713411) (lf 13624713411)) (node (lf 17248805025) (lf 1044959920737026108) (lf 17248805025) (lf 17248805025)) (node (lf 3522847) (lf 101166076919844) (lf 3522847) (lf 3522847)))) (node (node (node (lf 106501) (lf 3277145) (lf 1153043561538371622) (lf 106501)) (node (lf 103915460059277) (lf 1135024762163740700) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323589) (lf 113256409284686) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056431) (lf 1153043559793541132) (lf 2056431) (lf 2056431))) (node (node (lf 1171471) (lf 3506559) (lf 140751448555600) (lf 1171471)) (node (lf 3959857203) (lf 9371900847131911159852) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 124805308317708) (lf 14295916739) (lf 14295916739)) (node (lf 2056419) (lf 846764700808478740) (lf 2056419) (lf 2056419))) (node (node (lf 117657945956486) (lf 1144016568860000314) (lf 117657945956486) (lf 117657945956486)) (node (lf 9224227824150620029098) (lf 7527109350565335220276) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777753) (lf 16845881504) (lf 1777753) (lf 1777753)) (node (lf 141304358953151) (lf 120959030968342) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 99517413531813) (lf 94565516541980) (lf 99517413531813) (lf 99517413531813)) (node (lf 7822338331541218279556) (lf 963872580879171642) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1153042465383121056) (lf 1044959922079203408) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3457327) (lf 114361558630480) (lf 3457327) (lf 3457327)))) (node (node (node (lf 204807) (lf 3506533) (lf 1153030368069730352) (lf 204807)) (node (lf 8707709976289488437388) (lf 1144052852273938460) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523106831) (lf 9371909876321398472788) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693613) (lf 846764700405825550) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473613) (lf 138546786828295) (lf 999920076843630662) (lf 3288473613)) (node (lf 11363716799950764785684) (lf 1135001672419770412) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 121510330785941) (lf 1022439170734014478) (lf 121510330785941) (lf 121510330785941)) (node (lf 7852564533) (lf 104465953882132) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269787) (lf 113258623959118) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 927840485325258804) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825607806998102042) (lf 936839988602601510) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326211) (lf 120957017735194) (lf 3326211) (lf 3326211))) (node (node (lf 1384489) (lf 918833285130780700) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 9298194943326812946490) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13208364209366475784230) (lf 855762003921321996) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3440955) (lf 17181425824) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384601) (lf 3457393) (lf 1044938479991849020) (lf 1384601)) (node (lf 131404458762415) (lf 810742497637990444) (lf 131404458762415) (lf 131404458762415)) (node (lf 8781650092566125297862) (lf 117655261102166) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735119) (lf 936849887092932622) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812111379) (lf 1135001673023848492) (lf 1153049062854688862) (lf 1812111379)) (node (lf 6936804533563976614036) (lf 837765195719196718) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834291348) (lf 1044959918052671508) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1007707) (lf 1153043560330412052) (lf 1007707) (lf 1007707))) (node (node (lf 33537050976269) (lf 117656670568534) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135011022429913260) (lf 1035926877187637300) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8523604047) (lf 140754334122032) (lf 8523604047) (lf 8523604047)) (node (lf 3326221) (lf 990895282449776666) (lf 3326221) (lf 3326221))) (node (node (lf 15637881001) (lf 1035930175722176540) (lf 15637881001) (lf 15637881001)) (node (lf 14564270279) (lf 954875278705459276) (lf 14564270279) (lf 14564270279)) (node (lf 62129454243913) (lf 101165808320524) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162439) (lf 999917875270238296) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 140752253648932) (lf 1204357)) (node (lf 33538393350181) (lf 1144027563506122780) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679437) (lf 9372081008709192351820) (lf 1679437) (lf 1679437)) (node (lf 909387) (lf 882806691430170636) (lf 909387) (lf 909387))) (node (node (lf 42334217707533) (lf 3375485) (lf 127558114279528) (lf 42334217707533)) (node (lf 7583703057) (lf 918828889500385324) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 1144052852273938522) (lf 14027432137) (lf 14027432137)) (node (lf 811091) (lf 1153049057485979662) (lf 811091) (lf 811091))) (node (node (lf 117110136283283) (lf 98963563118597) (lf 117110136283283) (lf 117110136283283)) (node (lf 11585104750433446215706) (lf 1035923578652672046) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 122609976631447) (lf 1022439171539320858) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445872513900345131228) (lf 990888685111476246) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11476967587) (lf 1144052852743716988) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 927843784531230778) (lf 14161633475) (lf 14161633475)) (node (lf 17248788689) (lf 138003609010270) (lf 17248788689) (lf 17248788689)) (node (lf 3309861) (lf 140748629737510) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1155205) (lf 3440987) (lf 936849889374634032) (lf 1155205)) (node (lf 103915728511117) (lf 7516930076) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323533) (lf 1144027563506221134) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859755) (lf 1153002877996924942) (lf 1859755) (lf 1859755))) (node (node (lf 113809185431691) (lf 95666571690012) (lf 140752388079710) (lf 113809185431691)) (node (lf 12550840499) (lf 963864885774172204) (lf 12550840499) (lf 12550840499)) (node (lf 963886882651390098) (lf 1022435872064864268) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1859763) (lf 120957017686036) (lf 1859763) (lf 1859763))) (node (node (lf 5972893717) (lf 112159112331340) (lf 5972893717) (lf 5972893717)) (node (lf 9224227823600260169882) (lf 837768492777685044) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12691760790363645214744) (lf 124809066578008) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 140204310257855) (lf 1153035863883120662) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 810742502000967812) (lf 837765192095219740) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 954875284611965060) (lf 9298122885732774887482) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1892579) (lf 140752723837016) (lf 1892579) (lf 1892579)) (node (lf 3391797) (lf 17181376672) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79791760605869320014184452) (lf 3424615) (lf 1153040263674527792) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 7600842279266732589100) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364581849158054887438) (lf 1144030862041104468) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980484301) (lf 999887087736700942) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805715087) (lf 783720902088310828) (lf 8191327260602071187536) (lf 10805715087)) (node (lf 101716973740197) (lf 7822230230848925761582) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771141) (lf 124805308383252) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443416757) (lf 1044936278552674324) (lf 16443416757) (lf 16443416757))) (node (node (lf 6107127827) (lf 963886877416013908) (lf 6107127827) (lf 6107127827)) (node (lf 8389107757) (lf 954862083089530932) (lf 8389107757) (lf 8389107757)) (node (lf 139103053717709) (lf 140752723427366) (lf 139103053717709) (lf 139103053717709)) (node (lf 3547567) (lf 8560036932408750424090) (lf 3547567) (lf 3547567))) (node (node (lf 3288670245) (lf 98962086723612) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 9372080998813587701818) (lf 4899528773) (lf 4899528773)) (node (lf 131407143297191) (lf 6051198665889813790732) (lf 131407143297191) (lf 131407143297191)) (node (lf 3350935) (lf 999906880153960516) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006739467) (lf 3359091) (lf 14765506744) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 7527109346167288709164) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781650092566125265038) (lf 117655261184086) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911055) (lf 140749837549582) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 927837189676056622) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 7896125293534955274286) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775720983) (lf 1130506870629826582) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056379) (lf 855768601662275606) (lf 2056379) (lf 2056379))) (node (node (lf 1279055281468424204) (lf 8926298202) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 139650796044462) (lf 1035926877858742324) (lf 139650796044462) (lf 139650796044462)) (node (lf 17114587343) (lf 14765457507) (lf 17114587343) (lf 17114587343)) (node (lf 3277077) (lf 1044939577490210842) (lf 3277077) (lf 3277077))) (node (node (lf 3154468899) (lf 927853678659469340) (lf 3154468899) (lf 3154468899)) (node (lf 15638012101) (lf 963882477154910284) (lf 15638012101) (lf 15638012101)) (node (lf 7047258185) (lf 972865489838211084) (lf 7047258185) (lf 7047258185)) (node (lf 3375437) (lf 127558114082920) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 8560081975002093977638) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 1035944469373550620) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124497688531386380) (lf 9298113889528636407886) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1007659) (lf 990895281510252556) (lf 1007659) (lf 1007659))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 1153029269363392572) (lf 81000834017446539126980612)) (node (lf 797232803100295312) (lf 927836087278747692) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5839167571) (lf 138546787516516) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 990874391325884436) (lf 2023669) (lf 2023669))) (node (node (lf 954862087049461892) (lf 1144013269854748677) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105016045559979) (lf 1035923578652753966) (lf 105016045559979) (lf 105016045559979)) (node (lf 135804653068439) (lf 96767761473584) (lf 135804653068439) (lf 135804653068439)) (node (lf 9335178535360133824700) (lf 891813891356016662) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1351717) (lf 837764092583575580) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 9371873833230728282170) (lf 55530505183301) (lf 55530505183301)) (node (lf 14564335777) (lf 1022435875957178438) (lf 14564335777) (lf 14564335777)) (node (lf 3391789) (lf 882802294725836848) (lf 3391789) (lf 3391789)))) (node (node (node (lf 122887) (lf 3244383) (lf 140749837828144) (lf 122887)) (node (lf 130304812884133) (lf 7517011996) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132676) (lf 9371981930616901648462) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023323630321834) (lf 1153003977508569102) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 927820697673220230) (lf 117656670355484) (lf 1044956072983199812) (lf 927820697673220230)) (node (lf 12550824083) (lf 1135001672419590188) (lf 12550824083) (lf 12550824083)) (node (lf 46734814781461) (lf 140752723214348) (lf 46734814781461) (lf 46734814781461)) (node (lf 1024117) (lf 828752501322055700) (lf 1024117) (lf 1024117))) (node (node (lf 14563877015) (lf 112157702848519) (lf 14563877015) (lf 14563877015)) (node (lf 4094124061) (lf 9371783757939645825076) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 17181728928) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099733975230) (lf 1153043560464629782) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88859811084653856798556166) (lf 963865983540641820) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 102262098313274) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 17181671523) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359031) (lf 999902482107449404) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1646727) (lf 3359083) (lf 1153043562209460272) (lf 1646727)) (node (lf 11142328842871013457934) (lf 783720899873718316) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 131405666967751) (lf 1144030862041186388) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 1153011674090078222) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 837764097616855084) (lf 1153043564356943952) (lf 11879456909)) (node (lf 99517816152213) (lf 9371756733043346669614) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330671253) (lf 124806918995988) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 8560136008302017871892) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403070090) (lf 116557158940756) (lf 10403070090) (lf 10403070090)) (node (lf 68723570810909) (lf 9371900851529957670964) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364451415) (lf 936845486160740400) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227913) (lf 8560081968405024210970) (lf 3227913) (lf 3227913))) (node (node (lf 11879653543) (lf 1135006070465789980) (lf 11879653543) (lf 11879653543)) (node (lf 5436416069) (lf 927853680135880780) (lf 5436416069) (lf 5436416069)) (node (lf 8781695141208057757862) (lf 720658413146783756) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473729) (lf 999907979665588294) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10403029131) (lf 3506547) (lf 140750643200068) (lf 10403029131)) (node (lf 8781505959783715618958) (lf 837764094731173932) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523155985) (lf 9298194958719975735382) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040714415) (lf 120959030902798) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013756563) (lf 1035923580733145134) (lf 12013756563) (lf 12013756563)) (node (lf 20804059158) (lf 8486430111093989425198) (lf 20804059158) (lf 20804059158)) (node (lf 12617996333166656897094) (lf 1022435872735952918) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1711436586065756220) (lf 1153006177068728342) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 6375563287) (lf 138547391594586) (lf 6375563287) (lf 6375563287)) (node (lf 21475328048) (lf 9372080995515052818484) (lf 21475328048) (lf 21475328048)) (node (lf 14967087313) (lf 127558584041576) (lf 14967087313) (lf 14967087313)) (node (lf 3440925) (lf 1153035864151556122) (lf 3440925) (lf 3440925))) (node (node (lf 11745468587) (lf 112156897542172) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 9371909871923351961676) (lf 1663051) (lf 1663051)) (node (lf 15638249672) (lf 140748226920460) (lf 15638249672) (lf 15638249672)) (node (lf 3359055) (lf 140753058922600) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335443) (lf 3539287) (lf 140749837746214) (lf 1335443)) (node (lf 103915728511147) (lf 117653784674332) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082829) (lf 8486466157483194499150) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941731) (lf 1153035863212032012) (lf 1941731) (lf 1941731))) (node (node (lf 918813498284261508) (lf 3383707) (lf 999920076172542012) (lf 918813498284261508)) (node (lf 97318457376912) (lf 954857685043019820) (lf 97318457376912) (lf 97318457376912)) (node (lf 6107619411) (lf 1144040757645934694) (lf 6107619411) (lf 6107619411)) (node (lf 2007219) (lf 990876590349172756) (lf 2007219) (lf 2007219))) (node (node (lf 118207768879251) (lf 963872583764852794) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916399583387) (lf 1035923579323858990) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076798002144061571222) (lf 103364831240252) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210015244730462) (lf 1044936278686892054) (lf 210015244730462) (lf 210015244730462))) (node (node (lf 55528894341157) (lf 963864884028997660) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 8486457139288823463994) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 999920078052524192) (lf 140752723689542) (lf 999920078052524192) (lf 999920078052524192)) (node (lf 3522861) (lf 1044931881311469616) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1171591) (lf 3375461) (lf 120959031181360) (lf 1171591)) (node (lf 8707709976289488486564) (lf 1135033558256893980) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 963886875201421396) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194637) (lf 8559982882616152113166) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187857) (lf 8926396444) (lf 990906280519008326) (lf 1187857)) (node (lf 29140480991253) (lf 1135001672419672108) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308434414017740820) (lf 138001461133326) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566565) (lf 7674638249566820237332) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416458905) (lf 1144026463994478599) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860085) (lf 918833286741590068) (lf 68723570860085) (lf 68723570860085)) (node (lf 12765696389844703002698) (lf 1044959919126413348) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17249059068) (lf 846764701211131930) (lf 17249059068) (lf 17249059068))) (node (node (lf 8486285992611741450374) (lf 95665028186140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211393151171) (lf 102262098395194) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892455) (lf 140752723886174) (lf 1892455) (lf 1892455)) (node (lf 3506487) (lf 114361961283664) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1646725) (lf 3285391) (lf 936852088934760508) (lf 1646725)) (node (lf 97318524510351) (lf 6862999537914772619308) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439694991) (lf 1135023662652325972) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584210991) (lf 990888684574605326) (lf 7584210991) (lf 7584210991))) (node (node (lf 14027202705) (lf 94566926286892) (lf 1153043564893814872) (lf 14027202705)) (node (lf 134702591025317) (lf 7896044228741662457902) (lf 134702591025317) (lf 134702591025317)) (node (lf 8117540287063797563540) (lf 1022435872601735188) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 25233784920) (lf 1153035863748902932) (lf 25233784920) (lf 25233784920))) (node (node (lf 102264984453258) (lf 1144030862041055239) (lf 102264984453258) (lf 102264984453258)) (node (lf 139100905971885) (lf 1035926877187555380) (lf 139100905971885) (lf 139100905971885)) (node (lf 8523604059) (lf 1022439173015715888) (lf 8523604059) (lf 8523604059)) (node (lf 3178765) (lf 120958628347930) (lf 3178765) (lf 3178765))) (node (node (lf 12416524453) (lf 954865381221548060) (lf 12416524453) (lf 12416524453)) (node (lf 7047094345) (lf 7896161338824648720460) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243941) (lf 1153003977374351372) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195205) (lf 120960239009872) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11476787339) (lf 3408249) (lf 999907981276201030) (lf 11476787339)) (node (lf 62125695688749) (lf 9297996777246626889772) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396576851988690042896) (lf 126450683117658) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 62129454063665) (lf 990900779202691086) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 29139004465171) (lf 1135002771930857479) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416614552) (lf 954858786031042606) (lf 12416614552) (lf 12416614552)) (node (lf 119311441748167) (lf 124805308432410) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224719069) (lf 104464343285782) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 157236471218198) (lf 138547391594596) (lf 157236471218198) (lf 157236471218198)) (node (lf 2621488) (lf 918836584605384762) (lf 2621488) (lf 2621488)) (node (lf 17248805081) (lf 1022435875286089788) (lf 17248805081) (lf 17248805081)) (node (lf 3359007) (lf 1044956070164627482) (lf 3359007) (lf 3359007))) (node (node (lf 12550791339) (lf 1144026463994478620) (lf 12550791339) (lf 12550791339)) (node (lf 6107521091) (lf 1144026463994593356) (lf 6107521091) (lf 6107521091)) (node (lf 128108541313192) (lf 828759097855049740) (lf 128108541313192) (lf 128108541313192)) (node (lf 3490127) (lf 8191147092427720228900) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p38497 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x227c3d052398392353291bc25f04ca0cba462c107118948d63158240909f446c3e847fb909e220c3fd523390d22112918c6ed0dde09941b9522f8cc2170a3abc87b0eae013a916c485243b4874027522b9086220c44a4871912621c434a476b911a1daa89dc6ed227548a609b8120a44f0f2423847bb91061eea535c349069a29aa912c6c710e7220c43986948f5f224c3d7476991161da2911c8010ec322343b0522181ba01b290fc04f03461e2c3aa4759809e1d64413521da43a1d5a412c825243b21ec401478d90f61e324c1c981130601b20adc14300d905660ad801902b1486e0f68343061d486687b86c10c0e1bca273c30f2426151a26fc4df0d3a139a90bc3511f694856325834f0df146c637686752361484e3e687dd1069484637686d30cda1cd2907c6e90e3d45d63759174a3c7478c39a520d89f6206644188188fff20f43ff5011a17616dc80851258dd20534892520b8fba1f32904c7bd10a321a4428489d913a4612903d11b111d481613d82709057223c44f87c310560ce489151778dd245da891c6e902a643d418686192245480e37787110d3e0c9a3fbc89f0fed48063308720a3ff034405b42f9823a0be28fec3b30b8547ee8e191caa3f3177c34151f78bf247d60f18304a3e702441cd8418a3e30d3c8f7c27d06f947b62018436a3d71d6402751e9893e13e28e9c53123a5479e377836b0e71475632d91d4a3cb1d4439051e38d4a0c9a8f0c65b0e41216e42d861aa3bf1b5439951dd823a476e055818291231b8c38f47498e9222428bcc4750d091d46373889d11421d443a4888f105a45e430386f8a3131b9c1fd8649231147660ff8636a3af1bbc0ff836b0cea1cec352832ea3ab470c39051d3894a147a8e8c69f0d6213828e7c6ef03fe0dac33a83270d4a1cea8e6c89f1055472e37385432393183c39051c786fa471644888930fa5470e371889d11421d443a4888f105a150c2a086070d161bca8e0c0f1025146fe36584e08a47129c2548024853b45bc3d04299853a018c14c451d8a461a8c28e51bd8cd246128ddc40b081200928dcc7a90e3b1b94330871ca36f07942fe45c78b5a171a8dac5af0cde0f0c36b85daa367100c8c651b186d61cd242bc5af0b6606fa419c75110ae186a3a6c74d106546be32491ad8ab61b948d686f3111e1d4444e871aa35b156c1fe86670dca1a2c39091190a7d46ae449882ca353101c2028024a233446441651a78042055a8d2c6b3010a0e3c07c8024a3470d74328823ea3430a2c341519fa2fe228a8cec5b10b6600923f9c8690fe5466e2a6864f0e294666320847507f2024420b51978d064656448889310c5464e8778860a32319048be8683231f1e8444f8860a31b194c8a8518b823a13ea8c4c8a10e9220b444e8751111e1bcc345853ea30f196c8c2c6e50e39460e1458684a30307fc13a47a9a2de22723a7c74f0f511e962e287a522ff220c427517d83d609fc12a42ff85fe186a8bdc0d7053d45e6373853f0d161bda8bbc2a9061545d62a586cb0e1d45ce415889f0fdd45c6415916f913e223a3d3c8690f4d048e05e80bb00320184091516d837a19c40e0516b805e4594089475990be1d628b4c385078d0bc601981d5031a06b2173c2e70d3e0bc28b3c04303ae09840de409d805e08bc04e516581de03b43595163855e0c9a8b0c6a50d62146a7f4cf9103a63eb22e6c5cd1fd20f7c7ee45cd87c20f747f145138b9a0fa428945cf8b5e173c31b515f831a06aa8aec1e10bf9456e022838b08060f128acc1d703aa08fa8aad1551fa20f5c7f151579a560f44696515587be0f6c7e4515387c60f9421b51518dde07ec31b514f8cde100c31b514383ee450a289c0430a25453602181d900d9452e0758112a2930db433a8370a28f03ac09d81128a27070401183c88a1b144c28686b2a28b04fc0c351438ce209ca8a0c04507d201b289fcff70cfe3f9289ecf9d0e5a3e8289dc6ef06e144e62d786ed0da61aca89bd133013e194c11f513581aa061a899c02f01391e2e446878aa25f010c897513183aa010c0c681c0a25f0704008806ca25b010c0eb81c28fcf222c3f3512b891e01b2894c6e3224e150c186882b0d1a1bee3a8888f0df5449e37187c30f961d443a6888f106615042a1868b0c0e1bea892c31122471a4c2a2512183f6091411f832d00ee035c04f511f833e0d4c3a547218dca1c8288ed11d0df6223c3a887c310de0c2c30a8694a23b181430486950616441e43988830f8d1fc607481168e970e6c36280910b5616f4421874b0f321fc488386190831446e44f87c2a2331d2445051078c9a441a881c5ab0d8e191c8815117855e0bba38dc6e50cce1c6a88ac353033e041c75c511391520df43edc74f0fb544460a98312a21f04740bf510d8d86192c1aa86f4a2131b9488450ff861a1a3487f5109a2121d4444786f70d1a1c7c186910b91421f1644987c4a2131b9444e871ea20f024410d5105854e0c2a881c19f0b79440617e8faea1ff0c3c30486f4a1fb0fbc2ff48598dca20ac41687510e92223c45086f30c061c6a17fc89310b10bf617f806705f943ee35b86490de943e635e86dca1ef1b9c24c853ea1eb1b9c0a9830ea1e709f433483790e3a43c63e890ef913e2272876c6cb0e2d43ae1a680911bd143a61a6809102dd17e60308067054117de2fb806b0bf1) (ReplayFast.packedGroup 6 0x4b3624f852921ee13dc965c819105d4b2609d8112a58f07fc19352c5a572150a961c7cd25114b0603e80bca57f459408952bd8bc246463229190a44f489c88e52bb914246ac88e52b9a2e21bd295bc64b0de94ad61cd90b8911b46ac3a4888ca567193c38752b180fa47fa957c07d016d4ab6244840308cd4aae2f085b8a55319d48ef52a78cea1ce2952c5b9254712ec4088846a5431924379529f8d6e4a76324928d253745c43795299a40e0c3a94bc0d301754a563fe8830a527193c38852918ce6477a947c64f0a9e1c3a946c49f250b0fec29f52818762170a922c6730ade1cca91bc54f075548be1fe853ea44f12ec406882ea43703c40905219829648561fd8542a3c7147428d84ad024146461cd85b8a2fb19cc399516b81a202ea234c62908d144de1c283c8a24b1d043a351218a521b6288ec3fb21ed444601e928489cf1ba427351058dde448287fc6e3223943ce01f9280913f0054913489387f64492446c6e32431222e13f9190910704e48b54881805e44da43dc6e321fd21e637290f28f4b16b43d248778dda478a3a5c64d0e9521d6374911090df1bbc91b48698dd24412433c5ad245d217e372924490bb1ba490d484b8dc64852420c65f22f9048e0208122861f1ba418745b98b5616e2084c0290211170e2d685c2834700ac0d141a1805606821cec02d07390e7e016839e812f009c04b4093804e024a04ac02701290436014810c815b00dc05641b7807606da1d0c02d0741042e014810a876f00f41db43b9807a0ee21dac03d07690eee01e83ba8e3f1b9438f45c58b5a17123cbc8930f2d1dd644987749017224c405483d912621023adc89f0eb5205644f884a900b227c40a47b7913e1eda3bfc89f0efd1f8e42f87e28ecb217c3b247eb90be20123f0c87b0fc11db643d876c8fbb21ec3f547c18fba1f023dac7dd0f691e7e3ee879e8f0f1f743c3477d8fba1df240ec83d1039204641e88108feb20f43fa4785907a1e123bdc83d0ef5216e434885a908721a4433483b910622023d8c8830f612036441880c8fcb220c42147cf8f9e1f92414c7cf1051201e3e788068fdb1f3c3f641f5907607d23d5c83b0f551e3e41d878e8e8722343a147df911a1f7a3a0c88b0e811e4644587908d2b21e434a479390ee1a523aec8750d291d6e43786948c37217430d41f58f2607d2027c75d009d1d563ad804e8ea71d5402747478ea6013a005c74700151d163a2800a8e871d0c005528b873619143628419011209140cb85bc8f9b1f343ee88a90e414a262af8153061a1a4c372830f0c321844390882d9142224c416854686171ba418543138dd20c4a186c6e906190c4637483108de71b8c37946f98dc61be287dc6e321f5150e37385428a8f1b9c2a3453f8dce14fa2a0c6e70a81151637385448b7716ac2dd45bd8b5616f288fc64d223d49be022926ea4db00fc9365229808248a28ffc03f23fd479e33a91e6a3bf1bb48ef516d808645b204ec0d7013943b637590eca2d301148b451a383f6468a8e0c0412381466e375919aa2c71bbc8b1515f83aa457a8a3c031228d144e0ed8512a29700c48a541bd808606f20dfc043037d070602181c0838b010c0e243c9808a0f221e6c04507990f1e02283c6878b01141e243cb808a0f2a39bc6ed0e6d1cd637687348e731bb439c47338dda1cca39dc6ed0e75070e02181c2835700cc0d5432f8dde0cba389c6eb0e25028e01780a2813f00bc04f41958b6606521c8c5b10721045e0188116822b00c408a41138062044a05cc03f017102f601f80bc8bb716bc2ed47f180621fc2092c041024904a60208128824f010409340bb807e02ea05ac03f016902de01f80b6814300bc05040a5805e0292090c0410241046601881188bb316bc2ec45d78b5e175a2eac5af0ba9174e2d785d2835300cc0d441b1806606c20d6c033035906be01981ae875300d41d443a7806a0e9a1d6c03507590eae01a83aa875f00d41d743278dde0c9a194c6ef06510cae377832a865b1bbc196510d8dc6443238bc6eb0e2d1c5637587148e231bac388470f8dd61c3a22ac03f08a949a6371926890af010c42b47418e82002a942c0cb25094a1e08e8f20a50b0f449165283823a2c2289fd13f1f414a0605a807f010218da93fc11d1e7149f693e82870516296a93ecb2104fa2b1a93dc3c90b620e3435952799bae3a440b08eeaa4ef18bc10282030d6649d625584ad004949ce317862d010e4672938c021003210321c7c38f081a0064257445581a61154936526f87160f1a936c081016d49ae323819f042d49a637386e5191d489e00e840b244d499e25284e2a4cb100c23652639c7237140b08e2aa4c33d1c78381751c99497e00a801702ad1bee37186faa4bb43bc41f525b8b5a19940da85c4a4b319a48b7c6e322dd495e35f86430deb1b8c37a5255812237c2929c7b30f3721a43cd52518f762252927c3fd21ed49360b08cfea49743c41bd5249836a406237bc6e30ded44160f89104a48f3ad46fb81611e99491624f85570a8145be37a889da2de22723fec8690ff9490e2ab87208f8737a40b08f3e8df71bec3e151b98dc646e437a523d833e48f2920c2a70589211642288690f6548fe0f6833522ed48f636385ab0c8e09f40f583470b76085c42188830f3148ee15282f2a20f441c34a47a58cca06d43d282588f43)) (q (ReplayFast.packedGroup 6 0x4e8c41a8787105e20649bc88772506052c50c84f9144921de1b58876a63f4f642a7937ca3f70a8c19651db8ca20d743885127a24e476c9c78bcb23f64c8465151fb8ada15bc63c8c3907fa054c08e93caa3b7449c8ed8ca3224e4c849d98c790ad64eb28edd1270af215b42b78c791872127c1fe853f105e20d440c8787023a13ec1d98c9d0da646c48ed8b20a24f47ec9c788350e9a482c44c936f263e2f349d2868d02a6449a9d2c33927d243d29b7d1fb271e20bc40c87bb0ada15bc9b75223a446025a9b7d3c5175a2e4c24f811d09f60ec41d993a5178947ee9b7857b0af2505c258854923f6052c52293b127a7462444851fba7a61d348fd93faa82f15442079417029629148e493b0a82f4f4c3a6854123f61264630541586a24fb29e9d31f27a629129d8d3b11431504e0788124a8230a9417a540f83d64e129e2c153278950360a9887aa24f0ce4893540b82b23d3243dc33910f54f1619c93c4a8131b343288710a80f1b3c3595405a642150aa01c061022950065d089e917062efc24c83fb0d8a19141cd84bf083202240b387c2a76f1b249db53fda7464ff42b59378a76f4edc5a953ff905e2034418923318c232646068a4509321b14322839b097e16f407e8107032e2dd43669116a7fb150429f814b07f627ea9fdcc0d243229129decc6109324ef29fcc1970b754fde33786d70786174a9fac3f50c014fce0838a44a7cb067c36385baa76f1b145b453a9854a21ca9d3c61906254e3e9d3856b276e127c9bc8bad0a92054c9c753a7a7ca15249cc93a8a7474e8c9d3814b093228629f8c6430de54fbe19f8868a7db1b0437b53eb8d9a1c429f4c6090de94f9e0fb8636a7cb4e8c0a98ba1249e2e4a9f1c19f05894df69d1937d0a814f86321864b15794f7e24c8540a7bb19d41b5873aa7974f2c2a153db873616f29ecd38f0a8615c49c65277855e49dc8b153d786960dea9eac3fd0cd6114a9d1c5410a8612641fe8c14a6df15e49b75383863a1aca9b7c56d0ade4dbc2a49383029627ec512811d093e4a3441787bb103213ec9d183b1274b1b4c33685db03660bda9c1d38f106a1d343c3889925060dac43b8331221e43ec5f9536fa6f24e9c417883510321e1c9d29283029628644df8a0b27461b041fe80ab0da619b49c15283a6de4a0a9d2c74d113220bc40c836b10ee484435b8331274a1bd41ac864b154613e45575283a50605fa9b7d10f26de30829e7d3cf1f8d4f4e1a893d19f8e3d3418c8fbaa79f0c647a653cd823a217c9e5d36d02fd1d3e3a7861aa7931bcc9e3c7a90e3d4f161549126a78749dc19653c18912100c993c66f264d4efe309853ea77b15040a58a44a77705647c153b980ea00929dbd3990a814ed605587a4a7674eac42f53b18a9227ea9d7c6b70de54bbe36192eea75b30e438d83fd114246ac2a193ab8296290a9d4d38d0a8513e608e852909f14e8e5128a0b274628f29d3c53f0a820ff40a58a0aa74b1b8c417874d103222649d282a50d8621cc9ce860525de28f29d2cb4916b62dbc9d1c11d076613ea9d0c13102414e7e36b85d4a41306d492d920905e54e762d68872a7370ad40de539982a6052c4f4539782964e568e1871ea727081419553918bba17529c7c5430a820fec24f8bf2a71b0ff41fd8bd8a7170d5c36186f6a71307b41a19176a70f20ec36e5385815619ac12b53838cd620c43a687a70ffa226422986f3076218242ed81b304b54e069098542a6ff1adc950537d8ae24de29bdc63504854de624f849918854dde08e91e8a6eb0ff4055866b08a14dce154830ca24f449c1865371826e049a9b7c3fd0156150c0c0936d8f0e20d29b5c7b50d294da60ec81c290ef19d40ff8876a6cf01941d451a58e561c9c8d29150a6cb18642a35363894a13829b0c13f06054d7e1d184dca6bb0d4437c535b82920c329acc2af05d54d5e18c8158a6ab159c38d5353846e18da9a8c13302414d3e30386f2a69b0d6c38b534b866a4d260f6830ea68f19dc31b534590761f1a9a1c31906e14d060fd8326a67f0abc359533d83fe0dd290ed21d09014cee3a486f2a673190c35f86f2a66f01fc05e533583f6458a999c20326630814291532f80f244ca996c1a5047d472624c91c8a6572264994c77b02dd4c9e1e18466a64b1b4c336873290b31adc42c53238c960d3c37a485990b214fc303860f0de61ea439053218e9a4c7e453871ea3931b0444688590a7e22848e4531da1de472429f531b876213da98cc5dd0762174a98bc10702d94c560558e78a6271774988c5270db14c3e33885d2a61b041c1ab84bf0dea204444c530b83660ec42ed5309870a0f12971c6f5240e0c32407c39b097610543f9880ea59b1adc966852921ee0ec441792e30ba54c1e2a692b2a60b19b436983e726070fd42e9530190e620bc29f52ff8cda1b4c2ed85d325fb076c30052fb894a137297cc3a909b93f6e7f28fdb088e394a97bc1db03794bd644c86f2a5e712e477352f1a35614fa977c3570de94bb61ce87cf009d4bae35c85b8a5d3214c8fe52e7a3fa1b64972c81510f94b8e41d85dd0db14b8603e80b4a5bf1d2443f52dd81e24b6e09a8120a5b3478c01083c6a5af1ae42f086daa5ab079c2ff485387fa127c426885323561ffc40e854708a605d427d52d38a961382968c67504e209dc10080b6a59f09d413b81fd0381) (q (ReplayFast.packedGroup 6 0x53ae2df85f6a3b70d7c8ed89ad135e0a9c43894e990fe1b6aa73d45d054a4daaa72d2331061538e3fa8846a9c30a943ad54df87de0ea2a6ec56f1365536e32d9466a9b3054c08e8ef6a9af1ae44dd54d5a47e213e4278378a9a70a2c1bc54d183da0c2aa67c73d22e9533636d94cb8bd626eaa64c13503ce0c0aa57c65b0bd652bc8c253318d621e44998832ca3db12248f654c781360a7aa62c6a505d1530e8899184a9830abc88b82e9027604529aec63d26b920f641e8862a97f221c45153af8c7a4ebaa5ec5eb0b7652eea5b86daa97317ac2dc54b7907a21fa9fcd23327f152d64218682a9671b0c19f86f4a9630ce437c52778dde49daa57d1930d0149d636086f2823f007c00c811f24e9456e8b287548f030f241e2915b0f0103d607a80f30d6552b603a80cd2266027ca3580b52957100c33b949aa95319c413854a7803e4d42a52c0cf030d528e25c94a181ca0432220c4410c4210e23d5c435084618da3c8c2b504060cb23c4c3cf0706042ca4c839c8eab04e408a45ed826a076418045e78c4618d421e446f8ec2025c10381b088d312e41c1839c852311a423741b78cda1cea0d1c7550f560a420c4c03b005606242f381b70f221e243a385ed03451f3e1ce87cf0ecd4ece03393b2a4cb19cc932549f8d2e1a8c270549d8c3a18a421e549b8ca64f9a798c4f51e6152663e78770a92f446ca4ac7d106f5487e33f90e68bcf00ac2f385df243d524e1fa85fea923050c181548f81e248a28cbc63d232d5236035829ea9174f5c8e294898c7a521e361834b0de9521608e89751e61520e1c086832903210c3eb547f8c4218d411f547d8ca21b3438b442f883e10bc31b547b83ce4fd2a3cc4c1099e1acaa3bc0f70d6551d6072810aa8e706440d642d785ae044a084c1d50379001e0848007012551c6075811481cf039c0b0810aa8df01dc04f546d899a0452a35c075019a02daa34d0ef2309519e374946510b622948c254658d22518e8c2910b0615465e8cb86f2a8c346ec3c0545f83be06aaa2ec2a50589221e41d86da903b2074443545b8aae2162a2cc4af0d65515e24f84971899515619b89d8a8a71b3c29184e2a8a3180c8c2544fa20e21a2a26c75b10f9512e15490fea89348ac2dc544781863e62a22c13b05b60c12241c0c51c8511f623e804d0905510e09d82eea4630344132923121e51e3e3c78754a88301a40358302a873018ca1c543f80c60184182543d826a0c0aa1dc6bb0d7a2d5a93ad2750a3d4c36361930ca33f1c748cf8866a8730184181543780d20c0a89bc3e3226d50d63d38256a8671c7496b94319076228aa17c189034150b611581aaa8570ccc1a38349132d50a600e9132a84f0d241bd533d865a4cf4194542583f64ff48ed5423827a0462a0bcc61181a2dd464c911f15914ff634f832ca7f704740c1844709f505ce0488172a7b70adc196538b86a20d2c4ea512781aa02924bac133024d25c606780ba8f0319bc31b449d80ee055a0fad38b224e28bc3c08c8d03ea319c2a58c4b023a1274198835b16c21b241528107058e0bd43a2c7b70f591276633854b1896125c3728c8127b61c7a0fad127145e1e042bd938b0ad607d224dc07d02ad07d62a68bfb18560fe464686670a96312c372871b114622a43d887db27f609240fa833106b650745b041f5914a1fcc919854d17f6152c625897112ea0c1c64085ab0d8a19141cd93db10b610642de849b093a062c039809103ea1d129fdcc2b16220dd405593fb282e3924960832aa7b715345fd854b18960e6c32286c50b5622944519233101a21cc2de84bf05460a940cb80fd16c24f6c177538b8af2449c3c0938b111e43bc9fe538b991628bc1a8938b109615ec5b08ab506b23eeaa0bcc2b040a07fc05e94171621507e0ba8e48a3bb0d24a0f4fbd8d9a0d6c15787110f07188c19647818f02449c2bc854b0af615b42b78c4b18ce30ac08e878324223bfc6438127076601a41e58fbc8f07319c24b836b162247743c1881909f150863cb87d2a83f1ec4a0ec6c928370a94a0cc107058d1e068938a2f224e15e42bd856d0ade30ac63387812422321c1d9811d1f7a3bfc1e680210251505e0558e488f03449c2b6856f1856322c1a88c6706d62c448ee87830f0220643a493991896152487d8bfaa8130cbc15b8128a8032894621810716b54ffe8e08efea7fb1c7c64653fb86620d748f78ab4a7b72fec4b9869f0d9a1c2488293cb96c2447c55a53c586d607fc8d886a5065d4ef635b86f6a733125c27c52b78d824ada98fc64527b51d963b2876ea5070a9c199830ca24f449c2a5928302b24e642bd931f271b0dc47a0531fa63e4f142bd8579106a482c417880d10621fcc94191270ada15bc9de8331271a4e649e5937327b304745d653bd82b24e64a00934b26e60cdc19989a72812275298fd2832732449c98f93bd0a86150430784991742286419b92c2a78b153489353b380c20a7a941d1270a96153494193fca76307fc197531787f61062941c74d114e449c941854b0a9a1c7c98b53ad820e12fa98bc8350efa29140a593ff06620d6c98b53a3a39a1dca9c7d24b0e3d4c5e5228c61262e2dd2941d1270af2152c2bd856d0ade4a0a9b7c0f9095e00740ab5283a74620d43c3882f0f764dbc1ad938f2506052c51289d5274b0474a08538f86d64df617e8fa4a6df) (ReplayFast.packedGroup 6 0x25560ef81ac90531b1c2db82c48eb3366c6d684f119f517b622391108a33079c17d451381d601dc8ce4511829a4a0a001c039000638da1cfc7590a5d000e0019524809303a40894003807a3a046658ccd00061b3c2888e52808f04dc28485d0800700f4740839f00060ef473d40038a3238bc01e8e810a261424743803b1cb617b425c84e90006011c02482bb021a1dc63b888290a5d146628c87f105c239ba1dec38507550e7e01e8e810a261424743851509d200ec72d806b077a0fa41f283e3226207047478e7b1cae007c2db839f097238bc3aa85a4873f001402380490a5e0e7c3f1c7e3104d144e289806900d60c0c7374513aa463a1c01e8e810076396c2898e8f0252146401080e91c5e54941d58e7b097225542db8e6f05be395aa92c03b1cb617b62f68e6eaa4700f474081370ba30f9c29d45118266049c09080f30a21146672981330076396c01e8e81199a332c28c85d101ea048228cc03b1cb600f47408ccd19964d44010801f01e60704288806b0791144628885190d6554860ec81c0aa3f03a40988124a51f1b2c947551d81ae44caa8dc1ad05e207842ea52f78bb64bdc2e955198ca60912a5cc6b92971386670c900d042240eaa8ad4ad0879541e06792e0a9d7127c2a354d78e3e4e1c45153f18e924fc2a65c7d30e921bdaa03c1df036126b64d689bea50316bc36b91daa3fb138c21884e0a3b71294a0351b990fa1b72819c19f29cd26f624f89ba936f16b48fe49ad935a26e24dac133024926b64d694d70ab215744db89b30e12270431e86f3112a20eca8386da935b26b4351849523b6270ca6b9033112a206441d89b5136619cc36d85dd0bca26f49fb85d3136e462e1d8918a936b40cc447877f239a225440c889710861c244e0863d135a1a8c24a91db138619741fe90f7136a12944db811d09f60ec41d989bd0cda174c2ee9518a0671c249d789c093771bcc8b8922e9363210c8d049ad935a26dc4dc85591362532ca7549b1a9ae26b44db89b90e1227048ed89c3250226f42ac929d136219b42d7865d136615bc201918d13260a64a8a91b9051626ec17e9032a9d71c244e089ad136e18f44dc849f29ae4a744d894eb13661b6c442887d10861dfc4029519a7f61a02a75d1db13864a044de866d0b5e1c244e094d7080646344c992e9a64646548d052818e1227044d689b71372476c4e194d70cb2179497494eb136619cc2ac929d0db626c44428403091221449408466a9d7179432c85ad29d647f2974c5ad0aa615bc4d983b325d1545e3799513a5be1b624d6d1db138615b44d652f58e9a18f497a49adaa2626f42f2865923b6270c36a94d70db6221443e885110861edc2e191a10762264c28d852503f6046c91482f5056e03c4152832d06b226b2a89d1db13861b544dc866d0e122704a8a913929d226cc2ae89bb2a2553a61e193f72a1214942ed922903b6007c0de49bba9ae1b3c4da89bb0bd62234a74418983a20622a8ac2af2a27522c4d652e78cba16b42f292e6aa2304d4093550f902a223aa86c8972a17210c340539b83b64e6aa84c3c30dae146aa75c85129d5227644e86f2aa0f17749fb85e5137954162f586d8aa0717ac36d55018a9e43b28a7c5af229d4bce85d92f321bd53fe19c92e2a9fb054c77b54fba41622a48c251b9869e192ca6b94fb13864c8c8dc888f137a43bc88d871f247e26bc37786b30dae26dc2ab89b8a9f70d3c32594d7227226f437a889510761b6c2f289bea9ef077414b4dc186ea0c9a6ddc70913811ece36c92e50b851c26a6b8dc10d9626ec4da87b30e121cf437f86fd138626fc32d85eb0c761b6c4429233108616e42dd86830d0246841c9839b032e09ec2398993136251fc21b47098f6653dc38487150ca226fc4c98299051640f2384cdbb135e37044dd86cb136a1ecc8cd89b1073619142d586cd135a1a7ca6b870913721b9c24c94fb0b7a538441f54fb915a53f2a7bcdbb135e37044dd86cb136a1ecc8cd89b1073619142d586cd135a1a7ca6b88ad29ee1c244dc86e7093253ec2de94fd832e067c8828992a9f720fc423875b10220af425f54f79b821ecc36689ad0e2a19441a389929b77370436689ad054e1ba44dd86cb136a1ecc8cd89b1073619142d594d7137212643ad883f0b7217ac4df47b39b821c04385833113761b344d686cb136a53dc4d7835d1376264c0cf864729ae0a942d582c50f661eb43da9233111216f436e84b31b761d6aa7bd4d729ee26faa7cd1850c220c2aa7bc2a70dd216ac2f5863b0db6221443f92330f5e21c42dc84b7058d53d63d8883b10e60b1c25a86dca9bb1b6ca66c83b10c9468632091a0a64f17ac341946910c137066e0873d138626fc8edc65b230a228c41d94cc8613185418488709b8326fc98389b129ae18fc6e087110e2626ec30e86210a9617ac4da89b9073612641fd85b9107e211c8e688150fea204429f84150976154c23984750a5226cc4db846725224c9c1d889c310ce26f26e0cdc10ca21c344c98299051641526e0d4cb29ba26e48ba89b509321b9ca6b8dc129ea476c4c954f5a9ba081c4c9829905164162a79c85b0eb95376a6e94eb910a5336a6b94cca9bb177498389b10c7e535c42194eb137a53743408475136653bc4e186db29e350c48c254dd8cb65372a77c56f264953764e1865d29ba4c92a76c2fd206d)))) (q (q (ReplayFast.packedGroup 6 0xb8609d811905c20b7ab10c0d90149587e1f8853aac3b193c38b55ff866657fa26dc4c909b61aca26cc4d905bd586e03a946b0cee02d22ecc6d70bb1586601c812d0ead585e310846cac2b078c9d98302ac2700b43f08757000a0e72b08c0d7219d583e06892e0ac1b0364216946eac174bfc2fb560984d218dab03c61d0c5608fa041c085010618dab02c0850819580e1588024ac03079430040df81be124a084c18d021157fe153958b2a6a0b1a910c13324411f8e3f1839ca67f1bbc99f55fd8696495c96f92d6a9ab0cd4a6a55fb85620acc8dd55f987f21052afbc28b264657d68ca8684abe70a1c34155f187ca0f1a612d5f1184a157463555f18ac6156461755ef8dda19d439986a10c6d09de26f84dd0d9e452a137c2770c5609ba12bc65f04ad2bde33986750cda2bdaaf6d1630d9a57ae3118716abb7576c21b55df8aca577a21cc3bd087157a644b95e7a46616f2af2c5b10755578e099921aabc3033c95755df8e3e443c3c288a6abbb0354867c0772265430629492e69d0b3a1486784472181576e329913308813fee0cf8ffaa8eb04aca3a43a7874e56fc1c38466abb3164c81c55d7878a567c1e4547781f251daaeac06f01820252112c2250c6d57267c995c92ba7019c0318186aba310bc04f55cf87ce01b2ae6c3e508b20f12ae4d5c92051559e06c9566ab97116c06980b68a33116405b42478286146211ec23d0c46091aa29c019002e003c00f94528fc71f8c29755c9a6c23e4aaddc1612b75571e1f483c8ab8b10c404f55c381aa027aae0c0d5226556fe1c283e3074d40560e29014ab7b03242098094ab7701c404a55b98daa15c4ac655b787ce0f12adac075019a027aad9c1e1228156c60748124ab5f19cc39c55ad80ee2202a36c0eb28d956ae007801700d956a6006801500d90b7e8b28114859f0b7c16786b2ab4f0f44222847e800f1d8400355a5870e0ea2ad1c5f903ee4ecaad0c2cf0359567e33785d4ab3b03e40ae559b85b6451a03cc07900f618daaccc3ef075555d60149574ab2f00a409783dd2ae956561188298ab2701bc2098096ab23152cac7c6cb0e25488e09b94128fd3033489947df805e0354036448187ae0314209806f244612021dac3cf07060ed41ce87df0fd15636339873aab170ccc43455898ae24f72948c571252151f61af947c88c711742318636ab0f084404b558587de1802282c1370a0a04923b8c0230359042e3b8810aab07007405c546d827a51b2ac0c01b016955fe03080650a75136617084d91cf555f636681acaaf708fc12280d7013d335e69d8d6b0582335aabcc67f1a59395e356869b072612e42718e56aaef333c0978d2e98a3179462852398b5e2d9c2f28b689a7334e491c8d3eaaeb47ac3b7810aaae7033403a80b4aae300cc0178244aad718bc35785b30d36090c11f85132ad555be0388092aadb032c0618cc2a46f48dc1d4556b85d606b2a9cc13101d204520d1c1a30ca21a6ca9c87110e2e164c68e41a3834655a62d7943783ce50dc2fe5567885a027aa21c2fd28860c0a69cc1d1039a34e2ab1d4310e39068e328869b2a721c4438b85930345001e3b58006aab727e42f089f68347194434d95390e2e18bc0d1955b047e09140f1956302760c0aab2c4d708620eb2ab1c6af0b621a6c177954f060a050c09a956308620ea261fc4b9187d558e356869b09c61a8429086af05de34846678d2b1a2633ac7478d2f09e20b045a6555b8ca21a6ca9c87110e2e163caad556181a2557e132829eaabb348469a8ccf194e059ca97555b8ca254e44aa82dd03461a6c38887170b6215e42a5854d0b160eb4aa65557802a014404f4cd38c4a18b42338cd319c9553635086ad0a3618943168467199e34b46958d2f1d1e553469941a38ca21a6ca9c87110e2e18bc2c781a32aae08fcaacc2dd12a9555e32895390d361c5c388858f0346353609d8ce783c60c0a65dc03b006e32ea281c0750171068e2d785b1034651041e341a38ca254e431785af0b66068c8ac81c0834754e428181a28b9b348469a8ca719fe0594a97450383c61abc2d9869b1a4234d4667952f02ce329ca1682ef05f9068e328869b2a721c5c31782070486339c23085031a8617346978d35199e34b468c8d15197204bc01480cb0cfe00ec0d14d439a8635840e58d4c9a87074c0e68d428a070f9c2814ce78c4a18b423680cd00ea153404f4cd38b5e339c66e8cd319a219fc66d84450b8230d2aaac7f3082d554ea978dc2aa9f01a4aa755518b5e31b42f58c74a95f18eca57552f8b5e54baa9cc35f05fa54e2aa7c06b0609553622284ed1821552e27095498272061aaa3c59b0b221c3aaa2c133030d550e09c8118aa830c340b6877b0f9554fe5f285e117c554e6a9c8d7aaa7b03ac08b552faa5e54ee2f285eb146901260988048aa731c1c6b849558b662552a9bc7071b6954d688d87acaa67006404f55318b6e34a2620c03d007233ca61fc5af1882178461f552f8b5e54b651e85e1146d54ae2d785b3038154a62d785f6aa4f0c44a92c6190a894a96322839b2549548e6c984b91b5d3a3e69484b91a5d132e2d884cb0755140e2d785b10a060f220d1c24f034522be45688af00d93a1e2128e8187d60ea2289c0310a2539ee09d81189caf16bc50c8a170bbe2852717c5af18ae33ee63085df18b9333645087c50619) (q (ReplayFast.packedGroup 6 0x17aca8188852466210ca5c868307260e6c32e8a93153a5a3632791ec8e975b44258968d028e5b9c2a686ff0b265bd4b7c8a4519325b3c606834d2d1e1d2c00f819729815be6258828b2d2e59847c956f595822b2455c8a932dd31b1431d85eb09320e6c1fd96e90b715b9eb4696d12dcd5bc6a8183790fb62222b74d4e50a895b9e25896e70d9a5a3cb0e87170046007c31c83ad2982065cb7496f1148a3264606834d0e955bc61459039069a28ec4ff839b20855ba65608ac915261b142f5839b0b7248cc44296f4adcf12c4a9e8ed72cc240e41458b75148a5b5e17e96b3820e3b12b30d6d72dcd3b5e5608ac914da26ac2f581072dae3b5cb308ec4ad1b5b443c8830709625acc2a686ff0b265ba4157968d065a00840f481ff075a41ecae496f1069a28ec52289ff146626bc2d5863b0bd60fec373865f2d215bc65608a9307363e5ab74d6cf2dd25bc41458f92ad675b44b5982af0d9a57aeaf5832cad675accb74d6e92daf0d341a48a6cada31c1c1ad96d70bf247d4b6856f59582540c56456d786625ace258943b2dae5bd45ba8a451932041c0cf96b305955bd6b7a96d7896250ecb6b89aaadef197c34156f585165bce17e9030ade312c4a1d8ac114da26ac549863b0bd6041c1cd85b9108e212440887b5097e1a4c1634f11823a156478855d9abb23e4a68bc6410cbe07ac68b885aaddf052c79d51a7803a469ab76c49907f60dfc2a291ab0fa55bae79d81651bc95ba64ec834713555b9e1a389d8adcb3e542c9903eadc7052c7a356e1809e201c23f56df80ca5b760348186adb7052c7aa56d98a521b72b6bca6d054a041cb6ac2c72d670dec3d787d2a0f741ecb598ac8ada73b347af81611c255b46b608fa8ad9f2dd45648a451932447c60656cd8bd65af27fdc3471ff55b2e035853aa60714ec2e89302a40b06cc90256c9a2be09c413c96c783ba5a7240ac81510c15b16138826f0cee4abab61c13702495b062fc96bf81b6061a844c1e5054141ee145827d164535ce6b98d6f0eb53c668448f1909ea41eab5ec5e519295aee042807708795ae6a3b8156ad6f421c76684b920e55ad624c8544a7e74fcc5ba56b3850e2972b58d16124521492b57c2b52c920cbab56c6590bca171497286daad57190410c56a9a9ba4682b53c6630766214c2e356a58dce126443856a3a99a1b62b50c30305d95a7e13c969d81a20a82860c6bb21815a6e42885c6ad33413476084b9208522462b288909127157c390461b87f6186c42d920b1062224a978d243093e155c97888a0ad2f5924b47569580ee028ab49c6b92a064d149b95691a34220cc430561d8a9a5872343c5eb0c7648cc3cd8843297208642098686a7f317ac35c863b264e461c13d88a527f208fab47c2af2d1a03ac88b945f05d55a3615794c10356019c0ef811505d55a2e37586510c6e02140ab56898f4e1ef2a62c69729894cb60fc932c826b04d4092568783fe458ab42c287264d02f696080bd00fe0cb2b41d511024e04c417556818d7e59dcb3fd4cd2a0559f608e85591e6d59ee1548153093e441c9b956798ada4aa2b3bc5eb274159d6877911b230a18448bb56738c861afc2dd54518d6e1f4c3e8874921de514437a53a18cbe4e82b38c03300ba00c402d830305cd59bea2182e8acdb00940229638acd706940ca512b892244aab2ad6550de91d3e1fe874f270959a60fd823eaccf59243c856658bd6598ea5f9186acc3553cb2fc1e70c014c9e32d863b264d59765d08a19029a312ab2dc65b068e0a2ca615659868e09f40f5926aacaf0d241a3899cacab481c8bb525b8bc2496ab29c3390dea223c88d91770c2245bab28c55f0e3d593e1f483c4a3f30a1c8fc564da78e1bd2b25c6c72a05592600d801f02ad4b161fd92c4ac8f537434156458c8e1b1c2f586db296e4f926fcc09106a637e2901c65103f6480ab21d431230d59061aa81eb04fe44343cfd26b0f3e226aa59c55f18954fbea59920727dd58fe2ef925aa6b70a9c19e935aa9a30a9c19d94d098a317ac62853fb8ac64feab15c3372c55395e2938e56a8c316bca3053c38dde4f0a44ec63d113957de31e916e89b304ec26c47e387b21f8aab5c61f2ad5214e2ae8852a4f7011493d55f38c7a57da9d0c63d2be5047e02d811e8c2f03a49d043098c2e0c22a49c1e7292551963059464a587157c96152278932489a445c65f111558e63369638a44301049105587818e561aac9c0c52b2511a61e98468a94704b4a5153b789624eda0fac55303e908ae06b822aac4b04dcb12563d88b64a5aaf6c35b2bd9514e0879452ab43077cad0558983c25612a17c6d52b1107260e4942ea97318eca5c49b78cc626daa12c35d284950b60ee942ca88f0314a2344838196120a9f0c63d27c126be4d689aeac370334b0d47e980ea1fa2b1dc13928e1000e01b8002877b0f8c1de4503819a140a265c3ed099506de36981b6aa03193ca80530987c64c228b4c3e322d1457e019915ea9f753ec8bb56398da64bdaac5c333050e562ab1bc7db06fd58d61a582872c67471ca4456038566580ab18c7cb0e9a1512920c6bd2481042e097810aab17213cac553758aba4dd2b17d20b11361bda9f5c35f27d558b62ad8542ac570534a7d830eac53484c18856278c061824a31415b83c6056a115c1dd04560a82b12c50b0249588e43887b905e5) (ReplayFast.packedGroup 6 0x3834a1c92e1228a44f407896cea20b04eca384ec796e22dac19183190e561c9c12b81fb0e7a1bbc25882fd2a7a3b1c9d996bf1f460dfc7528d1d0faa44b40838167122a379c7d4823304561eac8824b6b96e21cac39382570e7a12c480c82fd1d8e4ecc08c96bf1d4a40645b593b32d7e0bf4b6b8fa302c63cf2b6bd0191486275c89686bb0faa0de4160943b14712dae9d996bf0962046417e833106f21f548968b6b020e3a925b5cb730d765bc45b5512d90761eec4eb86bb24761b6c0d993912ddd40660fd82af06b20cb2763c2fd1c1b3e442c9903096e3095c99a873d09623834a9e96d705fa3b1cb7281b7225a4064b77810715aa06d45b856ef938206d451f56eda0de164c7d256e79486179451f533586b24cd2706c1fb09620cbc19582a3055e0adc19896d705fa045c1bc822f1c1a35b47638f5d0fa6058435d96a514615b962bc906eadaf0bf481556cfa5b650e4970913cad1701849705661893215741fe8546a2f319748bc53b18aba447289ed13d1df205ec72144d9836a5ab213ac5e50d05095e39e827504ae49f41b593b084af095c13a873d2cc21c9c395836b064a13644d48a4313825a2c3eb837ead17197c3d3884310825a2c8d05697891211b226cc6ef053212c4b4b85930aa234647c987ab1bca059c75184d91f215a5e7cd90312cff45140319360acc309d4b3093b1a39e15e49d8566185325b923d2c5e50f49345e2778a2684af09d439e825724fa0dac29ec1ff0655095e13a966106d60a6439e82570b2659fc4d48a43138228c43738f3b227a0dfc29e8d170fad59fe14c8f3b1f26052c1a68ab684af09d4b30836b05321cf4b3f832d03d25a5c4d48a431382197c12b91a10bd628e212bc72d10c21e8412b8f5502f24142b4bc2992db62adc1a69038acff0a6415796f2acc30cac194862b03fe1a9414c873b209b15e481f42e593520a2c521427589621cf41b482e506320c7c82685792cc206dc157967f24fa19d49ee827504e21a5c03e9696acc30abc14c85f90cea4f74a3886972cc159fe17283192dc9579e64b85e119394136172831f06321cf41b482af209a19d4b3f827b04ea09c403e95e7036e4f7434b9697a26259240ab81c101d6076417655e7abce0b92b3fd04d0cea0b9418f83190e7a0da415784b12bce4f7434b903f0bf251c4b30cce72d920bb2af3c3192763161c7e0504d85ca0c6439e829924fa40fa172c73d05ca164c1b482af070e49f414c8f95209a290cb778c8aa09b0cc482686bb2cfd413679d837d227a052c0bc87d7156e2c4c3d393b085cb1cf41b482af070e49f414c82e514865b6c64542e58e7a0da4157838724fa0a641724d5d9d823d540b08e0285cb1cf41b482af070e0cc437784b12cc235747aa903f062e1cb4393872b20a23e6c2cc837d209a1f5c3d395e705ca357425c81612086380c219c421086618dab45c1b3036a17742ea8a3eacff5bc451c566186d20abc1c383310dde35747aa903f0e5a1c9c8288f9b06fa1f5c3d395e7224e380c0b082e59d820b948ad55e7935227040bc93b183d6095a1c3c36b276102161c380850e7d55ee2d681b52c453cae1d98f2a8b7b1b141cd85bd251712646e0514382963a6a76bd3b32d7d02160fd835d0ca255c404286bb251615346068c8d09320fec76b82af065a44140a381970a8a3264418839b0c8a579a76bca4509622dd41a4810722860adc08b8ed6a51707ec1ae865128fa1c5c34f9143865a2dd42588a452a7a0d24b6b4ed785fa3b12639d2330fe64a2a042c65106ba07ec04282af266a1b34196961d028e53940cb81a70d763b5c8a180eb05d60c0c030946f0486099c1308c73287718eca5e5143834619440ab968b00ee099c1214ed783f60abc19694e5034e12c46ba94712dcd37061fd85449aeb01849d9946f048502161ae8dc105fa12c432881fb1aea051ca9e80850a9a164ca728b4b1dae09ec115969713fe5bb45194ed7ac925394121946f00c606b25a5c2fd1f450216258953d06ba0bf4a1d81a30ca207ec38b8ed70d3e18ec19390630bd6450c13d829304ce454404296612af6100c5a5865d2cfe1a0a5a5ca0f06922d2ab30d6672af9450e1ae81fb0ca2068c37791a304860bc4a5691430bee423a6bac35d05fa12c4a1d81fb0ca255c40d186ef0f220cb4195869f05460adcb0e8717022e15e42c98fa32cc209ec14a826722a235d4b4b96cd80f2027a6bac8cb146646ec3738499141e58dc2ae8d750d295a5eb4b96ceacc3090cada8f3d1f5605e47224dc183f60d7432896610a9a5b34a728dc12da30774b2481aca0c33b1483084b920b95b3e1a48b652dda2d0a6e0c1fb048601dc0ab80f71b815b360fd837506555acea269502ad2f058c0b28dd0acc30d740fd86510e2e1a7c6e054e5aaf601dc1224ed796da28ec1a496b2870f0e1c39f45bda9ca16f26b5c0d701491d2e30e8629086d0e1e37784b12da21d2c14c81ff2d9a162c2a686ff0e060e1c157969706590e1e2fc8ce7053212c408c8ed72cc2416c6b590611d8a099c25c863720ba0e1c1d656cdadea1d2cb6896cf0d9a5b32b73c30305d55b36258969698e7321460286bb09320fec2a2882f10761b6c36e85dd2d9a14a42ea86d718e55b3e13d96cf0bf25b9ab7ac74b04f65b4414c96cf03fe17e419682af2dcf47d4b309062ad9f2b0456486c50c76))) (q (ReplayFast.packedGroup 6 0x59145e1505f8612095c39f86bb010a1b3433e833120be54544d582a90dd22ae424c814d27234dccb7192418f8e15143098872a0bf095c39f808506121b3433e86bb15020a2c19896f117853d962fc8ce68cfb1aecb0e867d0552545454989ab2e0e2ae233ed61d170e23ec5e1436f9ebe54f476643099eca095c9c8873f06de0cc438396d50d760bf4103830916ca0aa43748499029a4dcc6b7910686132764b7387c722ee0c2424c8a3286df4e441548f6505fa095c39f8651040e1aec042836f03ee5c242a6858f0cfa0cdc6b4905f248209ec1bc87d32d2e5a945b252419ad20aa435d823f2052065c33f86db10fe1ebcb52924116c919f615486e90d76276451989ff06665a5c24c83fb0c7e35a482f8379061219f4a7957098ca21aecb848197047e09ecb8583372de20de4b4b8b6cae17276451d83332de15c2635d943b16da416e199906286df0bf41b7905b28ab0ccca2a4f65a722095c39f808506be1b34b0e8f64ae0f12640a697069ecb0dc40ac86bb05525c2419b81491ec95c264ff8a330932054cb83d6e325155c162ee86daae0712645dd5391810a095c39f8371272251f459b82a52d9e27b29c8c59313da05645dd814b1e811e9e32f87a7108621049c891a0ad5319642f296a884ab1e9c42182550d064e460d99390909f07c4143884f06155bfe2d696a483f30ac40fc56fd8cda1b4c2ea56fb8a5212f2b79c67328695b9e199969706f20a3cac582a70d765bca184c3332d2e0de414796fb2b160a9c37486bb0c2a0c2434a94e70f7221fc3da96e6adf7562c19982a70d765a5c9b983790f8e0a3cb79c7b10f7620ec92096e7858e04140c44b718e7a27acb73834906c62dc2b73c73d06c62cd44eb833716e30bf45b856e38dd220bc41a88732416185418956db86665b561bd969786660a9c37487d50fa653d43e2966b8c2a45daa7ac6bb29e9062636d818924750b9684681791cd10a3688e817705ea1ee4b528d6f0b26346a12bc08504ae0a342fc873d19ce5b04172836514fe27ac1a68fa2abb3054c2734f518766214c4db428d810a095c7a8827b0e7a0a3452183370292213c9b9428d810a1cf412b8f5104f65c0435d828d2bb2126464155d9ae021aec14696f109320cdc518558d8ade56320fcc1f92cd54136310863504893d4682681591ea141369d996bf209950d62019696a09b0db46738fa484af1cf40428257209a0b96172814928690b9617294d51351413639e836514fe2f2c4f5834d0516576212bc08504ae5b547a8873d209a58265218f79866e05247bc504d810a095cb6a8f510e7a41345189701066e5a4c641504d8d761cf424c8153051b0a348268a389ea31cf44f58f510ca62ee40a596092d675b8cb3f8f5eac131cf45dc86750dda15e42c98f491e8233fc2ae8b9508065824b4b551585165352a1ad6ef1ef1413619b8f79a92e4dca7a8cbcb170a23ec5e048ff806600bc11e48fb8d760e6ca8194b729710a362d586e905525aca12bc73d010a5b5412b927d06ca0a3457489c12dde05247a8428d8e7a0d9493e828d2dde07c47a88149209a290c32f9434851b1cf41b2927d14fe2f2c4f5834d03d6197c7a8904d2869095e04296d50e7a095c4e0828d2dfa2c4a146c0850e7a2c84146828f13822ba40a488fb11fe2c4ca8a840f1ef215e42c585930b1e3d147a496db1e853de67b596e30e5a16642cd8f7d1ef23dccb6dc55d0a5614b4b705515896215441b68f6a84af1cf412b8bcb148607c419b81492dcd095eb7f828703e21cf425897012e06194c12b8a31066e3406b79837c84af3d4c395872d1a021cf437682572df65b6c506848908065454b4b57038aa23d52b80c14902a628c2b7fc2870e7a27ac5dc96fdadb6052cb7dc5931e755be624c815307f658c487a56f583661752a1ad03b06fa05e4a1a87d688231044342504d8e5a4132b79c7d30f8a0c3ab77c337066a26a2b73d497061d5b560428158a25b0074896568b891e0eaa9c2c489080610f2896c02102bd3a3ea3b815e9c5742042098e128eeb1dd43e94d75a87e45125b9c0910c9a08625b5c0ab0aba060256ac52918f91eae7ce8f3b02ee3be212bd3852cc246ac3d140f98c9a216a042c0850e7a095c5b58b730e5a1c9c395836b01f22b52167ce471dfa05ec7db40f9a0320d6413d81fb0dde5b9c6ba84b1287244148a292e101f23ac4715817b25ba3a4207cc4b101f2162c167807728de571474787aa859f090c329855081f34444b45801901e203e489688811a620b3ab45d2db093a44b2888c1671f6935d680c84b11aea54e4b1d968b28e135d60fd835920320abc37782e705d61a6c6ba85990b26166c76684b10052040cb5b83bd2b124234840908f20fa074c33f8445222135d67d18ea502ce3ea46f394ad0f5608e47638d7524352b5656a82a52d9e5b9ab45d68b1d8d5b3e364810706925b525b9d6cf04ad2b565b9828715a95b9e521828713815b5e2a8906e96d7095c5b5836b2d9f4cd417e96eca0c33934783817b1fd93b1e7d58efb02f63912706cf3d1f5605dc77d4b719f46164c8314b6b96e21cac39382570e7a12c45b583191d8e3834b0a93b328e25afc17381a70456042414f80650c0217548d383ab20c144f689681671d223ac40bd8e2aa25b37cc6e2817b1bad41868308fad1d4a379c0b396e6a0c3418c2c590609c1b) (q (ReplayFast.packedGroup 6 0x5c4c25886a50daa0cbc1938b5b280254f419882a519aa53d2499d3350de2103c25882fd2dad0a060c4836b010a1b0414089bf051b0d44a6588d48503021457b889b0fb60dfc042872b0d822bdc44a883b0dba14b429586db0bba5c4c44d87db111e473444b88510ffa0a14140828d12660dec1a58351132524ce4998bfb126e2fcc0278807090e4dd45ec93f7180e496c601428d810a2bdc44d87db051a0dea5dec2a529e90a363608af7111e47340fd833106960d441469019028e4a2c517428d85fa2d84945814723f60a324c9ca2f13aa12644c94af78d824ce437b8351146d2b960a5816c951b0d2ca0d4a83828e475a4c9d019028e54bc2a283f72319236632c85e50b8915a6919970a85570a1c1be4189855602142b481890d8219ee33d9503176519ee31e887f0e921be41a889e283131b040c485530e5a15b433d8837155223369cc881d2e2520de99191c5151919ee99a82fd2dc906260c4863d0d8219ec41b889b0fb62a3441cc8d5134120de37c932306620d444c9467bad0219ec44d87db151a2aca33dd3231565062610386c10cf620dc44a889b0f621eec41d87db2e26540c36e852d17ae0de41478189161a473c9ee83590daa2d6241bc63d17ae1be233dc63d04920a1c26c88cd0bba23640fd86530df20cc41a88a2d0b5e19b436985d5231a04248ac904d298e08fa2b4c2ab150615a4396857f0b0615bc2b68b8d174e2dfc23a8529214915a604286c115ca540c5c080850d821b6cb899503055a1b7429685f50be615a20c4c2a503120b122b4c0850d8218f437988950f76177457b8ae30cea226c3ed880d112e1ff45de86d30baa174c0d983b105e60bdc34983ff06fe0a3c33d867f106e20e42b4817b07f2113a57bc89b0fb62bda572c63d0d824cec43f4a838556021431e8a830e5a15e42b68ae5266a49d444a889b10761f6cb898a8d15512b9637182fd1ade225441d971316b20d2c5724d6f8c7a49d24c9d1cf13252a0e54180850c7a1b04379889b0fb60dec5ebc33106a22e3e8e789ac91ab0d441bd48399072164c2c78fe09073434c2cd8fec906f20e441b88d523d52b96152971c9507021436082870c7a1bcc46cd63711352356b0c803b05ed2336a6e93a087ff00a401684be855b179436d42ab95060214360863d0de6226c3ed888f239a225441d84990de2540c36d97130dba17742f985f50bca14b44668ae517ae2e3c155858f06ca5c9c92782ad07fe0d3c8328f6520750ffe53a8a7b27ee29c2156c6f106ca0a2c33f899706a2426a155c63d0de6226c3ed888f239a1b8cb93853f211a36c41ff84011eca1d6c82882ab055a0a2c14788d911aa44925ebc6c10c7a1bcc44d87db111e47342a9856f0ada493c5468a94971f051c360863d0de6475cb95814b135d2b9657286c10c7a1bcc44a883b2a06052c4f24af7850e0de41a889e495cb051c3608499203235bc2bc86c10932051c80c863d0de60bf46b7858f0b265cac0a391d70d8218f4379889510761b6c44d87db135e0d447d388d18cfe0e02466c63d0de6226c3ed888f239a1b8c2a2854107ee184c1ff840107fa154c3ad82ab055a5ca457297270aa623341b593dd036e1b5463648cd919a26bc1a88380919b0a2c14788cd11a24492572caf70dda2e3c572949b0b5e2ef2572cadb15be4fdc5724b8f95ee2e3c8c686a127b92e3e57b918d0b5e2c5a541c085171e2f5c360863d0de6223c8e6889510761b6cb8985dd0bca35cc88e924f150535ce360863d0de6226c3ed85532e565c9c0a391d71ae55cae44d87db2e530a1c1bf4bd78d8218f4379888f239a1264945854507fa2a0a5c7c4b10de2154424c86c117ae2e3c6b74d73829626b26b7c63d0de6226c3ed888f112a1b8c37882fd1ade35cc9d482a32e520d8c4e2835120c55ca60a381fb065a3006198837a971f051c360863d0de6223c8e68895107640645c74bd78d8218f4379888f239a12642a283fd2516225441d95030db65c4c2ee85e517de2f5c9fb8c00ae4f2a3453d8a7527ee15745384a8391361f6c44a883b0d821b6cb8985dd0bca2a0c546c34f29a52a0e5418a8727ee2a325c7d5030db65c4c5c08ba90bba179488e8bbd27ee15745c7572382a65982b90c0612a655c660a9928b24264a0aa93c20103fa009233cc4752bf10c2637482a9220e48fa12bc39b0d8a16ac1fd863f24661fcc42d91910cf21052042c257010a0c245e68a452a4e5c645ba5527866e1aec1538107058e1eb48e6911b191a12640a69526ae330c2412b9719148a5c8c2a68085179a51f456483372e415c9632385b8a68b48fc9a286daae47021412b8309179a30345228c8d2e0f0cdc0a69707106a482c9b954e3a9c64c5ab90d497247d5c7e0488e16ae370cdc0f8971aae3b35bca7a571b829a5c1c909830eae33095c39f5717a39a4a2a890c6bb22415a8eb5191a0ae2b151430c830eae271aecb6c56ff8d765bfab88c65d20bd5b9eb7387acae1f1864188570d854e5062b85c39b29715c2603b815cae0f053494556f1a24e3e6ab73d1cd2236549ab6ac67708cd5a5e03480670c0158a63088682a9e7067ca1d505f88ea1a0282dc65d0bd618ec1cd8475107b52e43cec83d0d0119f6b14928a843308640b7877b0f390c26184808520be0d8482f82fd0612095c39f80850cfa1bfca79951520b629b2a79ca81166e) (ReplayFast.packedGroup 6 0x1ae4a8257b78dd65eda6b7c9d51ade2742bf3c3ed09c95d7ebe3855b2ebd5f96205846cafc7044403657e187261392befd1ab0a855f76298856b0b394a2632893eaa2174a248859650afb7159463457d98122193420b57d78a3e1b5c8b457d5a2d2138abe2c6b72f8926de2f289b6afa7461c8c2866715355f3e25297ceafa305349b957cf8a625422be6c14d1b8159d6198967529295f2e7bc8a2eaebb2b445b08b59055a5f0c5af54fb85525d743dd82f30366518ca8a81ed29f619843338c3518425f0c57c57c98cce2d22be3c6670ab61c82163c6bb05520b1abe2c2a92c4d4ca699487caaf871b5c33885d493830d044e057c18b42587c2d1421d843a08b431b57bf82ca37da9e0c56b27815e5e2f28866a5330d14bcb814925315ef605593d4af77126429492ca911717940da888aaf73052c7c04a8d8d762a32bdbc67727cd5ebe0a5855f27bd5b8e3d49338858f041c19e82c6a6ef14a4920c55926ed0c4e15486e702a65b8c9208312a71303cc09446fb86861bec9c45723adc65c8a309c5590c255e46bd7856510325e4241ec5eb10795bd633686d32de9425e2af814b212e1c82a63c6bb298d530631e86f2877f0abc17780eb29810e461df8390af6b00d4017843eaf6705342a04d6f9ade461abd8c1ed29f55ebe2b29398a6330fe4340931908994efe44a888f10e647349df57ad81ea04a2b4dd69b103543fe1a290fe913b196c44e5525a26209c2189d52506255eae6bc94e0af531eb416352cb823a15640a591e92596150207cc3f901f14af635d92bca20f157c3094875836a2362309c2a90dd212640a996e30a8e1864309910710e95b8e15481532dc5490e2f285c290bf217c88cd119248549de366835b24ed5e9e32d9242aca71b9c39088a32ca62282b7bc6bb092e5bdabd2c5af0bee370abd1c0772b8554d615381ed033e0c44a9a82c89d73067c1a98eb8a8c719a40f894629adf17ac2d586e50d7622944519233107635bc43957a1a23620fabcfc66b07f220ca81dc3fd20755e7637a86072d695e6e3158242a9f343bc88d94f8a6274fdc9899508af330d0c3259258a69f46ac3a4934f2d694a6e94d924eaf2f0d1437b57958a52125c40c883b09ee4c648905793a39a4f7a434c33f10d15e46451871eaf1f1b54359578d86e23f1abc5d4690f290b4e16986b2a3e347148f8578987861b5c33792f6a57759442af92baaf0f0bf484857859c4a449c7f85783865e5e06352873a977b2ef444a540f84fa503abbfd1cd02964a2abbed18724ba5c2abbdc1530abe4c842a0577986e242b2bbbd1cd27615dd629490dcaee7078c9b05771875e5dbe77290dd097242e2bb6d1192ecd5dae838870720dd5da641d82acaecf156c927565390e646ac9df46958dca1a52b13d6272ca55d5624b9754a1470cdc35d849921455d1635d9744aeab5d54ba3c6e90f8a5d1abb2c55723915d8e2ab93ccabef196cafb576186a21bda43cc34710f15d7e88c922ea8cb1b94153833328ca53d4baec7c72eb91a56a32869510e6482cbaec8a329f15bfe38e96ff1141519630a9464a13b157cb28814b212f44649ef4869ac5e21a276cd09d212e12e476c575b8c960d3c8b757598abe472204bc06f0182025a292c69d0a495d5e28f851d09560f1a14bc1d7052d549e28f851d0d521ab425684ab008a549a8ecc6ed0cea4762baac87f2e255d4e2948feaaea30a1c8cb548d80ca5232ba7c4b920ed5d36083974ba12239ec772539182963d32851c14d27213c960a48f4c9ce7428c739817b1e4947ae8f5832eae930c7c31b5747acd621c2ba2c4992675549ea938636ae87100c21d574187fa054c2ae84e6ae7f0fac1d7573d82a64a2ab86c08302ad5b9e0a684990d760a9cb73970cae77041c1a48ec52a863e8ab9cc1491e7d24ce4998888adcb0d6cb7253918dd20aa49c84e8f81063a3ab9bc1671bc15cd61ae9340ae6723ec5445731957a1784561572dae5a1b72b97c33514c95cb6a70887cae570dac963544d8dd20aa4a2686dcae4f19b42e956f7a89a44829f3c65103464f9a866c2872ded426684c870721995c761f683aead4719642f296a2adf307b419a96f8adf70a1c32f8684adcb0dacb4356d78daa146ab45c6bb07364a8cb8554cb9d8e1cb47d254c7892e5beaa25c34b06a22762a0dc079014550068b89338a71710f4b45843ea6770ce4a255275a23659aa87fc2a90d8243fa8fdc4890b3d47ae0fd8368a2b312640a68544a1ff125c87f512582a6052451950a58b26427a832c32f06560abc1b4418982c237c2042c0850de21cfc04290650311426e2aa924ea0db05d4744506586721b04601cc030ded40ee335885a9b6311142e14d7382924dca6b7c6d9096652e2601c339126d2f5e02180450bb50a0631a824084eb196413a41898312021414086c1051a27a257bc89b0fb62352489cbbd112a1bda140c189010a0a044894ad38daa15b49ee49938aba493a489c913126e244c9f64937913624ce3ed837a92270d3c1a889a6921f2b4c13e8a68850b2ad413e8b10850306240428281050a4cd4360938b238e1bda142c933266a1b0437182fd126e19b433a938b0dee225441d86db0dba074c295852d050a2b4c58f85ad17790a161428d6d20de163c836848710062ef4489890f0ead24de99a82fd03f61b8c57b8895126e5b9439d49379076))))) (q (q (q (ReplayFast.packedGroup 6 0x5842a0cc3ed006a00fc068815aa43b413c76184b92089401e7e98feb09723ad26bec35d2ce924ce09c914a8f2705dc78d45bd9ad65bc225ac6bb0b7a0cc425a85dd12661b6a3aed1910736538a25ac4b50eba16f417e8793212a346e383908e977b402c38390068f272db42f58b74896b1d742de83310d760bf49b982a5177a0d7425a879328ba33564d5819f147512d615286bb09621eb43da88890dba02146be8d790eb612d476895431f5d2ef615286bb13da50643d680851afa35e4b81875a922712c43738499177a1d6caa18d1a8ebb16f404283310d7612c417e875d16ee245c48d89d92ec2424444a888f1132226c41d91cd0ef61f6c36d86dd0a5614b45b2855115ca103c25c90770862109470a908502c203241c096610cfe074c90e475d8eba0a942de808506621aec17e86e70932244c52387932f561eb2489c6e70d7635e44894bbd89321b9c083879319aa4daa3aec0850b7a0cc417e86bb191e28cc93497611af22ef22dec5bd010a0bf4834875d06960d24523475d8b7a512c5bb45bd8eba5d544ec9373166e0bf4b9d834d14da07ec328840f010a50945b6814729ca19140cb85bd16c95cee04290688f270d24a0c475daeaa12c417e973b054a4dcc0428a330d7627b451d85ab09321b9c3ae879324661d349458147284a4c7c0cf89aaaeab5d54bae89feaeab0bf4baa8b432ebb02148cd575589625ceaba3c0a32d2a081419657338ab24a729a3c1ff268d59ce24f8555245d48aeb39922b267151567d187071f514dce7bc87c72e665154a4b8a3302a64dcab99d7332e8e3de43e38a45148e1adc8bb887f2a0628eaba3c54b28fa3de43e38a452a2a26aab99c2c70f8e3de450e572f89be129c1d4557581ca55d2b93c5dd2fd945de19c9176ae471adc36e887f22ef1f143a493e922ed5abe10196aeaddf0ce4b77411f80a6047ab7fc56b2f9d4c7e362931eadef1b0495053e78dd64f9a8c8c6c523214f9632393e4a4070d7490155a1832256828a0d14100da00fc14851a58dde4692b6dc0630c0159d632890eca96f191c2f093e5296e4b5aaffc5e119314efe19e834114d9477e30e91dea1ef15b48ef487395124a2459e460589324efc37a86050c0e21cc41790f6aaab041caff54fb8da65c9a30ac82f106a21cc90586150621515e2b686d522914c6e239843c8df7192c37d52b38d9a4aca8a4c73322921cda851c069214548fe0a48f7aa41f1b3498351fb8da64c94b938553263545e62f285e116d143062399554a14701842494d6fa672543c92d484f8ad647ea185c1f106150b1e6b796ff0f8e021485182c7109e1aec60190c1191535be19c83370f8e021485182c7109e1aec8bc90c11ade2832860c4b1185a43042a9856d18d2515cb89881d09f1430635d9325191213648608b13255231a28bcc339066e0b1c52151078c7e45e2851c2c70d761f1c85194fb191d428e16387c72e8a428c5234d6f89325c8a3d7d20f15690b1e1548d6f0f8e0214b6d972f220e5cccb3a92a92dee1f143d7923f061607c452a870925120b1c56857338ada59d2b97c337066a600c94489a0adb71f1c6b78085191a5454b6d9344adff126435d82a92e8e5bde3e9837aa89b0cdc19c8a46909f35bc42786bb289a53ee19c8c02a89b1f1c04286bb0962323c94894ef18d23224a2b85290b5a51329f5c9ab251227629a2cab925122d92427cd6f0f8e0214154884f0662441c9a28f7914654d169489674a20f1aecbaa484f909e15346b787c7010a0aa437493452a2a441c2b7917d0d2e1c4432897331565441e9f58c84909f35bc3e380850d760aa4374910706624d14a8a884f29f64a44baa96759ef2287aa7dc6eb1572321458a81a329564fae47d8bfea68b3234640929129de16ac6338c870bc25bda883c7150e26194436682fd20d20cccb974d6f8d76126418947c78f8e1aec8838d6f230e5f2a907d28916c11f1e6b7920f230e52cca7d93eb1ade483cb3a854b21da19442af8d6f0e3a483c8c382a9190e320455a86b9247e0cd49a287c70d2a17743dd93f705ea13cc63354fba7d635bc8c28667230e53ec2a58c14a9f735bc8c391850cce30549f596751ade4614333920f230e43b46158c310ca2155c35c97d3066a4d142ee94faa7d75f146b791872fea322a6b7c8a10f8a48fc6b793eb0d72268cbe88ab2a7d7228c45087c5247e35bc41d93eb2fa22acca818ab4a7d7268ca8189a69adf22843e298051ade1ae435d8a152fa231226b7d8010ca20aa4c048d6f28fa4fac2bc8f7911461eec17a811b10761b742939713114246acb7f85ab2a065a9451756ff94562884b7f97670a3a28d41e18a069adf602445187bb05520bcc0d9883b0db61774b89946511421f146b783372fa2518cbae5809b00a22843e288a310766024be88a152a062862c04cc492a06312ac03c3370666272ac02d8010ca259d42a590ecb0070cdc19989ceb0036004be2c3392f896006451883b300222a43ed833706f5600651c86b930015f4619b97d0b003540c52157ff866e0ccc4eb57fd870a0ea29d3c7c523564e9abfdc65b0d015fe631f8a90afc71b3c26e84e1074a5f8abfbc4e109ca14dc1d453a7a74e151abfac55f241d5fce314843eafe31b3438957ef8a4e1682bf6c6bd0db55fae37481ed0c82216abe1c1b32f862ababf4d4b92a0a0e4c29384dcaa0b) (ReplayFast.packedGroup 6 0x4c4492b416b8cba417a081d19f0a6a1e942d586cd05761ad495e8ca31322263431d9269191e040c295852d02d619741fe8747106248cc421885b0b761a0c3408209039e11e20b5c6cd257a14d4081852918fa149c3d28ca3233e1a7434b8c3d0ad6542428d8ca1076219642e18851110a4b5a081c535257a1b34647849924d226344c88ca3233e1e9415d86b5148e052cb458c0f0dc230f40b58103110a5412081c63b0b5648cc2dc85bb0732040a0b5c4990c1e19642a28ca1105e4f0441d912118f9040e421814b09321a0c34081cf019611fc40188010f1a1d5c3b082090206216c25e84011026561c3be816a8dc34c4c370447988f21e3a989c87f23561d1a95ec7a5257a4ce2104c1cf0412062c0d052bda33e1ad498851b98c86512499c47479326323a3a0c741011a1d1a8cfc7a50d9e17ac29a8c61191a46e461d89930f4a50048cf51b98f4a17ac29a85e1193e17749fb8c7b0d9e31848cf9339112a20ecb89519f8a6a1b343d285eb19450a5e0688263052d326e1638b86976b20148dc4b0f8ada02143994b05a6722bd69c38894952f4af438e46618762178443345358a6a2bd4334871906ea2ed42b3855f0d9a1ad43308c2d306a4cd454b46618cc214d457a91bd114620ec3d29685176a15942af85532626319a330c53515ea2ed42af87a52dc6467a29acbb50ace15942af85530f4a1b3435a8661185a31a429a956319112bd65da85670aca157c2a987a50d6a1a7434b8af5160a326cab18b0e952f5d6c54b4661b05e198432d8bb50ace157c6158bb50aca157c2a98c870a6a319ac1ac7c7171960bec1787a4aac71784ab1519f976a154c3d286cd0d6a1a7434b8c890aca46f42f0919f18d1590eb2195048f6717843d95563aac61b6ac19c5eb30634ce4988c8871129467e988919ea0bf17ac82f56e3adc646f2988c3b11146146c41d93108a6b19dc34e86972a120f0c9fb853525fa176ac17d6e32309085e10d80c7042d60b6c1685950b2e3fd2c16d0d70b323f8298ed1cd26394af692e92bca7571f1c5e54bb58e3e2ed4c17982d0f4a1b3435a88a123564f7c451883b2a064eaac17d82d0f4a1b3435a871f114620eca818c8a976b1b3436786b5305a1c7c451883b176a1b6ac16c7a50d6a190c9e4582ba3c250c4a825039912a4ce2810c55d2d3539c681c8e71049e4082c12c15928de07ec121420d8c320832c0cc0d728dd5eee38e89e6adb307c481d569ba572493aa8bc499073612faa71c39b29c64c7aa87d69b09f553a61a2916ea97f17dc8735451a61613ea9d0c085248930ce61993b0a7234e449505375a91a037a8f8c559251936c62ef8865274132566d886809907126432189ba978f47c499147a58d9e2f1c3d286b5051a28525e3cc830f4a2f1c35a97612eb228aa5e3c7a5178e320c44a883b192a4dd4bac93130d6a5b6463253138d6a1a7498953758f4a320c44790ef26ea157c641888f21de4d546135375a3921c843338c26992b223c87785530e3d320e5e38c9519064b36042932487d30fa40f08600990732542b685530d2e2f1c33687a50d6a4b346329795112a320a966cc950ada154c5e3866d0f4a22343e992cd11aa2882966c6b50d2e4b34bca86071ef722543794c9b8cde53a264ac7a50d6a326c44d87db147623543d24c83aec228aa5e3c7a50d6a2f1c1468a34978f2f1c3d286b509b20a3451b4bc7978e1e9435a82c7051a26ba5e3cc831ef61ad49ba8c95178e4cd456096a919314dd67bd86970cea021439a4c838d6a1e947bd93751ef62f1c33a86971906225440c8bc7010a515c3998553058e4e645d4537586d60a3451d4f7b8f4a1ad47bd8a350e3a228c41d82ad146d3dee1a8945106f5326ebb08a3a99071e9435a86f706720cc434f972b2ec2279262cc63d0bca545a62ac63d11b2543c3794c33a52a4dd23d2c6cd0d9e315451c87a51936427464147a58d9a28e43678c550d2e1c640429245186631645e091b1163602ac3d2856d18e25eec64147a5a3622c6c9928c93192e0a1c3d24c598d9a1b3c1638c54979352fc8f04bc7858e2f0a5e2cc530bc231625dacc5f0bd631525d5c897173f210c9d04b918e32021253dc2c713c50836106841893cf279c5e28b911792196c53d8b9f212e2ed25c8d819178e2ed439e982517562e4453d8b9f13ce05640a58f831f0215d42948f7ab04b2e44c0c8bc70e7a15b45da89e730170564c054b91972260acc124b9197222f24c15c55f176960a63398466b04f196c449582594f602145cf58238cb61594390582188ce607e1f383c8b03b0a1c88347658eca51d29c8d1952df529ee9c88bc530322f1c2a5873d1792461c45487db13ce606c53d8651180243b2c0dc65b05160d34a615819978a279cc0bc63d302b0d4457b86f8b023052c7a45391976a4e44c0289e6b01f05647c05391b01e15ec0ac8bb52722279ac07d80f17922ed44f38159029660447c1581381560a1c746916b20ad2e46c098b910aba2ed2c09d291175615645da58118ab215745d592911721603e5da89e7301b05642af980b82963e0ac04c14b1ef960160ac97b8b0030fec97857f58cb64bc2be9c3c908e15f3e1459106af97155494e57ab8e924ce2baec3fd0cce4bc2baac2a50d9221c2b9dc28703d65aaa7bac4750aba3dd2b81c73d260d5bc61989500acc31ff4229544b845e)) (q (ReplayFast.packedGroup 6 0x55a439f8dc284175a84bb696bd010a082c652873f2ad23354a9b8d8699ab0d341a89841154d3296b5e861f0d36329466a854b0e2d335639f96bc994b3294383873e994b1ab434d84e50b530b6c17e420bad7a55a40428d3f0d5a1a6c50e820b0e7e068c3838cd509ca0b6c4ec420bad7a55a40428a1d1a7e3294b508d870e7e28ec31d85af148219642d481a32a0226ac4ff8a3304160fecb484e7b85b639eab50cc990b5e327c2f096bd010a318430f869b05fa5a849b9854b269a2f326a0cdc31b2616dc6a050eda1da34d2b5ed5691b86364c6a085b72d7a3262c21c0eb093561060d18c62b07f046496485492a655b8e64c96e316e9326e64d8beab07b4f94bd094d0b07707948cf57238b665c8ac1cc5af03ce43f2c1bd1fd0751548ea918ce8b063329c68c82111a2549369268cceb05f021463157b58726138a8fdc3fd23f55e9621483a8af2b1344bc956a389c215241d45531a38e495a876d5311a250336066806c986f187c2a590ed034618b435685b10d360b6c27097f70a4e16542bf843d0fd230da6b2cd411aca084465b4cc983b6215a2fdc0650bf530de312862d08da16bc2f58da71b7a33242248c37153a1ae4b51579387da5792bb6c5eb2d7b16bcb5e57618cfe3592badc0e924e55d462d982292e4707740d555799a6a55e468c56e3833e2b22b6cc2a70d8e07b40cf926b24a60b12b58c62d0d5a187c2d8869b07d60fb421e84e107595a8639f97a4ad17021471745fb80c617ea9f9d3f318c14b4e25285310d964b4ab44ca3b0bc22902b16c56d0e6d49a6bc987728f4749a44504171811205c23cbc7970f45589e1439040a3d747ac19456178c3a585aae7c27d051623e2a2dc49f28b5558e32486b70bca54349504a71ab9e558c53855cf94ee154c2af8559150229d4948873d14fa29fc04286b714e65bfc252853113ce5b5c2f286590762170cad9c851110a0ab2ab1c55d14ed431ebb697c69d13434c7448447218d316635b8c58a97f19cc201847097af19b43698bd6a96b0f9c1f88466a9031adcb314399850e0e64b7d4e11806656ca6fecdfd1c2207640de54018c2e147a9fec6a52d61219e43389e6a7e3194c8f653db89da13c479b53a3808a573a9c9c6350c465ed29a4c6510e2d4ca61a0809126524d2212dc2f92d12096a9a4c34126914e1e0a593d0954b0fec0a58aa4a6570d240838ae4a6270cdc885425989121672129c2590c22094a972c1a5092d4b5e17e9070a57b19441ae81fb27fa1c5a93ac3491d4d44261a2910888a70ff4b39929508a549a68d5885ca4b702d49709392a40f0f941e451fb8aba150a8e5c6e90dea225c44792752db1467e2d785fca2bf18f437a51218c8a1afc37a505f8bb617541c5964e9ef7040c08481bd03b20ba26b7c3fb154930a6995910c960b040c17782eb03be4d8257cd1cd21de472a552c543274643a242ec3fd2c59204e364810705911e9608b953d27b51b3603b80248a6b1a4c34583392c4d13e6a2689ed06a22f3a27bc103006600c417644bd82060174019803100b65a82170c10305d20b841774497a2be11e62ed83e90ba90e66a40837c82071ad43d28479073214a4582839908f214a424b81030a6a1e9436686b5097a17742f595e7010a2ed48fd44bd873211e435a85290db221f44029241020613dc25e83990a6a1b3427c8c2d0a5b0214a7744f98d2e040c27b866d097a0e6423c85350d6a021499294ef0aa65e5444a9761140913de25e8399020614d4366869709ee13e49d08c2c89f311e435a83990a521e942f086d927e221fa27bd3a1185112f61cc84790a52125c08187a50d6a14b42b184bd103220ec27b86d92a0a0ec42ee94fb190d12f635a87a5097a190c7bd44bd8f4a0e6423c8529092e1b34645950510fa20142b184f888f3204c3d29339111e473444b8843020611e42b684bd073214d40429677264a4a446b78c351326321a409c10308f215b425e87a50d9a1ad4409932510ba3274af386db25ca496a42ec4bd0f4a1ad42954479954a1e9442e84bd0cbe11e2552c85d0d6a0a34512485d8d9a12f43d286b518f214ae31d85eb0a5512f640984bd0732040c34b885d161246c41638bac90bb040c94886cd2cf22c8457c885d1621204e1cc8535010912f625e87a50bd60e6408185350d9a1a5c0428aa5252215b4b3c88131626157457d4aa5961646c44c8c2c7175d21761cc87a50d6a1574641474786725c8a367c49f02a6151a1ccc3990d9e1d1c7bc8a188e8f1e943a3864307320ce437c889510761ad4a81439990ba0e643678b9a90bb1d1c1cc87a50d9e1ad442e9833174126360a9833905524b8a42ec1530f4a1d1c32186b506721be4971888f0d26473488d9714830b06142a3485b86862174903925690274c94a5f47b38d26151a3a3c6cd0d9e0e645d18f79143514b61d986630f65061641a878703090e6629683990f4a1b3c3a3478f9fe21cb47f6474794321b861a88af724ad14b636786cd18be0e663d286b50c7617ac1cc852ba9ba433223cc5eb0d6a5d421ccc4bd0f4a17ac31d81030d9a1b3c34b8b01189a0dac9ee93350ade2a9423c8c1705160e6441844bd8f4a17ac35a983088f3040c367869f0d2e4f741c38553028e15b42b785430a820ff424f8c1087331974a5a4209a66a2a12081c1030d9e14d450e86cd18c6467c3d286b506a2) (q (ReplayFast.packedGroup 6 0x22ce31683b10c4a029c239846b0a2a34a44598cab128632bcbc98cb30a62280a659ca050ab236ca657cdb307621a843568dab0a3613b45014cab81aa1a8431286ad099610c405281a3141a15ec2c9851b0e662814501945b041522ce69485150c5a0ec431280a708e611ac4598cab099615ec35086ad0a36614c3ac8a02995718b430f85b1087a0e94c2383a8916718b41d88625014e11cc2358d29116600d430f9273195e32ac21e8c30995734a41d8862d0c4a029c239846b116600d49398caf19b632ac07180c5006e132c66f8d0b0af632ca66fcd29099612c42bd899b140e0ec435086ad0b66146c50184ed19ca565c0e3819b035634f266dc6a10d5a5794bc98a012d6215ec28d8a030a52342c659c1791b5932be1d886a10d5a5e54074852114061d642bd8dab09e233e2655c62d0c4a11ac50381a3141a1afc32185af141232ac19891569957068c5068a070c5e187c6a7824498631ab42d8869b075a0ea41f684e08bdb0354aa445c181aa05040c345159a52170428a8cff0bda34c42f18d2d014e189431685b1099655942189837199e0ea469b816300ca0f8c69080a508d634ac383822f088e55e461886e1187117b667f8ca7249a05946988d2109ae39ec68e45158b82029c69486250c5a17b468884cb1d0e14542358cdb1956135ca9c857b0eb246e46794cad9b865d846d44cab9a52029c68885151a0e336c3168e870c4a11ac655857b1a523a1c2658cdf02c232bc6568d0f1965337e6948e87099633746728cdf1a1f111c6af4cdb8a2a132c35086ad0af6146a655ccab02c2336a28ace87006a189431686ad0d5e16bc0229169226e0ef4939846d09ae145407d4d079a5234447438d09014e341c2238d070c5a34a4743862508d6132c68586a10d5a15ec28d8d0f1abf13b46794d11814e00d468880572d6249cc0748d0d02ea33e2688c61f0c5a16c41d48d4b08790e9601a86ad0b6201a4033805300c20504af283a5075117b60538d290c4a18b42d785e30bda33a68b491370ad611b22f6c5c10bda34a42bd89438b02250a1d2d7e30749250e06a89432dba57924a1c0d50d5a1a6caa543a58d5a1a6c1d284e1027256ac08945ed9a5216c42f697952aca343435686a10a365e922f6cd290bda18b42f18625014e11ac4a18ce902f23432674c6a10d5a34a406a84cb0862146c05281a30b26367c6d78d1119d213b40b192aa8bdb178c06a8d0f1b363694b488d852b8a33940148db3099610c4c1b8dad014a36f40978235045e34f46af81cf0cfe17b2ae2c5b12b895e960ba951f19f15a462d8816319ca5716ab28db29287178c2d7844322d246e42f189431b2f161c6d449438b5e110c8b48447128610c46cc49438b620eb41d483ed128655946cc49438d5a1a6cc2545e38b620facbd245c18b82250c2f18d9730a234a4ae28db302f633e26cbcd290c5a1ab430f85b10d36365cb5895e5075213842cb843c9b2f029c69486250c5a16bc743846d22d2365c8dcd8411b4a111c6cd4d979a52132c2d791690d5a1a8428d98530eb233ca67bc6bf237133ce69485932d2233da3acccf30eb133de6118351255533ce67b84ed09de33ca67bcd9709ea33dac29c13328254aae2d78c1d183e308c32186bf22af1bd444b92332555178e4a185c1006e029c69486a10c4a18b435685af1a66333c014984f08da34b48b480c5089234ac8ab8d31099634bc28d812f09da307460f85a52b8a329c0b38d210e0e308c32186bf2672225c91985b90bbe178c91655c58b6201dc21893672b89614602080f10d99613e7438d30b09b15f42704943928615ec2c38db8b09715ec27058458bee55e2c1bc6ad0b621a6c1f798372b31250e69885791a6d170669480eb1286135c2e098451a6203ac4a184d70c5a187c2d8813930920ea489a843cb09304e4c23c065030d6116075894309ae36cc2c285831a6d170669480eb1286135c69885c11a97166c6dc45c18aa618b4075894309ae029c31285af08da45a4c2085c09287579403481148b835e5435685530d4216bc8b4851b01d600d430f85b30b6236ac6cc84ed183e250c8ce96bb075201ac1f78db50b8207046a558418892112c6ca576d8d421ab402080450a414ee601f93b8aeb709041b456bd81d24672aadc5af2ab5481e15d80489a7f00fc69f4d4f832e353a6c8c5af0b62481a694cd911a511b362d985b1005e1b3242bc1d704c7098c42b4d9384ca4b826c8cd910b26364ab51c0d522895a860679144abff00ec0e68752abd301d404e51958d0646548af4e2f83ae07026bbc0cf2a9135866758175197134fe01885b30b6201f40758024996b0c641b1420b841654a4af48d76986f1abc2d9869b09ee0ba4175942d2eb50cfe19f8357067a2f3a19fca47067e27b2105d5692bfe1cfc717820b19aa55a4312862f03460bf4b4880851eca57a469f8d6120f609cc3f48cb504222b045648c37154d5a4630f85b10d3645d498383acad174dcc4f65537aa6e34aaaffcdc32bd35db42d795ff193d3a1e2d88e86aa6f34542e08d34994b32946e14e2faab2077c10586ad0b621a6ca48830300d25a8caf24d4f8c861afcaf4933899ab16bc2d99520994b353c2e08d9e85bb4dcc5d2420b8416077c4aa82dd0d5a1a6c652949109c53296652820b03be255416e8e2f2d165244a914ca58b66082c0ef81ab0346) (ReplayFast.packedGroup 6 0xabc49348339256155c49647958b5620cc3ca926a92c31b14952494d930615844a3494592c215844a249419282155c2aa894c928325b42ad894098630e6c8814b55806200d429884de969b07dc328957093670f8cbfe494381a60f9422c9583078d22cea8892db06e21b5407a885782060bf241ed17d264a0f2a412d42302060b7a410c6eb0dde0d8a3f3c4c309a61aca3afd3f713cd11862f58bc8887f118421f89eb13ca27a42fec5eb290110fe2308103138a1ad436589df13ca17f421f86da8bfb16ac4f1887f0dca1264baa446193ca27a408189c50bd618ec23089df0d9627ac1a586f90a572254265c83b2fd9118608189c50d6a16ac4f684b1010a1b444f186e7093211842b689e10a525cb2230c6b50d2e1ccc33a852b0e1110fe2f589e8809710fc459843f009602fc265914508c1132e00383930c5a187c21b95b51b460314662446188c210fc00383930d5a1a6c265858d09c5132e21f804b0996449c2f4c1a30aa1132e230843f0096001c1c986a10c4a1ab435785b30d36132ca1682ed0a9a16342bd85930a3e1ccc10585fd19ae548c2f445fd845e0da22f4cb4f169a516c5aa44cb887e012c01780bf099601d4a3580b50d421894316861f0b5e16c42c6857b2a4e119cb6e83c888c310fc09c8460899755b465e80c51ab1118605f8186887f02fc21f84611a5a03140658cb909963462230c04b087e5834698443f809633fc21f83b91ac110fe21f804b0032559c698443f809602fc69680c5019632e468c85fd1a490ee601785b30b624ee2025c82500960ee42cb85891a610ee60648d2d0b3236a2025c82501921a84356804b0a42147c2b5875f1b2e34b2025c82508c220f41dc843f009633ac2c88cf8887f34bc2c88daa8773001c1c9862d0c3e10fc026c5910b1e34da025c0c70182012c02680070b5e22cc65c8d191a5617a442b838309e254dc1dc8bf118da1f9c1cd88210a5d22ce2cd85911b7120f6230882501820324312862d1a5a33d46618da30af6369423380bf02ee4abc6844461904a0304064800707261ab42d785b10d363644ae383cd19ea330c6d08da708c2369427781771a1234fc2718c3f19b920966538cb70b2632c22fec0750bf91d7e2d785b12be117f613280b48bd30fccc1d45e38b66350ca168d388a2b03446c943ef80825af21d2c3dd08fe209429741c980aa467a056c4f1073d001e6948007015a07241d242738f8e2782131d5510bca178463741c9800e164c13940cd8b5e48e42f085eb16dd02b60568273000e164c6624007815a34a465c800730723472003d84f1a6a001c68981d1005600fc01a85af0b6634b41ef80cd2f2a34bc1318d191a3a032c1f7878d2c3233ac074919d00ea60c4a908d15240e07221f7cd3f19fe1d8c69885b109ae55941d68ca7081e01c4ac34263819a039e6a68d1c819b34d469683df199e033465380c907de039c0978d1d283234ba073c0071a26215c68a803b1a6a074401585b10ea61d843b5851519fe56ec13180e68a2b0344265cd931a490fbe0668d35000e18bc30f85af2af260c4120973084c712c420783ac819b0fbcada40079a3a34d4c278d2d0b66077c4aa955903560aec16c8ccf019a34bc0978d31000e10c4ada40078052348410383df0c5e187c65382430192059c00395ff04c63452066c03f006a18b430f85b107da132c0a183a9019a10f2139c0ad1a6e34a413985e30bd2145435086250c5a1ab42bd875f077a17f23afc6251a521a842bd862d0d5a16c42a483a907c617f628d84671b3e36a46d78dbf088a357a2f4cccb074b0e94a5245e39a523a1c6dc45158b2e132cbca8c312f261894316861f0b5e10f42c08531226e119ca358cca84e754a4aa940ad9a5216bc2d88515015a110c8b482730bc65794acc83eb0bd1178e69485e30b5e110c8b485f70bd354bc6d384471b39178e69485e30d5a3a1c34d89428bc734a42f185af088645a405380350bd20104074875f24e517a669497950b5e110c8b486ad0d42148423986250c3e1a6c2c287590b36551c399820b0cce28845138a250c8620f2139c5af088645a435086ad0b6234ac223844b1a5a34cc1f58e870bc657941d48ca7081e009c06095d50ec609ccbca8d2f07a6185c675852109e2586451181c70bd2467c69a42738d5a1a6cc2640ad8a2a02b413943ef886234c2139cd290c3e16bc2d8827307d63a1c2f183a907de4e14a948caa87df16c41f583a90b5e12248b44273814e34a4312862d0b5e33a43168625014e11ac69488b307de16bc2fe80a70c4a18bc0f281db1aaa3514139824f136532ae6578d9c9167029c312862d116611ac6ce85af195d22ce312862d0b5e33a2056c515014e34a4312862d0b5e0ec445980ad2a5232ac2358da7195f28242f08a0699571ab434d83eb1d0e57943ee89438b2e13823eec1390ed303740c3475fb0a61a8435697950b0a146a1ddc12b2ae902b62d785b11a5a0fac74385e32bca0ea4653840f004e01bc06080950ec61d7c3b480ad04920eec6648d15049e46dc68c43bb8eda1f742588d35128634bcbca8ccf28ea33ac68e8cd51a6a0f541d89537077613a4a88494387aa1ab434d852709c23474aac8d1303a2586430b8cea91670ec428a80a70c4a18b4239846b116634a469885b1140e250c2ee83ef246e33dc50649438b5e282450385e11a69)))) (q (q (ReplayFast.packedGroup 6 0x2394419800f06021bc438c805b006a017439f88b5118a194c49a897d07360c0c83b48c5916a0c040fb802f00660904ab8827b066254c44be48b583ee003c18086b70cb618f445a9571066245ba45ac3010d6e194cc198833001e0c0449796f70cc3223c25bd0ef230d0c0618084b7116a235c4698661169a237c46284b711c9231635e9665001d19863308301096e235c46988c500ba016c182803100be248448e89230c0222c42f581071d9d234e007802f00662434469890503ee194c120891104f64c9a46bc8b5096e003cb38835b06be1f1c46b48b5801e12dc473802f03ee0c0449c8653006609044c4865b04f6546419894c2896f003c45a866112b2081c25b892528ca242c48a44b7916a12dc49e8914896f22d43308959040e016c02e82bb068e0c141b486bb001e1b9401880351ad2417425b8ec4916b22d402e805b11f60aec182819f006624241a39002921300cc5de48fb91f659c448448fb918a23ec484c00f0d72599448848fb8d72003c1ad9665124523163e3800e916b19844a988b5121a59c41ad8c02916b19844a9805b00ba0aec182820700b200c4017803300ba22e40838dd11d6e08441508ebc86030c04419805b00ba0c0c45a8c03127a24345a688df117200c40178091020e374245ac8330736017402d830300b222d410382a1005e00cc01a90051c1e084481648b5858e23ec4918b4d11c920ce330800f12a61ae4b328956860319844ac86bb001e1b9402d8031005e00d402e8c3f127a245418088331c1e374465484b7896e12e4b9648338cc2256461f893d00ba016c1808915006200d445a8833006200d4b5b84132102165484848b58cc2256461f893d00ba016c1808915116a104c01888c51d96163c76848b5806200d4419c8c51d9119864198661001e1c6402e805f116a1cfc3008929121246bca2d892b0bc217ac4c2896727ee2522495c97d128e258c2f296ff12f524a64b690e50b223fda45ac833001e22d44b9948112ed24264bf85eb131120ce01880350a96137c293800f106625bcb218972906700c401a854b09be149c36584e50d6212549698661001e0fec419897d2fea258a419c00f0d7220cc4b3855729ad20ce35c85ab001e1b94c1595050aae21f425e94e1121119860078661125e1c6402d8059006200bc01a805d00be152426f844116aa11cc2be848912c62534c164661801e00c40178033006a017402f86610a92137c2208b550b2a15f424486011066404487348338e3225044a24661801e19842938531106621f4a8289349067003c87788330e3d198635c8031006a137c2a5892d1272516c32186f3125646b444b84a51252214427196ff0ad61a5c49886610a3525b601780351c5242f420990d8927b0abc25e4919833e48aa45ac9730bd625ba007c8b5001e246449e898b00ba017c300896d006200bc01a854916aa137c22085950afa12244bc894121cd32ce2ca8440923322d4007898b00ba017c659860112da246415d805b006200cc02e830120123b3c84a82c11a36419a48cc8b5001e2462659c8b5001e262c4c786b712da4c44950496d80b6016402e805f0bd6260a48cc96d1231253e2d59224923f084c7ff490b86ca59c2481c69709c513f6321863d12f910367568def02c23d12007c05b00b2061c007415f82a61adc32492c4801f003c081840d006200d425e86b102be138a27bc17902ea3c2215cce4f02ee38c20afc675097a1a942ba858b0e65003e4a7805d00b60c14007800d0572240c0af84f712150ae64a78011001e0ae402d812100ba0c1427e8363006200cc45bcea51f0e0b047d144fd8dda00c4017800f001a1b2c0af8e0d1df6347479e8de71d4a3e94397811d0d66058425288b689ef054c79e440d80ba016c206830309ee003c65786750e761ccc018803509be253c00685310e7a166427e826502be247c1b188ff2dde3e8a27ec0350062137c33a8caf081a1ccc2cc84fc89ef00c401a810309ee141635884e489fb017402d8303001e0484763440d806200d426f894f0cea00bc007800d0026160428284e50d6213f40af856f0afe15f4220891f097a103465e959127ce0d82282c00f006200d426f85050b02253c00681030d9632cc0af891f197b0d8c7da8cb786725ffa659c059001e00342b8815f016e49824a7c031006a253c26f8caf236215fc9ee4caf806200d4655c6970d4613924a7c36b006200d44a7869f19561ac42714cab8d4a162c8d8494f83fe003c0068157065d247e007805b024a00c4017891f129e22c24a8cf41283e3bfa4a7c11d24f1062675781891e8d249e1a9814d2a69241e018802f0066374c1088eba916b22d449388b5120e003c006815c920f22d44838cab123a016c0079679024a253c08e94fd12a132ae02d805f2cf214ec163805b001e0494018802f123e14a408e8e951bb63bc40b088b0920f22d40428906987f0b1c4924c03858e2482483c91d0e7a256446dc3390d6e300a45ac1ff187e0dac65788b506560cbc15789070d7a32ac1ae895712a653cc46d4cab86d622d40ff832f055e241c4ac948b12ad22d61b581ff19561cf445a89590d6e0d444ab8af722bd32be61f8caf010a4f12657c1ff187e0dac0428caa969b0d745a64cab8cea016c02c805d00be48448978279001e126a61fc95d12da12d2493c95d058e249a4b6c4bd26e6) (q (ReplayFast.packedGroup 6 0x23a41aa803304fe197c0f586c3005e00d4af9964108e611042a4879b12a500ce108800f00b2017414f88e9002600cc4be95cf06d23fea02dc00d11d2016c07c89350422239491e897c81f3016c00688e9002603e449c821111ce48f44bf4211801e016402e829f0026242447840f99756522202dc00f001a0e64474801311fa23e447788ed0d86197497488cf12120d8c48e40318c3a1cd2006c399001e003447789490026252c4749489112e210cb3b8946801b21a4018800f001a23e423a865d002623f432488e90022017402d889710861a042ee88ae80b71924a434031801e003447c84750cba23dc009800f2ac623f2006c24b11d2004c007800d08ea26241aa910d11361f6cae78378801b0164007805d00b60a6c02f8399081e124c00680b9005e00c41828211049a3722018c64d03d60164007805d00b60a6c33583f900be0e64207849311d2004c01880331ab63afc7fe8d5705860b0417f80f910c6225c34286f51311092e02d801311ca092c473424d801e00bc0088e01049e37f202dc24d05f6004c4c4864911d24fbc49180ab001a016400783990172017447d829f001a016400783990172016c018802f11fe22fc18c818724c523ee01780351cea104c6e342fb80b2017c1cc840f0926003400780b900b6017405582fb1ccd0c1602c805f0732103c249800d001e02e40198304849b016402f8399081e124c23a824c860b02ac72a424d801e016402e824d053e0a1c817424d80b60174182424b8c7e23a437186c30de611d431f866b07f2016402f8399081e124c434800d001e02e4008805d112e223c3fe88430d0a1a042ee824d089e33041d8979f29f6092c0df8e58849b11d431f800f00220174126824f2f3e06f46a34399873221a60f4898b11d226040f4800f1202004c4c79489112e210cb3b439991d21af443483990026003c008805d050e23f4a44889510760ab447b81bd2e4e5bf2434c39911d2004c00789892b9e0d2c47288691246242449a88bf15ee43ea434c8e900262624361800f10d223e21ccc01311f6262400788fd00b2017414f867311d2016c018802f001a00cc01a80b50ade50d418289390c7e3fe475e902d1bfe0b04209839891f723a41a586c30dc6003c02c805d053e110c02d8011060a241447c8d51037a25cc80981b506f223ec3ea849f27512416474834b2c6523a6009800f122a23a44889681121923ce2ac929e91e30d8c47f48b9893e15123cdd10d112e22543cd87b124d62a3445c48af837a5bf243cc70f0ca20d823cac3c525fd1d7636393e280271d7445c800f11ea07a402e805b00b2017c4c18795005e25f443c892f0026254c8ba854b195e1944922829b11be251c249827f012211d470040138eba07a402e805b00b2017c4c1896f117221e4497860112fa003c47a802f115e0a6c46f801304fe02444bd85e51c0d22be00788f500b200cc02e829f23465c6c49048798eba25f402e80591172003c47a879500624a3c2a6920f120a254c486829b11be041c13f8ec08ebb1e54007805b00b200c402e805f10f222bc300875d11da4a3c2a6920f120a23c4474829b119e041c4838ec08ebb003c47c85eb11e600bc3ae88f122ea152c3288e230122233a3aec5eb0c7600c401a96e90eba0e6c0b08edc920b19440078059005e00cc02e854d2726241243cc00f00b2017414f86b910f20a1c13e89288c371b9c30d49298f2a00cc45f88e50ca224a48d191751222248caaa895680271e5400780110026017ca77866d0da64c942b683c525ed21e63ca892b0a961534496805d00be180443c8957073624d2496c795006a4112495c79503d2004c02e805f0c0221e44c590530bc22614a7d94ef264a15b41e248798bd641623cac1e9001e016402e805f0e7a24044c0898b053e180404282870bd625742a5905289fb191c3ca41e989fa07a44a088a90fb624b443c892b125259c4472833123dd21e6496800f00b2017414f84fd03d200cc8d188e510f224c4488492d801e016402e829f09fa07a40199685125a24848d188df10f224c4486492d83d25a144a088a90fb613f4ac5890d125259c449688de928346f40f4493186b659c2496c33129a524ae0f48923122224ac19e88be89fb13f44c481e92d0a25fa495c2a728c524960a688f283d307a4492800f09fa23f447c865b1252233c496835b125524b600784fd11fa07a449488cf11f2196c4928103006200cc88b892baf6223aa494c00f00b201741af829f11fd2496081800f006200cc19891170f8e23aa0f4c00f11f2003c474800f00b2017414f800f09fa23f4479865b00b60164017803300ba017c49288cf0ca2468c457824111d607a4b154925801e591447a491d8ca618f40178033006a08f4826827b087611ccafa94c092171b0444e4909801e0164017803300ba194c0fd8905853e090227ec6b7113a13f23cfc107298d13f63cf800f00b20174472829f006625f435f84fd001e23e4017823d066249623cfc00f006200cc3cf810311f225f435f97991246445c198827d2a611e7e00788f9122207ac1a5910d04fa1e7c4be48fb801e00444a489672f12261246bc2a5129d234e3d494c0918b0a2c8899186916b444c3904833820e3b42341c65b0d050eee32691f2860300e41dd400f8602003c35b932311361f6c1a7837a801f0c0435b800f113a) (ReplayFast.packedGroup 6 0x5bf455d4a999566214c3968719195e32f455d49798d6e0ce437b48b3823a0bd2429c8b30ada2aac55988b30e3215bc6578a991576198c1d98853136e2af22dfc2490b7e06d49b48e5b0176033c7c7492d88ea30ca459c92d14f20aa49928abb0dda2af42fb85e51b8642c484a920914ae59e455588b324fd24b68f38a570e3225e454c9291125a2aca4bcd1e714ae4c944bc8aba997b1cf455f8abd0d6e4f8465e86f519934b7c1564caf95821b4c3368caf157e332454c92450ade021435b8aa127c232f4b7f86f51556225424f8559253e2064545918b255933265608caf157e110c6648aab0ada4f8435b8cbd126e1bd2657c6d30e7a53bc9928a990aa615b41fe8aab093e047466f8a57015632bc0c24cdf823a127c8d88a7919b7054c1548ccb85ea4e9c3dc4cc9953259cc35b882f1076206424f855d023a13ec1d883b315765c14a7d4cc58d825e72660c14b0abe1b2c55e865b112622848d5938f0662587490a8a8a997b32f46628a78997b1c6419891cf14ae332455f873d15664c9465e8abb155624b46604cc986a2268a662c3371345330e19c93e10df133060da96a7153124b61248aab158215bc660873d157e2af414c86b72c6a0a1c26c8a671576040c1579139125a3c42660c56f0ce6127ca778abb0cca06d42ac811d2a1e0bdc1d887b9255a46ac9468a8a997b15b49928abb25222a6452b8979957a17944bc4caf8296268a654c6b309ba0e4c0034c838e7a4a3a170c2e10206019c0ef82df05d531562af932b02962be43b94c3f854a1b9c24f811d10e21ee4a0848878d72221a614c1671bcd300e1cd92a3263d2ef61a9840f040e3e248938df88823196c0f6828b066a51a44c4946710c210425d5c88f29612dce0f081e705d92dae3269182929f0a9c4a742d9afce13820d4c2d903512d560f181df0479036e06d822929ed2d3617482b103792c3e03c95d095e343bc8f0460b8c1e182c9804a8d8c4218a421180792b851f3eade84130f9d0c3e0f697eb0f920c3a4c7c28b04fa2bc2301c6f90c0647924c5c1dd05d10c36349830c931307b432d828b2f165aaa4c3c73d299e261630e87329307065c43449818672472a2e5c5cb226125fe05180a50032500a4bec027005a383a4bdc3510ea1249623a892487df00ac01483ee92f30a1c9da43ff85fa5daa1f7c80d0f620ffc34982c8801b00341f74977801a4e8a4b9c00d228125be006927692db00348954967801a59b24b1c00d2441257600695fa92b30034b01415b801a056a4abc00d2665254e0069330929b0034a30494b801a4f0a4a4c00d2349251e00691ba928b00348d44523801a148a4a0c00d233924f6006914c804b0034012406d801a01b2056c12d015924e670190490826410a49ac99b134a23ec4d049318d5a5f8400348adafda22b443e492f8dda5e3a496c6ad0d461aa434e97ac837f19d433681be925755f43884929825a13c422383a4924f0d5c61449258c924e42371c6c105191816371860492471b0494c49218d8e249a412c13d1049114e2aa8452923b1ac49fe416b8c7605aa48ac6c1204124463628c82841b1824106490d8e322c3a484c6c12535241e360969a91bf18ec46f48bf917e001a125c47504952416377934692030cecb6c48ff8c52417a296c7190a5923f6362951691f7198c7a848f98c8a538a47bc6b718a923d6360934e8a33034c28c40f9855e03e2043c40b010d017e081805e89571b54b16439189560e42478c54d2d1923be081935891db040c99f42e982060ba2177c10305dd0bae08182ea8da3040c36848eb8dd259ea3a7c6e70e9d23a635e972c91cf040cb4748e5893e4b2a46fc65923f1233e0819682917f03f472b48b189d252121dfc103077d22be373903a915b1af4a70486b8d7a4ea212bc6e704ad21a635c943a9083052c5b547ff8d72599233cc6b92a05004631f86788003104cb098763012a0004004801087330d441cc47fb893e13ec9ea87fd10351f9e2098df08f373cd40ba8e8a8f2f478492e94b88dc337c47ef84131f9911de1fc847701521142232c489255a0a44b0d949c88bf119422f86368b9308dc1118462863b0d941b4831d05db040c17645c38ffe21aa25ec13d0fce20921ccc34b069e26521aac1eb04fe21043cb8b72860b1bbc157928085f719741d985e50587170c3fd844c8537197442187fd08ea4c62126c83b0f765fb417985dd2de9092e1fc865d0899084603e889e840312a40ab41e98676315c0cf81e90f5a446ca6841e998ae1b1ca2e418f854a1d7207cc10306b20ba2043c2010166021a02fc35b222d01763e5920b0e9a226c2a286070df1016e0ff827080b3194411e8243031e06b201ad1cd2236448a019d7d124263702017c3c52bae0f242e4846c80271b0495c96b4802300b420983d725d9003e2b783c4801b003c00688f50026003c00688eb0552004419c86430d7e4b8c49288ac801b0034009892100221b84458400d8022003419c86b7097a0a8cb17830a802724f4006401180262624009800f11fa0a1c009897f001e016402e805f0c020a7c009805d001e00440de88fd03d2263cb7e89870bbe06d480b400d8026003c008805d10d2016c2ee800d131225fc2ef88af130d0036006802f125e003401789350bd6016a017c05b042200bc47285eb11bd00be02d800f005e23e42f588f4805f))) (q (ReplayFast.packedGroup 6 0x35360f28d4c9a273aac2668fde87b73a8c7cb8ef907b63e7a1e8cd1307a23f6227ac473019213d26dfcea30cfe3aca6dec4731a2619fc27a4db19f2219fc7d64dada9f60e2e1c583c4860345541808f029b5326cc1c28780800337c40008fcc9b4f010c0eb806c9b4b07fc1b5827883fb07f40fb81aa9b3b3a8c7c68f9f039a13d23e7c3d70f9d366e0958efa8ecb050c0ec830280df394c6fb806f0ec92ace01f8ab29b2f37940648f988183030406480c51b8903066f680c11c950e8e29184e501f60e8a6c9cf4d1ca605d478644f59f323e7c77c83df06010ed627a83b48907511c2418e5c9b2307740f182ec9b0b390c77c817b1f3935b631e86b7232935a6145828714a91d966fb8eb50eca3c326afc7c11069356e92b86bf2891293e1458287149d35660818b73227217fa6abc2871499355605880e09aa33c847b181751cdd353e3518bd725ca148a061c0c31c9535362ff8bd700d9214e14588529a8f0f448614d458dda049439380f49a87065429143d587aa0c0269ed309078a0e361c684e4815b00e40564d299e163ee47288df50186084c03787649a4b04bc0958f049a3713bc08543db87b60c0268ac55914a5344e75983011e15259627889649a23187c316843a9a1f343c0e981cb2039343e80981cd2069342e3e389ea9a1304dc4bb4d0785ea04b436e4cf98bd660f2679c6b70696544c37c4ce987f65762672d42b138a0cd44ca47c382c605946e644f78f863a9a15ccce509ee0ae2672ce391dd605ec7a44cdf8ab230aa3b2c7650125330e86a8e25082642e2660c7c7148932f61638a0090db1774a7d44fbac6e21b217cc2af05f227ac352869f13d232f44f697030e7a276c9449245132e277432e847516d613ec4324cbd855e24764f49187114613ee41d84fa85f30abc17c89ed123a223c877918713d12476157933913c90e8e1d1802485f30abc17c89dd13d21adc41b8997123a33044d7491d8d6e1abc35594ab13b64a8440fc9e50ff722542e3c83b0cf10be665e8719055e0be4396872b010a27a44ef863d0b8e15744f145c788860abc15986b10d4a0a8c34f85c713c224748e985310236185c27084e305ea15248b487bd0536276a2e3c2af0546047417a87c1111213ee33c89e485f332f415782b30d4a0a8c2e389af0cea59e48a4812913c2154c4f1811d093e1fec27d83b1076627a44f3863d0cba176c98781b304d6177417c8e370f7a111ca8547fb8546207c3e082f48b8f0abc4f482af05621fec99289e7036a09240e2866b0c7a0a1c81385c72046111422596fb231e094a2e3c9e70762171c8bf8db113c9096e0da85630766096a3fdc2490aa615b44f189e1015604743fd83b1076658e44f34cbd855e32f44d789e919835a044f24cbd8d4a19d439d8735055e1c6415986b10d3e15b4042857f0af204a44f089df09c204741688f1491ef06d447b4caf8ade56ba619c153239a446c9b290f494a30a2c5284ac18d924eb23f6c94523191d9e1ae919a8a83127c2ac854085a7040c16946198ce24f9a299c4a50a66138a231c0eb0939096e055866b05f2096c3de86192cc110c634f86b109b90f3e10f823108c50ede218946e87070f3c1c184472b260edc3f68766936b03d44da4abf82064d32301c351263a223c3014abd94fa0b1c5514935926a267a55dc6c50d922742559c0d100d92aae32d97c8954338847be81611dc12a6602181db00d92a2e9b5881294f3196c3348a58832306440d74a6782ce3ac252bc327056e055a48fc6c50d922db2107ce19123e083c10a8e04923f247c6fd49a38abe159c502497b8aae156c501496f9bd63ec40b38ea8908b1d744229102924308542db828e922729dc0a5899691c73d647bb867f1f09186e1a0861a88a70ecc22941e996ae2a9c0f48ba48c3707b4326861a8be70a9459744558a7e0fec2a0814b13b509a613484550c6d12ce0838920851f016c2598abe80b72acc4d1828f00b62b042f98a7911c6299c55e88530632040c8c388a12356051cb0e8a8b2516330455048e393460d2402d8ac1157a21c6925918690a7268c02d8853157e17cc53c887114ce0abc1ad933c90e32acc4388aa111c30aec3648349054a50743d682fd1225237608182af06b657aa438c9a310a62afc559805b19822b02429cab300b62b0442985530e3e25ec4d1485380b62b044298aa10d82227455e485380b62b045598853151615242af98091345214e559805b1582157c9e947298e9250522f9c05b0f8e2b02259c6b7157a016c44e8ac0851f2af4147805b15821f1c53c8729230e22843a48abf0e7e5224afb907114ce0cc47b282af258e589c52b428f80b62b048c388a310761f1c53c87290db6177436e885315761eec45086e511c60a3c550971315561b5c4b78a6705fa48ec1528d6d036621c42ec84b3077a41aa147c05b1582461c451883b0f8e29e439486db0be617d436e88a90fb61eec45086e511ba2384258854b2bda299c17e82a5282235b4438812d09d60e7c147837e8e531adc35d86bd0e51214e02d8ac1230e228c41d85e5055a5204bf686bb0e532afc5338aa10a9657b202dc8530e7a2afc55e93e10d6e2a646578abb0bca30cc32c8a79197a591c26c96ad0e5209ec52b81b300b532be38c8caf156530ce429873d157e330c44a883b0f761adc55e82a90db60bcc15685dd0366) (q (ReplayFast.packedGroup 6 0x77455943d19f3637d433f8fde870708f416b8192844301dc100421f83ae369c14a8b4c81f3187c3178244805f15fc07c821f005e134c261813d09a21bb42ca85370b320e0c2d786d325fe44e40c99165078a08f4a3f8113003a0b4411080630c0238121c1c59901f217dc71842d78c3e18bc1214193827a459416b84bc81f300bc26184d30a6e580407c81b722725bf40c9916681f303e4a35802f027a166407c84632b620ae207cc5370b2a00bc09e8dff01f1056e73a8fee81f3397429b96010b2a166401784c3027a56c41c182b9027a14dc8a580eb02ae0054ad4815b02b2077407c4383ab62018c14a82b9040e452c1e8872702b223b40e1838287a34cd40ac4221abb6027a017c221005e166429c8127045b51ac15c42218b3214dc29c821f04421b4c33692ff1a7a0f1408180232a363a5411e42218b3217dc10f821d02bb54ec7f740c399561cea017c539043e166401782212826057439e85370b2a37ac258822d01360f44a3f8421195651ac69481c703aa23fc72e85f7018608ae2fb822b1fdd0f468c68158845b087c017815d0a6e51bc11694390a6e018c30080bf0a72504c39e85990b2a12c472e84832a763e7c2fa83d0890708ac03186011fdd08ae64983511f2619fc7d9422180ee18ac3958a5702b1057601780770e7a166429b85391bd6087c25886ed04f6035c11582210466369c6a6946f0716103c72e815d282618dc219850519560bbc0ca8d2923ea01546cd8523128a1acc07186b5090654ec7598fd90f123f42241cfef19260d448e3915e82bb035ca3780770b2a1bb431487232bb6133cb5c402f8a6e165410f815d047a3a8c24186d3036e394419191cf02124bfc8d380bd005d120e2ca821f02ba14e4a098599047a383c7518e5b043a54ec2414ea38c424dea241c23d2c92120c8d3807d007e148cbfb8103035a018c9574483843a12c42414d29a4be01b2241c4831a523e7a159c61d2f3508b697f91a70789087675791111be105762ca8539043e3a8c11681dd043a5aecb68830305d623bc159815c843b3a8c0ee822d1bd61bb4753821d0dda020c93881569d4f1cac0ac9649266a06b2751c5370b32165429c821f209a396c743850505de3a568fa8fa89d0f469c1d44e75a42e324a10fc57f043d37d67598df502c23d2a6e7cdcf1d5539761f383ca9ca344b43ca422384464d4a6e9d4790881373e7a181611bd9351609b8d449a5704f495f4ca784ca0ae210fc73d043d08de0db86752a49087e29c85950b32087c26984c3046e08bc653810f05aa0d646958dcf0dda1acc393962528d62542695c10f2e11329e089914b06c603b48f58dcf1b8908de10f84c309a616642ca823705aa0b8c6538d2b0c3e18bc1204d2ba2721bb435987271ca9329e10f8237194e134c26182d50b2a14dc08785990a7234c489c86ed0d661c9cb128e50994f0d640ac4383800e54dc65c8d2d1a560e0c65342378986134c2cc85390226452c1b180ed23d634c46e2421f8a6e087c11b82fd0206374c1178e588b9f51e421b4237846e087c113823b1bd614dc37685f70da619b431b92fd11fd0e2e37696fd29f60e2c2e74237843e08bc2cc85951c09087e29b821f2cbe08dc72c4e5b8ca610f272cc5991c6108de10f853919cd087e29b821f0bee08dc72bc1031a7a4bfa11bc2371cae087c29b853906c60dac093860100c602ec6d6c5990571087e2ca85991c46395c3958deb0a6e1bb4118821f0c6e36b429b82370b32165429c8dff024e0ae272bc537036e0f2cb058e57045216642ca8e4e9caf08dc72b8e5906c60bb4352873b0c3a48d272cc1fb2f0618741204e57836e08dc2cc85370b2a14e472c82ed0566395a72cc1b7046e166429b85950a720d8c8f582b71caf0494728cdff12a108de2cc85370b2a394411b82310ca6395c65a831905da44b41d485049caf06dc72ac5f71c9d39466f585371caa14146558e59036e39447078e569cb31bb465a872b06320bb416980832b3939462ca85990a6e14e40db8e4f2446394272ac5372612582c72a4e57836e46dc120831f02b1395626784c11bd61bb472a872b0e4e37147474e55a61253ec2cc85370b2a14e4a098e4f1ca337fc8304e4f9bb63efa11cc28b050e2922112c23904490a06310828096cf45e42f58b669c9718f432097f89c8718f4a868e42992717942f58c929c871b0c8af4e318b2a388e6ed8fde9c330774b4f82989c1f0fd48ae4e059bb63e9a6cecd971b39366e6cd8ea48603365c8aa8301090538060e381c31a1d37fe0688ab3052602d405d801d01020f261e49828852f0a5c8ff8195128e119a490c23d1bb624847f14dcf8b5e6112000c3d70001365e6cb80cb018e37b21edc3db1f5a19fc7d34029805200ac0138dce92433ecc7e48ded12423e2a6fec3230d6537ee14883e71ba137e68769831051d37be03e846c89eb3f1433f8fbe87b73fa42418f9909ea3792061c0c307a20f6a6f5c69b1261141634f85048beb17dc2fa8fac928303ec4a04de7928e18da6edcf9b0cfe3fba6e9cd3d2c1536f624191551fd20c066de83009ba319cc6e6c46d052210241e44dc9889641e26e3c63d0bd6356a6dfc1b70cea4b3a241cdbf1d55030e06184829b3b0f446ce4dc58dda1c9c1eac3150d650f461e88fd51e063aac1ea8fe29b87073c7c343d18cfe0f42061c0cb0185) (ReplayFast.packedGroup 6 0xa7c09e811301da452c19484cd0b32130c26991390da20da40ad47c3a6124bfa14fc73d0b320a7c00083690b16165429b821d08824c24b0592ff02b90a7e17e829f0b161664000873d06d208742bf87c3053209948e78ce526e20b3a3e1c58b0b32000439e8369043a15fc3e18ce51c9616542938fa71f260a2c33f899519e626a23e1c369239e26b4143878984623e4a14fc2fd0e7a162c2cc800106d208742bf829f0532473c368cce51f690a7e2cc859500021cf41b4858b0afe14dc29c81b7043a1b446728e4f1c1e17ec54c92d1053d1b4610e91cf135a17d6143903e84ff09fc4ca45c99e8637b40b08d12879f187c3168436853f0b9c45b82391f2508c61cc89a9068e275a10fc9311ba5008e18c8364800300042bf858b043e0a7c37680230ce650d49f897932959008e000826127ea008a111c6ed2d71008e00083830446087c000829f04c215fc2e482310e5617d4393873d079e1b4401145f5a2f607968e781588047194c376956b28ee008ca3f81e4846300042bf81b70b32162c38c82308b9315fc2cc821f28d6148e9b882b8844b1abc35689408047194c1128023265a251227bc1631e8d10864ac82ea804706b4a398023003e5162202cf0b1fe605dc7a5429f8002087c2ca84050afe55fc14f4405800209849fa8719000216642c584050e561c9c2108143260608c2210c57f043e51ac2cc93711d8d101620280010705101600085990b2a098410f840522f619d410f8595000216642bf8405046655fc376873b0d425b32202cdb11f7d0a7eada86730be90916a3f846c843f088c00087190a4e162c2ca85990e7a087c32993850882179c12283ed2b1214ec1c5813d043a02145088a1b142e280435b92e6843f000438c821f027a14ec982813d0a760fd42cc858b046308c47f7421f84460004abf8261053e1cf42cc85950b1615fc38c8527043a0c040428a1b13e213dc210821f080a365cadf89771a12050c6de44218d6e28442108a0089ef1cec35293410e8e277a210d7cb1425101614898292abe3a8a14fc675053e0aca111c0010e32088c2d782810b1608c46da43e9880a0eaa111c00104c24fd400082230afe16642c5871902b23fbc18c81b704610f4609b853a84c301ac13043cf80ae014c29d438f85620bb2111c0010afe16643768223044e08ec1c783f5050214ec09b83cf229e08b21e7c38f00020a0411186ed047619b403c957f013d0f2601e80391e010e3e111822f048d088e39e80010da2088a140c3f50bfe0986033853a8447088c2c587270b323f02118c08518a1088e2bf85950b1600041118653293a396c9c284410e760fb46a2853b00c249b42bf8dac844700042c585990b2a088c30e862b0cea1cac33681bf0482383c7274223800215fc39d82611a8a0c042bf873b000216642ca858b0446388c10fc21f037d088e2bf873b0dda16642ca858b04460e3c0fb82810c6e08c471142818afe16646538280871f15fc1b6873a8707050cb65949084471bb4111873d00020d8c1c782d284c315fc00093dd04c20c061fa853b00ce4fd2130c001037e091e2cc85950453162c71141bfa91a4ecc29d418d831a06fa10fc26104ca5bf46fd40018b1600020f2d1511d1d00be27b87c32e6e3a6a000c6ed005e19cc2ca85370afe000426984c309a207949f895572b6a374423685af0da644e44ae8d2a83cb000426184d30a6e14e437681e5045216bc36991390706064c69582d1043e5804b7e415b8bee056a114c02f0b2a14dc2bf85391ba217dc2cc8dff1c61079629c857f0002130c269802f0a6e16542cc86ed034e37440eb80af0e4e37fc72a40af815e12f20ebc5b10c5a0f220d3c6ed0b5e1b4c89c80af85aa34aa000c02f0afe1bb46f58001015e52b4b7940af800200bc2ca86730afe56d4236840b013e035c03185370b3218047184001805e00043299384800315fc29b85950a7200bc2cc8523000208a4c1480af0da644dc65540af8a7214dc1149829034e4dc405741a7834e0fa411e41a783ca2aca057c229305200fc33984b10dda26cc28281d702060bbc0d384e524f601b40578d4e83af08a4c1489b3043a091c55981d72dfa37fa123c23d05e2575c01181ad038e0c02114c45d08423a8a000d371005e15fc29b859500021b4c65591372b4a60a2000c5231bd61cf42bf85370b2a00bc2cc86730dda08a42fb83d13052088c1e783c100020d8ca6f947b0a0a0bb2000cd970dda19cc6f582230052563429b844309620d6418c8315048e51e43008d9b038e17246cd8fa700023f322e4cd9724f23f347ef803907ae013c40387e708fd0f4622e92fe845300bc2918deb0e7a14dc29c85990dda08a4a7d83c12b3e0f3c2e483d106c6040cbfb86b105da50e449e43d18b2a5634258835906320f42114c02f2b1a148c6f5873d0afe14dc2ca859909621bb41149829079e44dc282927b020632d41e8c2fd07a20f6a114c5230afe14dc2ca85390b3208a46ff8280845316541148e228a4700bc2bf85370b2a14e43398dd1052211b43698bd70a463a8c82681dd07d201b4acf82950211148e2bf85950a6e00bc6e8873d0b324dc4339846d0522148c1f496010501148e339846d081606dc5eb86d32b3e1e24081835912ba44e429181bb06d91e260db8cb5057117d6bf2809e89073ed46f881651e8d1086c148291209a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b940b08e2480df00041438fa1053206fc10384b100dd0c6e3978dfc81db15d407643018882193c1f4843c85cf5bbc4cb834f13d50b6632982270c6d0b4636086048543358467f4225807e52b403a82248487194c121429f9e723c4c33f8f2e852f19fc858427f8c3a5fca12fd42b069a297a123c9fd08ea283211bce5f1e1e05d47aa422b8f363e020ebcd93032709948b541158e622542070c4cd01c103de7048e290cfe387a077cec31dd219fc76f40ed8b0203860008ff081872f845e88bdf11f62f92050d0d520aa19fc8724023845e35aa000c595018608ac33980a1004604f4abf80010dda166408c81150206008407780ed22720a04c0f84670c5a20943938261054208a2050c5950186008c26685990986134c00086ed014215bc29b873d01c21c9c0eb86af1a5602bc0d3893081c3030c2b781b70bee030c01180a10ade06dc2668001034e1cf42cc80e106ca24f2070c0c3004602842b78001099a16648eb82991c9d028606184c309a604f433980eb2296056492f9649234e055c157894700fa44e4c0f846a804716542c580e102b20004011957f0456038413082a10e7a0e0c05092e106d6064c8e740a1818608ac00080232afe038413082a10e7a166491192651bf602840db86d301ee0c641b58103043a59244d681bd1ce20e6493e8d8481ef19cc9ee92e108da18b420582228047038411580c300021bb42cc81a70b161cf46f581592c9208dc03e815701ee091c393802306d61454a3c92e100c606ac9fa8920848f0384061822b046e01f410086730b16469c0db873b303e1a5c95697f6846f08ac070858b0b32488c83041d78dda1acc89c81d6840b592492f820382ae251c6f740e18b2a038413093f500020384abf82610542162c47f40e18e7a03820fec31b040a080c1d140e18456030c00080e10b2a17e414c81270b32069c0438ca70bf20a640938673036e1cec6fd86970d4a1a8c01f96c704be162c07d84e5226e0a5a070d37100020384061822b0b2a069c2c585390a6e16640fe824706ca00bc1b68d5512e6079c11b42478b320004061822b0b2a069c0708365005e14dc2c581b725aa08de17386d083fb166400080c3045616540d380e106ca14e42c58229046e0db4a4882fd03fa077c17787e7226e141211bc5990b2a36c47d340e18002030c1158595034e162c6f585990ce6475c07092ad0882179c89b84cf09825e0c369849711da371417e802f135a1eac45b827e81c308ac8eb80c30b1637ac2ca85370b32000411b824701c21a7434f810301f60da42fb960b0f220cb41e0820512cd038639386730b2a069c2c585370dda038401f829f1bd61e444a986b30caa0c8415b8de6853f0da418a8b730c0103866f585390a6e19cc37680e1052211b454c8e11008a188431a8409081636a4bfb85051a85091e8eb86730dda06dcbc18dfb0bf6188c87942378456475c06185950b1637ac11b86730dda50e43b296fd1bf643cc05a8621003a608211bc22b0002030c2ca81a70b32162c14f84b107b508ae2b780c2845313d47ca41a78fd219cc23692650816028a0adc4030c9e10f2061c0c302b5064e1b2831d03fe08da061c0c30601056e00080c32afe09841508246814301dc05040c382b6030c2318228818714dc061819325fe469cadb41938186056c2cc8001219e58442c585950bee50e470240c38a6e056c00080c303264fd497f8063285256da0c9c57f01861664000815b0fd253ecadb80210325030e061873d0b32162c2bf800102b61fa42ca85f70456069ca8e422b845654ec49a828b1f3d087e15797468187162c6f5873d0afe056c2ca80010dda0d941b482af043e08a4011831f05a210cc06142d18dda187431487230b9d08a600085990afe056c3f48522843f00042cc857f02b61fa4b4a80a3034f00640c9d6c30571057632c865d1411056e2ca858b0326179c0d3815d0e4e000435286a302b6040c16c8d590da61c8c2cc821f1eca388a10fc2ed2262386472741a789a232ca0aec1930b32056c0818001034e08742ca853708821f0c69e960b02b9069e08186ed0b2a1cf410f82af06c9064e0d3822902b6043c26684c30b32040c00086ed0e7a064c16891392926195469884bd0e461c9c1948159127b120c0ae4329ae1a0ca20c9c229034e1cf40ad84cd098616640818001032616bc369913911da0564498c48305f25bbc7da41fda9f65bf40dc826b01c225da0c9c229034e1cf42bf859902b6000449882990cea064c39394c5226207740fe8e1883270a6433a951f021e040c37681930e760ba432a82650d5e5c3415c49318bee08a42668e5891ff166471141a78452130c0ad8103034e547c26685950b3200042bf873d06ca23fc14c91d72562418247fc5f71c4508a62c5822902b64c1472b42298b2a166472e858b0a724dc41148fa919ce1f9ea49858b043a12c4a4881c703b23672114c5390fce339c2cc85950fce524c11447e782b6000439e8365055e162c9b8857f1cba16542cc84b105da383c3f38cab27ba0a648988d0f1c9e008c14f8d9c8fcf056c000873d06ca0abc1768e0f0206162c6f585950b321bb426094791b8a1c8c8988e4f053207fc70c45c9866e0d441a68a7e83275c8c0c942e785ce0bacac48504853f376c2e4415b8dda0a7c266813d022603b42cc8d31097a1c9c000873d06d2) (ReplayFast.packedGroup 6 0x1c6c3d493bc9baf1f2418547b985521ee43a34dd39076592a3dcd33b22ee13ac3dc82f489b3482434684d89b970a6c418424d854a09326e1c14d061a5c522a3c6150a8d36f61a486bd28b936c63a6889921f536b6253935e9b4f17ac9f2429b8c7e0a6a161c3b30585185637486149b3b127cbe64ca98d4232a26cdc5e51ad910de1c9878280f701ec21b4d6182ce37da6adc1890e0e00ba666c35d2691153e666872082b7153c0ad4a679f6e299c6f94d59a2da460214bc29720811f9e07787e701ed0e36c0f91370719355679f81771df9353e27784ed1e0134a66948f409a9b391c0bc8f3e9a8b34947564d438d361ab4bda80069a23001c1c98d109a7b5cbc8df4ca98d361abc3568ca89a5739dc79381751ed514f629e925a8a33146400e95cc9a5305dc77f45f3855217ca689d36728dd1dc61d783ad00d61dc2684c0d92c424cbc2174cf3a8b609ca660c6a309b932ce31e8641135132ae19f8b37068a2dda653c0d928dd30de03296da969b17944f34ab38bc22efa4b6c96d13d52a3635b93c894ff196c88c854694bf0d249c7494facae272a42fc6e9129d172632d885e85cf17241734a578e9a151a4c2d373177525ee9b98bcc92ef33044f449739f06389c0b08ee692db1f1c5234967a49646f24b0ceb11be605847a44953943a0b1c4f649499e6641b47be4941802e005401f804102ae0a8249ec03f008a0a42498c94708d91d463a8871e9243477c387490d8c76591a410d3571b25101e20380b887ab20841ea836291ff1b5439b425d84ba099c31b48fb82f2392245bcedb1c3a05847b8489f9cf23ca40ba8f7090f3283c3e389dc904b251cb6a47e782c2238a3e1c0f109390fb61f684408f3b56d46c940af815e12f23cdc6b7232d04ee09d983e815f1a7c05747838c86356a3b2c71927411d562ae97bc87df1b241f744118c7e10423a7c349283918c636a890c887b04aca50440981aa10f20efc56f2de507563188a8c8353077c0d4418d83aa06321c8c4090721095632f82548e730c8c4a446638cd61d3a161c66305851b460208c368d571964ab14297852e429a2b0c56102b10b6603c82d88d0712644b045258d2e14922e7c62d0c4a11b22b0c6ef27050b6616c91328a0b435c90f9056832b18d40ca8946815f1aac35780ae87db0fb4180971c89ef1e742dd44e5a1a6388420990b4899f370c7c844c393b6562c4e344c1a6e62a02235c46b12f628142b08a1e88d728a45198555141d102e8c391930d050a56ada93f10fd10a4e7f98f9d0cfe3f82140cf9d01963f82076c2870516294a036c295052601b2070ceaf09ee3ed206fc63b0c820a3a037ce2d1b96058471e4001800203b4992806f027a037cad7867301c255fc140961f0a7637eca5a840b016a0994050858d227d115e71f824f1e9d0ed67a38f0702ee3fb2194cde11bae05dc6f942cf9e9a3c340bb8ff484ff034c97040e188d6038403740df800203b403780df027a09fcbe0946d2a3e173c194427f81be01bc116c13d0981037e03780df01da547c13f8463045909fe06f85ed00dd037e1da806f099a134400080ed065204f4ad880df04fe1ccc39c82cf0b46339c115914b26ae497ca6281dd12d90ed6037800101da547c26884cd0b2e4c9472e84b11986435479a90e3219242e422283b4887b54cc3aa432980de04f4194961f000203b49928281227e01bc09e8329000203b499282812c3e10f2225c7130e2a1a5c4c24329865201bc231832900de0004266946b2a3e08aa194c06f099a13440008329088210d62cb8ff0865301bc266800101da4c94194843507ea17ec2824435800201bc266832901420fc42498423a8723eba194c06f099a04f400080ed264a165c2258186837f0ca485f406fa6e201bc00080ed0986115c27284350846133c2a481be89cb115c261800101da4c9436895af0b121392368c06f0986035ca3786d1000203b42e7c2cf0571133e953825d2bdd130e36884570b12000407693250bee44fa22bc6d100de000407693250986133c1f885cf1cba115c22c889f2de6027a2e7c00101da01bc36884c3264a1bb426783f10b9e45f433986a1295a52fc44f809e8b9f0004076806f28d6173a267c6d10002133a368c5c100dd18161b28363046a0bb22e7ce8b1e6a05ec87144d3818a032c73044c381b2168a0ebc651299d01be9b8800101da4c9423584c309a601bc0df858923ce4a9c272815903ad01be037854909a514de2a485a28a4700741d545058926168a060cf0d1fea05ec729406fa6e203b400084c300de56bc339917d0d4a1a84291846b0a0a06fc8f380c08a0b56bc339917d0d4a1a84291932509ca0fc42c48cab226e1412291c51504ca48c41b695950f05141633995a508e113d692f82b889cb37ec1328299291a4ecc6ff406f800203b4261806f059f064c953916a80df03b4235806f0183056415c406f89a6162423580c1000203b48f382b91f8e0c64167806f1359037e2d1853701bd016e2f5805a89a7000426944c3898600042c484d388d63fc2267c0ed0b45130e00080ed264a17dc000846b227d1306abf8186818f031c064904a88d716342cb8141000203b499281872d7e112e2fd80a0887b163405043e987b61b2c1b143db90f20d8a1e0c63d0c7e27f21d1c63d2bea457a167d13d059d0e0e1fd80128653112c74143219f02)) (q (ReplayFast.packedGroup 6 0x54a403a8d1d2e461abc34d81e3288501d668e8007072655646fc406b9a4203e2025c5af0bee173201bcd11001b001401b85131a6e15e40259539001a04c4024854900ea01ac67386d080d7003403a85cf1a3a03a435086ad0c5e187c2d785b12ab208fc0528065078e146c09a404b806e039c00280370a26012c317861f1a4208fa025c7e9054100f61738d8a806f001401b9851199e3474a64803c806f001435785af0b6600dc2fb942d05de033201bcd1d000a01ac09d81c52aee1abc03b80cb05de34642bc86cd1a861cfc2a8840f013600dc0f292e0806f0aec35686a10a3e038c0258d2f000e00b42d785b30b62173c1e68c4108d254842f18cd30ea600dc3b58cf4819718bc4aa80ca838b55a468e413b8d5e16cc09d942d05de54a4066c1c519ae033469a41c583c61abc2d9942d0d36510a09dcd43000e0e4c2d785f7195a04eca9181a98b5e2f1209dc5af01f717dc7fb40cba87e2202035c6ad0d5e03ec1dc82a0800b001430b8d370af20014035959b1a3901ae6998cff02ee33aa002cd111a6e15e4002851300d6008caf485492a720ae2035c61705c604ec2bc803b057251ac20786ad0d42147c67681cf019634bc003802d0c4a1abc35385af0d36110c956927b00d654ac66e8d86807756d415c40059a6e15e435780052ea2512c1178369039234ea002cd431a6e15e40028551081e1abc30280cb2aee34bc003802d0d4216bc2d985f70e7e4f740e295731c0232ec0278807007500f6a978d348077001c1c98d2d197234cc224803c800b34dc2bc85b30352001435086250e7e4d5c39d40059a8615e42a8840f1a76335406595771a5e001c2d785f71a7250f40358d7f28d6110c11284e91b2a00ec0028d490fc633426cac007005a361eb708d2c9aff16bc6a18007072616c42e783c72a9934ee35786ad01f60ee415c42db9af60b6c69d4d119a2235fa09dc2db287e04ea6bfcd430aa1350668c8d4085c716cc11a82e3035d359650c8a37073627ea6a0c62f0c3e090400383931a81354e51c833913c934ee317861f12aa5d6a68cc5b328bd336631786af0c3e0bbc11f8ce4819734b40658d18917f35fc6c388bf19b1073e6a981cf1a7534be00383d707b23682690d5591a3908963539511044933d625c810c8bd317a44bf4cc7a372159c6634ced9a5e04b46754cdd807600e467641a9846a06a2234c00719ea36546d0846919b9333e6908cff02c6333a6a0cd411aca0a3a0e4cd91287a0bb202bc05703910e3e084838f03793bfe30b924688d3528ca4c84689dfb04946c9450f8a2e143c4764efb87f6501216fc4db05bd3a660b08e989df35bac7c94ef1835a08f2774c5170d65391679e8e4502ea3bea772c1271b253b869478ee08a673eec2998eb49dc7406c1278e689a8f0f7c1ee8d469dc31b2c97c4ec99d923eea6f5d153078d10ce6f584329dbf052c0a48bb69dbb53c436e4ed3a87e0292767c54d0c9e4e12765c31906c13b26bdf8f4c8a67058c7a643e5894a0f941f5851b0d2e14ca762c4a51d0a47f2760c5fb0925148629089b309b93afe77081671c413af67429362961f0364587494b8a3e3a14358894a985330a47d14ebb8a3a147c36b83c69d5f1bbcba44ea5844e08ec31b4e91895a0adc07d429588821d2c14a94349d0b1a5c34e851e9cff385c7578f669cfb3b8c86d84b9216d3516328864f2d2906fe0df8445089239fa692cd251a8a04b47484903894a240c8e947e389721f8a21dc43b1fba0f647e4443b87ba0f5c7e5403d88fe0f7401e4267a2d2099c21d806524dd101e0e281c30036018c05c4245ac0e091208fd1d3023d099eba184070875035e06b82672d9900f61eb83df216500de742803d006e39f2742c7572dc2200c74295a7089239f2749c54d0e7d29ae1cc8a6a9bb33a4c77681611bb130a66148ea49d67068c7594ea986923aa258bc5e50bd62c5a75bc4a52faa5b5a487c3dd073d047e08c81172846047a11cc239121d097e19b825e9d6707ec32882b31d4618da757c1611da53ab67688f6302c23852755c139257d10ce21984de9d530cdc1a88b349d4f0a9ca7c94949d370fa4ac74e95955202445f64e8fa1324342741cb4f058e2cba6e5c66d0da6372a61ad17307751f36152939d18690c2e3e6830a87b70f6c2254e758e0e3df272fc55323c139763e38bb29cb31f1c5db4e1f9c3e2ae272bd543064113de31d84f694ff127c53f4def9bde323272ad11f17f5214ea5c88529ca72d0cb228c049ca3263c5474e4f84fa2aba724ca5516222b44b228b0c9c8f0d241a68a691c7f1ffc1474e3183120c647e04e2d8a9659d2714c085189d388e2f284d89c3f02445ff4c958cba179464a4e1d86a24ef2545c6c906a62a2a70cc08517d538460428c188aab155417d4e0f81223892702c4132175186ea1890f88c2b0d848cd434187f6186c1a086149bff54f4a378d609beb374c571454f8cce153a545c5ab033e2a2a6f7cb6515725914642454f829a0ff42ad854e8d0b536c342808907ee4c6a6f6c08518c1379e5a79289153d18563448614806705340194991932231126b0ceb51ac23eea6edd539248d324e71290a102ce3b923dccc932bcd1ece1638bde8db31adc36c46038aae127c3014537891214da348c6b70f71153e19b93210f66153a30ac68f0d2218542a247a98dd20a9c364944e8e37) (q (ReplayFast.packedGroup 6 0x289425286d52dae474c1d8861724ce040c4ea8a37069657f401a8a3d13d254245698a0b0eaa26fa0a8c5530ada4a7c512414f948a157ca2d91af10b246245128a0b092a48042b59509147900ee35b828c806f154401b83c1007628c44fe814f02a2092c51384a50daa5b5c8e983b10c2e499c35a847b147e5424506824710ae1574841424b87f6156424f853f106220bc3fe885110861eec40c883b0876283412589b72e220ec44368a3e8877210c4288673087628fc36985c5823a514417b443b8cb217942e2830b2fda46840d983b113ae26a40fc982928a6251a0a8c9fd07f6154c2b7856d141a091c51382fb2ce6372c51f414f948e196c204873f0b4a15ac1238fe4807700ec35b94c1112a20ec33c8a2a807710ec35b94c1112a20ec01d950313ed00ee35b94c1112a20ec3dd84b1046600ec36a91d30236185c93381030cf250444e8403b8d6e530444791cd23e20fec44d87db0076053c2a2815302ee27842f497291359053e00286b72982223c8e691f111361f6c24a861f14461b4c46d93d713c223b44e6403b8a86051c0a78151007508ce2a985790ade15b4119443b8e7e07142d242518d6e2272119d29f0c4a280a01dc43b0a7e3f9c7e78fe10942042c3e78eb11be6185c01d41c58aa615e435b94c1111e43bc8f089ff253e28a42b58625141d00de2a89817006e2ff431f81c5046605f425286d52dae474c1d8861724ce1ad423d8c892a1230b442b84751f4d05f6634811d1ef205f45dc81470bd22c4c1438e2306fe32243eb87d50da619b43d3824d156e40645b1417d98d204747bc8bb90bd22c4c1438e2306fe32243eb87d50fa21b4c33682550f761dfc17b825102f917a61b593ff23ad08ce2bc856f1fca11d461641c5b02e00dc5fe873f0b4a3f4c7f2841308ea37dc61695b50c5e15ac0e24037b02e052c2f48233006e04d45fa860d8ab23d2408e91c11e1100dec0b85e90466052c3168037026b129436a91d30c2e138c081813488f756cc185413585fa3cf47d2813526ae055c03b8c28806f052c7bc8baf006e31dc36993dd16160a1c1bf87d5107619e4638403792d225ac37385e503de2c2c9ee836b239e1a5c3518fc51f4a00dc27142338296154c2bc856f0ada3d347e98fe508f618bc119882f106a37dc24f88190f0e104c9fd8bda8bd3052cc0b873f0b4a154c7a68fd31fca18bc6fb8413181e18342b585e88c5f6064a378c37227d18b60a585591f9e3f847a484131be651bca1c8faa8c4b11d47f2461f8d6e3324a60447b829615048fd854307f62f4a144c553029615048fd854307f62f742b58bf6850700d45d541f3a2e215020f7c65f07f618fc2d685e510ea213442a917f10a246ac17f87c110ca22146e081ef03e609d4340868b0d26128c250874305060a2423d8d070ea518362af85c923c22fd445083fb2fbd04d607580f10269182e2af91d48bd317a48fd84750e9a303c45391868bd330f477d8bda8bc7547c0fe45cf82b2173c5dd91251eed173e5ff8475185d17360a592f523f51156bd984548b671adc4de45b18abe4e5a2d7d7c513b5144e0da8b5e897311a45148559146511a62af8565143d102651889fd3002289a1f8d1b113590f9652389ff145228cc94e86bf14750f4e2af97da879f1e7492343cd8e7e16921dcc7c713bd0c7e0428c5e861719649214301810a286a177c4b514390b8e52389ff124a283a16dc84330390b5e15296ce854306a44b0429595e2223a06bc00501ad098e2998023248d097e6948fc284672fd423a8c22844b3f0c47d8f4081af35ac11980d684172b5463141fda48e56d40e241e58e3202144ef88db1435073e32d8667141507260428a1c835356d40d482b8838b364c0d4c1272e4204a20d1c37112a105961998ea68277122414a41358a62240a098c55714fd03e6334830a81d324f441240e7a712233a066c3f107c9032e39e8dec815b097c6724075866a2622035d18923c1015e18f81fc809b594c306860a80970314494404587a602b2006d28f0601001e3628c02800b015c0028007072618b430f85af0b6254a46da8045001a0f3c8f685851bd6012a022c0570b320112006c00700ae00140068cb1009a01ac00286a71952015cb1d8d0d2ab605946c18e7b1ae101360028dab0d4e32a402b800719c212e4026806b8826352c6d1400d8d4e001465480570812003202bc0051a6101362d7953e809700146d985af0bee36d46d586a10d5a146c6cc84ed04c500362d785f70d4e001465480071b5636d467084b9001901166dc80058096163402580050b265db402b8045008601042d78daf19fa32944b28d9e80972504002403783ce5112002c04d000a162c2c68d36801b16bc62881a8800b00140d1854d001a164c89396c1006d003600281a30a961abc2d9800d1a6e1c1c035804b28e254f4882806703560ba2035c5af0bee557201ecd912d3900362a681a30a961abc2d985e92d2a35ac052806500c6467c0d5800d0e0e5d1c6678cd9117d00366bd81a328720292002c0050c2e01aa002c0050af6164c035800d1a7e16c42d786ad0d42147c2e783cd0eb21894399820b198e30743ff8c20801b00142c9800d00d601d431786af065a00f403a81392d7e0b5a03ac1392d7e0b6a035c00d1a2100de2d78d7b0bee3502006c0050b2603548a28d7a800b00dc002800d00d6) (ReplayFast.packedGroup 6 0x30f40a585530dde0abc2868181014e3f6a114c035174907368928f4c826b052c60c8e1d22e247ea014c0110e7e15242d28029026a0734626820baea631a20e6c1350aa6052c9e68c4526424f7a09ac553272e1adc086813518cd00a62a985490052082c7f540298052313cba98c6a805300a43a688991c3904d60fa8c4b02b22edc294923e821b0a54a6040378296182a014c14b27be150462340118aa200140868029006e0e4c26284d5002215b436a892f2dae474c15183b1023604d44fe8a3114860fec1e082f50f7a1fcc42884150616091ca848a3e826b04d435b86f3112a1eec17a40e386720a0a008c03709aa13140868029039a00442bc839302b205444fe8a31144e27acb808a4307f6156445c83c11eea3db44188835141a1fcc90584192506022407189d682a305440afca1f13c220ac4bc41518da2127c2ac929f13b61adc99d4011872616942b7815113fa28c451389eb2e0228342a088310fe600445214151826a057c4fd8151145d073601b84d5098a043401481cd0af20a049848233045227f45188a27148628341238a3f07f21552119c66d04650a064d9867330520a441fb80a7046608a45188a27148628fc24f8559023a388c0c28a83135908a61148a2513f623cc51742338da644e4a7d85db27ba4e6a114c6b72982223c8e6861f0d41073601b810d00520e4c2d281cd03e9080e08e920c839b16942b781cd13fa28c45138a0d002245ccb3941cd878216940afc55302be073431285b313e9073650f823313e5057e2b78a05046627ba086c10d0aa104d631e864913f504360148037098a04340e6815f2d16342c2d781350d6e46bc9508879111e43bc34d41fda3c222843a493ae82bf154c2b5815f0d5e28c44f586cd1419057e2a9815f148d073608680292d161d0c4fe8a31144e155c29f4135af8a278a086c029021a04d41e641c58e3e228c450883b23564a1434584a329ae1b6c1f0810b1d6105fe2af8122826b12c42a9813509d215ac0e281cd13fa231c4618a31141a199c9aa88a511465d7c3fe87bb10761a2c349847729ae1b6c68382f307c205fa0e6c553038a1c7c54688a10c921a9c3a49019277a0d2c4e341c59466291c0e28a44826b0f9435683e5039a04d445091e0821b04341e641cd945e290ca2d8a2482ff07341cf41358e924dfc09a412384a228ba086c10d05fa15e47d7410d806e04342bc8fc6821b469c26b9357079e23ba014c551006e13140bf80290ada26ccb6b403d8ce624c2014c03d02b205fc0fe85a5006e135426284d709620434014822504be04a4093801900c202da014c0052612056437687270d6600149c483c91a4a0a840d482b91b9e1034017819306c6365c16982cd099e00a46a7890e821b056426a84c509ae06a4017836301c606dc12f9137024e60a403495a481c70014376872706da1acc043895d12b20e14c14403d82fe07f42d2803709aa131426b8123006e05fc26b84c509aa07f42d2803b007a131426a8281036e44dc8e084d701c60434ada83b728723b1a086c005050204342b0896e821b06dc391829281c7322c61c8c79193a15741d98fd6807b169414081b7226e470425884430ce6563414882030d4a038c0db810d26fa00f4645855918f100f61ea8289007a08a2086c1b7226e0432091d1d70636145c112812304bd145e0028dc5035200ba18dc0050dda19cc18d87271b8a1accb33802f056e56d4498431b8ce606dcbc191370c6a60a2149d1c105264ac495785fb04510a4e00291a72c0a25bc757829305fa3b1a149c3d50ca90a0600286ed0e4e37f2086c10d05fa3eaa086ceb11fc2349415d83d5051204346a3876f0fd600f41408293090907f601b831b02b215e426b81fc863700dc0bf857909aa131426b81fd06363f1a1a0c14d06810f56157901906b20bac8d383cfa8820ea2144cb7321f905fe3d1817f079a05642bc879d1e9905fe01b87a3079a154400281f50af2154c1c984b109ae131426a87a709d215ac1448fe51fd63ad438f8fc707ba04bc45088a7303614bc8d58785104619a43b5817f20320f3c299851707a905fe7e38553028e4d5c0bf8fbb069210f23d3c4d70af207f47e391a726ae344c6b0443b906a1e1c8874289981e328c6478c3d051245cc00843d387a610ea3d1c0370f461e9c1e647c1991a156463d47a78af25e34002857906a21bbc7dd8551098a13543d383cf1f8e07f418a8ee88f4f0d447dd8147279d1e8e01b84d70aa11e760a5970117711dfe349950e86370014376831a824b5a54092469baa121a6a3acc55f13e91d0e6798a1f0da31a444f144698da204d4234864915191b4625c83e48d9b5c043d193548d5f2a3438f8649114227d44ed87c50e9250320afc4f913fe28cc0af89ec8d5b27f45188a270a7f127c1fd93210a7d04d609a89f48d4f192c32489988d43288c51691f113f11a6ebe297ba8cd32adc90c8a908c5f47ec9b68840824b56d405180a50572006403081248c5b14a47f345e981d6299a14ed2b7053a503a21dcc7d0ab2323a189c5651835080eb248202851b1f1c5c1414f9cb2323209ac9ff28b627ca01bc551006e053c6458a431816052c1fd824b19460a34316813518f10a362b681f518f22f2c24f8c970d720c4a125c14b0abe50120a7c0370aa21adc01d8a2f13f6053c0a892a1112e223c3fe91cd23e2)))) (q (q (ReplayFast.packedGroup 6 0x7be99291e7060e26bc9488ff502fe15645128e23144505fe5168a2f11ee28c2085c10b02b105f650882c713c1057e0af8a26821700442c785770052479c0f78134819b05f401480110b1e15dc08582950216163c2bb855121460334108967902fd084694b836d0449033699291e7252e0332085c58f0aee042c14080690182470436a821085c730e41438afa819b0ae430b80cd024e1a5c75b42958a92124420e842b085a0a5494b80b700fe57ba150c4a52dad0a566ed82b884234c94bab81efa5ba3eba066c617024e048406692d882fb00a4008858f0aee4a44244848b007607bc5fe8c8b0c7e05f20f7d5af252219cc9928295029607bc3068c7883df052c373821117ea25a44b58c7703de2c2a108c55902fe58348d3964926ae08442f48024852b0dac0ac817e851315647c1412387e63b02014c123005200442bb858f052a0a84144831308e60b8c2a843138aee163c2448289851230b2171d6ff17fa322c644863f0bca5fec25b88608543004409185770b1e0f4c7fa4295824600a46474293a5c20302144c5671fe909b62b3831284d34a5c13682688503042c90d80c0824700a401d8123007600a451941fd9f8e4d0c6b0417f8bc60b3a09ac27f0181042e06992ae805300a409a8a470022042c2a484891436431c506410b8022290c32d817f09d215dc2c784730aa227f41e084b107f607f4506855b23c2229445087f32356042cafc41fd9486196c23996ff147e1794340886121de0a220bfca2708125d742448a0c821748bc86f854309460f640a3810b059e185c77341358052004409a854909120a0415091c90ab60a5209ac385005200442a8813502fe4f4c0fe89fa826b11cc4ff8a450c16283c09a86d70d6e0b8c14989c3112e19c42ae829a8c1711ccb7f8134870b00a400885770b1e12e47fa42959402242c5054281943a283c1c28a44826b27fc52286ab148100a60088135091200a42bb858f052a0a022fdc3711ee1143e1b88f6c800b001428745b3800a2c3a16fc00505bd16be0028ea48ac300147554555800a4afa29fc0051a1102be00280ae84bb001412e42d9800a0b6229ac0052d9914ce002941a8a2f00146d44223800a088a286c0050fd909a6002826889b700144da42e1800a0b820eac00503a9117e002845e89af001448244d5800a24ba25ec0050979133e00291b28107001404144c5800a476223bc005295510be00284da884b00144764079800a01e220cc00528ed103600291da81eb001407a43e5800a52b21eac00522b50f3e0028780879b0014a4d43c9800a10ba1dbc0050e710e7e00290f28637001444142f3800a18da169c0050d6504d609a80110aee163c14ac55f1fe904d60148551002215dc2c78135050330f42ae8ff4826b15dc2c78ca31fea0f4cb7f8ca10bca03ea014c5b1002200a424485490b1e10941a893bd11321dec09a8ae501fa401a123c14b23f507968c38a8e8053004401485770b1e05641b882252b6a3bfc12f40298022163c1a89386802300442a4802903ca28c450982470e3202142d2856d143e154c46642479466091c44790ef26aa1c744488a05145a4f0450f4247a67228aa0f2c02900221524123871903ca286c18085a50ade28344c9882f10321c6418085a50ada289c9bb8a1a83cb00442a48029048e0b4c0f280110a9200a412382d305e616942a9856d052a0a0492789110e9a22646a993ec85e715bc0f285a485a7091c01480110a920bcc38c854905a615e435b808506350e1631e831f8aba242218dca011432157431e93af1376225c24a849f0ffa284456996d7135a0ec43aa42d38a9216942a9856d0636223440b82d3121218f40fa431b8b4a15b45008a112ce61d3444c933914290bce00286730ade46cc2d28719010a1adc4ce883714310b4e9cc8a0285031b041404295940228444ef83fd093e0ce40a997410c1244a2140c9dd0c26280a123c02900220a041e68549143615e41234281802200a414a8281079a12642a98858859b14d4bbd42818a920a02150ca01235a190c50a42958022152401481c90b4a28742a98a450c7a2424507856b2ea628a2149d4c114890a0650e82511431091e52385531486478445091ab2ece28342b59753144d082e4d5910d13b100a614080290e3200442a48247189a021462685a50ada082a141cc4b05562bf2123c2810d6e2bdc12342818052004401d854902961c6414981591e8a0a040428f7917450a062d294570aa615bc4c88283106a1e1c2948280852715240a58719052615e418f8085052a2b4c58082871c460dfc62d87d3278246ac8fd8c16852b183462242938a92052c2d285530ade15b414188350f0e1f6c1498c0110ed0a4e2a9814b052621048878b0a8527154c8878c228503443c6224181829618ba086c3b30ea900a6008810d052606040148549189a1aec1408c2d26aa1cfc7f28c8b11521f6c451883b0db619fc1bf4293821a060401480110a92157c0a5828126420a0a144c55f2402609c64e4283a3f64f7c60b410d830200441418e930b4a16c4086428380520a062b583cc82e305c4ba14247a9824ce4640410d8d6e154c08681fd18562edc1a2871a821b154c08681f48467248c36086090c2253a20c0c0290022152401d8c8f18c660bc2d2856b187a052c4c988350efa1e1c9958b77281600140818c8f0ad6) (q (ReplayFast.packedGroup 6 0xa8e0a581590e7a3d320a8c01102a202da112c74f0e8a4e920afc9f11396284424f8559274a357c942415184c61cf42a5854d042205fc0a8829902be28bc6b494ec82bf153439e81510a96057c108826305321c240bf822504fa53b2131c73d0a9a21dc9e291e70e1a469c2b796050989089639e8211132a269c4cc86c9054a089438483f12cf2479c369856f049726942f28934844b1264373957b134a14b4496899a82bf1cf4108817f143227c450983fb0dce057c0b9c36b07fe21da0afc94f133a0a2c4e587090cbe07ac27e8a1482a3152c2a6873d042205fc112824b04c60f4c0af815117f60a2c3a787b10faa0dda0a8c107042205fc1e9815102e5057e1e986eb16c22cf4145809102be1c349e78147278a0a645688de506aa14cc336851284c70b5c532424b98962a7c5f0828b01220f4c1258147278a0a646f280a5287e3e42125c0910c7e05bc10c877903d61fcc57e919923ce15bc60942258a961cf42a6821102fe052c1128263069a092c470873d1e9a3fac7dd8529063212ac59d42638e7a08440bf826311c22982131c14b0e7a08440bf928b106a1df49958a692dd20a3a112c14b0a961cf42a6821102fe08941258be7167259145f1424b87f602443268d6f21d2154c3bc90c10b4908960a5873d02fe298c1a493d0839b27c44ce83fb27024d2a0e2d6f91355042e0a5928b106a1df48748224816f00442a6854b016e056408581c5039a15e4125937313c5092e2af824b02a6143a125c9db2576277a0e6c0110a9615340ac81cd13ea28bc4f18a13082226849449465139d07360e68a1913f627a4b8c96f913aa4a244d341cd8abe478445091ab039a054c2e48f8327be2174508856b140107364ed911d13bd071608581590a9a152cbc685790e0e07140e68bb717362dfcbbe8bb2839b0cdcb9c41c58abe6042085c54d0a96042c4f689ff146628740e497192df24faa085c1590a9a152c08587071c5202140a58ba5066e3cfa085c159021607345c3410b8216313c5dd8337224a4ca49a281af854e041caa0410b82b2052c9c640b7802215342a580b7021615e438181c90e0e06bc3ac89fb13e227d48f084990d76228402691ab0546098c9ef41af835e07ec0e28a2f27f228aa0e2c55f04960fec0fd865b23c24bc445091ab223a150c0a390190f4a07120d7c1af145e284cbbe8a2a835f157c12583fb035e478415788a12356150c131c1472679042e05b80110a9a152c108817f0216098c4fd89992cb6271a131c54b0a9a08440bf8263145e2684b2d89ce84c7157c0d7824ba57628620d7c65b23c222848d5911d133a253c14588b4821700442a5854d042205fc17780b7802215342a580b7021615e438187071c3206bc0fd824b17f64fe45fc424b8abe052c125860f112622848d593df17ce1ffc5f141af84c61c1c2af814b035e5a547a441af8abe052c5338f49220a3eaa085c54d0a96084408581af04c72fecc0d8a888217042c5ff421186ba0c4a0d7c3850a9605fc7238fba82ff0d6cb33821082172fac085835b11c22d0a0a8d1dd0eed042e6068beb2cce0c4c6028a9304220a2c5a181af04c6445205bc0110a9a152c08580b70dfe15e4381858f0e0e0a040a8817f03f61e942048b610782312a204c1fb27f20fce8c388a90fb6509c5ae43c1820e49d20bfd019234e0eb480c81fb2cce1bac1e08c4b190205fc1cd8a9718ce3f3c64385670dae30ac20c894c878307ec9fc8c4902fe31941e08c2708ea159c7f043c1a30e229442883c107620f0cbcb8c7e82ff1594316415187e605440bf981b07b10fce10f90eb156a087c875817f07b35df414743c183f61bac148916107ca5cd419685151d65098ea9e87a512fe0464ad18ef8816f042c00883c10a9615341ec835d06b61c3437581511f8e4d5c18b83f304c654e408c8117059e364c030801908be02da131ceb504c6041c7d0828b14c90fcec0d8a9e87b3599c18982111f760f4e1a4834d14c905fe0bf8a9e87830a04085438582964f3a189d6670ca207eca1294e51256077603181dd30490a061fd824a821700442a6854b02161c1c04280cb0c7e0a041898b5706920bf4a2a4313a0320efc62b81970d7252f214ad233110a19e2140caa702ff0d34048828b02bd042e2a6854b0216313c646817f040e19440fd942525120d74a7293450f4a1dc41a48ed882ff387c55c834d0516057c1ad8b65223e32120afcde91ad63e4a085c54d0a9605fc2d2810b02be11cc1fd814b251620c441a87f30efa0a041ad835d05290a060a5928b106a1df441883fb2cce4cac140814b251620d43be932b10621fcc1fd8ec911ce08941dd8b6c82bf1534085854b0296057c6fb8f4d0aba024460c8aa7091a4a241ae8dfe852b5f64112d32b14d905fe2a6854b0aa6057c112835b06ba05fa112d667223a20d43be883107f64cac11282818ca207ec9448c7316d908960bf821191ce3ef20afc15f0ca207eca12928906ba53946ff964900c624aa0bfd11d106a1df4995814b1ade29b20afcaa5154d054662593cb1901042eb0694252c4100a651f8e23148500460bf810b019a0044014858f0aee0b3c0a894572a22049c0af90a30a92424c2b181ee82a31224948815f02a228c44f59701051107be65e89dc82ff033401480110aee163c8f38307135e4c940f7817f1fea15745058e231411) (ReplayFast.packedGroup 6 0x14445fa873d0a262df41088bf30a222fd4577828717da1cf4543829903d619046b186628a2714445fa873d0a262cec9448a872a2a2fca289c51117ea1ecc0eb8a8717de33e45f9451197e6605c4f9450f8d6e57da262c6c306961bdc44d87db27ad0f4e008859e861315d42bd815e8513127c2ac8c32824b26e46dd89af137e18f407140a38d96152c092871301460d6c29c8ff102b7061ca1f9090814714c42a586cb024a1c3c328928f0dd614e40ac815b07ca028c89380191df9056e0ad853102b2152c36581250e1e19449478539061213147f885970b025afc0c380cf186e585c1e98e0f05110f4e000850507a6173a144cbf317f6052c14444c58a1e2ad40008ab88613056c2a586cb024a1c3c3288527098a143c1848ab48a1f0564278cf81029a244a262c15b02b2152c092928f1c1e5ee4c0d8bfa8613590c147420f829a3e020adc54b0d96049438786510e2614c40ad8001145e28944d38a370d7216ac24f86e70662083c4f4835b20662752107c49f0611056e27885310a961b2c092870f0ca21c4c9478527066212e40ad835b0a1d056e38f88a3107643e4262820f13a2056c4ea450f8a1e0b361668a2e8a1f60ac515910b13c913c62a586cb024a1c3c328871306624a3c2938a45135627fc51d815b8bd60a2ca82815b110a18444d841258a9614c42bf85990e7a049425c8fec898b265430d871e859b291488589e8841f43e44e3415baa0a1a1c4424125841e1cf42cc857f0b2a152c298815b059a149c5ff8c8d098a2d94a3e8ab9024a43ac370835b09a205646ad44c5869243e443f88890f8a1f6c9ad838117760a2c6be8ab8859b083c39e85990afe152c29885271fda159420491873036228c554883b28fa43e45ac415b8e7a16642bf854b0a62056c1368fec841f1cf42cc857f0a9614c40a58fed04da157c2ac815b1e8e05646be8125156249545fb415b8dd614c4244815b251e0f942bf84c484071524101820f0ade0dd4856420f89121524bee859d0a6e14e4a5284c484071524101856b0a62213c1078549040615ac298884f052a12249c294a52c2d0a5609c81331d79083e06a85ed030e04cc76242038406143c1668b2116361cfc10786b90bd60e4c14a9724859b143c16688f10e7a0e4c2888ae709e22baa288d5010662193c244815b040e152455f87e9098a154c9c78b1d1646591456b450f84061524288873d0a1e296a288c2cd0a921cfca8088f10726144c28b84f106b635f47248a530aae1442278cae115be155c278451795d635f452e451189e214446be8a528a272b9c6be8a588a235e9c45184f106b635f45248dd3051d13c63cb8ae284071bc416685490912100c39f856f03be60a4107850f040613c41a78a5484071bc439f856f2ae60a641018d150a220004145859f135e033ca83818702723572288c5591611143e0ef8489080655cc72d420f8ade152409d420385320ec4378873f0ade19cc1c991370da606dc24b82030002167ca839573041e0a3c27ec2952971083e376820f06da0c542178aa1135d080e52c8b09093e212c1018894898b1524244840308ca11b4b0b91530c4e18ac28b874a868b1a6435484e086870d0c2f085eb163d0d0e58b8b18859b152424482cd068607b42628b1b16262c841a289c103be55cc22083932972144c41f44c58686081c183848902b64a3ca8080890e7a0cc414c8373098a2c5483d815302b23d4a262d10b00ea2c421a2cb1316422c9432d89c125850d0e1668549068612242018e5b1d9e296a1a1c2cd2ae6077c1a18a5514ba296cb78910a868755cc0ef82cd0a924fc46dd839306862c9458a8b1d164651f456b94b92f4214421a1c343161a1ffc5884343a62636ea166c34309fa143c1a184fd060e15242448403059a2c740a9852d14ba4fc472d815913860e4c1a284c50f063dcc117867f1ea914b60a9885a859b0b3427e450f9646157c0a99109137d0d0e2a484890806077cab993851cb6110431c83930a1e07b41a186b72ca9144e88d90f48a1f296414785eb19ed13f62a48489080613f40ef84f12ae60d0c72d8a5489fb2c5458686bf0c862c4432d94e9137113c658685490912077cab984410726371c58844c5868a05347b343bda37e0ef225bce4d1fda05e47a34469884e106c179445f89e213bc83f442da24a27b40a58bba884715d400841fd802207f413094911f5d07f600885750a921334216937103fa479c149c423052507f63788469059e07f4060442d802215d49b88159059d0a4e14982ce881310243e041fdab6a07f2215ca45144a2864bb28a2e883b15642b18c2a8813157c2b28c6687ff10640ab426d984a09b41e9c55f18490f06081966e85a30a941a582d0837716ac3638c3e81d312b40dd80e8870b0d3c48342c798960b1c5db43778ab2157460843558abe44743a688a723c10a166b4828485af28647118a16854717742f2875e82a3263c6ab8e50816f0a1c5284011802202dc0a8815e839b29d49448b2c82bf057c0e689e30a960b1c50941cd82b21cf4792815f0a962e6c39e94572ea62e9a0afc54d0a960a8c0af89f1058e276a0afc2a30a9a152c0af81cd2e325cf4b7c88350f0e054c39e945706aa4a2416b89cc86ab054c4cf82d78ab2443a0e6c73d28ae27842ac911d105e20649cc415f93be054c39e94571422057c2ac92890399))) (q (ReplayFast.packedGroup 6 0x55427a85830af2170c297804300a6014400b801524be16920aac1550345170e02a873f0b0714bc2c145a5a57a2374899811303110156297805489eb14bc01f804109e90bae25e82ea88af115c7ab43d7a1be4f6c86543a38c9e01d2181c3390d6e0a1c1d140c78c8a0f5a021c05300a2061c0638faf1182010c0928e23117a2f5c18140439182010c181c8cb0ffe22ea02ac053007e010402a83032996160e02a805306063eba297c05300a2061a021c043007e19d46d28017002a00fc020815512a21cb415c45219dfe0b3a28dd49f09be26cc28d41bf837e3a22285c5670abe60d227ec73d2649134e9fb91b503b64fd21f1c0ab07c5126e14c907b0011121e39e919a890309f44d3447f9c9e2c2223ec287024911be4cf951513c11146201845088bb040c4ac82d288a3194c1794449ac7e205446f443da912093444a4439810a0b5a211c63f2fda5334b884413996e104c75489ea88273aa41a5833913890f8ec0e85c30cba0fe423a845087af12641fd880e876f36c48f843a58af6108a1d0c56f09120f4a19ac3fd06190c3e44c940c80eb196c320828b03da51a419a807510c21a12186c33902a60c34447887b22be1f2c3458a5682d3147474284a52fae4bea054c6170a3900e636585530a96028c2b6830f2c3a0cc4054803902d24e3c64241698d964bec043c39309f900e6365830f260e161c2c180a32c3a4b4c04386170ad612c4274814b1dd63d0c7a28039025a0e840b48de1004e243c0e394451e7905a60a5833101fa02240b4877b0fb20dea1d0c0c5074902a6365830f2c3a0cc498385870b06028c20792d3010e185c2b6856b0aa612c427483a102963bac7a18f45025a0f7429788270fd6121c23e80a9074b032471c946b1bc10e869c78c8c861f4b4c04386170a961b2c05192fb072615b425283a10dae0c3c1d28553076e26143cb8e5c876f052c1b88f6a874b17dc0a7814b06e24dcc7b78ab313cd0c3e2a580a311ba0bf47d485870272061c08980650c1d021e2a58087257a237436580a325f60e4c2b68553061e269c51b89d5054a0d1c422430f861e28ec4d5964513b10c3e3cb828f059b596c4e840878ada4dcc2a9856d010e152c36580a325f6587419882cd07260c3c4f640878ada25dc96980fd0ada15ac04387c70aa615ac2b692d301fa152c36580a325f60e4c043830f8f2e2792043c9ed1466283c4ff854b0aa61974187808713550c3e365947d2692276419882a70d7a0c34bd4408783da0fec0a9833519d21a3c187407980f2021a018c0310e1d0e862528520873b0a64004438386b6599c32893352032497c1db40f5a6a225d436a80f484ef1694285937082630fec098419b8c920e0a095c6971981031e02980550605025e4fa815313b5012e4d18a330aba283a016cb590aca2d92004d0550012413c2c68fa08013002478980410a4e0044099921b00123c4c0208527002215ec7ac905700123c4c0998179294a3982004cfa100123d6482a857b02ee415a004d055001239842bd817b20ad002682a80092a0e033caa48ec31ace0f94704811b0af616340ac90570a3a479c25c8167207a0c6482040099ace0f94af08009208a117401689b30a924152016c009208a0f8c30d802d087256fa016c57b20ae187c0679145206d00261c9804b001248742c690548013012c761812b0c36412c2098d67033600241f28e09018e41542bd858d20ae0e9482740098c36412c0258ec30256066c20983d7005a00e4269847f2dc2200c40081c70eda1f8421e83a1073a0aec0ce8009200211bc04b8e088337110caf08e610892120204bc6132269012e30d904b08260e4c01c81392c7603ac49984b10206189482b857b0b0209dc82792fb08c65924253812d0936382473084d30096411c04b844330920f1204bc3d7005a11fcb7088031002071c3f087610742025c0cd820703564002312d8430c3f05ec7304413881e104cbd18e088c37164482a461382663c4c730817b0903415c2bd9054874b13bc1d24447a10a385483b84811cdd11162228e6b2106111c83f44458c2639942228e668c2711246e4445f88be3c6225ac4b516ad122e051854b0e7a15bc92285a10b3a1a8ca4f81390916044c307c0211dc10e1632583848c1b13145a7460b869a0d1c1cc89d68bd319d439a45e3a24a2eea02dc28b00b5173e2b685748b93310c9488c148b4b03d49144577a52215bc000857580221682007c56d001d150e3b38210819b15ec2ba80cc8a7303d40944533868e5964929875c8a5b239c46e430da236054c1868c328a2f0ce40f889810d121a344578dd68a274d241474511aa2a276a0f2c6591b35060e1458a890516060c0f28a93050e2934b3c828b0a2229bc0a982a903ca2a4c39e8a911c961adca7f4511851607945498183050e2b4c526418383d60a2c5448559093e04740c18cdb14dd09c60a98cca83070a2c0f28a9303d62a242ac811d050e293433a827b03fe0dac8c08271014e06cc17b87bf0f0a060a0f2c28b03ca228c41d8679051d07ae4f981eb17ee14445fa8bf330362a1c8c388a1115246ac3ed8513284e51f459d451383d62fdc2888bf50a962fb4bd78bde83d714445fa873d0a262df41088a870a2e2bbc0f58bd329de2fc44458bf28a2f14445fa873d0a262df41088a872dca0dac59d921117e21af4b548bf283d7) (q (ReplayFast.packedGroup 6 0x2b342f381d70be9187ea448df5112917d6574834b06c641a4850943f228a068a285cacd01522b7cb89887f1016142a2f1c5e315c1179e1f98a4a8bc702a456f8557159a1af457385e31791142e3cf81248153142c57480a915d615b436a898715ba1aec57384fd13ce17942d68ae109321b9c39e96a9115a292c9448acc815302a4573850b15d2179c45288a3246620ec57090c715ba152c25286cb2fd22b8a2f3c0a92f8e2b82054cae715b602a44f393c12dfe2b6456e977d15c502a656d8ae70a162ba42f38add25a6028c570856b0cb6157c39088a510a25e5c1d880a88bcf1aec2f296628a17142c57394810bc717ac571450b95ce1adc575850b15ba12942b685312dae0ec423d89e706da06da285caeb0ada1b543b28adb010a2b9c35b932513ce5304573863d112e21444218c9512122b821f9c28b07390d0e1d888668133103c04c858f06860d743b39501010a01d21a1c09905fa0dc42f181591eb902661a183f32a020cc404c850b271d0fce1a1858f081e01d4104865b212e3a0a1a1c61f02060d74a8081fb081e19449fc80750cb6425c1f94227844e179a16cc2270791047e0519422813b012408f409b807215ca04cc54d1d9e0d7404c809d0ca21bac201809b05b219bc23b83730bee42ac2fa83428bc7052c2f1462f850e0d0a316cb8128ca2cfa2c1d465176d153e5a9816517410cce19987a880eb01d4061854f0b05187e1ae961c8b07160c30f84b506920dec3ea883b2c96315a30fc2fd0e7a5c0c34b861f0ece46c405bc0b70739187e2bc815902963d8a2c1ca1d13961af439e919b0af20cc450a85ab2c8a26741ae89df2b160494b3c88eb1421153e03a80c30206153c1ad961c8a9f483c39e82dc877305246804075818615343758583077201d430f947d165618b45678477168a272c2a785788c5b196c1439807298501d62a6864f00ea2cac081961d0662231230fc7c714e50ee68c388a90fb6509c1dc45838a9a196c3278abf0c3e160c3168349298518b69938b508b0715343278abf0b06272a313c7ff1429160e35e865b0c4e037c2c196468c3f0a2c2a6864f157e187c4ce86278c9e07ec1ae93f91429187e1458287230e22a43ed942714c62b3c5a881f706ba4fe2104d18721e2509a061c0c3114620ec5f3867917c5030e5f380c3230e2faa061c62517be030c39e8be90c3e2ce4348820916f60dac316461f81861cf43178be88413030c39e8be90d6e18945ef8be70d2220dc1048b7a8187187c3248be701861934a77932517a2154c2bc82fd25122fa4313833515da0dac5bd464d8c3e1894a888be717be2f942f2943724fd187e30f8be70c4a2f7c000811d1e4225d409380110c97428c2d3461f97ce18945ef86ed248a1a5c21080f5250d030e3129211018656bc30f40c397ce2f942f286250ade030a324cbe7150a060c00482991eca53545bd863786d641c2317cbe70c4a2f7c2e1d4890b862252312c625088615b45f3862f17d21cf4b3c857915da1574c09462f97ce18f43178b7b067224dc37c462f95a618b657686278c4e2f9a312cbe717a24a44adc873d17d21adc2bc862516f60dac5768627ad022f8a312cbe70c7a263230fcbe717ca179406145c38f764e922c7d47d0a5e4a222bcc58f06bf284c2e1861f169e0d7c2bc8a9e8c3f170c19882831736184ea4b935a8c1f30dc05245c38c1e313c2bc8a9f05062e6c46d8c4d0e7a379c9448a1302b20ccc17e81491eb515e61418b9b2a2a312a141ca130506313c3098afd18925a1462542838b1e0a0c1c184878e7a05fa141c5c3169e187c6278283189a0d245a584870e7a150c5f08a9f01220bf48938e0a8507184c57e8b4f0d860d5c3789427178e1f4c54f8749050615e230fc61315fa2d3c1a489668c370a141ce45c38c262bf430d8c4d0b86312a30dc61315fa0d6c1ae8b4f153e0a942998c488c27183c6278613169e163c30d835d153e312cb228c488c371cf443b46138c1e313cb72858f8b1e3132307cc4b230e228c41d8679189118361a593a524a243ea2e7d33525ad163e2c78c4a8b875a0462445a58d6e0ecc23d458f8c7a1adc379889b0fb623545094567860e05240ac8f708707040c1c19288850707ec329828306ba1d9c2438e2918964fe46244283989a159c627858f266a0dac6248a1306a2495c8e282828b1f18346264567989a183462686ef1892284c35f86430b1e2bf423b8c130ace0d44b26458fa66a1c6412483748af3313487d8be08aef14c42bb8a1d0ada149c2bc89df0b4a285c2e192a90e7a163a2e1ca19024a0a1cac589cb0b86286c39e92890739170e32c83391b35169627e858f8e8e286a2bcc5310aee287450c856d0a4e2b4c09285790b0717ac50a457994320b5c27e86df14362e7c44245778a62149c50c964314290e7e315862301a60e7a2bac47321de397c2ce452f8af214362c785930b160f4a1e6c197077d088e0418222804b00941e6445d850e002200ac01508b90e9600a83a4874300541d044f5802a15d2210c0150aed0f4e00a83d2819b005406641fd802a173a0d1c01503f9004600a8010807b005401e4195802a252a036c01500d9055600a819480af00542104055802a015a029c0150a19014600a8958808700543ef4041802a255a01fc015128d009600a8944802f009400ac017002a00fc020852f00aa) (ReplayFast.packedGroup 6 0x6740cc85b500560a9c00382070d8e0fec0058499262e2b0447e812f0976105406482c107c223243a987612ade024c039867c80170fec4af8a1d029a4c5c046841501160f7c9ad87cb0e9a5f346ce921523f612842518c47001607444038c510909013e027807183160a9c36380710b561b9c24c875a80e3446c8e68a1d067a370a027c18b054e1b1c41f87ad009e4c7c50e833d0589013e3d682a717d627fc19e8812800f032c0c586c70b561b9c07f81e90932001c49f893b15262e1c323819f054e0cec0f685ef00e249ac10b81d3009e04149b582c880e31264038404f83da0cec0cf864709321d5c3b1804f043601c642f8798809f12cc04a833b00e21004296400781fe07a4065818b0216447c02788c9000d013e0e9890113d9001e618884710221b1c097864507f60e6c3fa84150932067c00383e111f2023c013883f009e201cbbb85eb0909042e07f81e9021626aa07fc18b0d8e03fc50e89ff1356067c61888490f6a0d1ca2e40ff831603fc0858aa706be0244631814b124d03fe3638beb1526041c1a9819f26561ddc3d882ca8197062c07f8beb13fe032c54993e50452211a065c0ff13fe2fac065863b0316326c1088c0f072b4bbc12bc89904531dec99542119c3208420d0c5590d9d03fe0d080fe820315ac08041d18aa615740a98c190a8a125408040ff8196062c50e948b18c60d7c07f410189a65422065c18b0d8e032c06186450202074463141018196030c0c5835f143a03fe5d2833d029a0a9c322895b12be1b1c114883f0ee655042dc85bb02de040407f8397072a06640ce808b0e81032e0c581a113fe083460780cb26560d243bc8773006a48cc5c393e504222a4a106c6c70c8607461a5852b0de906860c59191108e20441cd849915820bba0c5cb4316ae062c8c8883f239a06820c5cb4316ae062c41881a1a516052c4ec418b96ae247c322839b07f6245c48d92330fe64c7c20a931703a203241ef81a100e608340c5878b0f1a1d4c3b1812f01265dfc40441a183422d5a097c499073623f409784ba8343095c5ba418b831608340d040c78b42168c2938473018d14b624c81ed054e58c418843cf8a5a14e202ac0a311ba1b2c3758d750d5a5b7c35995010c9e4a3c6d697030b0e25d42998055079e119435686a08a6723746ba86ad0d664a3c2c386cb2e0617b476785328d675b7c46e86cb01461bac35785610272044c095802107511abeb6f80a31a791ab636580a325a600e497d80490bda05a428e8ecf13651a8604d853384da4232296d3710c2e527a169c4a9056e0b4a1afc27d06b6163cb33817f0a5e14b213ec68f04fa31845a994b314be286213ec68f06be09f439e835d16a6314c55182a5037614cc621967915fd09f639e82fd10ee1a3c2a18b5315fe0a64551827d20520d2450c46938692418a347c68f0d2614bc2a146938d1e1a8434986a98ca20d7495e81dd83f65394b3381dd03591a4e2c7868f8d261a3a350c40f00e90e061a683810eea43a2347c68f0d411a9e1ba902a8d430a3c62b981b14291a667de852f11b91a3e3478693154e1a64081835b2c3a1a82343c5eb051618ec1bc87d7108658a434346a197d62a9c50e869b843e0d340488e170a5e386a34cd64516ad1a4e39e84870d260dac9539211074a0bf42fb8c51211d1a4e39e80b689af100c26b468f86be1ae42af84608d131a243478b61168229a45b4849907f6052c61a8dc08d1f041c347828f1902157c1a98ed48d1f041c75c8ab50abe3b9a344caa316a6314ca598353033e4032342cebf213d00b62af802c8cff1aec35e86b916a119a608f95430021142e5578ab530022a3a22ac9b32b0a4c3a184c455081e0734184864d0e7a142c5d7464d8ada143430f450b839a1cf422a8bcb0cea142c5ca83f908ea158c17d89e70da6183e14d87bd1036171608e82f50d261712285c73d13d615bc0ac8bb90f3a14342ac8f7c88ab0734184840f0d6e1154286861f0c9a0eecb9989e288ab1adc0e686750aa61c942b7856d08aa2eb49508b8b0a16225a22ac56f039a1c942a98675253e2e345db89e30a16225c70e43098e32073404281cd0e7a2e8c1dd89de84c310f444a976913cd073622a860f039a13a42a5830902b209844ba858d2cfa15e429488b084c300449b8826129223832331c9750cab438479c84ef21cd19262f085e5177d183e0e684e91fe225d408e8f3487771adc1dd44558c1e073424f840f0ab219244f5814b08761152324c8f30399183e5dc86b713c60eee57b92a0839b1924b3c8baf039a2e642a581d717522eb42f58a75174e103c4f08159029602447bf860f1bc50736b3c8ba7093227840a58dc1106a1df41dd8207265607321ddc9e10932052c6e088310fe60fec53a83bb1751192635b92a12cf21922326d37f0c93226c3ed88d513c101a6a8f93710252049c26f802100d20ea230fc4a50a621b542b694010a3517d65d78b350d7a30fc2d58bc08a1718fc421829b169a5c42054cae10a162bac0548adf024a052cbb1450b8a162b740548adf0e32021409281590ab2179e0a5857b9f063e042bd8f4c8a172b9c28580a915be04942f38aeb0aca1c7cc0d88a114961d242c7935d15d1179e2fa8ae90e7a075c2f345f5b02e04922f1c14b0a81142e56685e315d62b9c285873d0c3e2ba2285cae70152178c575850b15ba))))) (q (q (q (ReplayFast.packedGroup 6 0x154c0db8925024a236c1b5830882fb1c641804105826204140be873d2b22067450a81e92a7619b427e8631074a0004bba8a2083d31aec31f81d3a9ba5c420bec105026205b40f7817d011a0e942a5850d21ae074c2ad905b145505f60f781e902fa1bac1fc863f087e022c8c388a50fe6210c20b816b220e0224147827b1d6507a60f493490116082ea57828e83d3040c36581e883df017cac881ee820b04143858701020605b4207909121aa50e4aa7849283df28ec82d8a1c83d352bc50a946513a104160b8870d020a1624aa38010820b05c41d2854b0e0e04c40b681e921ae04142ae8578820b1c1c19881052cf207bc09282db0fad04160008e8f0a52042c08291e7024907be38383312cf20aac09241e98a9604c40b683a521ae074c82d8a3b20b6431c51541d38af2156c50e41cd811626720b8c13102e21f1c02f870f0ca25454147819d82d6062e2e3886482e304c40be805f0e1e19440b889ed132e07341f9417180be1c3c32883f906b605c4be783f310ca218c41d91ab0cf228ecb3c93c523ce28ac51081470aa653aa0b8c70f0ca205c44ca85eb084505f60459187114a210c0b5817193ca3334147408d8b1202320aec9a1011628ca098c15d141e04c40ae8171141a283c2c7818b139105760b88a0d02da18fc0be815d070627240ce836b024a5bec7118865049a28220cec71900be480a0aec15d02da266c5b5828b09f505f60b8817d141905760b88a0d0cb6283c0ae86d30cbe067402f83f0833b05c4506865b141e05f64ee81ef2a2a075c4cd41718c7e1adc0b8819d141e05f4308865f02ba049436993dd13ba0ce4b2a417d82fa05b435b863f03a35374340419d82fa52020ccc40f0aa105c62a98a0500d6283c0b8856d140505c694e86bf140d05b60b88475140a11d444b885102da280c44791cd23e105b623a8199141e05b4378840f08e615b40ce81d10a1a021430f8a0083a315b42ce93250aa2282425296d703930ec4185419d88ea0664507856d02da149c2bb8c59010a4c9450441998cc205c69bf816d88ea28340b689c902e2062e8c388a310765fb40bec5eb140d05c623a805f141e05c40eb854303dd05c64e4899b2c8a281a0b6c475141a05b402f8a0f2512266c14583f32dca5354184416d88ea28342c781319336022e320828b08160a2c103813102da17ac297808a82db0a2c10387190e7e04c600485f91eca0446b5f8fae8117022c4f28411074627da045c64105160b3432d8abf0d32193c0a389f7081646142ee953b114a210c8838a0727ee28840988a2a80bf1cf429781c9148a022c4d5828b00bd022e716835d2d15017e522968b060e35f404582f913562afc34c835b0c9e351451d89ff0bd621a43438197042a017c17483c10222339c0f38e06811727646be808b1475053632c96468217289408582730129042e5128273145205f40eb846e820b2894124810514521cf4143800905324a244e6958b0a862782082ca252d0a288207fc673099d02565148a27012a225441d86791441025631e94890df22734198833913c20be4b958a212d020492049c095012628a2065c34b0a1d025635b836b266a2734a44889510760ab41268a2281271ffc510408f894a05a4024851a811b16440084073810a315a038d6670359004e00984b500e2002c039808d0c76023c5928a470cbe0a1c2f583492905023ea4488971086023c4f696771359023e12b9488811b328c52286430729022e52296451355004e009807385fa12d4005800705de041c0a5854d06dd004e25a8071001612640038073179a2f3c31d842d0116194c4f6833f020e4bbc986801311320e4c1fe877b172e12240b8408b979e1264373808b150101ce25a800b0932247c039808d0c86023c049814b009626ea049c14b141d023e0478a0f020e4bbc1ab88990ef605b2047c3fd0696004a046c073096a30f40058a47132647744174073896a002c0038073054a1bbc23b8acb09321b9c5458a4680e712d40058073000d022e045910c80e7135c31c86ef08ee126437380730117235c44a4073a5de082a038c15300e201cc4ec89ab148a0a9c19d81ed06221f249198da680e701cc03893bf060e05640a980070a9a0d847b3407380e24efc183815902a60d9c0454071860e05640a9800b000e01cc0388cab06c6022e7b3852f1ed101c6038809916e901c60a982a7067a01c43b9932a80e70c1c4a94071a39a446cb87915880172d5c0058ba5143a013e19e8612805717ac6b6400b96ae002c1af8c63143a2a9c32192ef0296246444785dd239a15048fd8c4718324fdc67d400b86be318c32186ef16ae001c32981fb143a4bbc44b888f029621448e691fb183211dc8a78b0318c258fc62e4007800e030c0058ba50196062c152835f18c619141fd834b2242225c44a889b0fe61ec43ed8829082a23446304007809e0e6c24c800b0316001c4f68ac1085a5c5c4044007809e0e6c1fd8499000e062c36381fb00e220c4417874d2466203444c931f005612fc160912100e6291a038c04f01964474038928a80e70d743288c7280e317740a5804b09724fdcb44404f819617740c589ff029601c44c9854117ba2fdc9fb804e80e320d43be932a809f30242ef8c0c8017032c0c5804f0b6e01c4404800b17d627fc015c4991581002e03888090fde032c02785b70316) (q (ReplayFast.packedGroup 6 0x275c4ea89cb0aee0c9c26f89d10726021c1a2878283b70d4c4e781db138e275c4ea863f01c62714a1781250cbe0a1c193879a86a71cf494841dba5221cf44e7929113ae076c4e2815303be265442d89d083b715c4adc840303b6274c4eb80ff285e0e641b482c505320494b3381b520290d1665b89c4864f17ac4e8411193b20c9c2f28110864f2764193811193a64844369836b07e20bf4143800927660442193c9d905fa136431b8124810f27642f5808703160fc436982fd04eb17dc84a408784ea1fec0434275824a062e0c5863b0bd64332043c63b13b20dac0ff86750cf222144288843010e274c46c920504e9021e4ec81ff06d6021c35c81b70e7a275c042915f0a5e15fc4e5833108620c9a043c9d1010e275219fc9fd0126290a19ec5db2c9e175212ec25d05310cee17d827d300a15e2183c2fb081e0c1c328870f0d960cf419d8ff12f4635d42bc814b1ebd0cee7f883070ca20cf419d870f0d96103cb6f85c12ee10cf618386510e2a0d740ac832106770c1c328870f0d960becaa18ff086071b2c17d86eb0aaa0c0c1f5812a866b0bec08f85a6860f0c1c0448ff1066a0bec72b82fb2b1e01541f443359fe20c1c0ac82fb0122103c19a96df075e0a3c95a827c866b0bec185c9330d5d0c1e207978486070bec0898119004212a477042fbafe251f4959835b02e20b4c17d8a7d1706024476f81591bc6449c7a342ff8296157c6b742fb85f605c4bf8835b041f056410742fb85a60aec3d782d302e25fc41ad92b317f63b7c99442db8a7e029406a85a685a751f4169828f02e25fc41ad8159066213c453b81492d250b4ea3e828b05a50b560f683b885a700242fc96bf1fe105c6bf8835b256651f416981710a2226620b8c2d328fa040c16697f102e20b6cb3c800105a90b6e16d82d32fe251f41ad8953230e022c452828f0ad2267216dd7f1020651f4169817101460d6c16a81590bf6057421681530116244a16ac2d328fa040c16697f106b61084b3c94ef0ade03d408585f72a761952169d47d02060b34bf8835b0dd627a451782d312ee59e40ac83cf29b2042a169ca2f2fe251f44d3835b13d24acc4fd96f914310b3614c82c500110b2e14c815100110b264fd8999011627fa162c12508fa1202016c71900590aae2ae833481db03b423f411b8236117a12ac94304a901669448058833b38c410e406f849a01ba0b5c507033904be34f816a81071b140974079810601e214dc2070c1503d637680f4852b050414a42738dde3aca135c633073d099e37782d283b74fdc8da81db0786134c337847104d606f436b91e300c2560212dc78f1f81095e1a2843284ab140c13341639ee2058c76d42518abe2cba079c121024e12b407984d483bf194c37681df07ca15bc286938483a715b40e9424d827e09346c683e4849b04fc89d83e4827f04fc12684830b520942129c389075509461268fa8815f0944396872f015e169a128c59f0b461c9c057424d9aee04fa114c1491225088e1fa8a9882c33a5c0b08ddc827f06240678187031204fcb69421b819e551210bc2171de503f607e8089031207a4b694217811203f40b0806f031205ec7be858706410856a1f818683e341a40f781f1214200441d296a11ce507be0f78fba833b0f9c0ce981e83e307c47dd421187ca35820f8c1e920d107be2c690a083d350f4031914483a71b548e941d1894a146a0cec6d70a75066668f8d810b2636220b6c10304ed05ae35282d50aa904c601093508017002c62b4105820a197435b95f302d617ac14741058cba1adc31e8093020a04c40b681d08263197431e86f1033217742f285eb146a27dc369866d0ca606746a986f9112e1ff4098419d8dda040c1119018833319740b5c63d0d02219441d86b70db5041632e86b70c7a04140e885eb0bba1974a9d81310ff21d24a4489d082630ff4a7d83b10aba1132082c9d9069605b4721409382620414049816b04a206620b5ca4714625f1c452884302d628e20ccc0930d6e04c431f81d302db17ac51d4123811a0e9429790d68127024c082813102da048c09281990aa60fe40ce8a3f05f615b4513419d8cea154c369829b0f7a206c2b685c5144d06660b681310aa60fe432e863f0ada4dfc44b888f0ffa210c8e6844d0d020ec42ee85e529f6288c8f88a2c8247024c2a983e30261025612d811d0ac60ecc3bf4093824612c4082813102da024c04a819907620ecc5138577054102560b68131020a048c04987190c7e17940cc971107620ecc432883b0db2149c1508094833318fc2f2830b102a5c42049c65d0332067451f86b72be6269435b8925024a2b4c1b58093266a18344e9419d8da619b49ee812501560fe432e8287303a21843d087f704a64c2c2274199881e06640ce81250cea07a436993250c9a042c2b1860e83d3236c51f419d8cba06741818a3e833b1b4c336828703e21ba41fc865d0c7e441c12a88630f920bfc2d58d532cd506664f583090d6e24940924123820a0664091417d8b3a16848518768824705f42a9816d026204140ce81230da619b414d8831112e4ec4b7b8a3082fb05b40988105033a1c649668123820a05b4098819d0d76048cb7b86ab111e28b48e6909b1722249451196790249048e082840f02da05f451f90d50bca048c872419d94361adc35592a1142e225c369866d0536) (ReplayFast.packedGroup 6 0x59c8314131adbe574c02182152d7e04c42c985870e7a09cc150c243196a41ba121c24320c509ce09885870b26061c06796df2ba6010c10a80fd0092091684687931ebd056e71e817b1de503f6550806f02c205e474f80fd1bc504c609883a502b5011678d907d008a421a098c2732ba65b7c0c380dd2d7e4c942ff80cf008608542ce81310a9604641224131ad7e061c06e96df2ba64c942ff82152126010c098836f1266012411fc8e302ee0a7a098d6bf030e0374b6f95d3042a424c067823f00860e0c198813102320c6a11fd32525223742098c59d0a924c9411f82a103a604c41e3423f879608fc2228c3918420edc5ec4383848641a21b7d3250bfe1f9c07b8327996a41c2122d0930b3a4c942a5831b0fce03dc077935702b223fc1af8127020e2d9c122431b85e220cc186c5790ab215742e442f196c215642ae8b5b25222d22139c58d02b5090e535817d1d51085e2c9897282c301bc10b817502c1085e6f182171d3d03de07780f702ce07c2090c06300ce027c00c812120c103863d28551048603843e190608487154483087c3065a0adc96d8f91024a1544771423f852211145ea8c1b185a18345a341ad83f601c480c87912ba6090c32981ad047d090e0be80d503f601c4196869f0d4a061c0a082430b26509435896df0dde406418d809f0aa200741d484e2848b39b40bd8f1e848707ec038832d0d621a9415b935102fa03540c381410a3e5b7cae986ef07ca451434f901906361e448e881ad2cd2194c1d7822b0b36091484696b7048501c60be80d52d46118c47781fb00e256b2121c3770af101c6ae980708247048c7028e26847b137c0f0c4a71d0105f612181e111de05f413986170e7e3c847d790932a92033c0bd8e6e83c308f40be82730e7e0bc40f0860127ea5b7c27a42f186de05f40fd82730e7e0c34352832d04860acc11e82e30e7e424c7d7909505e2578c79090910b1a076c149908b064e4e7c68b436f82fa07ec139873f04860c34352832d12663eba186c24302fa08f413982b306de0c3417884790bee1cfc84a430d861a090c0be82732032109415786ef07050dbe186824302fa09cc159823d0dde0dbc23c82f120320abc212838385d61cfc27a963b0fba131c2ce436f82fa09cc14987b90e7e0d440f8432786961cfc0f8430d847a0acc12188ef05e211e42fb817d04e61cfc84a829305c707c470a81671da10a4ea9d952c84872d549b0817d16aa09cc39f949109e905f60fd82431d460acc103830d02121a5c35286a30daa1c9c369832d052605f45aa936082fb473ca8396df064e05f4046846d07960dbc74382e286df17dc004862f212905f68d397d302f90c9eb6f81410b2e00046fd858d0a760f2c8d397f709a20b8e2228446852707ec08482b3061a1a9419686d523821c9c8e7829282130acc18681fb047a0dbc19681090c2e4b7490d88ef00ce599c778410985661ccc139830d03f614bc11e8ea304860dbc19691a7239e04241c185990b36541cb6f95d308da18041d493612dfa0f1cbab82e3024a0c9c04989f7089227e2171c1bf20c60d445ed82e312710e0e159830d03f608f41b7832d239e1bbc1c18389097a0f4c13f8ec68713473c4779667035a018c9708ec687070acc399830d03f614bc11e836f065a473ca1c92e120c10dbe19182b7055e51ccad080670242574c706430daf024d0214accc30882271c4fb8999033e574c0d8900e8307060c5a0407ba24e5704327807a800f001c602424b8b561b1c1529622841b00442d3402d881200b44388c6a805b083463484b918d60d24016858f069a0412106c4b906a231ac20495f70d7e319209dc1a30b450416082855f0aca2aa2082cab90ab22ac2079c2af085e23ba015c9a706de26ac2a48c83135232cc015899b0ade04ec1c9828f0bd652e43c187e50662219417390cd171d00ae079836f1356110c12586d306de26ac1478c8313520a542f5802b07fa110c1c1836f135615243788105061a0834239899703b6109402083890e5a41948b18221066210dc2204389a3620b3214ac02b06de26ac0798001051e110c2a48987135217ac1068105126a076c239810307a636b4b6f879481e700ac221836f1356152425886d50ada074c2bb8987051e26a42f5810508e60f4c14a820d03b6040c079438380560e0c2ae899a8707154c1b789ab005612c424492650ab2267c0e9857704360f4a1b7c02b0abe0a3c35c89a708c20a3a1abc08b146d0c9e5058a25146e4bfcb05811d147a1784795402b86ce28cc0158c83146100ae51789a1064e0d5c145802b14550c9e51786b706ce28cc4d0865f0cb219740928a2d140a1b4c2b793dd064d0d9e517808b13410d5e198834f2a0228c2193c6fb13c50aae0458a0a83b7021c4ec89d503b6271415589d70116265432881fb06ba4fe44e842ab8d6e2754043889d13b1076e9b9808793aa076c4e680870ab2273a043c1110e7a275c297832703b62734043856f139e4a7c4e381df027627441cc8436810f044439e89d70e3227244e782ab138a021c4e84345996e07c2088c9cf0222271415481db139a0474143c49f0ab209c2088c9d50e3204420edc1db13aa024c4e382870ada4c941a289d70a9a2d9c2fb90e4868b27541439679024a076c4e789c90e3218f428b811113890a1e36a87190e7a15b404e852f010a))) (q (ReplayFast.packedGroup 6 0x50e41e982c505d61e2201ec319064a0dac3768065008e4b74a47921b11de0f4c9d9803d02fa0112023c36b0dda011c76382fd01f2040c20c805280cb0dac30b80eb008e014c07c8ec680a75924029404785320b146c240418082418430b80f1093a0672020d57304fe067425e83d2807b0f24653402b80361cb4297802b1e8e3fb40bc824d1c9900ae1b5873d0e3204940158301010a1adc50c8bc72c6a267480c81da8057006c396852f096200ac01e83a1076a00fe30b8064807b1cf42938577000228945218a2f0d6e1b7440e9240805714bc39684b100360dac393872b0e7a1bb401585270aee0004512841d148628bc08e86b7176a47a2015c3d3252e0ae430b806509be109c234841b062e07ec020825d058a00ac212829b2b91006e1b58ed70036574c9b0872d0a5e1cf401e8319035a577401f4045858a08c4814403f854201a201ec36b007a25c4ae993610e5a14bc1728f5e80370dac01e89712ba64d84393852f0dda040c15780f5007e0f5447782ed06b20c6406d801b02c2011a00dd5c1003606aa01fc10301ea1c9c21282af06d600f4ae993612dbe16642cd872b0a5e1cf437684b1081a129c1e2803f063259241108b0501e63dec97b81392a9217fc4be96bf017e343c022403fadbe1c9c21284a7055e1bb420683c50082040c39680f506d625c43959019065a0a64198803f008e06fc11b927d050a03b49de8897246601bc1db815080df11041c984c910a6337c550403fa24e17b412b403daba64d84b6f85990b360dac393872b0e5a14bc376803f02060abc21280f500de103413384a7040a406414c81a7010250d46e6803d25ca0bb409c82df046e054414280ed0ab21392040c6ed081a4d8406780b52a920204176838f09be60a4ac495d680df040c07a8425055e574c9b096df06d61bb41ea88ef05da0d6418c80db034e094c220809d00de02d409f801d00320b1425789392d32189204ec0cf00df5b4c023c2c5046d00feae9936106d614bc39e804705c65afc01f8069858a40c2023c36b2ba64d842cd872b0e5a14bc39e86ed00c24ecc02394352c2e14d401f83692cce06f41218369024a08c4738404786d64ecc03080472ba64d84297873d014e55cc970803f00de0b1411883692051011eae996df0b361c9c395872d013a04e40898187003e033c61b81bd2dfa373201fc72d0e4e077c07c836b0a5e01a401f8933048900fe396872706d6077c07c804700d212c42cc859b0a5e00fc76690872102423478d80e507ba346a023d5d32dbe16642cd872d0e4e077c1b5872b0a5e550c0238069015e147c2568204808f550cb6f81df0e5a1cac2cd83a70b321c9c07c852f12ea00fc843908d2d6e3c6c2778a10807f1cb40ef836b0e5614bc02c93b3021200fc126804701f902be1d380f906d6048c0ca85ff008e5b4c09282931cfa0b5a034c5990b3614bc39e87190c2e25d4099806502460b8c21c812480cb07440344047862a0dac0fd86ed2b6a16bc11a823b0b6614d4148806500c6018406a83d3015e011c29881a8808f14ec02381231d22070c0aa403f8a5e1cf4396872b03be04241b581fb035a05f43c8832d2b6a0adc01f803d08e216544d9843101c204840de4109863205f4ada8ca72c2e077207cc36b05fa50e4b0a8359203251bc08440b98232018408b8019013e54f41b29133257a047c37580490706169c983919b0aa6107c244843f06620b641c480b9024a04540ed82a701f20bba1c4c1192d2e186414990e48707047c1b2859d0b4204e4181954286cb152c33442c99cea3e0a0f3c02b1339078e2f5865b0d7a369c0cf883f0aea13da0e7c28f00262ae20d7c0ab172505c62b6892082d727d40498a2e80f319dc03c41499786315c5b68149035d050e2b581238786134cbc4851d294e0f4a059c2e903ce0f02052c1e313150056375967f0e320bf4081928902e21c44949861d0c42564400883a5011a149c0a1971d014a15dc16682c90d761b7443e90ef024611b42338391016605ac27f80148247073c0498721145e156c50540a5828605c438c808d074a4a242e8957f08ce0294235812305910d162f5890c864f189c50c431b86ca07c2137c363068908a6a5d92ea842b129426a41b18c2e4d8a0b3c1671c4a059c0d881770b0e38820d8c167026637720b3c13302ce164c6ef416782ee164c1d28e26826308a41458ede80b30854b5f96df2ba6061c02180cf01ba04c40b3831b05c642441d2854b0a9a01641938c37212606c43f3935702b259246ac826e836306c49f98ed0836352cc4198b4125762d8207bcc8d0026326202cc059036230dc07b8689282d0c9e171831b02ce04c4b6f95d300860854b5f83a5064e0e0c24d4327a1260024193838386ba0dcc0ac88b6864f157c14242e38636059cb6f95d300860854756832705c50c6e0b380491266061c067831b1dee39040bd857a8637012418d836f82f205dc71b431b863605d41b783a51d190dbe024822a8637012479a83a51e6d059e2c385930262061c06796df2ba6010c0b3831b126601244a4431b8b0e164c5508685268642a20b3c593030e033cb6f95d3008608540b3831b2bc63c9c0bd8e7686375b4c0248d2a82cf164c09896df2ba6010c10a81672da604c408c859306e2015439f416982d209b20b3c59312664d0c0b34273ad6e0d7a0b3cecd1c26) (q (ReplayFast.packedGroup 6 0x50cc561812311461c7c8c28667156a2a6c2ab93f7155d048e152943315861ae437287bb1076235c17a923b0dba13acbe1412194fa0a3ca198ac30ce2237409f81472bbe2aba08dc03f0a5e045400d811b28fa19449a4812128fa0bf49a486b50d3e1a7434b96750ca2196c95e81fb2e6a54f49fc918711463b743d896630a4e0584091837482c351f4b3a953d0ca20264a7281970ee236f4b5b8b5082471774a9d83270ce2174c1de96b6824310fc090820916610486b4280a903ee4fe208dc0f31c7d0456079852f06621c1408a858f157e00fc538938e822b0cc408d8871022a00fc0908a5f13d1046e38080f30a5e333471f810994d2269c52f855f156903ce08d812301e60cc41ad810902c24e3c2af8b6082c3055452f855f190105560c787b10faa044a084c1db146e063c3d690ef2ca228ba079c1230236081c297801b01e62afc46e861d021204fc204871f11521f6c46e81470226577c512413f860a1b5c24b83be8213042409180f3023650cc081961d180e081c34d8a3c8213046c648871d114622a43ed810902270d341bd40f38a5e046c17e811301e604fc097cb6928662dba089c6b90d7a2da2079c11b05fa006c079812f068e044a097c207053208e435340f3823604bc17e8123040e1bac0ff867101e61a5c34f86cb0dfa125c19682f3028e0fdc1af815516c259442af8499105905563728347054a400ca7a819f11465944640412f8b5606641a38b6881e7046c091961d05fa14bc00d812f06be05542938edd29ae199c20484d301e630aa0aac155027e2d020aac1550dae102438f94d7114a14a49198b5b186231ba0aac7170c4618740aa87a52d6d04be08d81232c3a14bc00d80a30e2e1874372812f02aa10c426e92fb2bd612540a384090e3e228c450886b23562d046e08b6082ab26cc22a81b90bb504be36b812b1366102438f88a30f7620ec36d85dd0bae06cc91d82f7023a2d6a091c11b007e14bc091812f05fa2ccc09fc34720c504be08d812302065874146803f0036048438f88a123562edc90c8976824700fc08d8331271e04862af8bb68237606c0454115807e2cca089d24b237a1c7c2af8b10821328dc149888680f75704291807a81fb01640a084b12a865b7c2a1976f075600748d395c1064103e61ae96c106b60d746b585f905321bac07c924726ae3f1a07cd14b0c2e04bc4378d9281e715742af8e1081e30dd4195853d0c5618d423640e58a5e0022070c01b0e7d036e0a592b90a8102fe2a484892fb9007e093812900ce008400f81bd067902d6b6f95d30bfd02be2a1817e814f02bc297801b014e006c0ed814b166e056419b8035049a3d1c3b9805902de04e4099808902c102be0ed8b6100362d948c388a10f8a02bc59798031ae502be00d8b610a5e029e0ed873f01321aa204bd3ab1945021e173831a8103006c47f407fabc6523c27a405d8dee1be4345868d0c120174188406981da0022032c01b1bd900fe9b9801b8e7a00fc00d88db2c11006e01f807f003614bc39e86ed008a0204043810300ca0f3cb808f79021601a45184087807e1cf4297801b05fa32dc1b1906281030ce404b403f80fe1cf4297801b007e021c02280a7015e040c04040af80362dc2053c2e7012f1adc49b915e810f2f2c53e86b7069e212c44a87b10f7620ec36e86db0a4e17745df8649031e279c59996fd020606cc03293d905ed01a608e8068807f006c01f852f176e27a40ac8edf2d6500fe03f8045007e040c04086b7003619ec03f8045007e040c040863d0a5e019400d8087302a042a043c07f008a00fc08180810d6e14bc3768065079e006c08e80692e6615640a5809703be27744f285a50cf2279c43e866d0da61edc40285c4810301fc29786ed00ca0f3c00d873d175e27ac08e8bb90f3a01a201fc01b0e7a00fc35b86bd166900fe03f8045003614bc39e8081014e15bc01f81d3015e021c5978b272e662cb2057c5f51771029e057808717722e540538b84815f2ca45978b27014f157418483e30151021e1309488810301fc00d852f0e7a077c0228081177217d40e986171782137c31d85eb072608a2040c08110fe46ac3a4948916522cbc1238086810319e41568b31087a279a03fc719010a006c39e86ed00fe2e8c5d086b7106e29cc2bc8081015219d418481f7018611445c4809d813a17ac5ce409d8db621fc8d5824713bd02065d0818b173901fe38c873d11b63de4180406f856207e40d282e903b20f02034c55902b23bbc3968ef480cb06c40e940458a620002020c15306721564144888f0df2182430384e680570ce4144849f2e82223c9f4401b803614bc02285870102040c15780f5008201fc19795d30c564d840154041808a020408180f500364cd42cc859b0b0e1cf4ae996c100ca4d846df96870082610c18e4065aa0e06dc8d396df2ba601bc1e3936103861474222806900ca2bca040c2fd00365bb2015d1d70e765e0c36a81fb005501fe8eb80cf017602d4339807f2f0501be0db95b91ba101a61e3851d00ca11149248c1e80cb046c78c8f1d09da3c5a029c28524fa0edc07640479c5e09e2022c01b0a5e3f02020c01b266a07fc33a96c8807b05dc0bc8e3480570a64818828501da15647b08e6b02ea3c7200dc7270e561cb4297873d003600ac191831906d61bb4020803d2ae6583c970827f02fa) (ReplayFast.packedGroup 6 0x51945df40898072022402d808f2a7a1fc498383830232550c851845b1b25023e01c808d086a023a04cd4af0c590246061800b0a9e02445958b9d2c8a29ca048c4110415023e01c930701125cfc04680392ede00e4387865100b6008c005833b01bd022601c9307011a028c044823d09c102260518039011a1c4c983805b0706012418185852146116c4108fc680e70d5c147405b80720bec2a5920f0b1e02bc039842d00b602245408bcd174a2e1c1a680908113008c01c858f241e0bec2a580af00e6016c216808926525c1c553408980720bec2c7920f0a9602bc039805b152603cc606407380720bec2a58023015e483c2c78073022a1264bbd808f13d101ce011803905f6152c05783a53019016e4f689ff01362872011c03900b60bec2a580af00e602240a7803905f6152c2bc920f0576008c147977d10e5008e01c82fb0a9602bc1b38159074a483c1a6828b03e20024b6080230a41022655c8a33191a03cc5dd405b80e604ac03a857900b637ba03ac0390a96028c94780550b4d016e1b38075007207c41b0805b0a9a03f202dc3670112461c640805b1caa2ad2044c8a5115248cc3ed942716ba2d84b858b3c80eb01d45328349134101d61a6834703b5015601c854b2b220fa4185805480e700e42a180730a9a0262039c0390a8605643289175251204ac375813f06ca01d4091807303ee022406b814d002244fc2fb9697186e088c1b894a8829b00e49448365074a19448ba85790b1a570cb6f805903aa00741d781330c325edc1e392f30a3a09b206bc22f01ae058c0f8407380724a241b2865122ea15e42a1820700ea0dcc0a6810700e64d120a6c3731db504fe01c8543013104ae0958585007204f60468ff08257023401c80990a8604ac1b38a3282570234095812f80720bec1c180a3251e1abc27a412b8072023404c857905f603f607e8ff0813300e417d8e9b0af2048c04c8075060e2ffc1048b3c80eb01d451940998072466c1b0809914f5048e2bc80f70b062d82090ce2b20e5046e09e864a822b073450c410985f60cec02c81412edd037e4e5899d142a078c50c40b38526425203ac075139d02460488641051608640b781ed0ee65c5c5dd40a785320b14072409b838a28ca047c9df13da278c1aa89da8113491c6ba8eac80eb15e4a3289e280e70e942b38251215d019602d810718aa2fec08480911da23b4c6ea405b94d227545a082ff16c100fe6ba8e9c8073006c01f805b007225ea02fc5e5029900e602d803f010a14bc00d805f00ca00e45538ba528fa013c5ab4039807e017c032805b0a5e006c03980892cea023c01c8bb1007e006c02d852f085a05645dd855900e900e602d852f25a60564024803905fa0912047c01b007e017c02d806500e6022402780a681132a040278a6c80e700fc032805b003601ca03acf470b0e0b22039c58f098101961458207007e017c02d801b01e62f0c2f5842d02b20194b6f95d32d8218047ab40659e763d2c61b908880b700fc042801b00b60d741ad806518c22d5c553964500e5019601f805f00b60d6c1ae8331003601945648b7502aa3262032c0650146016c380852f0036023c2a9826d036205a2032c6eb007e016c380870506ba0d6c051806500ea0a2c19884d71d9e080c044837d28425cea047c6eb007e016c380870506ba0d6c0518065003601d4145852f011e02cc06f809b1fd9037e765914b0bf23e52059c93300a9023e02d87010e0a028c032801b0a5e138496985731fda166c02a96bb040101d6297801b157229b435e80df051e046c26b8a9d0aba01d41c992fb09be04ac2b982670ac24b247d540758bd608a2032c0a3007e017c02d835b06ba14bc00d806519322b245ba8c0d296e327c646814b1ade154c20496ff011d019601f805f00b60d6c1ae852f003601941458e530b7a024408a8df080cb00fc02d835b00360d74198828f0bd629b41bd84cb0fa9016e297806500b6040c03a85130bd60abc434819705d202ccb3f8fee80eb006c01f808500be14bc032807500b6163c10f834d02425c7c6024121851617ac1bc88870fa9016e01f808500ca1a3c01f805f010a019403a852f0dd6028c3658d7d02421a948e8855505fa15842fc96972062016c7f741219afa1b2caf59747061608748a38fa880cb14bc01f805f003601946be9501159230341a6809102422dd4b718bbd0322501cba38e0a824300fc02f801b0a5e01946be8ac92a023034048834d043e385a08dc6b9159241ec52e865f06890456b608e02805b15942af802c80eb103ca80807481e70cdc14582d4807f14bc01f947d05fa03cc08a93490d3a59d408d86e50036048451b8a19145e25dc2d5849903f61e94474824b115a149c29481b30bba0a4cb5b8a25077a1762090c52f007e51f417e80f3022a1a4a079c52f022a00fc9a4869d2cea51f408d89d516a604bcbc88b5b02022d845559096807f046c297811501e60a3c01f8a7d024229e452c91bd1146048c5348103157e2374b0e861d110e5cc409f850a824703cc08d852f022a00fc0908a59237a228c41d88a50ffa29e414786b91dba5fb42ee97310f761b9446b9411247613ac0d98aaf236a176454d83b10eaa2ad2090c28f0b561b94a198ac3024229a415281230bba5fb4456887d21de1edc38f918505ea48ec33384f303662a6c8da8aae8247)))) (q (q (ReplayFast.packedGroup 6 0x7841064033801e004c01c800b000e00ccb9f803f0b4215bc027405b801615e4500835f13be28440a9849f07fa0a9c2a3404faede013650c8093018500fe003857d09fa00e4b9f82fb001600fc21082fd1aca17dc1499074807f00e417d867f0afa002c003803f2cf215dc092937502d611744fd80c7146d00fe851961e8067003c01c82fb0016001c2d385a30a4e00862a9856d0ade0056000816b143227ec6b28abb244d003e01c928f001e0fb42d3400f80724c1c767928f0c9e004c005800705f6003c00a8021004713f414980fa804315b409340158072364c01c93070d2e193c00386eb002a58f413485e8802b00e49838697251e193c00384fd0e665f0433a82550a49003e2488697001e1ccc2d086290cea04dc9c595830571003e17e857d0ada0514094857d0ada154c24784730042003c1d5938b25fe0fdcb5b8293140228441618a16802700e417d838300920cd4009919b251e39ec08b80192b963912009c00700720bec1c1856f066a047c00a803905f60e0c19a8049022e0064ae58d928017001c01c800b0026008c17d92890a96121c16340238026002c0038b610072013c5db85430c360dac96b4013802600e401992890016008c2bc85f32d9e3a0a019c0130016001c01c861b2cf20564000804d05f60e94046815f09fa00fa011c0390a960b4c74d40138016001c01c85430c362b4c8f391b1000215bc34b80132dca098ca4f930700ea015400ac11b0605004e00380390016150c30d848702e5002e00380390016004c2a583a5002a150c1af91e7090e0a641b2800900ca3b9a00ac013074a002c01c980a802700e4c02803905f6004c00585431fe20164b6090e32d2e161405040138072004c00a802305f60cec02a8ff080470054009800b0072152c1af80c31742597490a8023106a2a8c905928926b62d4a00ac013002a12c4005803900664a240bf814b00720e949dd40338026005401983a5001600e45a0814b1ade29a42a193ba80670e9400582bb020e0d940a58ce309321b9c9ef886b105d0056005803905f60c1c5a0814b24d24caa009c0390a9a052cc078039251e153419d920f01f9002e00380390aa6002c983919b0a9a1a5c39b93572f71002e003855309fa00e4019801505f64a24046800b02b2004c954800102be00feb6080b5001204c44714013800e00cc2a980150016056401c82fb011a4a2427e8299001204c4471855d016a1084527400b8072005494480330016154c00980070ab2515c55e81eb2df22eb200ac0330016154c00380390706056400a82f10296041c01f9142802b154c019800702b200e41c1800b09fa052c7508107002a2d9c7c2404d86c202b40f840338aa6004c01c80070a86479c24383830066023414c800b09fa016c03993b7009a154c00980070072150c24382f123ce126427e86e7029615642ae928b01da20bc1a987cc80e700e42a182990bee00240778065820e08e202dc0070072154c8f382ca809b00e40044033853200e418381511f365b7c1d781088017154c009835f0072002c2a582fb1d35002e005800700720c32011c00700720d0432b90f726f200ca005c5530015005605a8f4c8017001c0ac84fd007217dc00580138a9604ba005cc5102963e12003c05b0046001c0058013213a076c01c919b260e193ca32843f06ba0b3426b90c70556266a009c00b0a9a0224003805b007209f419d80728017004c02d8065001601340448007004600e404781f103b619fc0418014811f016c17e4015802a3b42026c089009a016c01c83652a860cd2041cd79057a0b04b52900b10fe1dc4ba786dc80cb004c005800700b6008c01c81f1069a0d24032831325762982032c0070046004c95d806480270224003805b004609f4041400b8112001c02d80230016004c041c0c3050201ce0ed816513bd004e01180132576001a009c00b000e016c009806580b6001c011806526262c9a032c00718aa008a009c1db02ca276a005c33100b6022433f80230dce0d741af84990016004c0ed899913ee067c2d594e68027002c011808906be0d74003805b007203e40048c550305002e044835f06ba001c02d803900160c1c1b280f90012019414583d880170d74003807300b602240ed802306be0fec1ae8331000e19141cd800b106220bc3a692330fe620341f788a72206464420a93170106461c45583df0be20324863922c80170224011835f000e157c88e400780b6008c01c80070016152c74d400b80260bbc5b683490291001e011805b01120bbc009814b0072150c0e78b6d0016041c07b974b0a9a001c14583808113013402d8074809b016c0118039011a0224365808f06be01340098b6d2e9a0bba026c05b01121b2c047809103b6008c1af84990d6a023437380391b6e5d2c84880152cfe0d74a03900f057e1d6c026887d0aa65fbc87c409180460224365808f213a0d7a047c089011a008c01c808f300a10fa047c0390046016c0468089011e194438a83310d96024404c833b02ca076a04cc0390046016c0468089011e194438a83310d96024435a820f03b60a9c24c86948123004c0058bc316da5b9c177408f80b600e4011808d01121b2c30a973f0122023c85c409188e602440038099170651945a0408f88e602441cd809b01ee023c5b4409b851e0a2c00491f72121026604c8006811f) (q (ReplayFast.packedGroup 6 0x23e00d8071806607f2007c01b008e1cbc03884f5001e1b549b8836b026a0b3a007c0470daa006c397807109ea0004293800f0276027c472806480e3011c1b5808f06321cbc00d81f11dae002403880cd06a20b12047c0470daa25d4397801b001e047477b8f3702f238dc06791451e41011e093801b0d4a023c1c380ff2d5e011a07fd5e11f8d011e0ff86750da6011c8c0408f803641c400d86a5024e048c36a94392a22023c1d2914500363fc2047d1450181017e7e38975113d003e36a81210036003c1b592a7074a1b4c02f93352f0d017e5568aaf0bca41c4a1b90b0801f023c36a86d30036003c02f8c2118ea02ac0da812a80bf388c0c58c6c801f1b54369801b02521cbc00780c7160e2c2435b80010c7a017c15684f504f621fc0d6874906621be2047c6d5001e03fc0f5808f023e031a047c6d50da604b40478e23010d04b636a86d3001e03fc0f583bb14461b547118a24825716fc80f84071cdd04a600d81210daa1a9409381230252294c98a8a948253006c2e74127803632ba091c10725820cba090c2070daa046c007411f8776049208dc36b002a04669538015022f0e94856400f802a003a06bc0990696076c19880d705f2029451d8a4513060f02061c09914760c14b448887207101760618b8700ba2e0c2fe8b80803b00740a14095836a199404a40c3818601745c1801b0d6e49145bc8b7f0b9a276a061c0c31706000400d805d0d6e07ac36989e70b4a11ec5bc84210ade25d49ed88b081872e0c5bf86d500ba18f400d84ab0ada49140198b7909ea0c7c02280c2822b03a402681f0807700ec5194069802a168201dc03b00d1018e2cc9549045a13340319491212104267c18f3702ea3a32066c0cd0739041e0ff933681df03bc1a580ae82030aa403940fda6725304637405380a6054207dcd551f6d025e04580b8800f001c04b4053800e014a07cc007046103de003826e81e7001c19f40ef800e32da074c00708250386003896c8053001c01440df800e29aa06ec0070c09036600384f881af001ca2640cd800e49f2064c0071625031e0038b0a818b001c51840b9800e26a2059c007144d02be00389ea815b001c51f40a3800e283204fc0071485026e0038c628133001c5234091800e2bea047c00718ed02260038c7c810f001c63c4083800e30e2040c007164101ee0038ca280eb001c5654073800e2f2a034c007191d01960038c8a80c3001c64e405d800e2e1202dc007156d01560038ac6809f001c51c404d800e0d8a01fc2b7002d00e600382e6806700cc00d856d264a4a4436a96df00725d5c03092d926a100e6b6f95452ead00ce019801b0b1a14c487b862b2cf20db419880392c760c8c582978680730cc419682af2f0d00ce00d858d252259e44b8856d03de00cc18c8f8121c605e47454033803659e41b64031803653ba016c00706d1009e00380e10005001694b89710b4d000e003856b019a00147f885850b0200b400187c30c2e324a001c02d1fe25784001964902b23cd486e8e8b21aa04b406280272d464242013c4e919263894b1d89330272009c25883052d7e243c00481c703960704812402da6ae42b2002c007000a0334011c24d0455001600380cd1fe215b4003813305c60014bbc40218e3200b200ec101236a0f0c2b580e88033006c0094015800e0382009c007010d003e14c8068801b079c4cc400b911e0172003c007001a0e9427e854b0a9a002c01c800f2cf20d4c0538125009a05ac9448543093204440098a3d13d216b419940138126130a007c007001a0e9427e854b0a9a002c00796df0022149c0008a1913f628bc51b82930d05003e0038039001a0e9427e854b001617dc149800f2512121c1d281590216004c2c6866280270e9400883d10809003e17e9094801b002c003803905f6003c009864f260e466c9478697248a00542b685851aea5b7cae9800d00f6089c300838b0165005600780070072002c17d84fd1aea0a4c13a4013800e003c00a858109fa00e4009971d0b2e0bec005801906a637ec17e80012b6a04844fd40198072002c003800f002a160427e82930bee112c009971d0282165c17d816b2dbe1704b5f81870a76033cb3c808121ee05c409293570c3a18ac14a8543048210fc0c6815308ad0056007803905f6004caa18d752dbe0ebc139800f000e5b7c01c82fb0016004caa180150ade0ebc0274015801e001cb6f803905f616741ed80dd0d2e49142494013801e00e417d8054801f001c01c86eb001e008c00980a322ea075c30e82da8027008c01c80130b4200fc2d14013801e008c01c82fb0016001c37585530ada15bc009861d0ca20b6c29380148027002c01180070ade003c026856d0042004cada80390dd600c429a809f0e6219b400e801912a217dc14983ad2d8639f2018c0d92afe169a011c00f0072002c00382fb02224c1c8cd928f0cfe1a5c19880b9248a008c2a9856d00b615b408880310b4e00045178a3703762892018c57d08525dba011c0070072002c011400f8072001c00780210c9e4c1c8cd928f0d2e469c9ab938b0c521cd2010c03905f6002c00380310066149c01f80210b4500ce01c82fb006254f400580070b4208342b7973f009d00c601c82fb000e028cac886cb1d36122c1068319214600c4181949e801f00e4009800f0066028c36584e109be) (ReplayFast.packedGroup 6 0x19402e8019000e5d94032805d003212c4003823300722eda032c05d0056102400c93c70056001c36080fc80bb01cc0158c6700ba0094039800721fe2eda02ec073145e001c039803d023a006c02e800f023600ac1128b11185603345b080650cda4c9400f8013074a0d647914073800e00acba28073003601ec5d6811b00ba2c240c08c2080f7052c2ac843b0bc501ce039801b005612c40038025144a0444007805d0ab21094505936f070a406400940738056001c0398a250ab20b42039c03d02964cac3b9877d239a226c662402b805601cc00cc4b10032001a015c0072eb212c40158a2e80e7006c2b6803309ea59e4003803d03de01cc0038005059a0d648804073800e006c2b6803309ea149c3608af51c39019601e829c80ab00f4003c01500ca01ec00380930e3e22a43ed809300e6027c013811306f60dfc7fa8055066209ec0d6406580ca01cc9489679010602040c0809e81270194049855d0105024e03280930abe01ea049c07300364a42043c3a51fe101ce043807300f5023e058848d2c2d021e03280870aca027c0a593cc80e7021c08e808f006a01cc080828700c9023e041808700ca158c02f811d093e0ff4047836b0102027c055814b0309023e24f811d00e60404138408987ca03ec0178085810a35dc1f28331308614bc76440859aee0cc41f29843090501b628a817c806b006c02e40338066017a005c0350015014e01e81f08073224430188a10e520a0a015c6e30b6215e2001c0030072026435b8359002620dc5224003800600ac37182dc8057000c1ac802b002501160a5803a8057000c35b88370031000e198809b0d760dec3ea883b2e261b740448527000613d401d95d326c2052c83893571ec5006663086e31489004e03680190026024a00cc0190026006c036803d004a267400792451336245431e89a6802700ac036814b00321bb401e80450036017c0f88013063200b49e7800f02363e0408196df0066136c92280b7074a163441e8c4306ee0f5a022c06d029600f4a0a88f5111e1f4c8e6837d0a82006c02f81f100264f3c08d803301d900ae01580450b6215e44858ab4808b00ec01e814b00562a9c0cd8a93010a505447a888f109a47344c993df153a154c08293c109362b24562867703924ab2015c019007a00ac3e98749277900ae01e802b1072157c3a8402b91aa26aa00cc0710032046c0154031845625c412d402b8056006c01e829900a60022015c01b0a9200ac94884030ade00c49228489011e14dcc14869700c60e32015c045003601b454d86b700e22abc0158a7d023629640c082cc80e3017c00d856d0a620272022c05f003601140388094813b00cc27a40958c7a103c03684b1007a1adc04a8a9501b6003204ac40f00da12c42e6800c811f15bc12c406f805a07c2036c9a1007a1adc46a87d30e92457c55a405d801e4912027c01509e900f61a8804f069600f40ed8331012a40640478147011a01b402e804b00de00742af9689018628ec1e6922a812b0d441a789a1012726ac2af91c92ca24624006408f86a2013c1a5803d03b60cc480c814700da01742a9806f0abe005406b81ad1fe101be1a8804f007628ac3ff8a2e80bb40640a3806f00ba00ea037d019028e470c037888f26721c7c51d406fa032051c8e68af927be030c50e406d8972017401d8a3b145207cc99c405d8e3e4e5445097ab1455013e1a5803d06a2076c19c82f90662003c08d801b248a02f4b338f7b009e023c00d83a503461ccc58285ed014e3b5c159404f824a3a2c8128ff1049e3b5c004403d86a20092014c949007a056a012c039000a009402780a30036031402e810b0ada59e49928029024901761fe81a1105e1eec15488b2809f00e4002801b0ade00c402e9291015a027c081810b009e01b202ec0f70049013e2ef804e800b0014012805d002a5a2cb3c8691021501b60008421016a03d432a405d8f8e0092002c00500734dcc012c039015e27a435b8025103e457a01cc9e9015e00e44f6806d02160a8c2b589e30abe5d64035806f23c2277c02e852f114a5bfc2328851068501be057855f2eb201ac4ef80bf00b901b64f4803913da02bc35b88d3304500e64f4843f003615bc9488421021603d408e8f370ab2278a012c33913ba009448e80d8804b02540ed82f9066200e403780150d6e18f403681030dda017c047810b0b4a279c3369139264a154c4f1836d121202742548024811f017c3768103042a1b5404782e129220baa036c06d012602a419c805c80db01b405486b72982198406c406d812a076c198801500724a4408580e7023a4914210803100be1a9458280b52dbe04e43ee836d00da0a7a054c09503b60cc407980e1002a4a4405980e7023a3c84a1c91450841025615d80ee800b0db400240618a5e068a02fc01b0232001602f80050036484425581270199017e00d805f001e045c39b405f824e006c255800500be308420e8117215d017e093801b09564844002806107fa017c0548b09034220d43a6920b061d017e093801b09564844002866b0156017c0a98e7925823dc2030c083010e0204030807307fa043494a81a080bf02a44f381af1726114c5d64047941628f451280950249001600d84ab000242b400d8127000a12ac1d2873700be011c0ac4005800a25c400840cd98ce2c446158095190d))) (q (ReplayFast.packedGroup 6 0x541c03e8007005e4b1c01c801a805f009401f40298016578c0149357006100a6012802900565b02014c1ad0035009600595e3055e0094018831916090096157810300161bbc0069507019e5a8403e81ff11de0bb41ff935706b25b1cb6285cb005d0036006813d0b0a00443ee800b011a007664983192159003609e85850022002c01595dc8013001400680250002002404c918711461eec0598035001a009400080090132025c0598565230e229c3c29019028e443a004c00d004a00540298029063200cc1ac82cd00ba007414580090bf209947724033a916076a014c0290066170c0ed4033804a005499a801d1f8d00a60068025000228a400a8028801b00cc02180410abe01ac012802b01160032019c0150066009401580011356010400a803d00a60a2c0f28a41060a000a021c025005600040ae400d801a5d644d04041804a000404c802b012d00a60148052803300641eb8f2d09de431201ad3a503b5004e0098074806700d400f4031a15e39e40bd8f28805b007c01580150035003e0058159028e4f3c857800f0abe016a014c0250116032c0ed835900250076007801280230564005c011009200a40bb8015005a086c7948049005205dc00895d3000a0054005808d005a00c41f2821b1aee033c0c381671d325b7cab080470082010c025801d0bfd00b600a8049005205dc0bc8e3700220054024802902f207a4737400b802a0044ae996df009200a40bc8031005a0dbc4b1859d02da002a016c015006600a2005c01f1aea00ac016800b1cc5010e25c8021008900a600880290266185cb6f95d300860154008802902665afc0278059000a0a2c015805d802602e202cc025002200a430b96df0266574c0218054809f03948284029809e00a40844055842e2a82027c0112d42091400896a10b26424a026d67f2125012600a80112ba64d847b14033802235dc01883e5006601241908046806700440678187028216746bb821b00620f94019851d08b20c840254049849a12e2014c52f0051011e0008024806344ec6c780111a0a05e40bb8cf1043632fa008c0110dde1bb41b88d268023011c0188011096d011e01880470b1612da023c031057205b400f8031057205b401ac02b003500c60188617008d00c61f28031006a00440c48024806b00c402a801e8063012404683b5006a01340158030809b01240468068809300d4015804707a600c60b6804d0a1200b4018832c806b0f94027801f0092016412f832900ba03ec04480350f5605f410980b900c20ed201ac19304ca034401a80f080b301249b883d28093013c00f83e50a3200c402c804880bb00fc00f4059803e1464018805927120c5407d805d04ca05f4005405d81a602ec01a837480b3502412f404f809e015602a810304ee0ed202ac52f059e05b4008404d8d3e09da024c03f0659011e00a82ce807f00ac01640318c5618d408381ff04d6119a015c03100560bf40238553007e01240268d7700723832026c02b007e012417e80470aa63b1c49980151aa100fe015803f03b6011c000804d098a0262026c55f098a031201fc02b05fa1bbc026852f00aa3ebc756803f07ca354202ac02b05fa011c2a9803900fe39bc0bd8f20809b00ac17e8047009a39a40bd8f1b007e3ea2026c02b05fa011c2a986ef07ca00e4b694047802a00ac17e9093074a4242020c23f0a0900e618c86ef07ca01b2015c01506b200ac01c97732d7e04e4477403986b200ac0d683a50b0a0014ae996df0c020282015c35900823fc480c86ef074a05f41f280c1005600e2020cff106b20abc0fd91632032029428a83a500730304a1e861711dd00c600a85ce805f0a5c002401f82b2007a015c0672435007e026802f01d2348c01780e9003e00ac01780e91f6200bc0748fb70e5a0dc2017c0e9005e045402690a501d2009401c8031007f04cc02c4039822a03a401280391a0638ec1f2803f0272164c73f403f81d200e4a528e3a807303a4012817700b204cc09c8e3319de0f946ec403182f205ec776402f809a161c015c0e903e1007e0128d551a9a01241f2802e8037002c037401987624f6c79883d6801f0a2cb608008800f0ad401f4001801e017c003836b000a007c01580010e9a22649d740018002049400782470bc62bcc00d801880570004002801b00a6186c1ac948b15a1007e00080c900020244092800f00361574123814b106a1e1c88780c70033009c01980188003005400f80050492117400280011dae00447f8401f8492003c94880330ada006600c801f059e4b04060401f8a0210948804019806607f2005c0df01f1001e00d9244800b001c00c80050056052c003801900aa007c00580070c862efa00fc02b000e007c00c804100aa038c37c888f239a178c0388bac803f006402e897a8033015402e802b0032001c00f8c610072291444791cd0bc6091c63d8c3b00620eec6064031802a02fa00fc065006a01c400f802b0ab21574610401f8056015400d81f100be4d5c0328071023600d400f85e7008d007e007866d264a007c0fa803080cb00ac00c8a19006a046c60a818115fd010600c805d18c200ac0038ba10036515c62193790081017602e802b0abe001c38f88a10e924ce451b405d8056157c9cb80068073001c92b8c988057001c01e8937000e495c640401980ba00ac25880070856) (q (ReplayFast.packedGroup 3 0x1c06a95dd228a00ac03b801f225a014406e8056800f000c0ac8001074a0074001c001074a3fc40138975004500060078007001a000c008800b0dde00048d3964901d6118c00b807d018200c4b1d81392d7e0c641ba81ad2a925b7c01d80130036018c01083c50b3a389c00c85491d29006e29884a51d75004e04780788007000c007c617000d000e0018011069a001c37780010056004c042855f009a0302001c00300020042001c02d03e200441ac801b005a003c001401b800e043c005935702ae01f4018400f80164d5c01b800e800f00443778007001601fc00d83190422030200dcfc7000f002c8d380250052) (ReplayFast.packedGroup 0 0x2400280150006021c0004003800604e40008187074a50e484840038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38497 : (runProg 6 (evenMask 217) (s38497,get4 s38497 0) p38497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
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
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 63] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h27 h32 h46 h60 h64 h78 h91 h96 h109 h112 h114 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u28 := (R u60 (R u32 (R u27 Z1401 27) 32) 60)
  have u31 := (R u32 (R u27 (R u15 Z1559 15) 27) 32)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have good : Claims4 f s38497 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3690,(R Z7511 u64 64),(R u1 Z8 1)⟩,⟨(R u117 Z1065 117),(R Z4849 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1891 53),(R Z5693 u114 114),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),Z6823,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z214 65),Z3860,(R (R Z7719 u28 28) u46 46),(R u65 Z214 65)⟩,⟨(R u32 Z1187 32),Z5114,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2053,(R (R (R Z5824 u109 109) u114 114) u120 120),Z2053,Z2053⟩,⟨(R Z2880 u64 64),(R Z7021 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z452,Z4250,Z452,Z452⟩,⟨(R (R Z1444 u91 91) u124 124),Z5275,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2219,Z6246,Z2219,Z2219⟩,⟨Z3197,(R Z7195 u16 16),Z3197,Z3197⟩⟩,⟨⟨(R (R (R u15 Z729 15) u16 16) u31 31),(R Z4690 u114 114),(R (R (R u15 Z729 15) u16 16) u31 31),(R (R (R u15 Z729 15) u16 16) u31 31)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z5526 u114 114),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩,⟨(R u112 Z2487 112),(R Z6553 u46 46),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3462,(R (R Z7394 u46 46) u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3725,(R Z7593 u46 46),(R u65 Z32 65)⟩,⟨Z1105,(R (R Z4870 u78 78) u114 114),Z1105,Z1105⟩,⟨Z1957,(R Z5721 u120 120),Z1957,Z1957⟩,⟨(R u117 Z2740 117),(R Z6878 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z277,Z3882,(R (R Z7765 u46 46) u64 64),Z277⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5151 u114 114),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u57 Z2100 57),Z5868,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2936 121),(R Z7067 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4398 u114 114),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1484,(R Z5308 u120 120),Z1484,Z1484⟩,⟨Z2239,(R Z6310 u16 16),Z2239,Z2239⟩,⟨(R (R Z3237 u31 31) u59 59),(R (R Z7247 u28 28) u64 64),(R (R Z3237 u31 31) u59 59),(R (R Z3237 u31 31) u59 59)⟩⟩,⟨⟨Z885,(R (R Z4760 u78 78) u109 109),Z885,Z885⟩,⟨Z1738,(R Z5547 u120 120),Z1738,Z1738⟩,⟨(R u112 Z2503 112),Z6654,(R u112 Z2503 112),(R u112 Z2503 112)⟩,⟨Z3536,(R (R Z7433 u16 16) u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3776,(R (R Z7659 u31 31) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1125,(R Z4897 u78 78),Z1125,Z1125⟩,⟨Z1976,Z5756,Z1976,Z1976⟩,⟨(R u53 Z2757 53),(R Z6931 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4036 u78 78) u120 120),Z7824,(R u4 Z335 4)⟩,⟨Z1305,(R Z5182 u114 114),Z1305,Z1305⟩,⟨Z2164,Z6077,Z2164,Z2164⟩,⟨(R u57 Z2952 57),(R Z7114 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4518,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1508,(R Z5359 u120 120),Z1508,Z1508⟩,⟨(R Z2318 u46 46),(R Z6398 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3317,(R (R Z7298 u16 16) u31 31),Z3317,Z3317⟩⟩,⟨⟨(R Z967 u91 91),(R Z4782 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1803,(R Z5575 u114 114),Z1803,Z1803⟩,⟨Z2623,(R Z6709 u64 64),Z2623,Z2623⟩,⟨Z3579,(R (R (R Z7457 u16 16) u31 31) u46 46),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3826,(R Z7692 u28 28),(R u68 Z168 68)⟩,⟨Z1160,Z5076,Z1160,Z1160⟩,⟨Z2021,(R Z5785 u120 120),Z2021,Z2021⟩,⟨(R u53 Z2817 53),(R Z6981 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z384,(R Z4167 u114 114),(R Z7848 u64 64),Z384⟩,⟨Z1330,(R Z5227 u109 109),Z1330,Z1330⟩,⟨Z2185,(R Z6154 u46 46),Z2185,Z2185⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7167 u46 46),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨Z657,(R Z4590 u109 109),Z657,Z657⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5393 u109 109) u120 120),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2418,Z6486,Z2418,Z2418⟩,⟨Z3373,(R Z7350 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4817 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1838 4),(R Z5664 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u60 Z2668 60),(R Z6764 u16 16),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3635,(R Z7476 u16 16),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3707,(R Z7520 u28 28),(R u1 Z14 1)⟩,⟨Z1077,(R Z4854 u78 78),Z1077,Z1077⟩,⟨(R u117 Z1909 117),Z5701,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2725 53),(R Z6828 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z228,Z3864,(R Z7724 u28 28),Z228⟩,⟨Z1192,(R Z5130 u109 109),Z1192,Z1192⟩,⟨(R u112 Z2058 112),(R Z5830 u109 109),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2916 57),(R Z7031 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z461,Z4278,Z461,Z461⟩,⟨Z1464,(R Z5281 u120 120),Z1464,Z1464⟩,⟨Z2224,Z6270,Z2224,Z2224⟩,⟨Z3201,(R Z7199 u16 16),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z814 1),(R Z4714 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5532,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 Z2491 112),(R Z6565 u64 64),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3488,(R Z7401 u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3732,(R Z7633 u28 28),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1113,(R Z4875 u78 78),Z1113,Z1113⟩,⟨Z1963,(R Z5727 u109 109),Z1963,Z1963⟩,⟨(R u117 Z2744 117),(R Z6883 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z290 15),Z3886,(R (R Z7791 u31 31) u46 46),(R u15 Z290 15)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5157 u109 109),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u121 Z2119 121),(R Z5985 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2940 121),(R (R Z7073 u16 16) u31 31),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4470,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1496,Z5329,Z1496,Z1496⟩,⟨(R u60 Z2245 60),(R Z6318 u16 16),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3245,(R (R Z7264 u31 31) u64 64),Z3245,Z3245⟩⟩,⟨⟨Z911,(R Z4766 u78 78),Z911,Z911⟩,⟨(R Z1761 u114 114),(R Z5553 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2507,(R Z6670 u64 64),Z2507,Z2507⟩,⟨Z3543,(R (R (R Z7440 u16 16) u28 28) u46 46),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3783,(R Z7674 u46 46),(R u4 Z147 4)⟩,⟨Z1129,Z5057,Z1129,Z1129⟩,⟨Z1986,(R (R Z5762 u109 109) u114 114),Z1986,Z1986⟩,⟨(R u53 Z2761 53),(R (R Z6937 u16 16) u31 31),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4047 u78 78),(R (R Z7829 u46 46) u64 64),(R u4 Z347 4)⟩,⟨Z1313,(R Z5189 u120 120),Z1313,Z1313⟩,⟨Z2171,Z6094,Z2171,Z2171⟩,⟨(R u57 Z2956 57),(R Z7120 u28 28),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z602 15),(R Z4538 u120 120),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u32 Z1512 32),(R Z5369 u120 120),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u112 Z2385 112),Z6430,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3331,(R Z7304 u16 16),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z973 4),(R Z4788 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1815,Z5580,Z1815,Z1815⟩,⟨Z2645,Z6725,Z2645,Z2645⟩,⟨Z3594,(R Z7462 u16 16),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3830,(R (R Z7696 u28 28) u64 64),(R u68 Z172 68)⟩,⟨Z1169,(R Z5084 u120 120),Z1169,Z1169⟩,⟨Z2025,(R Z5794 u109 109),Z2025,Z2025⟩,⟨(R u53 Z2821 53),(R (R Z6988 u28 28) u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4190,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1336,Z5233,Z1336,Z1336⟩,⟨Z2189,(R Z6166 u64 64),Z2189,Z2189⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7172 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z673 u16 16),Z4613,(R Z673 u16 16),(R Z673 u16 16)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5404 u114 114) u120 120),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2422 u48 48),(R Z6493 u28 28),(R Z2422 u48 48),(R Z2422 u48 48)⟩,⟨Z3382,(R Z7361 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z1023,(R (R Z4822 u78 78) u120 120),Z1023,Z1023⟩,⟨(R u68 Z1854 68),Z5670,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u60 Z2675 60),(R Z6783 u16 16),(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3644,(R Z7481 u16 16),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R Z7565 u64 64),(R u65 Z22 65)⟩,⟨Z1088,(R Z4859 u78 78),Z1088,Z1088⟩,⟨Z1928,Z5708,Z1928,Z1928⟩,⟨(R u53 Z2729 53),(R Z6833 u28 28),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z248,Z3874,(R (R (R Z7729 u28 28) u46 46) u64 64),Z248⟩,⟨Z1205,Z5136,Z1205,Z1205⟩,⟨(R u112 Z2071 112),(R (R Z5853 u114 114) u120 120),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2927 57),(R Z7038 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z482,(R Z4298 u120 120),Z482,Z482⟩,⟨Z1472,(R (R Z5288 u109 109) u120 120),Z1472,Z1472⟩,⟨Z2230,(R Z6290 u64 64),Z2230,Z2230⟩,⟨Z3206,Z7235,Z3206,Z3206⟩⟩,⟨⟨(R u65 Z845 65),Z4731,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z5537,Z1706,Z1706⟩,⟨(R u112 Z2495 112),(R Z6614 u46 46),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3498,(R (R Z7423 u16 16) u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3738,(R (R Z7639 u28 28) u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1117,(R (R Z4881 u78 78) u109 109),Z1117,Z1117⟩,⟨Z1968,(R (R Z5739 u114 114) u120 120),Z1968,Z1968⟩,⟨(R u117 Z2749 117),(R Z6902 u16 16),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z317,(R Z3994 u78 78),(R (R Z7796 u31 31) u64 64),Z317⟩,⟨(R u121 Z1270 121),Z5164,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2136,(R Z6014 u46 46),Z2136,Z2136⟩,⟨(R u121 Z2944 121),(R Z7079 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4494,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1500,(R Z5334 u114 114),Z1500,Z1500⟩,⟨(R u112 Z2269 112),(R (R Z6334 u16 16) u46 46),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3257,(R Z7286 u64 64),Z3257,Z3257⟩⟩,⟨⟨(R Z916 u114 114),(R Z4772 u78 78),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1765,Z5558,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6689 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3566,(R (R Z7444 u16 16) u31 31),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3789,(R Z7682 u46 46),(R u68 Z160 68)⟩,⟨Z1141,Z5063,Z1141,Z1141⟩,⟨Z2001,(R Z5774 u114 114),Z2001,Z2001⟩,⟨(R u117 Z2788 117),(R Z6944 u16 16),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4123,(R Z7836 u64 64),(R u68 Z366 68)⟩,⟨Z1317,(R Z5200 u109 109),Z1317,Z1317⟩,⟨Z2177,Z6118,Z2177,Z2177⟩,⟨(R (R Z2998 u114 114) u124 124),(R (R Z7127 u28 28) u64 64),(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4558 u109 109),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u32 Z1516 32),(R Z5376 u114 114),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R Z2399 u78 78) u109 109),(R Z6449 u28 28),(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3341,Z7333,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4793 u78 78) u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1825 4),Z5653,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2659,(R Z6737 u28 28),Z2659,Z2659⟩,⟨Z3614,(R Z7466 u16 16),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3835,(R (R (R Z7704 u28 28) u31 31) u64 64),(R u1 Z180 1)⟩,⟨Z1177,Z5104,Z1177,Z1177⟩,⟨Z2029,(R Z5805 u114 114),Z2029,Z2029⟩,⟨(R u117 Z2845 117),(R Z6997 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4214,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1340,(R Z5254 u120 120),Z1340,Z1340⟩,⟨Z2198,(R Z6200 u31 31),Z2198,Z2198⟩,⟨Z3158,Z7183,Z3158,Z3158⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4633 u109 109) u120 120),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z5410,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2444,(R (R Z6518 u28 28) u46 46),Z2444,Z2444⟩,⟨Z3420,(R (R Z7369 u31 31) u64 64),Z3420,Z3420⟩⟩,⟨⟨(R u53 Z1038 53),(R Z4839 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1862 68),Z5675,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u60 Z2681 60),(R (R Z6789 u16 16) u46 46),(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3674,(R (R (R Z7485 u16 16) u46 46) u64 64),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R (R Z7579 u28 28) u31 31),(R u65 Z28 65)⟩,⟨Z1100,(R (R Z4864 u78 78) u120 120),Z1100,Z1100⟩,⟨(R Z1949 u46 46),Z5716,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2735 53),Z6845,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z264,Z3878,Z7754,Z264⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5142 u114 114),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u57 Z2089 57),(R (R Z5859 u114 114) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2931 121),(R Z7052 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z492 u78 78),Z4310,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1476,(R (R Z5299 u114 114) u120 120),Z1476,Z1476⟩,⟨Z2235,(R Z6302 u16 16),Z2235,Z2235⟩,⟨Z3211,(R Z7243 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z873,(R Z4756 u78 78),Z873,Z873⟩,⟨Z1726,Z5542,Z1726,Z1726⟩,⟨(R u112 Z2499 112),(R Z6638 u46 46),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3530,(R Z7428 u16 16),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3754,(R Z7648 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1121,(R (R Z4892 u78 78) u114 114),Z1121,Z1121⟩,⟨Z1972,(R Z5748 u120 120),Z1972,Z1972⟩,⟨Z2753,(R Z6917 u16 16),Z2753,Z2753⟩⟩,⟨⟨Z330,(R (R Z4026 u78 78) u114 114),(R (R Z7814 u46 46) u64 64),Z330⟩,⟨(R Z1282 u91 91),(R Z5171 u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2151,(R Z6042 u16 16),Z2151,Z2151⟩,⟨(R u60 (R u57 Z2948 57) 60),Z7085,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u68 Z583 68),Z4506,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1504 32),Z5353,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 Z2281 112),Z6350,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3261,(R Z7292 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z950,(R (R Z4776 u78 78) u109 109),Z950,Z950⟩,⟨Z1789,(R Z5564 u109 109),Z1789,Z1789⟩,⟨Z2581,(R (R Z6698 u46 46) u64 64),Z2581,Z2581⟩,⟨Z3574,(R Z7451 u16 16),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3803,(R Z7687 u64 64),(R u68 Z164 68)⟩,⟨(R Z1154 u31 31),(R Z5069 u120 120),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2010,(R Z5779 u120 120),Z2010,Z2010⟩,⟨(R u53 Z2807 53),Z6965,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4135,(R Z7842 u64 64),(R u68 Z373 68)⟩,⟨Z1325,Z5223,Z1325,Z1325⟩,⟨Z2181,Z6130,Z2181,Z2181⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z7136 u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4582,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1531,(R Z5382 u109 109),Z1531,Z1531⟩,⟨(R u15 Z2414 15),Z6470,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3355,(R Z7342 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4798 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),(R Z5659 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2663,Z6754,Z2663,Z2663⟩,⟨Z3618,(R Z7472 u16 16),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3841,(R Z7712 u28 28),(R u65 Z207 65)⟩,⟨Z1181,(R Z5109 u114 114),Z1181,Z1181⟩,⟨Z2040,(R Z5812 u120 120),Z2040,Z2040⟩,⟨Z2865,(R (R Z7008 u31 31) u64 64),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z431 65),(R Z4238 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),(R Z5264 u120 120),(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩,⟨(R Z2212 u59 59),(R Z6218 u46 46),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7190 u16 16),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4646 u109 109),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z5521,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64)⟩,⟨(R u112 Z2483 112),(R (R Z6529 u28 28) u64 64),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3455,(R Z7388 u46 46),Z3455,Z3455⟩⟩,⟨⟨(R u117 Z1056 117),(R Z4844 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1874 53),(R (R Z5681 u109 109) u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),Z6796,(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,⟨Z3682,(R Z7501 u28 28),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3691,(R Z7512 u28 28),(R u1 Z9 1)⟩,⟨(R u117 Z1067 117),(R Z4850 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1900 117),(R (R Z5694 u114 114) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2721 53),(R Z6825 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3861,(R Z7720 u28 28),(R u65 Z218 65)⟩,⟨Z1189,Z5127,Z1189,Z1189⟩,⟨(R Z2054 u48 48),(R (R Z5826 u109 109) u114 114),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R Z2881 u64 64),(R Z7023 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z453,Z4258,Z453,Z453⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5276,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2220,Z6256,Z2220,Z2220⟩,⟨Z3198,(R Z7196 u16 16),Z3198,Z3198⟩⟩,⟨⟨(R (R (R u15 Z730 15) u16 16) u31 31),(R Z4692 u114 114),(R (R (R u15 Z730 15) u16 16) u31 31),(R (R (R u15 Z730 15) u16 16) u31 31)⟩,⟨(R u1 Z1663 1),(R Z5528 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2488 112),(R Z6554 u46 46),(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3463,(R Z7396 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3726,(R Z7617 u64 64),(R u65 Z33 65)⟩,⟨Z1107,(R Z4871 u78 78),Z1107,Z1107⟩,⟨Z1959,Z5723,Z1959,Z1959⟩,⟨(R u117 Z2741 117),(R Z6879 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3883,(R Z7767 u64 64),(R Z279 u78 78)⟩,⟨Z1235,(R Z5153 u120 120),Z1235,Z1235⟩,⟨(R u57 Z2102 57),(R Z5871 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2937 121),(R Z7070 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4406 u120 120),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1485,(R Z5309 u120 120),Z1485,Z1485⟩,⟨Z2240,(R Z6312 u16 16),Z2240,Z2240⟩,⟨Z3242,(R Z7253 u46 46),Z3242,Z3242⟩⟩,⟨⟨Z887,(R (R Z4762 u78 78) u114 114),Z887,Z887⟩,⟨Z1743,Z5549,Z1743,Z1743⟩,⟨(R u112 Z2504 112),(R Z6658 u46 46),(R u112 Z2504 112),(R u112 Z2504 112)⟩,⟨Z3538,(R (R Z7434 u16 16) u28 28),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3778,(R Z7663 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1126,(R (R Z4899 u78 78) u120 120),Z1126,Z1126⟩,⟨Z1977,(R Z5757 u120 120),Z1977,Z1977⟩,⟨(R u53 Z2758 53),(R Z6934 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4041 u78 78),Z7825,(R u4 Z340 4)⟩,⟨Z1308,(R Z5183 u120 120),Z1308,Z1308⟩,⟨Z2166,Z6078,Z2166,Z2166⟩,⟨(R u57 Z2953 57),(R Z7117 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4520,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1509,Z5362,Z1509,Z1509⟩,⟨(R Z2319 u46 46),Z6402,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3319,(R Z7301 u16 16),Z3319,Z3319⟩⟩,⟨⟨(R Z968 u91 91),(R Z4783 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1808,(R Z5576 u114 114),Z1808,Z1808⟩,⟨(R Z2634 u59 59),(R Z6710 u64 64),(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3589,(R (R Z7458 u16 16) u31 31),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3827,(R (R Z7693 u28 28) u46 46),(R u68 Z169 68)⟩,⟨Z1161,Z5078,Z1161,Z1161⟩,⟨Z2022,Z5788,Z2022,Z2022⟩,⟨(R u53 Z2818 53),(R Z6982 u28 28),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z387,(R Z4168 u114 114),(R (R Z7850 u46 46) u64 64),Z387⟩,⟨Z1331,(R Z5229 u114 114),Z1331,Z1331⟩,⟨Z2186,Z6157,Z2186,Z2186⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7168 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z658,(R Z4598 u114 114),Z658,Z658⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5395 u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u15 Z2419 15),(R Z6489 u64 64),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3375,(R (R Z7352 u28 28) u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z4818 u78 78) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1848 68),(R Z5666 u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2670,(R Z6775 u46 46),Z2670,Z2670⟩,⟨Z3637,(R Z7477 u16 16),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R (R Z7521 u28 28) u64 64),(R u1 Z18 1)⟩,⟨Z1081,(R (R Z4855 u78 78) u120 120),Z1081,Z1081⟩,⟨(R u117 Z1913 117),(R Z5703 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2726 53),(R Z6829 u28 28),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z237,Z3866,(R (R Z7726 u28 28) u64 64),Z237⟩,⟨(R u32 Z1197 32),(R Z5132 u114 114),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u112 Z2061 112),(R (R Z5833 u109 109) u120 120),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2917 57),(R (R Z7033 u46 46) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z462,(R Z4282 u109 109),Z462,Z462⟩,⟨(R Z1469 u31 31),Z5283,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2225,Z6274,Z2225,Z2225⟩,⟨Z3203,(R Z7200 u16 16),Z3203,Z3203⟩⟩,⟨⟨(R u1 Z817 1),(R Z4718 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z5533,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2492 112),(R Z6566 u64 64),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3489,(R Z7405 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3733,(R (R Z7634 u28 28) u31 31),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1114,(R (R (R Z4877 u78 78) u109 109) u114 114),Z1114,Z1114⟩,⟨Z1964,(R (R Z5728 u109 109) u120 120),Z1964,Z1964⟩,⟨(R u117 Z2745 117),(R Z6886 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z301 15),(R Z3979 u78 78),(R (R Z7792 u31 31) u46 46),(R u15 Z301 15)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5159 u114 114),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u121 Z2123 121),Z6002,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2941 121),(R Z7076 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4478,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1497,Z5330,Z1497,Z1497⟩,⟨(R u60 Z2256 60),(R Z6322 u16 16),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3246,Z7276,Z3246,Z3246⟩⟩,⟨⟨(R Z913 u114 114),(R Z4767 u78 78),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1762 u114 114),Z5554,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6674 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3550,(R (R Z7441 u16 16) u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3784,(R Z7677 u64 64),(R u4 Z152 4)⟩,⟨Z1130,Z5059,Z1130,Z1130⟩,⟨Z1995,(R (R Z5764 u109 109) u120 120),Z1995,Z1995⟩,⟨(R u53 Z2762 53),(R Z6940 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4048 u78 78),(R Z7831 u64 64),(R u4 Z353 4)⟩,⟨(R Z1314 u28 28),Z5192,(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨Z2173,(R Z6098 u64 64),Z2173,Z2173⟩,⟨(R u121 Z2978 121),(R Z7122 u28 28),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u15 Z603 15),Z4546,(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u32 Z1513 32),Z5372,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u112 Z2386 112),(R Z6434 u46 46),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3333,(R Z7305 u16 16),Z3333,Z3333⟩⟩,⟨⟨(R u4 Z976 4),(R Z4789 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1816,(R Z5582 u120 120),Z1816,Z1816⟩,⟨Z2648,(R Z6727 u46 46),Z2648,Z2648⟩,⟨Z3595,(R Z7463 u16 16),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3831,(R (R Z7697 u28 28) u31 31),(R u68 Z173 68)⟩,⟨Z1172,Z5086,Z1172,Z1172⟩,⟨Z2026,(R Z5795 u109 109),Z2026,Z2026⟩,⟨(R u53 Z2822 53),(R Z6989 u28 28),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4198,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1337,Z5234,Z1337,Z1337⟩,⟨Z2193,(R Z6174 u16 16),Z2193,Z2193⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7173 u16 16),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z4615,(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1594,(R Z5406 u114 114),Z1594,Z1594⟩,⟨(R u112 Z2432 112),(R Z6494 u28 28),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3413,(R (R Z7366 u31 31) u46 46),Z3413,Z3413⟩⟩,⟨⟨(R u53 Z1027 53),(R Z4824 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1857 68),Z5671,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u60 Z2677 60),(R (R Z6784 u16 16) u31 31),(R u60 Z2677 60),(R u60 Z2677 60)⟩,⟨Z3645,(R (R Z7482 u16 16) u64 64),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R Z7567 u28 28),(R u65 Z23 65)⟩,⟨Z1090,(R (R Z4860 u78 78) u109 109),Z1090,Z1090⟩,⟨Z1937,(R Z5709 u109 109),Z1937,Z1937⟩,⟨(R u53 Z2731 53),(R (R Z6835 u28 28) u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z249,Z3875,(R (R Z7731 u28 28) u64 64),Z249⟩,⟨Z1209,Z5137,Z1209,Z1209⟩,⟨(R Z2079 u120 120),(R Z5855 u114 114),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2928 57),Z7043,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4299 u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1473 u31 31),(R Z5290 u109 109),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2232,(R Z6294 u16 16),Z2232,Z2232⟩,⟨Z3207,(R Z7237 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u65 Z851 65),(R Z4751 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,(R Z5538 u120 120),Z1712,Z1712⟩,⟨(R u112 Z2496 112),(R Z6626 u64 64),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3524,(R Z7424 u16 16),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3739,(R Z7640 u28 28),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1118,(R (R Z4882 u78 78) u109 109),Z1118,Z1118⟩,⟨Z1969,(R Z5741 u114 114),Z1969,Z1969⟩,⟨(R u117 Z2750 117),Z6907,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z323,(R Z4008 u78 78),Z7810,Z323⟩,⟨(R u121 Z1271 121),(R (R Z5166 u109 109) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2138,Z6018,Z2138,Z2138⟩,⟨(R u121 Z2945 121),(R Z7080 u16 16),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4497 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1501 32),(R Z5336 u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2270,(R Z6338 u16 16),Z2270,Z2270⟩,⟨Z3258,(R Z7287 u46 46),Z3258,Z3258⟩⟩,⟨⟨Z917,(R Z4773 u78 78),Z917,Z917⟩,⟨Z1782,(R (R Z5560 u109 109) u114 114),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6690 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3568,(R Z7447 u16 16),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3791,(R Z7683 u46 46),(R u68 Z161 68)⟩,⟨(R Z1150 u31 31),Z5064,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2003,(R (R Z5775 u114 114) u120 120),Z2003,Z2003⟩,⟨(R u117 Z2789 117),(R (R Z6945 u16 16) u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4126,(R Z7837 u46 46),(R u68 Z367 68)⟩,⟨Z1319,(R Z5204 u120 120),Z1319,Z1319⟩,⟨Z2178,Z6122,Z2178,Z2178⟩,⟨(R u121 Z3036 121),(R Z7133 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4566 u114 114),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1517,(R Z5378 u120 120),Z1517,Z1517⟩,⟨Z2401,(R Z6450 u28 28),Z2401,Z2401⟩,⟨Z3351,(R Z7334 u31 31),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z989 4),(R Z4794 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1827 4),Z5654,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2660,(R Z6744 u46 46),Z2660,Z2660⟩,⟨Z3615,(R (R Z7467 u16 16) u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3837,(R (R Z7708 u28 28) u46 46),(R u1 Z181 1)⟩,⟨Z1178,Z5105,Z1178,Z1178⟩,⟨Z2030,(R Z5806 u114 114),Z2030,Z2030⟩,⟨(R u117 Z2846 117),(R Z7000 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4222 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z5259,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59)⟩,⟨Z2202,Z6206,Z2202,Z2202⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7184 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R (R Z4634 u109 109) u120 120),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5413 u120 120),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R Z2453 u79 79) u109 109),(R (R Z6519 u28 28) u46 46),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3451,(R Z7384 u46 46),Z3451,Z3451⟩⟩,⟨⟨(R u53 Z1039 53),(R Z4840 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1863 68),(R Z5676 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u60 Z2683 60),(R Z6790 u16 16),(R u60 Z2683 60),(R u60 Z2683 60)⟩,⟨Z3675,(R Z7486 u16 16),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3721,(R (R Z7584 u28 28) u46 46),(R u65 Z29 65)⟩,⟨Z1101,(R Z4866 u78 78),Z1101,Z1101⟩,⟨Z1951,(R Z5717 u109 109),Z1951,Z1951⟩,⟨(R u53 Z2736 53),(R Z6847 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z270,Z3879,Z7756,Z270⟩,⟨(R Z1231 u120 120),(R Z5144 u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u57 Z2091 57),(R Z5862 u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2932 121),(R Z7053 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z493,Z4311,Z493,Z493⟩,⟨Z1478,(R Z5301 u114 114),Z1478,Z1478⟩,⟨Z2236,(R (R Z6305 u16 16) u28 28),Z2236,Z2236⟩,⟨(R (R Z3232 u59 59) u64 64),(R (R Z7244 u28 28) u46 46),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨Z877,(R Z4757 u78 78),Z877,Z877⟩,⟨Z1729,(R Z5543 u109 109),Z1729,Z1729⟩,⟨(R u112 Z2500 112),Z6642,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3531,(R (R Z7430 u16 16) u46 46),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3756,Z7649,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1122,(R (R Z4893 u78 78) u114 114),Z1122,Z1122⟩,⟨Z1973,(R Z5749 u120 120),Z1973,Z1973⟩,⟨(R u53 Z2754 53),Z6922,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4028 u78 78) u114 114),(R Z7816 u64 64),(R Z332 u79 79)⟩,⟨Z1288,(R Z5178 u114 114),Z1288,Z1288⟩,⟨(R Z2157 u46 46),Z6050,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z7091 u46 46),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u68 Z586 68),Z4509,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1505,Z5354,Z1505,Z1505⟩,⟨(R Z2292 u124 124),(R Z6358 u28 28),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3263,(R Z7295 u16 16),Z3263,Z3263⟩⟩,⟨⟨Z956,(R (R Z4778 u78 78) u114 114),Z956,Z956⟩,⟨Z1790,(R Z5565 u109 109),Z1790,Z1790⟩,⟨Z2582,(R (R Z6699 u46 46) u64 64),Z2582,Z2582⟩,⟨Z3575,(R (R Z7452 u16 16) u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3806,(R (R Z7688 u28 28) u31 31),(R u68 Z165 68)⟩,⟨(R Z1155 u31 31),Z5071,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2012,Z5781,Z2012,Z2012⟩,⟨(R u53 Z2808 53),(R Z6970 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4150,(R Z7844 u46 46),(R u68 Z377 68)⟩,⟨Z1326,Z5224,Z1326,Z1326⟩,⟨Z2182,Z6142,Z2182,Z2182⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R Z7144 u31 31) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4585,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1533,(R Z5386 u120 120),Z1533,Z1533⟩,⟨Z2415,Z6471,Z2415,Z2415⟩,⟨Z3357,(R Z7343 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4814 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),Z5661,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2665,Z6759,Z2665,Z2665⟩,⟨Z3619,(R (R Z7473 u16 16) u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3854,(R Z7713 u28 28),(R u65 Z208 65)⟩,⟨Z1182,Z5110,Z1182,Z1182⟩,⟨Z2042,(R Z5813 u120 120),Z2042,Z2042⟩,⟨Z2866,(R Z7015 u64 64),Z2866,Z2866⟩⟩,⟨⟨Z436,Z4245,Z436,Z436⟩,⟨(R (R Z1441 u91 91) u96 96),Z5266,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2215 u59 59),Z6222,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R Z3183 u46 46),(R (R Z7191 u16 16) u28 28),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4674 u114 114),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z5522,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64)⟩,⟨(R u112 Z2484 112),(R (R Z6530 u28 28) u64 64),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3456,(R Z7391 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u117 Z1058 117),(R (R Z4845 u78 78) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1879 53),(R (R Z5683 u109 109) u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2715 u114 114) u120 120),Z6803,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,⟨Z3683,Z7502,Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3692,(R Z7514 u28 28),(R u1 Z11 1)⟩,⟨(R u117 Z1069 117),(R (R Z4851 u78 78) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),(R Z5697 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2722 53),Z6826,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3862,(R (R Z7722 u28 28) u64 64),(R u65 Z219 65)⟩,⟨(R u32 Z1190 32),Z5128,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2055 u48 48),(R (R Z5827 u109 109) u114 114),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z2883 u64 64),Z7028,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z456,Z4266,Z456,Z456⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5277 u109 109),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2222,(R Z6260 u31 31),Z2222,Z2222⟩,⟨Z3199,(R Z7197 u16 16),Z3199,Z3199⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),(R Z4694 u120 120),(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨(R u65 Z1689 65),Z5530,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2489 112),Z6558,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3465,(R Z7397 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3727,(R (R Z7629 u46 46) u64 64),(R u65 Z34 65)⟩,⟨Z1108,(R (R Z4872 u78 78) u120 120),Z1108,Z1108⟩,⟨Z1961,Z5724,Z1961,Z1961⟩,⟨(R u117 Z2742 117),(R (R Z6880 u46 46) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3884,(R Z7782 u31 31),(R Z280 u78 78)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5155,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u121 Z2112 121),Z5947,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2938 121),(R (R Z7071 u16 16) u28 28),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4414,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1487,Z5312,Z1487,Z1487⟩,⟨Z2241,(R (R Z6314 u16 16) u31 31),Z2241,Z2241⟩,⟨Z3243,(R Z7256 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z895,(R Z4763 u78 78),Z895,Z895⟩,⟨Z1749,Z5550,Z1749,Z1749⟩,⟨(R u112 Z2505 112),Z6662,(R u112 Z2505 112),(R u112 Z2505 112)⟩,⟨Z3539,(R (R (R Z7435 u16 16) u28 28) u31 31),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3780,(R Z7666 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1127,(R (R Z4900 u78 78) u120 120),Z1127,Z1127⟩,⟨Z1982,Z5759,Z1982,Z1982⟩,⟨(R u53 Z2759 53),(R (R Z6935 u16 16) u28 28),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4042 u78 78),(R Z7826 u64 64),(R u4 Z341 4)⟩,⟨(R Z1310 u28 28),Z5186,(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2167,(R Z6086 u46 46),Z2167,Z2167⟩,⟨(R u57 Z2954 57),(R Z7118 u28 28),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z595,(R Z4522 u109 109),Z595,Z595⟩,⟨Z1510,Z5363,Z1510,Z1510⟩,⟨(R Z2320 u46 46),Z6422,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3325,(R Z7302 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R Z969 u91 91),(R Z4785 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1813,(R Z5577 u120 120),Z1813,Z1813⟩,⟨(R Z2635 u59 59),(R Z6716 u16 16),(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3591,(R (R Z7459 u16 16) u31 31),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3828,(R Z7694 u28 28),(R u68 Z170 68)⟩,⟨Z1163,(R Z5080 u109 109),Z1163,Z1163⟩,⟨Z2023,(R (R Z5790 u109 109) u114 114),Z2023,Z2023⟩,⟨(R u53 Z2819 53),(R Z6985 u28 28),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4174 u120 120),(R (R Z7851 u46 46) u64 64),(R u1 Z389 1)⟩,⟨Z1333,Z5230,Z1333,Z1333⟩,⟨Z2187,Z6158,Z2187,Z2187⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7169 u46 46) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z660,Z4604,Z660,Z660⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5396 u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u15 Z2420 15),(R Z6490 u64 64),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3376,(R Z7353 u31 31),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z4820 u78 78) u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1851 68),Z5667,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u60 Z2671 60),(R Z6781 u16 16),(R u60 Z2671 60),(R u60 Z2671 60)⟩,⟨Z3641,(R (R Z7478 u16 16) u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,Z7528,(R u65 Z20 65)⟩,⟨Z1082,(R Z4857 u78 78),Z1082,Z1082⟩,⟨(R Z1919 u109 109),(R Z5704 u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2727 53),(R (R Z6830 u28 28) u31 31),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z243,Z3868,(R (R Z7727 u28 28) u46 46),Z243⟩,⟨(R u32 Z1200 32),Z5133,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u112 Z2065 112),(R (R Z5834 u109 109) u120 120),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2918 57),(R Z7035 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z464,(R Z4290 u114 114),Z464,Z464⟩,⟨(R Z1470 u31 31),(R (R Z5286 u109 109) u114 114),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2226,(R Z6278 u46 46),Z2226,Z2226⟩,⟨Z3204,(R (R Z7201 u16 16) u64 64),Z3204,Z3204⟩⟩,⟨⟨(R u65 Z840 65),Z4729,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z5534 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 Z2493 112),(R (R Z6588 u31 31) u46 46),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3491,(R Z7411 u16 16),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3735,(R Z7635 u28 28),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1115,(R (R Z4878 u78 78) u109 109),Z1115,Z1115⟩,⟨Z1965,(R Z5730 u109 109),Z1965,Z1965⟩,⟨(R u117 Z2747 117),(R Z6897 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z304,(R Z3982 u78 78),(R (R (R Z7793 u31 31) u46 46) u64 64),Z304⟩,⟨(R u57 (R u27 Z1251 27) 57),Z5160,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u121 Z2125 121),Z6006,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),(R Z7077 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4482 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1498,Z5331,Z1498,Z1498⟩,⟨(R u60 Z2258 60),(R Z6326 u16 16),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3247,(R Z7277 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R Z914 u114 114),(R Z4768 u78 78),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1763 u114 114),(R Z5555 u120 120),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6678,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3563,(R (R Z7442 u16 16) u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3786,(R Z7678 u46 46),(R u4 Z154 4)⟩,⟨Z1132,Z5061,Z1132,Z1132⟩,⟨Z1998,(R Z5766 u109 109),Z1998,Z1998⟩,⟨(R u53 Z2763 53),(R (R Z6942 u16 16) u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4121,(R Z7833 u46 46),(R u68 Z361 68)⟩,⟨Z1315,Z5194,Z1315,Z1315⟩,⟨Z2175,(R Z6100 u64 64),Z2175,Z2175⟩,⟨(R u121 Z2979 121),(R (R Z7124 u28 28) u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z609,Z4550,Z609,Z609⟩,⟨(R u32 Z1514 32),Z5373,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u112 Z2388 112),Z6442,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3337,(R (R Z7306 u16 16) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z980 4),(R Z4790 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1817,(R Z5583 u120 120),Z1817,Z1817⟩,⟨Z2649,(R Z6733 u16 16),Z2649,Z2649⟩,⟨Z3596,(R (R Z7464 u16 16) u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3832,(R (R Z7699 u28 28) u31 31),(R u68 Z174 68)⟩,⟨Z1175,Z5087,Z1175,Z1175⟩,⟨Z2027,(R Z5802 u114 114),Z2027,Z2027⟩,⟨(R u117 Z2843 117),(R Z6990 u28 28),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4206,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1338,Z5248,Z1338,Z1338⟩,⟨Z2194,Z6182,Z2194,Z2194⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7178,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z4618,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5407 u114 114),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u112 Z2433 112),(R (R Z6497 u28 28) u31 31),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3415,(R Z7367 u31 31),Z3415,Z3415⟩⟩,⟨⟨(R u53 Z1032 53),(R Z4825 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1859 68),(R Z5672 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2678,(R Z6787 u16 16),Z2678,Z2678⟩,⟨Z3651,(R (R Z7483 u16 16) u46 46),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,Z7568,(R u65 Z24 65)⟩,⟨Z1093,(R (R Z4862 u78 78) u114 114),Z1093,Z1093⟩,⟨(R Z1945 u46 46),(R Z5713 u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2732 53),(R (R Z6838 u28 28) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z250,Z3876,(R (R Z7732 u28 28) u64 64),Z250⟩,⟨Z1211,Z5139,Z1211,Z1211⟩,⟨Z2083,(R Z5856 u114 114),Z2083,Z2083⟩,⟨(R (R u57 Z2929 57) u59 59),Z7048,(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨(R Z488 u78 78),Z4306,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1474,(R Z5291 u109 109),Z1474,Z1474⟩,⟨Z2233,(R Z6298 u16 16),Z2233,Z2233⟩,⟨Z3208,(R (R Z7239 u28 28) u31 31),Z3208,Z3208⟩⟩,⟨⟨Z859,(R Z4752 u78 78),Z859,Z859⟩,⟨Z1718,Z5540,Z1718,Z1718⟩,⟨(R u112 Z2497 112),Z6630,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3527,(R (R Z7425 u16 16) u31 31),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3741,(R Z7641 u28 28),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1119,(R (R Z4889 u78 78) u114 114),Z1119,Z1119⟩,⟨Z1970,(R Z5743 u120 120),Z1970,Z1970⟩,⟨(R u117 Z2751 117),(R Z6913 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4010 u78 78),(R Z7812 u46 46),(R Z328 u79 79)⟩,⟨(R u121 Z1279 121),(R (R Z5168 u109 109) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2140,Z6022,Z2140,Z2140⟩,⟨Z2946,(R (R Z7081 u16 16) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z580 68),(R Z4498 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1502 32),Z5338,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u112 Z2273 112),(R Z6342 u16 16),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3259,(R (R Z7289 u46 46) u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u27 Z935 27),(R Z4774 u78 78),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1787,(R Z5561 u109 109),Z1787,Z1787⟩,⟨Z2573,(R Z6694 u46 46),Z2573,Z2573⟩,⟨Z3570,(R (R Z7449 u16 16) u46 46),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3792,(R (R Z7684 u46 46) u64 64),(R u68 Z162 68)⟩,⟨(R Z1151 u31 31),(R Z5065 u109 109),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2007,(R Z5777 u114 114),Z2007,Z2007⟩,⟨(R (R Z2805 u114 114) u120 120),Z6953,(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u68 Z371 68),Z4133,(R (R Z7839 u46 46) u64 64),(R u68 Z371 68)⟩,⟨Z1320,Z5206,Z1320,Z1320⟩,⟨Z2179,(R Z6125 u28 28),Z2179,Z2179⟩,⟨(R u121 Z3037 121),Z7134,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4567 u114 114),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1518,Z5380,Z1518,Z1518⟩,⟨Z2412,Z6466,Z2412,Z2412⟩,⟨Z3352,(R Z7339 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4795 u78 78) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1828 4),(R Z5655 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2661,(R Z6747 u64 64),Z2661,Z2661⟩,⟨Z3616,(R Z7468 u16 16),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3839,(R Z7710 u28 28),(R u65 Z202 65)⟩,⟨Z1179,Z5106,Z1179,Z1179⟩,⟨Z2033,(R Z5807 u120 120),Z2033,Z2033⟩,⟨(R u117 Z2847 117),(R Z7001 u31 31),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4230 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R Z5260 u109 109),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59)⟩,⟨Z2207,Z6210,Z2207,Z2207⟩,⟨(R Z3180 u64 64),Z7185,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4635 u109 109) u120 120),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5414 u120 120),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u112 Z2481 112),(R Z6521 u28 28),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3452,Z7385,Z3452,Z3452⟩⟩,⟨⟨Z1044,(R (R Z4841 u78 78) u109 109),Z1044,Z1044⟩,⟨(R u68 Z1864 68),Z5678,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u60 Z2684 60),(R Z6791 u16 16),(R u60 Z2684 60),(R u60 Z2684 60)⟩,⟨Z3677,(R (R Z7487 u16 16) u64 64),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3722,(R Z7586 u28 28),(R u65 Z30 65)⟩,⟨Z1103,(R Z4867 u78 78),Z1103,Z1103⟩,⟨Z1952,(R Z5719 u114 114),Z1952,Z1952⟩,⟨(R u117 Z2737 117),(R (R Z6855 u31 31) u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3880,(R Z7762 u64 64),(R Z275 u78 78)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5147,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u57 Z2093 57),(R Z5864 u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2933 121),(R Z7057 u28 28),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 (R u15 Z512 15) 27),Z4382,(R u27 (R u15 Z512 15) 27),(R u27 (R u15 Z512 15) 27)⟩,⟨Z1479,(R Z5302 u114 114),Z1479,Z1479⟩,⟨Z2237,(R (R Z6306 u16 16) u28 28),Z2237,Z2237⟩,⟨(R (R (R Z3233 u31 31) u59 59) u64 64),(R Z7245 u28 28),(R (R (R Z3233 u31 31) u59 59) u64 64),(R (R (R Z3233 u31 31) u59 59) u64 64)⟩⟩,⟨⟨Z879,(R Z4758 u78 78),Z879,Z879⟩,⟨Z1734,(R Z5545 u114 114),Z1734,Z1734⟩,⟨(R u112 Z2501 112),Z6646,(R u112 Z2501 112),(R u112 Z2501 112)⟩,⟨Z3533,(R Z7431 u16 16),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3763,(R Z7651 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1123,(R (R Z4894 u78 78) u120 120),Z1123,Z1123⟩,⟨Z1974,Z5752,Z1974,Z1974⟩,⟨(R u53 Z2755 53),(R Z6928 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4032 u78 78),(R Z7817 u64 64),(R Z333 u79 79)⟩,⟨Z1294,(R (R Z5179 u114 114) u120 120),Z1294,Z1294⟩,⟨(R Z2159 u46 46),Z6054,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z7107 u28 28),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u68 Z587 68),Z4510,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1506,(R Z5355 u109 109),Z1506,Z1506⟩,⟨Z2310,Z6390,Z2310,Z2310⟩,⟨(R u112 Z3293 112),(R (R Z7296 u16 16) u28 28),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R Z964 u91 91),(R Z4779 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1799,(R Z5572 u114 114),Z1799,Z1799⟩,⟨Z2585,Z6702,Z2585,Z2585⟩,⟨Z3577,(R (R Z7454 u16 16) u31 31),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3809,(R Z7689 u28 28),(R u68 Z166 68)⟩,⟨Z1157,Z5072,Z1157,Z1157⟩,⟨Z2016,Z5782,Z2016,Z2016⟩,⟨(R u53 Z2809 53),Z6976,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4165 u114 114),(R (R Z7845 u46 46) u64 64),(R u68 Z378 68)⟩,⟨Z1328,Z5225,Z1328,Z1328⟩,⟨Z2183,Z6146,Z2183,Z2183⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),Z7150,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4586,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1535,(R (R Z5391 u109 109) u114 114),Z1535,Z1535⟩,⟨(R u15 Z2416 15),(R Z6478 u46 46),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3359,(R (R Z7344 u28 28) u31 31),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z1008 68),(R Z4815 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),Z5662,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2666,(R Z6760 u46 46),Z2666,Z2666⟩,⟨Z3620,(R Z7474 u16 16),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3858,(R (R Z7714 u28 28) u46 46),(R u65 Z212 65)⟩,⟨(R u32 Z1184 32),(R Z5111 u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2051 u48 48),Z5816,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z2869,Z7017,Z2869,Z2869⟩⟩,⟨⟨Z440,Z4246,Z440,Z440⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5269 u109 109),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2216,(R Z6230 u64 64),Z2216,Z2216⟩,⟨Z3195,(R Z7192 u16 16),Z3195,Z3195⟩⟩,⟨⟨(R (R (R u15 Z726 15) u16 16) u31 31),(R (R Z4678 u114 114) u120 120),(R (R (R u15 Z726 15) u16 16) u31 31),(R (R (R u15 Z726 15) u16 16) u31 31)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z5523,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64)⟩,⟨(R u112 Z2485 112),(R (R Z6531 u28 28) u64 64),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3458,(R Z7392 u46 46),Z3458,Z3458⟩⟩,⟨⟨(R u117 Z1062 117),(R Z4847 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1885 53),(R Z5685 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R Z2716 u114 114) u124 124),Z6812,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3684,Z7506,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R (R Z7518 u28 28) u46 46),(R u1 Z12 1)⟩,⟨Z1076,(R (R Z4853 u78 78) u114 114),Z1076,Z1076⟩,⟨(R u117 Z1907 117),(R Z5698 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2724 53),Z6827,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z225,Z3863,(R (R Z7723 u28 28) u46 46),Z225⟩,⟨(R u32 Z1191 32),Z5129,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2056 u48 48),(R (R Z5828 u109 109) u120 120),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z2885 u64 64),(R Z7030 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z459,Z4274,Z459,Z459⟩,⟨Z1447,Z5280,Z1447,Z1447⟩,⟨Z2223,Z6266,Z2223,Z2223⟩,⟨Z3200,(R (R Z7198 u16 16) u46 46),Z3200,Z3200⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4702,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u65 Z1692 65),Z5531,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 Z2490 112),Z6562,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3467,(R (R Z7400 u16 16) u28 28),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3729,(R Z7631 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1110,(R Z4874 u78 78),Z1110,Z1110⟩,⟨Z1962,(R (R Z5726 u109 109) u114 114),Z1962,Z1962⟩,⟨(R u117 Z2743 117),(R Z6882 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z281,Z3885,(R (R Z7786 u31 31) u64 64),Z281⟩,⟨(R u57 Z1242 57),Z5156,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),(R Z5970 u16 16),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2939 121),(R Z7072 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4418,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1495,Z5328,Z1495,Z1495⟩,⟨Z2242,(R (R Z6316 u16 16) u31 31),Z2242,Z2242⟩,⟨Z3244,(R (R Z7261 u31 31) u46 46),Z3244,Z3244⟩⟩,⟨⟨Z901,(R (R Z4764 u78 78) u120 120),Z901,Z901⟩,⟨Z1760,(R Z5551 u109 109),Z1760,Z1760⟩,⟨(R u112 Z2506 112),Z6666,(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3540,(R (R Z7438 u16 16) u28 28),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3782,(R Z7672 u64 64),(R u4 Z145 4)⟩,⟨Z1128,(R Z4903 u78 78),Z1128,Z1128⟩,⟨Z1984,Z5760,Z1984,Z1984⟩,⟨(R u53 Z2760 53),(R Z6936 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4043 u78 78),(R Z7827 u46 46),(R u4 Z346 4)⟩,⟨(R Z1311 u28 28),(R Z5188 u120 120),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2169,Z6090,Z2169,Z2169⟩,⟨(R u57 Z2955 57),(R (R Z7119 u28 28) u31 31),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z599,(R Z4530 u114 114),Z599,Z599⟩,⟨(R u32 Z1511 32),(R Z5365 u109 109),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2321,Z6425,Z2321,Z2321⟩,⟨Z3327,(R (R Z7303 u16 16) u46 46),Z3327,Z3327⟩⟩,⟨⟨Z970,(R Z4787 u78 78),Z970,Z970⟩,⟨Z1814,Z5579,Z1814,Z1814⟩,⟨(R Z2639 u59 59),(R Z6722 u31 31),(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3593,(R (R (R Z7460 u16 16) u31 31) u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3829,(R Z7695 u28 28),(R u68 Z171 68)⟩,⟨Z1164,(R Z5082 u114 114),Z1164,Z1164⟩,⟨Z2024,(R (R Z5792 u109 109) u120 120),Z2024,Z2024⟩,⟨(R u53 Z2820 53),(R Z6986 u28 28),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4182,(R Z7852 u64 64),(R u1 Z392 1)⟩,⟨Z1335,(R Z5231 u120 120),Z1335,Z1335⟩,⟨Z2188,Z6162,Z2188,Z2188⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7171 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z669,(R Z4606 u120 120),Z669,Z669⟩,⟨(R Z1551 u78 78),(R Z5403 u114 114),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u15 Z2421 15),(R Z6492 u64 64),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3380,(R Z7358 u46 46),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z1016 68),(R Z4821 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1853 68),(R Z5668 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2672,(R (R Z6782 u16 16) u28 28),Z2672,Z2672⟩,⟨Z3642,(R Z7480 u16 16),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R (R Z7563 u46 46) u64 64),(R u65 Z21 65)⟩,⟨Z1087,(R Z4858 u78 78),Z1087,Z1087⟩,⟨Z1924,Z5707,Z1924,Z1924⟩,⟨(R u53 Z2728 53),(R Z6831 u28 28),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z244,Z3873,(R (R Z7728 u28 28) u46 46),Z244⟩,⟨(R u32 Z1202 32),(R Z5134 u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u112 Z2067 112),(R Z5837 u109 109),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2926 57),(R Z7036 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z476,(R Z4297 u120 120),Z476,Z476⟩,⟨(R Z1471 u31 31),(R Z5287 u109 109),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2228,Z6282,Z2228,Z2228⟩,⟨Z3205,(R Z7234 u46 46),Z3205,Z3205⟩⟩,⟨⟨(R u65 Z843 65),Z4730,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R Z5536 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 Z2494 112),(R Z6592 u31 31),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3495,(R (R Z7422 u16 16) u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3737,(R Z7637 u28 28),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1116,(R (R (R Z4879 u78 78) u109 109) u120 120),Z1116,Z1116⟩,⟨Z1966,(R Z5731 u109 109),Z1966,Z1966⟩,⟨(R u117 Z2748 117),(R Z6900 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z311,(R Z3984 u78 78),(R (R Z7795 u31 31) u64 64),Z311⟩,⟨(R u121 Z1268 121),(R Z5161 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2131 u109 109),Z6010,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2943 121),(R (R Z7078 u16 16) u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4490 u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1499,(R Z5332 u109 109),Z1499,Z1499⟩,⟨(R Z2264 u48 48),(R Z6330 u16 16),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3256,(R Z7282 u64 64),Z3256,Z3256⟩⟩,⟨⟨(R Z915 u114 114),(R Z4770 u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1764 u114 114),Z5557,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6686 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3564,(R (R (R Z7443 u16 16) u28 28) u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3787,(R Z7681 u64 64),(R u4 Z158 4)⟩,⟨Z1135,Z5062,Z1135,Z1135⟩,⟨Z2000,(R Z5767 u109 109),Z2000,Z2000⟩,⟨(R u117 Z2787 117),(R Z6943 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4122,Z7834,(R u68 Z365 68)⟩,⟨Z1316,Z5198,Z1316,Z1316⟩,⟨Z2176,(R Z6110 u16 16),Z2176,Z2176⟩,⟨(R u121 Z2982 121),(R Z7126 u28 28),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u15 Z612 15),Z4554,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u32 Z1515 32),(R Z5374 u109 109),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2391,(R Z6446 u64 64),Z2391,Z2391⟩,⟨Z3339,Z7330,Z3339,Z3339⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4791 u78 78) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),Z5586,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2658,Z6734,Z2658,Z2658⟩,⟨Z3613,(R Z7465 u16 16),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3833,(R (R (R Z7701 u28 28) u31 31) u46 46),(R u1 Z176 1)⟩,⟨Z1176,Z5103,Z1176,Z1176⟩,⟨Z2028,(R (R Z5803 u114 114) u120 120),Z2028,Z2028⟩,⟨(R u117 Z2844 117),(R (R Z6991 u28 28) u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4210,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1339,Z5249,Z1339,Z1339⟩,⟨Z2196,Z6196,Z2196,Z2196⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7179 u31 31),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R (R Z4626 u109 109) u114 114),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5408 u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u112 Z2435 112),(R (R Z6517 u28 28) u46 46),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3417,(R Z7368 u31 31),Z3417,Z3417⟩⟩,⟨⟨(R u53 Z1036 53),(R Z4838 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1860 68),(R Z5674 u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u60 Z2680 60),(R Z6788 u16 16),(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3671,(R (R Z7484 u16 16) u46 46),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,Z7576,(R u65 Z25 65)⟩,⟨Z1098,(R Z4863 u78 78),Z1098,Z1098⟩,⟨(R Z1948 u46 46),Z5715,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2734 53),(R Z6844 u46 46),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z251,Z3877,(R Z7747 u64 64),Z251⟩,⟨(R Z1229 u96 96),(R Z5140 u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2086 57),(R (R Z5858 u114 114) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2930 121),(R Z7049 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z491 u78 78),Z4309,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1475,(R Z5298 u114 114),Z1475,Z1475⟩,⟨Z2234,(R Z6301 u16 16),Z2234,Z2234⟩,⟨Z3209,(R Z7241 u28 28),Z3209,Z3209⟩⟩,⟨⟨Z864,(R Z4754 u78 78),Z864,Z864⟩,⟨Z1724,Z5541,Z1724,Z1724⟩,⟨(R u112 Z2498 112),Z6634,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3528,(R Z7426 u16 16),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3753,(R (R Z7642 u28 28) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1120,(R (R (R Z4890 u78 78) u114 114) u120 120),Z1120,Z1120⟩,⟨Z1971,Z5746,Z1971,Z1971⟩,⟨(R u117 Z2752 117),(R Z6916 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4014 u78 78),(R Z7813 u46 46),(R Z329 u79 79)⟩,⟨(R u121 Z1280 121),(R Z5170 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2145,(R Z6026 u64 64),Z2145,Z2145⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7084 u28 28),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4499 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1503 32),Z5339,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u112 Z2279 112),(R (R Z6346 u16 16) u64 64),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3260,(R Z7291 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z940,(R Z4775 u78 78),Z940,Z940⟩,⟨Z1788,(R (R Z5562 u109 109) u120 120),Z1788,Z1788⟩,⟨Z2576,(R (R Z6697 u46 46) u64 64),Z2576,Z2576⟩,⟨Z3572,(R Z7450 u16 16),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3801,(R Z7686 u64 64),(R u68 Z163 68)⟩,⟨(R Z1153 u31 31),(R Z5067 u114 114),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2009,(R Z5778 u114 114),Z2009,Z2009⟩,⟨Z2806,(R Z6958 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z372 68),Z4134,(R Z7841 u64 64),(R u68 Z372 68)⟩,⟨Z1322,Z5207,Z1322,Z1322⟩,⟨Z2180,(R Z6126 u28 28),Z2180,Z2180⟩,⟨(R u121 Z3039 121),Z7135,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4574 u120 120),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1519,Z5381,Z1519,Z1519⟩,⟨Z2413,Z6469,Z2413,Z2413⟩,⟨Z3353,Z7341,Z3353,Z3353⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4797 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1831 4),(R Z5657 u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2662,(R Z6749 u16 16),Z2662,Z2662⟩,⟨Z3617,(R Z7471 u16 16),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3840,(R (R Z7711 u28 28) u64 64),(R u65 Z206 65)⟩,⟨Z1180,(R Z5107 u109 109),Z1180,Z1180⟩,⟨Z2034,Z5809,Z2034,Z2034⟩,⟨(R u117 Z2848 117),(R (R Z7005 u31 31) u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4234,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z5263,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59)⟩,⟨(R Z2210 u59 59),Z6214,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7187 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4642 u109 109),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),Z5417,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32)⟩,⟨(R u112 Z2482 112),(R Z6526 u28 28),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3454,(R Z7387 u64 64),Z3454,Z3454⟩⟩,⟨⟨(R u117 Z1053 117),(R (R Z4843 u78 78) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1871,Z5679,Z1871,Z1871⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R Z6792 u16 16) u64 64),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,⟨Z3680,(R (R Z7488 u16 16) u64 64),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3724,(R (R Z7587 u28 28) u64 64),(R u65 Z31 65)⟩,⟨Z1104,(R (R Z4868 u78 78) u109 109),Z1104,Z1104⟩,⟨Z1954,Z5720,Z1954,Z1954⟩,⟨(R u117 Z2738 117),(R Z6873 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3881,(R Z7763 u46 46),(R Z276 u78 78)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5149 u109 109),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u57 Z2095 57),(R Z5865 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2934 121),(R Z7064 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z523,Z4386,Z523,Z523⟩,⟨Z1481,(R Z5303 u120 120),Z1481,Z1481⟩,⟨Z2238,(R Z6309 u16 16),Z2238,Z2238⟩,⟨(R (R (R Z3234 u31 31) u59 59) u64 64),(R Z7246 u28 28),(R (R (R Z3234 u31 31) u59 59) u64 64),(R (R (R Z3234 u31 31) u59 59) u64 64)⟩⟩,⟨⟨Z882,(R Z4759 u78 78),Z882,Z882⟩,⟨Z1736,Z5546,Z1736,Z1736⟩,⟨(R u112 Z2502 112),(R Z6650 u64 64),(R u112 Z2502 112),(R u112 Z2502 112)⟩,⟨Z3534,(R Z7432 u16 16),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3775,(R (R Z7656 u31 31) u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1124,(R Z4896 u78 78),Z1124,Z1124⟩,⟨Z1975,(R Z5755 u114 114),Z1975,Z1975⟩,⟨(R u53 Z2756 53),Z6930,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z334,(R (R Z4034 u78 78) u120 120),(R Z7819 u46 46),Z334⟩,⟨Z1296,(R Z5181 u114 114),Z1296,Z1296⟩,⟨(R Z2161 u46 46),(R Z6068 u31 31),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2951 57),Z7112,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4511,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1507,(R Z5357 u114 114),Z1507,Z1507⟩,⟨(R Z2316 u46 46),Z6394,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7297 u16 16),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z966,(R (R Z4780 u78 78) u120 120),Z966,Z966⟩,⟨Z1802,(R (R Z5573 u114 114) u120 120),Z1802,Z1802⟩,⟨Z2613,(R Z6706 u64 64),Z2613,Z2613⟩,⟨Z3578,(R (R Z7455 u16 16) u31 31),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3823,(R Z7691 u28 28),(R u68 Z167 68)⟩,⟨Z1158,Z5074,Z1158,Z1158⟩,⟨Z2018,(R Z5784 u120 120),Z2018,Z2018⟩,⟨(R u53 Z2810 53),(R Z6978 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4166 u114 114),(R Z7847 u64 64),(R u68 Z379 68)⟩,⟨Z1329,Z5226,Z1329,Z1329⟩,⟨Z2184,Z6150,Z2184,Z2184⟩,⟨(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R Z7162 u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4587,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1544,(R Z5392 u109 109),Z1544,Z1544⟩,⟨(R u15 Z2417 15),Z6482,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3372,(R (R Z7349 u28 28) u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4816 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1837 4),Z5663,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2667,(R Z6763 u64 64),Z2667,Z2667⟩,⟨Z3633,(R (R Z7475 u16 16) u46 46),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3859,(R Z7715 u28 28),(R u65 Z213 65)⟩,⟨Z1186,Z5113,Z1186,Z1186⟩,⟨(R Z2052 u48 48),(R (R Z5823 u109 109) u114 114),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2878,(R Z7018 u46 46),Z2878,Z2878⟩⟩,⟨⟨Z446,Z4247,Z446,Z446⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5273 u120 120),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2217,(R Z6234 u16 16),Z2217,Z2217⟩,⟨Z3196,(R (R Z7193 u16 16) u31 31),Z3196,Z3196⟩⟩,⟨⟨(R (R (R u15 Z728 15) u16 16) u31 31),(R Z4686 u114 114),(R (R (R u15 Z728 15) u16 16) u31 31),(R (R (R u15 Z728 15) u16 16) u31 31)⟩,⟨(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R Z5524 u109 109),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64)⟩,⟨(R u112 Z2486 112),Z6550,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3460,(R Z7393 u46 46),Z3460,Z3460⟩⟩,⟨⟨(R u117 Z1064 117),(R Z4848 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1888 53),(R Z5686 u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6818 u28 28),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3686,Z7509,Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38497 ok38497)
