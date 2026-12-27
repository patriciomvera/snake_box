import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s35801 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457359) (lf 7674638246268285353998) (lf 90117)) (node (lf 55528357437477) (lf 774706002963824670) (lf 8560036935707285307424) (lf 55528357437477)) (node (lf 12685025441) (lf 126450683084854) (lf 12685025441) (lf 12685025441)) (node (lf 131407277777063) (lf 138003608813606) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1646725) (lf 3473791) (lf 7010501419716539875348) (lf 1646725)) (node (lf 11611234443) (lf 86869875097630) (lf 6936804524210208047140) (lf 11611234443)) (node (lf 14027399365) (lf 6443139150) (lf 14027399365) (lf 14027399365)) (node (lf 1941677) (lf 1022435876628267088) (lf 1941677) (lf 1941677))) (node (node (lf 11879587985) (lf 95665565057031) (lf 7231844335302459260950) (lf 11879587985)) (node (lf 11879702701) (lf 94566456688684) (lf 7969876242132420296752) (lf 11879702701)) (node (lf 1728595) (lf 138001326563388) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 6125039685380314759180) (lf 16443547829) (lf 16443547829))) (node (node (lf 50031738707979) (lf 112155421147143) (lf 122056796831770) (lf 50031738707979)) (node (lf 11511308765289750364184) (lf 837768493180338228) (lf 122060556238916) (lf 11511308765289750364184)) (node (lf 119311374549144) (lf 1022418280549646358) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195163) (lf 6051198666989325418510) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204359) (lf 3391835) (lf 7969849201842958352398) (lf 1204359)) (node (lf 8412526040113556504708) (lf 783713205037154334) (lf 990893083829141536) (lf 8412526040113556504708)) (node (lf 8338874188302428700867) (lf 1026922976333381690) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500754985) (lf 1044959919931719728) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624270987) (lf 86870478929950) (lf 999895884231999508) (lf 13624270987)) (node (lf 103915460059301) (lf 7896017206044386557996) (lf 122060555976740) (lf 103915460059301)) (node (lf 14698504331) (lf 126451891093582) (lf 14698504331) (lf 14698504331)) (node (lf 1958065) (lf 6124958620587021942796) (lf 1958065) (lf 1958065))) (node (node (lf 83418980840614172431630340) (lf 98964972765236) (lf 6936768487716607623190) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 7527109347266800336942) (lf 999902483717783608) (lf 12148170899)) (node (lf 12544308436063486623812) (lf 1022435872064864268) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 66527500640313) (lf 990882087370522636) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1302559) (lf 9060728910) (lf 122057602236442) (lf 1302559)) (node (lf 9224227824150620029098) (lf 963869282746941492) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832845004) (lf 124806381305882) (lf 14832845004) (lf 14832845004)) (node (lf 3211559) (lf 6789077437138304417806) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1351813) (lf 3457383) (lf 6936651393026784149524) (lf 1351813)) (node (lf 1035923583015338118) (lf 86867861487646) (lf 999903581618815008) (lf 1035923583015338118)) (node (lf 1630279) (lf 1026922976333529146) (lf 1630279) (lf 1630279)) (node (lf 892971) (lf 891816086956720188) (lf 892971) (lf 892971))) (node (node (lf 43432789811215) (lf 810742499986800684) (lf 7231979442191768993812) (lf 43432789811215)) (node (lf 1433647) (lf 7896044227642150830124) (lf 7674701309857208188966) (lf 1433647)) (node (lf 130306960662733) (lf 125352379449428) (lf 130306960662733) (lf 130306960662733)) (node (lf 974931) (lf 6936642381429482881036) (lf 974931) (lf 974931))) (node (node (lf 7895918115861830975622) (lf 119855693643830) (lf 7674701301061115166742) (lf 7895918115861830975622)) (node (lf 99517816152213) (lf 963865983540953134) (lf 7969849227131725791292) (lf 99517816152213)) (node (lf 122610110881943) (lf 1022421578547707918) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720444884563640382) (lf 999895883695128588) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 105014166282383) (lf 119855223881733) (lf 122058541875226) (lf 105014166282383)) (node (lf 12685107373) (lf 102259816349750) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401054597152) (lf 1022418281220735008) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3424567) (lf 891790796242763790) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598021) (lf 3408249) (lf 1044916484389945364) (lf 598021)) (node (lf 11879653541) (lf 86867861684254) (lf 990910676015448096) (lf 11879653541)) (node (lf 1035945575395639430) (lf 112156629172300) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958059) (lf 1022435875420307518) (lf 1958059) (lf 1958059))) (node (node (lf 2214731791) (lf 94566456066055) (lf 747680004065935382) (lf 2214731791)) (node (lf 105015105904783) (lf 94566053740588) (lf 990893084902883376) (lf 105015105904783)) (node (lf 12322920481182758551622) (lf 119855223930970) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056371) (lf 990874390789013516) (lf 2056371) (lf 2056371))) (node (node (lf 10805780631) (lf 963872580610506759) (lf 747685501624123418) (lf 10805780631)) (node (lf 34638441930791) (lf 8486529190285791756334) (lf 990900782423916606) (lf 34638441930791)) (node (lf 9076798001593970114710) (lf 846758100450377748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162383) (lf 990896381021896716) (lf 3162383) (lf 3162383))) (node (node (lf 10625756950164884619280) (lf 125353252077668) (lf 127558247841818) (lf 10625756950164884619280)) (node (lf 11732696719070832541726) (lf 8053702710) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 134705812644037) (lf 1022421580024102948) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178821) (lf 990879888481452046) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286727) (lf 3342673) (lf 6936804512115580141582) (lf 286727)) (node (lf 88255274414891845003001860) (lf 8486276979910565527582) (lf 7231916398394055458848) (lf 88255274414891845003001860)) (node (lf 1515697) (lf 125352379449398) (lf 1515697) (lf 1515697)) (node (lf 131407143297191) (lf 1022420481317765168) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1384601) (lf 774706000279355397) (lf 999889287162134548) (lf 1384601)) (node (lf 12550758563) (lf 1035914784170360862) (lf 990893084097576996) (lf 12550758563)) (node (lf 15638077641) (lf 117654187327566) (lf 15638077641) (lf 15638077641)) (node (lf 1957999) (lf 138003475005528) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 95666572345390) (lf 990879889018322966) (lf 1543675923)) (node (lf 1450159) (lf 810743598491795502) (lf 990906279042613296) (lf 1450159)) (node (lf 5704933395) (lf 124803965206540) (lf 5704933395) (lf 5704933395)) (node (lf 8121147495) (lf 7010483400919983849484) (lf 8121147495) (lf 8121147495))) (node (node (lf 4093911067) (lf 1035940071326973957) (lf 855775192826560538) (lf 4093911067)) (node (lf 12416622745) (lf 918833285265195060) (lf 990910679236673616) (lf 12416622745)) (node (lf 190221619183690) (lf 1022424877619511318) (lf 190221619183690) (lf 190221619183690)) (node (lf 3522845) (lf 6936642382528994508814) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3318163) (lf 7969885230639977381902) (lf 1335435)) (node (lf 56628540153895) (lf 810734799580200990) (lf 7231970441589584003104) (lf 56628540153895)) (node (lf 97926090784102505085681668) (lf 963872580610719802) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108807751456828358694338600) (lf 882806688678707256) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3020038157) (lf 86867861291015) (lf 7674674278363839266836) (lf 3020038157)) (node (lf 97318390243469) (lf 810742499382820908) (lf 999895885439959078) (lf 97318390243469)) (node (lf 12249124497688531386380) (lf 1026938369496236116) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941713) (lf 7231763265011608305676) (lf 1941713) (lf 1941713))) (node (node (lf 98966046916740) (lf 98964972961844) (lf 6936804516513626652694) (lf 98966046916740)) (node (lf 1482805) (lf 8412553062806469427246) (lf 990896383974686776) (lf 1482805)) (node (lf 12544308434414017740820) (lf 138003608600588) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13872496542763149099064) (lf 6936723446222775697420) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 18144022421519) (lf 6443139079) (lf 972878680487821338) (lf 18144022421519)) (node (lf 1126004372998078634) (lf 981883682867068980) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810636) (lf 124807320944666) (lf 1810636) (lf 1810636)) (node (lf 3440941) (lf 7305586271203111387150) (lf 3440941) (lf 3440941)))) (node (node (node (lf 188423) (lf 3309929) (lf 720657306387431444) (lf 188423)) (node (lf 3825541159) (lf 86869874753566) (lf 7969876233336327274528) (lf 3825541159)) (node (lf 98530627489893313900199942) (lf 8486529196882861523002) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811083) (lf 972880880249536572) (lf 811083) (lf 811083))) (node (node (lf 81605370651179753903570950) (lf 918828890909671468) (lf 999903580813508628) (lf 81605370651179753903570950)) (node (lf 34637770711055) (lf 837764096744439852) (lf 999907980068044838) (lf 34637770711055)) (node (lf 121509793800333) (lf 981902372954128470) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 7969660049559096819724) (lf 679987) (lf 679987))) (node (node (lf 1253401) (lf 125351036895239) (lf 7305793441184017317910) (lf 1253401)) (node (lf 134702591025317) (lf 95665968021550) (lf 7674728343549600366652) (lf 134702591025317)) (node (lf 122609976631495) (lf 1022435872199081998) (lf 122609976631495) (lf 122609976631495)) (node (lf 3416479) (lf 7674674273965792755724) (lf 3416479) (lf 3416479))) (node (node (lf 122606218043535) (lf 8926462048) (lf 122058944577562) (lf 122606218043535)) (node (lf 1564735) (lf 102261024309302) (lf 1564735) (lf 1564735)) (node (lf 811043) (lf 1022424878290599968) (lf 811043) (lf 811043)) (node (lf 3277113) (lf 122055320354830) (lf 3277113) (lf 3277113)))) (node (node (node (lf 335897) (lf 3219847) (lf 6789122476433113088020) (lf 335897)) (node (lf 15637815465) (lf 963857187447930910) (lf 1044956070567280672) (lf 15637815465)) (node (lf 5973286983) (lf 112158642438220) (lf 5973286983) (lf 5973286983)) (node (lf 2056363) (lf 1044959920871243838) (lf 2056363) (lf 2056363))) (node (node (lf 3288473613) (lf 837765197128482862) (lf 855766396733440022) (lf 3288473613)) (node (lf 7010555477762724118670) (lf 963864886311043116) (lf 7305757426680649449520) (lf 7010555477762724118670)) (node (lf 1712209) (lf 1035947769519194202) (lf 1712209) (lf 1712209)) (node (lf 9224480056518695862450) (lf 747674506507796492) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393365) (lf 1026922976333217797) (lf 855771894291628058) (lf 12416393365)) (node (lf 34638307581975) (lf 95665968316462) (lf 990910678028714046) (lf 34638307581975)) (node (lf 66526963769431) (lf 1130511268542185492) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326223) (lf 990899679556829196) (lf 3326223) (lf 3326223))) (node (node (lf 2617548835) (lf 126452293746693) (lf 6936714450018637217824) (lf 2617548835)) (node (lf 105015911243935) (lf 8053751862) (lf 105015911243935) (lf 105015911243935)) (node (lf 9003074085041039229124) (lf 124809335046180) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293509) (lf 7305649321597894688782) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 286739) (lf 3424599) (lf 999900281875922958) (lf 286739)) (node (lf 125906229436579) (lf 783713200205316126) (lf 990888685782564896) (lf 125906229436579)) (node (lf 1597507) (lf 918836583800078394) (lf 1597507) (lf 1597507)) (node (lf 8781695141208057757862) (lf 1022425978875985968) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1138699) (lf 810734803405406238) (lf 7010510426915794632724) (lf 1138699)) (node (lf 24741897609229) (lf 783720899605282860) (lf 7969840206738331500580) (lf 24741897609229)) (node (lf 5302231115) (lf 117656200593486) (lf 5302231115) (lf 5302231115)) (node (lf 8523735119) (lf 15235530972) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013707411) (lf 918833289090400308) (lf 7231862349700968775702) (lf 12013707411)) (node (lf 1450129) (lf 95662746550318) (lf 999917876343930928) (lf 1450129)) (node (lf 14698602707) (lf 1022413881831981068) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 990879888347234316) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214764557) (lf 117653516173319) (lf 122056931065882) (lf 2214764557)) (node (lf 33539064487963) (lf 963869282075787316) (lf 122060556402776) (lf 33539064487963)) (node (lf 122610379350227) (lf 124809334931478) (lf 122610379350227) (lf 122610379350227)) (node (lf 3277089) (lf 7969660050658608447502) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3473761) (lf 990910674807488526) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 8412526032412612132894) (lf 990895282852429856) (lf 88859811120682653817520134)) (node (lf 112713432342723) (lf 102262635135034) (lf 112713432342723) (lf 112713432342723)) (node (lf 15638257865) (lf 1022435875017654328) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552868493) (lf 86869471903749) (lf 8560117993903508357140) (lf 112711552868493)) (node (lf 130303739076749) (lf 963864884029079596) (lf 7674674288259443916838) (lf 130303739076749)) (node (lf 121510062301387) (lf 119853210615892) (lf 121510062301387) (lf 121510062301387)) (node (lf 1908913) (lf 990869992742436876) (lf 1908913) (lf 1908913))) (node (node (lf 84022336846697872777953286) (lf 102263507337270) (lf 990893083158052886) (lf 84022336846697872777953286)) (node (lf 33538661720085) (lf 8412634127599762243630) (lf 990906279579484216) (lf 33538661720085)) (node (lf 12618104419557713788950) (lf 124804099424270) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 208914994790460) (lf 990883186882166796) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 34636696870935) (lf 8926462036) (lf 936852081955274778) (lf 34636696870935)) (node (lf 4094124077) (lf 98964100350004) (lf 4094124077) (lf 4094124077)) (node (lf 14967062686) (lf 124809065988122) (lf 14967062686) (lf 14967062686)) (node (lf 3178801) (lf 999881590177972238) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1237127) (lf 3285391) (lf 846758097832853524) (lf 1237127)) (node (lf 7046766629) (lf 8043618172535514284062) (lf 7674737335355692335136) (lf 7046766629)) (node (lf 98531217821735768159698950) (lf 1035930177333149754) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958125) (lf 138003474776124) (lf 1958125) (lf 1958125))) (node (node (lf 96217938911371) (lf 94567060471852) (lf 990906277163565076) (lf 96217938911371)) (node (lf 97318524510375) (lf 918828890037256236) (lf 999917875672842278) (lf 97318524510375)) (node (lf 8707800064226900869260) (lf 117656200675414) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007267) (lf 675616911664529420) (lf 2007267) (lf 2007267))) (node (node (lf 5972893719) (lf 8456159237) (lf 990900779739562006) (lf 5972893719)) (node (lf 6936804533563976614036) (lf 981880382721572910) (lf 8560172059089269456956) (lf 6936804533563976614036)) (node (lf 122609976533143) (lf 1044959917650018318) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 7010609501709550452748) (lf 3178761) (lf 3178761))) (node (node (lf 999887088878010510) (lf 8456503303) (lf 972891874627551258) (lf 999887088878010510)) (node (lf 34638576082975) (lf 112156629106742) (lf 34638576082975) (lf 34638576082975)) (node (lf 1859747) (lf 124809335013408) (lf 1859747) (lf 1859747)) (node (lf 3391803) (lf 6493974567954688507918) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1106053) (lf 3441021) (lf 7674566191972782178324) (lf 1106053)) (node (lf 3154485291) (lf 86869874999326) (lf 7010510435711887654948) (lf 3154485291)) (node (lf 7047028805) (lf 981896877409255500) (lf 7047028805) (lf 7047028805)) (node (lf 893029) (lf 124809335308356) (lf 893029) (lf 893029))) (node (node (lf 5436219409) (lf 95666571952174) (lf 972859988789903382) (lf 5436219409)) (node (lf 8781505959783715618958) (lf 981879285223211052) (lf 999902483180912688) (lf 8781505959783715618958)) (node (lf 53331750395977) (lf 125352782102624) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121131093) (lf 855760899175301132) (lf 8121131093) (lf 8121131093))) (node (node (lf 14564139161) (lf 1035930175722176517) (lf 972865486348091418) (lf 14564139161)) (node (lf 31339772813353) (lf 1035926877187260468) (lf 7969885260326791331908) (lf 31339772813353)) (node (lf 66526963769417) (lf 138003474448404) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277077) (lf 990906276626694156) (lf 3277077) (lf 3277077))) (node (node (lf 12013838499) (lf 8456699909) (lf 999889287967440928) (lf 12013838499)) (node (lf 12819308721) (lf 1035945568885194806) (lf 12819308721) (lf 12819308721)) (node (lf 9003074083391570215076) (lf 1022418281623388198) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227975) (lf 7674593210272011567118) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 990895281644470286) (lf 1204357)) (node (lf 125906229502117) (lf 8043564129339985739806) (lf 7010591498306157215776) (lf 125906229502117)) (node (lf 13624713411) (lf 918836587021303866) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 124809335144496) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9597722763) (lf 837756401169678366) (lf 7010555462912068419604) (lf 9597722763)) (node (lf 33538124849165) (lf 6862999537914772619308) (lf 990899681167441956) (lf 33538124849165)) (node (lf 13758980291) (lf 8053850190) (lf 13758980291) (lf 13758980291)) (node (lf 1958063) (lf 5460875833932270125068) (lf 1958063) (lf 1958063))) (node (node (lf 945853788350218387) (lf 98965106835508) (lf 7674593214670058078230) (lf 945853788350218387)) (node (lf 3959873587) (lf 95663954509870) (lf 7010609525898806263864) (lf 3959873587)) (node (lf 14698569875) (lf 1022421578413490188) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 6936714439023520940044) (lf 7986667575) (lf 7986667575))) (node (node (lf 1279055281669750804) (lf 126450682937349) (lf 855780690384781338) (lf 1279055281669750804)) (node (lf 11584825526706189451290) (lf 98962489638964) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1126021967399051474) (lf 1044959918186889238) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3227941) (lf 5903633721598635327502) (lf 3227941) (lf 3227941)))) (node (node (node (lf 303109) (lf 3457381) (lf 675621309711040532) (lf 303109)) (node (lf 783718705347707014) (lf 86866653528094) (lf 7305766425083811184672) (lf 783718705347707014)) (node (lf 8412634141899923931268) (lf 963872582892437562) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1049465172316979368) (lf 855787289937690684) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918828891447050372) (lf 86870479323166) (lf 7969840197942238478356) (lf 918828891447050372)) (node (lf 8707655931444491223180) (lf 94566053494828) (lf 7674692302657953431590) (lf 8707655931444491223180)) (node (lf 121509793849485) (lf 126450683084884) (lf 121509793849485) (lf 121509793849485)) (node (lf 974965) (lf 6051198665889813790732) (lf 974965) (lf 974965))) (node (node (lf 84023517546408279781031942) (lf 8926117942) (lf 7969840199041750106134) (lf 84023517546408279781031942)) (node (lf 101716973740197) (lf 95663954706478) (lf 122060556140600) (lf 101716973740197)) (node (lf 122610110882003) (lf 1022413881966198798) (lf 122610110882003) (lf 122610110882003)) (node (lf 210015244697710) (lf 7010555458514021908492) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 10551816850933027094542) (lf 117656804851798) (lf 1044938474622779418) (lf 10551816850933027094542)) (node (lf 4094074925) (lf 1035926878395613236) (lf 4094074925) (lf 4094074925)) (node (lf 193520556769360) (lf 127558583386138) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326257) (lf 828740400520052750) (lf 3326257) (lf 3326257)))) (node (node (node (lf 204807) (lf 3424627) (lf 936830091722440724) (lf 204807)) (node (lf 11342766245) (lf 837756400565698590) (lf 8560181050895361425440) (lf 11342766245)) (node (lf 963880284776317062) (lf 1026932871938031692) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941675) (lf 1022424880303865918) (lf 1941675) (lf 1941675))) (node (node (lf 783713206245908614) (lf 1035922479140667397) (lf 999917874464882708) (lf 783713206245908614)) (node (lf 105015240155279) (lf 94566053691436) (lf 7010591507102250238000) (lf 105015240155279)) (node (lf 44535523139599) (lf 117656200872022) (lf 44535523139599) (lf 44535523139599)) (node (lf 2023651) (lf 6493929530858903093260) (lf 2023651) (lf 2023651))) (node (node (lf 3825475609) (lf 102263507501114) (lf 990910675344359446) (lf 3825475609)) (node (lf 9002857884217955877012) (lf 1026916379263762478) (lf 990910677894496316) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 1022407285298987028) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293449) (lf 999902480764993548) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 1035953267681312868) (lf 120960775290906) (lf 1318945)) (node (lf 69823216672815) (lf 117653516173366) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076773038304280612) (lf 1022408385884373028) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244351) (lf 7231844330904412749838) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1646727) (lf 3359103) (lf 8560009907512451268628) (lf 1646727)) (node (lf 3959775243) (lf 981871588239163422) (lf 7674638258362913259556) (lf 3959775243)) (node (lf 13490512069) (lf 1026932873280389196) (lf 13490512069) (lf 13490512069)) (node (lf 892973) (lf 124809335324742) (lf 892973) (lf 892973))) (node (node (lf 14026940559) (lf 95666572099630) (lf 6493974572352735019030) (lf 14026940559)) (node (lf 1369121227842879528) (lf 94566456492076) (lf 7674701315354766327856) (lf 1369121227842879528)) (node (lf 12396644407632368042000) (lf 1035953266674679908) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 958517) (lf 120955674509324) (lf 958517) (lf 958517))) (node (node (lf 3959644179) (lf 102262634921991) (lf 828752495148040218) (lf 3959644179)) (node (lf 66524279136281) (lf 837768491972378676) (lf 990906280384790596) (lf 66524279136281)) (node (lf 103972048137830297584074776) (lf 1022405086409916438) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3227927) (lf 122060555780108) (lf 3227927) (lf 3227927))) (node (node (lf 8338730055520019054755) (lf 6641602572536254922782) (lf 7010510433512864399392) (lf 8338730055520019054755)) (node (lf 1564849) (lf 1026940568519524406) (lf 1564849) (lf 1564849)) (node (lf 108203214782563847118798886) (lf 1022424878693253158) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440973) (lf 6789194530728616263694) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 7969786151448175050766) (lf 155653)) (node (lf 55528894308389) (lf 8043555122140730982430) (lf 6789194540624220913696) (lf 55528894308389)) (node (lf 1548465) (lf 8053850166) (lf 1548465) (lf 1548465)) (node (lf 135805324288199) (lf 1044959919260631078) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1253521) (lf 3506559) (lf 7231862348601457147924) (lf 1253521)) (node (lf 11745452195) (lf 8486529181489698734110) (lf 7010591500505180471332) (lf 11745452195)) (node (lf 14564270277) (lf 125351037141070) (lf 14564270277) (lf 14564270277)) (node (lf 15906676941) (lf 124809335406672) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027071633) (lf 95665967710213) (lf 7305631311597431685142) (lf 14027071633)) (node (lf 11879702701) (lf 810743594062610478) (lf 990899681972748336) (lf 11879702701)) (node (lf 5839167571) (lf 1022395190134030348) (lf 5839167571) (lf 5839167571)) (node (lf 16443539636) (lf 6493974566855176880140) (lf 16443539636) (lf 16443539636))) (node (node (lf 85232590957989897410068490) (lf 112159246368844) (lf 792724797103849498) (lf 85232590957989897410068490)) (node (lf 11511308765289750265880) (lf 8412553066105004310580) (lf 999917877820325958) (lf 11511308765289750265880)) (node (lf 119311374549144) (lf 846759199962005526) (lf 119311374549144) (lf 119311374549144)) (node (lf 3244315) (lf 6124985643284297842702) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335431) (lf 3440987) (lf 990896381156114446) (lf 1335431)) (node (lf 8412526040113757855876) (lf 810734797969588254) (lf 999900283083882528) (lf 8412526040113757855876)) (node (lf 1613893) (lf 1035930175722340410) (lf 1613893) (lf 1613893)) (node (lf 66527500738633) (lf 846777891659677752) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 909820592747806859) (lf 86867055984645) (lf 6936804515414115024916) (lf 909820592747806859)) (node (lf 95119232770189) (lf 810742497369554988) (lf 6789194543922755797030) (lf 95119232770189)) (node (lf 1679437) (lf 126452293746766) (lf 1679437) (lf 1679437)) (node (lf 1941737) (lf 6493893502061884063756) (lf 1941737) (lf 1941737))) (node (node (lf 99516071190675) (lf 1026919680013271092) (lf 7010555464011580047382) (lf 99516071190675)) (node (lf 12550824099) (lf 837765193437495342) (lf 8560136028093227171896) (lf 12550824099)) (node (lf 12544182333624451366932) (lf 124809334849548) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 13872496543863466164312) (lf 999889286625263628) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 18144022454295) (lf 117656804573268) (lf 846777889042399258) (lf 18144022454295)) (node (lf 1126004373065261234) (lf 963869284357554228) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14832845004) (lf 124806918242330) (lf 14832845004) (lf 14832845004)) (node (lf 3227943) (lf 6936651389728249266190) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1613957) (lf 3178857) (lf 7010438369321756573716) (lf 1613957)) (node (lf 1384489) (lf 1026907583170396190) (lf 8560145022098342395936) (lf 1384489)) (node (lf 47834058006599) (lf 1035930175722487866) (lf 47834058006599) (lf 47834058006599)) (node (lf 909411) (lf 1022425979681292348) (lf 909411) (lf 909411))) (node (node (lf 43433863553039) (lf 94566925910060) (lf 7674701299961603538964) (lf 43433863553039)) (node (lf 34637904994343) (lf 8043618180232095678508) (lf 7969849215037097885734) (lf 34637904994343)) (node (lf 121510062301325) (lf 125352782102612) (lf 121510062301325) (lf 121510062301325)) (node (lf 974899) (lf 7010429357724455305228) (lf 974899) (lf 974899))) (node (node (lf 963853893275631750) (lf 9060483126) (lf 7969849206241004863510) (lf 963853893275631750)) (node (lf 103916265447589) (lf 95663954755630) (lf 990896384243122236) (lf 103916265447589)) (node (lf 135804250415303) (lf 1022424877082640398) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162371) (lf 6936804511016068513804) (lf 3162371) (lf 3162371))) (node (node (lf 122606352326799) (lf 119855223881735) (lf 891820483057057818) (lf 122606352326799)) (node (lf 103916399665325) (lf 102260219002934) (lf 103916399665325) (lf 103916399665325)) (node (lf 827491) (lf 846764697520144416) (lf 827491) (lf 827491)) (node (lf 3178809) (lf 936826793187557390) (lf 3178809) (lf 3178809)))) (node (node (node (lf 204817) (lf 3424633) (lf 6051252713483388846100) (lf 204817)) (node (lf 12416524453) (lf 1035914782559551518) (lf 999917875270189088) (lf 12416524453)) (node (lf 1646665) (lf 1026932871938080844) (lf 1646665) (lf 1646665)) (node (lf 1859787) (lf 120959030550590) (lf 1859787) (lf 1859787))) (node (node (lf 3288473615) (lf 810743599364210734) (lf 792716001010728982) (lf 3288473615)) (node (lf 105015105872015) (lf 94566456393772) (lf 8560118009296671146032) (lf 105015105872015)) (node (lf 12322785372643846045710) (lf 8486529214475047567450) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1859795) (lf 999881590043754508) (lf 1859795) (lf 1859795))) (node (node (lf 12416393367) (lf 981886982274367546) (lf 792721498568917018) (lf 12416393367)) (node (lf 34638441930775) (lf 1026916380605972526) (lf 999907981678657598) (lf 34638441930775)) (node (lf 1777753) (lf 1022420479438716948) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 999903580276637708) (lf 3211535) (lf 3211535))) (node (node (lf 10805829785) (lf 125352782102535) (lf 6125057710773940551712) (lf 10805829785)) (node (lf 12819325103) (lf 8456355894) (lf 12819325103) (lf 12819325103)) (node (lf 134705812644005) (lf 1022424878559035428) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195205) (lf 999887087736193038) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548871) (lf 3162451) (lf 7010591488410552565774) (lf 548871)) (node (lf 88255274414894044026257412) (lf 774706005379743774) (lf 7305703374689027883040) (lf 88255274414894044026257412)) (node (lf 1515681) (lf 125352782102582) (lf 1515681) (lf 1515681)) (node (lf 135805189808295) (lf 1130506872374657072) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1646745) (lf 774706006386376734) (lf 6494001592850987663380) (lf 1646745)) (node (lf 12550758539) (lf 86869875294238) (lf 8560118002699601379364) (lf 12550758539)) (node (lf 15638143177) (lf 1026938369496236110) (lf 15638143177) (lf 15638143177)) (node (lf 8523735143) (lf 124809469689944) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812111379) (lf 98964972421172) (lf 999887088273063958) (lf 1812111379)) (node (lf 11879686289) (lf 810743598894448686) (lf 999913478297354288) (lf 11879686289)) (node (lf 6107619411) (lf 1022405085738827788) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 7305631306099873546252) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111373) (lf 1035940073541779532) (lf 936839987327189018) (lf 1812111373)) (node (lf 101716906541208) (lf 918833286473154612) (lf 8560262142076933308496) (lf 101716906541208)) (node (lf 190221619183642) (lf 1022425977131155478) (lf 190221619183642) (lf 190221619183642)) (node (lf 3359007) (lf 7010429358823966933006) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3375457) (lf 990900779202691086) (lf 1597579)) (node (lf 56628540203047) (lf 810734799982854174) (lf 7305757417884556427296) (lf 56628540203047)) (node (lf 97926681079912863791333380) (lf 102261024522298) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757367775272) (lf 1022424879901212728) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 5167751181) (lf 1026907585519583262) (lf 7969822183543728963604) (lf 5167751181)) (node (lf 103915728511117) (lf 837764092583657516) (lf 8560081975002093977638) (lf 103915728511117)) (node (lf 12249124496039062568972) (lf 1035945568885194836) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941681) (lf 7305550241306580729868) (lf 1941681) (lf 1941681))) (node (node (lf 98966248267908) (lf 98964502642693) (lf 7010591492808599076886) (lf 98966248267908)) (node (lf 33538930286629) (lf 837765196256067630) (lf 999903583229427768) (lf 33538930286629)) (node (lf 12544308436063486509076) (lf 1044959917515800588) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056411) (lf 7010510422517748121612) (lf 2056411) (lf 2056411))) (node (node (lf 34636831121431) (lf 9060483156) (lf 120958627545114) (lf 34636831121431)) (node (lf 1548349) (lf 981883683269722164) (lf 1548349) (lf 1548349)) (node (lf 122610245099679) (lf 124807723647002) (lf 122610245099679) (lf 122610245099679)) (node (lf 3457325) (lf 7674521152677973508110) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3342697) (lf 747678904554307604) (lf 319495)) (node (lf 7046766631) (lf 7527109338470707314718) (lf 990899680899006496) (lf 7046766631)) (node (lf 98531217785703672605851654) (lf 1026922977675739194) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811051) (lf 1022435875286089788) (lf 811051) (lf 811051))) (node (node (lf 81605370723237347941498886) (lf 918828887084204039) (lf 7305793440084505690132) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169894) (lf 837764097147093036) (lf 990906278371524646) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 981902374564741206) (lf 130305886822541) (lf 130305886822541)) (node (lf 13651122103079349665842) (lf 990873291277369356) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1677910037) (lf 126452763508790) (lf 999906879482658838) (lf 1677910037)) (node (lf 134702591025301) (lf 963865984212058158) (lf 7969876248729490063420) (lf 134702591025301)) (node (lf 122609976631447) (lf 124809334865934) (lf 122609976631447) (lf 122609976631447)) (node (lf 3449251) (lf 7969822179145682452492) (lf 3449251) (lf 3449251))) (node (node (lf 122608365592727) (lf 8053850119) (lf 936857579513495578) (lf 122608365592727)) (node (lf 34638576148527) (lf 1026922976333217846) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876195) (lf 1022425977802244128) (lf 1876195) (lf 1876195)) (node (lf 3309881) (lf 1044913185855062030) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598041) (lf 3375485) (lf 6936696429023057936404) (lf 598041)) (node (lf 15637881001) (lf 86867861733406) (lf 1044957170078908448) (lf 15637881001)) (node (lf 7047028807) (lf 963882476886474828) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 1022425980218163268) (lf 1663147) (lf 1663147))) (node (node (lf 5435957261) (lf 837765197262700590) (lf 882787994900316182) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 963864886713696300) (lf 7674692308155511570480) (lf 8781505959783715651750)) (node (lf 53331750412365) (lf 119855224127578) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007157) (lf 792710503452590092) (lf 2007157) (lf 2007157))) (node (node (lf 14563877013) (lf 1026922978548154426) (lf 882793492458504218) (lf 14563877013)) (node (lf 93696104730989123407855654) (lf 837768490630168628) (lf 999917877283455038) (lf 93696104730989123407855654)) (node (lf 53332287332425) (lf 1022425976996937748) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178773) (lf 8560172032700990390284) (lf 3178773) (lf 3178773))) (node (node (lf 87650737709102135901454371) (lf 126452763705446) (lf 7010501426313609642016) (lf 87650737709102135901454371)) (node (lf 105015844126878) (lf 8456405046) (lf 105015844126878) (lf 105015844126878)) (node (lf 9003074085041039229092) (lf 138003608797220) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342661) (lf 6789149494732342476814) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548899) (lf 3178841) (lf 7010609502809062080526) (lf 548899)) (node (lf 99517413531813) (lf 6862972508620426952734) (lf 999895885037305888) (lf 99517413531813)) (node (lf 4765294659) (lf 918836585008037946) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 1022431476434206768) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1006739467) (lf 86865042718725) (lf 999890386673778708) (lf 1006739467)) (node (lf 33538393350181) (lf 8412499018511429255212) (lf 999902482375606308) (lf 33538393350181)) (node (lf 6107537483) (lf 119854821228622) (lf 6107537483) (lf 6107537483)) (node (lf 8523735087) (lf 16846143708) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161191059) (lf 98961281417221) (lf 999889287296352278) (lf 14161191059)) (node (lf 1466419) (lf 95663149203502) (lf 122060556075056) (lf 1466419)) (node (lf 14430134467) (lf 1022418279878557708) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 999887087601975308) (lf 8523800631) (lf 8523800631))) (node (node (lf 4093911061) (lf 117656804573262) (lf 1044926379994693658) (lf 4093911061)) (node (lf 11584834534455804051498) (lf 98962489589812) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 122610379350219) (lf 138003474464790) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522851) (lf 990873291411587086) (lf 3522851) (lf 3522851)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 999917874062229518) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 810734802398773278) (lf 999902482107170848) (lf 88859811120685952419553286)) (node (lf 125907840311491) (lf 102263037788218) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638257833) (lf 124809335210040) (lf 15638257833) (lf 15638257833))) (node (node (lf 774698310208405636) (lf 86870479274014) (lf 7010609506107596963860) (lf 774698310208405636)) (node (lf 130304812884109) (lf 981879282806997036) (lf 990893084231794726) (lf 130304812884109)) (node (lf 114912724082829) (lf 119854821228628) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638077617) (lf 999877191997177868) (lf 15638077617) (lf 15638077617))) (node (node (lf 84023517438318590189256710) (lf 102263641554998) (lf 999900282412793878) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337380) (lf 95663149400110) (lf 999913478834225208) (lf 93091568025198314593337380)) (node (lf 103367511405016791359471638) (lf 1022405085873045518) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 25502318652) (lf 999890386136907788) (lf 25502318652) (lf 25502318652))) (node (node (lf 34636696870927) (lf 9060679764) (lf 972880879511109658) (lf 34636696870927)) (node (lf 4094124077) (lf 98964503003188) (lf 4094124077) (lf 4094124077)) (node (lf 14967029918) (lf 15235514394) (lf 14967029918) (lf 14967029918)) (node (lf 3244337) (lf 720654007852548110) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3482023) (lf 855765297221812244) (lf 1368199)) (node (lf 3825606697) (lf 837756398552432670) (lf 7969885240535582031904) (lf 3825606697)) (node (lf 118210990497987) (lf 102263038083130) (lf 118210990497987) (lf 118210990497987)) (node (lf 1941731) (lf 122058407960636) (lf 1941731) (lf 1941731))) (node (node (lf 6420178585566483398790) (lf 1026915281966759980) (lf 999913476418306068) (lf 6420178585566483398790)) (node (lf 97318524510351) (lf 963864884029276204) (lf 122060555993126) (lf 97318524510351)) (node (lf 8707854109071898132620) (lf 1026938370838528086) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007251) (lf 5903633720499123699724) (lf 2007251) (lf 2007251))) (node (node (lf 2214797333) (lf 8926511158) (lf 999907978994302998) (lf 2214797333)) (node (lf 9002857885867424759972) (lf 8412697177994545545262) (lf 999907981544439868) (lf 9002857885867424759972)) (node (lf 135804653068439) (lf 1022399588717477908) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211529) (lf 7674692288364302270476) (lf 3211529) (lf 3211529))) (node (node (lf 999903581619609750) (lf 9060728928) (lf 120960238354458) (lf 999903581619609750)) (node (lf 69823216705583) (lf 1026932871938015286) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876069) (lf 138003474546720) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 6789122473134578204686) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1187975) (lf 3473789) (lf 7969714097152671875092) (lf 1187975)) (node (lf 3959791659) (lf 963857188119035934) (lf 8560036937906308562980) (lf 3959791659)) (node (lf 5973352521) (lf 1026932871938179148) (lf 5973352521) (lf 5973352521)) (node (lf 7315693645) (lf 124809469526084) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731956877) (lf 95666437783598) (lf 120956345597974) (lf 9731956877)) (node (lf 8781505959233624260750) (lf 1026915279752134700) (lf 8560136023695180660784) (lf 8781505959233624260750)) (node (lf 53331750395921) (lf 126451891093600) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121131061) (lf 891789696731136012) (lf 8121131061) (lf 8121131061))) (node (node (lf 7969822190145161576596) (lf 1035930175722176519) (lf 120957016735770) (lf 7969822190145161576596)) (node (lf 31339772813337) (lf 98964100005940) (lf 990900782826569796) (lf 31339772813337)) (node (lf 66526963769369) (lf 138003608666132) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326229) (lf 999913475881435148) (lf 3326229) (lf 3326229))) (node (node (lf 11476983971) (lf 8926511224) (lf 6494001599448057430048) (lf 11476983971)) (node (lf 12819308705) (lf 117655797940278) (lf 12819308705) (lf 12819308705)) (node (lf 1892455) (lf 846767996055027750) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 7969741115451901263886) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3293529) (lf 999902480899211278) (lf 1335429)) (node (lf 6641602578041397330052) (lf 783713203023888414) (lf 7305739403486046912544) (lf 6641602578041397330052)) (node (lf 14161584323) (lf 102260219166778) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498697) (lf 138003474677808) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11476770955) (lf 918821190502694919) (lf 7674638249566820237332) (lf 11476770955)) (node (lf 90673421238059478307651596) (lf 7527082324569524437036) (lf 999907979933827108) (lf 90673421238059478307651596)) (node (lf 14698520779) (lf 8456503374) (lf 14698520779) (lf 14698520779)) (node (lf 16040911023) (lf 5534662810227242549260) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 98964972666932) (lf 990883187553255446) (lf 1220629)) (node (lf 3691405347) (lf 1026916379263418414) (lf 7674692312553558081592) (lf 3691405347)) (node (lf 48933972369477) (lf 1022424876948422668) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781975) (lf 7010501415318493364236) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279055281669750796) (lf 8926462030) (lf 936845484885409818) (lf 1279055281669750796)) (node (lf 11584834533905444192282) (lf 1026919677798547508) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1126021967399051466) (lf 124805307432986) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3260709) (lf 6051207674188580175886) (lf 3260709) (lf 3260709)))) (node (node (node (lf 565253) (lf 3359079) (lf 5903633724897170210836) (lf 565253)) (node (lf 8486285992611741450374) (lf 86867056181278) (lf 7674701306558673305632) (lf 8486285992611741450374)) (node (lf 1026930679425286276) (lf 963872583295090746) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909421) (lf 1022421581634715708) (lf 909421) (lf 909421))) (node (node (lf 918828891648401540) (lf 783720902088310828) (lf 990895282047123476) (lf 918828891648401540)) (node (lf 8707709976289488486540) (lf 94566456148012) (lf 7969840207837843128358) (lf 8707709976289488486540)) (node (lf 121510062301381) (lf 8053850196) (lf 121510062301381) (lf 121510062301381)) (node (lf 958547) (lf 6124985642184786214924) (lf 958547) (lf 958547))) (node (node (lf 118208171548823) (lf 5234933767) (lf 990895282181341206) (lf 118208171548823)) (node (lf 101716973740181) (lf 1035923578652573742) (lf 1044957171689521208) (lf 101716973740181)) (node (lf 119311441748119) (lf 1022418280012775438) (lf 119311441748119) (lf 119311441748119)) (node (lf 1720444884563640382) (lf 7674638245168773726220) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88521357582479) (lf 119853210615815) (lf 936853181466918938) (lf 88521357582479)) (node (lf 499765) (lf 1035926878798266420) (lf 499765) (lf 499765)) (node (lf 1585320401054597152) (lf 1022407286104293408) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391797) (lf 846754799297970190) (lf 3391797) (lf 3391797)))) (node (node (node (lf 335879) (lf 3539315) (lf 972858889278275604) (lf 335879)) (node (lf 11879653543) (lf 918821193455861790) (lf 7969930276531855818784) (lf 11879653543)) (node (lf 1035937878814244998) (lf 1035940071326990412) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958115) (lf 1022425979815510078) (lf 1958115) (lf 1958115))) (node (node (lf 783713206178758790) (lf 1035922479140667399) (lf 122060555845652) (lf 783713206178758790)) (node (lf 131403519221903) (lf 963864884029325356) (lf 7231952435987167510576) (lf 131403519221903)) (node (lf 44535523106831) (lf 1026940568519573594) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023635) (lf 6936651388628737638412) (lf 2023635) (lf 2023635))) (node (node (lf 5972959257) (lf 102259816349703) (lf 999917874599100438) (lf 5972959257)) (node (lf 9002857885867424645268) (lf 1035923578652721198) (lf 999917877149237308) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 1022408384810631188) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326217) (lf 8560136003903971360780) (lf 3326217) (lf 3326217))) (node (node (lf 6509830175) (lf 125353252028516) (lf 122060286918682) (lf 6509830175)) (node (lf 69823216672799) (lf 6443089974) (lf 69823216672799) (lf 69823216672799)) (node (lf 107598678076771388835266596) (lf 1022418281489170468) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309887) (lf 7305631307199385174030) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1187973) (lf 3383707) (lf 6493992585651732906004) (lf 1187973)) (node (lf 11745468587) (lf 981871588641816606) (lf 990888686051000356) (lf 11745468587)) (node (lf 14027399367) (lf 1035940072937799756) (lf 14027399367) (lf 14027399367)) (node (lf 7315497005) (lf 124809469542470) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715085) (lf 1026916381478387758) (lf 6789122477532624715798) (lf 10805715085)) (node (lf 11215841098488869093392) (lf 1026915281094344748) (lf 7969849220534656024624) (lf 11215841098488869093392)) (node (lf 14027432137) (lf 1035953267077333092) (lf 14027432137) (lf 14027432137)) (node (lf 7852564565) (lf 122055186137100) (lf 7852564565) (lf 7852564565))) (node (node (lf 6107127827) (lf 102263642062906) (lf 846766893925957658) (lf 6107127827)) (node (lf 66524279119913) (lf 837768492375031860) (lf 8560226106682844512324) (lf 66524279119913)) (node (lf 14564376776) (lf 1022407285433204758) (lf 14564376776) (lf 14564376776)) (node (lf 3277079) (lf 5534689832924518449166) (lf 3277079) (lf 3277079))) (node (node (lf 1351717) (lf 774706000950558750) (lf 7969741125347505913888) (lf 1351717)) (node (lf 1564833) (lf 119854821228598) (lf 1564833) (lf 1564833)) (node (lf 108203214755541699262988326) (lf 1022425978204897318) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3457357) (lf 6936768483318561112078) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 990888684574605326) (lf 548869)) (node (lf 55528894341157) (lf 774706003769131038) (lf 6936768493214165762080) (lf 55528894341157)) (node (lf 1548449) (lf 8456503350) (lf 1548449) (lf 1548449)) (node (lf 135805324288167) (lf 1022418282294476848) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1384593) (lf 8926117895) (lf 7674584206371291693076) (lf 1384593)) (node (lf 12550791339) (lf 1026907584512950302) (lf 7674674287159932289060) (lf 12550791339)) (node (lf 15638012101) (lf 8053751886) (lf 15638012101) (lf 15638012101)) (node (lf 15906676909) (lf 1044959922079203408) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027202705) (lf 95666438127662) (lf 7674566193072293806102) (lf 14027202705)) (node (lf 11879702697) (lf 6862999539014284247086) (lf 7674737344151785357360) (lf 11879702697)) (node (lf 6107603027) (lf 1022398488668962828) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 6789122472035066576908) (lf 2023543) (lf 2023543))) (node (node (lf 2214813717) (lf 112159112200268) (lf 828753594659684378) (lf 2214813717)) (node (lf 11511308765289616048152) (lf 837768494790950964) (lf 8560262136579375169606) (lf 11511308765289616048152)) (node (lf 14564262040) (lf 1022420479572934678) (lf 14564262040) (lf 14564262040)) (node (lf 3277083) (lf 6493920524759159963662) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597575) (lf 3490139) (lf 999903580410855438) (lf 1597575)) (node (lf 1368103) (lf 6862999530218191224862) (lf 8560118000500578123808) (lf 1368103)) (node (lf 55531042054213) (lf 102262635085882) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738601) (lf 1022420481854636088) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1155085) (lf 86870478979102) (lf 7010591491709087449108) (lf 1155085)) (node (lf 103915460059277) (lf 8412526040109193527340) (lf 6936768496512700645414) (lf 103915460059277)) (node (lf 44535388872717) (lf 8456699982) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906709713) (lf 6936615359831718608908) (lf 15906709713) (lf 15906709713))) (node (node (lf 83572884127876) (lf 1035926877187244037) (lf 7674638250666331865110) (lf 83572884127876)) (node (lf 12550824083) (lf 837765193840148526) (lf 7674701319752812838968) (lf 12550824083)) (node (lf 12544308436063486623764) (lf 138003474382860) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13872496543863466164280) (lf 6494001588452941152268) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 18144022454287) (lf 6443139077) (lf 855785088431357978) (lf 18144022454287)) (node (lf 1126004373065261226) (lf 963869284760207412) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1810650) (lf 103360737280026) (lf 1810650) (lf 1810650)) (node (lf 3260711) (lf 7010438366023221690382) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1105927) (lf 3211625) (lf 7969669061156398088212) (lf 1105927)) (node (lf 2751782949) (lf 1035914782559354910) (lf 7305793446681575456800) (lf 2751782949)) (node (lf 56630151028807) (lf 102262635233338) (lf 56630151028807) (lf 56630151028807)) (node (lf 909387) (lf 936852083230507068) (lf 909387) (lf 909387))) (node (node (lf 43433863667727) (lf 837764097616855084) (lf 7969849205141493235732) (lf 43433863667727)) (node (lf 26941189316623) (lf 837764095133827116) (lf 990896382766727206) (lf 26941189316623)) (node (lf 130306155323533) (lf 126452293746772) (lf 130306155323533) (lf 130306155323533)) (node (lf 811091) (lf 7231790286609372577804) (lf 811091) (lf 811091))) (node (node (lf 963857191877664902) (lf 125351036895237) (lf 990896381692985366) (lf 963857191877664902)) (node (lf 103916265447573) (lf 1026916379263664174) (lf 999903583497863228) (lf 103916265447573)) (node (lf 119311441649815) (lf 1022425976594284558) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195139) (lf 7010591487311040937996) (lf 3195139) (lf 3195139))) (node (node (lf 122608365609119) (lf 126452897726560) (lf 972885277557686298) (lf 122608365609119)) (node (lf 12685058221) (lf 963872580610506806) (lf 12685058221) (lf 12685058221)) (node (lf 843875) (lf 1022420480244023328) (lf 843875) (lf 843875)) (node (lf 3211577) (lf 972855590743392270) (lf 3211577) (lf 3211577)))) (node (node (node (lf 335889) (lf 3449251) (lf 6125039689778361270292) (lf 335889)) (node (lf 15637749925) (lf 86869472296990) (lf 8560262115688654241824) (lf 15637749925)) (node (lf 4899528773) (lf 1035940071327039564) (lf 4899528773) (lf 4899528773)) (node (lf 1859755) (lf 124809335259198) (lf 1859755) (lf 1859755))) (node (node (lf 5435957263) (lf 95666437537838) (lf 828744798566563862) (lf 5435957263)) (node (lf 131403384938639) (lf 963864884700430380) (lf 7010609521500759752752) (lf 131403384938639)) (node (lf 12322920481182758551566) (lf 1026940569861783642) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1859763) (lf 720652908340920332) (lf 1859763) (lf 1859763))) (node (node (lf 14563877015) (lf 102261024309255) (lf 828750296124751898) (lf 14563877015)) (node (lf 31339772698647) (lf 1026916381008625710) (lf 990906279982137406) (lf 31339772698647)) (node (lf 53332287348821) (lf 1022421578950361108) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244303) (lf 7305793435686459179020) (lf 3244303) (lf 3244303))) (node (node (lf 10805829777) (lf 125353386295396) (lf 6493992592248802672672) (lf 10805829777)) (node (lf 12819325087) (lf 6443139126) (lf 12819325087) (lf 12819325087)) (node (lf 128108474179749) (lf 1022431475628900388) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227973) (lf 8560009904213916385294) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3375445) (lf 7305739393590442262542) (lf 155659)) (node (lf 99517413499043) (lf 774706005782396958) (lf 7674638256163890004000) (lf 99517413499043)) (node (lf 1450145) (lf 126452293746742) (lf 1450145) (lf 1450145)) (node (lf 9076870068535266394310) (lf 1022421580829409328) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1646761) (lf 783713199668314117) (lf 6789149498030877360148) (lf 1646761)) (node (lf 6862972516324592599178) (lf 783720896786710572) (lf 7010609514903689986084) (lf 6862972516324592599178)) (node (lf 8560262142083443769540) (lf 1035945568885194830) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927759) (lf 138003609223256) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812127763) (lf 837768495663366196) (lf 6789140491931134230550) (lf 1812127763)) (node (lf 1450157) (lf 837765192095285294) (lf 8560226095687728234544) (lf 1450157)) (node (lf 5839151171) (lf 1022407284762116108) (lf 5839151171) (lf 5839151171)) (node (lf 8121147447) (lf 7674566187574735667212) (lf 8121147447) (lf 8121147447))) (node (node (lf 4093861909) (lf 112159246762060) (lf 972868784883023898) (lf 4093861909)) (node (lf 1531963) (lf 918833288083767348) (lf 122060556337232) (lf 1531963)) (node (lf 190221619118106) (lf 1022431474689376278) (lf 190221619118106) (lf 190221619118106)) (node (lf 3211553) (lf 7231790287708884205582) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335443) (lf 3408225) (lf 8560181040999756775438) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 8043591150937750011934) (lf 7674692299359418548256) (lf 88858040197222780681601030)) (node (lf 97926681115941660810297348) (lf 1026922976333430842) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757233557544) (lf 1022425979412856888) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 81000834017446539126980612) (lf 1035914782559158279) (lf 990893083023835156) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 94563234922540) (lf 6936804525309719674918) (lf 103915460010125)) (node (lf 12249124497688531337228) (lf 117655797940308) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15906513073) (lf 7674485122781442850828) (lf 15906513073) (lf 15906513073))) (node (node (lf 1237015) (lf 98964973010996) (lf 7674674279463350894614) (lf 1237015)) (node (lf 33538930286613) (lf 837765196658720814) (lf 990899682509619256) (lf 33538930286613)) (node (lf 1761367) (lf 1022398488803180558) (lf 1761367) (lf 1761367)) (node (lf 2056379) (lf 7231871351402665394188) (lf 2056379) (lf 2056379))) (node (node (lf 34636831121423) (lf 125353251864660) (lf 122058139172890) (lf 34636831121423)) (node (lf 4094124085) (lf 1026919677798645812) (lf 4094124085) (lf 4094124085)) (node (lf 14967062742) (lf 124807857881114) (lf 14967062742) (lf 14967062742)) (node (lf 3359023) (lf 7969669057857863204878) (lf 3359023) (lf 3359023)))) (node (node (node (lf 581639) (lf 3359083) (lf 792714901499101204) (lf 581639)) (node (lf 3288670245) (lf 837756397344473118) (lf 999906880153747488) (lf 3288670245)) (node (lf 98531217821732469624815622) (lf 1026922978078392378) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 614443) (lf 120958896332860) (lf 614443) (lf 614443))) (node (node (lf 81605370723245044590043142) (lf 94566926155820) (lf 999907978860085268) (lf 81605370723245044590043142)) (node (lf 91277957943850287122169870) (lf 7896125292435443646508) (lf 999913477626265638) (lf 91277957943850287122169870)) (node (lf 130306960629901) (lf 1035945568885276758) (lf 130306960629901) (lf 130306960629901)) (node (lf 2023669) (lf 999880490532110348) (lf 2023669) (lf 2023669))) (node (node (lf 2214797335) (lf 8926462006) (lf 7674737329858134196246) (lf 2214797335)) (node (lf 103915996881045) (lf 963865985822670894) (lf 990899682778054716) (lf 103915996881045)) (node (lf 118211661586583) (lf 138003474399246) (lf 118211661586583) (lf 118211661586583)) (node (lf 3514795) (lf 990893082486964236) (lf 3514795) (lf 3514795))) (node (node (lf 122608365592719) (lf 9060679776) (lf 120959567183898) (lf 122608365592719)) (node (lf 34638576148511) (lf 102262634922038) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892579) (lf 1022431475360464928) (lf 1892579) (lf 1892579)) (node (lf 3326265) (lf 6051252710184853962766) (lf 3326265) (lf 3326265)))) (node (node (node (lf 598057) (lf 3391869) (lf 7010483405318030360596) (lf 598057)) (node (lf 8560118009301034123428) (lf 1026907583170641950) (lf 6789149506826970382372) (lf 8560118009301034123428)) (node (lf 5436416069) (lf 963882478497087564) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023323630321834) (lf 1022431477776384068) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288604689) (lf 918829990555516974) (lf 891795194289274902) (lf 3288604689)) (node (lf 8781442908838841073806) (lf 981879283209945132) (lf 7969840213335401267248) (lf 8781442908838841073806)) (node (lf 53331750412361) (lf 1035953265466703968) (lf 53331750412361) (lf 53331750412361)) (node (lf 991349) (lf 828739301008424972) (lf 991349) (lf 991349))) (node (node (lf 12416458905) (lf 1026922976333217799) (lf 891800691847462938) (lf 12416458905)) (node (lf 93696104730988573316399126) (lf 98962489393204) (lf 122060556189758) (lf 93696104730988573316399126)) (node (lf 66526963769429) (lf 1022431474555158548) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195157) (lf 999907978323214348) (lf 3195157) (lf 3195157))) (node (node (lf 11208532131) (lf 126452293746695) (lf 7969732118148251156512) (lf 11208532131)) (node (lf 12819341473) (lf 117654187327542) (lf 12819341473) (lf 12819341473)) (node (lf 8707908163813707907236) (lf 1044959919126413348) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162439) (lf 6936723447322287325198) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 7674692289463813898254) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 783713201815928862) (lf 8560081971703559094304) (lf 125905692598437)) (node (lf 5570601027) (lf 8412634134196832010298) (lf 5570601027) (lf 5570601027)) (node (lf 9076870067985174806694) (lf 972874283179769904) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812045835) (lf 86865042718727) (lf 6789194534027151147028) (lf 1812045835)) (node (lf 26941055082509) (lf 783720901215895596) (lf 8560136017098110894116) (lf 26941055082509)) (node (lf 6107553867) (lf 119855223881806) (lf 6107553867) (lf 6107553867)) (node (lf 7449731119) (lf 127558584336488) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 98964972617780) (lf 6936723451720333836310) (lf 12013723795)) (node (lf 3691421747) (lf 963865983540707374) (lf 1044956071641022512) (lf 3691421747)) (node (lf 14430134419) (lf 846753702403866636) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 8560009903114404757516) (lf 7986798679) (lf 7986798679))) (node (node (lf 4093911053) (lf 119852807864327) (lf 828759092217905178) (lf 4093911053)) (node (lf 11584834534455804051482) (lf 98964100202548) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122610245066955) (lf 124809469149206) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178789) (lf 999880490666328078) (lf 3178789) (lf 3178789)))) (node (node (node (lf 106501) (lf 3514795) (lf 122060555796494) (lf 106501)) (node (lf 127005338443943) (lf 810734802801426462) (lf 8560136014899087638560) (lf 127005338443943)) (node (lf 125907840344261) (lf 963872581281824826) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241481) (lf 138003474743352) (lf 15638241481) (lf 15638241481))) (node (node (lf 918813498284261508) (lf 86870345105438) (lf 7231970434992514236436) (lf 918813498284261508)) (node (lf 6936768500368374268044) (lf 94564442882092) (lf 8560118003799113007142) (lf 6936768500368374268044)) (node (lf 121509793849541) (lf 119855223881812) (lf 121509793849541) (lf 121509793849541)) (node (lf 1712305) (lf 666609712409772044) (lf 1712305) (lf 1712305))) (node (node (lf 84023517546404981246148614) (lf 112155286749189) (lf 7010609507207108591638) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337364) (lf 963865983540903982) (lf 990910677626060856) (lf 93091568025198314593337364)) (node (lf 12618104419557713690646) (lf 1022407284896333838) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 25502253116) (lf 6789194529629104635916) (lf 25502253116) (lf 25502253116))) (node (node (lf 34636696838159) (lf 8926511188) (lf 120958896013338) (lf 34636696838159)) (node (lf 499771) (lf 1026919679140855860) (lf 499771) (lf 499771)) (node (lf 122610177982622) (lf 16846127130) (lf 122610177982622) (lf 122610177982622)) (node (lf 3260721) (lf 747675606019424270) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1630343) (lf 3359091) (lf 882786895388688404) (lf 1630343)) (node (lf 7046832169) (lf 8412553054010376405022) (lf 990900780410650656) (lf 7046832169)) (node (lf 127008023060679) (lf 963882476215320652) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056429) (lf 1044938474623098940) (lf 2056429) (lf 2056429))) (node (node (lf 711647915559436422) (lf 1026915279751708679) (lf 8560226080294565445652) (lf 711647915559436422)) (node (lf 105015240155303) (lf 94564443078700) (lf 1044957170481561638) (lf 105015240155303)) (node (lf 8707854107422429315212) (lf 1026938371241181270) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007219) (lf 6051207673089068548108) (lf 2007219) (lf 2007219))) (node (node (lf 3825410069) (lf 8456159239) (lf 990906277297782806) (lf 3825410069)) (node (lf 9002857885867424759956) (lf 981880384332185646) (lf 990906279847919676) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 124804502077460) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227913) (lf 7969840193544191967244) (lf 3227913) (lf 3227913))) (node (node (lf 999903581619609742) (lf 1035953265466703877) (lf 122059749982234) (lf 999903581619609742)) (node (lf 69823216705567) (lf 112158642372662) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731139018789) (lf 138003608764448) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506491) (lf 6936696425724523053070) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253511) (lf 3506557) (lf 990879888884105236) (lf 1253511)) (node (lf 3959808043) (lf 963857189729648670) (lf 6789194542823244169252) (lf 3959808043)) (node (lf 7047094345) (lf 112158239883340) (lf 7047094345) (lf 7047094345)) (node (lf 7315693613) (lf 1044959921273897028) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715087) (lf 981880385204600878) (lf 122055857225750) (lf 10805715087)) (node (lf 1450033) (lf 1035922479141093420) (lf 7231979457584931782704) (lf 1450033)) (node (lf 12396576851988690042896) (lf 126452293746784) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958565) (lf 936825693675929612) (lf 958565) (lf 958565))) (node (node (lf 3959676955) (lf 102262634921989) (lf 122056528363546) (lf 3959676955)) (node (lf 66524279136309) (lf 98964502659124) (lf 8560181070686570725444) (lf 66524279136309)) (node (lf 103971162662587912732344344) (lf 1044959918052671508) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3162391) (lf 990910674673270796) (lf 3162391) (lf 3162391))) (node (node (lf 12013854883) (lf 8456699911) (lf 6789149504627947126816) (lf 12013854883)) (node (lf 1564857) (lf 117656200593462) (lf 1564857) (lf 1564857)) (node (lf 57731273252903) (lf 1022420480646676518) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293511) (lf 990883187016384526) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3342681) (lf 8560136005003482988558) (lf 1597573)) (node (lf 8412490009117514285188) (lf 8412499010814847860766) (lf 7674674284960909033504) (lf 8412490009117514285188)) (node (lf 13624729795) (lf 963872580610670650) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498665) (lf 124809469362224) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13624254603) (lf 918821194462494750) (lf 7969786154746709934100) (lf 13624254603)) (node (lf 90673421238057828838834188) (lf 810742496161595436) (lf 990906278237306916) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 125352379449422) (lf 13758980235) (lf 13758980235)) (node (lf 1958121) (lf 639588114645499916) (lf 1958121) (lf 1958121))) (node (node (lf 5704425491) (lf 963869285229969460) (lf 999890386807996438) (lf 5704425491)) (node (lf 12550840499) (lf 95665565122606) (lf 7969840217733447778360) (lf 12550840499)) (node (lf 48933972369429) (lf 1022425976460066828) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577773782) (lf 7231862344203410636812) (lf 16577773782) (lf 16577773782))) (node (node (lf 1279055281267048460) (lf 9060679758) (lf 972874282441244698) (lf 1279055281267048460)) (node (lf 105016045559979) (lf 98964100251700) (lf 105016045559979) (lf 105016045559979)) (node (lf 1126020867820241098) (lf 124805575901210) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3309861) (lf 6124994650483552600078) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1155205) (lf 3408231) (lf 6124994653782087483412) (lf 1155205)) (node (lf 1035920284480454790) (lf 963857187447685150) (lf 7969849211738563002400) (lf 1035920284480454790)) (node (lf 1026932878448541828) (lf 981886979791339578) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 893027) (lf 882808887701962812) (lf 893027) (lf 893027))) (node (node (lf 1171471) (lf 810742494416699397) (lf 999902481301864468) (lf 1171471)) (node (lf 8707709974640019669132) (lf 837764093925867564) (lf 990895283255083046) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 8456503380) (lf 130306155323589) (lf 130306155323589)) (node (lf 958515) (lf 6493920523659648335884) (lf 958515) (lf 958515))) (node (node (lf 118208171532435) (lf 9060335670) (lf 999902481436082198) (lf 118208171532435)) (node (lf 103915996995749) (lf 95665565319214) (lf 7305766440476973973564) (lf 103915996995749)) (node (lf 122610110881991) (lf 846754801915494414) (lf 122610110881991) (lf 122610110881991)) (node (lf 210015244697662) (lf 7969786150348663422988) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 105014166282391) (lf 1035947767908483077) (lf 972881979022753818) (lf 105014166282391)) (node (lf 499757) (lf 98964503199796) (lf 499757) (lf 499757)) (node (lf 193520556769312) (lf 1022408385615937568) (lf 193520556769312) (lf 193520556769312)) (node (lf 3424565) (lf 855761998686928910) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598023) (lf 3252619) (lf 120956211380244) (lf 598023)) (node (lf 12416524455) (lf 918821193858514974) (lf 990906277968871456) (lf 12416524455)) (node (lf 8486466154191170060422) (lf 112158239735884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056431) (lf 1022431477373730878) (lf 2056431) (lf 2056431))) (node (node (lf 1187857) (lf 94566926450732) (lf 1044956069761974292) (lf 1187857)) (node (lf 105015105904807) (lf 94564443127852) (lf 7305739412282139934768) (lf 105015105904807)) (node (lf 61028331806735) (lf 1035947767908532314) (lf 61028331806735) (lf 61028331806735)) (node (lf 2023603) (lf 7010438364923710062604) (lf 2023603) (lf 2023603))) (node (node (lf 5973155865) (lf 102263641718842) (lf 122060555862038) (lf 5973155865)) (node (lf 34638441930803) (lf 95665565466670) (lf 122060556173372) (lf 34638441930803)) (node (lf 9076770979996205891734) (lf 1022413882368851988) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195149) (lf 7674701295563557027852) (lf 3195149) (lf 3195149))) (node (node (lf 6509830169) (lf 125352379449351) (lf 14899970074) (lf 6509830169)) (node (lf 69823216607263) (lf 125351037091894) (lf 69823216607263) (lf 69823216607263)) (node (lf 130307766132933) (lf 846766896543399972) (lf 130307766132933) (lf 130307766132933)) (node (lf 3350935) (lf 7674566188674247294990) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253509) (lf 3408255) (lf 6789140490831622602772) (lf 1253509)) (node (lf 11611234467) (lf 1026907583170740254) (lf 999895885305741348) (lf 11611234467)) (node (lf 14564270279) (lf 112158642733132) (lf 14564270279) (lf 14564270279)) (node (lf 1941733) (lf 138003609075782) (lf 1941733) (lf 1941733))) (node (node (lf 11879456909) (lf 1035923578652311557) (lf 6936696430122569564182) (lf 11879456909)) (node (lf 1369121227842846736) (lf 1026915281496997932) (lf 990896383437815856) (lf 1369121227842846736)) (node (lf 14027432081) (lf 125352782266468) (lf 14027432081) (lf 14027432081)) (node (lf 7852564533) (lf 1044912086343434252) (lf 7852564533) (lf 7852564533))) (node (node (lf 3959644171) (lf 102263507894330) (lf 972867685371379738) (lf 3959644171)) (node (lf 66524279119897) (lf 7896044232040197341236) (lf 990910678431367236) (lf 66524279119897)) (node (lf 119311374549144) (lf 1022408384944848918) (lf 119311374549144) (lf 119311374549144)) (node (lf 3293463) (lf 666610811921399822) (lf 3293463) (lf 3293463))) (node (node (lf 55528357404707) (lf 6862963501421172195358) (lf 990883188224344096) (lf 55528357404707)) (node (lf 12685090977) (lf 119855223881782) (lf 12685090977) (lf 12685090977)) (node (lf 108203214782563297027211302) (lf 124809335062566) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408207) (lf 7010555459613533536270) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 155655) (lf 3260753) (lf 999895883829346318) (lf 155655)) (node (lf 88253503491431971867082756) (lf 8412490003615593103390) (lf 7010555469509138186272) (lf 88253503491431971867082756)) (node (lf 12416589985) (lf 1035953265466703926) (lf 12416589985) (lf 12416589985)) (node (lf 128108608413863) (lf 846773493613166640) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1646737) (lf 8926511111) (lf 990882087907393556) (lf 1646737)) (node (lf 11745452171) (lf 1026907584915603486) (lf 7969822192339821985828) (lf 11745452171)) (node (lf 14564335817) (lf 8456405070) (lf 14564335817) (lf 14564335817)) (node (lf 15906480301) (lf 124809335472216) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 95665967710215) (lf 7969714098252183502870) (lf 1204243)) (node (lf 11879702673) (lf 810743596881182766) (lf 999907980739133488) (lf 11879702673)) (node (lf 5704933443) (lf 1022399588180606988) (lf 5704933443) (lf 5704933443)) (node (lf 8523817079) (lf 6936696424625011425292) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214813709) (lf 1026932871938015239) (lf 846767993437601818) (lf 2214813709)) (node (lf 12416622761) (lf 837768495193604148) (lf 122060556255302) (lf 12416622761)) (node (lf 1794139) (lf 1022421579084578838) (lf 1794139) (lf 1794139)) (node (lf 3490077) (lf 6789068429939049660430) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3539291) (lf 7305793436785970806798) (lf 1204363)) (node (lf 30239724216359) (lf 7527082316872943042590) (lf 7010609512704666730528) (lf 30239724216359)) (node (lf 55531042086981) (lf 102263037739066) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282128667113555558440) (lf 1022421581366280248) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3020005387) (lf 963857190736281630) (lf 7231952420594004721684) (lf 3020005387)) (node (lf 103915728511141) (lf 810742498980167724) (lf 990888686185218086) (lf 103915728511141)) (node (lf 12249124497688531386436) (lf 117654187327572) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906709681) (lf 7010402336126691033100) (lf 15906709681) (lf 15906709681))) (node (node (lf 810731505810817156) (lf 1035926879268028468) (lf 999895884366217238) (lf 810731505810817156)) (node (lf 837768498751226002) (lf 837765194645454894) (lf 7969849224932702535736) (lf 837768498751226002)) (node (lf 102762974708232082422267924) (lf 124809469067276) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13872496543863466033208) (lf 6789149493632830849036) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 34636831121435) (lf 8926265428) (lf 936849882931986458) (lf 34636831121435)) (node (lf 1126003273486450858) (lf 981883681256456244) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14832845004) (lf 124807186710554) (lf 14832845004) (lf 14832845004)) (node (lf 3309863) (lf 7231799294908138962958) (lf 3309863) (lf 3309863)))) (node (node (node (lf 122887) (lf 3228009) (lf 990874391325884436) (lf 122887)) (node (lf 3288670247) (lf 86869472100382) (lf 7674728328156437577760) (lf 3288670247)) (node (lf 56630687948871) (lf 102263037886522) (lf 56630687948871) (lf 56630687948871)) (node (lf 909355) (lf 1022431477239513148) (lf 909355) (lf 909355))) (node (node (lf 81604190059559036492267526) (lf 837764097751072812) (lf 990896381558767636) (lf 81604190059559036492267526)) (node (lf 34637904994319) (lf 8412553061706957799468) (lf 999903582021468198) (lf 34637904994319)) (node (lf 130306960629957) (lf 8456699988) (lf 130306960629957) (lf 130306960629957)) (node (lf 811059) (lf 7674512144379207122956) (lf 811059) (lf 811059))) (node (node (lf 963857191810515078) (lf 125353251864630) (lf 999903580947726358) (lf 963857191810515078)) (node (lf 101716973625493) (lf 95665565368366) (lf 8560145037491505184828) (lf 101716973625493)) (node (lf 135804250415255) (lf 1022431474152505358) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326211) (lf 7231952416195958210572) (lf 3326211) (lf 3326211))) (node (node (lf 105014031999119) (lf 8053850117) (lf 120959432949786) (lf 105014031999119)) (node (lf 103916332548268) (lf 981886979388424246) (lf 103916332548268) (lf 103916332548268)) (node (lf 811075) (lf 1022421579755667488) (lf 811075) (lf 811075)) (node (lf 3227961) (lf 120955808727054) (lf 3227961) (lf 3227961)))) (node (node (node (lf 598033) (lf 3187075) (lf 6493974571253223391252) (lf 598033)) (node (lf 12416589993) (lf 86869874950174) (lf 122060555943968) (lf 12416589993)) (node (lf 5436416071) (lf 112158239785036) (lf 5436416071) (lf 5436416071)) (node (lf 2056395) (lf 138003474792510) (lf 2056395) (lf 2056395))) (node (node (lf 2214731789) (lf 95666571755566) (lf 846759197344481302) (lf 2214731789)) (node (lf 131404458745999) (lf 8412679162496524402732) (lf 7231970450385677025328) (lf 131404458745999)) (node (lf 12322920480632667160590) (lf 1026940570264436826) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1728691) (lf 738667307118837772) (lf 1728691) (lf 1728691))) (node (node (lf 10805780629) (lf 102263641866298) (lf 846764694902669338) (lf 10805780629)) (node (lf 34638307680295) (lf 1035923580263383086) (lf 999913479236878398) (lf 34638307680295)) (node (lf 66526426882133) (lf 1022424877485293588) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 7969876222341210996748) (lf 3260687) (lf 3260687))) (node (node (lf 88521290481808) (lf 126451891093509) (lf 6789140497428692369440) (lf 88521290481808)) (node (lf 12819226783) (lf 125351037141046) (lf 12819226783) (lf 12819226783)) (node (lf 134705543946405) (lf 1022435873675477028) (lf 134705543946405) (lf 134705543946405)) (node (lf 3260741) (lf 7010501416418004992014) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286731) (lf 3424597) (lf 990893082621181966) (lf 286731)) (node (lf 125905692565667) (lf 6641611579735509680158) (lf 7969786161343779700768) (lf 125905692565667)) (node (lf 855787295642878112) (lf 8456699958) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 9076870068535266394278) (lf 1022424879364341808) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7379454317793767374980) (lf 783713205641134110) (lf 6936723450620822208532) (lf 7379454317793767374980)) (node (lf 1417261) (lf 6862972516317008347180) (lf 7674692301558441803812) (lf 1417261)) (node (lf 1663051) (lf 117655797940302) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 1044959922616074328) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 918833288956182580) (lf 7010501420816051503126) (lf 10134659219)) (node (lf 1450153) (lf 918829986595913774) (lf 990910677089189936) (lf 1450153)) (node (lf 102157552558725185994768402) (lf 1022408384273760268) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8523800679) (lf 7969714092754625363980) (lf 8523800679) (lf 8523800679))) (node (node (lf 4093861901) (lf 9060384846) (lf 120957419438106) (lf 4093861901)) (node (lf 34638710399003) (lf 918833288486420532) (lf 1044956073788506192) (lf 34638710399003)) (node (lf 1558295504352788506) (lf 1022435872735952918) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244321) (lf 7305577264003856629774) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3440993) (lf 990906276760911886) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 810734800788160542) (lf 7969840204539308245024) (lf 88859811084653856798556166)) (node (lf 97926681115943860034904068) (lf 1035930175722389562) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15638257893) (lf 1022431476971077688) (lf 15638257893) (lf 15638257893))) (node (node (lf 112711552835723) (lf 1035914784774340638) (lf 999900282278576148) (lf 112711552835723)) (node (lf 130304812884133) (lf 94563637575724) (lf 7010591501604692099110) (lf 130304812884133)) (node (lf 114912724082885) (lf 117656200593492) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908945) (lf 7969633027961332547596) (lf 1908945) (lf 1908945))) (node (node (lf 47832447049751) (lf 98964502642695) (lf 7969822184643240591382) (lf 47832447049751)) (node (lf 31339638464533) (lf 918829987938271278) (lf 990900782021263416) (lf 31339638464533)) (node (lf 48934106488855) (lf 1022399588314824718) (lf 48934106488855) (lf 48934106488855)) (node (lf 25502318700) (lf 7969741114352389636108) (lf 25502318700) (lf 25502318700))) (node (node (lf 17044242358287) (lf 126452763508820) (lf 855787287454646298) (lf 17044242358287)) (node (lf 4094124085) (lf 1035926877187604532) (lf 4094124085) (lf 4094124085)) (node (lf 122610177982622) (lf 124808529051674) (lf 122610177982622) (lf 122610177982622)) (node (lf 3457327) (lf 990874390923231246) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1171591) (lf 3457387) (lf 828743699054936084) (lf 1171591)) (node (lf 3825541157) (lf 837756397747126302) (lf 8560172043696106668064) (lf 3825541157)) (node (lf 98531217821735768226848774) (lf 1035930176930496570) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13355938164704931299370) (lf 124809335242812) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 96217938927759) (lf 981879285692973100) (lf 7969930269934786052116) (lf 96217938927759)) (node (lf 91277957943849737030778894) (lf 918828888426643500) (lf 990910676418101286) (lf 91277957943849737030778894)) (node (lf 8707854109071898132676) (lf 117655798022230) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056437) (lf 8559955859918876213260) (lf 2056437) (lf 2056437))) (node (node (lf 3825410071) (lf 8053506055) (lf 7969885235038023893014) (lf 3825410071)) (node (lf 134702322458773) (lf 963865986225324078) (lf 999906882032795708) (lf 134702322458773)) (node (lf 135804653068487) (lf 124809469083662) (lf 135804653068487) (lf 135804653068487)) (node (lf 3383707) (lf 999900281741705228) (lf 3383707) (lf 3383707))) (node (node (lf 855771900802154638) (lf 8456503301) (lf 122059078811674) (lf 855771900802154638)) (node (lf 69823216705591) (lf 102263037575222) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859779) (lf 1022435873407041568) (lf 1859779) (lf 1859779)) (node (lf 3359035) (lf 6125039686479826386958) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605869320014184452) (lf 3416479) (lf 7231844334202947633172) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 86869472346142) (lf 6936723459416915230756) (lf 1400875)) (node (lf 5973286981) (lf 963882478899740748) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 1022435875822960708) (lf 1941613) (lf 1941613))) (node (node (lf 5436088337) (lf 95666437734446) (lf 936831191234068502) (lf 5436088337)) (node (lf 8781505959783715651726) (lf 8412697176895033917484) (lf 990895283926171696) (lf 8781505959783715651726)) (node (lf 53331750412305) (lf 125352379449440) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121131109) (lf 846753699786342412) (lf 8121131109) (lf 8121131109))) (node (node (lf 14563942553) (lf 1026922978682372154) (lf 936836688792256538) (lf 14563942553)) (node (lf 1515577) (lf 1026919677798301748) (lf 7674737355146901635140) (lf 1515577)) (node (lf 53332287332377) (lf 124809334915092) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227925) (lf 7969930265536739541004) (lf 3227925) (lf 3227925))) (node (node (lf 11476967587) (lf 126452897923174) (lf 990882088712699936) (lf 11476967587)) (node (lf 1564861) (lf 1026938369496236086) (lf 1564861) (lf 1564861)) (node (lf 9003056068993060733092) (lf 1022413883576811558) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211591) (lf 7305658328797149446158) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 7969840194643703595022) (lf 1138821)) (node (lf 125906229469349) (lf 783713202218582046) (lf 6936804522011184791584) (lf 125906229469349)) (node (lf 13356277955) (lf 918836586618650682) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 1022435874480783408) (lf 1908841) (lf 1908841))) (node (node (lf 1812062219) (lf 86870478733342) (lf 6936768486617095995412) (lf 1812062219)) (node (lf 33538393350157) (lf 783720901618548780) (lf 990896382632509476) (lf 33538393350157)) (node (lf 5302214667) (lf 125351037239374) (lf 5302214667) (lf 5302214667)) (node (lf 1958119) (lf 138004280344680) (lf 1958119) (lf 1958119))) (node (node (lf 14161207443) (lf 98961281417223) (lf 7305658333195195957270) (lf 14161207443)) (node (lf 3959857203) (lf 981880382318624814) (lf 1044957171152650288) (lf 3959857203)) (node (lf 14698569923) (lf 1022420478901846028) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 6789140486433576091660) (lf 7986798647) (lf 7986798647))) (node (node (lf 4093812749) (lf 125351037091847) (lf 846773490995822618) (lf 4093812749)) (node (lf 11584834534455803985946) (lf 98964502855732) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 9224371956933029675210) (lf 138003608682518) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195173) (lf 675618011176157198) (lf 3195173) (lf 3195173)))) (node (node (node (lf 172037) (lf 3424613) (lf 1044957168870948878) (lf 172037)) (node (lf 127005338427555) (lf 837756396002263070) (lf 7231979448788838760480) (lf 127005338427555)) (node (lf 918844288368394372) (lf 8412679170193105797178) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638241449) (lf 1044959920468590648) (lf 15638241449) (lf 15638241449))) (node (node (lf 7527046280383705464964) (lf 86869874556935) (lf 7674692292762348781588) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 1026915279751790636) (lf 7010609516003201613862) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 125351037239380) (lf 112713566560397) (lf 112713566560397)) (node (lf 1071986469257216176) (lf 5903624713299868942348) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 84023517546408279848181766) (lf 112159112134710) (lf 7674692293861860409366) (lf 84023517546408279848181766)) (node (lf 93091568025196665124454420) (lf 981880382318821422) (lf 999917876880801848) (lf 93091568025196665124454420)) (node (lf 12618104419007622332438) (lf 1022408384407977998) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 208914994790460) (lf 6936768482219049484300) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10551816850933027127310) (lf 117655797940229) (lf 122058407641114) (lf 10551816850933027127310)) (node (lf 4094074925) (lf 1026919679543509044) (lf 4094074925) (lf 4094074925)) (node (lf 53332287299617) (lf 16846143514) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309873) (lf 792711602964217870) (lf 3309873) (lf 3309873)))) (node (node (node (lf 139271) (lf 3391859) (lf 891794094777647124) (lf 139271)) (node (lf 7046897705) (lf 837756400163045406) (lf 999907979665391648) (lf 7046897705)) (node (lf 127008023044291) (lf 981896874993238092) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941707) (lf 1044959920737026108) (lf 1941707) (lf 1941707))) (node (node (lf 783705509597364358) (lf 1026915282100977708) (lf 990910675210141716) (lf 783705509597364358)) (node (lf 97318524477583) (lf 1026915279751987244) (lf 6936804530807277813808) (lf 97318524477583)) (node (lf 44535523139655) (lf 1035945570495938646) (lf 44535523139655) (lf 44535523139655)) (node (lf 2056439) (lf 6124994649384040972300) (lf 2056439) (lf 2056439))) (node (node (lf 5972893717) (lf 9060728886) (lf 999913476552523798) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 981880384734838830) (lf 999913479102660668) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 1022405086275698708) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260681) (lf 990895281510252556) (lf 3260681) (lf 3260681))) (node (node (lf 999903581552427150) (lf 1035953267547095140) (lf 1044949469739221018) (lf 999903581552427150)) (node (lf 34638307647519) (lf 5637783606) (lf 34638307647519) (lf 34638307647519)) (node (lf 107598678076773038304280644) (lf 1044959918857977888) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522875) (lf 7010483402019495477262) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384583) (lf 3539325) (lf 999887088138846228) (lf 1384583)) (node (lf 3959775267) (lf 981871586628550686) (lf 6936768495413189017636) (lf 3959775267)) (node (lf 7047159881) (lf 112158642536524) (lf 7047159881) (lf 7047159881)) (node (lf 893005) (lf 1022435875957178438) (lf 893005) (lf 893005))) (node (node (lf 11879456911) (lf 981880385338818606) (lf 6125039690877872898070) (lf 11879456911)) (node (lf 11215841098488869093392) (lf 94566053838892) (lf 7305766433879904206896) (lf 11215841098488869093392)) (node (lf 12396644407632502259728) (lf 8456700000) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958549) (lf 972854491231764492) (lf 958549) (lf 958549))) (node (node (lf 6107160603) (lf 102263507845178) (lf 1044923081459761178) (lf 6107160603)) (node (lf 66524279136297) (lf 7527109350565335220276) (lf 7969930296323065118788) (lf 66524279136297)) (node (lf 103972048106303450790821912) (lf 124804636295190) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3211543) (lf 999917873928011788) (lf 3211543) (lf 3211543))) (node (node (lf 12013887651) (lf 6420241643651337650206) (lf 6936723457217891975200) (lf 12013887651)) (node (lf 12819243169) (lf 119853210615862) (lf 12819243169) (lf 12819243169)) (node (lf 108203214782563847118798918) (lf 1022421580158320678) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342663) (lf 999890386271125518) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 7674701296663068655630) (lf 1138823)) (node (lf 8412526037914533249156) (lf 783713204634501150) (lf 7969822190140798730272) (lf 8412526037914533249156)) (node (lf 14161600707) (lf 102261024473146) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755017) (lf 138003608895536) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476787339) (lf 86866653331463) (lf 990888684977258516) (lf 11476787339)) (node (lf 97318390292621) (lf 810742496564248620) (lf 990910676283883556) (lf 97318390292621)) (node (lf 14698504387) (lf 125352782102606) (lf 14698504387) (lf 14698504387)) (node (lf 1958097) (lf 5903597691702104670220) (lf 1958097) (lf 1958097))) (node (node (lf 5704687637) (lf 981883683739484212) (lf 6789194535126662774806) (lf 5704687637)) (node (lf 12148170915) (lf 95665967775790) (lf 990895284463042616) (lf 12148170915)) (node (lf 48933972254741) (lf 1022431474018287628) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528305946681) (lf 7674584201973245181964) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1279055281669701644) (lf 8456355847) (lf 120958090608666) (lf 1279055281669701644)) (node (lf 105015911276715) (lf 98964502904884) (lf 105015911276715) (lf 105015911276715)) (node (lf 1126021967331868874) (lf 124805710135322) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162407) (lf 6493929531958414721038) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1220741) (lf 3424615) (lf 6789077440436839301140) (lf 1220741)) (node (lf 1035923583082487942) (lf 981871586225602590) (lf 990896382364074016) (lf 1035923583082487942)) (node (lf 1026932878649892996) (lf 981886981804605498) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 893003) (lf 1022424880169648188) (lf 893003) (lf 893003))) (node (node (lf 25840603766799) (lf 810742499852582956) (lf 8560136008302017871892) (lf 25840603766799)) (node (lf 8707709976289488437388) (lf 837764094328520748) (lf 8560136018197622521894) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 1035953265466703956) (lf 114912724033677) (lf 114912724033677)) (node (lf 974947) (lf 6789068428839538032652) (lf 974947) (lf 974947))) (node (node (lf 711652314142883974) (lf 8926167094) (lf 8560136009401529499670) (lf 711652314142883974)) (node (lf 103915996995733) (lf 95665967972398) (lf 7674701321951836094524) (lf 103915996995733)) (node (lf 135804653084887) (lf 1022420479036063758) (lf 135804653084887) (lf 135804653084887)) (node (lf 210015244632126) (lf 990888684440387596) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 122606352326807) (lf 119855693889626) (lf 120959030247450) (lf 122606352326807)) (node (lf 12685107381) (lf 918836583665713206) (lf 12685107381) (lf 12685107381)) (node (lf 193520556703776) (lf 1022413883174158368) (lf 193520556703776) (lf 193520556703776)) (node (lf 3522869) (lf 882783596853805070) (lf 3522869) (lf 3522869)))) (node (node (node (lf 204805) (lf 3375481) (lf 122055723008020) (lf 204805)) (node (lf 15637749927) (lf 86867056377886) (lf 8560226086891635212320) (lf 15637749927)) (node (lf 1035945575462789254) (lf 963882476215369804) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1958091) (lf 972881979761164350) (lf 1958091) (lf 1958091))) (node (node (lf 1140973581) (lf 94566926499884) (lf 720658405899059222) (lf 1140973581)) (node (lf 96218744414351) (lf 1026915279752036396) (lf 7674674293757002055728) (lf 96218744414351)) (node (lf 43435743043599) (lf 119854821277786) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056403) (lf 7969669056758351577100) (lf 2056403) (lf 2056403))) (node (node (lf 10268893333) (lf 102263507550266) (lf 1044957169407819798) (lf 10268893333)) (node (lf 31339772796951) (lf 95665968119854) (lf 1044957171957956668) (lf 31339772796951)) (node (lf 9076798002144061472918) (lf 1022418280415428628) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244301) (lf 7969849200743446724620) (lf 3244301) (lf 3244301))) (node (node (lf 6509830161) (lf 125352782102533) (lf 127558113624090) (lf 6509830161)) (node (lf 11732412989545260630046) (lf 126450682937398) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 130307766132901) (lf 1022420480512458788) (lf 130307766132901) (lf 130307766132901)) (node (lf 3547567) (lf 7969714093854136991758) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384581) (lf 3441023) (lf 6936714443421567451156) (lf 1384581)) (node (lf 12550774955) (lf 86869472444446) (lf 8560081973902582349860) (lf 12550774955)) (node (lf 15638012103) (lf 117653516222542) (lf 15638012103) (lf 15638012103)) (node (lf 1941709) (lf 1044959921408114758) (lf 1941709) (lf 1941709))) (node (node (lf 14026940557) (lf 95666438078510) (lf 7010483406417541988374) (lf 14026940557)) (node (lf 1369121227708629008) (lf 1035922480751755308) (lf 999903582692556848) (lf 1369121227708629008)) (node (lf 114912656949392) (lf 126452293894246) (lf 114912656949392) (lf 114912656949392)) (node (lf 7852433461) (lf 6051252709085342334988) (lf 7852433461) (lf 7852433461))) (node (node (lf 6107389979) (lf 102263642112058) (lf 120957285203994) (lf 6107389979)) (node (lf 11511025036863824265240) (lf 8043618184630142189620) (lf 8560262135479863541828) (lf 11511025036863824265240)) (node (lf 14564376728) (lf 1022413882503069718) (lf 14564376728) (lf 14564376728)) (node (lf 3326231) (lf 5903624714399380570126) (lf 3326231) (lf 3326231))) (node (node (lf 55528894275619) (lf 774706002561171486) (lf 999890387479085088) (lf 55528894275619)) (node (lf 1548473) (lf 125351037239350) (lf 1548473) (lf 1548473)) (node (lf 131407277777095) (lf 124809469280294) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440975) (lf 7305703364793423233038) (lf 3440975) (lf 3440975)))))))
set_option maxRecDepth 524288 in
private def p35801 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x534637a86710e61533e186827f05711eae42987aaa99b12549ce54cb8316366a9d4d16320ce062c781516184ea4ea2832d1611e02062c83254c9a30a42340c291f4a98f089417a82caa8431cc443cd42110f120064298800a98b1f3c783818b22cd1f3e0c281911ddd1cde39b87cea98709d41e58392a98300f402094bf860609ec15c47ad90f61eb2a5ec2051bbd52ee1228e02a9730b4c16c83a8907f1a5c30747ff907e21943ff483990a620e22fbc68b0bed52de0f0880710a21e423aac85d0eaa01ba27bc4f7100b2014037549f80de527c10354b58dea19c42e1835706aa07ec1d585d929671cc4a58c83710ca21c2437c163011d204e409877590ce1dd242bc86f10ae1b2a3b6c8690ed952be55483af159552b60848132a9571f1c3d954a990fe1f0643287c090b3219442c86ca8f7721bc3dd481790ba205a3b0c8670ec1200e40b885d0f1d1d7640188690eb9529e0b78101011d52961d983af117d528e081808ea943108c290549f8f2e1d4a3abc06f0eae2062a4ec06f09f220163aa885d1009279602380350126037c06382090eca1e6642e879893c327844f2808ea93705c404754998606525e34c82eea92b4e7437b863f0e5d524e288841f08b15246a3e859d0cda146428b828104fa00caa47c1db0b7d52361928323287d522e1e7945884ef09cc13b8206902321944085489820a023a3ebc7df0fad21064298840a84b0f3ca12548786320f341c9487990f21f3c39d94858d860e4aa41d3cf10d55176437882ca8531714a145457a8ae5172a40c70f0d161ce2a3fc0f701a951f633186e30b3951ee22385f6a87b20cca1e54798cf602ac9e2547781560ef47ab5475877a4d0aa39c485011d4e663969397074e4e641918325288551c63ab806ea72f1cb4335828905164e5a3e3c85d0f8d1f2e41487caa8df181c31c484f8e9e1ce2327c84f0c9d51b634c82eaa8831a6433654278e5a1b9c19183252882167a410c6f717391d263a4886c8e9f21e443e874f0e9221ac410942728d718fc39a54698e5a0a141f183a4a8cf0a14336546586460c94a1f866c903f21ec40f543d8b1a162c322943ca8c71cb414583a6a8c3021c04581e6a8bf0fec9b6545da8b22dcaa2dc6910e7d5166389873c906721e443e874f0e9221ac41094588e9b1d3441954598b1a162c31f86bb0e5d515e1ed8b72a89b1594298457f8cf2513439c457b8af6022c2bf54398e5a50e22afc72d286d15662af86db0ab15156349871307b21ceaa29c72f28a350b4a27c70f0d161cea2fec5c50bf95136a168734a897097c12c85eaa89317342e8823a909b1d3c426864e904b1d344125447a78e1cbc9dbc86b0e9e207c43c93b6a78f125434886b90d761ce49e38588a88b21bc41054438942510624f8032a87f127424c8032a78f4f1c410542ba85621faa1ec6c10e7150ee2e785d1006550e61f283a8a86f14442d5859ea86b1c4439c47fb90a61feaa19c25704a24a0aa18c68727f150be0fa8240a85b508443c542b90ca20faa14c4470bf91d063a0941f0595509e2c486bb0e65509618c8392a847207ca10c87b10d51ebe42987aea83f1ebc4298880a83b08e434d823ca837014c11c869b27bd1d5e428875686b7105c22d4351808209640f6821e85570d4436a835a816700f415580b2a83314442cc5417822604443745415863a0e82a09c15902ba3f7aa08c5390a7e1ba2a07d25124a6119c92d525188d211cc928540d807e05a4047540b8c0e11fc9f554098b9a1824336540783da087410d870106a950160f6821ca8070d541a8870104ca18e29ffc05527fd500691c846b2485496612d8259056d4916922846708ca491a922d25108da4912927d40124b21194927540188d611c492253ff883a11629fec1f305194fee23c847b099d4fe6396827f0cd94fde0b8848b27e5478e123824d23c54fd6123825524014fae02993eaa7e7014c12e808ea7e3094c1bf53ef84f61a1c9f6c49b0cd94fae11e803108b915262a785490dd14fa602a847f011d4f9e15693e2a7cb4f8c05a8687056d4f8e01e80b28f2f21a43cb53df84b24f7a9f0c3f3080e0ff497253df80a607b411e42d585aa014c12d823e8fdb219c3f647378e9e21ac39b53dd8f9e1f543a7874d10d620942c5858d0d7618fc39b53db87a203140db474b840a0edc3a553d98e260f6c3a053d78912023a9eac6f70e22140c9e9d3d30e6e21ac3a787cf10aa0e4c32586caa7a718f432086cb0726216443287d28ff30f949e047a9821e04a23a5c4270df602ac2e185db106e1d2c3d487f92756193425553d1810615f29e7c87b0f9d4f3618c871307364f2e9d7873aa7934ed42dc53c78e9221f29e2c4eb092212a29cad3950b3d4f0e27585bea7831cb413f83c107494eae33d93aaa77f0c741ac53bd89d615942dc45e98b9617a29ddc77910ba1d929dcc72b093616729dbc691092a1ce43608588a76b4e6c41553b3886600ca9d8c6f90cf20ee439853ad82ea4eb43a7886b0e661ae435e873d072a4ebe43e87d190de1f429d6c7cf10f20e54361873ca75702ac14e53a9862e0e4a9d3c81f10421d3c3a4886b10fa4e96397863b0e714e8e37686770e614e8618c8398a73f0c8c11e539d8a0a16229cdc87b10f10e8e39683a2a733167437383a6a72f16749cac5170a3200ca9c9c41d08c11386248844709c1) (ReplayFast.packedGroup 6 0xc741aa557588060baaab9c4e90b7d55c68ad81a920650abe157866caadf058409f55638d22516c275956309c955b63b68750aad7086434285f0a72b1bdca8194232729551e3839546aad34ed42de5567877a15fa428c3d510a1559613f83a0aac706b42df5561863a1ba2aafc86d0b79557623a8257100b201427a555b8e0e1bb42c455598ce21bd43975557813e036aaaac27f2a91554e04d93e2aaa3083415b554f8a0a551aaa6c6f70e221594aa5d5430b7955261df9414aa77106c21b551587c654522c4d3a70b1218fc322953aaa8f1bdca4a93a70b1221f4a9e55458ad216f2aa1c82d105655063a4939b274954fe9cd85892a7b191439c553b8e7254e643e95318e921cba309c60d0c26194434d944b2a6208e2a9bc7530fb6189aa9ad42d0e6154ce34d860caa6307b42f5552f882e1162a96d50309d6538ea718874aa571cc4a418394aa53097c11c552787761cc2a92c6f72a05548e21487dd00dd5486391951f9052217a21ac683086a17a2a8ec74910c1546e0b1813eaa331bbc30c8724aa2f0bbc17882830479545614283a0aa27505c093551181da543e3a9950d8f4e0bf2a48c6732921542e10c8352aa1319e43985495a88a1d24a4a55078e8a1d8a183c7750e8d0c161838305011d54160bb858caa0719dc39744e189d61382a80c67729c2508c39754ffa9060e5aa7dc0f901b153be08181e6a9cb14f42c154e38e9a16e2a70c50b09261622a6ac67928a5533e378856d0e4552e63a987a705fd52b633b9452a923109c2eb547b8ad21c8aa03c0f701b14f96138864ea79b105c22e53ad8e861d1a9cec5670e454e56249939c90f71cb4a7148698e565242433c04f29f521962e594e090c71cac9ca485d8082501a42dc03d27c921561eb94e490a71c54a3d4851876a4eb2425c3cf2799138634684e090931714a7748478e5a52e23e7c1930f9d20ee02494ac8bef17142fb48378d02535241ac681299d09de01c82768bf717142fd45d78b86175a105c0390415082601c8208840f00e4103442b807610aa214c03b085110b601d842c815b00d40564135809204d2099c049026504e60248138826f012409b4131809204c2090c0370241031e02380c68197011c06540c9808e0322066c047019908be025822e8463012c118422d809608b2217c03b085d08ce025823288970134225444d809a1132224c04d089111460268450889f013422745f98b8a17e23acc87b0eb120a643d883a8f1721ec3c547e790a21f9a3d2c8510f491e6e428879a8f6b21443da476790a21d9a403c851100d1fce42887f28fe3217442347e590ba1f923d1c85d0f451de642e87788edf21743b747df90ba1fc20f5c7df03d51efe3ef87be8f131f7c3c44787906a1e1a327c8530c9d207643288628f7b21943de480f90ca203a3f5c865106d1f763ee87ea90171f7442548098fba20723fbc7dd10111f8e3ee87f68fb720a442447b790521f6a3d3c8290f6d1e7e41487a68f3b20a43ce474590d21d123c9c8690fc51e0643487808a1f219c287474390ce1d0a3adc8670f3d1b2e42d86ca8eb32154365450f9016143a0f5c79303d501be3ad806e8ea71d6403747518ea601ba3a3c75100dd00563a380148e8b1d1400a54fd884e19cc37d84ab014a0af40fd85da8bb3170c2ec45db8b86176a3a5c67b0e9553ae02a94eaa9d3013ca74547f809e51fa41fc5cd107d524e02a9492a93309eca4c542f80a650baa0dc25928355076029941c816703f4059544b8b96512a1adc05506b550d63489434a86f1caca1b54198e565062a0ac72d2829501612c9404a817097ca05423980a608e211dc053047508f6029823c8483014c120445d80aa1172230c05508c1116e02a845a88b3015422c445f80aa117a9c9c055272508fe029823e843b010410e539f80a64e7a2cdc72b0b351666395859887531cb41d4459f8e56167a2cbc72b0b2d1676395859c817300f405c40b5807a02d20fcc5d103f110862e78420825300fc0944125807e049206bc04f01ad036e02780da8c2b173430a47a9807e1ea20a0c0510281050e0288142828f01440a3414580a2051206cc04f01b1034e02780d281ab013c06a40b7807a02da05dc03d0175049e01f8126827f014409f412b807e04aa2f5c5cb0bd517be2e585ee8c27173430946118b9a1842307c5cd0c1d18362e6860c8437010410d42238082088a10fc041043d088602082208873010c21c4437808610da21ec043087910ee021843a887f010c21f43a18e5a0e821d2c72d07490e9e39683a68bdb172c2f645f18b9617c2a76c04f29d9530634094c0a8fb1caca3e544980a651223a1c743002953ee069809f29f3028433654f79da640ec0c590dea9eb199414582890dd2144e2898515006553ce3328663014650eaa78d2a525ae0d9489054ef8d1617e2a76c0f929d153ae20e845aa9d3028406a54e7809e014c17654e58d2603149ec941fa83e0b3aa71c49b0b3d53862e88665043e0ae2272c49109d61392a6fd24b0baa47baa6ec18503223be2a6dd02526ce136c9b1516ba4723f5c26d923aa2033ecc74f818b1efd3f667ec9101035e45aaa6cd173221206bc7f054d7918622ec1e588c4a9a71714347871729ad51761e994d290db517443654d7845617e2a52c03d00820eaca6a94a5121a0ee446254d5861a0afaa69c6932841)) (q (ReplayFast.packedGroup 6 0x5c2e1b28d78ae1337b46ba832f1c6d5c1e0b4812aae0b0d44175570381fe13fab80c263043d3a2e6e08dbb065e355a73dce7b1d1614bc6ca4a7394e6111c53056ff892a1632b7ec59d19bd568e38095a2a8df11fca3747578eae15d2b7dc7530f964fc2b7cc6510cb20bbab7bc4690826147c22685770fe62062b7ac1f5064d5bce1a896e52de31a142f4523982ca48e2a37c25f28dd277639085d513b95bbe20b843aaddb182c11e56eb8a9a155437456e984ba08f2b73c10f02be050ab72c1ed04355b8e07e93e2adc30b2495256df843e0d44132860eadbb0c8c14483a0adb71854a94860cadb317c413285e8a2f704fc2af8142a0ff45ec78c818b20fd5b5e34184330be10af634382bcadab3d64949829525e1560e0819582ada71ad420756938ada1c1cb4985bcada3014402781d6ad9f509cb6683a8a84f1b9ca1356cd8cd60a241458862ad97564c43f56c984c6088ab63d4e32d195b1633f86b68b131c442858588ad870f94acd56c1aa6a1ce2429c5c510a55afe0b08140a72f1b9c2c8939707515476397951d0e455af60168238ad77058c0a24829905221aab5cc3a72d6f0fbc1d454278b3e1284a1356b58abe19ac1d456b3903a1c8ab58c49b286d5abe1e283528f771eec43056ad8e76191c1c956ab8f7a207442c83350a3a1c9ab54c71b0c195a9e3908520ad4b099411156a3904a21d439a56a18e0e1ce2185c2b7057a0c2c05a569f8dba0d4ab4ec2190d0a0adab4dd39b0e755a6615f82bb041a0a040195697876a1cd2b4ac6f9075e1cc2b49d3b50e71568e34295a2ad232c94b47c3cf162550563969414ad1b1bdc397568ba82e59dab44c2c904595a1e1978206ad0b050cb41c117022a1ba23b4c7e30ed15a0611b869b05d559fe28f967d82120482b3dc4cd097219b2b3cc32305120e9ab3bc167024959d62fa822eace7058c12e838aace30da42fa8230acdf1dd43ad8131045a068416080d28bbb00d40758746897b177425e84388bff17fc22d566d8c06150c22e4203840610b2b35c7010be1591623f9644acd31f8c3bf56678a3e104c2145153809a01248a956658ea61e9c17d5651aca21e52b31c131002208b2570c6510cbe134a56dcae10ada15a456d4ae195c2159457455c38d0e570ab30c16f0b05597e2358754acbb195c33582b6acb70e1c207565989661314336565782ae04242978134acab12ec27f565386420e2ab28c75b045d593e2f2843aac9b00bc22c564b84ca00b4a0b834f2c93178c10f56478a86160291bc259047101ae91b923d00d6118c2c256458c0e116a91cc545028548de237923708e648ec91f84bb08ee490c237923708d248e420b846323d610e2b20c55108b147ae317845a80d701ac91e846f246e11a491c841708c610dc035923d08de48dc23991eaac7f0d940f4823080d701ac2bd5401810613fa8f5d23b097648fa035d641246e14b40b290ff02d641b40848171243201ac0368463280248ec23384752472490c20b835b0876181c2e985e523f247ac1b281e9065e04d4104879d0ef95006357963f2801590e03a807d011209ec143821b064200ca065c09301955906236923b08e21abc921563f8a7a4902b1ec5e108751b1e04c80f301a91afe35f86c72c771cec9d7d3af072558e604d963781fe02d2b1ac261043d58ce0d4814d2c4e04343b296318ef204caa39c04328e535a601b803b1ad158be2f2843eac5b18ec39d562b821a04c2b14c0e301c24832b13c0970191589607780e51fa14c06239846d2601588e01b803b0072420a7c6c03700763e32b10c24704653a162398e84ac3f1f6c316530fa4224c3c2db9308ac3b58745de86ff198d587637886f3173d586ea8e8732ac33144c2ad45f78e1e513ca1585f6ac2f1b74373855aac2b046401953cd88f24f32b09c1e9040d5846154821cac1f1cfc9da85beac1b08ac42a560b877a582633c8734ac0f50b4aca560586ca0b3ab01c16b0255580613f83a4abff021c0f355fd864a0e9aafdc565023e57e62818524abef03ec05d55f582c20512af9c0f501b157c607980baabdf1a4c39d55ed835e3f5aaf5c7bd066957a608f8334abcf1bb439955e5877a5422ad5c5032b55542637b9508abc719cca7a55e1850a0ea2aefc4930955576ea3895daabbb1c1c39e55db903215da3aec75d0159576633b8734abaf1c1cadd55d5810604923a0c6930e81574e10286fd0bb157461ed9458ab9f0f74ae755478a0a551a8b0c3af22c1573e349873eab9b0f04ab255cb8dee1ccaae4c6410e61571e13d82baab8b09ec17755c384f619b2ae0c5050b1553d621385daa82b0c74a7a9414ab7f19dcadd550b8e02542aadec6ed2b771cbca16873cab7353d41d355b78e361ba2adac7010bd156ce04c8032ab6319e4397559787c6565aad7c6ed0e5d549e37c9526ab5b1a449ec55ab825e56a62b38530a74f4e9ca1e55a782be04faad2c31d074d568e10c85eaab4350aca69559f8e36183aacec5c50e2e2162acdc31d07454f9634a93e4ab330a2c1d25597850a5522acac3bb0df21ccaac9c81d0e4d0b360628695059956460d181a72285563e3ac886aab1b02340448584a89b140ca26558b8dda540aac4c66b0575561e18c8394ab0b05940a2558381f61342ac0c25d047d55fe042808903cd55f60b681e7010a0e2aabdd4230b1955e60ba8394aaef) (q (ReplayFast.packedGroup 6 0xfcc890806d048600b43669643071605c40b492ed212e14bcb249277048a4a9411e85f30e06174c2f092e70826147c226979b0859590e12192f304964a9411e941d0c1951be303823c900714b422c478da8de200c84b878d2fd9200e121802d1c12382c0b4941707165f14b7692a48f1b51bcc0292ed0486009c0108019005a00bc7048e0b0f1a144cbf88803254a08f411c86070e364bcc37482512ca60c8493b821b043e5bc4b218685086e0aec25b940890076014976878d0a5a0fcc890806d00d20194017824b048a4bcc93b964f25ce147c40185b70d5e4baa401c8032f9d5fc6121847f08aa5fc23c6c3f3224201a40328243005e602cbe7878d0eda5934045847907164b9c194967eb01716dc975980988f61162a37c3f304861b4c36a946f071605a408c580784724a92be7c1e103225f3c79b546f8da61b347048e0b06721c0493b824504a24a94a3792f2b00b05c423e85810a7a4bc2c01c06d0486104c224844d085217cc275863909124baa101c06d00d259fc28f8202b0034b9cbffc48508755ff623f845cade3086cb78821eaff7062c79b97ef81f65fae26480b4af2305c4300c48b0b010fce121860125ae058c1f956678042006424094a28ebb03ec05a4601821e425c8cb860102c25fda300c25725e6090c0168249254a08f430392e9005e093c93b8e091c161814b4197912c9e4b9c20983290be608e41b7810f022a2174300909700da01a4083875d25da147c090876b0fda1134296814525e2072c0e495c48ebb00bc127927704ae4bcc121802d04924a9411e964f25ce0dbc087811510ba0a3c30392e9212e465c245875d2fed0fce1f9838a8ebb008400c808f2f3e03d40818f371ff64bac26d875c87e7058cbf792f32cce0ca40879097232e045c12180210032382470583f3254a091493b83390e360514bf58185011e079490243f3821e425c8cb83f32fef061490257d1afa23fea1f9c243005a507411c802707e65fdc0dd97f981ea0352bfbc10f212e465c01395c503163cdcbfac0fb27c55fbe0879097232e095cbf792d6accf090c01696672fe34bcc12597e4accf0ca4087909700da01a41218107004e382470597f12d061c04b338638afe703547fd57f1821e425c8cb81150d9a0d54bf7c1852fdb102c90257eb80da01a408380272ccf021c23f84890916121497492eb25da4b9c28f81210ee21f9cb3397e98946129405a8f36afcf045c016968306725922bf2c23d25495f8e28f843725cd5f8620b8479086d5f7e25f84feafbb1c84bedc40b25ad5f662338448afaf09ac04757d5829e095c09883832fa71f2c3be57d185c64b92be7c1a103525f363638ffaaf97026407980b4af9309949f448b5917222d404757c7890e160abe2c249048a4b5c1a39276acbf0134b2f57c38032008404757c1a82e049219cc34906721ba2bdfc083010e1612bc7d6832f1d5ef6243810309fd5eee243853d08b15ee602684132a455ede19c821eaf6b09ac31c57b3824e0cec1a586e8af63026c04e866caf5f121c0b285410af95eb62f28438ac9f1214b2757ab8592031ab72c2592dc95ea626d80c8816f021404680b7005610dabd3c1af2c4d5e960dd86c6af47104c2fa844a815b024c25280acaf4303cc9f1579f807a03ec047475d88da039425280930eba13d2bcec46508261124214979b8f261fba16dc6ed0e610b4e16982db0cd95e6623180870fc2599c25180b4af2f14bc099579581fe12cc04e80b6ae9b0924ba6579388fe181ca754803900615d2bc8c5e306a15e3e0b2854102815e36025978b8ea61f2c1bf5789806200b421d808b024d5e1e0438085087600c410f5785849e0d8c1bf578382d604929e8c08727a15e0612281e904115dfe27f977d8cfe1352bbdc09f05a6035aa97c4792a5d4f5e08293d6aef300ec2379470aeef120425d8436aeeb025c0634eb586965c1a3e7c7cf1d6a06247605769aed206540c48d08aee739842db8e5cac670384b1957719b6216dc6d74d5faeaa376c71283311abd351e0708d46aedf052cbb6c10902615d361b0837ea9775d34a5d8dec80230044103576b81e6026406957699b4e061c68b5767804e0492bb2d4710e421f241c257639c4a06246d14dad9c8606246d656358b961744b1a576182d61612bafc18f1b355d766cd818d1aad5d6e07880e31a8d5d662e585cf2e895d5e0af810f02495d56baa8d6306563562baac32d065e377aba9c089042604aaba8ce470b6e392aba7c4c301695d36128824b1bb15d2e01d80391bc5527e0f4949eae935d240c981891aa95d266b181851b4d5d1e07380ef1a3d5d16264843c995332a46565743806e00ec6b35741803e01cc05a573f868e5c02b9ed72b02495cee04c80d6ae73496411e5737ae6e38841238e02ae6f09541258deeae6b064c72b571188fa5c42b99cdc9030a36aa6a9cd6b0a5e354a632c1670255318e6338c650c32318ab98c133102615d2b97c761018d5c062e585d12e015cb671987211d0d5cae01380b4ae5317546e45727829a04cab92c7e70ef55c8e02680491b155c8607694b8995702d401381269953172c2e68cab0c3232a2b8fc6d90dc617342e7971d88b61572b8dc5cd0ba208f2b8cc64d0b1d5c5e2e585d104ca087ab8ac5cb0b9e10eab89c7db0ea55c462e685cf0a7a1172b87c2c52cc95c3625d84810871) (ReplayFast.packedGroup 6 0x5934b2bc0ef28064812b26c5e125da425c28f804900264bcc23b879b006e01a401694710ea21dc43c9967f085f10bc19485d30baa087c93b540381d6039479b8ffb03861b1a404d0972c864814b26852d2242012400992f30bc24bb423b879b212e00dc034810700420064a0181330efa1dec3bf87cb28e2202406e808f02da4b5c3908577023e0e12a01d121212e06848cb818b035e500ab13c7472bff1dd4401c803026553c607f974e8fcf03e406a45e1a12e60343cd801325e6425c01b8069004200640b7834925d611d42f0912100921f9c97492f1260253c4bcf808f1e6e037407a85dd1ff61d8426d8093019206d41fd92e4a9e305bcaff53018342070c8cb8ffb01ca025c26d965f0eca03223f3d2f108fa05bca7245e182de1784974847d0a8a160a2f0c01325e60d24975879b212e465c2f0818b1e6d17868cb816f006e01a401380fb0bc2079cbd281a11ff60394b2f87652c4d0d2624383488f37425c0aa92d702a65fb22f0c4db25e23fec0e480d4867305840b694f0840711649744013a12e004cc068203057f3cdc0c591968407009c01080fb016a080c976851f0bc24b9a101c48b3015004e84b980d212e080c19c92770026465a15ac2b50cb20afa009c76d2242052c03480270042062c79b92ef2f3e03ec9f180b509865fec0b7816d051e128c97592e725da4b5c980832f2cfe1dc43cd87e7040e004c214476d8042465c0c2818b240a3cdc0b0979e8407021c231847f0912122c24292e925d64bb49738157040644843b6980c8407122c9768157090a4b9c23f92e9082612249758463010e041c013852f04061fb43ba97d907e75e5c26d83f28edb00dc0348027232e062c79b97a5016a3fec25197cc8673425c01b8069004e008419c9121232e1db4b2b920502c25eecbe2818b1e6e4bbcbcf80fb2f4a02d426197fb08fe3fec25192eb25ce4ba4be6c0e52f715f160b0802f2c9e4b9c28f980325d95eee7048e0b02ae055497692d72fce151cbc85657ac86425aa01d7cd1e6d1db619c9121005e118cb2b92e90eda4b9c23792ed23d7151422c45dfaf764bc21a4c16f02065f0a19cc34925d2177c19c476b81060e2a2efc47f005e47aa19cc34925d204b4016821f06425f14016821f08fe00bc7048e0b0c72180c19c851508b10d2684b802f2cae0d2497685df018314bc0a58049006e01a40838027005a104c28f876b2cfe0ca410f85d3085a1f843c987ed0eea03043a8476b8a5e01240348107004e1dac3b887ed0eea51c4060c4492f2e037406083f383425fca1a4d65707e6425c0a58049006e01a40168e091c16122c3b692e708265f443a397f10fda087c1908349280617ccb7b844cafa304b40108019005a0374047817102de4b5ca78920506c608e407097d0afe3122c0168585025a05c4a78862f0479595e232876d25cd0fce84b814b006e0fcc976876d25ce595c2bd579989864bbab2bc4130916012403481070042006429681352cae1ddc3bd85f30f2651c406e808f02de481431c80e701de174c79b92eb0856128cb8157258eea04d2b7bc52d0af5595e09a964bacd211321a4c3210916009c0108019005a5e441a486390a2656da3b6c02f2c9d0fce016802f07e6177eb2792e687e7595c3bb876d0296177cb3f85d30652087a101c14b009201a40138489090a4bac97385dd2f323cda034c02d048601b41f9912104064b5c127825724ee4bcc034847f0916121497492ed25ce592c84b97f106520dc410f85d30bbd592e10192d704ae4bcc127927704924a94121802d1c12382cb25406984064b5c12b92f3049e49dc12492a5048600b47048e0b00d2592ec00964a80d3080c96b8249254a090c016806904794eee9dd81308bbf147c20996572e4a10b2034c02f04064b5c127927704ae4bccb2792e7212e092495283f3224201a42f9860725d2177c97697f10a5e0decb7b45df805e080c96b824f24ee095c979964f25ce0924952860725d2104cc0285f3212e177c2c0816f301b4814b21c185232d177e10192d704ae4bcc1279277005a090c10f85df0436092495283f3224201b40348107004214b422696430fc60aec3bf91970266068c902980b82de5e7ac02c20307e60c84be2c3550da60462b21c02d04f608e23c6c5e50c71080e1f99121005e3824705878d25d2080c19483212c865f1484b980506b2593c97397f125da5e44a0892f0afe3104c03680692fe259fc28f85d30ee21f9c2165805af8a425cb21820306521e3497483f3224200bc38097ff25ce5fc497681713007122c2c257c5ac86080c1908243005a3824705811306965f1437492a53003181411e57f18a5e01b4034967f0a3e1dac3b887730fda1f9c40498030ae9590e10183210f1a0fcc01692f32c86094436d9277068e0462be7c6c72b895bb679b85e189924bba114c02727c5080e121802d005e382470585e104064bcc128824b24ee4a9410d821f2de208e4a0e868504f60e2c15d866d011612dc21b42038bc21e3497483f3224201b4121802d005e594c976852f0406174c317823d254a091493b964f25ce104cb7690970a3e10b43f087ed0eea11341149656addb05a41c5420387e64484121802d005e3824705821f24ee0914952823d0be61814a0b909704066002b29c1710715080e209806d0a5e11343f7876d0f26080a2f0c78d25d2)))) (q (q (ReplayFast.packedGroup 6 0x5b022efc0af0502028a217c6970c19080e34b86b6802751c440c8578800b4bc40099121021e425c8cb8005030a48140df957e827300bc8f54069afa604c2009c013000a0234296808900d2160c9764069802614b4002808d005e14bc101401380264814034813925ad01a62ef92ed02a2041c0348133085e465a034c77d0f361f2c2ef92ed02a2004c902812d000a022404280690fbe3fec0f381c125ca0d8c1bf838306521c84979826524ee0cbc09590968fbf02f40028089010a1d740f3479b8f961e7c2ef92ed02a2004c90280050112021403481e7038607147fd92e506c60e0c39092f304be0994952927703d25a223aec3fb03ad177eac6800482734f84002825d254a098c93b81e904d64bcc0468069005e0da409c877d0f3e08c4b3885f308b64ba209cc107027206c48cb44b58d0617aa217c005010a009c21743f3854619b2009d197029a012408381a32e4e004c3bd434983d208b2065d6590169030601d846d28e1004e002808500d2009c0178185030e425c79b92ef0222044c25a80b525ce130c01d92eb01de0d24a38400580d2041c0178013021e465c8908049018248140d1814d000a4bac3cd8ffb01c20fcc976875d01fe3cdc01a85df25d21f7cb93877b28e2119406592e68fbf14b49e845df800a4bac1f992ed005e177a1f9c7df018248143cd8ffb01c200149758013021e44840a69197034601240348107005e0fcc97492ef2eee4b9cbbc877b10050fce06092050f363fec0708013021e44840a691970346012403481072f2e1decbbc83f325cd1f7e06092050f363fec070800525d6004c0879121029a465c0d1804900d2041c23d848709024ba497692e72f2e5de43bd479b800a4bac3cd8f372f325f2a3cdc0c1240a1dc60c391968ebb008400c816b090e023a1f9c00525d600bc065d77725dd00160609205232e009c0c38f370eba00ec973800501e612d2002c75d000a0fcc979802f00260444089834901824814077810f2242465c0d1802d1ff61dc497485e109b61d943ef80cb08951dc63ae803b25ce00bc23c84370eba00ec9739197018248140c396ec8ebb00bc009811102260d24060920501de043c890814d232e068c0248069020e1d1ca3887750f2204cc296875d25d2116423e92ed0b6e07823b6c47d011d1d76009810f2242041c0609205029a465c0d18775026614b4bcb857b25d9178604b97a887e700bc009811102260d24060920501de043c890814d232e068c0248069020e17843a3877507e604cc974852d2f2e4bb40b586008bc300bc01d803925ce593c93b43f388fe041c0099197021e44840609205005e05340d195fe8693118c23a846725e64ba47048e0b08da11cc97385e125d903060098113022200840178e091c16059c06092eb06925f0cbcf8f3707e611d4236847308ce4bcc97392ed25d21786b1e966d0dd10fce8cb810f224203d47fd81af012a00d406e804900d20fcc97497a90eca1d540a8976125d90fce8cb810f224206bc01a804900d2041c017976125da0544b1343498026043c8908349029e5f6a1a4c34925da11f4974848325ce00ec24592f3010e0304975801302ce079c034930125e10d26231808701824bac0098167021e4484024919700d2009c016802f02a20fcc974847925ce00ec21783490a5a4bc440487470ec2079c0e181c51ff64b94bba82c10472025cbd592a4869300ec087912102a20124034810702661dec1a4947087e7004c087912102a2021c06092eb232e041c01383f30eea5e5c217c1a1035e5fca1f9c3f325ce043c890815108c6021c0248069004e1774b3f43f3821e4484297815108c6021c0838027082610bc3f6877507e61122217c03b021e44840a8804900d21d1c1a4d40325e103060098167021e44840838021003200b41a481032cce4bb404792e702a2118c244847b25e64ba4297841303ce0684bcb877b0fe6590a009c027212e465c40d85e125da004c28f92e72ff64bba009c81b102a03048cb801325e6178497684770f36425c01b8069020e009c016876d0316021c79b92ef0eba5e94bf584a31ff64b9c02394710ea21dc43c9842f0241206e8cb97f7212d205606e80c10042006440a808f02c2481407080e71ff63cdc40d92f0902b022c40a56438196113240ac0270182205479b80dd25e2206c7fd80e1240a587e0df81e690370724363481581ba039c06f92051ff606ec06a480988b211ecb2b92ea889f1f8c0374339a5ca0d8c96b40cb8be617d4bf240c1a242012400992f30bc24bb423b879b212e00dc034802d10124ba42979643240a0304973833901ba03ec07a81032cbe1d1c79b8ffb25d61d943f684db0196113c16085f5300d03062f092ed0a5e004c97984770f36425c28f8413018249dc2ea842d0f262054bee85768673004c97985e125da11dc3cd909700d200bc19c92eb2cce12040b692d70e424bbc25d97e3087215dc2e9961f1035593625f80b48673004c97985e125da1e6c84b80272c9a0ce4b3fcf37096b5fac977433980264bcc2f092ed02da4b5c390808b009211dc3cd9097006e01a4083802d005e382470580eb0bba51c49778775103204d42bb833906c65f8ca0e823925ca12d426382dd0cd95936024847700d2009c97797eb1e6e17743ba883b0342079a404d121004e2024043847b08f24bac97397e925e2) (ReplayFast.packedGroup 6 0x6092b53d491084e5a9ac42d39d30ea14823dfc7bf10ed613e31795a2add7015428996eb023160debd880b8abbf21ac40f98370a0a21c440788730ff6613caef5883afc217a2c40d44330ff198c37453d386321bdc9e95443863e510ac3ed5610dd1613637b850330994f4e28193d2a8ff0a141d48323064a606432f84a1093e51fc0298032b0f711d43aa587983163c42c3bc11f125961d630b9873884617a2c38c6950c9d4f4e38c93d2b0ab4f3c40f850502fe6152c37c1850a4961b602980550c291e9611687a50ef561ae046823ab0d31c3418a96aab0cf07b411d58658d0617a2294c037007614a2c26c5c53099618ea0b8128b0c30a1c1418032886b1c0421a585f8d2e5932c2ed63d0d6d217642e82aab0b7144437458598d1a2132c2bc03108665b629cec6f1273961562c7864d072d60963789824a73b1c2c9ce5853830a46aac28c7d30b1e192442c584f831614a2c26c71510b1612e30b95a2af77159c29248279046209c42c87d70c960e6ab55c6f12d55106613d84190d0e09ec2e5956b04325eea20cc5cb0d0a55ac20c9844b0930a0c11b81f8b08f010401e82b4b08759acc2185eaab531c2cad45845aad6568cc21c485086d4fb633f93ecb0835f842f6583f8e3620fac1ec491095544ce84c919903163ce233dc67b0c9d40469119011226560ee0c69164878709fc18e83c3074d604614283a4ad9b5b34a1383a6a13f1c04c0844cba13e467c0c58f3e896f12dc265866cb06f1414c1b4f49a34e3d240c3921cb07346ac91081871e9960de249858eb06b5ec405a58338ec25bb220cc4190cd960c607e80bab05f106421e58118d0617a4c0885eab05b084401947718ee24812c15d6d9302610dac14d163031e3c0a3b8c7711e6d609e2f585ef08f2105c3418436b04b1c2c2b38726b047484484f8185233d608685691ab03163d3222bc05508ae00cac0fd335215a147c996581d8a0a163ac0dc2bb2f965712c0cc6e70b3951fe175947f05e5605eb7286050bd5605619183a8b0275b6404684853025512ea25823ab027086c2f544b5805e12d2c08c21127655b662f896d904350fa614283e90751531e34b86b7298e20fab4fc6cd2d3d554613e9550b01f0f3c1ea8a3ab01b036c04f83a68283043c0a056bbad7605140af8354b00f19c437a85d8a8871b9c19094430b3d601624d9430aaf7124cabd9558a90f1cc4a419486aff705dca1e57f78d0209fc15b57f38c32534abf8c69904f60c0c34082eb06a20adab1dd53510d6191cb1d57ed84f61a0433657e98e6250b4ae8430b805209f41855535aa6a1ceabf3c317075a55e2bf2c3750e1a1c92adcc72d2b715f8e0e685b2af731194bdc57b382d25eca9e5c71327950af638082bc85e306bc1785785829a5e123cdc7070f35569e08795a6afbb16449cc46bf8c861afaad5c7192b552196329886490bb096442e567182a259c29ddc0512775131626184c48bc303942f057a981ca5ea2bd1c4712f455e5e0a89796815b03940564809893e2022bedc4b32e0559d61259674ad0f093cb4356478916591aa8cc7092a3107ae2e481eaaf330594bcc478d84ca1e32b33c2652ccd12f624484bcac930994b2457d982de5f1a2efc49d0bbd5ede13197b6afa309acb2957ad890a5eb2a37c25f28dd584e12296128bff11fc2ff48538d1a214ab20c47b2c8158461309610ac530394b14562581e25892424c70f109120ee0a5883aae5f038c17e972f0f615e8604c97a0aef703dcbbd56ef88f25bbab9dc0f32e755f362419714aad71c04ab557c588f653aaa0dc1ed28350d6e23c835aa80b0104a0253cb879e4f2ca12501183524042ab0c3212ac10af610c956b09920af2bddd5c3096e0ae2ae3c3032b8d58ee9e78392886b18d421a546582fe163265bd7e10c19269ebdd8cbd061a269c65b8c2b076a5194b1d8cb90e262f92b1dc3c907a62d0c34c827b05d5519618c8be4996f0c343388cb70c7619bc13f83c1056e2f940fd821917320eec18a86f90e261ce443f87bd06660dd465d49a7997a269c5f24cb98c761904b1d49a7934e32e465d49a78cde26ac4d383d9079e2d0c61597c50e5a0a14372867718c21a64a324cb997ca1c4c31d873b044a2f94440887f10821f0465c8b99062a0dd41b54cb9844a18ec3388679196e2b74ad186170c5e17e465c57c587920f3c61595cd2f7719e456e57ab8aa21852bd3c49b0db61672a4dc26729355e662a38142ae9f59e41d3828504710d2e0b4812b06965f0225ac437096a10eab76c47301e21d1ab44c0ff017559fe23d845e8f1b12143c656718a5e043409a566d839253eaadac04902a21d52a7cc21b2b6a08722bbc0f701ae5deca7c4061850e0b94a7c405f8006017c0308577102604cab17c4852c5d599e2f2821eacaf05743aa564d8d021adab21c1250256009cbe1821327c558f63288661056d1e463da8790ac4f03e406b53d784d24f5aaffc0ff2c99558618f8032a46f07b491b54a3882e5ddaa01c0f909fd4f8633f866ca7770584a5153018e5a5582169c2d301ee219a974c491094d4b9e2b687270d821482952d527062a563a8f5c47b08b50bc6bd3810d27750ba6178866105d1166e2cd859d0a2216ca705c40506a9131639584c528fa5ec240cc309292d20560b3812502261672404c5170b39200e1d683948fbf103435b479b8dda)) (q (ReplayFast.packedGroup 6 0x1c341c886f12b7e16a4c4283bf07fe627cadb83d92a8e4ca443e83750e925062c4fd5bf310a100c2d4839131660a1434c82ef313e62a6a74807b28fd627e2d498b30b3562161c885a93166166c33583a4ab7f1c341c886f10cfe126cadf83ab077e6134adb954710fa620e3a48732b09b1cb414298a12b931b941d455bf893619fc38683912b7e5724c0ed5b72a8e21f43a495952ab22eb2adbcb59160e56dc2e18375077662a2ae4c72d2a2a1b94c5055bfab360e42adbd55916b1208e36a831307224f0438686f12b7e0dd470a83d92a8e208cadb4e1596962d6c28185c51c2956fe58383d92b7d56dec58887f077261a2aa3c3d92bdd5286c518738a2f75b64bf085110de221fc43e881d0e9250641ba97e52942185c2b185eb0aba086c044917aa833540c5c54e5f861a5fda70ac5670de26212666c3011cbd307e28895b6895b13a4256474b8e962be24e7d8830c210e461c88c1f139e33345fb9547180933364e786f10e1a0f3c6708649b172141418c887110d6216440f864902fe60724e7cccd0de2273c5f68c05317221ac9cd943517b5273e666857b079e33441e783cb16be0c2437898b90ace140c1e789d1139e0f2c18c870d0de221cc43887ab1022207442c9825273a170c325863d1c2a0d8c1bc837706ea185c67885331766568c33e846b0e022be4a8785eb076603a40fd829c999b333460283d5319a2902666c3cd079e63d261ad683028d307e5e48391188e333461a94191886613443f8c1ea8331bc46238391199a627c61a94192a06304c3958bc907b22c9c2e6869b27de5794562541990d64e6c60fd435183d33366238ccd313d4f2e288859f318e5062666c39117920f6cc668a528fa719e4b6043958fa21d24ae48392872363cc3e983910de251441ca93cb06321c3437883b527a632e4a298ccca8a33014600945131714f569ef82b6872b0c6437893d5076a62e443593cf072a63de0ba98f595026336a1b98b3318f126c2d453d586321c343788e63876a6334c5c43918de2632c2bd8e6317da30141da98b90a06159c38593d510e221ac407939b279e0e44c634e63b196398c9e5ccd1076a4f4a731c70d319615ec3788e630b524da49e585670d223222731c31931d61c34c6585cd0de2398c9e586cb0c861a4c42b85031695632e37898cb180a62e4383886b27361cec3488bdab1971a5c2e6872b0de21c3418c9531076a62e443593cf07260e54137817527da2a042d498b2aa630c649e5863b0e5e21ac1da98caa7971cec9e5887d0c8254c29e5c3b5279563ce5e4870d0fa61bc4c798c43188e513ca29888110fa19dc338867910821d246098c41158a56542e586cb1702612c59358f3988e625c435939b0e761a4460f5897abca5654c4b8ac5309e2e02c78c2e904be545ac77c2712c1963b60b18142ad2b038ca5c4e638af61bc457298ed15f22b9428188569cbf09ecb4e48238af6171472f856719991f4e37885a51cc663bcc7885052d2a1c3442c87d310465c6442b8c46ae3305fcb8c839ab1e363bc2d28c3d17ee63ac1da8aed26860f141ff8ba706ea4ca2c77c6f131de5a5418c989ead2b5a545e458ef987a0c645fb58ed8ace397ac75c27307665424a418392b1d304a4c73c325074519ee248867ab097612ca6958a58d324fbcc5254278b56509cb5a485790ae216443e88712c59613640e984d06ba6092c72c317066d61d640e880f0de214acc3a8722b10b1d64406885f3109149e2b385030de2203c40e852730ea4e72403c8070f91638e139864eb1c319ac17758df8b664d6a426c69509222132c38c49530e1637618482e8872361bc1c8923d080a4d02c6dc6610575636633c86930f35635e33e85e8b1ab1a0415c58d38cf21e6ac68c871101e1492b16d62d0e5d633e5298a2f076a565418b98cd90d6632e9cd93cf2d59632639787330cf20eec55158c78e76191c1cb58c58d221ce2c61c6191091630634082bab0b31714c2c54fd8cae123c335849b29fa31dac5fc6192ba5615634585fca8bb0ecc139867928b95a561da9854ac770f541d78317197258ecb4a58bd8cf256eaa0fd41f0e7553fea7f8732b17709d41cc56fb84a65beac5cc3b50e6554261d99508b16f1b442e5940506a556fe5c595bf1765621e438880f10e620e43788bed310e2ffc28196a68fd719cc3f558b5817202742ce58b38b565062a43c273290d62c65678af90cee575ac43c6f117da621ca81582db08660b2c57c33d0dd11d2e63b8cf10e962ecac40c5ab0a221cacc409436b15b061485c54f5808200fc1ac47eb86de109c37887eb101e53d4a4881fb0e420aac08d852a8283057c0a058ab8d2654d2c54d86910e132de34b8cb6ab731c6cadc4cb78c5e32dc2f458558e66615443558a784f61a04c52c30330356186a3e98610b39628e34998a2ad375a6c43546cb8e561a649f746bf8d7e1b2c42c87d710fe5ab235fc64b0d7d628e3488b38b1431a64a33589f987a551c62357ed8d325fb2c4ec4830b09626eb558870b13318bc35b58618a2e1464c30866c98e71cbcaac867718e5625eaac8c40b12b065c772589388ae5b6ac48d4110af5610e02180410be160b6c169842b11f03d443354a18de2203c40e87290e4e185c36094a10bd15eee28197baab53140cad4588d8936134ac45c1852339621ec438870b1131c345e75887903a) (q (ReplayFast.packedGroup 6 0x534c39092ac945f1bc49d9487b87220d9c1e486f1188e0ed49e98cd131ee561c3eb887731711d2e43d8391145e1a0433f874b063a0efca3186810cfe2be405c85a928ee31da43dc3910de221ec70a4a2f86ce1bc41c88a73145d21ee3788367072221ec539c3c907ca0f9c6238b5f19e20c641da82750ce21cda43dc391145e0efc18e8cf107220d9c2e183e316be0fd4aac887310721fec42097f319ea173434b8a7315f20ef443d857b19a2159cc6f487b96be09c43d78a810792144438d8c9b301a1a54062867b20120b3c63b8365044a21ecbd58fa294e753f49fc4a2f87220d9c1e486f1188e33c4b4d8a80909705d4a95463d8b9a307a2afc2192ad6132415a439d8d365aa21c8c367073a0f8c1c886f10c7a157a35fc6970e3618bc306463d8e1a0d9c1e4886b2736628c39d455f98e6540c39995b1159e0eac1dd827f061a5a745c5439d87220d9c1e486f1073a21ac9cd9458873b540c39983b518250e468bd97bb06ce0e441f1870d0de20e745a88cdb2a8e21f43a487332b6256541d58aed14ee2e9a1cfc2192fed0e761b3839107ca0f8c396839f077e0e741e098690b9a1a5c9f6439faf760d9c1c883e50e1a1afcaa3887f10fa20443a4839f0abe1c34aa3887d0e922204420869306ce0f9437895e52b2a1cbc54886410c7a08ac57a8a730bf9157e37885cd0d2e6014ad8855f14090e7e386954710fa1d241b383e50de20e7c517884b14fb1b9433283a6945f1c34aa3887d0e9221fc1b383e50de2198439795b10c8218f457a8a7d140a56dc186969d145d2bd638695471102210443f95b7152208aca6988550c2e325c5c995a315a92a466768baf15ea29de10c8e5e90971cb4c0293ed04de56c45028ad52c1a2bd21cfc72d0b9a1a5cc0293ed073e307cad898c90e022bca35fd7bb06ce0e441f1870d07921bc45ac85cb0d7e0d9c1f183e507921bc4a0c8b5b04fe0c34a27969d254a21fa35fc697300a62f4548439186ce0fbcbdd839106ce1c341e486f12a622c9c6209547110221f442087492b2a625cad88b811886612c5624391af760d9c1f38309072230f453b85a5076a05d48da43918e1a0d9c1e486f1302e0c64c7583910b9a632c3658ae50a061afa1c8c699063263acad5872b3032212c20c8175072156ae39598cf2c762eb455185cb27dd212e18c872b0d3260642e5841927da56ac137868b1095606667683b51972514ac0bc3c91882172c36598bd1589604e1ba811f075a0cd235fc3b50d7d5a6e18c969aaf771c341b383c90e7a5b7643e87492ab15a6e1da81750ce254aaaf5c71b0c5e20faa3ac02128e9215e08a81468e6f1cdc1c9464390ae18f4321969b0e5d57a63de83328723294c1c88a04ab57310c57a8391863263aa1b3c367072230125fbd54f17ed0e46383836707221bc4adf8b6d07761ccc435939b318a2f6aac7c6f12f7551d603a8126a54b2c1c5ad85c52b6d157ead58ae4886313ec21884ce86cf157c28285870e1a0e4437892a528ea1694c0e9555077e2be4b6e83bd2bca4d0c726887110b20d741b3931f257a0e1c11c54d58b86563caac5475a54a0e44acb981ca7670dd418a83bb2bd14a962af917b8e1a553a70accf1176619c41ba83150776273e08f8921a9aa549a411c16d03cd157e1c886f11242157c67085a5104657ac5d34823ab2e55541df8b5115da0f64a3a455f87226064c0e855f0782208c38686f1303e5282411c67d0b961cb414298a1309a605424f828530561b541d4455f8abe606433e85cb07221cb4acc882304fe1fe4ae6830d0576604c9f686d50dce02c42d9849b0d3a17a4bf5859690470e442af981922f65b74c0e867d1c2a273c41183a2939f19f434b92a50d9a605c4e752a58c5e1a5c33e96db308220fa70ac39122f65664b6e867d0e1a1bc41d186d506260c94c219857254a00cc70a88d107b262f2952c67d0d2e18bc95286cd302e610cc2b861100aa00ca952d86d0c1e48dc11c85ed00fe4eca8bdd6dd0cfa172c396828531425454c52984d093e1b54c1549cf8cfa18bc4e7455f8cfa0e449529819303a45ec20183c10abe16a4c5998690d2e18bc38d883f0c1a610691b98408abf144433e849b0abe61a434b862f0e3620fc35b92370b3a12ec2f658698e1a1bc4a0c9547303f21f43a498c8b03b1bc45d995eb86ea0c54aca811f07765356af58870a2f70e44acc94d50b52604c8bd801900424e62c09c67d04fe0c3415b82bb042a02d404180fb0716103a8bdc3910b5262ccb6e92a50cfa1c3437883a30daa1b74c158cb7093e50648bd9546a9ab0e44acc96dd254a144433e93c1074a0e8c33086d50dba0c94c2196d93026615cc49835b0066014403a85850ab9506650d8a9116b60f6ca6a52a58cfa172c396828506121a6417798a127da16a4c5998a892431c341c886f130d250642bd8921303a33c466885c30ce2140c2b3872f254a21c45d9881d10b255541df982506ba2be41de9340b03b6064386981cb03356fc1c84921a8320e44184984d0b520a1434c95970e06539c2bd872d310a0ffca3e83a90dba0c94191981930c6128424f982f0066607c1ba8920b09b19fc24d984cb10b51a41c858698e1a0e446708cdb0b865564438886b2b6e4e6c5d395472b2e2d42a0cc3910de2506467885c30ce21cbc43895b7176656fe1df959aab6f0dd41dd9868a833) (ReplayFast.packedGroup 6 0x594426f87012c5a0d9c2b683bf143a137c34987070e020ca4375966307921cec6689453110221fc44194cf0e4e190433c87af101e1d34310861f2d3608ac1bc82cf0596011c07194b92d5300dc01d852aad3725244a29520acc71b541d144df877e1b5426f965187ca0e8a26fc701143a2a1c60583d719f6137c1e18afcac7703147e7562d95060d9c327c1db189d137e115868f0e12171433c82712bca21cc3d788410c9e0b3c2fe84df193d312667d8c490e0e1a4caf1c3d30e7621f43a49476aa4316f42dc815901de5e2a50eca1d06cd2d8633f9490943b1c04a908b6116ca1c043758b1b023a2ca4627948110fa1d24ad88a930ff2076c50e55d3a8ee2ca2a90d5e32ba5212638495211091578e375856d0e121c04af1868b0e72550c2dc887f10fa13a440e8749299e1cbc30b866f2c371a64af4c3090d6d578eacb8c50aba71c04603811d2b2e25caadbc5410af556ae1f2959d877e0e8aa9bc3db17993146605811d18990a4614884aa989f1bdc2b687072a95310e18698c0985f543c12982550e49308e24497d692e7310c4b8cc4f18a2308cace897312e21c1c376873910fe21f4441881d0e921d34617856d2d26533c39385b92ab203bc12b815909da54daa4ac73f292a21f2acecc510d22308a168c25b03e60b4411c549f848a527aac3c7790f46598aabcc093018d2ebe15396e48217055c0858baeaadb518c05c5547804e020c09355318d425ec2a96c5692a5954ae9d883b9040a57a4438551fb00e52c4aac4b598d3209ec1818b5905752e2e1228b8a8863126421854fd8cea62faa61c6e5316d524639698a0a8ef1bdcc5c54518d06615a9f6c28930294ece39593ec99c319f46704ccd878a33325b6c71116d918f6395863c8df71becaf14c018e1e6152362c6fb2921192e33a95d28bd307c4bdb452980725e3220cc30118010e4634c830308310dde1e68a2086370f341e58a20857b0f1415e429ba46e609a08ec29b0de22e9c386811d0d8a140cc5c83b510e621c443588750ff62074adb93cf0e9a2e949528b4f06121a641c8857b0ada533c30b831b18de16a49ac8c91078a51e4575431b8cfe514208ec6f1174e1c3418c945929aa4eccc5c887110d6203c40e88592b3a4f3c18d85290a4a148439387230c96171c211847106ee185c313884328ee19f42f48701125e0472a3bc9e3023b0ed408e839902fa1d0aa32c5cd0d2e1adcbd8830d2dc551662b683668a67013402485328f771b2c1f5429b85361bc45d383910ada1eeca2c83b5317221ac9e78827319a28d2a2cc3910ada0a6c3788ba70e1a0c64a2c85a9076a62e4439887110d61fec40e93cf0e4e209c952837906ee5194c598a0d14ce51e452e54658a5a0a3c18683c525de4d6472682f910b21ecc2848779026644ec2a093caa8b30e442b6829b0de22e9c386849b0cfe0ed4c5c887110d621d440e93cf0e9a533c4138617286e4a9451083090d32514664d86b6a833109c63853f98c5e17b2974c30d0d6e5c0c15d4c7189d64ba25d5c3b50c9362e4a4192a485372e9c32486f10e1a0e442b687bb17560ed4c5c887310e221ac43a87fb0f56203c40e93cf0e9a533c39392a50c2e0dbc1bc837716ae0c2434c829b0b8213a435b964d0cfe2bc4638947919290a6e1da92a516ae209c53d83e71382270c0ec81df081e0f1457882730cf24e840c281870a560a6c238950e904f0c641e695788f771bc43868375104e1eec39346498de21c3432453ef87962c2a414d55910525fca9e9d51f299d4ece3868375075e586c39352a58632530a1c9c275072545ee13e82389cbf105c21c4e1589d21ada33dc6910cf533c61f380d499db1cac2e6869b27dd338634b989899b71b1c1764cd190c2217c3a4939b2c59326e27485b898ef13ec0474c7382a25cc2401c17f10052e9e1da8ba6873f1bccbf242bd857a08642af82812dae10241cf4c41afda0faa61ec27b3035176637786730bb1307e24a9464980309ec15b4bf784f61a6418182ea97a30f9c1754ba78e1a2e9a5d7d56d02412e9e3768526971707a4b28820896db1a4439d48278de20c64c09452786320f3c65c87310a4e209a5adcf43242e061c8d14b59af960bb23b5c0850ed52be638d84550aad2bd634b8610952318c438d869708aa183253bc1d103a61d661f3973a8c870ed439b439faac2542a18dc5c906361d621cbc7bd145d0d9e1b383ef072230143838bf707223014383836707f20f241cb83e316321a4c39d887d0e925794aca9559156a2db41cf8bfe872f0e44602870706ce0f243788bc914ee15ec5f685030ace0e5c5e886772a06621c321945310e219f418b8c01101e2db431785210e0261ca1cbcbed0a062f2439583fb079251441da98b90b9a1a5c917887110d64fb440793cf04de61bc1cb4a7787222f241c8836707921bc4c65945094e719f443dc7013059209e65c95348e971414321452790d6191c9e7942487230e441b3874b0a4e16941f183ef07ea607418e882719e21c04a85957706a62be4bab9237077a44ec95e8365263d209e1c8852719c25564435881f299a326a3a5c52707221c341b383c90de2311c67083190a0a05fc41398512e31149e1c8836710f60f8c5af874b0e561c341f783f5303a19f4380831d2aee0d4ca85811b246e2be4af283bd10e621c4420852730ea334431e8cf50456))))) (q (q (q (ReplayFast.packedGroup 6 0x603c39e41fd83321c1c0dc85212ab221ac9cd87390d2612b20dbc1b703fa135c290c1990e0e06e437586712b760f741ed84ddab2e2c4a26bc1b70c9e06620fec1b703fa1b14ae841fd836e06e4b6e81990e0e1cf4c6283d5178106de36281fd03321c1c39c863b147606dcb4641fd83fa066438386c50e7251543488200895b565c50b4201942a565c52641fd83fa21f43a481b90ce25a5a0fec1990e0e2e9c39c863b2d2e06de0cc83290dd621d43a68871103a1c1c51d8893112a15b4a67882f0e4d06660dc81992ab221ac9cd93cf036e0ed40fe8201037206640db955910d6207c1a7939b29162fea1a7c17f287908061008199036e06e4aac886b27361c441da86eb0a4e50d45f04201b19a06e40cc81b72ab221ac9cd948b17e506de0cc81b92ab221ac9cd8201069e12b4acb81b6895b1b54ad5434f833206e4aac886b27362f3438987390d223092100c19903725564435939b2ba22f340cc81b92ab221ac9cd95d12b9e565c58e41fda91621244b441b7943e51545234199840206e433884ad198e07f443987fb194a506463e8199160221ac40f94cd19d60f14340830d2aa21b443658b690d2a126c3c588410cc21a5cb1e82bb19fe0d3c109973b0476303c38b822b0bfa111c66c943715160f5c0628fed1f0606340ed81b6840306e433884ad198e07f443987fb194a506463e8199160221ac40f94cd19d61b443658b69279e601462983b5254a303a0feccc703720676338968c8333331c0dc86712d1a331c435881f040207f443a87870e9a21c4407867b18fa12b466386eb093606640ce9573077a108c63e867f09a202940cf851f0b7906760ed818515165ac466c819b8aca57e20ccc67b18fa1b4c1de849b277207f421188750f0e1d34438880f10e619fc14784ad198e06e433885c30dd6066426880a52f42066c0ce81db0a3e2a2cb58857b194a46cc8e88fc5077e137426c98e318a5066666384e9098606640ed8a8b2d6233642bd85650a0614940c88ef68333066428f85ba83fb21ac40f8871101e19ec63e84ad198e1bac2908cd903fa331cb58820199d6533465241fd951619ec63e86eb198e12b44398839037219c42eb86170bb608040fe88750e9a21ac3c593cf108219fc4fa89f10daa32941de81db291e16f427484ed09de15bc037875310161e7c315868d150a314c1398175104e4f6c1cc9859045a1b0c26b85fc950b0efc1d3959d0cc20fe435b467b998e06e425686712a4a21cc3fd9419194912b667b86eb095a2bdc60187130cf6565c6228a1d8766149a33dc6c5150912b636284ad19320ed4622955507ca300cad68a7e895b06e433884ad19761b1437586d119321cc4435881f299a337c3658a848c7f4bbc80c82c5257912b60dc86710dd632ec63a84270cf628741868b310c7e1cc430b887310721fec37d81fb106e58f405284ad2c992cc636283b5188a565c542cb5d28aa300a50ec67b15ee32ec0dc8c75084e19c438086eb0da616a41de95e5269a577cc1796fc8cf706e463a86710b861bac1df83c5143a311457b887304e619ec64c4a1d87561cc24cbcb1d079e2caa148c7fb09220a4433d46c590fa1d24362496d8e26291a4b4c73f0e7a191ca4244a7891e195c33884270c7e129c30b8e148f9b16a43e645218a0615942904879879e300a42ad45517e521261ea8a468f9b109c9c0472f878a0ad2362d559037118fea5986c483731c040dc8c0903721c0431f8c4b06321bac67e8713079e398a31fc701037233f40dc87012b2e2d8c36a83bf0c7e3394b288a8519821bac368945510fa1d24a928c792bca1cbc57d8641300a1a5c64e960d19f118fe0dc8701198233f430ac7132a9d0b2e3898526837306e43808be705962d143758cc3174e5154616887d0e92185453683e52aaa1f3230ac1b90e02330c64181b90e020b2c5a280c517ce515444088010d261b3442486410c7e215427382250456110465f86970c29212638081b90dd62f9c1658b452a7251523e6d5b115bd137e34c93b2859706e43808be70e0206e46618ba72b2e30b20dcc2cb03721c1caa784df0e021bac36886970f9a5494ad8884916a62cc454998052ba521260dc83670f9a5a3431d866f09be1a5c383856d0dd61ce4aa185b910fe13a440e94cf0c2e57a2417c2570ada16e423a95208f9b1bac0dc870706ce15b4438881d0e4e533c12b880f2d5221d43a6886b2736137c38085f3189e1ce42dc81590d2203bc23a86271016265c03742cb83720d9c34987070f9a1cec43e87492d1a19bc32095cb0dd656c4441874d10fe203c44087af0ada334439394cf09be1bacb5482570c2e1b34a63883f09d208942e082cb059e05640768047297211c40c9852a8f9b06e434983670ada1c1c26f85f306521bac1ec8c4f0e72550c43f85b9103a533c393825708ea0564313837f10161f323d6c49b0b3d06e638086eb10920f2462883670ada565c1f28b65150e076c2de882b0f161eb454383670ada302c38685bd105e20b464f881d0e921a5406287272d1a06e4320960490931c0462886d52b391886349827507a60ed443c947689bf287438084df1892137c50e87010dd60d9c2b6862118a21a3c38487012bc62f2a310c68f0e1204741158c5112d225b442483d928aa3344310861f28a6220439386410cf21ebc1bc82cf2d2a0b2a26fc6d5077e) (ReplayFast.packedGroup 6 0x1bac386872506de21cc41c980703f621ac9e788410f5e1b5436882c1254a5fcc6198cc5077e1a5c155880702362b8c13886cf2ca21b1453882f507ae0b3464346cf84e206e40db82d103d61b0ca6888730ce2170c65a9871190d1b1636a81b705a2165c63481b903d61bac0cc86c329a221cc41c83bf0da2601c0fd8697100e2b8c43a878710e220744da86cd2ca2518c9d98a71197a0a242ec81db0ade32bc0cf8457052a0012361c3ab076a0ef46198ae3061a5fdc33dc1fb2a3d18361da884a8b2f06dc1688cbd0b2e13ac64345d98e1651ea2cbc1b90dd606dc1688cbd2a0621cc3fd86710b2e4f14643459783d6128c2cb85a90bb21ac435a938e8bb34c2435793148b2f02940cc81eb03721bac0db82d12a0621cc41c85d903f60bd414a872f15c515be34b96da8a1311fc22d45078d02571a168c1eb05a206e2253c08501a5124e0f7828c85a319c40cc83672d1a21cc41c98070dd65164438881d0e52203c39186c10a4a055438685d7084a093cb5488750e9a06dc194837f0f922f8c4aa947109de077c2e041eb83720b440f5867b2af606e40db82d103d619ec9ca85c30ce2124caac887310d6207c253950514e21b54361817f1865129e0f581b705a219ec9ca8c8685a307ac0dc8671033218640db82d118f6331467a968d10e61feca0c8ca2892f04745f142d18d9a185c0f5867b107e06e433881b703321c041688cbd2b1621cc3fd8c8709d631c42ea84970d021aa4a0285a92539125e0cc81eb0cf606dcac5886b0e021b3434b86170c1a5bbc41f81b90ce2170c2d4849715c6501405584a71ed2175479044a78da21b3cc1b44978d2e0f14186964d08f6321c974826f04f621345a442d183d619ec0cc81b90ce20d9cb4688710dd62074213880f25ce1fac1d588730ff65064a2c87010d9a1a5c30b860d2dde06dc3698403094e16a49be857b0a7a165c64a41eb837219c40cc86190c2e06dc38086cd0ade07ac33f82d1196a33a434b883f0c1a5bbc1b394592d1a21d43a685c109d21adc206830d280a1694a6f42d18f9a1b120f5c1990f161c3433f81d90ade06e433886250c32188c30b81b70b861bac36886cf0d9a1f344e18cb5138233a4a2c811d0d2e20fcb468c3f044a21cc4388877077e565c3d7880f103a2d5c91b872706de0564155811b192a149429586950d92141c28485d5100e2bc49f28271091e125c0f5866d0e860b443a3840f01c20f241674807861a5974a1847cd837219c40db85c30f9a5564439886b103e321c4138ae30786201a413cc87092a4f945a49597100f307c61947cd83321c340dc86710c32185c0db86eb0daa1b34a2c8505023a5a34438886b101e207440f85250e4e533408d836f1946309c41f83bf078621723c5c56f036e2ff4362c1b90ce206dc5f5968d10d6207ca668be28d870f0c1f48ae327ca2d222b7c1b90ce2066430c81b70ade331467a968d10ea1d34a2c86c30b7203bc0dc8671033218640db856f198a5a344388811101e1b0c4f489ed0c4a188c36a81db03ba2a243a396b10eea56ac66b89730e165134ac7811d2ed91b0e0cc81b9036e18642b78cc50ce233d4a2c955f2d1915be30b856f036e06e427486c30d8a32f4b588a710c9e523a361c4e9037219c40db81990d8632f4657856929c65562362c1b90ce20664361c36728b25b1a33dc1b718d2066433d8c19023a2f5233dc1b718d206640dc86d517aa1c341df83a70cb20d9ca2c955910e221d440e874d299e16e430b84e91509193e43695588bfb076caa245bb974e2f62290c87310e2210440e98c306c2546227ad39b28a9137633c83d9077a54d21bccc2b174e2f920dbc1990e0e06e40db86912dba1ce20dbc1990e0e06e40db83790dd619c4add8ba707921b54ace8c1a86f306e4aac886b2736066438387390d2606dc26e81b70a4107f6312824f300d06de0cc81b90ce207f4251870706521bac0db86c50e721a441b394592d1a313c43895430b72207407787270e460564311862506fe201c27a41b78b7606645d38707037219c40fe84a3036e1bac36a836728b25a34627887110d656ecaa185b9101e204440e939b01de5aa4a6787270e72188c312837906c61a44ad488052b5625822ddc199174e1c1caa786eb037219c40fe84a3036e1b541b394592d1a313c438886b2b76550c2dc880f103a4e6c1e480ef2d52533c39387390c4618941bc8691100a2654b5a895a8b4352dc27c456f8cfe1b443668697107e4ecc16886b68a4f207ca9f41fd83321c1c0dc81fd2ab221ac9cd87390d221a4c59995970a43066438387390d22306c5d38bd683fb06dc0cc870703720ca437586d506ce51640ce8c4f10e621c443595431072203c408881d273616e4b5494cf0e4e1ce407786230c4a056434885212b5607f428185332d4e20120fec7070e721a4460e899103f914860cc870706ce06e40ce886b27361ce434986910d12313c375945910e2207439381592a8616e407785212a9e06dc29386d5033256ac4b88ba717bd149e0cc81b906ce2074a6786250c46185c3759459101e5aa438086cd0c1a5bbc29385ab0f9a260440245278b42265462b8b372a1e109c184930283fb2e9c41741b7833206dc1b381fc8a435b74a4044d7a7366312256c6910d262c8a0fec1b903321c1c0fe83b5095907f60fe81b7185512b6a68886b2736)) (q (ReplayFast.packedGroup 6 0x375a5aec5cd0ba25ba25a9c5cd0b9e116a4f7cde70a3e35624abd7c3024924264ab89ef0456242257bc3452e0d26064c08dd692e34fbc5c3484d96ea0ebc5e744f78b9a1744135823d0c2e199437285cb0c72213457b846308fe122c1ff840b07ea0e8427b882f12e22c0459981fb2a3e33f46288cc289ef172c2e8828f0a0613dc1de8970859b0ecc5e78c4d165a25cc62982cd186513de27b8b49877a2c061da8aca89ef5d2c6e28e4b1c8e377c6fa8e4302b603bc025824500de13dc3fb84db09f234fcbd08b00939b27345a2c191030e35524c8c5cb0b9a264457e487b8b96174443d4b37ae020ada598cb31295d2cce3328653061a0ada598c3b907662e1a57bc5cb0b9a09ac57b4b019a2e38fc2528e4695ef121431c4af19a1636fc14a8dba95c735dc69881a91b352a166ce8da1052a342253fcdbb1b820cac6e249cda996355a4e1c6530cca0adc4e18e209397021c042836a939338146ed82951a25271e6f08e27065e35924e1c6d10dca0d4c71b8ded1cae0cac1498aa8938312fc21c4995877252f24c8cb010c322bfa4c0d7291b7525c6ba88dc492d30c5c1d783328a1317342e7850892c3043ca7942a78b961744153887b84c2087243ccde90baa39c242ec6630b96194c2e7848110a7134c21e482f905e02fa426c48906d521265de8bb70c322eea41fc19929ea5052417c3671979209e2438584900f5204a158c008fff47bc90882951e211fae1b380be8fa7516439344e189c21ffc42947cd8a16556a3e0d38d206a136c9c347bf80ea01e42c247af8d225a823c5c1a924aa136c92e478789b63eba19bc3bb2b2a1efc19b476d80825f2209cc47d027248e2397c31d2b550326a8380c88e5302d405d86812f611c561b282308e0301543b646fd8dfa0f6c1ec8a1e8dfb2c741ee8a468df73d8c0cb90c88dd7094cb9046cf876609cc1e986b98d26163233ac6f92a01192eacc80d28bd7069481245d788f611722cfc7150bad165e0cc872b0cc61284c3e44958e5661fc2cf42d18a2e146432b82d0885321ac39a436b8b9a172c31c40bf817e3114214867718ea19c4677867915ee172c1b588250b2e2d743658cdf02fe12522cbc0bf188a33dc3108cba885302fc62283b5085113d627a886a8a6f5494a5886fa885333dc05f8c4510f233dc05f8c450852191c60194250fae21dc39a442999ee14dc435939b08521cea2c6d4210b1a1af49d7458d8e761ae4a104537817e5a5c62245318e265ab2287c3b30cf209cc3ea887502fe1cc435e839886d733dc44187d5017e311460183190e260f3c1da96ac859f1eac4398734817f33dc2988af70b1a51a45ae8c03017e33cc167831d07460f9453f98ef19310b3e2c68c0317620c54a348b5d017e33cc115967904821c4c349853115ee09c42cb85370f820db41b583e50a1e29fc44087af059e06bc1dc918686d72ec42c6946916ba300c679822b2cf209042cb853106d62bda29bc58d28d22d7460180bf19e608acb3c82410b2e14c457b887f0a1e0dae1dc92b6817f1634a3496790bd61bac05f8bb1063a0e9c330836b0c9614dc308464b833248dc11c825d06a514de2c6831d033214c4b3c850307ea0d4a281c26504390dae37583e514fe163460180bf17620c744e489cd033256e4667812f0a1e21fc4088713088214dc2858cdf0b665b3205fc6eb0a1e220441c887f0a622bdc2f58cef0b86300c38983150dfa192c42c8617017e20fc38d8503199d02fe2f58cef0dfa14c457b86750b1a51a45ae86eb0a1e220441c82050bb6192c2388c03062a21fc3e083e514fe17cc38996790b2e272c4e3822504721b3c1b6836b048602fc315814f2e251bae2f58cef0b1a59e42cb853115ee0e8c1d286dd063a1984b6f8bb1040a0edc94645eb8b1a51a429889cd139217ac1d1831d0dd517ae2c68c030e2627344e483e50a1e29fc43f88110e022ec40cc831d2b72333c097858d063a0e9c3308659139227340cc95b9199e51a431785eb246e184422085370a07140c65d47018a1e21f43a4853127622bda375d67907460e9436a86dd064a1964330828b2db25b6c20b80328d9f1634601871328d22d74349853115ee09c42cb8225283d143e1f28a7f0a1e300a2c6c3bf0b1a2ec2364d7b101651b167a2818724311b0e14a910e8c4b12645b04613840a37822ebc68d2851165e2c68bb12b2e2d7460183d919ed163667b8c990d22300c38986f90a622bdc1dc87d28b171bfc08f83368acf57f409445338cee549a298cc0319ee1c4c1e18bb107761be42988732892b12542c6453190d64e6cc628c988a1f56b464c4495892a3262214c71318051096395985a882b516467b856519b10d7e0cc8041007e0d5a1a5c19906a60d2c1ac42d18942126c43d429b8c5e184c14d860e83d7140c38585670ce20674a6a887310e221d441c880f102220743a681eb2d5214cc298939d304a18941af9520859b1c3430c93d32fe509de12682f70f661e643aa8009040d07f6025949e83d7109431185d683731b242c541b7a90653420ccc2d1036e2fac0dc81b705a219c40f586eb0332165c36194d110e620e42eb980710d64f3c438881d0b860ca438687250e4607f423782cd1692565c6198cbd0632176442c841508521fa43f0879d04ee4e840bc817f0a1d0b360cc81b9036e0b440f5859718d21b0ca688871103a) (q (ReplayFast.packedGroup 6 0xf2433282ed05d62c7c2e68c0d0d1e185c1d5840529a221cc4388841103a1abc6028c0f0e121c8c2fc82c31c2616dc6df464daee6371a311c64d05a906de2e581b718161bd42e68c0d181e186438486230d621abc602864d05aa0eac1f7840529a2371c72e88710b6e5aca16ac5cb181613dc33286e50ca61b4416a467ba97a2dd2326c5cb0cf6302a311c5cd036e30342e58c0b0c3239a41f7867b13850b5615b8353157626545ba41b785aa100c0db445d8b9a174412d823c86e720a46e04371af42272213cc6e507d106de1b8827905aa06dc27b865b0cca17342e885cf08ba0f9c4f88e2705de38341b9823d27be02346f0845b080a00e472d8dc708d605640768277051e5e84326445d8cca196c13c82d5072a0dc413c82d5036e13dc3fe86231c4e38341b98de1286600e42028dc702b203b44019597078a1172401c5cb0b9a2eec5db892f18a1188e16a82790ffa0f8c1f6880308bb09e416a84f70dca1b441e397a106ae569c22e82d50756172c41e8a59150e283418c86710dea188a41ec17515962bc40d181871a0d200e16a827907c60dc41d585cb078a2e1c5db8a35063219c437a884a8ffb196c33285cd27be0fbc175464d8b9a0f9c4f88e0d1a324f7c14a8de08c8735e40d78d3286e30b541f7837109ee19943728e270752139e1ba8c5288bb36a417189e2872b0fbc177437184f20b541b883ef06e7196c33282eb05da39a21b8c38d05aa0ca41e3828f04f206dc27b865b0cca17342e885cf07de101471382eb1c1a371c1b88373047a4f7c076808d0112271c6f082f70f52049c01c87b31b52361c08387792cbe068c0998e5b0a5a117213cc1b705aa29f41e28b0b062a0f0459685cb16ca19c437a85cd16ce1c5c1d584f70cc6173c3218731072a191c326827910d61ff441e93cf2fce200c5108b57286e2cfc2308b4f088e50a47168e1109ce0924b974a7d97a20b540db85cb14fa2c2c30983ef1bc129f60db8a970b962d9433886f505aa0eac53e4bd1836e2a5c2e58b650ce21bd416a83ab0ba2088453ec3bf165a258618c862384e61cda309cb65040a2a5a176c5cd0ba2097c11e42d5836e184c5e88e3b14fa13dc71286230db2196c37186650dca173436882d51b0a2ff41a9835527be569c0e381cb1b4e12544b082ed165a05fc5ab4bfd987e2c2c1f383f91c122ff407180e91a7e1b1c68b4bfd89ee389461f8b0b05aa36141fc8e0904a60f9c51a85cb176e19c437a8b8717fa1ecca4382f697fb13dc7128b0b07f2382412983e72b4e358c0aa892f1256172c3e3876f18ae1d541c28e5708c604741b581210112041c5fe49618dca172c2e886d106be0d4c1aa961112c1315e4958bb70c361d5216acc3f09ee389437285cb0b9a1744368804906ca053c6fa823d04820b8c16a93df0486097c69f8e0906a6395c071892b176e314630d950e987f13dc71285cd0ba20ca41b88c3f1bea08f412082e305aa4f7c0448d3f1c12357c6288d851b4e025c0d7972e98a3043c5fe4c3f89ee389419485cb0ba20d946c28c3f17fa02240af821f2ea930fe19484f71c4a172c2e685d10b9e043cbaa9717043e395c04685f508b6390a5fec13f037a371409397488c470144029862297a32f440db86e517fa545460dc3bb076a2e1a5fec3bb16152f8e3728b312a2a2a5c1db8b0a938713dc73483f913852f460db89ed93da0ed45e883bd152d2f463729515077a2b2a57fcd7d1b3217d46c549f18cb619945e849ed8b9a1b4427b86e506a64f7c32d86650ca60c3415d83a713be0bb4175809901e633c24f1cd9f1aee0d946d149df876a2cb2414d70b1b79184e2e681b716ce13dc37286d10c26389471d83e71052277c1aa94c32b4e188a4efc5cd15fe172c67d85d1044252f45dd48298b9a196c332865306020adc15d93df19b5184e2e686e52a2a0ed44b94393840a376a0dbc1b70b9a174416082410b960e4c1158df707de29f4626882918a50e4e0db85cd0cca1b944b983930c25188e6c283651be9184e2e685cb19f6199437285d12a9257345dd8aff0442184a1cdc6650dca0fe420183a087270fbc1d341b7836e188c13a83190b9a174416082410456534c6fb883d07f60fbc3e88dbd1bea06241cd41b7863217342e58cfb076a06dc1c946238b9a1744160824109ee172c5f18df11bee095c1fc83fb07de37bc6de8df501da056431189df13e233f44fa861b17f9277e30c861f13be278c5fe46238b9617344f489ed19f633fc3118bfd876652e25f1c27506320b042e585cd04562f8c67d86ef0ce2190a27bcb5d07ea306c61f84f707962ff46fb44f789ee196c204866516ba0fd417585cb0b9a31265b38b65188b18645b44c3f89ee1b941ff866507ea0e842e585cd189a25cc619c61918a52ff660d86e507fe19941fa83a10cb610245ae82eb0b9a2ff46018e3b07ea173432d84090cca2d7417586e507fe0e845fe8c1b180638341628d4104562fec32983b315fe5cec15d4c1b89ee172c2e68c0b181a18646074c0387962fea5fec4f70cb610243328b5d07ea0bac2e585cd16ce2d9430c8be297f725cc1158b2c89ef1b941ff866507ea0e8432d840916ba0bac27b8e031cae388473482c3165a0e3c6dc4be399fe303c1158b6897bf1ea46cc4bb19762372a5ebcbd708ee11d47404bd79d0a3a3a5eac5cb0b9e5c325d8cdbd0bea) (ReplayFast.packedGroup 6 0x5d8227bc57528b215e2223d73309ee346c07d86130c36383c2238e2b02aa196c33283fb1cb2188cabf81e72e3605840b78df905d6362473782c306c25d340848b1316321f0c2b297248c470fec27b8d1b007a186c08d865b0dc6199437285cd0ba2173c311805304820bbc04c81bb2c29188e30d8e0f088e38ac1fd8e5909ee346c309811b0dca1b446fc89f105860d847058b0289ef06446e4819709ed186e20697328c27111c71585cb0ba20ca4197832d1bc638fc15682208bf7096c16b94488bf30b0417e44f7880a38fa273c25704a639d43598e0e888f36acb99818d07fa38fa1cfc04b04961d421cdc1bf02890e4e37286d1054e0d54b1a4371855a5e821b6c09901650c6e1ff8e3e85ab03840768d3884db1994372871304da0c6c16a85cb0b9a25cc5c1868b0e7621f43a494d086372d742e5940506e20e4c17183e706360fbc6ef431b8b9a25cc34583150e26172c18d839b1abe0fb4745839f03524f64a54836c873f34ec1978d2c8737569c1cd8d851a7e06bc6d3439b87da2b8c32181a3034a34ba1c9c371078e38ea1b8c6650dca0b561f183a884db199437283c904da0ea416a431b93fa081452a42d58b9a25cc5ae82ed1c6e172c16a8ac70c322b2216ac45d07922d742e5940506e109b633283c90dca0ea41ed826d144a0dd452b426d8cb6199422e83c905de2d742fc41b786360e7c27b81b704da111c176827909cd09b61cf82c1073609b41d58be2836f13dc1cd826d05aa06dc1e486650dca0d841d4839289ef0e7c1cd826d05aa06dc1e484f70cb619941c68b310bf608941b082eb080638922fdc31b04da0e6c1c684f7036e0b54598844708ba196c1cf866507920bbc2fcc3c70792103c71281bb06c63612223c39f036e0f2432d86650bf60baa1cfc5d104da172c1cd822105aa06dc2e68241088e37641cf838d0796184c4b844478ba209b42e5839b04420b540db84f706c2376c3fe85cd05aa06dc1e486650dca0ea4601439f8b9a1744120826d0b960e6c11082d5036e0f2433286e51bb20ea44b88447040a2b2a1cdc26d05aa06dc1e484f70dca17342e895cd073609044b8839f165a2fec6f883631afa19ec2fc8dd9065617ee2018df4873f06dc16a839b079617ec13683c90dca57344b883af0b96111ca688871103a0e7c5b445fb873617345b385cb036e0b541e486e52b9a3114223cc4d07962d921cdc1b707921b94ae6831b04da0b5432d86650b96194c2e685d10b9e0e6c2fd83012b8a0bac15c80d1044a08f4176803d2f9600cc046845b09ce111c30d8cfb193e1c5c346959510e621ac420881f2852307c66a96b119cd111e18d826d05aa06dc27b85cd17762e5c3118e371cfe0d8c2238d99027a2e92311c26d0b961734424461b8cb606dc1e4866505d60bb4136839b09ee06dc16a826d0c46196c32986b7097e130c43c44e7836e0f24136839b05aa13dc2e585cd170e25cc6268c330c450c6e2e581b705aa200c414826d079213dc2738a3514b20c6c1cd861b036e0f2413682d51006139c52c831b0736196c33286531079139e0db82d5100609b41e4865b0cca194c1e683d7165a0e6c273883d86025f3c15c44e7836e09b440182d5079a2e1c2738392905331341e68a86900706dc1e486652b911ff63098b0a8d1f196c33282ed2ae9186e50682051bb60dd454545fb8cb61994027805305e50e6e32d86650b9a4f7cb1a82ea84db17342e885fb048213dc16a81b7079219942e5954904da0e6c1b183611afa17e46f7867b16ce240c5b289070c3617ec2e685d1048219940db83c92a920b541cd836106c635f413685f90cf627b46fa461b84a61b94368834d080a356ca5a8dbd02aa186ca88467b9bde0b540db83cb07ae0b1c52c8d37039237fa2fcc30d10f50e6e2fd85cb0b9a19940db83c92a920b542e8824109ee37c46018b6516ce0e6c62285f8873717342fd85d1048213dc6f88665036e0f24aa482d5180609b42e58503078a277c712426d8b9a17ec2e8824109ee19ec6f889090dca0d7c3688357036e0b541b48d81021e50ec04883530cca0f24aa48bfb079a0f146018a9704da185c1cd8245080638144e4972f2f4234ea33dc4f7036e0b5436886e506ae17342e885fb04820d8c1b097571af909b633281b7079255242fd826d09ee06dc16a85cd0ba209042fc85cb1be2300c624426d8da213dc3728353078a0d5c2e685d10bf609041af82d5036e196c329836306c235f46ec805102be100c13686b70cf6343cb4480ff18ed19ee27b81b705aa17e46f78295132117ee0db83c909ee196c33286e50b9a1b442fd82eb05de4f7c176835306ae0f14bd084050cf60b540db84f713222bc454281871a260d8cbab8d068cf736e469581871bad17ee0db83c909ee0c0420185fa8c4738dcb84836317bd0e4e56585cb189a13dc2e8822107262e1a1b8c65b0cca0dc417745fb8cb6199437286d129860d4c43d82ea8bf338dc1b08e028737376c6f6836105da376216ac2d508060e6c5e7830d157621ec1d985cb181613dc37286d106a619ea16ac5f90b9a30344a889550b96302c27b85d10dea303c30c87091c6e3884311822504824f7c16082d507561014a688dd710e621c40ac80ed1082207461785fb08d21c8a311c5f91c4206dc1e4865b0cca0bac70182c3163d17e630b86230b96302c37a865b036e)))) (q (q (ReplayFast.packedGroup 6 0xb5404c804f007a50ec2e885cb2c22041ca7884468893104c224444785aa17ec031806501ba37a46fe8db303d2068c06b82c105b239941b4843d8f4a04c216ac0ed01de0b544f18e13013253c470c431b88ba343a009c01306350e86235947080275f3418d85cb0b9e5ffc0094343ad6e0f1a009c43d0026265421e834304961e0400983a116ba356c0c88d0e86871e0421e8013074235d4223970106865cd24cac4470b961744b088b5d2e6d1e0621e80132e7e111e5ae94ba887b10f42238d2115ee0e82223c3a10f0216dc18d844717aa172c2e797451b5e061c68f47818636172c2e789c10636111c5ea83a1132a111c18d8bd517ae004c3c089df0742056c1b78a8713da2a1403787f7030e2f5427c8dae950b277c1d0815b06de27b403787f715092a1ebac831a950b0c6c5ea84f91a3d27b601b8039006a27b468249df96ba277a4cac0dd09565d1c04c97ea887b0c6cbac844680270c6c22385cb0b9e2a1c54280132e8a34aa009c31b088e2a1c54283a1132a2f545eb85cb0b9e10f4b7784a3099234746908d1f1a26013439085b701de004cbab8d05006e5272009cd1d009a348436c86e30aba341c29789b700252a1e33285cb0ca617342e88243150e095412b8251049638146ed8df1043a0a9cb9c4a87848617342e88e37049208f47014a85950a0e844ca831b088e2f545eb8a8715c52bde0c38db095c70e8407380350636172c0c396ef17aa172c2e7843d094636bca4e804d2e465d5c6b54a8783220e82542c3a10636111c5ea81872ee129f612a824d04a637b4b9f8e36907b003c1164447863620f4223485384d651ca3c0c7810635111e18d85cb0b9e194c223866310a527b6686973f1a2520a618686b6888f111c1d086739b6606146b744478ce604ac22383a1068a1a366d981891c9d1876028868c888f27b430e831b1052196c37285cb0ca6174436886b72c220d4c0598027088d27b609586738ce60c6a3c8c79105ed278e07680e71a21277e026804b1bf526560ad880382b238c2255c0ef1a8d0e8618d88030c3a12ac4ca83a0938f023410e43a1af9a19cc07a81e7080a1b6433186e30b9a16740e081bb0386156c9e68e7b08161b9433283a1138e332c61c817f1b65271eb968e94938736c46dc87211b452656401861d06362f543ef49918cca172c32985d1043e0884abf8907057512ae40184ab0636352c2e585cf2e8a340c698818f080a34fa43dc10d18e5187630e831a90070c6c2558d330b9e172cbff880312a237342e585cf10f603ac68597451ba121ee4c885fb10f636f40258dd71b9a11d46dd8251007226543a9879f081237046de8dd704a2172cb779757176258fc6bc4995af9a373c0a897571af121ee43d89949383128c21e4995939a342a43dc87b2f95264640185cb0ba22544b0882a712ab342cbaf8dc492a3196c32986b6921309aca0649078ba2173c027809900661b8c37281bb0231240e049972e90f713246e843f783660fdc68c485d88d2595a41ec4812e29139e743852f1b2112ae18d84ab09ce5d646e844e79b36011c2e585cf1a1600d44e680df031e5f346e88dc51b9e2f543c08af724a237346e5843d2ffe370426d84a31bae057439084e689570c6c2e585cf095620f45ea97ff0fbd212e202884b031a062c68b484b9a0a063c6b1483d90ba5c523efc65b0ca61f7a339c08b2e2912ae18d85cd06b60c6c41e89030636212c07d80a50db21b8c33286e50b96173c43d97cd099210e404594612c3e07142ae83a9036e19cc38885cb0b9a12ac62d8c5918221a2c3388906895719dc484887310d61fec9cd953d09552426b4b9559184119ce2e585cd1916323462a8c1d0ce61a2c38789078dea0ed4b60487baf9a241c43d8db31d0e2424a309714921306840df85e11b221d9408687792f2d241e2e585cf0879240e18d85cb0b9e5d14748484b9052172c2e7884b2e8a3a0a43dc82909923a0a425c5cd06b6136c41ec5cb0b9e5d1473c48298b96173c24089c090072f546e847fd82061e160b781e68f0311e45a9471781f6079a30ec5cb0b9e5ffa273c5cb0b9a328464e861d1009111eb8a808b0249110602795b28637111c6b3865b0cc6194c38b8dc9088202fc18d8e6d0b6e39bc73897612f06122c2d480271b5613440c486b7016638fa18dc441017e1c5c6e481db063638ac2738e711b5606240c386b51c7e346c70783ef098653c4be58e590122350c321c2c72e5d0c6e6d5871706363722220c7171b921e0473584410c8639cc2d5857b1cde51647388dab088e359cbab8d890a5e329c0c385b71a3639b43c1c4c30b51110638b8dc90f0239ac2208dab030e1b1c68d47819ce6196c3298b532e2211fc23d8e6f1cea1c8435b84091c5511062208d428ecf05acbe341838f02060a220c4411ce6111c6b385b30ece39b43c195a71b111e0e2238d670db21b8c09685750ab91d9e73985b30a5a1c5c6e484db088e359cbab8d892c6636aa38bc643088e359c32d85cb0ca617340b387170b0e39cc2e685cf0342070c0e281bf0b5611846a18dab1cb236247358097021a101471f838f03061e0c3c287790ece5e5c2f08e6f2fb239b238bc1e728c255fc08081030c721ada346c10f287519eebb393e28c871694738431b83120c6a311c4c32d11186e07d93e30c27009cb3b45d78b9a173c2eb4575890e) (ReplayFast.packedGroup 6 0x19e4469445d9282247c1ba89be883b254c4f989b52b2e24b41ba831507c61bc41429877074a0eac1e088df0cf22482179c953136a27cc08e897c846f0c04c23420780a6013c335865f05e50116022867f008a454c33e823708ba455c025911d083a011433e94052226081c77184a51196261c14a85d5224e1a9c8af445d8096447420e80450cfa501488982071dc6454c23d86ad0d4a397c893915f22960a542ea88d4883b1a040224207840e011cb9d8fb085f71e440f042078096447420e93df2226011c7d882d7224e0b0402286570012015c02d804d1b2e3654bf6867f2be23b8c14a88db05f6232c3d98799040e14cc43988411802238220ec04b223a011c7d882d7224e011432b91531b2e3654303915f2fda19fc33e94052be2444c771829511aa175411bd14b08f2397a022c0471f62012c88e91531b2e365402280f701f208dc16f82e50cda5e4c35b4237808e3ec402280f901ee0214025911d22a608fc30486070d6d01160238fb1009644748a98d97008a035c0158029013e0284a04986b08b501160238fb1009644748a98045009a365c6ca82df05ae0b8c1728061228e19b406a848f2f26107435b84e908f65f1422c860b046e11744cf888709c658644008563106216e44e8445da2a6117449d8885079e115c223895a88bb011c02684e30d22200444087390f5e1c4c4a74447864a0fa2220c09f0cd90bde16282f687fb11d4a8743f783665dd21f8d41d2b8a08e2060c0e501810e4eb0181992f810a7e044808d025604940cc84b481870a7caa94065865e42fa031c5a90f5a169200ac0b3002a35e40318d8d01e210346bf4063816600546bc806300ca130cafb97cb1a5e038c1868d7e80cb364400ac06300ca0054b4484c32f42030c1b6437386ca5f5200ac01501ba0dcc0b781e700ca121c1c986d90dc615f4206836d0f4a070c2b0437387260dcc032801500c61b942e585d10da20b642eb83f11d0e39e427383fd2c221acc1a98e9518ca0fdc65443fd802a0e4c1f8837300c603741b686530cca0adc01e86e50da20ff41aa899087fb059cba981e72e3627c4b9d43f1880a00521c9c0650f06018a1b9c40b00290db670c80e31a95019603280c3881a0052032c065002a018c01e80c3120e1b1a032c01500c6037437286d100ca0db401393e318ca5abc031801500ca0db406e80270ca6198c0098423016a133c0b385cb0ba2584406186d90dc61b9436885a503ce070c24a436d82ce1b942e585d10da20c6c09380c32c2210041a94065802a018c032831b080e030ebad8d3901ca384a032d73f002a018c06e8665004e0ff4203885a802b018c05986e30cca1b942e585d11b36043400a8dcd01ca03c46998dbf013217ec18d97a12c220db408c828f074e0e4cb838dc514fe0dcc1da8b6a802b02cc6cd810d00c60fc40598d9b00c6172c2e8831b1a66038c04b8dbf2c221acc6dd845d0f4a004c0598dcb0826375c02b8065007636f45d881e9002a1d143f187a12f46030c11743f1804e53c46e84393816636ec2fd8dbd03d21b94368832906a6584c3ca844707e2371a18dc03d0ba2173c220406380c60c6c07480df1a7202cc6df80dd0726059c0f381c31c390e4e0748d5d0316368218dc31b07250b6636c86e305b215721fbc0130b9627bc28f94591aea354c2ea8cd28727018c07580b31b9a03a42068e128637103403180e901661ad46df42d988f65c7a031c0631a3a02cc68587a505b1018e0598d0b00c6212c68440639a0e018c0598d0b09560b6668f80f1081a3442031c0631a3e03c468880b3081a342a033c16703cd018e0598d0b0026104c683806300ce0b6468180e31a221acc6958d09021a0fdc099877b0fe611342fa831a85b302cc68580dd1a4e0b560b381c303cd02ce033801301ce038416a80b32e8e340c35985fb1a56343c3d28d1d082617d416c8d071a1204340d1839309561134b34972689571e9468e852d0a5e1d9c69043938166039c16c8d0700ce5d1c0708d0305aa17ec68786b31a561e9468e85f51a12068c25580130826013c06e86e50b9a1b4468287810a5e3484243949b0726344c1ab8d0d065e0d945b84781ac9620ea255c0130b96173402089d70baa343216cc0e70166342416a80e11a065d1c25582a70166039c16a80e11a0617ec6878d0d00265d1c3598d2b0baa1e9468e85f50b96173416c8d19034e2a0c0e48d26895734242fd8d0f0d6634ac33286e51a2e0e9c2558d1905b30b64b368d26895717341c789730bea1e9468e40b381de02cc16a84ab06da391c0c48dae888f018c03280dd06d259ba059c2d508ba038405984470f4a351400982d50d6635442e885cb2c2234d42ea8d370bea10246a48d510b96173469d872119f1111e07080b30f4a351400982d50d6635442e885cb2c2234d42ea803d01ba173424384471a5e117469b85f513b2526c69d8365180d111e07080b32f5e353a0c0c1e900ce01943cf879d0fb608c4bc083750c5102ce027803d013250ec16a85fb0d6617442e5961100ae0374372844701ae0b0442387810f4a02cc08380130cc61b8c2e68d771af635f46c58aff29e207a4209967512e616740c087a08f4b17342e791ea8167026416a803d0c3a02ccba4478185aa0264223803d0d6636646dc861d030a35d20c0c0130076172c2e681e90baa1d140c08ce2888f)) (q (ReplayFast.packedGroup 6 0x40147fa82c320450b6e18095c505d2506cb1e4291802e1b84a46946684db05440a79334844b2a0452083cf14a503360a8813280f714ac35d852280871f543eb882510ee51ac2c74041a43a3f4c26d921a807f005c028886e807b039426d80cc80370d8cbb74017802e254c00d83b50079006e01e801b29a221ac9e792a500f500f601f801712f9006e01f803d0086006c4b580410f5900f600d803d00821414112801b0082010c179826d2cd6234c1d98947254a1f5c43b82db13b509b6112801b03320a44469826d1186232446e83b5254a520c9d1429185e60ecc1128335254a1f5c43b87310dda0a444ed43358cfa251a112c01b044a010402187ad11f50bce00d8041008619bcb35848e8523010402187ad003500fe01f801a84eb3e1484582c9213109be7f282c52401020633584d080ff402c16292ae80fb0cbc8f2401b84de006c1d5801700fa0f044f9895311be58744da8679062a0dd44e7407d802e0bca03dc017044a241200dc01713e600f40208837002e09bc46f801707720894482807d00f6006c020807f010208e44a9838b06ea4a0495682050456278430a89ea84df005c496423783220614775401d803a4c8c19890b080e308ac2cf406586620cbc7a1401d8656019200cc3d304e9005e1488677046e08941378017072e246c4d888f3119a0ee438386932a6a0f6449f401784de0a442518225002e00fc00c835f1175006613782910946005c01f86770d260064469896b04e20ecc2c640198522128c00b803f0a360ef437a945d29a221ac9cd94551261005e0388019002e0074539426f851e09bc021956b0a3509be01e804104de0eac41b426f846e0e5c1378693066a0a4433b95350e0e1c4c4a643978df2246a137c3350522089447186f90d0219dc01e8041106a0c34a5288e905720c5c1378736866b08dc1cb4291846e0a4428e88cd066a0e5e112803d008223cc1e9883512bd0cd629b82250082010c19a867111e626b42f683970c2e26bca2788811082534c49f433592361be434d953906691a6e38389b08a3b0a4402080430a6e59ac28dc225007e146c1d583c50a3a123c45d94d704eb09d435c451b807a010441b851b11850a4611b869b052116361e9858c86bf23ec47488e50dea0d7a34dc199044a23cc4c2826d135a1bd401f945d12bd0a4611b869b044a0a449d8886b27365154479469b846e24fa148c679044a238c4948693077a1e6a11bc2370521185633e8396866b0894af7873b0d2223ba148c3350522253219ac94d0e0e00f4021887d11061d243a69525126e19fcaa7894109361a6a11bc2250e2608dc47f8ba711d2089447f86f700fa00f4020804300fe20d445d803f0716238c9d883b906ea21c419a9592807f00fc0208199077e4efa1cbc04100864fe211bc237072e515443e87492a4a220c3a6803d008618544878929093619fc34dc4d10fd6516464d46158dee56c428d4397a8aa21f43e883d922c20e5a29bc67f0d0223221cbc87d0e924ec401e8041072e25dc41a88dc872f0e5c43f4237844a00f402082370c2a23d448f89bf28aa2e9c43e89630e9220d49d888ce846f1bdc28d8679046e1c4c37b82250a6e0eac1df88e907b262aa29bc1990e261bdc112803f008253d49df831311d2258c1ec874a8a37066401f803d0082146c5d3851d277e20dc462451d878a0efc462451b807a010446e8505878a20da22ec65909a1107683b90d30b6e43621afc713143909b602080430d0617c211bc3cf07662582112c41d0da21bb411b8781044a24fc5d3895f2b2e1a9c48d4225846e1074368822504da24c4a84886b27360a463d7893884db08943c08237083a1b4438382852b2e242c9d8820510e614dc41c893729fa252c2e6869b27661fca112c225077a08da112c41d0da21e045d394d110d64e6c11295970f5e2562112c6d10dda107438387810b865344438851b06be21642828873046e1e445d38679051e243422e82850d320f8c18482eb044a09b49d9890f084e14dc148891486bf1b441b78781083a1c1c11b85c30f2219e4376831306ba0d7ca9a86911229146e3688781083a5344438881d0e0e08dc2e187910ba61bb4a8c8727304a146c42c83130a3a0d7c3818927123a18f4aa7891e8a3b01f403f838b03320ffca7a451b807e010c28e851b214e0ffc85a4791a7620ee41ba831531351e0611b841d0da21bb4383807d008601fc3c88871103a1e541c58781135a251c491837507720cd439347f3aa9e25023c0c04100861e0433e85ec866b1ef41ba83152d560cd428f8e288f031e44438881d0da21bb420e87070c2e1c943c087f306ea18bc4a547f38f2a1e0431789268f2b1b4402080432b2e1e543d6c67d2cd51e564d68947023a25aa3c8c2370cf256bc3684781846e19e436886ed2a72520420e42378da210743c088cd046e257c5d3893e8f031b443c09597046e22fcaca88710f7a28bc46147818f0253044624781883a1b445d394c111851b4636894c111b91b4633c894d077a107438989b10dee5b04348899a86670dd418a83328d5b1a44b6046a7862a0dd4a9546a5852e49f2304d0731e1e062c8b84237878208da2fdc1af2215175e8f38331242d15f68b495ed21fd139e83a987922e5107620e82f289c73b04835818720a112d60ac90aa895713ac9c44495a2e2147c824448f8ce2) (q (ReplayFast.packedGroup 6 0xf4c1e78a8c8e9f2bcc3a78ade91af220c3a693c28e9f235c563874f15fa0f8c1f28a93140e1a4c0ed969315f5235e57e8afb174e2ada3a7caf311ae2bbc3a78afa91af2bf457d88d7140e076c6278ade92b70c7c10e474f956e2bf45d38ac70e2656fc55283bb0e9e631456b48d7956e2bf45d38ac70e26235c47d872f15ce2a9456b85690de60dd4b6587ae90db036c06c8029010a08e22cbc49f0b2d1f4e2df886d0e691bc637887d292b30dd4386872692a70fd41a9494fa80a251c9ef494d8cee5a8ca70494b8a4e21aa4a3c62f31ad106e242841b087525064b883cf07b22c1249fc27b22f524e61a9831f047124de25f8436819703fc15197b10195204e024967108d20c1a2bcc1510af2204c066483f81de1c9c39187912ab910f61df883e87fb00dc0a980ed0e8d003e12a83fc801b091cac38765018e0034007843c926315040df8140925b06ac494c363026d249e23d9402924b0574bc549238c0a4f7a167c677077a0b3c9d5492183ca078c047491f8932108248ec02f0249246e05c80bb004e575248ac03500763dac7a387211ecd2446a288032921f00d401c803b006e421c75c84c921050cde37c8336875f1be41d748fd807200ec2edc6710bb5236640587b88b3f0f642cf43af807200dc1d798e48e6300ec01b945900f50a764cc891511b219e414e89bd288e27a214ec91511b219e41de80350072246c39888730f560a7413888fd04e625cc3fd890f13aa266401d801312222624341849b2921246e37689e6921f19c4a6894b1121d24661e09468922b27a44cc89e70dda1ebc43e87492b2a1ccc49283b5078625ca488c035007660f2487c0390076176e37a85da921b06c40a78363042a5f4c9f8461d847e0904046803108b5005e00b861c920f005c4834597802e165a380c0170e01242e00b9892920b005cb6748ff802e5b3215ec017057923ee00b942691eb005cadc48f3802e6202477c01730c123a600b96ea91cb005ca3f4457802e115a471c017213d238600b944291bf005c9dd48dd802e558246dc0172935235600b93d691a7005c9cb48cf802e5a62466c0172fb9144e00b8512860b005c1824865802e2192465c017294d232600b948c90d3005c43448c5802e4e62461c017287d22fe00b943a90c7005c43148bb802e4fca45cc01727ed229600b93e88067005c019408f802e023a2cfc22b0b3d228614b82931e3d22761da8abc8ddf265c1ec83d31799148633886ef2ab21484a29459f8b3e50ac5b648878dc61b6c36f86d31869221634887110e724ed49de486f802e121ca444215829e04c205bc08d097e02dc10a843e853f0a7c10bc089011a0494095802f042e10ea0f5c6f103d50a6e34b829a85ef038c17b485d809a217241fc31d107d07f601c81fc86f30d9c1bc484b8df254aa423c68116b120d636f83928183011c06048318df225a2410c1612c3d112623284488fe7097cc004349848a0d22312c5cf0c491f5e06f9578886319fc21847d5833255da3e8c19926010d4e0cc835286b306641ac435583320d52381c1990e05011602480448f2b0664b24478b861a0f04bfb4529849a14a23c3c1992d751e0633e8cb68e7700ecbdc46ff802e122c13494a68d7f0d345d74505876a53fa27ac4f52a0510e637f95fa884f06947d740258e3661b200fc01f004a1afc4c64025803e268445c878b13a5007e00f8795004a01e439d850511561afc44e843909d6229421393788a0b1cec3c0850500aa013c028878722a114163ca873b00ea01cc02781e703b614147f047818f021cea3c5c4eb0f011b3636686d30ab91e0602780510fa91cee00f8795004a01e435f84391306228403a807303ce5d040ed8f1124ba129492546bf8fa21e0200fc01f0d7e228448c873b10fa1d244c783bb2b951ceeae8893c8d7f1e2c00f87810e761afc2d947d5a2aa141481746bf8a221afc9dc89108d7f01543e086bf1316581ca4047c18a224ee23c5c795003e013c02884eb22aa40bc28288910df2540c435939b0f5e22ca282c0550a09007e00f878b1132225c5d388b28f171f043ca801f00aa013c02887d509d6455481785058a0a1e2a3eac85112b91f063c087c1113a1f4624d859a8f831f043ca450580aa013c02887d109b614148a847d180aa013c02891550a0b06d41fd85048f8301d4039804f00a2079c0ed94d8803f1e5403a807300aa013c00f87c1130622740f381db0fa2495426d8fe08f830c742e5878100a219dc3e088a10faa16cc4c9915d025e24f23eac199084a24f438283db2b761bb44ce47d180ea01cc027805122aa40bc0d481e724b91f063ca801f00ea01cc27581e72e820efc92e8f71032a4d5200fc78100e6007c341988d07864f8a3d6cba711311e563f589aa8f23056c0ac87268f0316c439d804f00a222843a5d03522ba06a40da945f24cd1cee02a804f0f810d5e0cc83568e6f1504ac246d18da2516405f856514e91b465358a690ad229ba35cc163027e05142a996828d4f53b406c80d509fe027c34c93e08d37005c6114615834604ca2c7c5d50a3e2e6a2c6c155065e0dfa29bc03501d61d4a295c46d007603bc0ac87508a4700d406f87468a3b05acc4e451b8dda1be44104505a6c2408c26d9364891f11b423a9374877300dc01a8eb6872705ac1c9439787060d7ebe98136866b0b1c16292c485e7) (ReplayFast.packedGroup 6 0x23741aa4331992a0cc4196927499b70d5415586e5056100361b2800c95fb012457e4cd7863e0d5a60fc04d0092440a608c9a121e527866088c1f24ea094497147cfa9ba41740c38eca89c71f3c27189e1312a4122667c2372099332e7768191209d2d160c281871d9d27364e68d0b168a34140c28d08998b09a44cc4cc3832a3be2660d2311e22063c8b94cbfa21248fc0d89172866b0cd41794cbba13606348cd4cb78ca6199415d4cb5a16e06148d84ca98cae5622653c65131b5326e92e8c9b23a52f5693491df030a43725d8cbb117a9328e14080d6994341e478a818b22ed0abe15082ae993f062c7864c9b830a434264cc27b2aad325693b92d7065e425a641c32500650ce619c912087e744a498c836925590ac615883f298fb3ff497b85e1233131ee238846b26dd175e2eb906320d20cac8354c7798f631dc85b832f251d01f6833807d240531ee63b832d0656421263cd09b25be0cbc93c4c77a50a42a4198931a98eb013402580471fdd315e01b803b006a3b12075c0eb18ad2bf60268afc98e7119c236914898e3094c126907c97ab2f5481d814f20d131a663481a70346448a634d1990356438a62dc04d0092453257bcaf7206d3166121823f1481304660f8c1081d703b40754c5781d603c40748f0c95e300dc01c80351d7126064c08af10e9d314623e94e4891f119c2474c4998924c948a0836525813126624912d06c24462624c36306d24ac2622c36306d24aca4efc36306d247d22bec9df0af922fe08c88be987f06c48b34c33807600e48884bfb80922fea5fecfbf035243aa5d7c04917f9276e0768bae8afb15f44ed8fb3036a437a5b6cb6d175d30be0d181ab23812ec60a98bb09847093412991e696db03c45b64c1f84aa09341298c07251530466038c0286e704341b94c0784865bcc5204c03849e095c93f4c0185261d3a5fec04d0096445a5fdc04b008e3e725efc04917bd2fc6029825b011d175e2eb832d065e47a25f1cbe3233206d48714be3836606bc8914bd18b6e4c425b8cbd116e12f7e0238f989597095c56544b5937e12d25ebd0f1035646f200dc1b100352f560aa8153029643ea4ccc04f13312f465e881a503463dea5e8d03b035e3dfa4efc9db13be06b40d58f96977f0ddc58f4bbb84260e1c15540eb81d6039c0778f3a81d73c0c075920c97372e6c7e880df1e052ede5db8bbb01d6039474f4bbb9e1a037c7ee4bb781ce03bc0708eac87434c341d09304976305640a6903e975f58a4b1290009737039c0708ea297070c7c19088dd08ae10824cfc14f133d2bbe0a98aee96e33df482481a920712db60718fdc96cf12fcbd64b5d88ce4e125acc05508f2023a5a9c02702852cc60d490ee962707d49ef835895ff1c6c9ef4afd808e3ea257dc0e301d23a7a57bc1a922bd2bce0d48ee295df055c0a5910695cf05340ad904495c7174432986e529f20d5a56fc75b2c410e8602683a095af03b40748f04959711dcbb24ac785860b1c7c14ac38aa2051a486c10d12192af60b28582956f0fac2074407880e0d4cb0882a900525fd2060c0c10ef52a5e54b8e92954b0a644af4a978e561692549c72b0b5d2a1e29684488ed3194c33184d08893136c2f0876908912a16787818f22e12a0e7899175031e48ca53fc1bd2b4d179e0cc83410dd110fe2f3843e94e7012c0238fce94d329a4970824d251129a6127825324f5290650e8a4104aa091c95a4a41943a4a8c12592e2943b092412b82532555281e1968331250527ce2a5888693e3095cc3d49ef8e02122ca9947c584b608e2008c24f06c65e143e187c50eea1e5c008813093db052c1b1801b13d75f4c1bf49e9adfe32023e7c4e3032a1f3a4f3c71b0ab9278e7ea9167035e43f24f0c18d031e3ada271d4c509c5277e874916903523ef24edc9db0366069c0d88f9893b715f40d281a31f490036162800c8bf727642fd81a31f6127668ba85fb1fc5275e7f48fff052a3aaa4eac143039d235e46b87ae82db05b4081869a93a309ec342c5cb0d0a19b2148c6e5052114c69e7939b06320f3c29849cf833262ba367c6790d9d2706ad0945490f707bc10d4579821a11cc43d94590af126fe0ab815b02ba41a24dec0ff09025f7a4dac5e50bd2106c37449b1ad065afa2fdc1a50bf526be7db91630352438a4d6c02d004e0a324d5d05322d206447784961a47e431c0c291be864f00a4193495f92be25820fac1f50479268609694d9034606a47e3499f82aa056481d499d805a049a387c7130e1e1c445f8496192c22b2a4cdc18b030e41b24ccc0f7011d265e07480ed01c63c340e18eac932b3de48ee818b21b52646284855c931f0f4cb474327804e0c9a4c4c05304be023a110c1f10441228645089888d4b065c0ca907685335b54352829305323d02352c6a51e450f367ac90bd032248ca112c22507aa0f324c6c5d50e9d262e4fe81771585262694782951ea513865e28bc1179213845df43cd980a0f346234987930e2c0c1ee8a22930f0f641ed8a0e92c32a3c1ec8aaa92bf257c4b04985807600e401a8f1c9307260c6238c0507962d7a4c1c983164e0f645e4498387a60f3c58c497d87a22f3c1ee8a3692ef2cb450983db16190dde1e7837687a30f4c1e583d1149125c60ec85bc92d743d40d48fc892d30b84a76866c92c72c141ee8a2492c32aec1e58a9692bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x73c1e483f5076a0eec2568415183212ac61344ad895a1cfc43e87492ab222146fe8219182a562c6254885910a2df26ffc69911dd0d2e6ff93b90a321b6c37384fd0cfe1cac7018ce3024a04a4044834b0d5e33049f184bf005253e2701cdff093619fc34f88689bff378c6718125004e58dc6604c2d8d020c346548ca710d1176e240847b08410b36211867f2ffe5b9c0e783c907ea0fe41a986b703f61a2434b85db059a2c022edc73f110221f441c87490bb61d3caf28b630e9e1b3c6164dfd86a65a7c37385970b3937ee33697b109252cee39c94810d221a4c59d4a99877a2a626fcd36926ca16dc91f4b658dda575a5b1cb6516362ca45d38b629bef1c443898bec910b2dec5bc888516ed37d614a91e8882b105465785690aca331a698c28309bd09b6698826d221137b69ac92310b6e4d526f0cde124cd379e27e84fb011d378e045940084fb09f40194de1a71a16dc9c84ddf841a0d2a00cc0bf06ce20bc4d380191855367e34f8d9e9bb72a2c52c8a49023a29c26ecca17142204745094dd78cca1b94a1c4dc9aad21eba6e3cdd3030e34923a0c7070e8136f686391bf03163d822b7c71b0add36a66d490771e26062c8ba4dbba65a403c8d58449265d36e67b990d3031647526d7cdaf1a87350c16182c71d41350e6a18ea69b5f2b1c0c58dab9b560b0c1638fb49b573ef41629188958f2b1c84882c51f1536a66d4905f030e3b326d4c191030a3bea6d3c6832db1368e1f281d289a7134c34f866c803300645a146a781f21a9a6cfc6a90cd936760d981b521e5366e235847126e536668b992551fc2492c224925c9b2f43947dc81a922c9365624584870d6d32fe65f8d950356068c8df4d95a1e6069c8a24d8d88ce11b49b94d8b81da039c7a04d899b1248440748f109b1303b40738f3e9b0f121ca0142a78cb6172c32985d1054e140c35b4d85a06a06948ee4d818cee13ac3e94cdd8d163372570cae10d6d35fe9cd945a9afb4f1c9db873292070b1c48149e583d227926b1d4551471354e912920106c2490a1bbc37707b225da5f1cd630b51199e5f18d528cab195433384d09af7104c232844c83ef07dc0194d799f320b1487b4d77830a42a26bac3071ae320ec099810d2091276616e8d0a92d725ac7e081a921d925ae0d281a31f5117ee2fd896b13b135ae9e585a49acf5e840eb4d65a4be06148eb4d63ad6216921a8c25104ae29041a892748c2b043430a4d5f8dda54d26adc0bf06ce29aa68fd5811a3d12d60a984b4932f03c44cb437787960dda496c14d125918560a686148a47011c291458d849e163217bc24705ed3566122963e85bf027c16f414b829659f2675c0fb19d531ee23a8c7a9807094c6014bbb878a2eea6abc1670e2d2b9e0a98ae6926f120449b48358db620d2474c02d11d109de01c8276821700dc085400f81e2003a485c71b12150af60cc82bc91e7066447948ef8e5623ba6aad089052a3b326a9cffd1f3e06c47db4d379ae234dc6e946c38d863b726a8c3dd07aa25da6a0d7b11a81353e02680472055333e0268cce9a931cd437b98d0980f073c2a081d486f302fc1bc882e8c3b181c30e49e1980e27826a3c36306c2446a6a1c2c51e55350668493e29a7f63844774c2398464794127920285bf0b7c9fe46ef8dde34fc62983cb181d34fe3778b689a770ab49f3808504391946328865905d534de0c28db49a6b4d748ee818924cd338e69a8ce320ea062482e4ce39a6a064c6714d35a17648c40c291b49a6305640a691309a5f477486d818524cd34b67bc91dd030e499a695c293052e3bfa693ce51031236d268fd2370482347618f83529a37054c8564c8391ba0f1c9f68c829a33639cadf8126844723241114d179f263ac40c58fc69a2700a40f9885a9a234f04aa983a49a1f3f2c162919299f333e49334cebae5659da57bcaf724d52e6e4b4886695f72bec5cd400d9e0a3a7c769800d1e01332e6658187030a3afa64fcc9f20b233ac8b74c9f993e33ac0c38ec6993f327c8384c95868e5b22198c331192921ee43d866c9a1b02bc45f8d089a1707cc11c4d098d0e0a943364237846e4ea2198c331212a0cac83d4cdb878a336a57dc0ed15f5341e0c5818d1ead256e4ad85df11b9341683081971df92db634382ba93b7276c5b64d03927e48dc15c4c79a13631e496f89ed25f133fe1b2836925b133ce19789ec96634c2467980e3205d1f3e3e78cff034a2cc267fcfc303463eaa67ec249257d0cd619a90ef1f8606d48dd433599fa0cd47d54cfd836606bc8a04cf399e64c2267dc189030a42fa672c1871ee13046b7381ce97fb02d415997b0935f3f645fe81a503463e9a4d0c9af134206940d18f9e93433f440d790f88f9f44147ee81af22dd139e3e784e6884f30444d0842729b10cd60d8901e85e70cd41798ce525f933e68ee81a322b933de91d9105036245ba1d0d09b006e0e8267ad23706ad33ce8aa9331259640bc678c14f0019020632c8080998712740514cc19982330c7ab81872369330e0c48cc283eb4f7c0fa8356999f01248a84b45968a33c48304237999e08dc0c38ebc99e3064477e4cefa37242fc0c58f5a99d706140c88ef499d3194c33184ce89ab194c33184d49193256c1aa445d8746232422e83a492b7256c1554ce7921a4bba672c2c9254d22fe37286e3117d338e0c6917299bf) (ReplayFast.packedGroup 6 0x1ea42734bad95da1ce25d0c0b92a8e02ea24ed52f099e12749ff808727c52e4e908919f030e3cfa5bcd22130a642b25a5d829031206547754b3f9e6a46540c3920295db1c445764b2f95522cbc5de4aa187760ef45504b2f8dda56c2583cb3515a62c1cc6c8c8e960f0ef45694aed8e0e1c4c5f94ae5830e3d6a56ac6ed0e452b3e0b1968495471bdc3768c308b7716ec64748598fd61eba24bcca5092e321a425cb3f167a2e9c58847eb90fa1d24af347cd879e1c4c18c83b5085314c465c84288ceb0eec1da8b788c4b0eec1da8b7e8a1b171c28688588a4f1fac5cc43e98d0e0ac4268431387ce0b6a148c82f06f21cbc1bc831307d237f4664837906260fa442586750cfe37f41f28527050a111c34c834b06121894a73829105d6034401996e5309202fc33c87cd19ba1e6a293c37906260fa44258dfd0a4e21acb0445278e224e6c39c869316a2142c293484b95da2b947608aa28ceb0fa41bc831307ca169c5678675050a1a641a5830905d65e842d696e526263de414a92a08ceb0de418983e90cea2e846358b4b0df213d45f64675959e37f4425869316a22c1c33a8b2e959f2bb45728aa30cea2b3a425c7110afd19be43e87492c110fa63fc837886271fe4749831317422b9464486790df21a446fb96c084f309e414284de86271c441f293ed1d261fe43968ec504f20a14223869907d2081c33683130cde19f456a80bf10961a443cd484b97262f6c64b837510952b5656a8bad0d593b16a50887d0e92579c05f42078942127c10380329d831be42c44eb9ada22412759c3e52aa933266448d7d1991332e30b89c0975b1be437a8bac8b33018c2cc43cd99960f32758c6970e393ab6b78821f0d3a1a12755c4b11b3d34be2d68d2e9d4f54343be4ea182d636542c14e9f9d3e06240c690789d3f41840c9917699f746e467d923498a305ac6284e938ff20f94adf8dfc9d1f4974672cce523a519ce3398dd093575d246e2499b8dba5a1231dc63b0e691a964d5899b1e12061476143cda0d23c140c5916486470f343528f1303263b320fcc289064607e2745cac70322350a678c0e319e13a1616382c9255139fe1298e4a9cf746847a0818b2141007600e93469ceb46bc859818b1ea1007600e91b89ce730bc2ce4e71a012392c96b401da6464bcc89f9295003a24321b9d1af263244d49a38373256d39be7a190a30316468a601ce2b292d0d466018351251609349714bfd9cde2ff405d4e6f899a3502736cdaf226530be39586570cbe126cc1a4c2d985a30bc9204e6b98fe15b464742f181be0bc2734cae715de41ca61ac199186937666ec906c86a309541a847698026108c3b44e658516028a469c8d30b39398e9109075065e47ba72fd1b1267e06c489b4e5d996e179c15a4e5b806e00d47604e57990a15a463f4e2184a609549914c678bae16dc63b4c5f98ce317a032cec100ca3c62614cc310ad230a267bce2119ed317e62f856d18d936766ce9023228a06bc8df4d9d9b3a3f1c0d88fae9bb33dfc0d990488c9760443254bd797ae45c491e81b1220d06d60da8dd9228606bc8104dd9836206cc7d649d19bb2287a31bc9d104f65c1231ac6370c6a023a714ce291fa538367068e5724793966240953a9caf38348b881b31fbd06d67e291bd036a43c2725c0970366190a723ce4701c6037c7754e479f6e03a474e4e438cae197c35b4c2d985e30b271fd025238206bc8a34ae18cfe2b8271dc485131125f61eb897c9c6f012c0238ff69c3b0b0c12396648bd72a5cb3d41ad835a069c2f541ada38206b47e44c2f9c3a30bc87a4e2d994e5932715c6590cc21ada40cc03510320a72633c5690aca319a714d16503664862713c04d008e3f6a712c72b0b265dec3364e219c42069c0d191409c4346ec0d590ee9c3b069c0d191469c2b06940d18fa29c1f0d8c10a4bd7ab222f5a706ce0d237a06948104e0d834e06b47e242cd859a38342d68e909c1b51f4166c2cd1a69382e13f8c4295e73c4c5798eb29c0723841aa4dff82fe46d2166c2cd06f223142d64dfd87760ef45514ac5877a0ed45624df5876a0eec5c04a538dda5fa250dc6ab081d08961128c4714a60f6c5e44a0588120d4a367ca53150228143678a1a859b0b3469a4ddf82a2377a625c0ff18965a226f6cdf51e0d377e0ae90fa95972b2c9078fdf243e441c67891fa9a4f05640a6912e96eb2dd48184c4baaa6596261ecd271ba530b68ba81b122152efe25683d908290b3616685ac96eb40bc2db8fe090333c0440c8f14898b13149f14b6b8256020cc1a4b478aee073a426c84d07762d1c1e98b02968f0eec5b54b418b6e34aa580cf4b1dbe0d947974acb959603b407090029597483c0718fde92ef2efc4bb4ac1930e25045ba48198bea3c2a387c15d1595145e0a79106895b12b42b68565169912b65a38569168112ae387873c859b2314166434b850a0f8c40c42cd8e560d2c6f08ded0956126c33f988d099e4ee46ff86e70a32145c25697a10b6622146718129059a33841de83b5160222745608a8f1556167c4b94885aa625b8a256c4ab2772145c28c86db0dce126c33f834b099e6234395830d10d202bcb1e8033041e377cbc48ce289570d2c6f084ab110a12b467148858d320c243408c3d07ce16ca255c34b19c612ac256c91b198112ae67197571bc237b461685b32f96)) (q (ReplayFast.packedGroup 6 0x2ce617482f316722d446be8b5e972f33c47ea4b919fc247f4884922119e248425c7c0370072418a4f6d1091cc6488483a89ed247d2bbe5778e6902a240ea503caeb140e4e2c238937697130ffc3b58d10970f0134023853520523fa481389dd20591ed63da82fc970b2e14764818720b52e160c881851ded2df65be8ebb030e412a5bec191030a3ba25bdc2472991245e01b803b20dd1c2e38591628b83170448b4b7796ee496c237924696ef11cc236924895d711cc575458fa3ca01f490a858f24112c1e8d38d77243926fe9078721242912d625a89bf160d2d3e4df8b00967b090411f8029010a035a59acc792249244e489922e95330eec54c4b2f82b6377a418d22f106246ca1b9c6ef06e5125e24b8c26961b0dcc9a0931916171c849a34b07a43e2c060aa815920e52bae236847526fd2a7e234846f26dd2a6eb438fe8940f11bc23b937a907320e4976499388de4d224acc049008e3e8a4a5d227235e0614859493ba3663d540c590b8925324a48358157245d24be239846d269524ae02580471fd924a60ad81532171245e65a922c922762b48d949119602061c8de918d06d243c247ed04121ce062c76d48c3aed23712460d0ef1f86469c8cd8cf12315189e98d913725d6189c80a4881829e24a243dc3631025217e39086ee9083001441c883f226e4054313931a907f16dc3604839a63a44e480b8cf1257520c60c38f5490233d4c8d8818724591fee8738fbb19e2461a3ecd04f031241a232ac7690caa505a1d6c3ad246e0cb46248b0c865b0cb491b8dab031a2b1a196c32d058e281c840832b21490cb63ec832d06563e023eccfb9031a3e1a3d5d013226a33c495b4757acca38743a8c2c71fd908868d890b703163d4a0f8c22103e2369a032c065052a41fa385c18d20cd1b068b38fd524521124915464783da344a322c265043512a663384a88af3414482090b920d616dc2bc462799e24ae22e0c5c10312064c82c45c1a2de063483845bba0322fb489d458b9d3e33ea2c4c7a919c514d602680472019149623987568a1b468c8518185242d13ce7c481851f7513c695e8cf1227513be72591b4895342e419792908923468c7389318888f4d6c297913c88735b847fd43dfa36e42f40c58f58818703f4061967a875f062c85d437da4c23f8416384ac86f7059ca8942bf857e425a1aed6a504ca1a0c43d42cfa40e3f5c8fc93f52e1d0aee34c98a684f316b49ae42078d3209ec18182ba8307060c3bb4205825214649dc417d8aca395a03dd3570b6e48ca038c07b00e22e445d2820500f601c45c88ba50ff22a840be420596fa0ed40bec859174501c603d8291040a09e403887110d2250d443f887d101e1d240be82cf076a2e1437685691b92081c5bd42cf8a361cca0bec3e52ab21fe49f6817d07560ef4c7396512b321d3c46086d5122105f62bf95cb0ff22a7a038c29100f6081413c892f12562ef438586ed0ad219fc0388c1b170e579c438886b10ea20749e7874d0bb21c9c2dc85bd02fa11d412b84ef03ba2c2c952978a80e32ef403887f9165d01c637685690cfe1c2c495892f10e621c443a8841103a1d342ec87270b7216f40be847504ae13bc0ee8b0b0ea65e2c3ed8b9f00e207ac313427989462e5c48989170e222e5437685692a8616e42de883f10c2550442f42078326066a102c29100f6081c13c9435110221f444187fb0e921d341028b8d0dda2164ad883b515361fe45bb4279971e2ef4376952c840f2e5c489891717122e5438886772b161bb42b48b6510e221acaa185b90b7a204440e939b09e613c40ee85d90e4e520412b978b0e8e0d741b187ed0a1a112c29a42058cee4f14aec8195278505f62dc872309d2185cb0d407b82fa081403d959510d64e6c16585bb183901ee1488c3b062e081c33f8cd92b2a21c440e87bd101e0eec37c8415195e047c2c5852500f607ec360842315aa185c2ea85ed19a9081e1489595192230ec66c88710f7a21cc3fd8c6f09d6124433b947909522bac0528681040e2d3ca5f81fb10620dd45fa4207862e565443a874d10d64f3c1dd98bb030e10542e0420585225654435939b040e081413c82cb8d222eb213cd48107ca264c6478c8d1bae1c1c39c86930cfe2cd4a488285088e0c24b4088c2840b0a44103959510d64e6c43987fb040a1ebc63687f928f22ba2102c291040e5654435939b290221cc3d587fb0776323c62a8c8d0e0e19dc3fc873915a62c1c323864501560c249d584a9040a13a46708c8a840f1be4aca8cd910e2207420a895917e907fe317870282fb0a4437c83bb08721c442c495432b2a21c443587bd103a4e6c9e7943529021ce439e86470d26081c13c85690bb21c9c4ac85bd0b720dec1be81df08ea2f0418b83af073214340bc817d030a0cdc49d806f0ea2202c3a281ff0c4d09e661282cb17c1081e37c959510e220741e48873107206841c682070ad2176439389590b7a16e41bd837d07be077c23a87d90fe2189c47e893b0ea9081e6498b3d1bae1fe4223827915b24fb41038c5d059e0814a48867d193910e6148959510e2203c21c881d0df2331c2b4895917d518ee37989588a1718ec285894a95330ed454c4b058d2615fa427c3bb076a2c1231dc63b109d2aa61de83bb1551321e1f28eb885771a1c2f582ba98d7406489d931f17db4bbc67892bc97b7) (q (ReplayFast.packedGroup 6 0xe5c0e981d5027a04ec3d48ce309ce608c1ff83c706362de412984e72f96128c340828f01e6338c15298231a6e5cec160869917ee5fb417c9659096e126472187b9193659144c487f701e236346ca8de109f10e5e0028c9307de189467187a914ed00166498071034200141f2839703c607942058405038606fc68c8d1128d20e94c108661128236f42658d171cfe2f021cbc00507ca0e340388c930a5a068427784e719821ea41ff98391726094c66083ab1b122e9441f885b06c6053c1cb81370efa1e9c3db82fd31b20f82277c00507ca375c9f687f90e5a01c464997a1039e0d2c3d485511712608c2b78b7904a609040bd84d799c60eacc118c07173e2ce20bdc69f1895001664981a1000a05ec0f2840b07f610140e181bf09ae6084277850705d22a64b728cab057d13be6de84cb1a2e213412984ee89af135c28ad4992aa6525a26bc1d909ae13a45f08515246e30cc689824111021a5cb6295f691031a04c2e417b800a01c4649852d0342338c273982307de0ffc1e382ad16f20a3c129817b0582526417c81c90f661de4c118b7904a625844f6892d208e0614879417b99260014c118ce307fe2de412983c7051e139c15683ef075601c40d0973b039e301c5c789610aa212d44c18d4f007a13a435789bd181a2f546cd9720800b324c3d4817b0c4a22040ec81e303ca102c20281c3024e00b40108ba10a0e0ba454c96e5000a32ae80c91b5268629a47254ba189ae13a45d08a9925de40648da93431cfe4c7a5d0c8371c5a099431a821e9103324c31280710a5a068466083ff078e60e4147885b9726094c6c48ba505fe1ecc3bc8881107f4424770818721e518961fd830b87de33020bdc7a902f65f2c5d0830b039e078c0f28caa86171a04be58c9303420fec1f383f507de189491b82b7061658e4a948e2a8c4b189441f85ba82f71ea464981a10cfe05ec0ec81e303ca102c1fd84050386049c01397f505b6135c274885b0a2a2eb497091ab201e4acc1238e4a89af135c60693428a2b2eb41798d47109a1bbc58884f190b22c7a0bdc7a900e2324c0bd83ef07fe0f1c0e782a52c0613c217dc0ed05f513c6b9d8bf70d3219fc3d481a1025204ac01681070a2a0224b8d823d13ce181c35b96591b263a247338e971c6a0d8c39097d482f71ea464981a12e0e04a40959603081e1894016808907ce07340bd8239000a13c480c483f978206245c84625a63e48840c491aa81c309b49ac8c9112b24bbc80c923101c220fa0bdc1cd07ea0f9c1e48071192614b40d08c1b0cea2a64a2d828f10fa511431296ff02f606243be92111fc2135c3d3825301ca0bfa0bdd6ff04da05ec0c481332211264e49789928a9733ec2a58f04801b2d2c0c4818f001933ee0c481951dd933ce90f91a9030a42aa672d041211e3e24678909699bb40fc846836921491f663ec8193307533566a18f348a97063c8b241f780a2152c2a98551123e07dc3744cc996ee11b40c4819320a932e6373855c840719fc25d820306b532d608594b90b6e062401d91c498bb543c07480e31d4926369af9293269e0a644c64c0d930631742df4941acf2639c1d282410516242a384c70918191d4638d8a9130da18cc4904081906e310c3c6808089630b0c3a8444189621104b1344d79bea306c33a84d70d221c1c377960e89af37d460d86750b7e135c415485b986638acb26885b24b21a5cc3347aba6321eac972484d8dde25044264c9785863faa5fbc2e917ee5e8262ecc5d0dda1bba4a0c37512812c361268253048e49b22b9c15d02a215ca248c15d02aa42e21b9c83909222c341b987212372325c9794caf806e00ec7c690c11c964152652c0e301e24052612c155184932766fa8c1b0cea16f46e4882b0dde35fa64bce4b203915ce2b986ef2255324e5f18070992311dc2379350991b3cec8cd81872419322e4098c898b6e46740c38f3c9027482c78192072406483c87c916323e600d41b08249165e204a03dc07b26b530cea9492371a2520fe17f94b90f66000cb188c328d8316dc0c4919c83bb2cbc0ee8aca8b43276c41c8627165e11cc41f85a10d8131beb8b82b096f75d0c4878d690561245e1298b7a821731bc3858917297101f68b1807d241e042c83349bf937e480a5c7c0370072000483d90810c863e02167cc75096a2e3ca0794b9059e480c4df86ee972f47dc5cb90fc98df4814637906a98f3011c62a4c738b6e11b4233937098df00dca5c4c6d85fe52e43d9846708da31cc3bc883b21952bbe00a801305fe52e43d9846d0f8e31246b68e2f0b1a3792573cae715dd09168f191f3048a479262ed88310593156163950e987700dc01a80011d863a643218ebc984f0fe4206840303a61ea42714c25829e41025fad4370cc630ba5f6cfd521fa48148fb8cf1242d2faebd490ca96fb2df483242b3854a0acc33641198a2a0c9408c43af9eae0ebc8da4be1a63e42b40c691aa978343cc7e3919f19e2463a5d6d2fd20464ca48a28cf125890e5e1b18396974b46fc5d1d23f030e3d8243dc9a910f616dc672487ba2e63c4492a9109006a21ea4d4d1d9134b3dd40c392608a4b02fc1b389a5135214925cfc96119362d7c930907502ae37840d081cf0aa200f664d8d4f16ea0b1c01e8b5f8b6e435c0c291d8807b495483a9261007a00dcc194b51a1ae4cd494f8cf322b1) (ReplayFast.packedGroup 6 0x12343818351170e5a0c21288472dea076c1674173878e1a0414783ab096a001439581730d8e326427389cd0c1208dc1e680eb193e0ae42c985a90d9611cc12982af09a2006417f869d0b6e1ecc10183b9183e1d520b9c28f096a00144ed857d1ab605cc3048237079a327c23985b704a60ee42244173800a15f46ad82ad02e62de4c118c9b1bf2094c4f64173855a276c0b98681051e12d439585930b521324058890f0a4a177c3ddcc2304a631c4126818522f1177e17f87b30f32177ca5c8463140e1a744c48aef1a81177e024804700123dec7cd96871f41162657e8c6c8a4b15f44ed8cfb1a821a7450385ed06a22cd4102906717be483c03ed2090a3e01f2060c111096a328400285b30a5a103c28684e319c6170436385a92c4a128c26480c10aa2162454c89131036094c29285b71faa48ac914906b09b6147cbce45898f76196c45140c199c6138c2d484c90b82589428684b50a5a00142c482530bbe2a6448985250b6e219487e8fd5245203046b845df8a2200142ef8d190aba015445f87ba8b1326846ad82050e164812102c5b7040908fe35283cd04a614b45d88afd0afa08fc2c48b7d1d160d8450849958772389ca5c45e388ea11cc5ae45179aca4352224cbdf29710816c45909c83ff0fac333844882272cbc6938517243d04460ff82050f523284395800518ca04a409594750b5200b4089811101160224041859d0c4a60e466086570cd6197ca7483c71a7e0ae42d984ff051e087c2968b6b1c86178ca258994908f0a3c3958d9f0b66116c503852d29721122409c253049a4a0228dcc6910250b86381863c83ff08143d48ca1000a3194094812b2c0600bc0168027022604440458847078e2a6420788311186146c34b93b3051a0b74170837910ca1b4431e81ff2b3d146e1e48a99078e328400283eb09be0de417088650da2146c382971c90cb076c4f1451b9782376c28d98bc908f32840958083011204a4088802718ca19fc10287a9000a219436580d3108e16cc5b5c63d1a0657ac38148b1922a22c2423c8650d962adc1d583ef19d9081665080050452211c1d583ef040a2dd411486810e56173434b8b6a9a37020c0954b75800a08a4be594990f52355c68d444996ea11243778ac106ea292442c8a38840b0eac1148d570f521cac24d80b1040a04ac0448d211a36173434b8bfc9a432fdcb8d86ca9a375dac676c57d1bb6274428d873310d64e6ca4094551489211e4238c41811204aa423c6811aae103c39588470b9a1a5c6769835010603fc0938ce1005a087cb2e8c4099db33b41f548479aae103c68d83eb0d02211c13d93d49a371ea410281290256580c2c8802f0116116c2d9855d1a330fac36c86ca950b040403349119222487a418c831150a06540c48ef69a2f42748ce818b1e7929de002913314ee36bc50749ad935a04a2689cdcf1b62061c6904bc193fa28344fd8ba71415265641f8427132a04345e04d05a7f6116a67ec0fb104533ee6ae8dbf030a3682339c5a50ce53396bdf87849957132c9a14b3385e62742496c28d2cf5240e4968e6e803b240c00e48a3ac9a5c5c599473191461cc44584981aed226025a8c9d11bb60f641e98a3693db32fc4f68b510b6e356a650c0050b6110e6258843899273d3c8d6818b215d1f668d290a5031a4c62384c70d0e1114363ec850c984f1a5c4854be184fe554a3fcc4bf2fc10fce3fc83f3226a0d9495b4b859de6415c0c8916c8c132e14304499d847e0904044899c968b2d146504bdb8da61b7c36d86e330c52f568a19021264e4b0c67892fa9097212c5914ba1a52e4bf414a8f609723023427f47518d2e1d44acf4b7596ea4b7a224d2f725f246647fe844925e92dd696e91951ff2112496d40a79672029c14a86431f352ce674d8e4b1da11fee15f8ce50ff6062c76d8ea519e23ca253bca77065e3f9c8878cf124e129de8218f8b19e242424cacb9304a6362441f82ff029e58c43d9494180525072183d21117be4424930924b1fc245cc08680cd08de038c183458998ae53dc9278d7480e3095c67e4005800a0c3420683f900e20754bd08c2680e301c42c48005081a100c660492d925a063c0cb904e925b3afc0c68eec920734140c6818f1d9d1fe61f9836306c244522c4c005081a01c43fc800508060c24b9d8589039d01c603885ab0b49216e42d819503123b4242dced3031e437a426c03b00724a623fcc3f9000908a60958129010608a218dcb3106362e42002cc9300e262cc00247b7988a351c89844efa1b6065c7bc44cba63e4bbc80c8f57096f094c48143e187c2056468d43e1a442055483a431ba61e2dd42db9159259e33c499a42f9aa52617c120413dafa2594c1318880826f2f048d540059926001409e81e303ca0fec20281371a3234444ca413785f204f420283fb0816324c0d08397026e1ea40dd8dbd0996345c1298e4b0c86024c77c4137992604f4205840505f20e5c1fd800500e214b40d0831b0582141c54c92ef22763d5c9a1825306c6053c0748ea7026d0e5e98f91ab031e3d3217cc13d07f6079417c81bb0a2a324c17c87a9027a102c2028be107f6001418dd35d109a4db217cc005027a0fecb68840503ca078c0eb8d672f965cec340869917ee5fc413d863524b2379cb26413d800a324c09e83e50ff2368c0ea97a117b504f60028c9300e2)))) (q (q (ReplayFast.packedGroup 6 0x15740948703025600bc04595eb08b50cb6123842e835f365c1968fd3035e43ea196c1a503463e82193c3bb077a2a72170c3bb077a27e209ec327065a30fc87e4081800a328404082e1027a2a1421b82291982164c0028a8504521cac18486a10d562a6446189ad0cd910de186808085c302042068ca1010204f4271872b061a60c433f8a991356221209ec4030103001404082e119fa5c1c170808119421cac002876b027a5e8405d93e32aa6009ca8d83ff19c62a644d5967b0d120dae1bc886504c72f046ed86790afe1e6c4b6413d994202041ff8ce30b2605cc1fa828f091e1dac170872b000a1244bb584a90b82276c09e88810b16098c91b825508ea0e2c01f81490afa2fec122d4b9006e2b1c446413d800a1cac248976b13b6170409e868119c605cc147848f0ed61a74135820306d630cc1c5803f2f621ca40a4857d17f65fac5bd843719922744a5c83b9048912a62478220892309ec3408b372fd9123e045808d071512362798fd4889327dc51098d3143d110631197950b3510deb1180f1129624a4497892b0eae3874126926e877336ac0c28ac686e736ac56382c3058e06147e74331a1ce06a47dd42e181025c1c170432d8356069c8734327a44e44d40d191ae85c30ffc20584e2859f3dbc0c391d08573036caa380d88477097c68541ff806e2b1a088c46508de39da060c9e70b65020600280c128c255fc0ec811119421cac04080fb10421e140f386c702920ae420282bf0b220b84afb97f5153219fc264802b0052256410d890f07f614542d9852d04760b3c19389930216116c0ff83b910263294258950e85c31a041478ca1000a020406080fb03ce0afc2c885930222101415c81490e562084363878528c255fc0ec85b307f6145411d82cf066251944408a4105c21324503832d0cce0dcc1d6c3bb076a2892196cbfb000a0ee46578ac12972329407883ac85c3290400280b50056116c170866706e632ec6fa867509d60ed452542e19482001417086ef158208942b8843706e60cb4427443797f6001419a897d01e2213c42594b907e613ac49a42e185c2213c4259013267a1eac26d8e5e86631cac00286c70a2a0a3c34e820306d61ca44878379086e199c1988ddb145628ccb498691145110de5fd800507721bbc560857118ee03c4a5c8e1d04a610be126926c87730014170884f13a20cae8099135035e46ba170cdab158e063480987ab035e44d2167c1b5193a20e211dc6470476519430389e6857f51f4617859a85735184bed859b0443130cb81421f9a2e06d410f8221055e094c1269286855f190c72580931ded08868de8f5f0316431210fcfc51d5e062c7c84081800a030408882af1206020454c82bf1cb6094c10f822101e20ae407a88210f0a309449d8473059e0b04a87804911f90b3e00280d885732a6415f822101e2240c1298e5b05720b3c0238491127611cc62a83fb1ce90b3e0028ce485733e24752818b1f75087e04082af000a0304a30957f0222328439588df29de05bc10f85b305b21a9a10fc005153253bc0b7893b12065184abf88df184a0afc1298e5b12b20fec3578cef08ee0b3c1608c5c81030abc00280c12afe32846548681194e0ad462181ef043e0ae47168ce1010216a400f88688573001406082af0a0e076408884e929de05bc15c86af059e306c6fa884f0d26583c1e983bb12c50b3e4818e751276217c67742b9800a141c1f542af880a030211fc5d70a1a12a46338189065645f2085cce105c1030665080050b661444088872b01821aa4357869f02160fbc1e382ad09ce273411b83cd0d4a2d142d484bb0d96110457d885f0c121504ac6853f0a7a10bc11f42ad81fe1e0c167410b89c61e0c67140c182223284395800501825efc08583ef078e1a0415686c719320364a7489cd28810ab61e3828f000a16cc2a08bb10a7a276c2be8afd2932356c1568237079a327c3528253187652e42768a67149a0f4c50a42ad878e526400285b30a8215f44ed828f07562ec429e97bf0a2214b415682af0f762e3c1a884630b0a01d415c82cfa8fa39ca15cc28f0e56164c2d484c91a1a162463d869d0a2d0abe00298230b5213240ff410b800a16cc060853d2f7e1504296811119421cac20784e319c6170436385930b52042c54c955313560a9626f83ea821714340b9825319c6138c26484a315fa58945d8828f02161a741018b7b0b120d4423689ae821758940b982ff0f721fdc247810b09f1080e34e8c6e821758940b982ff0f621d84a5c810b006e00ec0008f8d03b62faa0b9c81b0e1606240c9904c818300142d9811119421cac06083ef078e0a3c340817304061b1c64c84e7139a182411b83cd01d6327c15c85930b521b2c2398253055e134406c82ff0d3a5e1c3d98b450ba61fc4390862c840715441e3828f075612d44ed94990032080c3048237079a327c23985b704a62652101c3ab078e526400c89db0aa20a3c25a8511055a080c3dd82cf0b522024a3e859d193630bc04384372c460a941a842cf855a1a0414784b50e56126c3e084c90162588c167835185fe52e43d9879900110b3e50382a50d3a2a7c7408d408013013402380090a6a2a6c7c742a598e62dda101c3c7054a0ab41d594990032276c2a985510d020a3c25a85110e5600149878cfb0b2616a468484c9123e243c34e86970bda) (ReplayFast.packedGroup 6 0x19a400783bf03320ca42738345067e569cc1c80c50b5e14b4a08883f04da0fbc2018cbf174a2e4c1b1817d86be4fc2062c66909ce569c33586610cb2167436d97c1011201d404188ef10ce0fbc201857d1a162cca03ec3c5001d007e0be8e6a803b16442d2400f8102003c3728665074e007400786650dca0d0a00ec3c10101003e03e8081003a003c114827f0acd003e00e807d0102007c00780fb07f6344200fc3f51711003e00e80810e5a0014363801f064e130c10184cd110a276c03e81732cf251a422e821f09721324207850d07920d7471594650d6e162c1d386890daa07c46d3890f001e08fc42484950e7e076c4418a730e9a1c3c2de400f803e0c9c101801d099201f4040872d099a221426184b9000a1b1cb3c821f28d211740b989db081e0f241ae8e2b074e1b540f8890f0b82162c23a85b3122e143425187370a7a2ec45fd8351100a003c0628525092a0edc1ba40c583b6219406282931f990d7648b85c109460014363869d06ba112448793e32f7e12d411f849503b629cc5bb950f100a03142468f7f031a3eca24aca3513f228cc33c8b648923076c5b889af10ca2ddc0c684952a451176120952928c9080e040807d04fe0e9c19286d527820a3c00f801d064e130c25c84c928d259e439680050d8e0c343c582f90b6614b410f83f507f6080c756850d02e6276c2e0858b14820224ac68b4f05fe2bac09f87b317f627c465a803710ca15e2224c69d0d465ec21ebd25b23a20614867407d803a02041e082290102007439680050d8e0d2c20183ef07fe10141e0801f064e13241d5845d2cf60d0c2d986890d3a1a5c36a98d713c250bc0f8807d0a4a0dd422483a9299208ac544857f141101f600f890f043e007400286c70986276c26484a30afa01f40ed87370aa205245398e291bb22ddc706947106f61f241eb950f0b1d11760028081003a007c19384b909861cb4363834b07de4fb420183ff080a0f041d5866117c238ac041835d2a5201f4292843708ba1cdc0a2855106ea123c5838cf30ada16dc0208a5e88bb001404083c1003e0c9c20283ff07de100c00e84b909862f8404186610e5a38ac1ae93ed0d8e0d2ca94807d0756149421b83a918920dd4247980319e616dc29a921880fb007c487801d000a1b1c26189db0992128c2be8737028a12d4706855118ea087c0ed8e291bb22ddc61194710f920dec1eb950f00f90f5e6ec83d706e616348f2437ba2d6201491d43278b52007e00f80050571007e040801f003a5d044628ca0803f02041e0801d0e5a00141f7817b0572007c05c809d11a616c215cc5b10f8216ca10fc0051ab602fc1b3882f134e2f9429383bb14a5007600e86e501021994b5c421b8b6e3d740c391ba83bb48f48de81871ebd04be097836306c23b5c870818721ed04be0ee83651e5647e40c3918882332d2c3b84065948e15a451e401d81020464b3c872d000a382ca3482b92afe0fecabe840d0472086c1d183a50daa1b7419286590cc20decc4789032ade007453b87fb15520eec4c3401d810259e41d2866105160e8c19280052afe08e410d812f121655f4481866b0dce1b7436a946103b2124433380651bfa2aa42d8859b064e1a44672821f0aba01541ad85df0b5218e422e801d09d21c8437e960e80cb0fcc5818065151904be002957d12065184b3095f5043e04bc53b87fb0bae37f2097c4910cce10bc1f98dfd15422aa42b4812f07b61b0c54a442f963a2c542b48b188573046404084e331d2046427187a9000a0204a348cc10d8a0ae4b3c85b1085e26745fd852d2c0620c470583c907f20fd42a58b2f15f612a4292837510b62d2c554800d04a61cf443f880f025216a40958731005e041c045845b02661b343bd87750c8a51c4b7684bb08d2472a322c52d0e5a041c19281330a921deca38977908d2470a254c00509c60ae457d87a9133a2fecb0188312cf2268425482531bfa2aa419381db28b61a4443e960f0e9213a423986451c56159a322c6451a5652e4aca88bc885f1cb438d842e8953219425446c5800a16ca2f6c3f30751177e33e96d8895302fc38f873310d64e6caee84a91809175e5508aa90ad21bf22a5c54b16b5174e0a7815d220d0466002808107de16c408c828511ca137c2d44589913e22a4275889a834f069c0d881ab22c9069e87d81a721c9077687f8edd030e43a208cc08102321ea400285b30b620fbc9f683ff08060f0420283ab0e5a0ae42be96030a4a10dc1d48375091e10bc1ce87a90afa2bec002871b0a9e267457e891103ba15c429a85b71e921abc52085d30b124a8c67f911e8ba700d466a888c8b13315464b950e8a6b277c87d45258a4a1c343898a8a8a4b291c3838a48885f14442178c4104710dd621b83a906ea28d442c8a288a2f3c9c8fa8187230913e64c38a34875328445248b0513f50e7636291a4823302041f793ed07fe100c00284050756139c3528237079a16c42d98593023215442798699050a0baca4883a90d460c941ce813f01124e7a279c4f10ade09045be41198102001420284e70b6216cc2c983ff079a100c11b83ef0d4a4fb41d5811909e62d842d444f389e22df443682411cca309a278c2c306c22c442788b1c89db365455e44b1a8de279a254c375176512466d78666891f2a0442c8a60886f287c5458b05141510beb0187a930c6)) (q (ReplayFast.packedGroup 6 0xfbc1ff81cf292e2de41298143047216ac26b401988060ffc03e80a72f42002400783bf07560fbca4b809d0c46077c26485b113b6525c007819906521cac2c893b30b661a2434e869700323164131857d03b6154c2a885411bb238a49228e270dd212d470680372f1650bc3878d5283bf188cbd080bb017202140418029004e08e409f857d0a4a0ea421b8c49091e06442758a4b174e29720c8ca4d174e299a04ec2b907de002403e80a72f42003ca4b83bf075602ec05c9689304602742d88c9b0b3a5efc28880191bf22d7c1be40a787fe139c2d283ef09ce029c00483ab080616ac39583cd0d4a003c11b81910392525c2788b7d246e0d5c18f81ef011208e20c8c237079a1a940e785a92766137c34b84f1167a2df2053c0a701831cac2d840a7801e0efc27383ef0d4a002403e83ab03320ca41ff8403079a08dc12985b10b26029c6cf80eb193e0304160869905d6137c17e866d0f661e9c33e86a30f8e50145a28af106ae1b7411281912f1e0a4a0c8c4750f8e0f341298bb127e21d4c1b194f703b61622060c237079a1a94278886d16f9029e00784e707de100c0049497046e0ffc1e686a50756164405382030aa616ca053c00f07de100c57d8009292e08dc1ff83cd0d4a01f4194857d0322029c6d786dd19e9002600781df00fa0024aa980830cd25e8406081992f820fbc0e7810f0aa6050a0efc07d0012030400781df0cc219a432c98370992554c04197a10d925ec41df819907de0ffc0e7821b064207dc0f7421b8cc219a432c983709925e840cc83b706ad07be0cc899a83bf19a432c866100121b24c11807d189619acc1b84cf2aa6020cbd097b10182003c1df8e2b07de0ffcbdf8b7904a607bc0ef835683df073c1908143173e0de20efc1ef0bca34ea004c4030011006e00d978b00d60564a09815d1e1e49248f691fb059249942ea89e480d7095c124824f24e5002616980c10cd2003c1df807d03320fbc0048345067e0d3400e98910dd22f8c0078329052230440e482df0e3a17cc035839d167e0cb456b851705860bf43d987a32c4208bc1b481e9221901ae2f982df013e198432c8343025e01ac0ef86030d6e2874b13837f05821f0c3ad8233230647cc0c38f2483bf184435780eb19163232035c2df025e0d0c2f9809f00d60b0406b828d01060776016812480d7094c1bf87c30eb60dd4b1080e903be3c0200dc1dd02ba086c035978a801303041698be307fe0304148807d001e0efc16983ef046e1a9419483cd04a60c9c18f833d0012072404f82df17620a3409782c106fe0dd43e180e903be1dd475b8ee5003653da004caf1046e0f3412982910d4a0684330865915f6073c2768609096a12a416082e905fa1ecc3d387c70f3221741c287210ae22d1463c875328de275c0044327846e0f34129800f06520d5c19381c9013e0b7c5d8848d092604bc5be82c10e3a0dfc2f98adf0f850c9e007835703de08dc1e6825305221a940d086610cb20ca457d81cf187613b430484a905820ba417e848d0f661f1c19344a984a60a340488643220216dc64f86af168a1c3c390897912020f4c4fa42d38806003c273833f068a03041df807d03320ca45c983ef05a63624bab8ba53072073c41f82df188a243406282c3231d0b4e334941105a5125601a870e85a7198432c8ea0818b0d0c1ba40c18cc219a432c800f00fa066406286c91896554cc1b808705a60cfc1a695a70572007426497610dd217c404280871c5618e430180c0891b19a40cc801d0dd10b4e169807d018a003c1f786610cd21964c1b84c92aa601cc042808718965e8436497b10cd60efc0cc83ff1c560edc1ab85f10dce0c7c6418639051a108430382e8876f19ac33086690cb237ec4a782e885a701f406286590cc219a415c9836843f061c7984191879a094c10f819083e3124c66b828c818b19ac33086690cb2003c1df807d0756066406281f1068a0cfc1a6801d0dd21c141f7848d05a6027c16f8495178216c42d9863d076d125611f800f03326244ad383290b6603542a480f90a36069c01c80351e363b9c76a890d1e2d069e5d7851b19ee2f5c2398b2f092a069c1ce4495825e5bea246c3ef001e066433480c503e20cfc00e86e92b4e0efc03e83ab0afa1c142d9871b17820ede6ed857f0d161a44531437584a60bf4a55837e86bf0b741f5435d897616a21a8c9af08de11944b59252868705642e941f1801e0efc330865900fa0ca41f786a507fe100c1e6823704a607c404f82df16fa0b0c11f82fd0f661f1cba6899f096a1504276423f81ba03520f8c00f018a0fbc201823707fe0f3412986a50cd20ca457d81f105820a0c14382e905fa014c3d987c703220c9c11f85910a2616ba193c237079a094c3308659001e0ca42a987f309da2d14149c609096a1c841c2423f865208dc3e3819115f60f3412983bf0332273c61a978f15e208942a88609096a21741c28b850ae2392c4eb835083230f341298bb127e20d8ca7b8b39030e064481c41f18b62003c1df80c507de100c11b83ff079a1a94334807d075616440f882030dba154c1ab8493004e051a10fc7b50f91080e0cc86e9186a0c7c2a884f283e303142c8800f07de100c11b83ff079a1a94334807d075606642be80a70dba0d5c0f785b30a9213ca053c253077e0eac4e7852512be0ea41b180a6818b) (q (ReplayFast.packedGroup 6 0x1e3471583a703bd086e0048cc1001e16a433f85a509360034268809d003a0f2428e8831046e085c14981190a96094c59780eb0652017c1478e0b0d96310c49f82ff07d61ecc0e687c704360e1411fc3b528b230a211bc5a90cfe169424d84d10a3a20dcb4f805f0aba0d6c67096ee80bf0a4c20a8adb15da1cf41de866e801b002404e8cc1001e06642d2872b0b520f241948575097613f427d883104c61abc14698d7068208fc1e195970e5e6034a0285b3307e14b42a4829300be2fec57d86af0a960464387800d04de343c11b8ae4852702fc1b3882f134e2d9211fc00f0012046404e8cc1003a169439585a9097615d441884fd09f6098c2a58b2f1d560a342f3825306520de411f852d17c60fac353835f0582003401d8035000226bcb978ea8847f15d4bf1823e851b0024660800f033216a42d2872b013a13f427d82631d5615d441884bb065220dc4c283532d3e0c74be08379034e02242968be313b20fac35382c10019098e0b4838712ad00365fd8afb0232152c59786af04a6543c648856b08de26bc00641a786f22b6c1de81a68437219440885b7172d017e01d8035053a3dac79685f51ec900365fd8afb165e216c006821b0e1e1c8402f423f95f6094c35783f5001e0ca438e85b307ce0a4491b8af517f611ec22c802b09260a3c17f87b30f8e0e142b889150ea908de0c481951df908ce2b8838484373bf40ca91768173023c548823c813b138c004c4050011005e1b193f08013002400b80b90b560274bab8672813b100c00486d9001e005c37283ff078a196c3718653013a0a9c35b83570a121574102cd952ec1027600483ef001e005c05c83c505b2121c0e797a1013902e600483ff001e0f1437280b9040a0a9cad38356840b02e400485b1001e0f1422095a7139902e6004801707fe003c1e286e501720a9c1ab84030db2196c37186530d6e14242ae820382d6600a05cc009001e16c400b83c505b2121c220809daec2273200bc009001e16b42d9809d03920ffc1e286e5002e0a9cb738356802f51f433186650d5e188c10180a3002d027620180090b9a173c230972307de003c2d9829107fe0efc1e280130076108c32d86530652081415386b705da1a3c0e797a10af60274689864d165e257c4e4812f0171081600483ef001e16cc14885ad07fe0f141d586af04061d9c0e797a1034e344a101c0130846196c571808d010a13fc26289cc83ff1a64a8b4009880a00220fbc1f70ad22b346c08ad283ef2b646c08ad0834f2b6c20a801f0d222bb42bf407f8a224ee4c5a407d8332504429e85390b0a247c03a88dc808319dc5b2401998521594a2c8c38801301f400c804100121cac2d2800f069a0d1419482b92eae100c1f7807e801301040078019067e0d1400483bf00fa0eac1f7840303ee003c0cc801d0dd2069c5f185ad1d624eca0d3c00f0332624419495a70b6216cc24d93b309be18f42a483791b3e1a2434e82630afa076c363886d103203ac0d341f788060fbc0078019069a0d1403e81f72eae003c194807f839e5e8403f41f78572010206cc5b106220c249d980d90d1215f413141df854a16c2020c00f00320d341a2807d07de100c020872b0b4e374c6da8e1b14d2399c72581871a9a57c469240418b52010200dc1df130a006a0efc04b008e29cc7f885b71fe502e6075978b2df6308c6448c8c814f01340248c5b183e16dc8a7409d96ee31cc54f82ce80ff2e4cc1c8ba5197e01fc41f404188060fbc0078019069a0d1403e80410b62246c0d0800f06522e4cc1c8ba500fe5d5c41f407f829e24348b98ef922fe0a540084041803201f448d80410b565b9c03e8019123601042d58291001e0d14c1c84031726094c1f7834d0652073c03f84a1013a0d0c0538df9107e3a3c4d4890d0b6e45ca053cb93124e500cb13846309020b044c28d89199e543a04ec65f0cae3a8203fc5ab0522003c00c83453072100c5c9825307de00240cc8d9f0b3a265c36d88352f820d0c6fc808b292621ea020c0192b4e003c20183ef067e0d1400483bf00fa0eac0cc8329172660e42cd8595094216cc37494110e0a0d0c03f804101b608fc1608375013a37e41b1883e813b08945d2407fa92e15f45d2883f06c60ea2020d4ed0b3500662018018807b169c05c85ab16a5006601e801917c601f405397a100320fbc0e78009292e0ffc01e81ff0992128c31189db0342003c1df819906520a44adb84b50b5a1cac2c893b30d2e1a7462c871d140e5a1437489cf011650bc487845f18ea010403f809d0dde077c10289be83bf0dcca87409d93b631d43a3876106f631f41dc950e80ff0f5c5df809c8083281c52084b513b631d403f80012f162c1c67988050b6e010203fcc75140e290425a89db00fe07dc0ef820520ce482c904920f0a3e1cea0ffc0a700fa5e8400c85a7017602e42d58083004e0fbc4ea41df86e6190c0ef950f006e3e1a0fbca4113b62c1c1bf87c907420dcc1ba407f948212d463a89db013a178c03f8205240d01fe0ef807f2e5e402a0efc37503fe5e2a04ed0c3247606148dd403d880601f400480a700320274bd0800f077e19fc1f783ff292e608c5bc825303be00f44b089831a5e301c5cf403d96f2094cbd081cf034216ac148849d2b6e25841f0803c83bf34dc0bd409daf4202ec05c96890052009c04180853046) (ReplayFast.packedGroup 6 0x240b986b70f4a0364032805f0176188c01e40bb802600ec1478cb729e2026405d80c514fa52e4b9080c082e702cc004805f0cca194cb9f82b712a2188c3328653056e172c0098423130102ce00486af018602cc0b980650b9a172c009803b0dca174400783530a060994147863908fe02ec0c8804d2972094cbb18dc0832336b46e541738d5e04f4332805f2e7e00242e585cd2f6a021c32982b702d219ea02fc00900be1b942058355001d017e004805e82a306ecad3413d8ed216a2090c6650ca60adc00984230b96393c70c8e951bd221e460041118492091c70240e18aa20512059c0b31b9a03c46df40d98222004a032c0651006373a062c04d008e3512061c01308da11bc74040c181c634ca05dce091b4206246df407f8db21b8c4c8407d880a0d52035c51f024101960ae815b1b81017e4d597492eb900f6bb48954803b0024062805f001a002400e975700fa338a00ec00d2eae017c006801d039600240078ce3007a132425c84c30cfe06642078be302c62b3c0f781430e3a0d64016869719c251941f48502807b017c004800d003a338c0e5800f0332103c2d381630b2616ac01e81ef159e01ac1ac405f801a0024bab84e2803b0034004800f0332007439695a70d721f5200ec0c10012003400e800f0332569c35c82ab06aa0c8409f808300ca02ec154805e80cb00240078199001a1ae4ad38355064204fc0448ac3063e27cc155801d19c61b1c02884c9123e256c01985b10432635c04d84df00fd017e004800d003a003c0cc86b92b4e0d54190813f01061ca434c8ab6803b569c271400d801e01943978009018a003400e805f00fb1a84061405f803a00340a884b900ca017cbf697a107ce073a02fc06500be04f4006405f803a01945f1801d001a054403282910af6130c33f81a10012003c20783c9039a0f9c06c807d01c22b2c02f801f095a10542af83b515461a545768c292b761594b49867119a505462d4801c827b5cec1fa81ce81c3062446085b70d8246a47e2918d19e243c203fc69d089224b203ec8390c4e16dc5f6406b9d620ac200ec00d003a0c34c18867f11090076032800919c60034007801d2e765e840e697ed2cba00861a3840e803b01940e7800f0012338c010801d00fe19fc0d0800d07ce0de403e806b246e11741fa8d1c80fb01940e783e7001e00246718021003a19fc29681a1001a03fc25f84fb0966098c357817b1b3e0a3caa880af054601f4289884d06a629a41368307170603840c48d1f026d01fe006800919c60194010801d027a003c48d86812aa25f2c0e781a107ce0de422e806b80d601fa09ec0ff1bc65cf2010c02100ea049206cd2371a3a117203fc3f5063501ae296800919c6003c0cc8c510a3a50446cc833b166204dc6dd81890b7501960068009001e066419480c50d8e01fc032831d07860e9c1d1956d0cb2198404d8be1050a0f242518c4b2dc6021403980dd2f7e1adc30b82b9099216cc296854911ea5d3c1fa829300d6168406c83bd13ed03661de8a0d141227044fd406b93420d443e781af135e076c0358d7904a60d0c01d978b100a0d94b1d40c58e56169461e40c381fa030c394407f801a1b1c03f85a9018a03f4186955303be03642be810b877a2f02062c009001a1b1c08580c50afa376c5e083bd06d61a4408cca65032228e2062c10b0012003c0cc807f0b660de4296800d0f061b1c4ed85a90992128c03283f503be0fac04d955305820b7403980832f7e0314be081250a9e01ac5e083bd108101ae1a8806a818b276c194817319be143457389170822031417e87b30f8e0e1408c8ddb178206441de885882332b9c0328b71006e1242085c009001e01fc2d285b30b5219fc00687830d8e554408580af0abe0be41f5840f0afa04f46ed852513a2046459d887d0e925564536862114a901fe006800919c601fc18682b9123501fe00685b3001e16c43e088090a2201fcba098450b3a0ab415f85971c86021c042871b0c7104f614789db0afa01940cc86610d3a58f4b4e85e9068e50442a481730b822b9c2c585e304aa091208cc1990c7a0c84485410bafda029e2c985b0813b03fc261872880d726840d789af04a60d0c01d950e80cb0124023895917be06247cb401d8af60b3200dc19900a6253c46e8352801b00342048009001e0274660801d014e56fc006830d06120c3cb698a1b0a961a84358810b1062019408c801b068248dc5f18009001e06642d89407084a15f43828bc1077a17b200dc54b06520d4cb4f89390dc2183c2ae812f00d615dc1ad857d176e281c00d4119817e260c5628b0a80cb0024007809d1982029cb69810b10620034350854b143656fc18683090622046491b812f027a01940e78e250b5901965498064827b0a44562813d0d9d0466004800f014e00343508a1b06120d4c3708b470b650196433857d00c9042e00781990a3a15ecbc1853f0caa16a2053c3f9001b0274004800f03320ca408c8cc1001a103cadf965b067605a41a388370b5216941bc81250e5600b401080273122379c41880eb034e2f8c0858549046e5ba4053885b043605445e0857d19ee076c06d847323c60b04a5c8277006a3bfa11bc13d10222f042db8dec84372d04450400d87ea002404e8cc1001e06642d4867f0b4a126c00684d10a3a20c41e4801d046e0d0410d8be30c7a))))) (q (q (q (ReplayFast.packedGroup 6 0x28e00280170d020c34aa8801d03ca071415d959b0386076405185a7026e02ac179413790962cac59088d71659028e00e840b000a005c340830d2aa200740f281c50576070c05180ab87e22e4405d40a3802e0c3400e81c5057600140df86810b561cac0f280a32b3602ac4b98137054e32a42d48868826f198434f963d2d3a07ec09b81830dea18643778c17295a314a0c1cbcb16c630dc626859f184104de270951f189230542758c2081570c340f28681000a1a5c15388370426248431886b708f62bd2051c01d038a005c15d80052b3606fc0e181a100f201ccba08837061a07ec10c84ff1c5a185c205801b2a3e0ed44b7401b80a602a41f988e6802f00742068005003a005c02981c52b3606fc0e181d903420ba400d85ab0522028c05483b5077a231a054c43908161eaa051c8eb11da212c1da8d808037014c17485a705e623dc1ce88ea802f0074205801b003a00140e281bf03860684051959b158a57dc194840d015202ac01a818f1c8e04dc129829705fe1ecc3e38017237a43a40ae82332b69005e25b8fc51f2e057400b41378b52467a055c0a901563bac79c8ed91d463cfc1c78097021a169c7078587030502ae19480a9015616a47b040ab84a62ce4486814f06c6391c09b8e9c815316a41cb40a3803a07940f1801b2bee06fc0e181c5034210340ef85ab0146468c7a1900926324b5c04a86431c42091c4098635280a4ab2051d5f7000a0ca40d080a3015602a47a88edb1dde243479b40a9800a0a440ec81f703ca078c05482e92df21a6433c87d309d2586cc788631131102a6acd8329015102ae9769341202e094c15740a9806a25640fb80ab0152582433c887310d61f4c9cd93cf08e60ab4129950f124a4a94a2a8c18855b381c19c8ffb232e4484178842f09b24f920efc5a7195504de1638374814705740a79138803700740b795f7000a0714acd81bf038606840f2840b0036122c30089890dfe16ac17485a7072e2eb42dd83bd12bd006eac68005003a05bcafb81bf038606640d089210906121cc6b88c9055a16a42068e431c56167448e80a30b5a237400d839703be04dc2dd818f1a490e8691b8938873b0ed46ff427d850209f21c9d0771f2a069482f437d8dda547203fc97707a201fc52c40c381860f54a9b8a5686f735445a8420d841a0d4a1b9d6e706a90b9e05081ce85b3111c9a9409da9f60b9c16c4013802602721b6c013311d0036009800c83df004c0f7436b80263aaa00ec0130039081e00982068567004c159417b802605ea1afc013159d0d660098bfc86a3004c2f5433d8026179a196c0131a610c9e00984de8637004c442430f8026312a183c0131b3d0be600984d285db004cc1a42e180262e6a16ec013139d0b66009896885a7004c4d842cf802626d2065c01301950afe00986b88563004c35342ad802620d2154c01307250a9e0098728854b004c3654293802623a2146c013276509be00997ec80c3004c030426d80261f42131c0132f61091600997c0846f004cbd9422980265a0a10dc0132d15081600995c28407004c43341df802650420e7c0130cd9072e00986e8836f104c22641af8dda1bdc66341ad828e0514013808301a906ae1da83bd1591069e00282e0832300ac018849f10c505ce1f78c2c827b0efc3ea4121877a2832088d757025604a4041802701aa17ea06cd57124c5031647f83ef1209030e52b83cf148d030606081ad22ea06cc7f140c1835a490205dc7c505f100460a680108167215c3c3407f834225f200ac08b0029017e3838708808f0574580403d8782382a008c1ab0021005604689ee8027004c060816f0b0a600c24387de802700f474380c1002600ec21186630dca172c329804709aa560c02f8e9500fe59dc63281232eae19ec19480151b220f14024870f080e0484b9f8e3280ff00f474a80130846135467484a31d0e030433186530b9a173c6b7851f02ae341473c86b501760db448380992ff1017e0098423007a02ca023c03d1d0e0304009803b00fe3a540238c652eae0ca400a8d9100921c3c0614047807a35bc06c803d1d2a3a1c0098d6f0a3e017c0ab846f018200ecbe5947d1b66352c02380c50d6a102c70c836d2e5a0954659818d129a576a062c0c12bee196c329882880ff00f474380c10026272c0628d23022235bc03397571bae0de403f8c5f094a1abc7414111807a031406ccd23031636ca062c013007a3a1c23780c1007657dcbe58ceb051e0c346a5836d1ade386402381572972094c061c40b1c65030601e8dd11d2200f4004868c817700f4009873b0d6a095470c40b38d5e33a202fc5cb0b9a318a01ec03d0dc6018a01ec05f081a003c004805f0dca172c2e8803d2c222812032c105090e236a02fc05f0cb6199437285cd00ca07640b380b3017603042748575020653bc410840b038a0e9c0e182d905de0a442df882b273606dca4084ab12e63034377838f138503064a880bb8166017c03282030d5e04f42e685cb0d5e030c20586650dca0e9c32d85d10b9e03ec6ab8821034207140e1807f0522005417797fd05da5c8c05d85032e2e0a3c19480c5018215cc70b8db11cc238c44868d8e818b04446f782531be10306009803b0e8e52e43b08e131c2236842f08d38817719943728653056e0d4c11440b3880a019602f865b0ca60814329865b0166) (ReplayFast.packedGroup 6 0x1c423ccdc308375d5c134439badce09a611b8d608497370c11bc1851b4901dea978e4080e3102471185c50b8609a47248483083601dc1258e5500e209846f98ddd02b65614b7381bd0376358471c8d3d065e0b245c5415b807217142e1815b046e06043fa4269820205842048e231c8a054c2e485c508e60e6c5f880551be6090c1348261009639546ee844f0072210c40587db00de1d6c29b80e5045e345469e82c1013206ec069439b88e605842e385c5090a11e472a8e41089e210c3f6844d0a5a0e6c729449d8392394a01fc481020a00fa235c5c90b860cbc104444f8b8a170c390825708ee18a212dc5c70b86147c216424b84b601da11bc5451c8201340a9815b08d6113a0aec0ef01da3914703825b086d056e2e385c50a5a1514720846b08990556123824b1c0e106c72a415382aa370c0a68d8302a635840ac8e2302b639240a48d01046d05562058e2302ba05540a78e491ac2360c4988e528927102c1aa44918a3200ca181c30304f66352116c22d0f3e14da247c2f9095e2b82246c1d703a603d406b445f89de4d72214cb27165a2cac383842910fe21f440e8749164a2cac376819d299e572cad88b290c2e2a3cad1884e88532cac3d78b2285c30634919404f809e488a168c0f905c109b6a3182d104da01d218cc713079e0c6421440e99b16484c0748f1287a3059421b42e787c6565c18082db0d8e0b9a006c00d07a1117600688f284fb003413e4191801a0642224c00d1c05031600680c480cb0034032443d801a10f20b6c00d02d902e600680b8888f003449042cd801a0b32222c00d1bcd11060068cde887300344294437801a21ba217c00d3015106e00686fe880f003434d43f1801a2422168c00d05a10fa6006890487c3003447f42bd801a0af21eec00d11f50f5e00688e287ab003447043cb801a236a1b4c00d2f3d0c1600688d484e70034467426d801a233206dc00d28e5023e006851280f300341824077801a232a03ac00d10c501ce006940c806700340194055801a023a029c36506d24caa028cbd12615013e139933280474dac2db9366803705fc06d400d801a01d40398053009e079c002801b13a60a443a88943138a1c4c34580bf0dda2e9c4b3834b07ca0c741df956511f21374468401b801a0fec00d807500e60034b6881e6803701d4039800d03ce071403b80790b5a01d4039800d03ce0014397807500e600341ee805103ce001401180550ade0684027840b081a006c1da83bd12fe25ec3df8933118e25cc29083d72a1625ba03cc07500e600340f38077038a0f7402880050e5e06840ec8053009e01e42d5966107aa16f4415939b0816103400d8bd5076a1bbc1e587af12fd01de202800c804b1c74136400d801a00944e9400d809e01442178077001a17ea03bc897009e01dc44583bd2c1621ac9cd853128aa22641a5888e80ef101c447945510fa1d24aca889107861eb44594025885e01d4039804f00a201dc03c802507c20f2400685fb116a225c459944f0dda2e9c43e945311321d2433c959511160f0c44843e1885e013c028857d112e003420d88b300ea014c0288079114e160c2b483f122b60da49684025885e01d4039805500a6013c028807700f210dc2be88b5115e225c57a83e10d2e009438988b30c2e22ac453867107d110de217807500e60154029804f00a201dc03c83c9001a17ec29288b5115e22cc57a8697004a1bb430b88a719a21762217c051009e00340e8442587de15f2211c2911ab5106e03a805500a201e400685850ab1104e31e85b088234f2439c440784f60c0c34c94e687e301540289363228e14bc9b543e180aa014c1f043e98ad20df21f0c62f15e90f2e49e88f1079625721eec053009e63721ebc05500a21b7465c437b86f601fa1eac3d5136615a44d143d5a8b215944dc43d1833223740e543cd87a22ea45de8005146605dc1e6887d288a57045ce43d1977a001451980bf03b60f4441585bf09d221ac5ce95252ab25794b468b8d176a2a9c320830d19c20a945dc8b73172a583458443d1977a00149cd83cda8ae28ca1dcc4c919d50ede6a8807e875344f40d19232872717ecad38392874345d48db8193032a417c77d95a70d8e17ea19ec5e508360cf21c0c32106a908de087823702850de623985dc86eb0d1cb724367867e072a19cc365029a58aa178c32900090b9e15a8ca7195218da11bc5470a7608da157c48913110ab630997f8854f5e6429d81ca852f09ac45242738b6e4cda119c7610eb620f4063420d821a0da409841f784b60e820dcc0bf06ce04da0c1c4450c3e17da09bccbd037229ac09b8c2b000a060c7598adc8307060c5a18be507b21a4c4d383bd017e1c1c6af41b983062d0c1ee89a716ca02fa0c1c183173232f40028a6b03723184299886b27363204ad68be4837306e409b8c2b03bf0a1419341b983062e640028a6b134e32c40bb952710d6207c4f44183826e565c6154137871a0de206dc3b527ba09cc2878399104a06e2055c00923b902a600480168147555c17380da80d3053c034838080830c7c1064017803a071400b8681000a566c0df81c303420794186955100820c3415d80ab061a0aec051840b01520fcc313884b163213ac58740a3861a0aec0ec84e9081630343d54041876a001400e81c5002e0aecacd80a3017e260c6098041188d)) (q (ReplayFast.packedGroup 6 0xfe01f8e4480db171c2e2852f089900fe2db813728b202fa01dc03f007639242e385c308de01b201dc03f0b8e170c01d806d8856128c2d48e4c807701bc722848700da370c0b7810300aa090c01d8d6108e211940388e551c821e840b6876d0f2e388c2358ddc80df369401f85c70b8611b421584a30076358472684a51a2a031c07d85a30f0a2fd42bd406d84d200ee01f81531a02171c2e1816b00da3954238842b094601bc6e1803b1c46209c72284a501de345409296030552246c016802706520d1c14780b527a237740fe80850e3608f46f9403b80da395412b806f1b86170c2e3803f08e210ac251816b007600046c180490b9204946d28107104e3914252852b1a2a1d14be580971a7901be2e185c7007e01b472a84710856128c6758d15094a5ef4722406d82d601b44138e4480db01bc72085c30b8e00fc036842b094605ac0008d83094a34546758dc31b4a5f2c0d18d3d150e1802037c16b1a02591c154406d88da1abc722403f8002360c3f487e10f3e1d8401f8dc300de118c036846f08da11c42328e491c8a395472080ad1c0e08dc6b080ed01f203fc69e8d1503521f5c16082c50c3a37ca076c0011b0617242e2816b07e2262471187151be502b603784711caa11b43598e4480df00fc6e187e10eea00046c180ad1c9203740808d6102d601bc07680ef02ba381c7228df31b4a019419c8e2280df04046b0803b0fba02b472480011b0601240a9806f01fa381c129824704aa09347118df31caa377445c83470ed503f60008d830092054c3ee803b00de090c0568e49020235840b58793086e391407e8d3d1332122c72a839f04a237cc6ee82d7246d03f60568e49020235840b5803f1b861f843f6803b022a390409f80fd1a2a061c6d241158b8e171426d844a820300fc12540e184a6095471197911ca903760008d8303463692056c7e100761f7401f8dc31b4a1dd40008d830092054c2e485c70c2a068c086852d0a5e1d0c7298e410122025c04a8d3d1a2a03cc36380d7039a38e41068df305ae502c7038e5501da0954037403f8fd21e7c01d8071007e02b4724851f1ac231940708da4815b1fa43cf80710fca1d7c3ee87e1007600046c1804902a617242e381151c8a051406e810101ea03ec0378e071a7a34540aa8253049a02b40498df31c463774147874306ea04246b04145822a39140b787e90f3e01c43f087ed0076171409f8e412dee35ea09fc7dd0fd200046c1804902a617142e1847d0e02090c03780e501e234f47038cc517e20f2c1308e551be6388c0c08ddc822b05bc41340718002360c2e2846f08da11c42328e491c8a3954720816f02060abc0b6876d1be6388c6ac8ddc807f1f743b987e1007600046c180490b92171c01f8d610212052c3a18329000a36946b0818b012e34543638d3c807f1f8401d80011b0601242e485c7007e041c3a18da5012e025469e8d150d8e01c472940e186521f843ba87e90f3a00046c1804902a617242e385c3021a1d0c04b80951a7a3454bd086c7051e06840e0820b026238e46ee8363068e388a01fc03b02ce1f743f081271ca600fc038c0011b0601242e485c70386369469e810d02b500fe0008d830092054c0338a8501ba381c0378253049a388c1a38ddc8003394c23c8161000238f42e281bf01c2569cafa87371c8235842968e4908d206dcbcd825a800300047228071037204546e185b7007e392208acda500e2569c6b0816103161c5c68a41058a5a54ba038cda5090a01c4063c1851b8501c60df8e52807f1cdc729400180023924bd78e528063528c7264001890201c46e180c700620004ad38268806300dc01a8d611a2a057c07f80548003000472a8477007e381c12a80711b86059408a400180e2370c01f8e071a0204fc0008df3020a3904018816504a609347118ddd03da1e5449182ce806334042e2803700720a740a28d611bba1814018833d2ccd059602680ed02a6171c2e287470fda1134296839a828b00e401a8ddd16ce3452082c4170bfe12f40824001848e0002082d46f0c0e07ccbe281ce818f00fc70380711b8602140448243020a031c72a82af1be6000409fc469022b390420b96411ca5031e12185c90b8611dc0008df304ba09647118ddd089e21143cb82f1041100060d080ed02a6000424e8d3c8003012c2e485c5058a08bc3ad87a30e8e1d9400080c6820b090c044808500e2370c240803f1c0e17242e3813f028a569c6d28027020e04546b08105006e388c21c88bb1caa37cc23b804b01aa0ff469e815b812e1d0a038c481007e381c0a985c90b8e058446f81030486369403895f52ade569c0138107022a358401b81051c4610e445d8e551be611dc02580d51a7a038c04b93ac820b358401382430b8a170c0828e5504ca0abc6ee8df3065e2e2c16082c501a634f2082cd61004e14b42408d010b8e171423b844f108621143f68797089a11ac7208e4d1bba0a4c25d843e80e336941218161007e381c2e485c5037a06ec71c8d3d01c60b1c1fb87650f461fc41178df304ba38ec711844f1ca900fe2e485c500e21204082803f1c46106c6e1816111be0c145f8824304c239546f98ddd02b639242278843108a1d6c3cb823108d60d846b08a7f1c71056ebec810502ca0f441828bf10486098472a8df302b6377201fc267007d1216bab8d6080e3) (q (ReplayFast.packedGroup 6 0x746b5410380f604bc05641019ad615ea07fc40d003a0fe407ed75703a503b6201832281cb103400e80e507f20302073c1a107420e4c0c282e081cb068418494068047008c92040e1a5de406431f972e8093012473340938126476206fc7110a15037696392ff058a4092066c6e704d9032e355831a81931bcc19940c783420eda035c15700d502fe07a82d4810f1b840f74015810e005205bc2b5131902d6065830e815b28dc1d989fa81570ed41de8aaa812f0ed4214409599ba02548488365208502561b18361207901de3db807680ff1bec9a2407383321cac10d844880e3569c1c0956e80df01fc1db8377076a28da036d13d236e06c49a240658e0e0f4c3f595ee804300446da8021187a35340108dd3034a1cac334865d0e5a0fbc2018e6705de386c1638a1302fe2862010c72d1a9a19a432e83fb081a10147338e1b05de39440d982c7071e284a008c01100421b1a024cdb500ca386a010c0112f4200841e2800480430124008806d00424db4008804900da008403791dc8043070c010406f80220124036800500de0ca401081c322ba1034205807280430014bd097cb0d0e0082037d7a12f961a1cbd2802199c65cec1808021083101b6363801080cb364c4868e34809300443ac86c6807f14742ac4011807e00440558cc0802300440e1806c80230194156803f00ca569c8798ef922e633040378329069a0d148bf91ab009201c45c98295002246fc171886c80e30b5ca034049807e0194660806f068a46ac1a6917f06523be46da95a7231e01c48ec82a903d243cc1b2824f22e6039c0a68049012e474c04a846708da47348e385432a5d025e6da8487056101c6879918f06ca093c77c917301ce05340248035012e474ca7d82c106921d6c3a3846300e1025e0f4824f08e6025611685290582501c8cf406f80ca01bc013812880e336d4158406f80ca346c06a406da3ba00fe01f830b07f600fe01f840500ca01b4ad381c91a5901b601f840500da26941ff807100123de2036c06d007e101403283ff307201bc036803f080a019404a8ba3080636245c9816b021a32fcc1c8e0f121a1df419487a7000a049c2fc8027094e5af2038c03f080601b401f840500ca371c04a80493072053c0868cbf1746383c03781870eea0de474780710efa1e9c5c98d890ffe0bfa038c34d2dca001415094ed060d01be1278253012e1afc5c9403f80ca330407a8151007e0014033403f865201bc036803f05ae07da037c40b198101b6036840b00ca01bc0368151015a0ca4206803f872e01c401f818f19ce4d0a03bc077258902b6202806c80ef1edc8a28365265101b60368065198201dcbab809480ef04b400481d280db01940378cc1068a60e41a68097049e0ca4ad38cbf012a04bc03b806c80df01943d4806f198202b465f80950096043405a814902d605a44d29839025e092410a877d0ef61f2c20187a9197e001444998391b1251c41c185711ab502d6095806480df019400282ac80db01947b08187247e05448a2818f26860d14994814f069a4a5c1278329021a01b40378401078a0dfc5d087c313161dd40ba8130815b087c8fe4097a3de061c79040959dc2061c88440939eea063c9ac407180e23b8203bc10d06c6053c4f58e0e80e74c4c486933880e3063c89d406f81ea53a440a406d81ea059cadf8127004e0c94af080d280cb139c0328405075e341c0c78eca80cb417477c811b014a065c1d7840509cd00fe7708f3f1df23d844868f4c80770c841a9403987de0752018d2d12066456c9888cf1266d0006726803f000203746e18103007638f42409654800300046c1806d1ac204240188e4900e203343bb85c70b9200046c1806d1ac2042401c80490e8a00ec71e803f090226f468a80931c9a34f425d9402806300fc0188d3d007638f46c384bb1c9900c62e385c90002360c0368d61021200e4024806f1a2a024c3a287770ec61d0c0188e41007e054c039807710765dbc3eb852d08860b0429182271be648dc6ee80e1049e381c0328e2280ef00fc0d080dd0ffa370a039c5c70b9200046c1806d1ac2042401c804900de345404987450fde037c0188e41007e1714056845101ba14b4bec8dc2806300ec71e8031007d01be01d8e3d007e24dc015803f007657fc71e406d80da05ac413803e80db00fc01d8e3d0002360c72480711c9a528cbbb8e41005e11a403696770fc6370c3bf86151b4900e601d8e3d007e00dc6b080391bba00d468a806f1c9203fc25f85c5053a12040008d830ff202dc72c962f1c8201cc4f38e550a5e388c39089b680df03fc240816b016e015201fc03b1c7a34042e2803f1c92120c0378037053a35840b582a90e361602037c06f1b8639140008d831b4a04340d180951a7a025c03b40959b4a01bc6e1803b1c7a061c68a80f301325fac726406f807638f401f8e4902de627201fc03f1b8601bc6d280011b0606c41fd8e3880df00fc6e1803b1c7a00046c1804902a617242e3806f1ac239341dc96771b4a34540838035012a1d143bb8071026501de072803b1c7a00046c1804902a617242e38745015a1ddc26d8133020a3902037c03b1c7a00046c1806f00ed02b62e485c7019101de0008d83021200dc01d8e3d009217242e3883b0eee1d140488e4d2fde345404a8da480e300ec71e80011b0601be296852f00ed) (ReplayFast.packedGroup 6 0x29d40a9886b2736573c66c415382b6054c61c415b82b656541e6415fab2e0eec1e6415d8e92572c656415594ea055466c415799b2055c61c83b506322fca0abc00502ae21f43a4815bac160f0c574415799b22154acb8b4c82ab57445f94153a8ee32b20a8cccd2b46332c214406780ce0f7c2248a9880c30184bfc414f891605c402a414d8e560afc2d5835e82970ea48db41458e56124400641418022109a09fc3c31419043655a813f021a02aa09fcabb155a216455c410d821a2ac40a08ab3157605144fd85ab07ba0f8455683c90756516ca16813e828b2aec0ed8aaf189e2ae20a0caaf1576553c3838ab8821b14b455d8ab1155a0434557413fac12579c55c41378d22559a099d1db21b2062c7bb412d8012075201fc03f19c504ae0e78287050601d2083c27d2aa5040e0818106824f0bf446c862a824b003c0ed9232823b323c63f8c1d023a2f62016c02d004e01d2088c3e107da0fa2021c7330e6a1aec35e864100860e62074c21d03ba088a071c8870bf5038683b834723e102e608780b881bb06641b340b9854e5b9a028c0512425028603d85c101d2064c0c6917481234684978818f1e81021e4c7969107b22f0a03bc02b052101266328110807f138c26185c08057001420283fb0056566c0e185ab0816005420685a5007e5a7c38d93df05d201dc1798429073a2c5a01fc3fb002a00ac2d585a5081a0ca42058049080a566c0e181e303ca068401f82ab06aa1b9c18f80870aba024402a8259042601dc0558c6a81230aac3b68355063e1b9c0d0808d1522038c22980b918b200341798091012e0382043c5a52b1a161405c80e300ee0bcc4258b1f012e35f458b402b8816101400a81e300560d5436e86e70ab6158423e8584805700549e5802b007f0664194840b07f610342d28049043500ae1fd80150816101420681e303ca5a7c38d93df014200ac5fb850728da194414180870ab200fcc01958d29f1021e9ef865117ee1db41ad961b08f62f8cbbf402b83ca103400a83fb080a102cb4f871b27be02840eb81a10056027c246402b8e365a7c36b819906520364043855901ae5cec1ad802b00526304c6b89c708b5021e2968101010d02860eb866b014251b42464087a2ba4db499c931306c6053c0be4015837606f42068087002a06fc202840b05d200143978129085200140d08125025203741e78b5702fe46441b091ac81bb2c5c0bf80dd1f910496bab8448820736ac8c182c91f6d03768c891a1236e091c06e4087880a040c91b8015037a06fc20681e303ca049c120823904ba04ac002812505561b84373812d010e00ecb4f8e5d2c7a242c3408262825b48dc155895f0c360a62095c3a531ce1984145890b0285049e91b864727da0ad4552410383c6079408180551176096400297570555040e0de81bb081a078c205800501c6021a047c08f0aad038e0468a9103fd00562058005080a078c00a808681bb038c11983b10f620bda00ac1bb037a103400a81bf02064704002872f08ba0ba406e842902fe2c5c5ab8ba716a9040e20280050dba5d5c1aa4015800a1014081801515fe5a7a00ac103000a10140df975706aa0aac3738259246e4f7c223801515f1040e20281e3000a021e043837281df46fc7b0818f268501966058c090e0e1bb40328bf9274e049c002806517f205fc3978bca80cb302c0778bef024e16ac0328c8717950196081874f076a049c00283c51812019458d82a507ce0aea081d60b020621aa093ca43024e2f2c4288c0a824f290c0938bf9181605dcbfd8833104a573c43a8b1b2c1624643a74127824e0ef41dd874f07862dba093ca4317fe2f9cae5887310d621d4400939b0e9a302cae781271636077c5e94127aac62f72077cbff18161c444a2894918121bb42b481152a8616e4aa5881d0bfa1e4407787230e4e290c23a8257000a0ca4bc54103a73630243d78bdc81d313a420e40d98d3a1a8c0e74085810a0fecacd40858d521abc35a869f2b2e0214093831d06521cb4166812b0faa0d4cb6983e505a25b9c91b8bfb025a16d42d384bb098603a406c81030a9622c43878830825b031409596d307ca02142d9412b87ea566a091ca0d13f60f644fb4085863a0e9cacd83fb2d8609fc18e81230cb20a24acd813302560214096412b8cc21cb413f830f0cb20a243358445063a1abc1fa8353025653e41ae859a82670234244848129f2254a096c6610e5a09fc187866b024601541c387d50d5e0a7c096801d279504c63498410825b1694bbe812b8b4e1892094ce851fee0b0c80341238712022418e87d506a6048c6f186a90d3e1cb405a86af0d6a00f4b3c821d29f20f5c1ae828b091d049e18e857506aa05c4413412584ba09641a9411f81f60bb2086c6f72a9a1c44a1a810d10fa066c3a481932b950456438887f27490436406880f273621c49d241098baa18b2083cdab2331041608f833681b3404457b80d9092a2bca081d33b262e457c96a8cf1206d03fe1fd960081db09fcc6040e58cfe1342065c40d003a0c340728403152e032c66040e581fe0394206801d01d903fe188830d2aa660c4206801d0d420d42072c0e501fe001420696031ab6007418681a70d6a100c03d40ff881a007407280ff1ab6040408281410d6a0394206801d06120c3454b840308120fe4065854b2b3607dc0814105881a)))) (q (q (ReplayFast.packedGroup 6 0x18c37386d30dbe1b6c10d882306aa35ac16985a50b52126c01481110af600b40c8957f28c2103402580330d0e0112025c4cd020e073c22c804d15324f8c4a0804a809b0b6c15b9237009619d4427812929b5012e16c806d07e628f2022c49b0322518420684d108760554019c8230222019a014c1110936103407a86c70052208c0228ca700cd00a608886c701ea5184019957f10461e1415686e70d0e1a0c2638c570096034c014821d06ae0f1c033404b8dce0b0402583e307d1012e07a81e7029255fc2068823055a5fe40148c93000e39ec6dc8133043a03c4129847306ae59941e38298808b1b7c095820280671b7c158401b80c606842d285191ad60fbc0a38c2c80171b1c0a5800b09c50036156800d2b4e05cc00d80c50b49006e00d8bdb00c5006e00682ad0d8e002c1f783ff2b4e0d341e2801b06d61b1cad382ad001a0ffc1f781011ab60ca40118051009e35ac368803323b6061c7bb4033a20e24348b8401b865204040898d5b02360b7c00d80eb00a2013c586812f112a0434449978b00c628ec33c85010ad6352200dc09f0fcd003600595a70d8e0ab408080450296356c03d80f906ba16a4260809d081e05a475a840730ca325405b400bab4e0eac156800b001a30b400d8045034e56fc085401b985a0eac07b864b02160c04a03400d87f2002c15686c707560114019800d003500ce1d58dfd0066069a022c6c71952329c2d482050d0e028a00dc00b0b520ab436383ab07ea002c00d8ac5021600ce0ed8a8280371b1c654804116da027c03a85a4801b0f842d2400b855a0eac3638cc0800f001c02295a70d8e002cab78da88017001c02295a70d8e009cbfc8da8800f006c022804d0376071c0258007001600140cc800d2dce015c09c854d0aaa3a340e580dd0065015e0258045009a001c00d81bb038e002c002800d033239f49c180b9067e00ce19d806a801b003409c91cf030a4332006d1db030a4362005c0050036012c0688563008a003408796e70066002c00382c100ae016402e832900b601e413b918103124a4a03cc05b008a0034b73801b009603442b1810f00660b5c14797a10531016e022800d2dce0ca402d85550a9a006c02580d10ac6043c019800b0582015c02c805d01ba37ac13b8295078a5e84694405b8036012c0688563008a003408796e70066002c160805700b20174026929b04ee0a54147816e80674f7c0f6871b08ae023a006c01b008a06ec0e3804b01a2013402d8d73219a00140cc807927be07b4305822908ae00cc006841f05ba01aa03cc3290016012c160805700b201748448277051e5e846aa405b800e013402d8185239d016e00d80450376071c025800701a2016ca97940b00f200340468143011602249f584590c16107c035800503320b740c285ef23c247248d689dd2301023600d80450096034402d800700f200bc08b84610c16064a006c04504ba058cc76802f022e1184305800d0715016e00d80450096001c06780d10a9a04ec2aa807900b6065c45d405b808a001c00d81bb038e012c067807905ca004402d806a80f306146db406b85ae103a02dc0450276016c02a845503ea001202dc08d046a53ac1ac8da88017006c02281bb038e012c16b8007019e068402b805900ba01349838e1f234204e4005806b0a9a1554207805b01ba1ea2035d6e700b70614850400ba622058c45d847b00a207843c7881709ee14b42114007808a06ec02692570272498c00d804b05ae484c06782c10016001c02b805d00b6049c12e8163052e2d64935924d05fa1ecc3b787e500f25164b39842d0652175403580e080f3015c02d82fd0f661fc402e810900f218aa093c0450376013492b813924c6006c02582d724260b040e3805700ba016c911816d011602240b593eb281617cc9358721024d05b602281bb009a495c09c92630036012c16b80cf00ae017402d816c8213015c02d810882db484c160816d046a097c12c835b24d647c4926872102130bf446c810882db484c4528b5924d6493439082fd0f661fc4315810900f317cc9ef91f080975cec02281bb2eae36a200dc045003605b402591ff0096006cb9d818a8037012c0228171037646448ff801b030a5b9c849401b808a013402592c90aaa05c409d81c701a2066c03c801b087a00120cdc04b008a0134964854d0aaa38040cbc45303270034002401b82e2011402581c7037647fc8c8801b05d6064c0c38f32832705c413d80cf2aa5006e02592a9008a05c402692c90a8a4b440dd91ff23220684160805900b6197ca1b81871e665f2c96984c3259a16dc17d89bb003625920c5cf33030e46420b8c04b02e21b1c79991910096061c8ff4171808a05c4bfc41819baa36dc0c38d2882ff012c02688b7100e22b20bec2b32f4105c6013956e82df5e847b6416d802a03d4ab7802701a505ae09d81d282cb43d4771818f227905566538154828b0a0c14381448233297c08c838d14ce0594435939b02d6358c100416b94ca51640b68a290c7628e20b2c16b02ca04620b6c16b023221843a48165ab9605941dd8a2882d71bb45324165ab620f0c4ff415f90d64e6c51c87af148d05764f18e150661010e0bf834f2846010a084c4710211056e6c2926682af0f6c5a4415584fa1a120a9c15714ea054c61c885119b1054e0a98b4d02aa21f40af815c82a7) (ReplayFast.packedGroup 6 0x2a033c5b300150156319863100a9018e03188c880cb1b6c039800c80c7066414d89470f020c9c219814480bf1c1cc44403d80164db400d805f0e563ae4006806303320f5436d821b001a102c03e40298092359a005c00b0b4a00f401495a70002139c363815a80bf16949b640218b4e008201ec00b000200a42d28cf8801700a43958001007a006c2fd83ef001500f69e58029018a003400080b3035a00f202ec0cb078600140008049001e03fc07686c701cd01261e283c10019010e34081990086519438e8244808718c438e821a804b000c0f281e30d02032c00683c517760d5422386e7064200946548e2d04e611fc06d8420804b00341e282ab0432000c06586812aa202ec015857b0342108c00a82a32e76009437786ed03ae02a42d6828d006e1a5c41c897100be0ed4aa1864f189900de3779459010e1052012d73b03421eac5ea81a1084612b4081818d00b9000e00680cb078a1a04aa8828f00025184abf8239004a010c67e976b06d210bc03882ab06aa05245fd86e100920fec1bd8335036a38fc33387d901e211cc2d9825305fe52e429687b3006e000c3bc9043012a04d2024c69f0169010e012800d01960f1434095512afe08e4a308c43194e19a41b6804311be011600083eb06f60cac736809680871a0400683c50196329c621883704320a04012957f28c25544b26840b07f60dec31c844100fe00bc48585b2804b003406583c52afe51840008199055a059cad38d5729de20dc716821906820fec1bd86391c7e104c2d9401b985a074c000400d800a0004024800d001e010c012400d8092006c2718009001a012400d84e3000a00f4000401b8f520124022800500020034212815c801b0124002800d0e5616c40c0400d809200140008081003634b46d487a9185a0fe400685a6804b0124022800500020494012404987f6003c0228405236e0014000934500da06cc3d4901b0d8e0f7a022c00f000a00a400783ab000a000400d83a1000205d40bb83bb16fd006e0028001008a16649e580e300021b1c273801b09c5010e363803d87de0302012c005004a1be4000803d062e08940ba860d0c82141201ec001188e581cae88bc8804b00045c08851176500060008025007a29240128a35141a4ec443887bd004a29c45178a8a807b00945248001146a00f402186f9004a0eec3c58a590c9228843408418808700040128a4903f628d418a810514e100f60008025146a29241d5959510e21ef401e81fb01922a2a01ec001004a28d452483c114b20eac37c864914421a640128a49078229641d58001146a1be43248a2104f6100c1ca802514920f0452c83ab000228d437c864914421b1c1814001804a00f452c8a8b0a4a1bb40328871103a010c012803d14b2565c00083bf063a292409e83532b4e48dc02495cd02420fca032d5b1027d01261fd806a8003009401e8a592b2e28841df8a7b0786283433c83bd04e2582c000887330e20462021c3bf010a032c1b783f50e4a01a4aa4403d804a0e346ed40259ab600f4021802500ce28ec024806502be0672024ca3b0dee0e34395806f015a043433c8525009101be51d86f72b460e4430b8525148e0dec66894ce80cf1f34012c06f146e010c01e81991ab60c7451d86f7004a18f4522948110fa1d241e18066804b291c1df8329147a00940f5806480df00f4037807500f20f0c1de8a0080f301e402183ab0b660f82012c0850196565c67080251a3e033410881f880f31bdc6ad8043007a565c18e8713033218f408c8691022a05fc59d881d10fa1d24b4695b10c820f0c4fb8a0b02462824444822b0de25a4c0c180570e8101d601e8a4f0dee1c4c03a897302321a4439c887d0e925564ad88a55309e27f203ad48110fa1d24aac95b114aa05444fe406f8e2601d4435939b00dd01d6ae595e714dd010e03a80430f9a28fa021c043076a01d601e807514a228fc53c95971432515443e87490dda0f0cad88a0280eb00f403a83c32b2e1494aa78a3b142e280453783d90cf256f203ac5252a9e293a024c6ad023100f601e86f900ea1ccc435939b0092046442c80c328b501d61dd803c809301d401e8049147e04641dd8d7c80eb00f46ad959510d64e6c439880100ea0a141a58327017a046434887af09ca296a03ac03d2b2a21ac9cd811928b61ebc37e4049807a5654435939b00f100f60248a0f01260274516808f1446515443e8749034e5564518808d09ea1e2c01e8a27041e02bc24d800f00e9027602484f9141e1a4ca4a8a2a81270eb40474049811e0eb40478049034d023e1e688590231023637c86f71455022ebd3824480f31c4c037d8c5023101ae00e80c480d3185c7154067ab62043202ecac704e90126396804880b709ac0a74059800e38da02bc1590dd5013633f82f8809705e4034404987820b9a022c1a1009100b60e195f280535184abf8405005a0584bab836907f600a422f402d87f61014014801108161034672802d1aae03ec28a8d1106f600ce9a190c7031a46fa016c0110e9603bc04984cb0da2585c1d1810b05b601ba014c5a50222018c36986df0db6086c2d4849b005a0644206802901f600cc1ef8a99081601ca014cd6b0b4a044403186d30dbe1b6c10d82d30af616a424d802d03221b9ca30840d10460d54014822100662a6449d806d0da100ce13e8b6c8053)) (q (ReplayFast.packedGroup 6 0xd5422086e10932013400f80248037001c002800f2b4a000400c80310056102c1aa86e102f601d200cc00719c6138c31185c1006e1692000c0070032138c1fd80190016001400080210cfa029c00d40018032000400780052b4a001c1d7803302ae02aa010c0070032138c002957f0816232200dc0cb000e138c005800f2b4a006c0358021039e1a6434b802d1a3e00a200dc00709c6002c00785b30372102c1aa86e1060e01842d840198002003c00295a5000e5e8402795f72fea009cab7801901562d241ed83fb0066188c19a80670b490066065800f009e5fd4013956f01f65e8400295a507f60004195851506f50016002806880270014028800c801f008c0078009003619ac003840b06aa1b9c009859d0049004e2d480070046003c004801b08160d5436e87d507f6004c00c80cb004a007c044808303c605840318b130052027c06a4029800e0ba4022401f83b2003c003800908161f540dc80650b7e0fec00f8be329de018200fc079003d009603f85b08047004c00d8019000e002c00281e30056005439782910af6102c1fd84050023075c008802900460f7a00dc01b07fe006c00e800b000a004c0038da900161cbc33586610cd205f404d81d507ce07c200dc01d001600143978013000e138cbd0809b03aa0f9c1fa81f08027032c33586610cd2001c02e8049001a006c67184e3003a06e40098cdb0b520284b2680b100b5006e0068bbb0cd219ac13782810092000c223840b07f600941aa84410dce176a00cc0fb2aa5001e003800b003a001c02c816729de002c05f95a700020fec19a801b003216c200dc5a900b1001e003840b000e00bc1fa80fc800f00bc003801500b204041fd803d03ae00d40b3801b005200143978077005607940658329012200ec01185071946310a011c1d91692008c11f8dc8807744f48db890d264100d62028006805310140158153000a1cbc0f2801501960ca40d0802903560b641fd803d0dde16a4a9786990cfe00d407286b700aa4e4a01ad8092cfe11140c8823500da0fcc0b291b700964c82014c5070069006e002872f00b200bc00380150b5200a400d8031040e00d637783fb007900c600a8030805300541f68028803700bc02c8007014a04040ec811b0036067c3c488772bcd006e2d480050e5e01dc015801501961bb41da805f047e006c018c3fb1acd006e26181d9000a06841038041017600c4aa592d122b607040298bce800f00bc02c8043000e5e8407980992f96012410380d6800f00bc003803b1505001e002801b0372010c02c802f020201cc0c38195235a46dc0c3834d006a032c00391db230246842b8829500ad01ce01780731df606247ac4073805e00ee1f780fc803700bc002872f00b22f8c2d285a92eae0a4400c801b07ce054c01d807317d2303c3108bcc80e71c640398c3118a61594098407397561f340d7403b807610a2021c02f2eae074201dcb690f9a2c72017c01d081602a40b381d9000a0164015872f052200242d6872b093600642df9677005e007c01d8445042601e2017d677004e00bc0028199043600ac021969e80b301640388d57005602042d6808100e201646ab8005033201f4039408180e201646ab801507f600440eb407b802a5f2c3ae4073802e012448d4071809e007400881d507de34d202cc05900e601ea02cc05900f600ac0408005033201f42028070810300140cc807d00ff00ac2d6407d82ce1cac045407b80b20ae4005405980f6569c000814107f6016203dc01100f63304312812c80f700ac05480112dce18940eb407184f23de40c791dc80d70004035800d033201c4afa8553029a16c2039ccc100120fbc00881d480db0fcc5e38bc501be2f3a01fcce3003200fa02cc0111b3901460358000809f007400540218e560082023c00b0892001201bc0190b51008e1de889c80330064032801c8033002c9e5806509d20a442bd80190196014200cc4e900ca0a4403682f500e615ec03d8c87000a19fc00c86b70d2e347c01b802307ea013c62c804700b203c419483b5077a10a44b982ff0f661f1c9f8822b25a1016607884730b6e016493583b5077a52e43908974803313a4032829100da0bd403980f10af601ec643800509361cac30b80d9047600dc01183f5009e011c1da801904a60ca41da83bd15460bfc3d987c727e20e143868ad506fa33443388b49057a313201bc037076a10a416192d080e7001424d83e7081e0e2433f820703aa586c06797a108720392036c06507fe0fbc00281d32dce0f546d481d506e20d5a023c3432eae011a032c06700da00143978405081601942cc406d880a019c002872f00da13a4039807585220764205801f00ea01e42de841515b62bb409b4079905a20ac3a4939b059606bc5a4873280eb07140e183130049007e24b801f023a2bb4aa5954d0dda3212039c40b2cee009c0178067000a1cac036849b09d200ec021c1e503c60014039964300865fd2039c1e3000a1034072964f042e38b4223843501d1019e036806680df102c220406d837213a41fd806180561cac000806b001a01b4202840b00e2103433f806f2ff257cc030809f28d901be288802b000255fc2068405036a01bc601832d05d212c40ff406f800201ac063800306562d2405581ab174e15b41de8abe80db00ac672406b87f656fc0d08069801e) (q (ReplayFast.packedGroup 3 0x3c0248c4300260f0c0038003002e01ea003c00100920024002800707862eec001802b03c6111c222800b0862169403a81908017000400380050092003c62180af00dd0026004800500021a0400780070d3209bc02494691886003408f80af093201ba004c72d001a1b840028001000e012424940058002003c002801d0016001c03885a70092310c02397cb07ea0752002c00100e2001c024803f0b49000600284050001001600297a10002002401c800a800b001c00e8da88003003c00295a5003e001c00c8001005615ec00d8291002a078c1fd840b0021007e00380050032000400d81e3001e005c0e18cc30816) (ReplayFast.packedGroup 0 0x480050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35801 : (runProg 6 (evenMask 217) (s35801,get4 s35801 0) p35801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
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
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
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
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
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
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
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
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h46 h47 h56 h62 h64 h77 h78 h91 h96 h103 h106 h120 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have good : Claims4 f s35801 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3684,Z6976,(R u1 Z4 1)⟩,⟨Z877,(R Z4911 u106 106),Z7421,Z877⟩,⟨(R u96 Z1646 96),(R (R Z5489 u91 91) u112 112),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2646,(R Z6440 u47 47),Z2646,Z2646⟩⟩,⟨⟨(R u68 Z167 68),Z3884,Z7086,(R u68 Z167 68)⟩,⟨(R u117 Z1059 117),(R (R Z5041 u112 112) u127 127),Z7512,(R u117 Z1059 117)⟩,⟨(R u68 Z1857 68),(R (R (R Z5710 u103 103) u106 106) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6654,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4243 u124 124),Z7194,(R u68 Z377 68)⟩,⟨(R u96 Z1210 96),(R (R Z5191 u124 124) u127 127),Z7662,(R u96 Z1210 96)⟩,⟨Z2083,Z5914,Z2083,Z2083⟩,⟨(R u121 Z2981 121),Z6780,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z619,(R Z4471 u103 103),(R (R Z7317 u47 47) u77 77),Z619⟩,⟨(R Z1417 u32 32),(R Z5333 u112 112),(R (R Z7812 u46 46) u47 47),(R Z1417 u32 32)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6190,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3443,Z6887,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3735,Z7004,(R u65 Z25 65)⟩,⟨Z915,(R Z4936 u127 127),(R Z7440 u46 46),Z915⟩,⟨Z1706,(R Z5536 u103 103),Z1706,Z1706⟩,⟨Z2675,Z6486,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z214 65),(R Z4080 u103 103),(R Z7115 u47 47),(R u65 Z214 65)⟩,⟨Z1107,Z5079,(R (R Z7561 u46 46) u47 47),Z1107⟩,⟨(R u117 Z1917 117),(R (R Z5744 u103 103) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u128 (R u120 Z2894 120) 128),Z6718,(R u128 (R u120 Z2894 120) 128),(R u128 (R u120 Z2894 120) 128)⟩⟩,⟨⟨Z464,(R Z4286 u112 112),Z7228,Z464⟩,⟨(R u121 Z1271 121),Z5223,(R Z7694 u47 47),(R u121 Z1271 121)⟩,⟨(R Z2157 u46 46),Z6010,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3072,(R Z6802 u46 46),Z3072,Z3072⟩⟩,⟨⟨Z705,(R (R Z4552 u103 103) u127 127),(R (R Z7340 u47 47) u77 77),Z705⟩,⟨Z1495,(R Z5383 u112 112),Z1495,Z1495⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),(R Z6246 u77 77),(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨Z3500,Z6906,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3789,Z7043,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z969 u91 91),(R (R Z4959 u91 91) u112 112),(R Z7458 u47 47),(R Z969 u91 91)⟩,⟨Z1765,(R Z5566 u112 112),Z1765,Z1765⟩,⟨(R u53 Z2725 53),Z6541,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z290,Z4128,Z7137,Z290⟩,⟨Z1129,Z5106,Z7599,Z1129⟩,⟨Z1964,(R (R Z5776 u106 106) u124 124),Z1964,Z1964⟩,⟨(R u57 Z2921 57),Z6738,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z541,(R Z4338 u91 91),Z7259,Z541⟩,⟨Z1322,(R Z5268 u106 106),Z7736,Z1322⟩,⟨Z2222,Z6066,Z2222,Z2222⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z6826 u47 47),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z739,(R Z4645 u127 127),(R (R Z7367 u47 47) u77 77),Z739⟩,⟨(R u96 Z1528 96),(R (R Z5420 u91 91) u103 103),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6306,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3575,(R Z6925 u77 77),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3859,(R Z7066 u77 77),(R u4 Z151 4)⟩,⟨(R u68 Z1008 68),(R (R Z5005 u103 103) u112 112),(R Z7479 u46 46),(R u68 Z1008 68)⟩,⟨(R Z1817 u103 103),(R (R Z5665 u106 106) u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2745 117),Z6582,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4187 u127 127),(R Z7175 u77 77),(R u4 Z339 4)⟩,⟨Z1169,(R (R Z5154 u106 106) u124 124),(R Z7639 u46 46),Z1169⟩,⟨(R Z1998 u47 47),(R (R Z5822 u112 112) u127 127),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2941 121),(R Z6760 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4387,(R Z7294 u77 77),(R u68 Z577 68)⟩,⟨Z1346,Z5298,(R Z7778 u46 46),Z1346⟩,⟨Z2241,Z6129,Z2241,Z2241⟩,⟨Z3382,(R Z6852 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R Z783 u32 32),(R Z4690 u127 127),(R (R Z7395 u47 47) u77 77),(R Z783 u32 32)⟩,⟨(R Z1576 u32 32),(R (R (R Z5461 u91 91) u103 103) u124 124),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2600,Z6366,Z2600,Z2600⟩,⟨Z3632,(R Z6942 u46 46),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3696,Z6982,(R u1 Z10 1)⟩,⟨Z888,Z4916,Z7426,Z888⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5496 u91 91) u124 124),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2658,Z6454,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z171 68),Z4049,(R Z7092 u47 47),(R u68 Z171 68)⟩,⟨(R u117 Z1067 117),(R Z5050 u127 127),(R Z7518 u46 46),(R u117 Z1067 117)⟩,⟨(R u68 Z1863 68),(R (R Z5718 u103 103) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2806,(R Z6676 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z389 1),(R Z4252 u127 127),(R Z7198 u46 46),(R u1 Z389 1)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5205 u124 124),(R Z7674 u46 46),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u57 Z2093 57),(R Z5966 u77 77),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3001 57),Z6784,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z655 14),Z4493,(R Z7323 u77 77),(R u14 Z655 14)⟩,⟨(R u96 Z1432 96),(R Z5352 u103 103),(R Z7833 u46 46),(R u96 Z1432 96)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6202,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3458,Z6891,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,Z7017,(R u65 Z29 65)⟩,⟨Z926,(R Z4941 u103 103),Z7445,Z926⟩,⟨Z1734,(R Z5542 u106 106),Z1734,Z1734⟩,⟨Z2690,Z6501,Z2690,Z2690⟩⟩,⟨⟨(R u14 Z242 14),(R Z4095 u112 112),Z7122,(R u14 Z242 14)⟩,⟨Z1114,(R Z5087 u127 127),(R Z7575 u47 47),Z1114⟩,⟨(R Z1948 u46 46),(R Z5755 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u128 (R u120 Z2899 120) 128),Z6723,(R u128 (R u120 Z2899 120) 128),(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4302 u124 124),Z7238,(R (R Z491 u78 78) u106 106)⟩,⟨Z1288,Z5229,(R Z7701 u46 46),Z1288⟩,⟨(R Z2161 u46 46),(R Z6020 u47 47),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3078 u64 64),Z6808,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z710,(R (R Z4563 u106 106) u112 112),(R Z7348 u77 77),Z710⟩,⟨(R Z1499 u77 77),(R Z5394 u124 124),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),(R Z6258 u77 77),(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126)⟩,⟨Z3530,Z6910,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3799,(R Z7053 u77 77),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4965 u91 91) u127 127),Z7463,(R u4 Z978 4)⟩,⟨Z1787,Z5572,Z1787,Z1787⟩,⟨(R u53 Z2731 53),Z6549,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z303,Z4142,(R Z7142 u47 47),Z303⟩,⟨Z1146,(R Z5112 u124 124),(R Z7615 u47 47),Z1146⟩,⟨Z1968,(R Z5789 u112 112),Z1968,Z1968⟩,⟨(R u57 Z2928 57),Z6743,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z546,(R Z4347 u91 91),Z7265,Z546⟩,⟨Z1329,(R (R Z5276 u106 106) u127 127),Z7742,Z1329⟩,⟨Z2226,Z6082,Z2226,Z2226⟩,⟨Z3331,Z6833,Z3331,Z3331⟩⟩,⟨⟨Z749,(R (R Z4662 u112 112) u124 124),(R (R Z7374 u47 47) u77 77),Z749⟩,⟨Z1553,(R (R Z5424 u91 91) u112 112),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6318,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3585,(R (R Z6929 u47 47) u77 77),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3868,Z7071,(R u4 Z155 4)⟩,⟨(R u68 Z1015 68),(R Z5012 u106 106),(R Z7484 u46 46),(R u68 Z1015 68)⟩,⟨(R u4 Z1827 4),(R (R Z5671 u106 106) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2750 117),Z6594,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4198,(R Z7179 u77 77),(R u4 Z346 4)⟩,⟨Z1176,(R Z5162 u124 124),Z7645,Z1176⟩,⟨Z2030,(R Z5831 u127 127),Z2030,Z2030⟩,⟨(R u121 Z2945 121),(R Z6766 u77 77),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4397,(R Z7298 u77 77),(R u68 Z586 68)⟩,⟨Z1358,(R (R Z5311 u124 124) u127 127),(R Z7787 u46 46),Z1358⟩,⟨Z2248,Z6140,Z2248,Z2248⟩,⟨Z3390,(R Z6859 u46 46),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z814 1),(R Z4705 u127 127),Z7401,(R u1 Z814 1)⟩,⟨Z1593,(R (R (R Z5470 u91 91) u106 106) u124 124),Z1593,Z1593⟩,⟨Z2607,(R Z6386 u46 46),Z2607,Z2607⟩,⟨Z3639,Z6952,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R Z6989 u47 47),(R u1 Z15 1)⟩,⟨Z899,(R Z4922 u91 91),(R Z7430 u46 46),Z899⟩,⟨Z1659,(R Z5521 u103 103),Z1659,Z1659⟩,⟨Z2662,Z6466,Z2662,Z2662⟩⟩,⟨⟨Z175,Z4060,Z7098,Z175⟩,⟨Z1082,(R Z5066 u112 112),Z7526,Z1082⟩,⟨(R u53 Z1874 53),(R (R Z5724 u103 103) u127 127),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2820 53),(R (R Z6690 u46 46) u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4268,Z7207,(R u65 Z421 65)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R Z5211 u91 91) u103 103),(R Z7679 u47 47),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u121 Z2121 121),Z5982,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3011 57),(R Z6789 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4519 u103 103),(R (R Z7329 u47 47) u77 77),(R u14 Z663 14)⟩,⟨Z1453,(R Z5364 u103 103),(R (R Z7843 u46 46) u47 47),Z1453⟩,⟨Z2322,(R Z6218 u46 46),Z2322,Z2322⟩,⟨Z3472,Z6896,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3761,(R Z7027 u46 46),(R u65 Z33 65)⟩,⟨Z941,Z4946,(R Z7449 u46 46),Z941⟩,⟨Z1739,(R (R Z5548 u106 106) u124 124),Z1739,Z1739⟩,⟨(R u120 Z2698 120),Z6514,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z270,(R Z4109 u124 124),Z7126,Z270⟩,⟨Z1121,(R Z5093 u91 91),Z7582,Z1121⟩,⟨Z1952,(R (R Z5761 u106 106) u112 112),Z1952,Z1952⟩,⟨(R u128 (R u120 Z2903 120) 128),(R Z6727 u46 46),(R u128 (R u120 Z2903 120) 128),(R u128 (R u120 Z2903 120) 128)⟩⟩,⟨⟨Z514,(R Z4314 u91 91),(R Z7244 u46 46),Z514⟩,⟨Z1305,Z5252,(R Z7719 u46 46),Z1305⟩,⟨(R Z2212 u47 47),(R Z6038 u77 77),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z6814 u46 46),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z717,(R (R Z4578 u106 106) u124 124),(R Z7356 u77 77),Z717⟩,⟨(R u14 Z1508 14),(R (R Z5400 u112 112) u124 124),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),(R Z6274 u77 77),(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3545,(R Z6914 u47 47),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3823,(R Z7058 u77 77),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z986 4),Z4971,Z7468,(R u4 Z986 4)⟩,⟨Z1791,(R Z5580 u127 127),Z1791,Z1791⟩,⟨(R u117 Z2737 117),(R Z6556 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z321,(R Z4164 u112 112),(R Z7159 u46 46),Z321⟩,⟨Z1156,(R Z5135 u124 124),(R Z7624 u47 47),Z1156⟩,⟨Z1973,(R (R Z5801 u112 112) u127 127),Z1973,Z1973⟩,⟨(R u121 Z2932 121),(R Z6748 u77 77),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4365 u91 91) u127 127),(R Z7274 u46 46),(R u4 Z555 4)⟩,⟨Z1335,(R Z5285 u112 112),Z7746,Z1335⟩,⟨Z2233,Z6094,Z2233,Z2233⟩,⟨Z3351,Z6839,Z3351,Z3351⟩⟩,⟨⟨(R Z753 u77 77),(R (R Z4671 u112 112) u127 127),(R Z7383 u77 77),(R Z753 u77 77)⟩,⟨Z1567,(R (R Z5447 u91 91) u112 112),Z1567,Z1567⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6334 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3591,Z6934,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3876,Z7076,(R u68 Z159 68)⟩,⟨(R u53 Z1027 53),(R (R Z5020 u106 106) u127 127),Z7492,(R u53 Z1027 53)⟩,⟨(R u4 Z1834 4),(R Z5686 u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z6614 u46 46),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4212 u103 103),(R Z7183 u77 77),(R u4 Z353 4)⟩,⟨Z1180,(R Z5171 u127 127),(R Z7649 u47 47),Z1180⟩,⟨Z2041,(R (R Z5842 u112 112) u127 127),Z2041,Z2041⟩,⟨(R u57 Z2949 57),(R Z6770 u77 77),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4401,(R Z7302 u77 77),(R u68 Z592 68)⟩,⟨Z1396,(R Z5322 u91 91),Z7798,Z1396⟩,⟨Z2259,(R Z6156 u46 46),Z2259,Z2259⟩,⟨Z3417,(R Z6870 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4725 u124 124) u127 127),(R Z7408 u47 47),(R u65 Z845 65)⟩,⟨(R u96 Z1637 96),(R Z5476 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2611,Z6406,Z2611,Z2611⟩,⟨Z3645,Z6965,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R Z6997 u46 46),(R u65 Z21 65)⟩,⟨Z908,Z4929,Z7435,Z908⟩,⟨(R u65 Z1692 65),(R Z5531 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,(R Z6478 u46 46),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z202 65),Z4068,Z7109,(R u65 Z202 65)⟩,⟨Z1093,Z5074,(R Z7542 u46 46),Z1093⟩,⟨(R u117 Z1903 117),(R (R (R Z5735 u103 103) u112 112) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6713,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R Z436 u77 77),(R Z4272 u103 103),Z7221,(R Z436 u77 77)⟩,⟨(R u57 Z1248 57),(R (R Z5215 u91 91) u112 112),Z7688,(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z5994,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3015 57),Z6796,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R Z4533 u103 103),(R Z7334 u77 77),(R (R u14 Z675 14) u46 46)⟩,⟨(R Z1472 u61 61),(R (R Z5375 u106 106) u112 112),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2344 u77 77),Z6226,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3491,Z6902,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3780,(R Z7037 u77 77),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z964 u91 91),(R (R Z4955 u91 91) u103 103),Z7454,(R Z964 u91 91)⟩,⟨Z1761,(R Z5556 u124 124),Z1761,Z1761⟩,⟨(R Z2716 u124 124),Z6533,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4120 u127 127),Z7132,(R Z279 u78 78)⟩,⟨Z1125,(R (R Z5099 u91 91) u124 124),Z7591,Z1125⟩,⟨Z1959,(R (R Z5769 u106 106) u112 112),Z1959,Z1959⟩,⟨(R u57 Z2914 57),Z6734,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z519,(R (R Z4326 u91 91) u103 103),Z7252,Z519⟩,⟨Z1316,(R (R Z5261 u103 103) u112 112),(R (R Z7727 u46 46) u47 47),Z1316⟩,⟨Z2216,Z6054,Z2216,Z2216⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6820,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z730 u47 47),(R Z4612 u124 124),(R Z7360 u77 77),(R Z730 u47 47)⟩,⟨(R u62 Z1518 62),(R Z5409 u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6286 u77 77),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3551,(R Z6921 u77 77),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3837,(R Z7062 u77 77),(R u4 Z145 4)⟩,⟨(R u68 Z999 68),(R Z4978 u127 127),Z7472,(R u68 Z999 68)⟩,⟨(R Z1813 u103 103),(R Z5657 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2741 117),Z6570,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z332 u103 103),Z4169,(R Z7164 u47 47),(R Z332 u103 103)⟩,⟨Z1163,(R (R Z5145 u103 103) u124 124),Z7634,Z1163⟩,⟨Z1981,(R (R Z5815 u124 124) u127 127),Z1981,Z1981⟩,⟨(R u121 Z2936 121),Z6752,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4378 u103 103),(R Z7283 u46 46),(R u4 Z563 4)⟩,⟨Z1339,(R Z5292 u112 112),(R Z7759 u46 46),Z1339⟩,⟨Z2237,Z6114,Z2237,Z2237⟩,⟨Z3357,(R Z6845 u47 47),Z3357,Z3357⟩⟩,⟨⟨Z758,Z4676,(R (R Z7388 u46 46) u77 77),Z758⟩,⟨Z1571,(R (R Z5455 u91 91) u103 103),Z1571,Z1571⟩,⟨Z2582,Z6350,Z2582,Z2582⟩,⟨Z3609,Z6938,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3880,Z7080,(R u68 Z163 68)⟩,⟨(R u53 Z1043 53),(R Z5033 u124 124),Z7506,(R u53 Z1043 53)⟩,⟨(R u68 Z1848 68),(R Z5695 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z6638 u46 46),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4228 u112 112),Z7190,(R u68 Z367 68)⟩,⟨(R (R Z1204 u32 32) u56 56),(R (R Z5177 u112 112) u127 127),Z7654,(R (R Z1204 u32 32) u56 56)⟩,⟨(R Z2056 u56 56),(R Z5854 u124 124),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u62 (R u57 Z2953 57) 62),(R (R Z6775 u46 46) u77 77),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u14 Z605 14),(R Z4411 u124 124),(R Z7309 u77 77),(R u14 Z605 14)⟩,⟨Z1404,(R Z5329 u103 103),(R Z7804 u46 46),Z1404⟩,⟨Z2267,Z6174,Z2267,Z2267⟩,⟨Z3425,(R (R Z6878 u46 46) u47 47),Z3425,Z3425⟩⟩,⟨⟨Z859,Z4905,Z7414,Z859⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5482 u91 91),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2635,Z6418,Z2635,Z2635⟩,⟨Z3674,Z6971,Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,Z6977,(R u1 Z5 1)⟩,⟨Z879,Z4913,Z7423,Z879⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R (R Z5491 u91 91) u112 112) u124 124),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2647,Z6442,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z168 68),Z3885,Z7087,(R u68 Z168 68)⟩,⟨(R u117 Z1062 117),Z5042,Z7513,(R u117 Z1062 117)⟩,⟨(R u68 Z1859 68),(R (R Z5711 u103 103) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2785 117),(R Z6658 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4249 u127 127),Z7195,(R u68 Z378 68)⟩,⟨(R u120 Z1212 120),(R Z5193 u91 91),(R Z7663 u46 46),(R u120 Z1212 120)⟩,⟨(R u57 Z2086 57),Z5954,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6781,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z625,(R Z4472 u103 103),(R Z7320 u77 77),Z625⟩,⟨(R Z1419 u32 32),Z5334,(R Z7824 u47 47),(R Z1419 u32 32)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6193,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3445,Z6888,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3737,(R Z7005 u46 46),(R u65 Z26 65)⟩,⟨Z916,(R Z4937 u91 91),(R Z7441 u47 47),Z916⟩,⟨Z1712,(R Z5537 u103 103),Z1712,Z1712⟩,⟨Z2680,Z6493,Z2680,Z2680⟩⟩,⟨⟨(R Z225 u77 77),(R Z4081 u106 106),Z7118,(R Z225 u77 77)⟩,⟨Z1108,(R Z5081 u112 112),Z7567,Z1108⟩,⟨Z1924,(R (R Z5746 u103 103) u127 127),Z1924,Z1924⟩,⟨(R u128 (R u120 Z2896 120) 128),Z6719,(R u128 (R u120 Z2896 120) 128),(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨Z469,Z4290,Z7229,Z469⟩,⟨(R u121 Z1279 121),(R Z5224 u103 103),Z7695,(R u121 Z1279 121)⟩,⟨(R Z2158 u46 46),(R Z6014 u46 46),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z3073 u64 64),(R Z6803 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z706,(R Z4556 u106 106),(R Z7343 u77 77),Z706⟩,⟨(R Z1496 u77 77),(R Z5387 u124 124),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z6250 u77 77),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3501,Z6907,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3793,Z7044,(R u68 (R u65 Z65 65) 68)⟩,⟨Z970,(R Z4960 u91 91),Z7459,Z970⟩,⟨Z1770,(R Z5567 u112 112),Z1770,Z1770⟩,⟨(R u53 Z2726 53),Z6542,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z291,(R Z4130 u91 91),Z7139,Z291⟩,⟨Z1134,Z5107,Z7600,Z1134⟩,⟨Z1965,(R (R Z5778 u106 106) u127 127),Z1965,Z1965⟩,⟨(R u57 Z2922 57),Z6739,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4344 u91 91) u112 112),Z7260,(R Z543 u91 91)⟩,⟨Z1325,(R (R Z5270 u106 106) u112 112),(R Z7737 u46 46),Z1325⟩,⟨Z2223,Z6070,Z2223,Z2223⟩,⟨Z3317,Z6829,Z3317,Z3317⟩⟩,⟨⟨Z740,(R Z4647 u127 127),(R Z7370 u77 77),Z740⟩,⟨Z1531,(R (R Z5421 u91 91) u106 106),Z1531,Z1531⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6309,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3581,(R Z6926 u77 77),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3860,Z7068,(R u4 Z152 4)⟩,⟨(R u68 Z1010 68),(R Z5007 u103 103),(R Z7480 u47 47),(R u68 Z1010 68)⟩,⟨Z1818,(R Z5666 u106 106),Z1818,Z1818⟩,⟨(R u117 Z2747 117),(R Z6585 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4190,(R Z7176 u77 77),(R u4 Z340 4)⟩,⟨Z1172,(R (R Z5156 u106 106) u127 127),Z7641,Z1172⟩,⟨(R Z1999 u47 47),Z5823,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u121 Z2942 121),(R Z6761 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4390,(R Z7295 u77 77),(R u68 Z580 68)⟩,⟨Z1347,(R Z5300 u124 124),(R Z7779 u47 47),Z1347⟩,⟨Z2242,Z6130,Z2242,Z2242⟩,⟨Z3384,(R Z6853 u47 47),Z3384,Z3384⟩⟩,⟨⟨(R u96 Z790 96),(R Z4691 u127 127),Z7398,(R u96 Z790 96)⟩,⟨(R u96 Z1581 96),(R (R (R Z5463 u91 91) u103 103) u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2601,Z6370,Z2601,Z2601⟩,⟨Z3633,(R Z6943 u47 47),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3697,Z6983,(R u1 Z11 1)⟩,⟨Z889,(R Z4918 u124 124),Z7427,Z889⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5498 u91 91) u127 127),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2659,Z6456,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z172 68),Z4052,Z7095,(R u68 Z172 68)⟩,⟨(R u117 Z1069 117),(R (R Z5055 u124 124) u127 127),Z7520,(R u117 Z1069 117)⟩,⟨(R u68 Z1864 68),(R Z5719 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2817 53),(R Z6678 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4254 u91 91),(R Z7199 u47 47),(R u1 Z392 1)⟩,⟨(R u96 Z1222 96),(R Z5207 u127 127),(R Z7675 u47 47),(R u96 Z1222 96)⟩,⟨(R u57 Z2095 57),Z5970,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3002 57),Z6786,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z657 14),Z4496,(R Z7326 u77 77),(R u14 Z657 14)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5356 u112 112),Z7835,(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6206,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3460,Z6892,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R Z7018 u46 46),(R u65 Z30 65)⟩,⟨Z935,(R Z4942 u106 106),Z7446,Z935⟩,⟨Z1735,(R (R Z5544 u106 106) u112 112),Z1735,Z1735⟩,⟨(R Z2691 u56 56),Z6502,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u14 Z248 14),Z4100,Z7123,(R u14 Z248 14)⟩,⟨Z1116,(R Z5088 u91 91),Z7576,Z1116⟩,⟨(R Z1949 u46 46),(R Z5756 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u128 (R u120 Z2900 120) 128),Z6724,(R u128 (R u120 Z2900 120) 128),(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4309 u127 127),Z7239,(R (R Z492 u78 78) u106 106)⟩,⟨Z1299,(R Z5232 u124 124),(R Z7702 u47 47),Z1299⟩,⟨(R Z2162 u46 46),Z6022,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6809,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z711,(R (R Z4564 u106 106) u112 112),(R (R Z7349 u46 46) u77 77),Z711⟩,⟨Z1500,(R Z5396 u127 127),Z1500,Z1500⟩,⟨Z2440,(R Z6262 u77 77),Z2440,Z2440⟩,⟨Z3531,Z6911,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3800,(R Z7055 u77 77),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z980 4),Z4967,(R Z7464 u46 46),(R u4 Z980 4)⟩,⟨Z1788,(R Z5574 u124 124),Z1788,Z1788⟩,⟨(R u53 Z2732 53),Z6550,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z304,Z4143,Z7145,Z304⟩,⟨Z1151,(R Z5114 u127 127),(R Z7619 u46 46),Z1151⟩,⟨Z1969,(R Z5793 u124 124),Z1969,Z1969⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z6744 u46 46),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4350 u91 91),(R Z7269 u47 47),(R u4 Z548 4)⟩,⟨Z1330,(R Z5278 u112 112),Z7743,Z1330⟩,⟨Z2228,(R Z6086 u46 46),Z2228,Z2228⟩,⟨Z3333,Z6834,Z3333,Z3333⟩⟩,⟨⟨Z750,(R (R Z4663 u112 112) u124 124),(R Z7377 u77 77),Z750⟩,⟨Z1564,(R Z5425 u91 91),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6322,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3586,(R Z6930 u77 77),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3873,Z7072,(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),(R (R Z5014 u106 106) u112 112),(R Z7486 u47 47),(R u68 Z1016 68)⟩,⟨(R u4 Z1828 4),(R Z5673 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),Z6602,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4200,(R Z7180 u77 77),(R u4 Z347 4)⟩,⟨Z1177,(R Z5164 u127 127),Z7646,Z1177⟩,⟨Z2032,(R (R Z5836 u124 124) u127 127),Z2032,Z2032⟩,⟨Z2946,(R Z6767 u77 77),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z587 68),Z4398,(R Z7299 u77 77),(R u68 Z587 68)⟩,⟨Z1363,(R Z5313 u91 91),(R Z7788 u47 47),Z1363⟩,⟨Z2253,Z6142,Z2253,Z2253⟩,⟨Z3412,Z6861,Z3412,Z3412⟩⟩,⟨⟨Z833,(R Z4706 u127 127),Z7402,Z833⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z5472 u91 91) u106 106) u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2608,(R Z6392 u47 47),Z2608,Z2608⟩,⟨Z3641,Z6960,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3725,Z6992,(R u1 Z17 1)⟩,⟨Z901,Z4923,(R Z7431 u47 47),Z901⟩,⟨(R u1 Z1663 1),(R Z5525 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,Z6470,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z176 1),(R Z4061 u91 91),(R Z7104 u47 47),(R u1 Z176 1)⟩,⟨Z1087,Z5067,(R Z7528 u47 47),Z1087⟩,⟨(R u53 Z1879 53),(R (R Z5729 u103 103) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2821 53),(R (R Z6692 u46 46) u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4269 u103 103),(R Z7212 u47 47),(R u65 Z422 65)⟩,⟨Z1235,(R (R Z5212 u91 91) u106 106),(R (R Z7682 u46 46) u47 47),Z1235⟩,⟨(R u121 Z2123 121),Z5986,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3012 57),(R Z6790 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4520 u103 103),(R Z7330 u77 77),(R u14 Z664 14)⟩,⟨(R Z1469 u61 61),(R (R Z5366 u103 103) u112 112),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2323,(R Z6220 u46 46),Z2323,Z2323⟩,⟨Z3486,(R Z6897 u46 46),Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R Z7028 u47 47),(R u65 Z34 65)⟩,⟨Z942,(R Z4949 u124 124),(R Z7450 u47 47),Z942⟩,⟨Z1744,(R (R Z5550 u106 106) u127 127),Z1744,Z1744⟩,⟨(R u120 Z2699 120),(R Z6518 u46 46),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4112 u124 124),Z7128,(R Z275 u78 78)⟩,⟨Z1122,(R Z5094 u91 91),(R Z7584 u46 46),Z1122⟩,⟨Z1954,(R (R Z5765 u106 106) u124 124),Z1954,Z1954⟩,⟨(R u120 Z2904 120),(R Z6728 u47 47),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z515,(R Z4316 u91 91),(R Z7245 u47 47),Z515⟩,⟨Z1310,(R (R Z5258 u103 103) u106 106),(R Z7720 u47 47),Z1310⟩,⟨Z2213,Z6042,Z2213,Z2213⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z6815 u47 47),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z719,(R (R Z4580 u106 106) u124 124),(R Z7357 u77 77),Z719⟩,⟨(R u62 Z1509 62),(R (R Z5402 u112 112) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R Z6278 u46 46) u77 77),(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,⟨Z3547,(R Z6917 u77 77),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3830,(R Z7059 u77 77),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z987 4),(R Z4972 u112 112),Z7469,(R u4 Z987 4)⟩,⟨Z1793,(R (R Z5585 u124 124) u127 127),Z1793,Z1793⟩,⟨(R u117 Z2738 117),(R Z6557 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z328,Z4166,(R Z7160 u47 47),Z328⟩,⟨Z1158,(R Z5139 u103 103),(R (R Z7627 u46 46) u47 47),Z1158⟩,⟨Z1974,(R Z5804 u124 124),Z1974,Z1974⟩,⟨(R u121 Z2933 121),Z6749,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4366 u91 91) u127 127),(R Z7275 u47 47),(R u4 Z557 4)⟩,⟨Z1336,Z5286,(R Z7751 u47 47),Z1336⟩,⟨Z2234,Z6102,Z2234,Z2234⟩,⟨Z3352,Z6842,Z3352,Z3352⟩⟩,⟨⟨(R Z754 u77 77),(R (R Z4672 u112 112) u127 127),(R (R Z7384 u46 46) u77 77),(R Z754 u77 77)⟩,⟨Z1568,(R Z5448 u91 91),Z1568,Z1568⟩,⟨Z2560,(R Z6336 u46 46),Z2560,Z2560⟩,⟨Z3593,Z6935,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3877,Z7077,(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),(R Z5022 u112 112),Z7499,(R u53 Z1032 53)⟩,⟨(R u4 Z1836 4),(R Z5687 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2759 53),(R Z6618 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4214 u106 106),(R (R Z7184 u46 46) u77 77),(R u68 Z361 68)⟩,⟨Z1181,(R Z5172 u112 112),Z7650,Z1181⟩,⟨Z2045,(R (R Z5844 u112 112) u124 124),Z2045,Z2045⟩,⟨(R u57 Z2950 57),(R Z6772 u77 77),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z595,Z4403,(R (R Z7303 u46 46) u77 77),Z595⟩,⟨Z1397,(R (R Z5324 u91 91) u124 124),(R Z7799 u46 46),Z1397⟩,⟨Z2261,(R Z6160 u47 47),Z2261,Z2261⟩,⟨Z3420,(R Z6871 u47 47),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4726 u124 124) u127 127),Z7411,(R u65 Z849 65)⟩,⟨(R u96 Z1638 96),(R (R Z5478 u91 91) u124 124),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2613,Z6409,Z2613,Z2613⟩,⟨Z3647,Z6966,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3730,(R Z6998 u47 47),(R u65 Z22 65)⟩,⟨Z911,(R Z4930 u112 112),Z7437,Z911⟩,⟨(R u65 Z1694 65),(R (R Z5532 u103 103) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2669,(R Z6480 u46 46),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z207 65),Z4075,Z7112,(R u65 Z207 65)⟩,⟨Z1100,Z5076,(R Z7549 u47 47),Z1100⟩,⟨(R u117 Z1905 117),(R (R (R Z5737 u103 103) u112 112) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2845 117),Z6714,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z440,(R Z4274 u106 106),(R Z7223 u46 46),Z440⟩,⟨(R u57 Z1250 57),(R Z5216 u91 91),Z7691,(R u57 Z1250 57)⟩,⟨Z2138,Z5998,Z2138,Z2138⟩,⟨(R u121 Z3039 121),Z6797,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R (R Z4542 u103 103) u124 124),(R Z7337 u77 77),(R (R u14 Z676 14) u46 46)⟩,⟨(R Z1473 u61 61),(R Z5376 u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2345 u77 77),(R Z6234 u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3493,Z6903,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3784,Z7038,(R u4 (R u1 Z39 1) 4)⟩,⟨Z966,(R (R Z4956 u91 91) u106 106),Z7455,Z966⟩,⟨(R Z1762 u106 106),(R Z5558 u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2721 53),Z6534,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4122,(R Z7133 u46 46),(R Z280 u78 78)⟩,⟨Z1126,(R (R Z5101 u91 91) u127 127),Z7592,Z1126⟩,⟨Z1961,(R (R (R Z5771 u106 106) u112 112) u124 124),Z1961,Z1961⟩,⟨(R u57 Z2917 57),Z6735,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z526,(R (R Z4327 u91 91) u103 103),(R Z7253 u46 46),Z526⟩,⟨Z1317,(R Z5263 u103 103),(R Z7730 u47 47),Z1317⟩,⟨Z2219,Z6058,Z2219,Z2219⟩,⟨(R (R Z3233 u61 61) u64 64),Z6823,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z736,(R Z4623 u112 112),(R Z7364 u77 77),Z736⟩,⟨(R u62 (R u14 Z1519 14) 62),(R Z5411 u127 127),(R u62 (R u14 Z1519 14) 62),(R u62 (R u14 Z1519 14) 62)⟩,⟨(R (R Z2476 u46 46) u47 47),Z6294,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3564,(R Z6922 u77 77),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3841,(R Z7063 u77 77),(R u4 Z146 4)⟩,⟨(R u68 Z1002 68),(R Z4999 u124 124),Z7474,(R u68 Z1002 68)⟩,⟨(R Z1814 u103 103),(R Z5658 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2742 117),Z6574,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z333 u103 103),Z4171,(R (R Z7167 u46 46) u47 47),(R Z333 u103 103)⟩,⟨Z1165,(R Z5148 u106 106),Z7635,Z1165⟩,⟨Z1984,(R Z5817 u112 112),Z1984,Z1984⟩,⟨(R u121 Z2937 121),Z6754,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4379 u103 103),(R Z7284 u47 47),(R u4 Z564 4)⟩,⟨Z1340,(R Z5293 u112 112),(R Z7760 u47 47),Z1340⟩,⟨Z2238,Z6118,Z2238,Z2238⟩,⟨Z3359,Z6846,Z3359,Z3359⟩⟩,⟨⟨(R u14 Z762 14),(R Z4682 u124 124),(R (R Z7389 u47 47) u77 77),(R u14 Z762 14)⟩,⟨Z1572,(R (R (R Z5457 u91 91) u103 103) u112 112),Z1572,Z1572⟩,⟨Z2585,Z6358,Z2585,Z2585⟩,⟨Z3611,Z6939,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3881,Z7083,(R u68 Z164 68)⟩,⟨(R u117 Z1053 117),(R Z5035 u127 127),(R Z7508 u46 46),(R u117 Z1053 117)⟩,⟨(R u68 Z1851 68),(R Z5701 u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2763 53),(R Z6642 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4230,Z7191,(R u68 Z371 68)⟩,⟨(R Z1205 u56 56),(R Z5180 u124 124),Z7655,(R Z1205 u56 56)⟩,⟨(R u120 Z2068 120),(R Z5856 u127 127),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2954 57),(R (R Z6776 u47 47) u77 77),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u14 Z606 14),(R Z4412 u124 124),(R Z7310 u77 77),(R u14 Z606 14)⟩,⟨Z1409,(R Z5330 u106 106),Z7806,Z1409⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z6178,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3427,Z6884,Z3427,Z3427⟩⟩,⟨⟨Z864,(R Z4906 u91 91),Z7418,Z864⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5485 u91 91) u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2637,Z6422,Z2637,Z2637⟩,⟨Z3675,Z6972,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R Z6978 u46 46),(R u1 Z7 1)⟩,⟨Z882,(R Z4914 u112 112),Z7424,Z882⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2648,Z6450,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z169 68),(R Z3931 u103 103),Z7089,(R u68 Z169 68)⟩,⟨(R u117 Z1064 117),(R Z5044 u124 124),Z7516,(R u117 Z1064 117)⟩,⟨(R u68 Z1860 68),(R (R (R Z5714 u103 103) u106 106) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2786 117),Z6666,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4250 u127 127),Z7196,(R u68 Z379 68)⟩,⟨(R u96 Z1213 96),Z5194,Z7667,(R u96 Z1213 96)⟩,⟨(R u57 Z2089 57),Z5958,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2999,Z6782,Z2999,Z2999⟩⟩,⟨⟨(R u14 Z653 14),(R Z4474 u106 106),(R Z7321 u77 77),(R u14 Z653 14)⟩,⟨(R Z1420 u32 32),(R Z5337 u124 124),Z7825,(R Z1420 u32 32)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6194,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3446,Z6889,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R Z7006 u47 47),(R u65 Z27 65)⟩,⟨Z917,Z4938,Z7442,Z917⟩,⟨Z1726,(R (R Z5539 u103 103) u124 124),Z1726,Z1726⟩,⟨Z2681,Z6494,Z2681,Z2681⟩⟩,⟨⟨Z228,(R Z4084 u106 106),Z7119,Z228⟩,⟨Z1110,Z5082,Z7568,Z1110⟩,⟨Z1937,(R (R (R Z5751 u103 103) u124 124) u127 127),Z1937,Z1937⟩,⟨(R u120 Z2897 120),Z6721,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4293,Z7232,(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 Z1280 121),(R Z5225 u106 106),Z7699,(R u121 Z1280 121)⟩,⟨(R Z2159 u46 46),(R Z6016 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3074 u64 64),Z6806,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z707,(R (R Z4561 u106 106) u112 112),(R Z7344 u77 77),Z707⟩,⟨(R Z1497 u77 77),(R Z5389 u127 127),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),(R Z6253 u77 77),(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126)⟩,⟨Z3503,Z6908,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z88,Z3794,Z7048,Z88⟩,⟨(R u4 Z973 4),(R Z4961 u91 91),Z7461,(R u4 Z973 4)⟩,⟨Z1771,(R (R Z5569 u112 112) u124 124),Z1771,Z1771⟩,⟨(R u53 Z2728 53),Z6545,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z301,Z4134,Z7140,Z301⟩,⟨Z1135,(R Z5108 u112 112),(R Z7601 u46 46),Z1135⟩,⟨Z1966,(R (R Z5782 u106 106) u127 127),Z1966,Z1966⟩,⟨(R u57 Z2926 57),Z6740,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4345 u91 91),(R Z7261 u46 46),(R Z544 u91 91)⟩,⟨Z1326,(R Z5271 u106 106),(R Z7738 u47 47),Z1326⟩,⟨Z2224,Z6074,Z2224,Z2224⟩,⟨Z3319,Z6830,Z3319,Z3319⟩⟩,⟨⟨Z741,(R Z4656 u112 112),(R Z7372 u77 77),Z741⟩,⟨(R u96 Z1537 96),(R Z5422 u91 91),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6310,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3582,(R Z6927 u77 77),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3861,Z7069,(R u4 Z153 4)⟩,⟨(R u68 Z1012 68),(R (R Z5009 u103 103) u124 124),Z7481,(R u68 Z1012 68)⟩,⟨(R u4 Z1822 4),(R Z5667 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2748 117),(R Z6586 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4194 u91 91),(R Z7177 u77 77),(R u4 Z341 4)⟩,⟨Z1174,(R Z5158 u112 112),Z7643,Z1174⟩,⟨(R Z2001 u47 47),(R Z5825 u124 124),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2943 121),(R Z6764 u77 77),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4395 u112 112),(R Z7296 u77 77),(R u68 Z581 68)⟩,⟨Z1349,(R Z5302 u127 127),(R Z7783 u46 46),Z1349⟩,⟨Z2243,Z6134,Z2243,Z2243⟩,⟨Z3385,Z6856,Z3385,Z3385⟩⟩,⟨⟨(R u96 Z792 96),(R Z4692 u127 127),Z7399,(R u96 Z792 96)⟩,⟨(R u96 Z1582 96),(R (R (R Z5466 u91 91) u106 106) u112 112),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2602,Z6378,Z2602,Z2602⟩,⟨Z3635,Z6944,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3707,Z6985,(R u1 Z12 1)⟩,⟨Z895,(R Z4920 u127 127),Z7428,Z895⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5502 u91 91) u127 127),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2660,Z6458,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z173 68),Z4053,Z7096,(R u68 Z173 68)⟩,⟨Z1070,(R Z5058 u91 91),Z7522,Z1070⟩,⟨Z1865,(R Z5720 u103 103),Z1865,Z1865⟩,⟨(R u53 Z2818 53),(R Z6680 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4258,Z7204,(R u1 Z398 1)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z5208 u91 91),Z7676,(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u57 Z2097 57),Z5974,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3003 57),Z6787,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4512 u127 127),(R Z7327 u77 77),(R u14 Z658 14)⟩,⟨Z1447,(R Z5360 u124 124),(R (R Z7837 u46 46) u47 47),Z1447⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6210,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3470,Z6893,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,Z7020,(R u65 Z31 65)⟩,⟨Z938,Z4944,Z7447,Z938⟩,⟨Z1736,(R Z5545 u106 106),Z1736,Z1736⟩,⟨(R Z2692 u56 56),Z6506,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z251,Z4103,(R Z7124 u46 46),Z251⟩,⟨Z1119,(R (R Z5091 u91 91) u103 103),Z7578,Z1119⟩,⟨(R Z1950 u46 46),(R (R Z5758 u106 106) u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u120 Z2901 120),Z6725,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z493,(R Z4310 u127 127),Z7242,Z493⟩,⟨Z1300,(R Z5234 u127 127),(R Z7708 u46 46),Z1300⟩,⟨Z2189,Z6030,Z2189,Z2189⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6810,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z713,(R Z4566 u106 106),(R (R Z7350 u47 47) u77 77),Z713⟩,⟨(R u14 Z1506 14),(R Z5397 u112 112),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),(R Z6266 u77 77),(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3536,Z6912,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3801,(R Z7056 u77 77),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z982 4),(R Z4968 u103 103),(R Z7465 u47 47),(R u4 Z982 4)⟩,⟨Z1789,(R Z5576 u127 127),Z1789,Z1789⟩,⟨(R u53 Z2735 53),(R Z6553 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z306,(R Z4150 u106 106),(R Z7155 u47 47),Z306⟩,⟨Z1153,Z5129,(R Z7620 u47 47),Z1153⟩,⟨Z1970,(R Z5797 u112 112),Z1970,Z1970⟩,⟨(R u121 Z2930 121),(R Z6745 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4358 u91 91) u124 124),Z7272,(R u4 Z551 4)⟩,⟨Z1331,(R Z5282 u124 124),(R Z7744 u46 46),Z1331⟩,⟨Z2230,(R Z6088 u46 46),Z2230,Z2230⟩,⟨Z3337,(R Z6835 u46 46),Z3337,Z3337⟩⟩,⟨⟨Z751,(R (R Z4664 u112 112) u124 124),(R (R Z7379 u46 46) u77 77),Z751⟩,⟨Z1565,(R (R Z5428 u91 91) u124 124),Z1565,Z1565⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6326,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3587,Z6932,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3874,Z7073,(R u4 Z157 4)⟩,⟨Z1018,(R Z5015 u106 106),Z7490,Z1018⟩,⟨(R u4 Z1831 4),(R Z5677 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2752 117),Z6606,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4208,(R Z7181 u77 77),(R u4 Z351 4)⟩,⟨Z1178,(R Z5165 u112 112),Z7647,Z1178⟩,⟨Z2035,(R Z5838 u112 112),Z2035,Z2035⟩,⟨(R u62 (R u57 Z2947 57) 62),(R Z6768 u77 77),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u68 Z589 68),Z4399,(R Z7300 u77 77),(R u68 Z589 68)⟩,⟨Z1367,(R (R Z5320 u91 91) u112 112),(R (R Z7791 u46 46) u47 47),Z1367⟩,⟨Z2254,Z6146,Z2254,Z2254⟩,⟨Z3413,(R Z6866 u47 47),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z840 65),(R Z4707 u127 127),Z7406,(R u65 Z840 65)⟩,⟨(R u96 Z1635 96),(R (R Z5474 u91 91) u112 112),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2609,Z6394,Z2609,Z2609⟩,⟨Z3642,Z6961,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,Z6995,(R u1 Z18 1)⟩,⟨Z903,(R Z4926 u103 103),Z7432,Z903⟩,⟨(R u1 Z1668 1),Z5526,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2665,Z6473,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z180 1),(R Z4063 u91 91),Z7107,(R u1 Z180 1)⟩,⟨Z1088,(R Z5070 u124 124),Z7529,Z1088⟩,⟨(R u53 Z1885 53),(R (R Z5731 u103 103) u127 127),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2822 53),(R Z6694 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4270 u103 103),Z7217,(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R Z5213 u91 91),(R Z7683 u46 46),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),Z5989,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3013 57),Z6791,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4523 u103 103),(R Z7332 u77 77),(R u14 Z666 14)⟩,⟨(R Z1470 u61 61),(R (R Z5370 u103 103) u124 124),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2332,(R Z6222 u47 47),Z2332,Z2332⟩,⟨Z3488,(R Z6898 u47 47),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3763,(R (R Z7031 u46 46) u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨Z950,(R Z4951 u127 127),Z7451,Z950⟩,⟨Z1750,(R Z5552 u112 112),Z1750,Z1750⟩,⟨(R u120 Z2704 120),(R Z6520 u46 46),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4118 u127 127),Z7129,(R Z276 u78 78)⟩,⟨Z1123,(R (R Z5095 u91 91) u112 112),Z7586,Z1123⟩,⟨Z1955,(R (R Z5767 u106 106) u127 127),Z1955,Z1955⟩,⟨(R u128 (R u120 Z2905 120) 128),(R Z6732 u77 77),(R u128 (R u120 Z2905 120) 128),(R u128 (R u120 Z2905 120) 128)⟩⟩,⟨⟨Z517,(R Z4321 u91 91),Z7248,Z517⟩,⟨Z1311,(R Z5259 u103 103),(R Z7723 u46 46),Z1311⟩,⟨(R Z2214 u47 47),Z6046,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z6818,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z722,(R (R Z4586 u106 106) u127 127),(R (R Z7358 u46 46) u77 77),Z722⟩,⟨(R u62 (R u14 Z1510 14) 62),(R Z5405 u124 124),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R (R Z2453 u103 103) u127 127),(R (R Z6280 u46 46) u77 77),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3548,(R Z6919 u77 77),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3833,(R Z7060 u77 77),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z989 4),Z4973,(R Z7470 u46 46),(R u4 Z989 4)⟩,⟨Z1799,(R Z5654 u103 103),Z1799,Z1799⟩,⟨(R u117 Z2739 117),Z6561,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z329 u103 103),Z4167,Z7161,(R Z329 u103 103)⟩,⟨Z1160,(R (R Z5141 u103 103) u112 112),(R Z7630 u47 47),Z1160⟩,⟨Z1975,(R Z5806 u127 127),Z1975,Z1975⟩,⟨(R u121 Z2934 121),Z6750,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4367 u91 91) u127 127),(R Z7279 u46 46),(R u4 Z560 4)⟩,⟨Z1337,(R Z5289 u124 124),(R Z7755 u46 46),Z1337⟩,⟨Z2235,(R Z6106 u77 77),Z2235,Z2235⟩,⟨Z3353,Z6843,Z3353,Z3353⟩⟩,⟨⟨(R Z755 u77 77),Z4673,(R (R Z7385 u47 47) u77 77),(R Z755 u77 77)⟩,⟨Z1569,(R (R Z5453 u91 91) u127 127),Z1569,Z1569⟩,⟨Z2576,(R Z6340 u47 47),Z2576,Z2576⟩,⟨Z3595,Z6936,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3878,(R Z7078 u46 46),(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),(R Z5026 u124 124),Z7501,(R u53 Z1038 53)⟩,⟨(R u4 Z1837 4),(R (R Z5690 u112 112) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2760 53),Z6622,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4222,(R (R Z7185 u47 47) u77 77),(R u68 Z365 68)⟩,⟨Z1182,(R Z5173 u112 112),Z7652,Z1182⟩,⟨(R Z2053 u56 56),(R (R Z5846 u112 112) u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z2951 57) 62),(R Z6773 u77 77),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4409 u124 124),(R (R Z7304 u47 47) u77 77),(R u14 Z602 14)⟩,⟨Z1398,(R (R Z5326 u91 91) u127 127),Z7801,Z1398⟩,⟨Z2264,Z6162,Z2264,Z2264⟩,⟨Z3422,(R Z6874 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4727 u124 124) u127 127),Z7412,(R u65 Z851 65)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5480 u91 91) u127 127),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2623,Z6410,Z2623,Z2623⟩,⟨Z3649,(R Z6967 u46 46),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3732,Z6999,(R u65 Z23 65)⟩,⟨Z913,Z4931,Z7438,Z913⟩,⟨(R u65 Z1698 65),(R Z5533 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2670,(R Z6482 u47 47),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z208 65),Z4076,Z7113,(R u65 Z208 65)⟩,⟨Z1101,(R Z5077 u103 103),(R Z7553 u46 46),Z1101⟩,⟨(R u117 Z1907 117),(R (R Z5740 u103 103) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u128 (R u120 Z2890 120) 128),(R Z6715 u77 77),(R u128 (R u120 Z2890 120) 128),(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨(R u14 Z447 14),Z4278,(R Z7224 u47 47),(R u14 Z447 14)⟩,⟨(R u121 Z1268 121),(R (R Z5219 u91 91) u124 124),Z7692,(R u121 Z1268 121)⟩,⟨Z2140,Z6002,Z2140,Z2140⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z6798,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R (R Z4544 u103 103) u124 124),(R Z7338 u77 77),(R (R u14 Z677 14) u46 46)⟩,⟨Z1475,(R (R Z5379 u106 106) u124 124),Z1475,Z1475⟩,⟨(R Z2346 u77 77),(R Z6238 u77 77),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3495,Z6904,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3786,Z7040,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z967 u91 91),(R Z4957 u91 91),Z7456,(R Z967 u91 91)⟩,⟨(R Z1763 u106 106),(R Z5559 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2722 53),Z6537,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z281,Z4125,(R Z7134 u47 47),Z281⟩,⟨Z1127,(R Z5104 u103 103),(R Z7593 u46 46),Z1127⟩,⟨Z1962,(R (R (R Z5773 u106 106) u112 112) u127 127),Z1962,Z1962⟩,⟨(R u57 Z2918 57),Z6736,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z532,(R (R Z4328 u91 91) u103 103),(R Z7254 u47 47),Z532⟩,⟨Z1319,(R (R Z5265 u103 103) u124 124),Z7734,Z1319⟩,⟨Z2220,Z6061,Z2220,Z2220⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6824,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z737,Z4629,(R Z7365 u77 77),Z737⟩,⟨(R u62 (R u14 Z1520 14) 62),(R (R Z5416 u124 124) u127 127),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6298,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3566,(R Z6923 u77 77),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3854,(R (R Z7064 u46 46) u77 77),(R u4 Z147 4)⟩,⟨(R u68 Z1004 68),(R Z5001 u127 127),(R Z7475 u46 46),(R u68 Z1004 68)⟩,⟨Z1815,(R (R Z5660 u103 103) u124 124),Z1815,Z1815⟩,⟨(R u117 Z2743 117),Z6578,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z334,(R Z4178 u124 124),(R Z7168 u46 46),Z334⟩,⟨Z1166,(R (R Z5150 u106 106) u112 112),Z7636,Z1166⟩,⟨Z1987,(R Z5818 u112 112),Z1987,Z1987⟩,⟨(R u121 Z2938 121),Z6755,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4380 u103 103),(R (R Z7287 u46 46) u47 47),(R u4 Z566 4)⟩,⟨Z1342,(R (R Z5295 u112 112) u124 124),(R (R Z7763 u46 46) u47 47),Z1342⟩,⟨Z2239,Z6122,Z2239,Z2239⟩,⟨Z3373,Z6850,Z3373,Z3373⟩⟩,⟨⟨(R u14 Z771 14),(R Z4683 u124 124),(R (R (R Z7392 u46 46) u47 47) u77 77),(R u14 Z771 14)⟩,⟨Z1573,(R (R Z5458 u91 91) u103 103),Z1573,Z1573⟩,⟨Z2598,Z6361,Z2598,Z2598⟩,⟨Z3613,Z6940,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3882,Z7084,(R u68 Z165 68)⟩,⟨(R u117 Z1056 117),(R Z5036 u112 112),(R Z7509 u47 47),(R u117 Z1056 117)⟩,⟨(R u68 Z1853 68),(R (R Z5706 u124 124) u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6644 u47 47),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z372 68),Z4233,Z7192,(R u68 Z372 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5182 u127 127),(R Z7656 u46 46),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u120 Z2072 120),(R (R Z5861 u124 124) u127 127),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2955 57),(R Z6777 u77 77),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z607 14),(R Z4418 u127 127),(R Z7315 u77 77),(R u14 Z607 14)⟩,⟨Z1410,Z5331,(R Z7808 u46 46),Z1410⟩,⟨(R (R Z2290 u106 106) u112 112),Z6182,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3428,(R Z6885 u77 77),Z3428,Z3428⟩⟩,⟨⟨Z871,Z4907,(R Z7419 u46 46),Z871⟩,⟨(R u96 Z1644 96),(R (R Z5487 u91 91) u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2639,(R Z6434 u46 46),Z2639,Z2639⟩,⟨Z3682,Z6973,Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3692,(R Z6979 u47 47),(R u1 Z9 1)⟩,⟨Z885,Z4915,Z7425,Z885⟩,⟨(R u96 Z1649 96),(R Z5494 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2649,Z6453,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z170 68),(R Z3971 u127 127),(R Z7091 u46 46),(R u68 Z170 68)⟩,⟨(R u117 Z1065 117),(R Z5046 u127 127),Z7517,(R u117 Z1065 117)⟩,⟨(R u68 Z1862 68),(R (R (R Z5716 u103 103) u106 106) u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2789 117),(R Z6674 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z387,(R Z4251 u127 127),Z7197,Z387⟩,⟨(R u96 Z1216 96),(R Z5201 u112 112),(R Z7670 u47 47),(R u96 Z1216 96)⟩,⟨(R u57 Z2091 57),Z5962,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3000 57),Z6783,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4491,(R Z7322 u77 77),(R u14 Z654 14)⟩,⟨(R u96 Z1431 96),(R Z5339 u127 127),(R (R Z7827 u46 46) u47 47),(R u96 Z1431 96)⟩,⟨Z2295,Z6198,Z2295,Z2295⟩,⟨Z3456,Z6890,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,Z7009,(R u65 Z28 65)⟩,⟨Z922,Z4940,Z7444,Z922⟩,⟨Z1729,(R (R Z5541 u103 103) u127 127),Z1729,Z1729⟩,⟨(R Z2689 u56 56),Z6498,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u14 Z236 14),Z4088,Z7120,(R u14 Z236 14)⟩,⟨Z1113,(R Z5085 u124 124),(R Z7574 u46 46),Z1113⟩,⟨(R Z1945 u46 46),(R (R Z5754 u106 106) u112 112),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2898 120),Z6722,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R Z490 u106 106),Z4294,(R Z7235 u47 47),(R Z490 u106 106)⟩,⟨(R Z1282 u91 91),(R Z5228 u112 112),Z7700,(R Z1282 u91 91)⟩,⟨Z2160,(R Z6018 u47 47),Z2160,Z2160⟩,⟨(R Z3075 u64 64),Z6807,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z708,(R (R Z4562 u106 106) u112 112),(R Z7347 u77 77),Z708⟩,⟨(R Z1498 u77 77),(R Z5390 u112 112),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),(R Z6254 u77 77),(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3505,Z6909,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3795,(R Z7049 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4963 u91 91) u124 124),Z7462,(R u4 Z976 4)⟩,⟨Z1782,(R (R Z5571 u112 112) u127 127),Z1782,Z1782⟩,⟨(R u53 Z2729 53),Z6546,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z302,Z4136,(R Z7141 u46 46),Z302⟩,⟨Z1137,Z5109,(R Z7602 u47 47),Z1137⟩,⟨Z1967,(R (R (R Z5787 u106 106) u124 124) u127 127),Z1967,Z1967⟩,⟨(R u57 Z2927 57),Z6742,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4346 u91 91),(R Z7262 u47 47),(R Z545 u91 91)⟩,⟨Z1328,(R (R Z5274 u106 106) u124 124),Z7739,Z1328⟩,⟨Z2225,Z6078,Z2225,Z2225⟩,⟨Z3327,Z6831,Z3327,Z3327⟩⟩,⟨⟨Z748,(R (R Z4661 u112 112) u124 124),(R (R Z7373 u46 46) u77 77),Z748⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z5423 u91 91),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6314,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3583,(R (R Z6928 u46 46) u77 77),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3866,Z7070,(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),(R (R Z5011 u103 103) u127 127),(R (R Z7483 u46 46) u47 47),(R u68 Z1013 68)⟩,⟨(R u4 Z1825 4),(R (R Z5669 u106 106) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2749 117),(R Z6588 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4196 u91 91),(R Z7178 u77 77),(R u4 Z345 4)⟩,⟨Z1175,Z5159,Z7644,Z1175⟩,⟨(R Z2003 u47 47),(R Z5827 u127 127),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2944 121),(R Z6765 u77 77),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4396 u112 112),(R Z7297 u77 77),(R u68 Z583 68)⟩,⟨Z1352,(R Z5306 u127 127),(R Z7784 u47 47),Z1352⟩,⟨Z2245,Z6138,Z2245,Z2245⟩,⟨Z3386,Z6858,Z3386,Z3386⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4697 u124 124),Z7400,(R (R Z806 u78 78) u112 112)⟩,⟨(R u96 Z1587 96),(R (R Z5467 u91 91) u106 106),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2606,Z6382,Z2606,Z2606⟩,⟨Z3637,Z6950,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3710,(R Z6988 u46 46),(R u1 Z13 1)⟩,⟨Z897,Z4921,Z7429,Z897⟩,⟨(R u96 Z1653 96),(R (R (R Z5507 u91 91) u124 124) u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2661,Z6462,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z174 68),Z4056,Z7097,(R u68 Z174 68)⟩,⟨Z1076,Z5059,Z7525,Z1076⟩,⟨Z1871,(R (R Z5722 u103 103) u124 124),Z1871,Z1871⟩,⟨(R u53 Z2819 53),Z6682,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4266,Z7206,(R u65 Z415 65)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R Z5210 u91 91),(R Z7678 u46 46),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2105,Z5978,Z2105,Z2105⟩,⟨(R u57 Z3010 57),Z6788,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z660 14),(R (R Z4516 u103 103) u106 106),(R (R Z7328 u46 46) u77 77),(R u14 Z660 14)⟩,⟨Z1450,(R Z5362 u127 127),(R Z7838 u46 46),Z1450⟩,⟨(R (R Z2320 u46 46) u61 61),Z6214,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3471,Z6894,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R Z7023 u46 46),(R u65 Z32 65)⟩,⟨Z940,(R Z4945 u112 112),Z7448,Z940⟩,⟨Z1738,(R Z5546 u106 106),Z1738,Z1738⟩,⟨(R u120 Z2693 120),Z6510,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z264,Z4104,(R Z7125 u47 47),Z264⟩,⟨Z1120,(R (R Z5092 u91 91) u106 106),Z7579,Z1120⟩,⟨Z1951,(R (R Z5760 u106 106) u127 127),Z1951,Z1951⟩,⟨(R u128 (R u120 Z2902 120) 128),Z6726,(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨Z512,(R Z4311 u127 127),Z7243,Z512⟩,⟨Z1302,(R Z5251 u112 112),(R Z7714 u46 46),Z1302⟩,⟨Z2198,Z6034,Z2198,Z2198⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z6813,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z716,(R Z4570 u106 106),(R Z7353 u77 77),Z716⟩,⟨(R u62 Z1507 62),(R Z5398 u112 112),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6270 u77 77),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3540,(R Z6913 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3806,(R Z7057 u77 77),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z984 4),(R Z4969 u106 106),Z7466,(R u4 Z984 4)⟩,⟨Z1790,(R Z5578 u124 124),Z1790,Z1790⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6554 u46 46),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z315,Z4158,Z7158,Z315⟩,⟨Z1155,(R Z5131 u112 112),(R Z7623 u46 46),Z1155⟩,⟨Z1971,(R (R Z5799 u112 112) u124 124),Z1971,Z1971⟩,⟨(R u121 Z2931 121),Z6746,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4359 u91 91) u124 124),Z7273,(R u4 Z554 4)⟩,⟨Z1334,(R Z5284 u127 127),(R Z7745 u47 47),Z1334⟩,⟨Z2232,(R Z6090 u47 47),Z2232,Z2232⟩,⟨Z3341,(R Z6836 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R Z752 u77 77),(R (R Z4669 u112 112) u127 127),(R (R Z7380 u47 47) u77 77),(R Z752 u77 77)⟩,⟨Z1566,(R (R Z5430 u91 91) u127 127),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6330,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3589,Z6933,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3875,Z7074,(R u4 Z158 4)⟩,⟨Z1023,(R (R Z5018 u106 106) u124 124),Z7491,Z1023⟩,⟨(R u4 Z1833 4),(R Z5679 u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,Z6610,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z352 4),(R Z4210 u103 103),(R Z7182 u77 77),(R u4 Z352 4)⟩,⟨Z1179,Z5166,(R Z7648 u46 46),Z1179⟩,⟨Z2039,(R (R Z5840 u112 112) u124 124),Z2039,Z2039⟩,⟨(R u57 Z2948 57),(R Z6769 u77 77),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4400,(R Z7301 u77 77),(R u68 Z590 68)⟩,⟨Z1394,(R Z5321 u91 91),Z7797,Z1394⟩,⟨Z2255,(R Z6154 u46 46),Z2255,Z2255⟩,⟨Z3415,Z6869,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z843 65),(R Z4708 u127 127),(R Z7407 u46 46),(R u65 Z843 65)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5475 u91 91),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2610,Z6402,Z2610,Z2610⟩,⟨Z3644,Z6964,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,Z6996,(R u65 Z20 65)⟩,⟨Z905,(R Z4927 u106 106),Z7434,Z905⟩,⟨(R u65 Z1689 65),(R Z5529 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,Z6474,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z186 1),(R Z4064 u91 91),Z7108,(R u1 Z186 1)⟩,⟨Z1090,(R Z5072 u127 127),(R Z7535 u46 46),Z1090⟩,⟨(R u53 Z1887 53),(R (R Z5732 u103 103) u112 112),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6696 u46 46),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4271 u103 103),Z7220,(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R Z5214 u91 91),(R Z7685 u47 47),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z5990,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3014 57),Z6795,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4531 u103 103),(R Z7333 u77 77),(R u14 Z669 14)⟩,⟨(R Z1471 u61 61),(R (R Z5372 u103 103) u127 127),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2342,(R Z6224 u47 47),Z2342,Z2342⟩,⟨Z3489,(R Z6901 u77 77),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3778,(R Z7034 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨Z956,(R Z4952 u91 91),Z7453,Z956⟩,⟨(R Z1760 u106 106),Z5553,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u120 Z2705 120),Z6526,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z277,(R Z4119 u127 127),Z7131,Z277⟩,⟨Z1124,(R Z5096 u91 91),Z7588,Z1124⟩,⟨Z1957,(R (R Z5768 u106 106) u112 112),Z1957,Z1957⟩,⟨(R u120 Z2908 120),Z6733,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z518,(R Z4322 u91 91),Z7251,Z518⟩,⟨Z1313,(R Z5260 u103 103),(R Z7724 u47 47),Z1313⟩,⟨(R Z2215 u47 47),Z6050,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z6819,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R Z729 u47 47),(R Z4609 u124 124),(R (R Z7359 u47 47) u77 77),(R Z729 u47 47)⟩,⟨(R u14 Z1517 14),(R Z5407 u127 127),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2472,(R (R Z6284 u47 47) u77 77),Z2472,Z2472⟩,⟨Z3550,(R Z6920 u77 77),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3835,(R Z7061 u77 77),(R u4 Z144 4)⟩,⟨(R u4 Z990 4),(R Z4976 u124 124),(R Z7471 u47 47),(R u4 Z990 4)⟩,⟨Z1805,(R Z5655 u103 103),Z1805,Z1805⟩,⟨(R u117 Z2740 117),Z6562,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z330 u103 103),Z4168,(R Z7163 u46 46),(R Z330 u103 103)⟩,⟨Z1161,(R Z5142 u103 103),Z7633,Z1161⟩,⟨Z1978,(R Z5810 u127 127),Z1978,Z1978⟩,⟨(R u121 Z2935 121),Z6751,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4368 u91 91) u127 127),(R Z7280 u47 47),(R u4 Z561 4)⟩,⟨Z1338,(R Z5291 u127 127),(R Z7756 u47 47),Z1338⟩,⟨Z2236,Z6110,Z2236,Z2236⟩,⟨Z3355,(R Z6844 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R Z757 u77 77),Z4674,(R Z7386 u77 77),(R Z757 u77 77)⟩,⟨Z1570,(R (R (R Z5454 u91 91) u103 103) u106 106),Z1570,Z1570⟩,⟨Z2581,Z6342,Z2581,Z2581⟩,⟨Z3596,Z6937,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3879,(R Z7079 u47 47),(R u68 Z162 68)⟩,⟨(R u53 Z1041 53),(R Z5029 u112 112),Z7502,(R u53 Z1041 53)⟩,⟨(R u4 Z1838 4),(R (R Z5692 u112 112) u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6634,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u68 Z366 68),Z4224,Z7189,(R u68 Z366 68)⟩,⟨(R Z1203 u32 32),(R (R Z5175 u112 112) u124 124),Z7653,(R Z1203 u32 32)⟩,⟨(R Z2055 u56 56),(R (R (R Z5851 u112 112) u124 124) u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z2952 57) 62),(R Z6774 u77 77),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u14 Z603 14),(R Z4410 u124 124),(R Z7305 u77 77),(R u14 Z603 14)⟩,⟨Z1403,Z5328,Z7803,Z1403⟩,⟨Z2266,(R Z6170 u77 77),Z2266,Z2266⟩,⟨Z3424,(R Z6875 u47 47),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z854 65),Z4904,Z7413,(R u65 Z854 65)⟩,⟨(R u96 Z1640 96),(R (R Z5481 u91 91) u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2634,Z6414,Z2634,Z2634⟩,⟨Z3651,(R Z6968 u47 47),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,Z7003,(R u65 Z24 65)⟩,⟨Z914,(R Z4934 u124 124),Z7439,Z914⟩,⟨(R u65 Z1700 65),(R (R Z5535 u103 103) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2674,(R Z6484 u47 47),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z213 65),(R Z4079 u103 103),(R Z7114 u46 46),(R u65 Z213 65)⟩,⟨Z1105,(R Z5078 u106 106),(R Z7557 u46 46),Z1105⟩,⟨(R u117 Z1914 117),(R (R Z5742 u103 103) u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u128 (R u120 Z2893 120) 128),Z6716,(R u128 (R u120 Z2893 120) 128),(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨(R u14 Z459 14),Z4282,Z7227,(R u14 Z459 14)⟩,⟨(R u121 Z1270 121),(R (R Z5221 u91 91) u127 127),(R Z7693 u46 46),(R u121 Z1270 121)⟩,⟨Z2151,Z6006,Z2151,Z2151⟩,⟨Z3068,Z6800,Z3068,Z3068⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),(R (R Z4551 u103 103) u127 127),(R (R Z7339 u46 46) u77 77),(R (R u14 Z678 14) u46 46)⟩,⟨Z1484,(R (R Z5381 u106 106) u127 127),Z1484,Z1484⟩,⟨(R Z2347 u77 77),(R Z6242 u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3498,Z6905,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3787,Z7042,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z968 u91 91),(R Z4958 u91 91),(R Z7457 u46 46),(R Z968 u91 91)⟩,⟨(R Z1764 u106 106),(R Z5565 u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2724 53),Z6538,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z289,Z4126,Z7135,Z289⟩,⟨Z1128,(R Z5105 u106 106),Z7595,Z1128⟩,⟨Z1963,(R Z5774 u106 106),Z1963,Z1963⟩,⟨(R u57 Z2920 57),Z6737,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4330 u91 91) u106 106),Z7255,(R Z540 u91 91)⟩,⟨Z1320,(R (R Z5267 u103 103) u127 127),Z7735,Z1320⟩,⟨Z2221,Z6062,Z2221,Z2221⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z6825 u46 46),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z738,(R Z4638 u124 124),(R (R Z7366 u46 46) u77 77),Z738⟩,⟨(R u96 Z1527 96),(R Z5419 u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6302,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3570,(R Z6924 u77 77),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3858,(R (R Z7065 u47 47) u77 77),(R u4 Z149 4)⟩,⟨(R u68 Z1006 68),(R (R Z5002 u103 103) u106 106),Z7477,(R u68 Z1006 68)⟩,⟨(R Z1816 u103 103),(R Z5663 u106 106),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2744 117),Z6581,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4186 u127 127),(R Z7173 u77 77),(R u4 Z335 4)⟩,⟨Z1167,(R Z5151 u106 106),Z7637,Z1167⟩,⟨Z1990,(R (R Z5820 u112 112) u124 124),Z1990,Z1990⟩,⟨(R u121 Z2940 121),Z6759,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4382 u106 106),(R Z7290 u47 47),(R u68 Z574 68)⟩,⟨Z1344,(R (R Z5297 u112 112) u127 127),(R Z7766 u47 47),Z1344⟩,⟨Z2240,Z6126,Z2240,Z2240⟩,⟨Z3375,Z6851,Z3375,Z3375⟩⟩,⟨⟨(R u14 Z773 14),(R Z4689 u127 127),(R (R Z7393 u46 46) u77 77),(R u14 Z773 14)⟩,⟨(R Z1574 u32 32),(R (R Z5459 u91 91) u103 103),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2599,Z6362,Z2599,Z2599⟩,⟨Z3620,Z6941,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3883,Z7085,(R u68 Z166 68)⟩,⟨(R u117 Z1058 117),(R (R Z5039 u112 112) u124 124),Z7510,(R u117 Z1058 117)⟩,⟨(R u68 Z1854 68),(R (R Z5708 u103 103) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6646,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4242 u124 124),Z7193,(R u68 Z373 68)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5186 u127 127),(R Z7657 u47 47),(R (R Z1208 u32 32) u56 56)⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R Z5867 u124 124) u127 127),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2956 57),Z6779,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4420 u127 127),(R (R Z7316 u46 46) u77 77),(R u14 Z609 14)⟩,⟨(R Z1415 u32 32),Z5332,Z7810,(R Z1415 u32 32)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z6186,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3430,Z6886,Z3430,Z3430⟩⟩,⟨⟨Z873,(R Z4910 u103 103),(R Z7420 u47 47),Z873⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5488 u91 91) u112 112),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2645,(R Z6438 u47 47),Z2645,Z2645⟩,⟨Z3683,Z6975,Z3683,Z3683⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35801 ok35801)
