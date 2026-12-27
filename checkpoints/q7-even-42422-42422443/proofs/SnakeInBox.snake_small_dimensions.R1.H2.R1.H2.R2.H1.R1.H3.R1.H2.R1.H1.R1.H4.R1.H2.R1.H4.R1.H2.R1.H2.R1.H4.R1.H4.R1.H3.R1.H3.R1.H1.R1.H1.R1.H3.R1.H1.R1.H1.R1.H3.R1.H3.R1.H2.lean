import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s21759 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13691297868) (lf 155653) (lf 155653)) (node (lf 7046832169) (lf 123157785346106) (lf 7046832169) (lf 7046832169)) (node (lf 13893165199) (lf 855785094202769428) (lf 13893165199) (lf 13893165199)) (lf 1007707)) (node (node (lf 1812062219) (lf 963872580610506780) (lf 1812062219) (lf 1812062219)) (node (lf 12148170899) (lf 126458199326806) (lf 12148170899) (lf 12148170899)) (node (lf 14430134423) (lf 17181212708) (lf 14430134423) (lf 14430134423)) (lf 3326231)) (node (node (lf 14161207443) (lf 1135020366399242318) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860077) (lf 1022431474689376278) (lf 68723570860077) (lf 68723570860077)) (lf 1876195) (lf 3342681)) (node (node (lf 33537050976269) (lf 1144052852273938476) (lf 33537050976269) (lf 33537050976269)) (node (lf 8412670172896167501956) (lf 15235317828) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 8389501005) (lf 117656804573212))) (node (node (node (lf 1597587) (lf 1144030862511161428) (lf 1597587) (lf 1597587)) (node (lf 3959775267) (lf 9371972922318135263308) (lf 3959775267) (lf 3959775267)) (node (lf 1008921229322190992) (lf 17181098006) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1153060609606910140)) (node (node (lf 80999653353768227677749252) (lf 1008922871206674460) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103916265447573) (lf 126458870415456) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441764553) (lf 7969849220534656024624) (lf 119311441764553) (lf 119311441764553)) (lf 3522861)) (node (node (lf 1237015) (lf 15033679968) (lf 1237015) (lf 1237015)) (node (lf 16912982196) (lf 1022421579755667488) (lf 16912982196) (lf 16912982196)) (lf 13208364209916567371846) (lf 3457381)) (node (node (lf 10671546511) (lf 1026916379263713326) (lf 10671546511) (lf 10671546511)) (node (lf 7047028805) (lf 828743704692031500) (lf 7047028805) (lf 7047028805)) (lf 17114718383) (lf 116558836432901))) (node (node (node (lf 581639) (lf 1035953267681312868) (lf 581639) (lf 581639)) (node (lf 34637770743823) (lf 9298185947122674466894) (lf 34637770743823) (lf 34637770743823)) (node (lf 48933972369477) (lf 118757591285786) (lf 48933972369477) (lf 48933972369477)) (lf 17249059040)) (node (node (lf 7600842271574581174406) (lf 1144039658134208540) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 101716906541208) (lf 1022420478901846028) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101190303) (lf 13289062470) (lf 15101190303) (lf 15101190303)) (lf 3473723)) (node (node (lf 14563877015) (lf 98962086723628) (lf 14563877015) (lf 14563877015)) (node (lf 139650796044462) (lf 124806919143462) (lf 139650796044462) (lf 139650796044462)) (lf 128108541542568) (lf 3252619)) (node (node (lf 11208532131) (lf 113261777895476) (lf 11208532131) (lf 11208532131)) (node (lf 6107553867) (lf 7674692288364302270476) (lf 6107553867) (lf 6107553867)) (lf 2056403) (lf 116557158711340))) (node (node (node (lf 1646727) (lf 139648580960284) (lf 1646727) (lf 1646727)) (node (lf 3288702993) (lf 9371954912317672259668) (lf 3288702993) (lf 3288702993)) (node (lf 1098997070630109332) (lf 7969840204539308245024) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3195149)) (node (node (lf 11879456909) (lf 1144013272002838580) (lf 11879456909) (lf 11879456909)) (node (lf 103916399648923) (lf 1044959917650018318) (lf 103916399648923) (lf 103916399648923)) (node (lf 1585320401054597152) (lf 1153040264614051902) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3440975)) (node (node (lf 102815008776339) (lf 1008922871206674476) (lf 102815008776339) (lf 102815008776339)) (node (lf 13624729795) (lf 124807724597316) (lf 13624729795) (lf 13624729795)) (lf 109412288176133264657432618) (lf 3539325)) (node (node (lf 3154452519) (lf 138550545711156) (lf 3154452519) (lf 3154452519)) (node (lf 1062963875027697860) (lf 5903633724897170210836) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 7852433461) (lf 98964972716084)))) (node (node (node (node (lf 1138821) (lf 1008919575154917454) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 138550948364346) (lf 15637749927) (lf 15637749927)) (node (lf 53331750412365) (lf 7969840197942238478356) (lf 53331750412365) (lf 53331750412365)) (lf 2056379)) (node (node (lf 13624254603) (lf 1144016568389681180) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 15033172058) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 1153025969352065062) (lf 1777753) (lf 1777753)) (lf 3490077)) (node (node (lf 1220629) (lf 1026937273877037140) (lf 1220629) (lf 1220629)) (node (lf 8389107765) (lf 1022405086678351898) (lf 8389107765) (lf 8389107765)) (lf 1876069) (lf 3473755)) (node (node (lf 88521357615247) (lf 9371783754641110941742) (lf 88521357615247) (lf 88521357615247)) (node (lf 98531217821732469624815622) (lf 1044959921408114758) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906676941) (lf 126452897726492))) (node (node (node (lf 106501) (lf 1035945571099918422) (lf 106501) (lf 106501)) (node (lf 11745452171) (lf 954876376740692046) (lf 11745452171) (lf 11745452171)) (node (lf 5839167571) (lf 7969714100451206758426) (lf 5839167571) (lf 5839167571)) (lf 1720444884832075838)) (node (node (lf 918813498284261508) (lf 1035945568885194780) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857885867424759972) (lf 126459138850916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008925627905638552) (lf 127555160834096) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3391797)) (node (node (lf 7895918115861830975622) (lf 15302115428) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523341883) (lf 1022435873407041568) (lf 8523341883) (lf 8523341883)) (lf 9076870068535266394310) (lf 3457383)) (node (node (lf 2214830097) (lf 9371954891426951331886) (lf 2214830097) (lf 2214830097)) (node (lf 13490512069) (lf 6493974566855176880140) (lf 13490512069) (lf 13490512069)) (lf 958515) (lf 123155906601056))) (node (node (node (lf 1630343) (lf 15436144742) (lf 1630343) (lf 1630343)) (node (lf 97318524477583) (lf 963886874530332756) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308436063486623812) (lf 90170691190816) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3260675)) (node (node (lf 5435957263) (lf 17046683676) (lf 5435957263) (lf 5435957263)) (node (lf 12416516248) (lf 15234859020) (lf 12416516248) (lf 12416516248)) (node (lf 17114521759) (lf 14497022040) (lf 17114521759) (lf 17114521759)) (lf 3375425)) (node (node (lf 12416458905) (lf 1144013269854748716) (lf 12416458905) (lf 12416458905)) (node (lf 4228358177) (lf 1044959919260631078) (lf 4228358177) (lf 4228358177)) (lf 909421) (lf 3449251)) (node (node (lf 8338730055520019054755) (lf 8412670159695316156468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758980291) (lf 1153025967607234572) (lf 13758980291) (lf 13758980291)) (lf 1728691) (lf 1105964))) (node (node (node (lf 1646725) (lf 6040158236) (lf 1646725) (lf 1646725)) (node (lf 97318457376912) (lf 126458065109076) (lf 97318457376912) (lf 97318457376912)) (node (lf 1761367) (lf 1153025968949411872) (lf 1761367) (lf 1761367)) (lf 3211535)) (node (node (lf 14027202705) (lf 102265185321018) (lf 14027202705) (lf 14027202705)) (node (lf 9224227824150620029082) (lf 124806918995988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248821457) (lf 17181573200) (lf 17248821457) (lf 17248821457)) (lf 3260753)) (node (node (lf 102265185853578) (lf 14362001452) (lf 102265185853578) (lf 102265185853578)) (node (lf 1613893) (lf 118759604838488) (lf 1613893) (lf 1613893)) (lf 1941675) (lf 3441023)) (node (node (lf 127005338427555) (lf 7896134307331279798330) (lf 127005338427555) (lf 127005338427555)) (node (lf 1062962225558880396) (lf 84672327663636) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16443547861) (lf 12080021511)))) (node (node (node (node (lf 1138823) (lf 1135020364721520718) (lf 1138823) (lf 1138823)) (node (lf 12416589993) (lf 116561923440716) (lf 12416589993) (lf 12416589993)) (node (lf 12396644407632368042000) (lf 118757188632596) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1711436586065756220)) (node (node (lf 11476885643) (lf 1144026463994478620) (lf 11476885643) (lf 11476885643)) (node (lf 11363716799950764785700) (lf 15301640282) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 6510288983) (lf 882806693846089776) (lf 6510288983) (lf 6510288983)) (lf 3277089)) (node (node (lf 83418980840614172431630340) (lf 1144030864188883028) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538661785629) (lf 1022420479841370138) (lf 33538661785629) (lf 33538661785629)) (lf 107598678076771388835266596) (lf 3375457)) (node (node (lf 105014166282383) (lf 113261375242286) (lf 105014166282383) (lf 105014166282383)) (node (lf 8486466154191170060422) (lf 140752723771472) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449927759) (lf 1105948))) (node (node (node (lf 1155205) (lf 123154228576346) (lf 1155205) (lf 1155205)) (node (lf 33538124849165) (lf 9371900865823608832078) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107586579) (lf 846777895350665242) (lf 6107586579) (lf 6107586579)) (lf 141304358887615)) (node (node (lf 9961448974183116652550) (lf 125351037190172) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857885867424645268) (lf 139653412798566) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558312547387064394) (lf 972880885953790012) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3359031)) (node (node (lf 2214797335) (lf 16912728188) (lf 2214797335) (lf 2214797335)) (node (lf 8523341883) (lf 1022408385884373028) (lf 8523341883) (lf 8523341883)) (lf 1908841) (lf 3285391)) (node (node (lf 88521290481808) (lf 139649654702126) (lf 88521290481808) (lf 88521290481808)) (node (lf 14027399365) (lf 1153009474932572172) (lf 14027399365) (lf 14027399365)) (lf 2023669) (lf 1294469))) (node (node (node (lf 204817) (lf 17046741118) (lf 204817) (lf 204817)) (node (lf 8781505959783715651750) (lf 9371909876321398472788) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530389) (lf 96767761055776) (lf 119311307530389) (lf 119311307530389)) (lf 3547567)) (node (node (lf 3288604689) (lf 1294380) (lf 3288604689) (lf 3288604689)) (node (lf 32439015923739) (lf 1022405085873045518) (lf 32439015923739) (lf 32439015923739)) (node (lf 139653010866334) (lf 1153025970828460092) (lf 139653010866334) (lf 139653010866334)) (lf 3547567)) (node (node (lf 32437539397651) (lf 13690830892) (lf 32437539397651) (lf 32437539397651)) (node (lf 175926021685280) (lf 1022431476434206768) (lf 175926021685280) (lf 175926021685280)) (lf 909411) (lf 3187075)) (node (node (lf 55528894341157) (lf 117659824472116) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 17181016076) (lf 44535388872717) (lf 44535388872717)) (lf 958565) (lf 837765197128482862))) (node (node (node (lf 1384601) (lf 138546786959388) (lf 1384601) (lf 1384601)) (node (lf 1466419) (lf 14362034262) (lf 1466419) (lf 1466419)) (node (lf 1540279456911474710) (lf 118757993938976) (lf 1540279456911474710) (lf 1540279456911474710)) (lf 3178773)) (node (node (lf 1812127763) (lf 1144016570537721914) (lf 1812127763) (lf 1812127763)) (node (lf 1548349) (lf 15234924564) (lf 1548349) (lf 1548349)) (lf 123709622460577) (lf 3424597)) (node (node (lf 18143888236557) (lf 139646433181740) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289283) (lf 127558584041576) (lf 117111747289283) (lf 117111747289283)) (lf 1859787) (lf 125353386082309)) (node (node (lf 1035923583082487942) (lf 8265096210403906191418) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12322920481182758551622) (lf 87970862596116) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 17114783959) (lf 1008908580038639674)))) (node (node (node (node (lf 1204363) (lf 14227767301) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 123158993305676) (lf 3154485291) (lf 3154485291)) (node (lf 123709085556881) (lf 846777895082229782) (lf 123709085556881) (lf 123709085556881)) (lf 141304224653501)) (node (node (lf 42334217674763) (lf 1026933971449659420) (lf 42334217674763) (lf 42334217674763)) (node (lf 101716973740181) (lf 17046683738) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288969) (lf 7010609521500759752752) (lf 6510288969) (lf 6510288969)) (lf 3211559)) (node (node (lf 810731505810817156) (lf 123155906297946) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139100906021045) (lf 1022407286104293408) (lf 139100906021045) (lf 139100906021045)) (lf 8707908163813707907236) (lf 3514795)) (node (node (lf 10671579287) (lf 116559910174766) (lf 10671579287) (lf 10671579287)) (node (lf 4899528773) (lf 15571116136) (lf 4899528773) (lf 4899528773)) (lf 7449731119) (lf 102265185673274))) (node (node (node (lf 1105927) (lf 1026943869269082208) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 1026933971449757774) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 7969840201240773361690) (lf 14430134467) (lf 14430134467)) (lf 141304359002337)) (node (node (lf 113811198828687) (lf 1135030259721961500) (lf 113811198828687) (lf 113811198828687)) (node (lf 170428463464486) (lf 1022401787203895308) (lf 170428463464486) (lf 170428463464486)) (node (lf 15101255887) (lf 12752191550) (lf 15101255887) (lf 15101255887)) (lf 3522871)) (node (node (lf 5972959257) (lf 11677319212) (lf 5972959257) (lf 5972959257)) (node (lf 140200551866543) (lf 1022435873675477028) (lf 140200551866543) (lf 140200551866543)) (lf 7047258185) (lf 3424627)) (node (node (lf 1008894837821472912) (lf 9297996781644673400884) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15638077641) (lf 96766418878476) (lf 15638077641) (lf 15638077641)) (lf 2023651) (lf 138549069406332))) (node (node (node (lf 79791760605869320014184452) (lf 123155906297884) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959233624260750) (lf 1144030862041104468) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771093) (lf 972878685319921696) (lf 134704738771093) (lf 134704738771093)) (lf 3227913)) (node (node (lf 10805715087) (lf 1144009973467955246) (lf 10805715087) (lf 10805715087)) (node (lf 94905178115550791936065562) (lf 1022425976594284558) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332287299617) (lf 127555966140476) (lf 53332287299617) (lf 53332287299617)) (lf 3342663)) (node (node (lf 50031738707987) (lf 13825065004) (lf 50031738707987) (lf 50031738707987)) (node (lf 4765294659) (lf 140749300326448) (lf 4765294659) (lf 4765294659)) (lf 811083) (lf 3416479)) (node (node (lf 8412526037914533249156) (lf 123157382692916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912724082829) (lf 12349194254) (lf 114912724082829) (lf 114912724082829)) (lf 8389566549) (lf 11678031918))) (node (node (node (lf 1138699) (lf 12080021532) (lf 1138699) (lf 1138699)) (node (lf 483379) (lf 8486529212276024311894) (lf 483379) (lf 483379)) (node (lf 16577667287) (lf 6936768495413189017636) (lf 16577667287) (lf 16577667287)) (lf 3211543)) (node (node (lf 12013707411) (lf 1144026466142371916) (lf 12013707411) (lf 12013707411)) (node (lf 8389107771) (lf 1022408384944848918) (lf 8389107771) (lf 8389107771)) (lf 827491) (lf 3490135)) (node (node (lf 33537051025421) (lf 15301640236) (lf 33537051025421) (lf 33537051025421)) (node (lf 7822338331541218279556) (lf 1022435875286089788) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1941613) (lf 2953019399)) (node (node (lf 3288670247) (lf 9298122885732774887482) (lf 3288670247) (lf 3288670247)) (node (lf 114912858267791) (lf 7010501419716539875348) (lf 114912858267791) (lf 114912858267791)) (lf 25233883224) (lf 1135009369605242938))))) (node (node (node (node (node (lf 155659) (lf 963883578881130574) (lf 155659) (lf 155659)) (node (lf 11342766245) (lf 9371954898024021098554) (lf 11342766245) (lf 11342766245)) (node (lf 16040714383) (lf 882806691967041556) (lf 16040714383) (lf 16040714383)) (lf 1007675)) (node (node (lf 9597722763) (lf 102260621656092) (lf 9597722763) (lf 9597722763)) (node (lf 12550824099) (lf 138552827412566) (lf 12550824099) (lf 12550824099)) (node (lf 16577650887) (lf 846777896155971622) (lf 16577650887) (lf 16577650887)) (lf 3244315)) (node (node (lf 12013756563) (lf 1144027565653999694) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860061) (lf 1022435872735952918) (lf 68723570860061) (lf 68723570860061)) (lf 1892579) (lf 3359067)) (node (node (lf 10478020867438799962132) (lf 8264952088618760306734) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1630279) (lf 1022431477910601798) (lf 1630279) (lf 1630279)) (lf 8389500973) (lf 8926216220))) (node (node (node (lf 1597603) (lf 117656670388310) (lf 1597603) (lf 1597603)) (node (lf 3959775243) (lf 126457528238156) (lf 3959775243) (lf 3959775243)) (node (lf 1008921229322158224) (lf 6493974574551758274586) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1139548161054703804)) (node (node (lf 81000833945388945089052676) (lf 14227767324) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716973625493) (lf 138553498501216) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441764505) (lf 108863462883376) (lf 119311441764505) (lf 119311441764505)) (lf 3457327)) (node (node (lf 10256777027746147745798) (lf 1135030262003892320) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1564735) (lf 1022424878290599968) (lf 1564735) (lf 1564735)) (lf 13208364209366475784230) (lf 3506533)) (node (node (lf 7010483411371519295630) (lf 11677679662) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 5973352521) (lf 81373255860236) (lf 5973352521) (lf 5973352521)) (lf 16040714415) (lf 117658348462166))) (node (node (node (lf 1171591) (lf 15301910628) (lf 1171591) (lf 1171591)) (node (lf 91277957943850287122169894) (lf 126457662455886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933972369429) (lf 17181130778) (lf 48933972369429) (lf 48933972369429)) (lf 17249042656)) (node (node (lf 1187857) (lf 15435874332) (lf 1187857) (lf 1187857)) (node (lf 12416614568) (lf 1022425976460066828) (lf 12416614568) (lf 12416614568)) (node (lf 17114603679) (lf 140750777417798) (lf 17114603679) (lf 17114603679)) (lf 3506491)) (node (node (lf 10805780629) (lf 1008905279020367916) (lf 10805780629) (lf 10805780629)) (node (lf 139650796044446) (lf 1022425978204897318) (lf 139650796044446) (lf 139650796044446)) (lf 1049465172316979368) (lf 3375481)) (node (node (lf 11476967587) (lf 9371873829932193398836) (lf 11476967587) (lf 11476967587)) (node (lf 6107521091) (lf 7969840193544191967244) (lf 6107521091) (lf 6107521091)) (lf 2056371) (lf 123154228576300))) (node (node (node (lf 1187973) (lf 98959536521244) (lf 1187973) (lf 1187973)) (node (lf 11215841098488869093392) (lf 125358553464916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9002984002601856041108) (lf 103364830920736) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244301)) (node (node (lf 14026940557) (lf 927843788423544890) (lf 14026940557) (lf 14026940557)) (node (lf 103916399583387) (lf 1022401787740766228) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101272273) (lf 17181425726) (lf 15101272273) (lf 15101272273)) (lf 3457359)) (node (node (lf 102815008776331) (lf 1026937269984591916) (lf 102815008776331) (lf 102815008776331)) (node (lf 14161600707) (lf 124808529903696) (lf 14161600707) (lf 14161600707)) (lf 1958125) (lf 3359103)) (node (node (lf 6912598055) (lf 139650057355316) (lf 6912598055) (lf 6912598055)) (node (lf 936861435992506508) (lf 7969669061156398088212) (lf 936861435992506508) (lf 936861435992506508)) (lf 16980549861) (lf 1026919680013271092)))) (node (node (node (node (lf 1204357) (lf 1026933973664432206) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 139650460008506) (lf 11879653541) (lf 11879653541)) (node (lf 101553310987325458780586000) (lf 103364025614356) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2072701)) (node (node (lf 10403045515) (lf 1026932871938015260) (lf 10403045515) (lf 10403045515)) (node (lf 33538661834773) (lf 1135030259721961562) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332287348821) (lf 17181229094) (lf 53332287348821) (lf 53332287348821)) (lf 3178785)) (node (node (lf 46732801122323) (lf 1035944473131794516) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009373) (lf 1022407285701640218) (lf 4094009373) (lf 4094009373)) (lf 57731139018789) (lf 3490139)) (node (node (lf 105014166282395) (lf 8265060175009817395246) (lf 105014166282395) (lf 105014166282395)) (node (lf 127008023109831) (lf 1022435876628267088) (lf 127008023109831) (lf 127008023109831)) (lf 16980484301) (lf 229381))) (node (node (node (lf 172037) (lf 14362386518) (lf 172037) (lf 172037)) (node (lf 12550758563) (lf 8265096221399022469198) (lf 12550758563) (lf 12550758563)) (node (lf 6107603027) (lf 87971265249306) (lf 6107603027) (lf 6107603027)) (lf 210015244730430)) (node (node (lf 112159649513604) (lf 14362001436) (lf 112159649513604) (lf 112159649513604)) (node (lf 9002857885867424759956) (lf 139653278580836) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 977398781112287384) (lf 17181311024) (lf 977398781112287384) (lf 977398781112287384)) (lf 3424565)) (node (node (lf 963853893275631750) (lf 1135032461027147876) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 516143) (lf 15235022880) (lf 516143) (lf 516143)) (lf 9076870068535266394278) (lf 3342697)) (node (node (lf 6509830173) (lf 125356003328046) (lf 6509830173) (lf 6509830173)) (node (lf 14027399367) (lf 828750301761896460) (lf 14027399367) (lf 14027399367)) (lf 811059) (lf 125354929856612))) (node (node (node (lf 139271) (lf 1135033558861054054) (lf 139271) (lf 139271)) (node (lf 105015240155279) (lf 8412679184486756958292) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544308436063486623764) (lf 828759099197227040) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3416479)) (node (node (lf 2214731789) (lf 1144052852273938460) (lf 2214731789) (lf 2214731789)) (node (lf 101716906541208) (lf 1044959917515800588) (lf 101716906541208) (lf 101716906541208)) (node (lf 17114456223) (lf 140751985377368) (lf 17114456223) (lf 17114456223)) (lf 3408193)) (node (node (lf 14563942553) (lf 12482723884) (lf 14563942553) (lf 14563942553)) (node (lf 4228259873) (lf 1022424879364341808) (lf 4228259873) (lf 4228259873)) (lf 893027) (lf 3473785)) (node (node (lf 1351717) (lf 116560312827956) (lf 1351717) (lf 1351717)) (node (lf 13758980235) (lf 114358605185036) (lf 13758980235) (lf 13758980235)) (lf 9224480056518695862450) (lf 138547391594540))) (node (node (node (lf 1253521) (lf 123151745122332) (lf 1253521) (lf 1253521)) (node (lf 11879694480) (lf 138552693194836) (lf 11879694480) (lf 11879694480)) (node (lf 48934106587159) (lf 107762877497376) (lf 48934106587159) (lf 48934106587159)) (lf 3244303)) (node (node (lf 1204243) (lf 1008908581716361274) (lf 1204243) (lf 1204243)) (node (lf 9224227824150619963546) (lf 1022425976996937748) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101206689) (lf 17181638744) (lf 15101206689) (lf 15101206689)) (lf 3342673)) (node (node (lf 102264984453258) (lf 1144031961552699436) (lf 102264984453258) (lf 102264984453258)) (node (lf 55530505150531) (lf 1507427) (lf 55530505150531) (lf 55530505150531)) (lf 1958115) (lf 3473791)) (node (node (lf 783718705347707014) (lf 113262180548666) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1062963875027648652) (lf 6493974571253223391252) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 16443547829) (lf 1135006071070359604)))) (node (node (node (node (lf 1204359) (lf 1008922873689800788) (lf 1204359) (lf 1204359)) (node (lf 15637815465) (lf 8486466156383682871372) (lf 15637815465) (lf 15637815465)) (node (lf 123709085573325) (lf 17181081620) (lf 123709085573325) (lf 123709085573325)) (lf 1711436586065690684)) (node (node (lf 13624369291) (lf 954876376337989660) (lf 13624369291) (lf 13624369291)) (node (lf 11363716799950764785684) (lf 1135032458745249882) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 6510288981) (lf 972878686393663536) (lf 6510288981) (lf 6510288981)) (lf 3326241)) (node (node (lf 117108257235091) (lf 117658348109910) (lf 117108257235091) (lf 117108257235091)) (node (lf 68723570810925) (lf 1022435873004388378) (lf 68723570810925) (lf 68723570810925)) (lf 130307497435301) (lf 3408225)) (node (node (lf 10805829775) (lf 9298086850338686091310) (lf 10805829775) (lf 10805829775)) (node (lf 8486466157489772093574) (lf 15235481688) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 7449927727) (lf 138547391594524))) (node (node (node (lf 1220741) (lf 1089626) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651620) (lf 963883575995449422) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430150867) (lf 12349292570) (lf 14430150867) (lf 14430150867)) (lf 17249067199)) (node (node (lf 9961593089371192508422) (lf 737308) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 4228276263) (lf 139654889193596) (lf 4228276263) (lf 4228276263)) (node (lf 1558312547387064346) (lf 12617973820) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3408183)) (node (node (lf 5972893719) (lf 17046945918) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705583) (lf 124806919127076) (lf 69823216705583) (lf 69823216705583)) (lf 7047274597) (lf 3482023)) (node (node (lf 1008894837821472912) (lf 9372080992216517935150) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14564270277) (lf 828752500785184780) (lf 14564270277) (lf 14564270277)) (lf 2007267) (lf 1294343))) (node (node (node (lf 335889) (lf 17046683655) (lf 335889) (lf 335889)) (node (lf 8781442908838841073806) (lf 1008922871206723668) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 117112149942421) (lf 846777895753318432) (lf 117112149942421) (lf 117112149942421)) (lf 3383707)) (node (node (lf 5436088337) (lf 139648580960300) (lf 5436088337) (lf 5436088337)) (node (lf 94905178124558541550665770) (lf 1022407284896333838) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139653010800798) (lf 107764756545596) (lf 139653010800798) (lf 139653010800798)) (lf 3195205)) (node (node (lf 50029725442067) (lf 963883575726948396) (lf 50029725442067) (lf 50029725442067)) (node (lf 1441185969645944864) (lf 1022435874480783408) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 1007727) (lf 3219847)) (node (node (lf 125906229436579) (lf 9298122882434240004148) (lf 125906229436579) (lf 125906229436579)) (node (lf 12249124497688531386436) (lf 1153012773601722382) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 958549) (lf 954858784151683077))) (node (node (node (lf 1646745) (lf 139646432804892) (lf 1646745) (lf 1646745)) (node (lf 434227) (lf 1144031961552732246) (lf 434227) (lf 434227)) (node (lf 1540278906820018198) (lf 127554087092256) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3195157)) (node (node (lf 5570224147) (lf 112160789971020) (lf 5570224147) (lf 5570224147)) (node (lf 4094124085) (lf 1022401787874983958) (lf 4094124085) (lf 4094124085)) (lf 141302345441441) (lf 3473749)) (node (node (lf 33537319477275) (lf 15033172012) (lf 33537319477275) (lf 33537319477275)) (node (lf 125907840311491) (lf 17181376611) (lf 125907840311491) (lf 125907840311491)) (lf 1859755) (lf 126452897726469)) (node (node (lf 1035923583015338118) (lf 8412670162993851039802) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12322920481182758551566) (lf 1153009475469443092) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 16577781975) (lf 1026922978548154426)))) (node (node (node (node (lf 1335435) (lf 14228168788) (lf 1335435) (lf 1335435)) (node (lf 3020251171) (lf 9298167931624653324364) (lf 3020251171) (lf 3020251171)) (node (lf 1008921229322191048) (lf 12349259798) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1153060609606975724)) (node (node (lf 42333143965709) (lf 1035941170838618140) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915996995733) (lf 1144052852273938522) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510288921) (lf 7969840213335401267248) (lf 6510288921) (lf 6510288921)) (lf 3375405)) (node (node (lf 954846693886673028) (lf 1294426) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685099188) (lf 1022408385615937568) (lf 12685099188) (lf 12685099188)) (lf 9003056068993060733092) (lf 3375461)) (node (node (lf 105014032031887) (lf 8265105211006091182126) (lf 105014032031887) (lf 105014032031887)) (node (lf 5436416071) (lf 2097251) (lf 5436416071) (lf 5436416071)) (lf 17114718439) (lf 102265185689658))) (node (node (node (lf 122887) (lf 15033475168) (lf 122887) (lf 122887)) (node (lf 34637904994343) (lf 13825163342) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134419) (lf 103364428267546) (lf 14430134419) (lf 14430134419)) (lf 17249059068)) (node (node (lf 6420178585566483398790) (lf 1144037459110920220) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 170428463464470) (lf 1022407284762116108) (lf 170428463464470) (lf 170428463464470)) (node (lf 17114603735) (lf 140750240546878) (lf 17114603735) (lf 17114603735)) (lf 3359035)) (node (node (lf 10268893333) (lf 837768490630152236) (lf 10268893333) (lf 10268893333)) (node (lf 140200551866527) (lf 15235055652) (lf 140200551866527) (lf 140200551866527)) (lf 7047258153) (lf 3473779)) (node (node (lf 123156108083344) (lf 112162266251316) (lf 123156108083344) (lf 123156108083344)) (node (lf 15638143177) (lf 882806691430170636) (lf 15638143177) (lf 15638143177)) (lf 2023635) (lf 139648581017726))) (node (node (node (lf 1187975) (lf 125354929586204) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 8412724220483030745172) (lf 1450033) (lf 1450033)) (node (lf 134704470204565) (lf 12349341728) (lf 134704470204565) (lf 134704470204565)) (lf 3260681)) (node (node (lf 11879456911) (lf 918833290633904180) (lf 11879456911) (lf 11879456911)) (node (lf 94905178124557991190806554) (lf 1022431474152505358) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 193520556769360) (lf 17181409340) (lf 193520556769360) (lf 193520556769360)) (lf 3440973)) (node (node (lf 50031738707979) (lf 1135020364117164076) (lf 50031738707979) (lf 50031738707979)) (node (lf 13356277955) (lf 103366441852988) (lf 13356277955) (lf 13356277955)) (lf 811051) (lf 3441021)) (node (node (lf 1026919682161262724) (lf 9371954894725486215220) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912724033677) (lf 140749837549582) (lf 114912724033677) (lf 114912724033677)) (lf 8389566517) (lf 11678048302))) (node (node (node (lf 1006739467) (lf 1144013269854748700) (lf 1006739467) (lf 1006739467)) (node (lf 417827) (lf 125358687682646) (lf 417827) (lf 417827)) (node (lf 14564384919) (lf 846777896021753892) (lf 14564384919) (lf 14564384919)) (lf 3227927)) (node (node (lf 14161191059) (lf 954876381304094798) (lf 14161191059) (lf 14161191059)) (node (lf 33539064504365) (lf 1022413882503069718) (lf 33539064504365) (lf 33539064504365)) (lf 843875) (lf 3178841)) (node (node (lf 18143888187405) (lf 15435874348) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412634141899923931268) (lf 12617277500) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8389501029) (lf 98964972404764)) (node (node (lf 7046766631) (lf 9371909862027747311674) (lf 7046766631) (lf 7046766631)) (node (lf 16040730831) (lf 828759098391920660) (lf 16040730831) (lf 16040730831)) (lf 25233784920) (lf 1144016568860000314))))) (node (node (node (node (node (lf 286739) (lf 963883579015348302) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 125356808634426) (lf 11879653543) (lf 11879653543)) (node (lf 8781587041621250719886) (lf 12349243412) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2072827)) (node (node (lf 10403029131) (lf 12482723868) (lf 10403029131) (lf 10403029131)) (node (lf 12550824083) (lf 139652339056726) (lf 12550824083) (lf 12550824083)) (node (lf 16577650839) (lf 12349390886) (lf 16577650839) (lf 16577650839)) (lf 3277083)) (node (node (lf 14161240211) (lf 963886879093735508) (lf 14161240211) (lf 14161240211)) (node (lf 4094074925) (lf 15234940950) (lf 4094074925) (lf 4094074925)) (lf 1859779) (lf 3391835)) (node (node (lf 10478020867438799962124) (lf 98967723868206) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 56630687948871) (lf 1022435875957178438) (lf 56630687948871) (lf 56630687948871)) (lf 7315497005) (lf 125353251864604))) (node (node (node (lf 7158066364012550996100) (lf 1008923973201428566) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 139651667968076) (lf 11745452195) (lf 11745452195)) (node (lf 1008921229187940496) (lf 828750302701420570) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2089087)) (node (node (lf 81000834017453136398098436) (lf 1144030862041055260) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103915996881045) (lf 139653010145376) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622493337) (lf 114361021104176) (lf 123709622493337) (lf 123709622493337)) (lf 3309873)) (node (node (lf 118208171548823) (lf 1144037461258649696) (lf 118208171548823) (lf 118208171548823)) (node (lf 516155) (lf 1022425977802244128) (lf 516155) (lf 516155)) (lf 131407277777095) (lf 3539301)) (node (node (lf 1318945) (lf 123156980039726) (lf 1318945) (lf 1318945)) (node (lf 7047094345) (lf 1153002877862707212) (lf 7047094345) (lf 7047094345)) (lf 958563) (lf 10604290138))) (node (node (node (lf 1237127) (lf 1135032459349426276) (lf 1237127) (lf 1237127)) (node (lf 91277957943850287122169870) (lf 138552290541646) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 46734814781461) (lf 828752502127362080) (lf 46734814781461) (lf 46734814781461)) (lf 3195139)) (node (node (lf 1140973581) (lf 1144040757645852700) (lf 1140973581) (lf 1140973581)) (node (lf 12416614552) (lf 1022431474018287628) (lf 12416614552) (lf 12416614552)) (node (lf 17114521807) (lf 13960151120) (lf 17114521807) (lf 17114521807)) (lf 3522875)) (node (node (lf 12416393365) (lf 12080021548) (lf 12416393365) (lf 12416393365)) (node (lf 139650795946142) (lf 1022435873809694758) (lf 139650795946142) (lf 139650795946142)) (lf 128108541313192) (lf 3408249)) (node (node (lf 12013838499) (lf 7896161325630509187124) (lf 12013838499) (lf 12013838499)) (node (lf 6107521035) (lf 103363488743436) (lf 6107521035) (lf 6107521035)) (lf 1859795) (lf 125353251864620))) (node (node (node (lf 1253509) (lf 102258474057756) (lf 1253509) (lf 1253509)) (node (lf 97318457376912) (lf 9298185950421209350228) (lf 97318457376912) (lf 97318457376912)) (node (lf 1098995421161226388) (lf 1153024869437767712) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260685)) (node (node (lf 11879587985) (lf 954865386187817018) (lf 11879587985) (lf 11879587985)) (node (lf 105015911211163) (lf 1022405086275698708) (lf 105015911211163) (lf 105015911211163)) (node (lf 17248821465) (lf 17181474884) (lf 17248821465) (lf 17248821465)) (lf 3178833)) (node (node (lf 86871821664394) (lf 14227767340) (lf 86871821664394) (lf 86871821664394)) (node (lf 14161633475) (lf 118759604641880) (lf 14161633475) (lf 14161633475)) (lf 1941731) (lf 3383707)) (node (node (lf 88859811084653856798556166) (lf 9372080995515052818484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707800064226900869260) (lf 5903651739295679725588) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16980549845) (lf 12080021509)))) (node (node (node (node (lf 1335429) (lf 13825515598) (lf 1335429) (lf 1335429)) (node (lf 12416524453) (lf 9372080998813587701818) (lf 12416524453) (lf 12416524453)) (node (lf 12396576851988690042896) (lf 104463537258516) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1711436586065756268)) (node (node (lf 11476787339) (lf 1035940071326973980) (lf 11476787339) (lf 11476787339)) (node (lf 29140480991253) (lf 1144037459110920282) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401685) (lf 846777896827060272) (lf 5973401685) (lf 5973401685)) (lf 3211553)) (node (node (lf 46732801187861) (lf 14228373588) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107757) (lf 1022413882771505178) (lf 8389107757) (lf 8389107757)) (lf 107598678076773038304280644) (lf 3539291)) (node (node (lf 10805829787) (lf 112161863598126) (lf 10805829787) (lf 10805829787)) (node (lf 7896134315035445444742) (lf 15235416144) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1957999) (lf 1089564))) (node (node (node (lf 303109) (lf 14362402902) (lf 303109) (lf 303109)) (node (lf 12550758539) (lf 8412670173988967317582) (lf 12550758539) (lf 12550758539)) (node (lf 5704933443) (lf 1153009475872096282) (lf 5704933443) (lf 5704933443)) (lf 17249067255)) (node (node (lf 112159850864772) (lf 1144031961552699420) (lf 112159850864772) (lf 112159850864772)) (node (lf 9002839869819446395028) (lf 9372081021903331885156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008925627905540248) (lf 855787295641944124) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3473717)) (node (node (lf 963857191810515078) (lf 1144039660281905252) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1040447) (lf 1044959918857977888) (lf 1040447) (lf 1040447)) (lf 8781695141208057757862) (lf 3359083)) (node (node (lf 6509830161) (lf 126455514972206) (lf 6509830161) (lf 6509830161)) (node (lf 14564270279) (lf 6936696424625011425292) (lf 14564270279) (lf 14564270279)) (lf 679987) (lf 126454441484390))) (node (node (node (lf 139269) (lf 16912523388) (lf 139269) (lf 139269)) (node (lf 131403519221903) (lf 8486466160781729382484) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308434414017740820) (lf 6936768493214165762080) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3449251)) (node (node (lf 3288473613) (lf 98966650126380) (lf 3288473613) (lf 3288473613)) (node (lf 1531963) (lf 1022398488803180558) (lf 1531963) (lf 1531963)) (node (lf 139653010866382) (lf 2097336) (lf 139653010866382) (lf 139653010866382)) (lf 3440961)) (node (node (lf 14564139161) (lf 1135009369000722476) (lf 14564139161) (lf 14564139161)) (node (lf 4094042145) (lf 1022425978875985968) (lf 4094042145) (lf 4094042145)) (lf 893003) (lf 3506553)) (node (node (lf 29140078370853) (lf 9371900851529957670964) (lf 29140078370853) (lf 29140078370853)) (node (lf 927853687049044106) (lf 118756651761676) (lf 927853687049044106) (lf 927853687049044106)) (lf 2007157) (lf 139646903238700))) (node (node (node (lf 1384593) (lf 126450682658844) (lf 1384593) (lf 1384593)) (node (lf 97318457376912) (lf 139652204838996) (lf 97318457376912) (lf 97318457376912)) (node (lf 48934106488855) (lf 108862389141536) (lf 48934106488855) (lf 48934106488855)) (lf 3260687)) (node (node (lf 1543675923) (lf 12483543098) (lf 1543675923) (lf 1543675923)) (node (lf 9224218816401005428890) (lf 1022431474555158548) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 17248821409) (lf 3375445)) (node (node (lf 837756402512576650) (lf 123151745499180) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 55531042086981) (lf 1859768) (lf 55531042086981) (lf 55531042086981)) (lf 1958091) (lf 3506559)) (node (node (lf 8486285992611741450374) (lf 7896161328929044070458) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 828750302298767380) (lf 1695823) (lf 1695823)) (lf 16443416757) (lf 954865384510095418)))) (node (node (node (node (lf 1335431) (lf 1008922873824018516) (lf 1335431) (lf 1335431)) (node (lf 15637881001) (lf 117661435084876) (lf 15637881001) (lf 15637881001)) (node (lf 114912858316945) (lf 7969714098252183502870) (lf 114912858316945) (lf 114912858316945)) (lf 14020088513050675347516)) (node (node (lf 7453250302387237781643) (lf 963883575726948380) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025196665124454420) (lf 15435874394) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5973385289) (lf 12349472816) (lf 5973385289) (lf 5973385289)) (lf 3391779)) (node (node (lf 117110136283283) (lf 14362591318) (lf 117110136283283) (lf 117110136283283)) (node (lf 68723570810909) (lf 15234973722) (lf 68723570810909) (lf 68723570810909)) (lf 9003074085041039229124) (lf 3440993)) (node (node (lf 12819112095) (lf 8265096203806836424750) (lf 12819112095) (lf 12819112095)) (node (lf 8486466157489704943750) (lf 1044959922616074328) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8523735119) (lf 139646903238684))) (node (node (node (lf 1351813) (lf 1106010) (lf 1351813) (lf 1351813)) (node (lf 90673421238059478307651596) (lf 117661569302606) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14295916739) (lf 140749837647898) (lf 14295916739) (lf 14295916739)) (lf 17114783935)) (node (node (lf 96216999387275) (lf 139646433181724) (lf 96216999387275) (lf 96216999387275)) (node (lf 4228276247) (lf 1022395190134030348) (lf 4228276247) (lf 4228276247)) (node (lf 1558312547386998810) (lf 140750106329148) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3424567)) (node (node (lf 2214797333) (lf 1144052854421438588) (lf 2214797333) (lf 2214797333)) (node (lf 8523341871) (lf 1022425978070679588) (lf 8523341871) (lf 8523341871)) (lf 57731273498665) (lf 3359091)) (node (node (lf 123156108132504) (lf 7527109350565335220276) (lf 123156108132504) (lf 123156108132504)) (node (lf 15638012101) (lf 828759097855049740) (lf 15638012101) (lf 15638012101)) (lf 2007251) (lf 1294471))) (node (node (node (lf 598033) (lf 17046757502) (lf 598033) (lf 598033)) (node (lf 8781505959783715651726) (lf 1026937269984641108) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134704738771141) (lf 855785095008075808) (lf 134704738771141) (lf 134704738771141)) (lf 3178761)) (node (node (lf 5436219409) (lf 1008901984646594606) (lf 5436219409) (lf 5436219409)) (node (lf 94905178124558541550665754) (lf 1022413881966198798) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139652339712158) (lf 114361826410556) (lf 139652339712158) (lf 139652339712158)) (lf 3162439)) (node (node (lf 50029725442059) (lf 113255738097708) (lf 50029725442059) (lf 50029725442059)) (node (lf 175926021586976) (lf 15235153968) (lf 175926021586976) (lf 175926021586976)) (lf 909387) (lf 3375485)) (node (node (lf 810740302977712260) (lf 9371909858729212428340) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12249124497688531386380) (lf 96766553096206) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 958517) (lf 954858787440328750))) (node (node (node (lf 1646761) (lf 11677319196) (lf 1646761) (lf 1646761)) (node (lf 3959857203) (lf 123159664394326) (lf 3959857203) (lf 3959857203)) (node (lf 14564384979) (lf 17181179936) (lf 14564384979) (lf 14564384979)) (lf 3277077)) (node (node (lf 10134659219) (lf 1008918477321011276) (lf 10134659219) (lf 10134659219)) (node (lf 4094124077) (lf 1022405086409916438) (lf 4094124077) (lf 4094124077)) (lf 141302345375905) (lf 3490133)) (node (node (lf 15944730714125) (lf 1135030259721961516) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747322053) (lf 17181728952) (lf 117111747322053) (lf 117111747322053)) (lf 1663147) (lf 10604290076)) (node (node (lf 1384489) (lf 116560715481146) (lf 1384489) (lf 1384489)) (node (lf 12322920480632667160590) (lf 828752501322055700) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 206715971502168) (lf 12483338298)))) (node (node (node (node (lf 1597579) (lf 14227767303) (lf 1597579) (lf 1597579)) (node (lf 3959791659) (lf 9371954907919625748556) (lf 3959791659) (lf 3959791659)) (node (lf 8265082710607389065360) (lf 140749837615126) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 9445872513900345131196)) (node (node (lf 42334217707533) (lf 13825064988) (lf 42334217707533) (lf 42334217707533)) (node (lf 99517816152213) (lf 125359358771296) (lf 99517816152213) (lf 99517816152213)) (node (lf 103971162662587912732344344) (lf 103365904662576) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3440941)) (node (node (lf 954862087049461892) (lf 138549069316186) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 138551150198964) (lf 1022413883174158368) (lf 138551150198964) (lf 138551150198964)) (lf 9003074083391570215076) (lf 3391845)) (node (node (lf 10671579279) (lf 117659421818926) (lf 10671579279) (lf 10671579279)) (node (lf 5973286983) (lf 2097379) (lf 5973286983) (lf 5973286983)) (lf 16040911055) (lf 113260301951054))) (node (node (node (lf 188423) (lf 1135030260326170720) (lf 188423) (lf 188423)) (node (lf 26941189316623) (lf 123159127523406) (lf 26941189316623) (lf 26941189316623)) (node (lf 963886882651390098) (lf 1153024869035114522) (lf 963886882651390098) (lf 963886882651390098)) (lf 141304291885280)) (node (node (lf 7600770206283894702214) (lf 15301640220) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 170428463366166) (lf 1022408384273760268) (lf 170428463366166) (lf 170428463366166)) (node (lf 15101255839) (lf 13154844740) (lf 15101255839) (lf 15101255839)) (lf 3391803)) (node (node (lf 10805780631) (lf 918833285130780716) (lf 10805780631) (lf 10805780631)) (node (lf 140200551768223) (lf 1044959919126413348) (lf 140200551768223) (lf 140200551768223)) (lf 13282128667113555558440) (lf 3506547)) (node (node (lf 2617548835) (lf 9371864822732938641460) (lf 2617548835) (lf 2617548835)) (node (lf 5302231115) (lf 12349177868) (lf 5302231115) (lf 5302231115)) (lf 2023603) (lf 139648581034110))) (node (node (node (lf 1253511) (lf 1294364) (lf 1253511) (lf 1253511)) (node (lf 3288719405) (lf 8486511196778003169364) (lf 3288719405) (lf 3288719405)) (node (lf 1098997070630109380) (lf 140749837697056) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3293449)) (node (node (lf 14026940559) (lf 1008905283181477940) (lf 14026940559) (lf 14026940559)) (node (lf 105016045559963) (lf 1022435872199081998) (lf 105016045559963) (lf 105016045559963)) (node (lf 193520556769312) (lf 114361960628286) (lf 193520556769312) (lf 193520556769312)) (lf 3457357)) (node (node (lf 10404224881745549475850) (lf 1144027563506122796) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 13624713411) (lf 103366442049596) (lf 13624713411) (lf 13624713411)) (lf 1007659) (lf 3473789)) (node (node (lf 1026919682362613892) (lf 125356405981236) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 130306155323533) (lf 1153025967741452302) (lf 130306155323533) (lf 130306155323533)) (lf 7852564565) (lf 1144009971790233646))) (node (node (node (lf 1812045835) (lf 927843783054671900) (lf 1812045835) (lf 1812045835)) (node (lf 12550840499) (lf 9298185951520720978006) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 12349374500) (lf 119311441649815) (lf 119311441649815)) (lf 3277079)) (node (node (lf 10403111059) (lf 113260301598798) (lf 10403111059) (lf 10403111059)) (node (lf 33539064504349) (lf 124806919012374) (lf 33539064504349) (lf 33539064504349)) (lf 811075) (lf 3227993)) (node (node (lf 33537319477269) (lf 16912449580) (lf 33537319477269) (lf 33537319477269)) (node (lf 8412670170696942895236) (lf 15235252284) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7315693645) (lf 98965106622492)) (node (node (lf 3288670245) (lf 1026922976333479994) (lf 3288670245) (lf 3288670245)) (node (lf 14027448463) (lf 96766955749396) (lf 14027448463) (lf 14027448463)) (lf 1024123) (lf 927853682350473292))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 113258623877198) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 126456320278586) (lf 12416524455) (lf 12416524455)) (node (lf 1712209) (lf 140749837598740) (lf 1712209) (lf 1712209)) (lf 2089211)) (node (node (lf 11476770955) (lf 1135009369000722460) (lf 11476770955) (lf 11476770955)) (node (lf 837768498751226002) (lf 9372081014206750490710) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9076770979996205891734) (lf 140749837746214) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3375389)) (node (node (lf 7748434236364146507923) (lf 1008922875367522388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074909) (lf 1044959918186889238) (lf 4094074909) (lf 4094074909)) (lf 1859747) (lf 3440987)) (node (node (lf 10478020865789331144716) (lf 102266258800686) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 98530627489893313900199942) (lf 15235334214) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16980484325) (lf 125353386082332))) (node (node (node (lf 1089541) (lf 1026938371710943318) (lf 1089541) (lf 1089541)) (node (lf 12550791339) (lf 7896161339924160348238) (lf 12550791339) (lf 12550791339)) (node (lf 1728595) (lf 6936696432321592819738) (lf 1728595) (lf 1728595)) (lf 210015244730478)) (node (node (lf 79174300680324) (lf 117653784674332) (lf 79174300680324) (lf 79174300680324)) (node (lf 6936804533563976614036) (lf 9372081019704308629600) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1008925627905638600) (lf 118759067680816) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3375413)) (node (node (lf 711652314142883974) (lf 1035953269224816740) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228341807) (lf 1022431475360464928) (lf 4228341807) (lf 4228341807)) (lf 135805324288167) (lf 3359079)) (node (node (lf 2214830105) (lf 9298167915131978907694) (lf 2214830105) (lf 2214830105)) (node (lf 7047159881) (lf 84671790792716) (lf 7047159881) (lf 7047159881)) (lf 958547) (lf 10604306522))) (node (node (node (lf 1368199) (lf 15436128358) (lf 1368199) (lf 1368199)) (node (lf 97318524510351) (lf 139651802185806) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933972254741) (lf 6936714450018637217824) (lf 48933972254741) (lf 48933972254741)) (lf 3227907)) (node (node (lf 2214731791) (lf 16912449564) (lf 2214731791) (lf 2214731791)) (node (lf 101716906541208) (lf 1022435872064864268) (lf 101716906541208) (lf 101716906541208)) (node (lf 14430101663) (lf 140751448506448) (lf 14430101663) (lf 14430101663)) (lf 3350935)) (node (node (lf 14563877013) (lf 1135006070465789996) (lf 14563877013) (lf 14563877013)) (node (lf 4228358193) (lf 15235072038) (lf 4228358193) (lf 4228358193)) (lf 128108407095464) (lf 3424633)) (node (node (lf 11476983971) (lf 954862083089530932) (lf 11476983971) (lf 11476983971)) (node (lf 13893214411) (lf 104463000387596) (lf 13893214411) (lf 13893214411)) (lf 1859763) (lf 1089580))) (node (node (node (lf 1384581) (lf 112155286667292) (lf 1384581) (lf 1384581)) (node (lf 11879694504) (lf 9371972926716181774420) (lf 11879694504) (lf 11879694504)) (node (lf 1098997070629994644) (lf 104464342564896) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3162383)) (node (node (lf 14027071633) (lf 963872585442574394) (lf 14027071633) (lf 14027071633)) (node (lf 9224227824150620029098) (lf 1022413882368851988) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272225) (lf 17181491270) (lf 15101272225) (lf 15101272225)) (lf 3244369)) (node (node (lf 102265185853586) (lf 117653784674348) (lf 102265185853586) (lf 102265185853586)) (node (lf 8338874188302428700867) (lf 124809066774616) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1941707) (lf 3408255)) (node (node (lf 127005338443943) (lf 112162668904506) (lf 127005338443943) (lf 127005338443943)) (node (lf 1062963875027697804) (lf 828747003763834900) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16980549813) (lf 12080685108)))) (node (node (node (node (lf 1597573) (lf 13825531982) (lf 1597573) (lf 1597573)) (node (lf 15637749925) (lf 8265096220299510841420) (lf 15637749925) (lf 15637749925)) (node (lf 12396644407632502259728) (lf 114359142055956) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 14020088513050675347516)) (node (node (lf 13624270987) (lf 13690830876) (lf 13624270987) (lf 13624270987)) (node (lf 33538661720085) (lf 1035953265466703962) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287348809) (lf 855785096081817648) (lf 53332287348809) (lf 53332287348809)) (lf 3244321)) (node (node (lf 83418980732527781374738436) (lf 1135023664934125652) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8389107741) (lf 124806919045146) (lf 8389107741) (lf 8389107741)) (lf 107598678076773038304280612) (lf 3318163)) (node (node (lf 10805829783) (lf 7896134300734210031662) (lf 10805829783) (lf 10805829783)) (node (lf 8486430125394151096454) (lf 1044959922079203408) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8523735143) (lf 229383))) (node (node (node (lf 565253) (lf 1135024762768031830) (lf 565253) (lf 565253)) (node (lf 26941055082509) (lf 116562057658446) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 96767358402586) (lf 6107619411) (lf 6107619411)) (lf 17249067247)) (node (node (lf 1171471) (lf 123151745499164) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 138553901154406) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008925627771322520) (lf 882808893406216252) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3522869)) (node (node (lf 1677910037) (lf 15436333158) (lf 1677910037) (lf 1677910037)) (node (lf 8523341871) (lf 140752723378208) (lf 8523341871) (lf 8523341871)) (lf 9076870067985174806694) (lf 3457387)) (node (node (lf 10625756950164750401552) (lf 138550143057966) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15638012103) (lf 87970325725196) (lf 15638012103) (lf 15638012103)) (lf 13651140117477859147826) (lf 1294341))) (node (node (node (lf 335877) (lf 17046683653) (lf 335877) (lf 335877)) (node (lf 7010555477762724118670) (lf 117661971955796) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311307530437) (lf 7969786161343779700768) (lf 119311307530437) (lf 119311307530437)) (lf 3514795)) (node (node (lf 5435957261) (lf 10603937836) (lf 5435957261) (lf 5435957261)) (node (lf 34638576115739) (lf 1022399588314824718) (lf 34638576115739) (lf 34638576115739)) (node (lf 123159665295518) (lf 140753059119208) (lf 123159665295518) (lf 123159665295518)) (lf 3522881)) (node (node (lf 1269787) (lf 1008918473160097836) (lf 1269787) (lf 1269787)) (node (lf 175926021685296) (lf 936845486160740400) (lf 175926021685296) (lf 175926021685296)) (lf 892971) (lf 3539321)) (node (node (lf 55528894308389) (lf 963869282344288308) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679437) (lf 127552744914956) (lf 1679437) (lf 1679437)) (lf 1024117) (lf 810743599364210734))) (node (node (node (lf 1646737) (lf 360476) (lf 1646737) (lf 1646737)) (node (lf 11879645328) (lf 1008923970718351446) (lf 11879645328) (lf 11879645328)) (node (lf 1540279456911474758) (lf 114359947362336) (lf 1540279456911474758) (lf 1540279456911474758)) (lf 3326223)) (node (node (lf 1812111379) (lf 1135009371282964538) (lf 1812111379) (lf 1812111379)) (node (lf 9224227823600260169882) (lf 1022435872601735188) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 141302345441489) (lf 3391829)) (node (node (lf 18143888236565) (lf 737324) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926090784102505085681668) (lf 1507451) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1958059) (lf 3539327)) (node (node (lf 1035920284480454790) (lf 954865381624414266) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535523106831) (lf 7969714097152671875092) (lf 44535523106831) (lf 44535523106831)) (lf 17114783975) (lf 963872583764852794)))) (node (node (node (node (lf 1597575) (lf 1026937272199315540) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 13690945612) (lf 1400875) (lf 1400875)) (node (lf 123709085556937) (lf 87970996813846) (lf 123709085556937) (lf 123709085556937)) (lf 141304224719037)) (node (node (lf 1155085) (lf 113255738097692) (lf 1155085) (lf 1155085)) (node (lf 11363716799950764670996) (lf 16912449626) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 5973385241) (lf 140749837828144) (lf 5973385241) (lf 5973385241)) (lf 3162407)) (node (node (lf 117110136316053) (lf 1135024764445753430) (lf 117110136316053) (lf 117110136316053)) (node (lf 68723570745373) (lf 1044959918455324698) (lf 68723570745373) (lf 68723570745373)) (lf 9003074085041039229092) (lf 3490145)) (node (node (lf 105014032031895) (lf 8412670156396781273134) (lf 105014032031895) (lf 105014032031895)) (node (lf 1646665) (lf 140751984681048) (lf 1646665) (lf 1646665)) (lf 8523735087) (lf 98966650789940))) (node (node (node (lf 1613957) (lf 138547391594586) (lf 1613957) (lf 1613957)) (node (lf 90673421238057828838834188) (lf 9371909873022863589454) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14295916691) (lf 7674692296060883664922) (lf 14295916691) (lf 14295916691)) (lf 9445881521099734106302)) (node (node (lf 96217938911371) (lf 15033171996) (lf 96217938911371) (lf 96217938911371)) (node (lf 4228177943) (lf 1022399588180606988) (lf 4228177943) (lf 4228177943)) (node (lf 12765696388194831515674) (lf 972881985465417790) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3473719)) (node (node (lf 5972893717) (lf 1008901980485435436) (lf 5972893717) (lf 5972893717)) (node (lf 105015911243935) (lf 1022431475628900388) (lf 105015911243935) (lf 105015911243935)) (lf 7047274537) (lf 3391859)) (node (node (lf 123156108132496) (lf 102266661453876) (lf 123156108132496) (lf 123156108132496)) (node (lf 14564335817) (lf 6936768482219049484300) (lf 14564335817) (lf 14564335817)) (lf 2007219) (lf 138549069389948))) (node (node (node (lf 598041) (lf 102265185058844) (lf 598041) (lf 598041)) (node (lf 8781505959783715618958) (lf 14227816532) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311307415701) (lf 882806692772347936) (lf 119311307415701) (lf 119311307415701)) (lf 3211529)) (node (node (lf 9731956877) (lf 11678236718) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558541550600218) (lf 124806918946830) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 118759872987196) (lf 1843297) (lf 1843297)) (lf 3211591)) (node (node (lf 50031738724379) (lf 1008919572671741996) (lf 50031738724379) (lf 50031738724379)) (node (lf 175925887369248) (lf 1044959919931719728) (lf 175925887369248) (lf 175925887369248)) (lf 909355) (lf 3391869)) (node (node (lf 1026913085091496068) (lf 12080332852) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12249124496039062568972) (lf 936849887092932622) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 8389566565) (lf 954858784151683079))) (node (node (node (lf 7379454317793767374980) (lf 1008905279020367900) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3557187619) (lf 9371954913417183887446) (lf 3557187619) (lf 3557187619)) (node (lf 14564384967) (lf 828759099465662500) (lf 14564384967) (lf 14564384967)) (lf 3162391)) (node (node (lf 10403094675) (lf 13691502668) (lf 10403094675) (lf 10403094675)) (node (lf 4094124061) (lf 1022407285433204758) (lf 4094124061) (lf 4094124061)) (lf 1153045214162190496) (lf 3424599)) (node (node (lf 33537051025429) (lf 1144037459110920236) (lf 33537051025429) (lf 33537051025429)) (node (lf 125908377247941) (lf 17181376635) (lf 125908377247941) (lf 125908377247941)) (lf 9224444023323630321834) (lf 8925839388)) (node (node (lf 2751782949) (lf 117660227125306) (lf 2751782949) (lf 2751782949)) (node (lf 14027448519) (lf 6936714443421567451156) (lf 14027448519) (lf 14027448519)) (lf 25233883240) (lf 12483354682)))) (node (node (node (node (lf 1335443) (lf 1135023663256404052) (lf 1335443) (lf 1335443)) (node (lf 3959808043) (lf 125358016593996) (lf 3959808043) (lf 3959808043)) (node (lf 941365585509941392) (lf 1153025968278323222) (lf 941365585509941392) (lf 941365585509941392)) (lf 1153060609606975676)) (node (node (lf 42334217805837) (lf 963886874261880860) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447589) (lf 9371972933313251541088) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622509781) (lf 1153024870511509552) (lf 123709622509781) (lf 123709622509781)) (lf 3457325)) (node (node (lf 954862087250813060) (lf 139648580960346) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16912982202) (lf 124806919094304) (lf 16912982202) (lf 16912982202)) (lf 57731273252903) (lf 3424613)) (node (node (lf 12819095707) (lf 9371909855430677545006) (lf 12819095707) (lf 12819095707)) (node (lf 7047028807) (lf 140753059471464) (lf 7047028807) (lf 7047028807)) (lf 16040911023) (lf 113260301967438))) (node (node (node (lf 319495) (lf 1144037459580928096) (lf 319495) (lf 319495)) (node (lf 34637904994319) (lf 125358150811726) (lf 34637904994319) (lf 34637904994319)) (node (lf 1744981) (lf 114359544709146) (lf 1744981) (lf 1744981)) (lf 141304291885280)) (node (node (lf 7600842263877932630150) (lf 1135032458745249820) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1396149972701069334) (lf 1022413881831981068) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 17114603727) (lf 140750643200068) (lf 17114603727) (lf 17114603727)) (lf 3440955)) (node (node (lf 12416393367) (lf 963869282075574316) (lf 12416393367) (lf 12416393367)) (node (lf 105015844126878) (lf 1022413883576811558) (lf 105015844126878) (lf 105015844126878)) (lf 128108541542600) (lf 3539315)) (node (node (lf 87650737709102135901454371) (lf 927840485325258804) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 6107537483) (lf 140749837533196) (lf 6107537483) (lf 6107537483)) (lf 2056419) (lf 102263507337260))) (node (node (node (lf 1384583) (lf 138549069316124) (lf 1384583) (lf 1384583)) (node (lf 3288703017) (lf 9298167936022699835476) (lf 3288703017) (lf 3288703017)) (node (lf 972894631594852500) (lf 7010609512704666730528) (lf 972894631594852500) (lf 972894631594852500)) (lf 3326217)) (node (node (lf 10805715085) (lf 12080889908) (lf 10805715085) (lf 10805715085)) (node (lf 103916399648939) (lf 15234875406) (lf 103916399648939) (lf 103916399648939)) (node (lf 193520556703776) (lf 118760007204926) (lf 193520556703776) (lf 193520556703776)) (lf 3490125)) (node (node (lf 10404368996933625331722) (lf 116554273030188) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 14161584323) (lf 124807321944126) (lf 14161584323) (lf 14161584323)) (lf 614443) (lf 3506557)) (node (node (lf 1368103) (lf 126455917625396) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 17181032462) (lf 130305886822541) (lf 130305886822541)) (lf 7852564533) (lf 954862085975212084))) (node (node (node (lf 2885787659) (lf 954865381221548060) (lf 2885787659) (lf 2885787659)) (node (lf 12148170915) (lf 9371972927815693402198) (lf 12148170915) (lf 12148170915)) (node (lf 14430134471) (lf 140749837729828) (lf 14430134471) (lf 14430134471)) (lf 3293463)) (node (node (lf 12013723795) (lf 13825720398) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860085) (lf 1022425977131155478) (lf 68723570860085) (lf 68723570860085)) (lf 811043) (lf 3277145)) (node (node (lf 33537319477261) (lf 17046683692) (lf 33537319477261) (lf 33537319477261)) (node (lf 8412670172895966150788) (lf 15235268670) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7315693613) (lf 102263507337244)) (node (node (lf 7046766629) (lf 12482986042) (lf 7046766629) (lf 7046766629)) (node (lf 13893197967) (lf 846777894948012052) (lf 13893197967) (lf 13893197967)) (lf 1040507) (lf 1008918475643289676))))))
set_option maxRecDepth 524288 in
private def p21759 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1626e8c6fb0cef1d4433b4dcf8e521c2239bc7590e6e16ba6e0c1af1b8219ea339c7530ce537366df86568cc303b409140a1814219826e5c2bb0ed21ad63a486b49b930c1c4a3c30b128d371e2ef87398e921ce42d746a98eb21aa26e2c68b1b871d443334dc18e821a3a6dfc7530cc136f601e86790245196e02c865b0dfd36ee02c84111b7336e432c46fd8dfa36e63a086e69b6f182418f4db5808609626d9ccf3069d05a60a6807682cf05a400c816688cf33dc2ec854d0c19117e22f85b508cd0d8e1b1835b08b936c603984229b5f160c18686129b5b0a1414183c89adf181c2d08d6e8d8b1b14368870c9b57181c2f7859b0c6d18ae30183310c55290e52187029a8318146a04da981ca06e2382c7050c6d1bde3a486f69b4f1b443624da58d6e1ca63998728848b097412247638ec635526d1c71309b9368654087549b3f096c1284d438c060c946a14d9d89ae190a6cdc0e9084a01d41374d99831a06d26cbc7590e25148e27d85229b2b163c3134d8181b602f238bc7171b01364e1e383e09b2310bc2584d178c12187c31085b71a2d363e3488d8d8cb601626a2c20f0a891cbe32986268e0b16f417345618e5e1582325c64b0ead194e30087630ece194c32587550e0a35142a686129aaf18041df85811aad362e11385769b130a0c14283c90aed361e1bb83e09b0b16dc2e484609b071d943814d818c0212d46bfc5550c4d35f603780730365344e3048d129af71d5c3ac86ca8e2f17f43b187670ca6192c3aa87051af5193e32787169af712d4259854d0b4e18326bcc0fd025935de2f284608953122c23844a7894e01cc254426b886a10dc012426784d601b413346298b2e17fc19a86289aeb351c6b9c5ff0b1e18a26b8c5030b3a0e2c2f9852e9adf0ce431b4d6d8412080c28b41ed8a06141c0f6472d8ca61cb42b0470b8c9e1c2a6b5c5811ad317fc6b1860d1acf1d546b2c6530ec62fda6b1c3c10b2a17fc2d38627084212c26b0c7590e090f261e583c90049357e313842188421c126aec02102c90d960498365020a00926adc5050a0e009236ec7330db935662c586209aaf1d9c32587050ec6194c3aa860d0b4e12c26aac5ff0c51354e2c485769aa314042f185870a2d353e3aa8d4d8ca61d8c3134d4b8172089c19b82549a93089c12a4d479a761d8a291c3850a45351630084b10b4e18426a1c27905a534fe2b585631a7d189e2ff86269a83179430d4d3f8bc6145a69ec7031a771d943aa46a38e661a8a69cc6a30e661daa69bc1eb0b3e07ba32dc7310cb50ac61ad838e854f0a9c2db82b081f703940dd40f98ce602863a9868c80a703ec07c85ca809f014c027807d014111e613e82e688eb11d423c85ca9a6b07040eb4d3380920d841e3838c9a631674697c3c70aed34b607b8118890703dc0a2811888ff120c23f85ca9a5705240d84d298a06181c2f785ca9a4f037c0d84d2587721512053c031014d347e0238d1e9a43080c6904d23829206e2690c047038207ba68fc1ef001a01da36ac7510da9105e20b80768c2b194c3aa86149a3b074418881849a3718142c385e30c39346668c86150eaa194c35d873505a6156c2d74d198a96153c2d782d30c9b1ce43a486be830b0db42ee809f09f2144438f864d0d3a1b6c0c2855f07ad33be214848b08dd04260848a94979306ac26e4a818eca1aea521c7650e21108632587668837106c03784208e3710241de83d48b1b102426f4237813e2f22084c8c3125e2ac42c686530d9204240a78157140e182438d81ab1a360bbc11389ad065e08da38dc323066e26b411bc97b0307097467741099562230c2c686530d9204240c18a06830b161411b418383560bdc194835082132ac4461858d0ca61d540848a81155d042655888c30b1a194c38d87110dda1b243438d19035613742448d1b14860bc418c8183030a25ec4ef8109021a027c5348a2308ce0da41bb8aa91a0b13e42ef857f1a09290e30485ff14860c8c68587670c961c1425a83bf1446162c3114d1b84fa277c183832d06a134662e685e70bca277c5348493085604342254d178ad20b9a2c6c7630e0617fc3158627064615542c684b502ae281a68ac27d055d145628085149a270ba417585b70ad2188a5fbc5ff0b2a189a367c10d17ed194632886ce9a2333b43884a818bfe2a044bd4d0f8a020ddc28e4d0d8bb6160c189860e9a1717fc3154d0185aa16a46804d098ece1af63ac86bc846f027c11b4d0784ea0b4a682c1d10a21340e20484da9a030b5c2a7860e99ff0ed42a24cfd8bfe1c0c38286530c961d543b3860d0a92189a2c6c6090bfe189c2c685550b2e12d44d6814f044e0bba521c60914860b9a162c4930bf10b0e1628071058533ee2488cf98baa17e267bc601085612c267ac25d0b2e0cbc1a7862919e71b24676c7650ec5290e30482e9029e25ec3008ced155e160c54087550ca61c0c25a8a4309652a062c18613062e230a521c3c114861554300842f0b4e2a0430687550ca61d8c31384c5156133b630482e9029e15a43008ced096610ac5348cf18bca188a676c97b044e26b438186530d92097467688c319df06ac185835299db0cac4d6458d85062124315862706460cd42c68595125e26b452182270172096412a820503dd06de185809f030906d60da806b036d1506035807104dd14fe29f80750a81) (q (ReplayFast.packedGroup 6 0x168411387049cdf09741a74e6d88661182735c149059139a618786129ccf09f41554e6585ba059a731c06b095d39867008d3d0e81397e2a6860c9cbb0c643114e5b85ea087416b4e598b4615da72bc70f0d7d39562458d0b1a221372729c27d0b951d5e2ec848b0c221d5c26e4e51844e0d126dccdb90819393e3b3864b0c1939362bd85d70c19392e115822d04d5392604380a688cf10ac2334e4786be0de2722c5cf19f935fe2c1830d0c1d33f667e84b10a9a15546a7860c88cf17642338cfd09621d9c6bf4e4389221372720cced1afe12c271fc531070614a271ec70b096538ee661846d183938e66a3860e9c6f167c2944e35838a0752719c35b07191bce1b6844907a61b7437942298e721c1c25842098b3617bc29785290412151a05ac229016a0952718c37b08b938be6b084b09c5b0c543074e2b8b0e178c30d46e98dd21d0a714c22704b102ee04580ba9c4f192c3a24e25829a12ba711c5d10a6617da6d1c48b08ce368a710c5f91c3f1c3c3834e1d88ce1d142fc4e1b84aa095c11281ee9c33051408c4e17844e0b9a70ac50106ee118c709c05302313846299850d8afa1432707c36d19c9119e6b0864b08cd383633b86489c170ddc219849f0bd21172704c4131c0f0f1c6c3c5891b0d381604580bc9c07112437a87229c0316043064dff8b1217a41bb85149bfb161c6a04dfb8b9e37e62c08d011a7a18326edc58b0c3936be2c5861a9b23124c26d4d0781ce06ca680c42f19ef0efc2584cf5878212c23b2c5d3092617d23b1c3bf096914361b6850c8eb312442fa475384261512370c6e10dee11ba060c0db01811d4610c85608e930d6c1c84747891a17d23a0c3bf19ed029601480a48e7f17f468c408d80860232233c5fd08cd1cf62fe8d008e7717fc67a47058c0e1c120c2c58503091cd63048dda8e67180c6834661807a1982398c5ff0ec51cae3008d908e4f17f46d7471d81c209ba16bc60305ad143627c850c8a4313ec290436f805e0dba051c0290145048e01e8122822300ac08840b1807602c20f2c03f03c9043e015810e871301041c4438780820e1a0dfc759037d1bbe3ac86ee8e331d6438e465d8eca1972374c7650e4d1ac63b286b0800f1cc400346658e621992336c7310cd91b4639886e88c8f1d04323467b8e8219ea35cc6d10d711abe36886ae8d431b4435046f98e321be237ac7190de91b7e38c86de8d131c6434445618e661582387c7490e8d1aae3a486aa8de31d2437846c78d8e1caa380c6c70e011bae36386ea8db31b1c36c46a58e1e1a92322c7530c891b4e3a986d28d2f1d4434b45af8e7e16ba34ac73d0b5d197e39d85ae8cbb1cd42d741bf8d2a06fa02cc65f00b1195e32e80588cab195c02c46498caa0162003c649000d191e32380068c8b191400342d38c060b4a16dc60305b50b5630182d485b3180c16c460d8bfa1832309c5fd0c2512d630084b48963180425844b38c0212ca25bc601096d143e27c850e8a2313e42884d1d8b0a34726c0c0431b0134de0238d369bef03840534cf18c0a33c26b6c5011ad90ac602482b09a97168c6a54d79808a35e26acc6051ab111e630484789a6b080c69a44838066120a696c0331a59343604280a683d7011c0f541ef808e07ba0f9c04703e50e460248390872b01241ca438f80920e3a1c6c04907190e4e02483928c6f181c31b41f1808e07c20ebc03503ad0bbe30482ee8c3f181430f40ab806202aa0e4c50703910d9e2828366823b00cc08e411b8066046a08cc033023102fe02180be8a5f140c2974129808a04a2095c045025504b6022812c8183010c06040bb808602ea05ec043017902a601880a8815b00c40564127808a049a08fc033023d145e28085168a37140428d452d8a0614b2295c5030a5514a6281852883ab00d40ea41dd806a07720ecc03503b1076e01a81da86f700dc1bd4379806e0de21bfc03706fd0df601b837c870300dc1c042e78c120b9a174c60905d10bae30482ea85db18241764bdd8bfa343228cc5010a311476280851c8c47181431146218c0a188230ec6050c39186e302861a83db17f45ee408f808e07b2046c0bb011a023c2bb4df5935e09744be40958b96041c04a4df38ae608b411585cb087310e421d8024812b15cc2b880951ab5311e63c834b188d08ce2bf81d104652f7630085ff153508f65ee823d191137c6603816f186930362198462978f2f1c606817b18cd37be0a581ba9bdb05bc0bd8ba69bd7063427b4de98022004c0b24923924606ac42f46158bfa18526cbc3331bcd1d5e6cb87569bcf165c371c5fd0dc5308e2eb857b0c1f17f4307469f8e661a7a5f5c3c119ed2c260ba8b089753308c5f58175175133ce67983509bcb087c6a146118bfa1842683c21f1a0d34ee5f9817517611d8e21784b28dc7183c69d87628d771ccc37146158c2a1aea6f1c7610ca20d3a6bac5fd1aea183a34ec1d10d39378613a82909bbf0a1c2e5471f843a0bd46a1469d8bbe13e42bf825d04320c1428782330e3e1d2434e472184ba1c826eec2730571193632685ae83ef07dc5a44dcd9b9a01626edc24704960bba052c0591b9a02926eccc7f0a1632fa6ebca810d911c8610c82428e071c0c3b2871109b5199e3998720816700ec3a886670165375601d80b28cb31d0432c80588d271bac0d786c70d25374e2078db99b72) (ReplayFast.packedGroup 6 0x2b040bf817315713fc62368b069fdf022c6ad4fb79f763eda7f6c32511e13d360638ada967b0edc7a64b318a0227720fbcb3103ee2cf2588cd8d0cea043a560cb1102e22b027f5c0731e813fa60c982589fcf037c0dd4f0d85863c341644b3183fe07ec5984fe59dfa35ca562c0cb01a62b12446c88d0a66222a7ddc01100b602a25abcfd7162d2d261518fba967f0844164447788ee2d5c0fc8b4888ef08040fd8b3e875b0eb423b4fe380e63f8a577c131026a2c0c09d8aee9fc701d41654fe18286047a6e8c1231ba212727d6c0f7023904ee09d8fac814302840d74fbb8a02141c7dd4aa1954214cc54e4fdf95021a9a7eec01901512c8e2858b229fb704c40914fd9808200f457f4a4d8a02140c526853314950fde2dc85c50a06141424383f7071d3f5e2808503118614cc45e4fd5835621727e9c5010a0614fa7e8c3bb0a863f3e10a8b6c9f9b18cc3204fcb971a13645c94fc987fa02f23bec42f096511de281850508ee0e423bdc77b0efa01da7e3c3b106f53ee60198fb89f8b06ac5954fc3828a047a7e0c7670d7a0b525b0cac902f62bc2599cb330a162d827dfcb2b159205ec0b88af11f3a2c527dec6970c913eee10681d89ea704d40fd8f529f7303dc7dbc0851ab53ed603681ba9f670f0425a4fb18bc6188a6ebcdd706a5196e32d849c9f5f158c2b482549f5b03d408c4fab86b60df27d4c20703dd3e9e07a813b02553e960e081d49f4717946d74f1d885e3c727d0c28304560b9a7cfc51d041e14527cec1471a593e6e0728dee9f3310bc25b4f97865a342c74087689f2b0b9c17886109a9b35343a14f93841a07727c8c19f09a53e3e28185f31d693a9e18c8ea69d6b10cc75a4f8d8e8617e27c5c4b71f131c2c3b68bf69c7338e43134f8783a23dca7c2c42f1efd3e0e24885f899fb10bc67e4f819a7a12da7bfc60d1a7a33d27bec4910c1a34c671385f49a1f140c69846e98bd2343a290c5f50dd214827bdc6a90e893de66aa855705a53dde355870f0e720a4c22185f885a3156c16887369eeb3bf46aa4f739e4209cc73a4f718dbe1c8a7b7c2730cb93db667a8f6b8e161d7c3094f69864a1c7c6eb834e9ecf08741694f658c7235027b1c27d1a2a0aa40a2811a9ec310cc25647198e321d127afc14b1a0d3d762ed82ff0c1d3d6e1bb84649d37182474d4f578bb21832084c10915413b9e0298f5682030e441c68d331dcd03fe08080ff0b95159e04180d7014d0fae076811087c70fac2b383e28d27034c349840a9eb30a0c11582ec9eaf050c08d4f558a3e0792697c37d06f216246974f53819600a401e80ed0caa19cc36c4f518ad215d41f34f4f803e006c0b546d982f6043a352c0ef02de043a340c6d90d01195e32b82638d4a098a7a6c0e908493d2e07184229e9301d403884ac9d9b01c47664f47829206ea7a2c5b10b7611827a1c14b1e7a3d0603781ba9e7f158c2b683e69e7b052c2564f3b95023ce636483509e6f05341644f3580ea01b421140b3810202ca799c0df1bdd0f761cf865887b30f641ee857688ab113c22a85ca8207040c2e54f3181da043a797c20303d53cb607b811a9e5702140544f2981220592793c07b1baa028c6df86688d0701ac256415f81e2057c091867b0d0502f604180d701793c962d58d099aaa34241694f23841a075a790c27305213c7e38785f69e3b12442374f1b8bda09ac2314f198a92355278bc65d0e853c560a282a105953c4e0408dd49e2301ac0534f0f87462e3a786c145055d3c2e5c28b450a3e2e52784c07300ea0b22780c06d1e013c1e036806b05953c16217842914b13c0e6288ca709b232924e6c5d30baa2732780c06b05911d261d487489dff35cc7118efd8e1e1da277dc2f3060a0c1c4324e5184fa0bb472882e89df30c5c77bc5830c253bd60a3811e9de7351c3094ef1850a0bb2777cd470c213bb6245810d0852112a775c0df01593ba633986789dcf16742bb4ee581160592771c0d701593b862f3831904fa187476fc56905d93b761398edb821a0a4a76cc40914293b5e19c82271ade16f41774ed58b9e1842769c2e905d616f42b786369da3122c26e45118afa1442332c6650ce93b3e17b830b12953b36035826c9d97089c17743d7877e0f5a764c59713491a1e6c18686887b041421e801d02c91c1619c87049d8f1c5426e4ec58922124c5274ec39be60b9a760c273060a3a8a75fc5810c253af607e81289d7709cc15d4eb98eda342a75bc9eb0812279a616c1b502ce30b275ac5ed0b953ace035811a871716742f9838b0a513ac608688c88a1f07442ef850e9d5f09cc39c4ead85fe1cca755c5971aa93aa62ec86109d4f179c30e4ea58a9e183a751c1d105213a1e2c08e869d4315ec2c189789d3f10ac259451186da144274ec9bb0812270274dc27d1be611e274cc64b0c1d3a5e18483509d2b0b842e54e919d2231a2749c30f18c93a4616e8c2c9d1f18346a38d0a9d1b37cc1764e2d8bb638b2745c13b024d3a260f182429d0f160c4a84da59b4a0ae227dc4fb0e713a1613e82e88ea316643a84e83862a176c3084e818e1e17e2096c12d1af203fc1744e7f8cba1d5273ec07500e212ba254c429095139ee2e78e009cf310bc2158a4e9cef09e416a49e19cee278417e8a089cef0c5418189b69ceb1abc2d74e73878e133a738c5b10b6e18dc2b782e68e0b))) (q (ReplayFast.packedGroup 6 0x278c4648aab10aa214408681d1052e1ab4357869f0e9e08cc71189b11562089c81e85030b3e3622810c7450d520a4a7f6c2c319290d261a48fb10c75357600e8d5c9e7f0cdc81a4f2390f60c144394f05860a21ea1a4c349063218ea67fc06f192701cc0d84c4f891a17e228bc5310396145a5b7cc5117fa05bc61749819866316c0b78c048d9f324c4bf434986920c821bcc337058632e21a4c5870bc61824161834886bb3014619817517790d26280843f189e047477a811f003e014c6648071207e12340ea8517150a17cc67f409381260d7431c834886bb0c8c0498fa106ba10fc1bc8aad130226cc113903505d627940ed81d1060a232c7d686ce93670cac4d9437992660c8c5b78e17087e3c8c13882c3087e27341bc4d6d93c625fc4648aab1a3a28921bcc4e5097a0de263cc30518f112ae03a84aa96df10fc1918f230586236427684e5097a2dba049c0931c8e35b26cfc1df1b3d3ac60718d0c9c8f130c4984d819a6a094412c820b208135b6049863a9a7f1504697c0e50361324e12e89b096df099c542848d0ea52d965b78b6b0cb90de65b28a8481270c6430c863906ba13b427284e90126089c46c84bd06f1024e1918c9305de0c641618d2f1a7e024c0b280f7189d024e049808507cd34fe21f8c5b069632542a0811f16d2406c1c04d2f86460bbc18c82c3087e34ba649c3191a7d2da66648c05088e32f25b2c43f1e0a12342fc8b6916ca3c5a3a9cc93069631621bcc2c3209e0de21aed04d1f620d7431c83190ea610fc1618d3f207a34be0b08d2e9a7f0b0c21f82851a5f0474627c9e31192043460247538c720cac4d845279d62278a1bcc32b133d0d767d8863911b2089c18c85870bc614041918609087e135481f8c4f06f216f4177852706ba168c2cf8753049e159c0458e0502ca0374010904486bb15dc128825901260d746978d808a4f35b46d985270a2d0de618c83230c72236421f83788ea7178c2c38c4f0ea6408469f43798bc6161c11384d5189e18e427284e906f113561418fed05dd0de611385870bc61404304903f006e0de417785cb1bd2040c1b28e4702ca15dc0428f3e86f3161c2f1903f0a02172414283790b46167c26a82b1090e049c03881d50a8a34fa1bcc037044e18242bb835d06f236b4824c0471b69236619588d88a2b3e7c2a28514989f40fc03a83b5189d411679f8378989f075428b4349a08a18ec19184ed09ca12fc25d8349044e412417543499bea099c48b848d19360d24627504f891a3322826d0451261412e1f183e7006e0f22824c5d3029e240448b891d078212342178e21096d411e300842b0e6d4116261863aa0870b24156504181b609ba81fc51d1f3e075281ec227066e0bba81dc627085e38bc3b350399fda1ada81bc08501551ade13e86b69e47179c7d0827d05d21ade35b80f71a2a3c8c15546b784fa3d8c0eb8071041a046c15542438126059209fc2b904861a8c35b4129827e04a281ac22708f13f7e2bf825d046a05c41a94f598b9e1b2c364864b19da3c6430742a7806a019c019806505920a9a786cf0d0551105e20c84169bc33fb47ac42fb85e6074417d8fdf1bc108ce182825d043208ca819c2f9043e308c6d08d42a0630be4307875515020ca46a185570dc540be1d7838c9fdb006c00f81649ecf16b425b4f5d84661a843b04ead9eba368475642fb84ea0bec7b34e8d8c123a32761c6091d8538562f48e1481f304d407c4e8b865a3fb26f9c6091be51ef607887bc8abb03d474542d18aba0b42792c5511e49400e0649002962303245884ff782663fda577c13915dd3ede0188fb68db304d436c4f27818a3c9a7aac1fb1ea906fe27f81bea0130c648044f1b822a3c6a087c19d021d40b610581d68cc304bc330502b84221c727d5c3a91f5540a62c58cf09c670ea471942b187520ac269ac0351a69393e7278d549e5f0a047974de18baa3782813cda70ec21842812c1570969408e2a684b48a9f15242a78d0882d308440b450218416075280fc3a301aa192280ec0e30159146e2f4851a88b7162c311445388a6116c2e5501b80ea01bc137501981ba0ff480bc19d1c0940562d18404a027084476682c8a0230384686500f81ce06ea806c093012215da6b6cd6d03dd3cbe13f8024838307047974e538c12394a7b4c2f51ed1091e123808d81b60232805c3bd07a539fe71682731cfd0e3e1d5838e8d07050c0d8425780de1a0a127c2570ade093a7d8c5871f61402623c85e7200f15a431150058a0a14041be4fa581b2381263cc1d118f13cc60978f30820b0e347d2839082070414081407b80f64012374c5890dd13ed60388fb4a00b0314051500381022c42050c0a101453f260d08fc8a003363434881ae9e370064009800b003e3c6a7ffc019014d3ff606f80a69b8301f405147bd8262370409147bb8f7a1eec03b43dd80820f72143c00b002601da0e2c1c5050d3fee004801100ed3fe6029811a9f4b167429546a5826a1a926eac2a10905022604380890aed36ce1018fa496230fbc6ea419b80562c4205dc19b01751b5e2f2861e8da700c406f8076870f03a4137436f87320d641c3836f0da61b5a399c2f3064e1cca126c32d1b663552123c247049a15da75ec1991d793fde23681229b6301ac6d84ff580460762087c4011c0903e60d780f9021d3fce04080b09583) (q (ReplayFast.packedGroup 6 0x43422586f50e9a17e2650c493035610fc8464c9b9166124c2e986010856422443c46ef800a2a2441a80050ddd31361858307128520d600285d3087e391c2498ca1116606ac41a89ff05ee423a41ac8b3106a20cc32185e7063209f416d8fbd04ce25bc1858c9b189a129c73a81b4a11f0c9484785f8a12b18cc0d14ca182b2137465050938e9a42463278e42a11f1d3c32883509943124c32185d3087e221418c827d05b621d4437826704ba0cac2fc87451ac22fac44e885d0676328426284a69c5f15647174ec78de23b1a26ec1ab0926174c2fc874d0c9e1372840c3192101391e0028e4721172a242e9842b116e0bdc832c15720ab180c192827920a9395e72b82209d8740348324e47800a190c500831904fa0b6c4b9826704fa0b6c4d2825d1c8e22da73ac5f106763b0a712cf011e8d0b5e00282d71cea422c249843f13ae22cc08681ab1c49422e249843f211e422c447508f892610fc842908b10ba132c44e508b83564232712d08b1f863894608508d8586422e6648c5b1bde052c03784aea1130b0c5b584fca10f132448c4e7595121bbe45b86010856276418385d305862dac1398e751db90b5e002843f0c8606142e982d70926421c84586ef2112254272bce570bf1421e84389e685af28645448973140222dc192821d05ea0b5a0c2c3191f62179c18c900904fa188c19d85690309422e4b790898bf2395c38f505992f214cc4bd4a9d8ba62a244ec8a9d0c0210ac27c84fd091a29d4264892089fb13f42fc4e1f9c3e2faa27ecf6f0e850b6e19c8e1682b3124c21585d3064a09e478b8e810ab6156435f870705b61cac0ac815b09f93c5e30182791e2e17e26dec59b0a511bbe24985d3064a09e482c8e8102b2056c3838d0109fb10ac2e9832504f217e43a287430dde411c3588853089613f427f82b9057600fc322812f1b7941662159058a10b10248425087892627fc74087070e8142163818740a10700dc01a851ca1030ce481a4a4394861d02740c5d31d0138967f18e24a0ff016c01250578852415a0a8c10d02a141f635787609cdf0cac737507b86120c3c43d4d8f843209748224497811202aa15ec0d1189e17dc2fc87bd074e080424b82bd035e00fc6c7507981a2080480050779a7a393268cc2f90bfa0c9413c8d18a0eb2a042d5c55b0b560b4a839c4ed18c541c617782eb04fa0c821f2c58907c9417e0ba8bae859f089c19b82ea814309f481e4005800a182c31d80050142417c17c85d90986246c16786109b4336846bf505f898618cc27284bb19be123448a4ddf8b321582167c7551b061d6c2ec85fd08563a7c25882cf20bd213e02380490a5d028600280a113fe1764442830f0c221d546c1875b0e1e213a0d3c2250eb61842050c0050c1641c43ad80a10642130c1618dde8143130c13e90710eaa360c0508d2f029e3a7c48d40a189ae41c43b086510eaa360c3ad870f0eba1a7c82e8c4f10ba246c468891511ae160c262825d043223fc1ab9045046a414c0d380a0a0e34174754506991a2097446b505d861a0c3c4374fdd930a09744a24fbd92de09744d14ddf8bfa237c1848b5b0449371625d891487ab0efc1ea422584e63dda0e4c22503913626627891283cb0aec15e827b007e3ef40f249e99b8a06ba050c07d019605c4050484f989e213a429c02b005e113228cc5890a31213e25f84bb17d627a234bc7551b063a7a326ce3d0d8513ee0ab825f85ee08820a8c2c320ba30140a78fe1023e047462a806b1fb9008e01080231bbd024e30182790c9a1c7a002cd890126282c429884f119205446c488c90126282c367897f0472098412f82f7109e214c30185d304f20c9438f86bf15021ad438786c905720aec62785f906a204c424a8649153219dc34b842b024613ec00281e4885b155425b42d1888e31c2110c3251ced054617b85d304f20c941a786cd0d961ad438786bd057617e46278d431cee125c110822302a20b44091842d000e19f27b8cf7107ad1b1604f8bc485af055c83486c505ad41be0118373207d1d1e2e98746a04304348108c4ea0db12dc835c55f05ad313e2e98c4ea0d3055c647506781a61ef2832c10302d51a1e03980710a8d061e6478687030d418e6c184b6a0ab39dc82a86bf20c312dc82fc5590e7141766198fad1809416e0ab891ea0b341546475057891a112a82ac6030e0e1c3439c8da70ab60b6a7bbc5d31eed414e2158f049e773cec73b487185ee0bd4438504f803a413a828c413078e0f9a827c02102d941367838d2aa08b027c2c28234a083302c5e2817b18c540e610882648127362404950078302318a791c1451e5930960bb8c249e0b0f0425b4ecb844e0baa723c30b193932361828c8c9b1318e47234d6d96de0a8464a4d2f86723b2a647c42b0d5931566198c5b02e22ef24e6cecd1a5d1ab61df84b6869332b4647834d18a9024e049863a846703840564185a0720bb2049c349012608cc356843f139a179c35b845b003e3d8c0e5897f11922aac512830b0309273621f8fad12fe27344f188c9058604345ff49cd939a3c12600c3b50a8d08ce356823304fa179c5fcd00705d908ce1198f23139b0c2c1838948846708cc2c58d6c8d5b186418c86ac90ab0cdc65c46ad85e210fc11982dd1f5a25fc4f188c9155604340e88bf91f263002119c933087e27343048d6d12fe) (ReplayFast.packedGroup 6 0x1af424985d3057a423c72b82d3026206ac111815e857b174c4c1404d8b56415435986cb0e8a0af415d8351189e01343de43318c560cc43b386bd0e3e21bc537896e9493294c2488a489bbf0bcc1484a6f85ee29ba6e8c46b19a5365e1ad837a9b1f049452f4d7b832a3fa26afca65058b174c1624d098b4e33da435c7450e86192c676886a99a704cc6e842bf807e00f415f4aa78bda11742308375154d32de2b683e8993717542fb4bcd83be269c4b44b9b8e1e3c924edcf7713b52a9e08b8076953b0da4232442d9b4e1dbc361870b085e10b46aa4a8d8aea094a545c2a118a929be0ab8e76943b055c3564a1b892604924edc5951aa913fe2cb84fe935309e42a7c3310a9d269e2f9859f0a5513fe2ca899284f713fc13d865c86e716241e4802506e60f8245dc42b117524660ab8918917722ec2a585511c9d266e355829092ef174c82b4975833a3b920ccc5730c1213242f881031e5104b60cc812c855f09f415780f71ec525b62ca8a3c929f011402181a2926f12bc243492596e63dba47ac31908f215a475348d58ba6384245dc5fd0e6e1ce43b3875b10d51cc66af87309173179c18c8e9a8e5b180431387691c5e1d9a2cccfab07c10cce1998597043e3422057c0af04b10ef62cc83bd0e5922be1e08dde90d73c64306483599da2a047bc47478602160c6cb446f8e0e123421486f70e1e11bc71f87468ea717c42e546e38b2a1b8a1a6c753196d0ad601b803316d10ace10c825d1d1105466bd8e74824b054431281250c824272092c12502a2189481882258632179c645412585660c8411281510c4a18f409282b512ea0d3445c42b5a0620acc13e82f1044a20d40a886250c7a174c2c08e010eaa360c647814f10d640f415a8937065a379a15ace010ec2194417886250c7a0cb473a8ce3199a0d4415a887490d706d442c832d18ea338c15a8ccc85670544312863d19b60acc4354835844a04940a886250c7a22bc4b6834d813e2f44056806d00d60b24666422582a2049481885d311ea286c312863d129e1d843289089030f0cb419b8ce282a340c4092843f069a061c1128319117605444ed422599a6061c5468601069a0bc481885d30c7a2a9c5cd8e010eba1d6c3aa869f1b06323c41a822513b520d60a782f104fa25dc45d8d8f135240f44924187869a40c40c383191515061e1a68cd3030e2a2a377c2250eb5061e2e98a6f030e39844ba418785e2049453785d30b0a1bbc0a78c8f19361c2438587450dba1d7c4a788b9013e17e41eb8447030d1bbe8188125087e09f469786ef06460cac838887511aa08b404f84c90156129c4cd848d17991bbe2e9903104fa34bc37785d305e209f469781251e020a8405690391e8e20d412e8e6f16de1b2c45c864b1c0120d643a8bc706762352377c2f119720cec0da8c5b124638046bd908c869b269c377834d13b6049441a8a1c8ddf269c1a686ef1a362a724d3c34d0bce269c6454d238be63a32645c6410c3d269e645834d869a269c545c2c30dde33324d3c63d154e276c1848cda869b334c1a68d23206209f419182e9029e40d409285d314de323c385875f129e0cac4d34a6f9516421c537434d869a348e31e8aa719b60c344bb434da06209f409282db1dba0b5c6718ccd06763c048098d2319560d3463a486b92ea0c3c4354edd8dde336a669c1251431322e3778b658bce187a15ec279064a174c2d586b30d961d1415e4a1d943a10fc7d88cb3153e3f8c1b6838119a529de2f3861a8e831c2c3a049a592e6250e12e89a491bb08447354855982633ac2238ce48e77037c7a341258e76049418388b6824b04944ec4835860e22ea39dc125058640c44a185ff065a1cec41a8b73044a1da46854835906a190239dc8dd10aa1cea4a1c835151a10ac41a812513b609cc16185d311763b745b286a685670c3418588b8824b40c441a82b3024a0cb48188835087e18f445b8943199a3c047a38c75056a336c0be817318263c8c62142b585ba0a84621816f18250ace2c582b2824b20d4092858b20620ace3208ea6824b20d454688bb0856180481885d30c7a2a9c43b830f199a2e6c3ad87610e1e1ce43288c4f12ee29dc73789a920ca0acc15a8925191630841038125059141964a18337124938be7178738a063422c500454f8a9e40c24c1c4291305313617b85d3085641924c1d0970b57180c35e85aa928718f46714877861e184239dc8771286260c626873aa15b0c1439d4f77884233d22adc3290bfe09d4179855b1eee3c9635f87691ef1156e2ad8f24a1570c2c39d4eef8b2e0cbc1878eef1aa91b8e2c1830d0dc542a61d984aea14f08141324d8b8c0e16846c550978e8a313a41ac625106a425c84e4cbf888e32fa852c10d214333347e18c12a12f425c312883521164282851cc75182605ec5e850a1954628042c58ea6a12f425c3128835140222dc1878ea90eb61d84387865112e6313c7378a75134a17c46b7509f84ce32aa84bc5d3212e2a2284ec2c31999112e214848d089529be2e988af14de426e1878e47891a391a84cc2e30aed409e10f90271a8516ae2d58736a12f10ac68c508d9cde23524a7cd7f0c1a16044a75089929e262c73ac30d1cdd397e1d88380857b0d4415e834e9c8f1844650ce270bf1326e2158d610c96323c25b8e5f143520d600288350dde328464d444b8ba6)))) (q (q (ReplayFast.packedGroup 6 0x1e8481982be8f4317b43a688e4857f09e417c83251b42384471186b30d960d3c1a882b90932126c15f80d103f21e8432b4d698ea217b452947518bda2ac4261890c8a430e142c885208e9b2a4c3a881510bda228c52b8999061e308c69e874c8ea32a4c55881510bda15ec2fe84f91146295c1878c230eba24342658a2f07821d444b2474d9562179c2f685b70b6234bc3a6814f097612fc25a84b3078210bc5134d5f8656060a558c1511abe2ac42e68a2d1c9935962ba83e0956327cc2f68a6d1aca05442f689f314da357c54c85b71562291c6b49053029e24cc726875d078215ec2fe84f9207a25fc3a889b09ad3054483b8d5e956305444f98533156214c41c58a850bda29b46af81a79c9a069c3ad4997932e389c1624d65809a282a6afc9f30bce2aca658c0db0492429a5ddc1891f492dde0c981b08a4314cc2904b5d865a3f942fb4a2d9e3e1d6a371c32d0dc527ce4f98a2c81ab035426f80d1019608d206ac0d5019e08d2516c5cd15263e5c50d8a2d097a17345498f97091a2ab62f38a829527179c2f68a6a94cf360c7204a4b9f122faa516c9f313fb179c49849f382a217344d0c57b065a3a3a4cbc57b1ead258e10f88ae889b10ac1b6844c90b70db47b885108e9b190c6b746a9885617ae2bd8f7e82a317ac3a685ed0b9a1aa442d899712c605446bf48b19a7a21da42dc5ed0bd61d3452a85eb0e9a17b4484874d0d5217ac2f685cd10b6299c2648a4b0986132c2178a5b145a12447108cf490b70cc44f98f3f05e20cb47ac8963069e160c12d8d691a9628b23a6c74d0d52119c458875519da216c3a685eb0c522682458c74d0d5217ac2e6887708ce22c242dc6a90bd627f41138a93155a0cdc2e6887710b52ab635485cd0b6e3e52549c74d0eaa29fe6768a65865a342a4fec74d0d52119c2f5804d13f924b61d7820f0a8d21ae2f386428e9b29942f5874d024a21ac2468a7f097a24b2435c5cd0bd61aa45328ca110d51d36532874c94fb00143214a658bd629940928a9109261aa42e68e1c94cb17ac2618928917f3d641a8474d8b9a1aa42f5874d058a1d14325886b90ee23023a6c6a90b9a0b14196886a8d5317ac2f385ed14ca1aa40928a650926357c3a6864f179222fa520ce5b05ea09746eb492b865a32ea354c5eb0bce2d74556892b098212f45498a410d5229f25aec5e70bd6130c4954a699aca1d0a4f2ca630a6629a24dec62500092496026888281cb0394137491382ce310a465c3bf20751aa61e085952075197e1789028884312d42108d0a8b570ecc01b804301b605a228bc5d50d561c3c7908517193513760a18d2c88530d2c65d41ed815602b481b82331dd60064035811916dd02a605489e2834f123474040a9834e02a417885d3058609cc0f68531085213747908873039607446a888c0885309cc2e986a70d5e1d3c1628125000a2ddc5b9865d085616ac48941ed8ba617dc3a286a904e613740f68b731cb107b60028640834f02a417885d30cbe069c0f6827308524084465442988d217f421441ed8ba6279484d887a834f174c0d389e513aa21ec43b875b0e1e0b1409284bd11c1069e0f682730152197c17885d30586180421581a71196137449286a6834f18042e98b73034d07b632f80a905e20b0c2e98a9b116a07b443b8b730ddd02a6054865f058632d44de8309060e232a4dec0a920f6279232fc0050c7902a6054887b058632cc18589488153174c13980a9024a0b143a286a909ba3ec446084f91cb113761838eda815309cc26e83cf0ba610fc16180051a36197c183810d16ba2d6c76d8bff0d4e3bd47f0811f023a3eb47b78cb118a601cc0358019186211040b8838101522eea32fc273000a22d468d85d3118213e421586010cbe199c28881d110e5137616184dd137a395c0928e4f112139861828f869caf0b143a282731cad396682388b49caf135c2e988b5208e19045b949bd90f613761618a6f137a393c26e81249c9f00146ac4a6f860e32ca4cdc0ab206e08b41764971803201ac08c4007800e1a140ae465b97ba0c4c0e8899b0eb519361138e58844710bc67a41a9835238fc1988223064a19340d583510d961af438f8a6f12e119361988aa483530cc41118e3f0cb606a42d3832514de055c32641a989ae06a432dc331153106a61928279009a180c53781570d7e1b0c5408e570d6a1c3c38586c9057e0aec15c85f706a204c41d381fb0352000421790608003334c000865a9c7f0cc4464422385ee088a717c45f086a0dea708c2f91c2136866d0871e9c47173c2fc87451c231af43258ea51a85379e0bd900690e3162483744d5845613522bfc2f910e114462ee85108a1b1774286450f8afe143a6dec4f31f3531362ed8e7e972f06b432b473780da151a38cc57f0a66143c38c8e22895717bc6de4429891a10a42e9843f189e1d1439b8b73172e053425582c682bf01cc0af49838bce36ba489c42b085229ca46ac58721051076035841c8ecb14cc46a87190ec90af60378e6282bf01ac20f4159843e0b4a026c04d02b204944c1815e82b309e4192804d02b2260c15e84bb0986244a4c1c2f705ea21a20acc279064a0cc40268159057a29cc2d5c4bd123d056617a8970809b313402682f510dd01360ac842b189a0c942e982790099088e17a887282bf056413c8325058a1d0c35882bb0e8a) (q (ReplayFast.packedGroup 6 0xc0d98b7781b22dda440c33111012cc62818b310a66277a001c00315bd324e1948a0696230fe4158489b971e0fbc5c446e5913614cc44c4683972611b4582467b8b8a140428285b306fe349c1bd44d38c66134a001c0031655039e064850305620fb4059c40b01661b92001cb810006039a1bac05d0375039e0d980e71f123d02073c5710a021594282837b07ce039c1ba84f11bdd0dd62e290050b6611842b285710a0214141bd8f7907cd06ce01b85c50a021414039807100ba01ac0a5900506ea0dea001cb810a02140c28280df00060ac41d4874906f612e426383ad192606ca001cb871a0e2e0406f800309ce37ba001cd7d01be3bac1e78f7d01920e6c341818f192606ec26b840b0dce1b9433d8dc320062c445898af300063fda649c0370b8a01cc038805d200a0dd655383748d07037c3418c9320091a0e06f85c50b661a0c23043758b8a16cc1ba846102860a1c08c4d7d9afa3df61ed8b8c9ebf13b45c84d7d8a060fb415883ef170d0f6e280850507620f6a290c04501fa1482683cd07170217142d98d7d076240142308b2b09c606347af4d7d9a0e2e04595818d1efa40146be8f8989da2e727bec18d0b8a140428285b31efa0dec23085710aca139c0a583e701be06ca7bec5c50b66349e1d984609a0f2e046838b2b0ae214042b28505028606347be837b1a4e0f9a7bec143031a01bc0d84d079a0e13ac2748b2e9a0f2cac0a1818d1a0d3de67ac84f589ea2e727bbc5b90b8a011402484869ee3051c1db84ac954314042818aa09edf03d46ad488d8a02140c4464f63832606d27acc143201d3bce0218ef291cb140c28288e48a43141c28280310a4109261028249011d3d5e10083dc9e4b13b40da4f19807e07ec32a4da985de0c6a0c8c1911b5137de0418df69e1f0adc57e4f058a06141c73ac20503dd36d673a80470ad615cc19b8db51ceb171c73a4ef38066141c282808b01ee0092778d05b10c13b9657c8b070a3e2bfa76ec1a911113a3e7478b249db70fb41584ea59d4a0e9c1d28b8a9d4b3c3c5ca4e9b873e0e745ca4e8f9636147c5964e89833e0962740c5030a0e3ea273ace75207939fe10883869cef0a847e14e7582c2058c6ad4b4b96962d4a713caab1c4e278a70ecffb014d2b96572817b02e22b8a10ac2151c3939c610987a09cc714042818215076a150a72cc06320fd2c265858b0d045e2ae2572cb0915c9395e1dd87a084cb019c03182649c9f2d5459d822f15910f6e1ed837a88fb140c282847d0721378e22b8e449647378c6114b1996462c6206bc0d700ed2d2e5738447169539161d990049c831404283902c9c4f07444bf4e239676142c5c046d980061b62710c0fd1fdd387e1db84228a4f149c5364e1d87721e826ebc433093e35da4b1c9630ecd374663a8ceb09b233a26e7ccab19c60d2c63a4813824a204a6d2c313062e1dea6cfc25d0fb135a62e98a1b14ce3e32650c42f1c89316602e80610959213e2cd85ef109d2e5e1e0903a848b08641224ab1865a3772556c30d0b060cbc7798eaa901f203c406802490ef176c76d907d10ed2a4e0d58884950309e419281e31b4a148a49bc127126d0d6e1e383db06b61012524cd830e2d02be0ef80ae93fb3c1c7a349f39b9e148a4f6c14f0e61265e2c183170c1d258e6b08fb2925b10bc782490b8356316a47dc6ab1e4923961d58390885b0ca421782f702ae12dc216906a90d7180c307875d0eaa41d44b147d38eaa184a30ac61505b11e8628185010a8518ae385876d0c550d86297852b06c240ba3a8c28304560bba3a6c0891bed1aa63208fa28a47164429145ed885e1ce22f3c11d1f5a3bc22a7c6410c411486042802485a7087417a82d288df16b42d382f90a9d08860a8803500660ab210bc15100ce00d401980652085069e69a852f125a14aa0a8c5cd02a2088410b848d034e328472641a793fa11bc1108217034e0542237c221042e123455881510bce17342d884cb0a4217b42cd846e8bdb29145f58a968a432abc2908a448443085c0a885ed024a265c1108ab10992179c3548901042e17b409285e7123a0b1670f82c48d5308842628ab08bdb2ac425d8221842e1aa4558822106762452110caad0442085c55889f302a2179c53e8e7105e2308c3b086511cde25a2110c5ed042e2ac42d88221133a35bc354c04d13ed088610b874d024a05442f38751009a2ac4262821702a2179c2e685b11ade08844f586a913fd1d464cb89ae8e9b12ec55845ed842e27cc002886a857f06ac62c4221809a282210bca9302a20884726875b0e1e0afc3a68ab10bda173410b85f9092213244f64217952605441108e4d0ec219443aa8a810eb61ad415f8ab10bda173413c82f920660c946a187d3069e0ae410b85a1067a367a110c751152617f43a6815109f217b42e689f105f2308c3ad87550d6a1c3c5408279064a388c2fb82bb04421ce429c80f11ba10afe3a885ed120e1e840a88a930e9a2ac42f685cd1c9a1d6c38788e5149224142fb8e4d0eba15ec2fe84f90a6214cc485838b11f6258c15f4a499c9a1d6c37b857b1efa3c742988533070612ac48549ef8eb61c3c7c147a18e9a17b44f787a115261d4455885ed099229243ebc2f91c451f4e13c87d30fae0be41928da11c22388c35986cb0572126424d8351069e07e45cb47a1952635a40a885ed0b9a) (ReplayFast.packedGroup 6 0xa46f1867b0006037409a802b079e39142818b8d00f22e641d28aa1093e1d2401d8dba80f300fc281850703ea07bc23b4057807e000c06980d116a100fe01f8b810052378c33d83cf1c8a10fc00180dd1592032c03d8b8700f2015c58a407b970200a401f8ac90aca378c33d857107ce02941e7850305622c441f68f2715bd01e60018b81005200fc56480cb0766378c33d8e711732037409a802b014a0f3c1cf807915be01ec6df8f19168e3a045b64079970200a41d9803f1ce22e6456480dd1c8a10fc0018037008609247108b471ea62c1202bc6a50cca01e201fcb810052378c5789011170200a4722843f000600fc07a8adf162a1a941d68671170e370c801403f800604d480880e117020f6c05280291c8a10fc1d98de3006e17142e38043010609246ad80eb020e050423e8077007e2e1c0fa821300ae066c1cd839f171d015e0748b8107b6000c208901117020f6c05280291bc619ec1e7800301de2bb457180f9159a049c3378dc30dd61a2c0d780570816039c1f78aea824f2e040148de30a06400c7898edb15d503e65c080291bc603bc2d58ae881df2e0405280291c8a10fc001803701de010c0418d5b01d603e2077cb8107b602940148e45087e000c09380ef170200a40708037076605a48088b0e81df03bc07c4127800604d45c080291c8a10fc0228049171a049c07680f8824f2e040148de30cf60f3c0018aff159e0e6c34940f59efa2e02074c1ad000503765c080291bc62bc2052cb810052378c0018b612022023e5c080291bc6044c001407d81b6405a03cc1711b8100ee740803e805300a42e285b3170207fc1d8900508c2000c01d817102fe2c545be8dd516d900ee01d8ac880533f4c0ff803b0a06141c03c806d01d207bc01440798006037409c85010a0a2e040ff83b106f60f3c2e285b3200a118401d85030a0e076459b807d03de07d45648b5500f20fdc3a48b031fb20ed4779839680f3000c01d81ff0a0214145c083b106f603742d9807d1592140c690808f0a0e07bc0fa807103e6076459b8139079e17148028461006e03d43de812700f202dc051878f03ed01f60ec803b00532b2423b800300762cdc06e81390a0214145c081ff07620dec1e785c50b66401423080370a06141c014823107ee1d24581803f0caa02946df80a300f601e403e83dd1ab6045407b81db16110f760218ade83b3037401d85010a063c140ec804500923ddc3c487870f023b945af846d0a6a0f7456141d99e0a2e040ff83b1200a1404282837b007600dc0ec8ac907bb3c1400180dd027214042828b8103fe0ec41bd83cf0b8a16cc80284610a0600a4065823107ee1d24581803f0caa36fc051807b00fa2b7c7798b148463000c065802902722e0401b87bd00f2028c6df8b99168e0e9c78c41f7846237320ecc5c50a02141c0fa81f7154e07621dac0290a02029432c822f0cc634d46e08b0a84630e9c1188ae0872f00a42808659014a198c117807b1a6a2b4a118c5010a0a2e041d8837b079e140c58182b107da3c9a06ec0dd1702398c5b340dd8b8a16cc5c081ff0762401423085010a0a0dec1e7803b158e000c06583b51b7e0e5c0148b9501ba2c0c7858b4504623c621dac0a300f601f456e8ef3162508c6563850315de1a441508b4916f22ce4118886c81bb07fc01d8ac7072e2c0c5ca8b850082000c06580290a0214145c083b106f60f3c2e285b3200a118401b804707ba2b7406e8ef304922c4c5a9807d0402028c59a866302760ed455343dd819600a4281850700f6198c0f783b583ea081c34883dc872f14042828b8107620dec1e7850305622c441f68f2715b907fe5c98003171a2e0428085050aca00ec2b883e706f60ea41cb837f087e19ec7e581390a6e127437f83b501a62b240148b87008236340ff8b6d16922cea1dacb810a0214142b2857107ce0dec1da8b988a6f000c5c085010a0a159401d857107ce0dec1d483b500ea01cc33d8b990a6e3f5c5608f1516d914de5c3846908da3af4582403b80062e041ed803b0823034c5c6403b9a4e2e647eb8b810b8a16cc01d8461200a01bc0018d0d02272c540b78af08077044c6938b8107b6000c2b5857100763bcc79685211f7210fc0248f771f7610141e7841115c22d7c44d88048823012429089e91d4a3f2c29b86eb0e0210445c58b83160211b424e4537807214043b985330a6e1dc402c47738072140428188410ee614ec02c403b96da0b0c5b68003054200ec583cb1502e62df201dcd2716ae2db45a48b8107b6349c0018fcb1fae00ea3dec0451edd00ee5c083db1d4a000c01b85070a0a2e543de8139008a03d401d802501062b823dec0031702140c5838b170f7a11a43a44113970200dc2e285010a0a16cc039807100ba01ac802837b154e11840898e1916d91bf61d1840b0dfa1272693cb810f430ed47e787a09687017c3d04b3781a2032c55f4b3593d219546df80a315912c0e74d8b85074e2e224f4c13902622c0a01fc041007e2d0a341c683170d02f626184bf01791a4609c8b66811f00b40148aba807700ec0018b810a0627a40d782390d161a446e18f1307da0ac40478d8d005a2cdc8018b34811f07d404781f693d327a47f94d0781a63d32349c3ef0d25296e52e853314b52c5e58b8b8f160e419c5afcb951fe22e225a0cb411e1e2d7a001cb811656))) (q (ReplayFast.packedGroup 6 0xf8c21984ef0959020e04d808310a1034e22f8f6108c90316139865a818713e46e34083818a020c26587a900ca018c005800901ce03a421987a50f46124406981b902da1dd40d580c3185103a6019803701ce031404184cb0f52118c2e681510bd217943cb87ab0f6e15ec306875b0e1e131467d87a281cf020c062806500d2131425640c5897e020e07384c30f3a034c04187a30f4a0f042178775018612dc3868da70189039e07580e90b9e03e4219803501da202440188071bf61ff437480e681db03ac07485cf01f210cc01a80ef104a20c40768dfb0dd21ffa077c0eb01d203bc07c8427006e173c01a80e70a3a15e47bf883281f303bc0328033006e01a423184ad09921ec207ac31f054d03be07580e90b9a17a43d884c901ce03b64128831101220e421785ea81cf1ec426488431c9a1d6c38780e71f06200a073c57b01ce20ca075c8330bca01ec019803701d61eac06984f90ba21e64076843308c903b63d487a3092210bc78b40eb80ca00cc01b8069099212b422f40e9801e01a43db883d102213241c6882f092220dc11187070dee1c3c78e8385109612ac29885fa81cf3e1441540dd885e3db206bc5c908c9034e0328033006e01a422f80d31ade1394256843308ca179432140d3806600dc066c5b10b761192062c25f0f31030e0ab8798814b00cc01b80a481772fc482f8c2a814b31ac1688bf08137026c40d804d0fe9028e02687f300f61fe204dc81b01360ce411380a50c1602ec051860b14f902ee53e8ed6814b026c2d08339044e018c0188009001e00dc03480a505d60bbc76b85c714fa18e430c80bb1b1609541ff842307c60f3205dc06300ce09ba052c22701360ce4051862d014a019c03282c900d21e4c00284af1b32363c50d82be81471684032806300ce01a46d58d1f01460962052c5a100c60034033806900f609bc2a3825504a2043c29481ee8147002c4ba409b904202a410b81a904fa1fea047c36d1a09020e0198037093e117a03dc5e311a901e602380430aea15b412c40578752365a028c161050a40f2025cef502a23fe201fc45108b2172a01dcb6d007e00ec27a80c31e8d00ee01d800306d215c42b283e11dc62e340648ade807f00a4595403b95920334028805700f6012c472803f169a2bec0668b5308da031456a8029163a030c03c8143007501e606680c515aa00a458e80c300060da42e285b308c62b9c5a5889f02ea026c586836f03120fb4702403f80f6015c02588e51592031401480c300060da42808503007e01e478288dd15ea2b445948b2d16363a3c59282b708da2c8453c824b163202ec5a48ae5115101e603d805700a22b240628029163e01e47828ad703222d02025c5b90b8a012c2434079807e16cc00183690b8a01cc0a183f708c639044728afd16ce01e450d8ae115b211b452640798b8a000c1b485b308c62d9c50d8b710a0201e40c9890880f7014456480c5019e00a40618b2715b62d8c0a4803a80af2b2406780571722033c0148b27019a36f45a84057818601446f7805680f3000c1b48b3280af0edc0288ac9018a00a40618ad107fa108a028cac90052014402b84f11655015e0678029164e13cc5c840519592033c01485b90b8a014424384b900f601e2028cac900ae020c0478b9300a22c12047c00306d201562b8856507d1014626b80cd018a00a402880550006140428184f515a22c74592803f04920d642368e8f0712284c53c86d506da1bec24e40839592033c01480799ebe2c9a02bcac9018a033c281850511ca0e542008ada80970eac1fb403b832606e2014c0550186000c06580c7005200ec5628ab5007e09245658abd00962b0c1ac851f00ae2adc80c8ab901e201e41c486811fb501e60258ac308da2b1c1fe84e31c3d015e01d80cb0052031c55a8249157a2b1401f8acb00962b0c28f80031c822aec28585010a060684493403b805200ec6fb8d06807700a481580c700762b5a025c3f900f500ee80c80430062020c6ad8029049200fc2838501205a012c06185c700760ff405f82390e6a01e403d8fc901d6000c2818af315ee2be457f8ee5037a0d647aa8a0700ae1a6203dc5030a0a0e3a03cc029007e39fc5b84057800600bc2808503037a142c322815b151d00fe1dc8e708077020c014824901862d1c1fe80bf04960adc5bf402981a22d52001cb81000600fc0148b3707b6015a014c03b09ae000c06e813500562e040148de3076601ec5b080790cf23f4c5cc8b6d029a3a042568b4708d23c64330839f160a11f45c3407b970200a4722843f01ba000c1ed807b0a422c543528675011e01e433483b308fa2e1c0208141008a04d40158037171a0e6c8018d8d15be07d406b407b97020f6c00180dd026a00ac01f802900f619d45c68b55160a00f41d68b870736363410087a1173101ee00180dd026a2e040148e45087e2c14076811105120b0c5b64079970200a4722843f01ba000c33986a51bc619ec1e780791e622b2458a8521160900ee00180dd026a00ac01f8b810052378c33d83cf1c8a10fc01d83db166e2d8403d80a3014a1a343478079157e3d5c56140a580062e040148de300760f6c5b0803f166e037409a81ae814701ec01d8b810052378c33d85030562104c550407b8a02140c29f8b71007608545cc40799b7e19cc36c80a280772db47e980571702) (q (ReplayFast.packedGroup 6 0x16040318069001a0f3c20f800f0fce3ab43fa833b19b90036006800f80b22142006c4cb0f61002e3e3800b00ce009c031826d054e367c03282cb191a1f9a005c00f00ca018c034800d02a206ec00580d3095e204c0138265006600dc3c680a50faa1f04193825d1482053c5b7403783561e32005c00f00ca018c00681bb004e099418c800b00121f443f887bf0efe06ac12e816b01f100c6193823d192d003618d806700ca0b2c0078069001a185c06984af056a206a006c00f00ca018c0dd802704ca019c165807b0c1600c401a803700d200342a18ccf018a312c6228bab18ae08bc2858082818b019c03282cb004e0994007806900f600342a18ccf006200d4076834b018a2efc1178c7e81db00cc0188035006e2fec5da8c9118ee05ec2858784801b019c013800d03d603b403d80690b3617bc2a3852a81f300cc0188ba881df177c75140ed80b2003c41f87950356019403181bb004e1f743e6826504ba3142007c00f00f6210a007c0c3004e018c033826d001e09743e3400f80f60164007806700d2151c4288ca90a66211c25584bf09760e3202cc05900f6030c07c876b0ece1dbc34f86bd0ca20cbc42180ef01da1fd4153821f0f8e0bc472d8fdf0f1903be02c80c30f8e42b407787e681f318a406140ef86320a9a076c0c30fea1f9c07382fd0f19016602c884c81d7054468a40e784ea0cca062c77700ca018c01980310f8606ec0d58d3b1d21030e01387d8814700d401b851880b3173c01387d90b2e01646a78e0080b31f1c02c8027006600d4051815110361f6440086e91086175c3a387f51a2a0bc412e832f1645028e02c8027006a206c3ec88010fce0864374830917ba09747ae884280b3016405187e1061209cc43b878281470cb42ec802700ca018c0338069117609cc3e78eef0ef501662ec802700b2032c3e88eef0efd01662ec8058813709cc06140838f9601ec3e2405985f226a2027c25b1a95009e041804f0136173c3e3802700b20cc43f680cb018a1f7a02cc7c701360194031806700d201646d280590196026c3e3831701060cc43bf4059804e026c0418c230eb61c3c2ff87c709f201642e785f901461ce413880e70442119c3f040e780ca019c16440a380ca00cc01b8067088611041648c0280b32f7418986ee804f020c04d87c70b9e35fc3b086510eb61c3c35a830d0b0608e4013832d0bee17e40748d7506a20e9c09c820104c214f40f286c7007a016204dc7c70106026c027881f01461fe42ad80f50fd5028e04d80a301961faa051c09b009e207c032806705120c1416583210ba6020c2ff8033006e2d6c6578bff088e111427e409b8136019c03280a305120b2c0e8803518f9028e05182a70fcd028e05187e706321fd2051c3310105026e03d804f102e026c3f182a70632028a04dc07b009e205c032806705120b2c03d8063006600c401a80670f0a04345d08bf5045e09bc5fd404f8f8e013c07581110bd2039c42281d102a2026c3c9809f00ca00c401a8067058e2eca027c04f01d7173c3e380ef1afd013e02780ed01ce026c0418837105e10bc07587f90c5628743c940eb8106039c07580cb065a1fac6858efd193503be51680eb809e039c04d80eb010503b601980370866127c23140eb806e00d4298851b106621346b58ca101d614cc423882b07162032075c80b0972209a073c033006e117c244807b1086020c2e88f968137013c0198031006e039c400404f809e026c400404f809e20ca065c27d042d013e027883a80ff1c2c3b68a64809f0efc076857d09f2020c2ff8239004e03ac07780f90912124424c849b021e16542048bf70ed61d9c3b686dd0d7615846b0864f0e36402c1f883f300fe33dc25a858d02e2032c1b580411fe610c433586690c8e19646df821b009d043e01980371022200c2f28c0c81f303bc041880d1a0634445fb40ef81d6020c07685d100ca00cc01b80690f8e03bc1918d0b01f21dac3b48767066e199c355870f1ac233dc21381270a6214cc0878463095a0e2c3d6410f9d820442077c7c701d603b42e880ef01f2043c29885f7010603b43128065006600dc034874b0e86199c533850f084e044423184ad098e3a2a087c0f90f8e020c07680eb0ba2050467b8a670e161d0c3b68d9502923e0c0874141810603b4213842f021e05040ad8d950291056e3b587690cce1c3c09341499926020a0a0c0ed010614cc64940f98f8e020c07680eb1a161dac3b487670cce1c3c6b086bd19ee340421385ad024e14c4299810f01f1049e2e88033006e143c2fa848908c604460a885e50fd5043e041838b06621fba07cc2d3140d03be04180f901de342a07cc227077e03b42e88033006e1da43b3870f1ac233dc25a8427029e0bbc2db8463091217e2077c32d010503ae04180ed0ba21424312806700d235ac6fc8d571b2a20342a380ea81db20ec076809b108601ec2f48801109a00cc01b85cf1cf61d6c3aa870f1b0617d43ac848908c6109c2198cf7104503b601a80370a62146c42140e9865a0d3a04dc0830c4a026c31e809b006a1ba4032803700ce03a4076884505923762076c0350dd2173c04189a1108503ae415838b021103a601a806700d21ba42a380d302a2019403382c7199d039e22f84e307c5034e0328033006e01a4069409b80ca00cc018803700d217947d1845f08ca) (ReplayFast.packedGroup 6 0x94419485468aa3194c53245478ece342a11fceeb17a108f62f284ae847708f411d823f17a510b60928a0e8247198409180f117c90e2636a838887fb03c47ed43eb824a241a0cbc8610662215a01fc3eb007d04b60cb812c87d716dc216402d8bc200b2097c12f07d504d609a83fc89df13bc59e40358b7600d2000c1330001150e6d7841e8a7b04140b343978b660e5a007c00f192d14de0d58aa0838f17c432041058c123a52080c101038e0412216c5c30b8e10b2083c10705dd14d62f48f5a82ef14d40bb8bf102e62fa20bbc53502fa05da29acc0b18c605bc61d4529a0221102290cc7517a205c4621451d82fe05f45d2415d859a057228dcc43182605d45e845198bb63e12200cdab080114462bf8865061a221a287c089014d142e2b18cb68a133bec185893a8a0b0adc65d44fd8466115622a8c7488b331d466d8173188502ee22c80ba89eb30fc607816f18dd13ce6098c7502de310a255d071063d10c60dc8430820f0b7c116822b020d085664e821518a105a637481691b0d127613e899a88a3114422ac455178a05c461d445582e6115224dc2f7061e0c2c4a64499893231420b4cdb302d112665dc817b17f911f62b2857107c10f560ec83d506cd11de6378cd502fe2f2a10ac17f177105de0bb8c2a822308540884471828e3cb21a5c34b197111666f68be902e22e8a22bc2f7061e23ba216c03f053610b222ac17f174d11466318baf02f230aa227c3ad02511136042844581ee05aa21cc43918e5110e814864288831104820817f02fa2e8a220cbf11bce2eba21cccd902fe2f3a1d9c6071d85008e1d98022886311541f1442d828e384a1bdcc19195a0adc6414023889e008c1bd4367804a06f41b3442987763512210c587207d105e79a8386837316cc0dc4411856e321206bc5b701ad102e2b48d648047141401144018b42386a083c1bd08ca041c1ea41c9826a100205fc043017e07240de4401826e04bc60a43fd826204e45f14197832e35e21fcc6611dd23cc21fbc6330c790fce0d7863c853b054414e85ca833710ac0cd43f199d22f441e88ce487bb102426d87150e261c3c6b08d090bf10f6e248870304450e0e026889280c7018c451804d07b5018e03183db10de1c7c6d383dd07b6180c13886d71bfa0a6c45e8dd709f222ac459842f0ba216ba031c3db10de22dc19888c90e3e1afc42e86f70e1e132426588ab116622742488f1d00c617ec1c188c30a6212aa1eec63903510f6e13e888487ab0dc401243af864a2212158c53f075e0ac428a43cd8256068a004c00902d90f2621984a108c5070e0e181d4877b16dc2e4845c825315c42b584048117022c048825481fb03f409443b58356368a1d5c1511cb90ab61878a670eaa0ab21d4c62b08590e7e1a88131027211c21cbc5650c350e560ab88ec871f3bc4478438b8812256205cc1a3017213321b9c859123223aa1b7c59712710dae204889c86cb3adc50043618ad2158c82442879ff60a1c0b542518d7a35840ab90250966157c128433382a209f418c8bf885fb0c1c12642eb8a9a169c25842e19d4239a2124c49104910b662e5845d06d2000a16bc5d11e3d0b565218d9085a70db4701851085a3187c31085b71dbd06461df8190859716047b58d00858f0cb46798a648583137c0b883d4845315542a88228857f09744c642b59c7a3ae2157c7411d710ab630985490e5d082e1058126855716b416a42a7864e0a9a154c3bf1f023802153c2f910d50a560ab826b835630aa00fc119003e0752132c0ab015a0064759424b8b1218242bb822d10e20092016c02d0056092a130c32d13b5097e546901484a316b416c424b8de21aac42985ad052909261c28591078210bc37083f0801300246da424180122a9a118c00906e508860048d228437002445c42178012105a10ac0091e5d084e0048e4a83ff002474641f7801210e20f5c0091be50256004809483cb00241b241db801236b20ecc009079106f6004826a804b00240124077801201da0dcc5c5153a000a0d7c6070ea50686099846d07de1bf20cdc4d71ad1064619684208313189416b40358b8200d20b6c6090c9905a62b6836082c31774226415b8afa216a0a4c1511ccd05060a88e52824f0544154411182a20aaa087c5d509f903e60a886b681eb17f462640ed84ea377a069c151055d032e30088ae818b17547574069861e01a2061c5e11dd903062d885b5090d029618c8fb0814704e42fc408d863e0c84170808382a20ab203dca1b120e1244482404b8182100c046403f828e00fc025406986120c34431406788ae051c85440658c1209f47c74063870a3c7202cc06f00da151201bc0b90b460cdc7144035828e1144025403384e603ba013c01d004205aa007c42918b90036099812280171b0c6d3870b0ec212dc2a6861280130034004800b01e900360658009801220043e3800d0a62028c013806300ce09b43f3800b006a210c6cf832118f10036013806300ce09b400487e7001601640328035018620043e3869d1b3e210c16586e9103629f464b4009801a203401387d90012102441d800f09861ec2004c06300d200341e7841f0012009c05f806500ce00cc1608bd68067002c42685810fce176c2fe806300d200341e7841f0f6200cc11f8241006e0ef43aa8e00806f009c031806704da2d3a019c00b109a))))) (q (q (q (ReplayFast.packedGroup 6 0x26fc51981d10ba204346278f7b052d0f2e4e38a2914aa2fdc3b486ab006501464a0895512be01444b343858aae19ac1e58a8514da088c38386f107090f2e4e18a37089628c21cec9d714e201462468a6919f10066188867501ea006402884ed01670b0c05982c304ce067c1a540b3866e385c2db845b206e180c220405180a206942c8907280a301440bb866508a10146814817709d2179c08f822d1e223d4200cc31109da006433a855701660cdc1e580510a4640441ce45238cea155c00c80b30796014419b85231baa180e1f3834a8a470cb42914051866e01443018567034604ec095854116dd180e05d83e702e10f2e33a8557003202cc19b82c303db096c1a540b38cea099c30180b305ba07b41cecd0d1e0e0d2a0f6c67505ba099c24c8dd5069502ce30180f50622099c30c81710ace07b41e784e509d20f2c6178ca51946329c5ea83ef073a02ca301c68d029e180c197825d12de256433989688c07268c4ce860313211a3607a831109fe159c30c82c3130213942748c33198a33245ec83a30cca0f3c1e580b307de3302332c0ab12e202b227fc2c318a90f2e71983e1079634cc03780a687cf099c2a0866482e3314461781711771006618884ed062219d407a801905ba0b0c1f3901106950f9e16183e702f7301462d817b17790f9e69685410695006600284ff003213b481e85c9066e1d440288617129e07641f385670346139409d846114d90f9e30c84e907cd006627f8337058613b400c8c54857f0afc4a8468b84ba25a2340c2c3001d19ae0548a588b273eb42204591860e149e18589448a4702ec16e8bc689ff099c16186cf19290fd61978eab1a721c821c2c52712ed03d618884c101e909c6195834e846b0c8413386cf193d061e2c1896e81eb0c4426180f5156619d411a863b030d08d607a838515662a0c27f8b97046a256a07ac3850cea148c07a8271150a291c111870b0ebe3cfc1788ef712fd09c633a82ad0c2a09f481e814f1e7e0bc44a98ef714921d5207ac6750a460cdc11383850b2241c41908069029e2a1470b82710c0210bc07a82230e161d7c1fa859281eb10bc4e1895d0b0603d22c9cef7129116461c28615055a28d2291c3850c76148c5238591133e25ac12e82190b061c9c3ae80cb04ce2d622c8ca470aff19ac111454b8656164c1594523855a18544c78aad12a50fd63af85db1c5a152c34a43858afe2a5a057c591070a1aec39483f5015e148a2bfc30f0afd0d4e4b18a64846b0c2c21784ff1326189c197821904ba1dac3b3876f0d3e358432883530962153411a81710e61169e2c180dc879b0f041398a65058e1da43b386ab1ac212c42d3829302de3eca00cc0ab015a159c00c806b079915fe4b78a97153228ec2e785830afd19d618884c10ce919ee18d8d588cf3428c7ce85208ceb0c44261867513d6282c4fb85950c4e1d9c6b0822313fd19d618884c303510aae2ca815707820aaa32dc31b0dad18ae0028a6c88df0c94237455789820c42156c42f055911be2e7855685570bdc3158f670cb5002e237832900161cf469e82aa8ce710bc4ed467197ee351c76a41598d820562335c30f0cd519be11181e313e5155e13c85570fad19ae385875f1da913ee27d866e8cd3173c18a4615861e15822bfc5951c71155e68c8e1108d61acc15d4311916e013e02784cb009e0c442ab857f21020b0c5448a75147a10bc3008b6b0446276406287068aff013c1888557067640244d282671fd9155e335804e862b22c418a42ab855641b218ac15720460bf2188c669009d02e62c480b885fb183c3aa8d8302ae12d4259855f0b5a1852027c04f116d03d62ed83150c1e03d43aa855920c5013e0278aa481730ddc2f4903e809f15fc338804f0632054405c86411bb502ce06480b2817315fc027867106323cfc4d28267093a25cc1858bb7013e42ac4c5404f94ea15fc33889d912e60c44027858b017225b47648009878e002205cc97306222a2431387690d6a27b419682fd1d760b1c4a18121034a0cdc05c404f951210bc50c8a67077e1a6c81d855712da3b2402790448ce329d455189730b060c5c544842f14ce1f4a2bfca01066215fa337c15712590b662dc82d88cd7132c51e8a75151210bc5008157078212dc27dc70d1b4e13ea334ca7515462a244b985cf132e1d546c18223099628f2332c0510231198e2e78d311da905fe0bf8cda8227044c595465b86523f046aa464d8b92193205acd370169124e2498a268cb304d40e48bee8cab3aa44864653837a35da326c21305dd16ce7178d7685b316cc2e385c505b1191624984911389100e0a4904f0221091e201824686930d24629460d885e1ab21bfc38106fe01d47fa460b8922227a1ecc0e3203a39241ec446d99d630842368ce68c0710bc1e08f8a8bf716ec22e417f98ea05fc5e845f593c221e446382ff110917ae03787368627252c18989b68bc7337c66e84d918cd17860cf90088b87305c636846d18e1144650d849114a1126e24d85108b6b335c63184d919a91076039841c86930d241a38c4a8b5706a4505458d9c7e22122bfc1a9140515e65128409148d0d2e1a58c5a8ae322942b6c04d111115ae1948275173633e22b2ca0106522a921a5c34b19290e6600183a107322e22193c61305d618420acc32702b115866b18d670c211556533871084a3) (q (ReplayFast.packedGroup 6 0x182416e9011206e3434758858b00de01ac7838439047a185c317862d026508f62c5861b1f4608f46e883ea8873190400743478b6a3c0c1a385e286f7190c1bd8069858601a21bdc64303de404400c82dd001206d434041ef83de00240da84fe83df00643048009036a110c0f743758a02140c29f8641173e14dc59742439e92095c104c26f001d07be00481b50032090c220813b1a5a120c7d68f9d00e601c426c83751f621b5c81485690d0e190431982e708723e841de8057041241640f7830b06f51366321817e84870064304800905ba0c8426c85050c5a186430b862f0267040c12181328a0b0b7426c8009036a428c6968fad1f3a01cc2f2861b1aba158c20e85bb0c6d136600481b50c82428c69684830a82003a221cfbf05b23eb41b9cb611655060e7d690a280330c6c2218009036a136400c8183205204740bb418389b20c6c2218009036a19940bb4019863600642218009036a190c6328c3d1246060c1b944d98636110c00481b508a112c62f884ce892732242828c1e888700240b3434983560d221d9c62d0c5e0eca20ecfa30bca38ac718441180d6384a0eec073003d070e0e18d5303b90fbe499833111d90f9e7ba85f880130b0c00441078b164142028c10700a10f7e18d861e856f0adc643406980d232d21e5cdf118b900260048ccc830314745d8818117e50ea63328fa302390e4e243805708b907de02e81f686eb11446788592823b047c08e806b1ffd0d5e2088c1a85a332cc6198179177905f6196832b03522622083c10702fa309209ac433090d04ce3049098824704d40994001807a0002015c02b007a305a015cbf118e2305c015901f0cee048a0b7c4d9182205bc62042c78b1640da0e4c085014e40dc81482bc8267072432c813317c108d61968dcb0c4d05ce61c8bc302ea3022034c0691b91041e5f3817317d900260048107097a19020d9c32d14c1041e264800880a330c45ff816f18a5006617b85088013002413081ab0032041c0d94019801209840048051020e006426584d713fa3d0c66586451f4608d474e8cc680a303d40288107035606ce1618c5c830706ac7494051864200640838009031a06547698051136e0c9466841078032149c00c81070012132c26b818308363a740d582c6830706cc08381ab09ae00641688d9903060d5c2818501166214fc59643578366185c08384d71b32162c00486330c5e18b43038ec305860d2c3a683e702f5060e26b90290c8a060a168c1b3001218cc083801906ae0b442e385731b510b460d980090c0e18bc319858b05a20b0c1a5874d18a90b460d980090c0e0064083862f06ae185c31682cf09ae27f41ae84d71e8627f4168864519910d5e26b90290c8a129c66b42d185a20f7c22f41b39b3a041e004804f0c7203d200cc2c30012130c00c890b009d006600484c3009e132c00c8f4313fa06340c9818f032a041c0d98dab06ae037c0dd8073072636c46658bdb1986331c71d83ef09250d5e7f089fd062b301c61a8175177d06ce7f089fd0c5e0c54190835d01be06ec6d88357036611f21abc0df0b16181c287431593fa29ba083c009098627f400c8307020e18b47d183211969041e18a80090032130c0c6818f032a09447a186070642179416c82cf1b0a041c18d43158012130c4fe8307196a002400c84c308850b460448ffc859f050c709401980120064130c4c3009d006613080190356135c20d83cb058f31bc4fe8cc484c306ac2c84235883a403a00cc4cb001300644f18019001203d40d584d7060e09845398a870bb60c544fd863f064208d4632818d059d098600480f503560b1c130800901ea006416884d703560c1c31e8c65032a36646688ecb13650b46004832084c3002418e80f500320c1c0d58261058f3a0c848875e84c3135c54d8a0d02ae18fc632818d187902ce1958e96803302cc00c800913a6273c18785508167006405982ad13ad02ce00480f5003206ac4a382c680a30bdc18789b880330024183844b01e9002600486750032014468b82d1031602ca128c05b06e9060e2538c6081870bdc128407f84ea0ca441a8f38801300244f1800907522a1454c807f144a34043868d830ca21c4418381ab09be15e406189b106560d42061c3071a96096c1ab407f80122a140d580c314da135c35440098962274425889d7085e299c3648009130a0cbc0c18944801312c44eb8009137601fc68040098962275c21783a90b16002413089c0875306ac1d4855713aa27ec53983070a45155e1d489d113ee29c4183825087530ea44f183a914160ea418381ab0aad0ea625883a88b23424c67d45579532148e0ab83251e750ea64eb83a9136d030e061848b1d8d12c6183844b83560b1a1e5ced914690e760a78fb2870b0cc44ff42979dd61994279410d9fc2146a028c67501ea00642ab82f11c5601447d18d410ac615a414b8385021a0e745fb87690ece1aac6b083cb142a274453d8cf70b5a03ba1e5c59511960f344dd439d947e27040e88ccd1f2632021c2c96f1522275c85681d113460cdc6c082c318fd0a5e54c8a850c0210bc55584f913c6389c2ea8f72821b256408683cd127d04362ca88cb079a24f2028c0f500320bc42ab838500a20a5c5258a350856299c3768977021a270214bca2f07822fdc3b38d611cf212c2028ce2b00a20f2c1ce83cb1472) (ReplayFast.packedGroup 6 0xe1454c40ff89ae12f407a40b581ee25d2005c157001502ae002890e815302a4452406d815a08cc0368ee3015602b4127801b016903262ca889c80ff0bcc03f40958b2e0fd2005c2f9001501ee19582b280ab0bcc2b5404b9c0e05a201dc72d0aa608a201cc0c9034100be294817680531774169400382ea05bc7e98b99173a000c6de80030a02141c7da8f3303ae044a001cb2b005205bc2df805501060b6462c8469009601241cc80450076011c01c8003005e2c145a38b87173204c40fd83590a3e0e24324405580520174030816f037212bc03d402982ea05bc001802f06d22cac01480950372051c07f8b990742040423e8055076e3dc40718fb908d201dc58a81f508f62c1401e81311c1a0ff2080c1750202048c80e811a824713bc5ce411b82ea02540dc80ff1732044c5a48b6c8227000c1b48e23023504060ba809503722e3407f8b99165605bc00185010a06044c1d6812308120f4456481011dc607ac09486e48247063c5cc411395422e6207fc5010a063f4204ac17502de000c1b482bd1cfa048c0a68077076e11f40b785030a0239f472b8b99012a2e340018113111a0db420483d1113203fc564414d829a2db2089c16f057a2cac089847103d700ac583417582de2e4c50d85bf05b2048e0918fd3173101ee7bb804b0092011c022850317322d1c5c3868300f505be0ba839709d205d40b784e5072d05be2df82d900060da423e85030a0214fc5c68b9902de063c1e882651591063e2818501143e14cc511417582ea13945ce411382263cac1b94175973a140c280853f173216fc16c8123137a18ea0b7c5030a0214fc2df82d900062e4c5cc8af1088e048a099c1250622241a095c45710be0be442b41238a02140c4f2411b8a02393c4bc410180060da407b847d1f6d03fe771844e81b7135c25e867481af00240d840bf8b46097a05bc06100b6109204ac12514b5020e009805d023501ee28f8828805701ec015818f036900ae03d808302863f9c015807b0032366405b40838056140403d85c70a0e006404a873b010502562dc85c50b8e16fc0a88d990129020e0418fb503ad02560da82510326025205bcac9162a05d457882a116d901ee01585010a0614fc5cc8fc51541012e0308b428057012c01581b51f6a01ec26480b680f700ac0da81951f6a3fac128801902a239ac03d829b1eb2050c36980bf09963334321862d063207241f18cb9198a0c941b240bf80563ed405bce6b0c82333203dc02b1f6a39ac0da804f1e8606546cc807b016e037c7758e490956162c287862f1f463b1466540b780563ed47358d9906b901ee0158fb51cd606d40278f43032a36643208ccb00f6037c7758e4909563e8c495851080f700ac3208d991f6a39ac18a402b8056012e3028db6805700640f782430056159c02581010c5a18cc05d829b1d6a03fa025c1ef020218cc316802b0ace090c00c815101760a8414d82a50b96012c26580ff0266099c06d8cb1016e02fa025c01903de0404121802b0ace02ec14d82a10c66012c30c8567099e0ffc12381328097159c18f84ab1a5e15a402581328057090c0f7801902a201ec06b802b04fa0c6415b847508fe0fdc31e875120e218b411681eb03ee018402f805b00ba387405d402b81ae01ec12181ef00320c7c30c81010c5e18b4264802b0b9209fc140829b01760f6424b8089014e01bc02d806b046207642cc8936805707bc18f81010c66090c00c807b099218b4317861901ae054423a847f035e12041f580ff07b21d340448f03014e01ac7fc84f513020a7c01540ff82a202ec1508ff90a8204ca06bc07b03de00640a8843301ae09f418c83f281af006403d81ef063e186407f86410866054431781af092e022413f82810536035c1b88e59014d03fe0f7801900f610cc121815101760a6c0d7864080f707bc00c807b0632190a015c16f005607f4624402b824605bc2e1802a80f701ec0f7831f0c32090c00c8151020218bc316909501fe0d1c044812b014d0d1e0f78101048601ec84a8fa70175040632081ee80f707bc18f8619048600640a8810109a218bc316863300f60a847fc806b0a82143c099407b83de0c7c26886330c5e04042538619048602ec044874d014e01ec780834c820307bc18f861904860064268862f0c5a0404150829b08a6133c62a83d91b26125a080c0bb07b2125c04480a71ce6361c037805b04ae17ac26783e10ca60d6c0808404848707bc00c815104860c6430c83b30c810b267a7904a8487190c0f7412b80d604aa0f7c1ef0032090c27941f7890e07dc7fc42b7890a12040a041ef803207bc121c2a1199908f67a48f37048504be774812e83df07bc85190111a1a3c0400741ef833e39920f6c2b7183907262298ff8826707b40b84051829a3d24164401980a215cc2e381ef0032072411e82ef0c6604ca11ec00306d240dc758847c826704cc02841c980a20b0c5ba4133801206d41ba405183de0024099823d039206d41618051023b1994814811c839308f40f780190c120dec1a383a90c2e1864317862d011207221a3c37b001208f400c81b5026607bc30483470c3218bc04480a71e0e26021bdc23d03de19041d48347801206d409982c3079508f6321909c83931044053413383de0dec1638009036a00640998cf10c423f34758901103920d1c1f54133836a))) (q (ReplayFast.packedGroup 6 0x2482088c133022212ec31c89f9022218e409984d708d219d44774133897627dc6fd89fe82230f3c08888ed09860cf42658dab140e28041b289eb049227fa088c111026627dc26488ef036a059c26283cf00460fac0b88365027105c643f802b08b104e616a89fe82230444099c4bb0986239a088c9f70992131449085811cf61d743aa875f0dba360c32788e911c60efc20484b505822172011c4c902ce008a076c2971de9039e0998a1b0c15015640c881d1396298c02a89f4817f132442e407f8ade18c423c40558ba20ca4179827500fe015417d80e7106a02fc09c86c90e86073c1a78c9b01a214e432b40c18e0a18e400c40bf84ea0ca417988fb01d902de53f86a68107145c03cc76914c9002e00582c880ef002c32640618016100a02fc00b02210176005836680b7002c1ea4049801606e2023c00b0481011600582168087002c1094037801607fa01ac00b03c9009600581d8802f002c0de401580160092009c00b00ed004621d81a0801701143da800b099600dc01a80130022005400b82d3101d002e0058037006a0d02005c7b5006e02dc041800b00b60124023804300be0cf4266826f017d00de01a81a30f6900d602f805b006e09a401a82d9195500de3da80b70106011c03c80370999011605b8250806b00d405b8640806b02dc02e805b037618b43da87910012020c05b830300ba016c0088043008a017c0309095050e01e40a080a704d20b640058791093200d478140b78f2202dc060800901fe178406d40c19bd202de26b80830f220a6c3da40838f6a12f404184c90f69020e320879100561e44128821902fd002e02e805b018206ec0b880c1016e162c005805b00c2108c3028791002600441fd84c702ca008c04181ef0175030600584e902e2016c024804500c2138c25c80c10a85002e3da817100161e4402e805b049e08ec0dd81a380ba016c021804500be018414381a284771e440058171049e002411d82618c8223d2127c00909ae402433a423b8f6a130c02d80610996108a0b8c1710f2203fc3da417180b60184211830f00b6002c023804300be18fc137824f195608ec3ed400b801637a40cf800b801613ac128800b84da05c43c8805d00b6017c030830904c2107c187830d0f361ee43d3800b0f750c3e26587b484c3135c209830f0f6a1e442648260861f1e4402e805b00be018418687b90f4e1eec30a879e861b03fc3c8430980ba1e44136805b00be01841fb8e1d0a4109b60b8826d0f6a036c05b8fcd130509b60b8805d0026046418d81770f2105c63c8805b0022017c3da833704da029c16c81708607013c49042fd8aaa136a16cc7c904ba1f6a03cc33900f10a662be829885a7213c42487f70f6a132419e882d15021f6a03cc07906c2063a168c2670d9e32aa0d7c31b10de22cc4428063117a180413c871f035e13e42e886bf0bda22aa167c25d10dd0b1e345899c856f162428a429988560efc37941978cca3152011c29900460adc01581968533179464580238bca17c416790291f62008c736855d058d008e2f284c5059e187c26981af0be20adc21984a30bca3ec481486050532008c0fb84648533018c0da845102ee2484119829906910b3e01582b7035e018c18d41db8f22076a163c43307250ade19982a780322172138c2bd1241088618c8e50843f16c42fd421b9bea32aa10cc05d00b6018402f8e1c83830a24004413f83c6097410c813e8367168431b41a183420592051c0a306a104be0978660835f10cc2f281ae82b3049403dc81502b227c403d8a610366241c450833b0012086c02741b392c2297c18681b3132a097439387610ca209c203dc907056e05644f8827d02a2241c0d989950b2e2054188821f14be0c6419a8d5514a61d9c6b0807b044217cc0a780d3028207042138d71096e0f04515407b8366265419a85971aaa1dac3518a5d00f6258210fc96103662ab44ca40f9814a03e419941b3836622840048906836705644f8827d0366298416d802b114106ce0ac89f1043e189431e8907066e06cc671421f82b227c4840822482b305641988a6082b30af448340cb85f2087c15385a50b52032c0ac421b8be2086a15ec4c906210ade00488a085370a6c07a42b38da21a12126c3090bb609341a785491d321b2a14ec9a5057e10244ac825d132106560048195031a3a1406d8eeb1c4a0b4214bc29d0bca139430f82b30632186c7d1829709ce19e214bc2c7052d0ace14e849f09ae19d4272816712360e5462142a182ae310a14ec5e509ca187c6fe849f116622ac43788bd0ba2024e27c842f0c020bc4049888506323e1c43c4093885e024a14dc009066619d2140c9ab0a6626b213fc8c91146119c4594265864a22220f5c43d03d5097e0a88f0c8497028c80042478b0a21ba121c3191bc2346c07c8ee084630e0c43e42298b9e35d20fec15711dd000e00182b68387000c0e141c9800607220fdc003059d07de0018e1283eb000c14e403f800600fa0f7c0030a1d07ae001853c820b000c08241b98006092a0b6c00302d906be00181ae806b000c01a41a1800640320c7c0031b15050600181408113000c04441038006040a0bac0031d6905be0018ee680a7000c0294169800615da0a6c0030b9504c60a780a082530c3c2ec8e4682470c0c17e411b9a7a2faa03ec07d001d044e0d488f08203) (q (ReplayFast.packedGroup 6 0x352412c8205000a1c7410d400580c218cc317806b1a92150426180390c660184317806b1a920014808806e80d700e431982670695018601c8061097e405c03580bd09860014037c85d1a5a05ea030c039098602f410d4039800a0b0a01ace7504b1001601a84c3046609f431981510c72181c26b84e509d212fc31684bb0c5e040c00284791aba05940f58975010a10fc0308091011609642a0820504de01bc1c680391e02023201cc10302ca02146ea81c917b233246628c1b177a32f466083d100710246133885d20d212646ea8c9480c3157407e808c800b18b40a0842702a2181c08184e9029e02441158043002a0d7c2058004806b18cc11984c3006a02ac17180911e5203dc0308f011a1a110442e40ab88f20a7c05540358c66089c2d08d8103a640d415284bb02a21394316814103d600d422f8513031d08ce26186331d0a09f4697826710ba41a46b640ab84ce41a464a40058c72189405580051422173c1548a568437315442e4211836a00240c5d00903160cca105cc37206e2f020ebcd1b03ad07c60f882431b0d081e2c583aa8407075c12f405d8aea08b4115805c824f081c101812684130844105417d82fa0b0a0bbc31f19b504761968264820f1574279406980d2082408380090436059c18d8d59023a13b40bb421b801201a4104858b02da235c85588d08413002446f8307079a002447f40698012189431d832100d105a61998169032f065c0da41c1801221e2097c12f03820fe20d8c20903623332104c0091e4906c600481b080d301a442e41ff88be10d47e341f7809a26d20dcc1b9144107c66ff83770b12361c1f483b91e9506be6b78066830736cc0c141a5885e299c3aa86130a92153481d41a384ce086a0c1c52f205e14aa086c1830a42060c018810c8307162c310803105ba060c8088d0d1e0e003a0c1c0310305046601881a2812f0f3c0188097034a046404b81a52146025c0d281af0a4100862f280310c0a07dc01083b1043d06be0188d2d00d601c424183cf012e06940d780091cca08220d7c0310dae06bc2c98450835f00c481b83a902ed046681b810d875213ca076c03101da13da04bc119012e31d40d78031001206d408680310dae065c18d41af98ea04640188009013e0f3c0d78e2b19fe0e044bc8e0f034506be01884dd001238ac0c9c1b519fe0a5c2d94119879e08fc63a40218062046408f8021086e1072018cb65063200c40c988ec80630cc40d7817d16ca0c640188167054100c601884d716ca0c6433a84c90b5506be01884d716ca0c640d7891b0cea132454c41af8c4a2d9418c8100832700c45b2831901b505f60188b650632076c2c6403196ca0c64018802b0b1900c65b2802b006203ee033806d867a2172033c26703e232aa018cb650632260c01881af00da15046cd823301f6428c0be83f100ce37442b2823712e505f64c18a19032606ba036c03116ca0c640be81af02a2186c2b4856316ca0c644c1806d04aa3d8c29090a3011611120f8c2cf10e905f60be8ce2835f2d9418c858d006300c4128419396ca135c015403182a2186c2b4856316ca0c644c18e2b1b56132c15e84c9083600ac0d78dd103fe3ed40c984011cd607c443a8031110906be0d784a684a32d94015885c804712ec011424f8c72248209bc5dd026d030684080c0849b0cb412640b98c1202e2124c4c30579002e2c5800a8093009402441ed83da124a03ac3771b0e16247cf8044808f01d4250804681af159c06b40d9872a246a06bc24901b2035a0a1c3571971035e12480d71516114206bc4ff01ae092206cc14316ed035e0a180d901ad07f60fe891c849302ec28d81931e4a02ea0aec00902ba0c6a0d8cf070361091e01283e484870ee420a8012848316242f483771f3e37fc6928d9284773f5449042198676217210bc4c91155084e0a7809283ff34fc072c26701ca08146bd41fb8c7223220f2c4cb10b9076e261885c83b323240e7c009126506e60dc85df039e2294448887303a2023c39286af060a3c820e7c009037223e448880091a3a234a0dcc87b0012238209bc42b06da058409b8448832f065c2768fa2832f10fc0498cff0666179414b8605032e07ec0a181190b760084276841c832f3bac21f8093066641341ae885c82d30b0c42e8197130102e621b82850299024e03d819901260ccc004409381260cec46440939a260c6400488b311920cec03b87510632002443788790baa02e42c384c9117a024c45540b98632002443c85e5099622741e0886f05e218147b288b702d2230c38c88bd084202e428b8369111e1b6c123840907a505a600484cb113a166c69484c905be22ac0b4849103b60f744474199866600244378879065a42b41bc887480f7068c199807b0346243445183191e7e2664197826712ca0974185819f193101ee0e78d830e2224340d1831902a229b40dc833b00f63a1423c88a303323b145e441cf921a068c18c8a5714da0cec2658e85073a28ba0d1c1a3114502fe05f889e837b229400489108377127418586c4837318e447a833b048505b61e3816c8347002448641a18ba617542e889c882ff25a44b788cb12a105c600488b28273015c6008e368223044426488ec8223044426588ec822327ac4fb81110e26358409c4111822212442048a9309c104e668089fe8223044413841338622) (ReplayFast.packedGroup 6 0x6a464d88890e8a024c6b0814f096900ce00786a8805b179421f8289003a002445a8601001e175416181a904e6222404980331aa2230427c803b118a21cc18281d1005a398463d88ad084e17cc082403b851200740048d511182003c2998641199d00ce144801d001206a4444843f0126053c13988b50baa072c01988c510e60c1438c829111821a9c6ff8d830ec62242019c01d0512002400788b7039609cc2ea828910e636cc18282910d561abc366874f1cde33ec43a89a7115900b630085d5085e16bc32e86af0e8603bc67d8a9e803b0a2400e4029801e22da010c64119b50076153800f803a076c007401d806600c400e80091235007600e80330062025c016401d8066260c0048021122600cc7d1811913060072010c0331f4604644c18009003a0e52007c07901060154007802100d221e4019858b0ab62214033816d14962272007c02100f201ac014800f0076020c02b8033011a336c43c81a100e201ea046c079058501ee0be8c06801f00ec007807900663f84076407196e60a2c147904718fe1d141bf8cbf0bf101ae01480790066002466d830b060e2332010c03b004100a603c831b05e2015c03c803b0342020c300807b085600a4035887910ce222c0e884f91ee501ae0148079005b002447b40298066025c02b88bd00f200ec43c808300f60efc178805509ae15f41b680290e121c1c33386dd0de200b4682850d07a60f5c09b8779074a14ec0678a4b1ba500a603c803b10f2020c03d84d710de21745f58c8f06da15f41df842b03a2023c0ad80290e46027404c86df0dea0f4c0b083a30216103c159815c807700cc36b807900760c6a02ac07903b100ee007807900ae00cc21f829700d637ac049400f80f2076403c800f0bca01540388879010601ec21585cd00ae00cc8508ccd1f263204146803a80e3003c2f2805500f601e401990a5010600cc04b8079001201a446d405580f200cc02b800f0bca19ec72f805500e2339202ac0550372279c2ad89ba80e301541b681d913ba156c502400f8066003c03c80711f5a36bc1d4811f1fc2057c260852110b901c602b8079001e06840198daf080e020c038848909e2023403d901d0cf2223c14c88bc811b01e401983de80ab01540de407180ae00cc6d7800f1cbe00cc42a802180660462007c0331b5e015c14b800f03fe1182007c2970066187c6d78079004213ac038815f028a0e1c260865b001e39940b44083806600c404a808300ae01ac0468a5680d700cc14b8fa300d613da046c8b3013600cc66d831b087e0074046409b81362504183886881370c2c182887880d700cc36b831b00d6065a046c033011902560198083012a023604688b2812b13ac01980311ab23e8c18d810d1165007600e810c811b025c479408382e201e6019803080af38ac019c05701b600cc02b80050225015e01981fb00ae0c640048005126501ae26e819280af00cc0fd8005039e00cc0fd800500d625fc81481bb144900ce02b8fb1006625e4041894b00f20dbc49c86290ed202344a2815107560ccc22d856305ae416404a817e811b00cc02b808300f224e43148769065e0dbc7d889790ba20f9c35a832f0bfe026c75d846b12d212f446840799f6225e4046894500f214c40a58c9a80f301e4139832d1dfe25ec2e885ff0d6a1c3c04d82bb156217e42358bcc811b252c79f88d080af015c01986190756252c041c0050351015e02b8009006621ba02bc8d10067059402b82f10c2e186418c808d0066020c46f403391be24a405b8032811b00240e090ad10ea02343558517006622f2046c32d0d9a1da40748d5504b6352c064405782ca3ec402b815107560ccc804845b0ac6023404a819f20120ccc191814f1a161d9c6b088f7122a183448d409580ca17cc0d380d2811b059402b900906463ec40628aa9012a163c2d4813f011a26aa062c16500ae4024191815108b63bfc497818b1e7e099c4d688c3093a097410a409582ca015c80483231f622aa45ae8d730ed61a8c2a58281011b3cfc49440579f620b0c196808d00ae05dc4ee8eff13bd02362e885d513b9015e26b8057011a42b407e408d930a1fa47ee87e50c52165c04a90ab0ed61da43b7808d03c21a8c3878651048a17dc1aa80c7074e092a02bcfb1018a0b0c0b282270b3e015c2d885b7034e0b9c19b88df060a31ec0e88928818b13e45bd830513b9015e0b2845b0586031403d805709123e5a02bc05702ee26ea02bcfb100ae17cc6858f970ed6123433389d1011e29ea02bc6230ad2158c7d880570bce2da2062c16508b60a5c31185690ac63ec42ff817b00ae0ef422e8bf9084e053c68587690ece03146b089bb0d5a275a02bc0570272079c297417b8b7a087c1738057066e342c3b486b50e1e17dc298852d03be2ac446f4177860a32ca0b2c00501b60fba0a5ca7f0e8503f643a800911ad03e618c8de101f100760d8814b087e3f840048cff1c5621541be801d1aba3ff428d40d1830a089205ec8ed009a2432055c63b000a190a048c49b02ed023619683e680df0b1c655406b800a18aa01cc3630721001631c80390009000626b800080c30be42e7873e8073130c01c400185f2173c13c832508de1f5c70886b30d961d1415d8351069e17dc0688201074e000201cc93108de3712002c4c311da13b403080390c66130c317806b044e)))) (q (q (ReplayFast.packedGroup 6 0x4f40d880031d160d0c6714023800e02aa00ec19d1d1100462f48054801f001c048400b800e18fc0d140078022002c199800b003a0b94003801104fa0c640078605033e3e442688de1068a168c0138175004602940148203016a08240938252804f002c07c8010803b001c008800b001e0982003c01100160c640a88185000e15a4021861d0c5a0502003c00b00220c6400380c104ce009c24e801d08f20cec8348214805300440058319029203ac10681d6804f002c10380108047003c0e3401d801601e4003400b801e002c0da801d0992003c013401d800e003c00581b506223fac00881510c0a3cf40178d99005613340118195205218b4317816f003a3b140148172803b037c00e402f801e002c0da84cb004f1904011c00f000e06d400881510056376c0ca400b800e003c01580070046059c0078027006609c426580310a82406c20b84c9095a00bc23b85b501ee002c007806a8063001c0118027042a00c481480330046059c2648029001e001c0198271094e3b140d58c60806300c401181670066132c0078271029e00440a886050052132401b800f0836001c14e8fbd057e0b1c1058c6f07b600ea01bc5a1006e05ac3168102806f0cf40454033801e19040148cda804f009c008844d010a3434780805e8047008c133803d0066168401b80e1003900de01e8451000d00c60188010806700440a88007001e19046ed84fc80533b3c0034023804632ac0198029009d00ce003802303563142014c00f057a018a011c0070046159c00780371296280412e80290066261a01bc0110062001c0118567006e01040148fbd006700cc06c4037801e2a2402782bd006d00ce008803102a2001c00780330c81013e007824f0c8100ce19e8faf0056188a011c007004600f422a40238066252c00780230066280412e89870c82001c0d5830b0176004419e803d0692319c5d682a3045e311a019c0070046003c17b8033057a06ac0208fbd067a00f41928c5e80830a54003403d800e003c0154037800e003c0ab8029009e2a9415584c7147900a613580068047003c11d800701b230aa00ec605015a029c2c580888023003c00c80078022008c00e88a5000e02fa011c03d004600744644023800e22ac21985f10282008a00ec03d0c4a003c32080308023001c455885d006e007443c85d3001e286c014858b087e0044753823109963e5c2b84011806e007443c8029087e00cc2658011046100de459800f058a22da008c5f102a2162c302831904fa06bc03f8141006e1324008402980520074020892480d31904168404d84ce01ba014c06d005200f4041807100d201ec046804d140d02360078a1b031242143b28a77098a161c51f407b800e22aa038c06d007a01ec21f80710ae1020e036803d00f6001c038856d1156020c264833f009a0442041c1891b5501ee31282af023a01c6144804080db01a400e800f087e10b40fb80310312066c4484069803a0102031c00f00d1010621f800f01a221e2003c007003a21e41919009075d00fe19688c8807b007443c40079166003c234803d008201b400e887900c6001c2538257007e0edc0f28422807f40a42c586050c5e18b401f81ef0861001e0078007116e124466f406d8082223c00788b71a02360c38884911c86136c11d84cb06d50106019803d800e003c45b8469092233847a1823c800f21bc03688b3085e003c45b8eb90e163404685878b10ba1dbc32887670d7a1be401e8625111e162c2a782f1073e01042458e9f1caa33bc2548beb0e560bf40d680f10abe0f0c1e2807107360b3419b83ab1b72001c43a8879039a078413b81be8083003c036862511663ae43858d01111e162c2a782f11a1621743b386bd008201c416e819880e3157c6a18884808301b4312800f11663ae43858d01111e162c2a782f110ba342c3b386bd1f32053c0498885043a350a01ec041007a11ca036c071116a21a4036887504ba217419d8f69110501c6038814f00f6020c00e887906660d02041c07100f6053c00e8879010608841c74083866e3b7203dc63301f501c621784b30e1a369c038807b10e6396c444407b80f60cf4319806680f7003c11d8633185901c610c842f00e1014e02981c5029901e6007821080e322cc15a88c880d70d9417a897307162542034c641195500ee007809f0356255a016cdcf167e333200ec01d005a132c14480090076225c26488950c0200b4007801d057a33ec248842f0e8a35843958559021d00ee016800f003a0af401d84c900d633ec3a28d6100d20074144817080d700741448009115501a61e08beb04263e6201dc03b05120074004888480770a2400e8009001e00ec45b40558dd221c40c1403b84ea00b4144801d0012015467d87450e861af4358873310ea0cf416183250076377409081df028501560168289003a002410b403b864a0aea016c1a905120074004802d0076015402bc4c701910156144801d0012003c45b802d0baa22ac2488f9680770a2400e8009001e22dc01685d500aa286c01d849101ce22044538627012609cc3b4814f046a1aac0c8812f142a197c149403b801e0a2400e8009005a015450d88850076131c00e40559a9a33e201dc289003a003c04982c3005a3e444958033801e1902016c289003a00240548289003a002445a843f006622441df802d0a62) (q (ReplayFast.packedGroup 6 0x360078e8680070004001800d0002417400b80010bb2004c47689ff0996184408d89ea8027005c009814f00360cec01a801d04fa0bbc2b780230c6d007600480010bb218443aa8d83099622cc2158cf51139006e00b891b087e0004001842b0caa1d546c18cf511fe21741da84c51229005e009814f0002176430887551b0633b400d80170006135c5328068802f33b400b80a100122994464401b8002176447689ff141610ac67a8cfd13d6131c4fb401794fe24ca009c0010bb2005c308875519da004c5328a988027000400180131235005e00085d90d2e1842009c4c914e21d5c0d588b280070494009885d0006217400081291229005642e800112660ab448d4013824a000421f80130986022413f4013824a12ec092808f087e0004048800120ba3b543b086510eb61c3c2ec878f0f1600fc07485f90bee0184051849520f1004625a877d078228d2007c0170026003c3748dff041e0ddc00880cd08be12942148045009500466ff80110dd2005c1bb842908bd004600a800f0026004200ace09078e004c3748dff041e09042ce8014802f006c6ff86e9041e00742a2859d1c120f1c00980158002070c3048607002e005200dc00f00261ba46ff820f003600742a28011899a17bc2cd8010803b1ba46ff820f0026077200dc6e91bfe083c009800f03ba1ba46ff820f06ee151400d821f028e007a00dc6e91bfe083c0ea801b06ee0044025850b0832029a00cd05d0001005e18982ff06022512009c6e903a637fc10783770b12006429a845f0b8210dc00b83bb004a361c1f480e3010e004c21484a51a1e36c200cc6e903a637fc10785e9022a045c012807503e1003e3748dff041e0ddc2c485e9001e006413e81d300ca09042a2842905620f241dc8f1b00ba016c1528247010a0bb200cc00f08661ba46ff820f06ee17a400c8463003a17cc0ee8544803b0ddc21985e90032118c09d86091bfe385405c814d026a01cc14182b70a4a012200cc60908661ba46ff820f0bd210a42f98e35029900560148020801f37fc37485e906ee382c00780150912020c2988663000100562198463002a181c2f88052802b00642c6400f801e10cc3748dff041e151402c8046801f003c37484330be607d429a400f9c16181c005c07b001d000600a806f006e01b40d58001007a01ec061803b004e0024196800b066e02840c68c68800300042648026802b000425e802680030154028802700be00f4036833b000201bc265804f006e0f0401a8009044606ac018815102821c243868d830ca21c44768802f017201dc21a804302c600546af80410b42007405781e90065017e312805f001601441138027066e017c037862500f60cb426685a31a96039463481ab00d9017e01384d7011201b2003c62520ba001a01ccd950b1e1d9c71c802d030d001e00380628057417476a4007800e008c0404007800e12fc0038039097601c447f806b00be13ec42e4005898a0012003c02b02ce2174003808b036a01fc03c8c26805700ac0334095a0ba00b42a340938b360012048d05d0b9e0244308875b0e1e024c0448095055a119c48240959b12295a049c09100060562048d05d0895023e26b88c9126612f4044407d8e1a1d841934067804635ba030d05d117d0146011800e809b0be46f280cb204e1b0c38582ea801b11bc006403986720002006c7d70b9e0be419282791c22368403086b30d960aec15c8351069e03cc00681ad03f219fc8138262805b35843258326800b008c00084b10c6d00060028039036600b4261804d087e009c00088ec809b001401c81b3005a130c05e40398986246c0028dab097612fc46b892f11fe19bc48a40358c6a00b601584bf000a16f40168d2f098600e402684d5006901365dd807c806b089c2d085ef006a352201cc02b005a130c2de8d2f044e168425f85ef1e02405c26a8fa904b100b6015800500720134766802c8073013401c89cc809b00ac0028cab20d200e6261802b8be204cc31685f1007200ac02684a7011d013631685f1009a0144666404d8c5a01342f785f1043e3d143a48fa708d900e631686350bde17c42de85b105b60b9c7d082e9025a07cc11681ed00a23c0478480671e8a00e46cc80f700b610946e8406799b636647248f230302019a047c0e719d501362f8804d0b7a0b6c04782491b8a00ac45b408f8be201342de82db09ae17c401588aa809b008c02640818102427a003c00703f9023600380fe8117001c0954089800e03d2041c0070be902060038df480ff001c491407b800e18fa03cc007063d01c6003891680df001c551406d800e231a035c0071239018e003893480bf001c4774055800e2a0a027c0071489010600389ae807b001c559403b800e282201bc007152d00ce0038aae8063001c4be402f800e29aa014c0070639009e00389308007001c05584bd097612e4001891f11fa001c48e8671062e233a001c007097a000c0a784bb0972009c49a83531201009e25d84b9097a009c38b870b0ebe3be4468402792060f0425a870b0ebe3be44694003800611a46108027005211a425e80031842310c07880d717be020425d8c75018e3f6c33e866d016208e41a28ce3065e2362014c4bd01be34ac6664027988603c426b85210a362f4427584e702f233a46758cdb0746334c21f8e771999000e25e81070976) (ReplayFast.packedGroup 4 0xc4868433001a23fc2b089330be2001404985a1125e235c0f1804d065623b46ee814111bd00362628a651265001e0008013001a245442e80071266069418b88d0800f003448a892110ba0004009842f0f5e1ecc001890d0bfa001c7ea82cb00fa00b447b86a10e26003c5e484df1252123c2bd85d71c9a03743aa8d8309661cac468815302aa157c1e180d5081a1b9c13d8646801b0004028801b067600d400984cb20ba007400f800d0c261d546c18011029e01dc0a08013000221e4455851911390036000800d1d41007e00188a2803b000482e833b006a132c00980030012050400e8a4f145e169c4b2401d884e004c0008077029e12cc385875f1cd20034170401b8026000400d88c9150a002482e82cb002e15ec2eb8e4d02461d545058d830efa04c4034401b802600041968094802f000c5368a25001e2aaa009c01b14e2004c54480010b9e00644f78016802700042e7905d00261d546768a651532130c48d401b9236007454c832d0002417400d800314ae25bc2c1801f0046275c03282291529008e00e8a99003600042ed824d0dc6096c6a58a3a803f25bc54c8001155a268a00ec01b0006295c21985f1028205c200dc1010992246a009c00314ae0004611860f1522160400940178006295c0008c231d7e2a44009c00f142d))) (q (ReplayFast.packedGroup 3 0x228c30a8a6c800f0fb426b8013000212f404488c9019235ac313905d111e1d9c007864b184622f2002c007000a132400380050026000c000800914da00642b084c7145d00260038005001600244648009000200ac3aa8ced00ae189a005c0010b9e001c002800b00ca0424006801105e200e4464401180024174010400d8212000482e827d00023b543ad87550ebe1c3c67686891b2a00042e78aa512fe01a40d585f7207a14cc0a781b7002d0016000801300320014476866910b900160038001002600640028323012a24cc2f8807d0ca2000c486843302820ce446f88d7047602ca002c001002600b43b3807d0d72) (q (ReplayFast.packedGroup 1 0x1426080038002001447f84bf000a000447f801509722452000c00310ba000400180050026185449984bb0afe2452001c0050986004c0018001000e) (ReplayFast.packedGroup 0 0x18001011a0012000c001113a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21759 : (runProg 6 (evenMask 217) (s21759,get4 s21759 0) p21759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h15 h27 h32 h46 h56 h60 h64 h78 h86 h91 h96 h109 h110 h111 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u28 := (R u60 (R u32 (R u27 Z1401 27) 32) 60)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have good : Claims4 f s21759 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4498 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z989 4),(R (R Z5568 u56 56) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u111 Z2021 111),(R Z7119 u28 28),(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u1 Z186 1),(R Z4817 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1271 121),(R (R Z5807 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2228 111),(R (R (R Z7563 u46 46) u64 64) u110 110),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3430⟩,⟨⟨(R u65 Z428 65),(R Z5010 u15 15),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1509,Z6210,Z1509,Z1509⟩,(R u121 (R u117 Z2538 117) 121),Z3732⟩,⟨⟨Z669,(R Z5192 u86 86),Z669,Z669⟩,⟨Z1764,(R (R Z6614 u46 46) u110 110),Z1764,Z1764⟩,(R u53 Z2761 53),(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4586,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1041 53),Z5697,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2080 u120 120),(R (R (R Z7289 u46 46) u64 64) u110 110),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R Z3208 u110 110)⟩,⟨⟨Z249,(R Z4861 u78 78),Z249,Z249⟩,⟨Z1326,(R (R Z5843 u56 56) u120 120),Z1326,Z1326⟩,⟨Z2270,Z7655,Z2270,Z2270⟩,Z3534⟩,⟨⟨Z493,(R (R (R Z5038 u15 15) u56 56) u120 120),Z493,Z493⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z6314,(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,(R Z2634 u59 59),Z3780⟩,⟨⟨(R u111 Z749 111),(R Z5286 u109 109),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u4 Z1834 4),(R Z6737 u28 28),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2847 117),(R Z4081 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4676,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1143,Z5741,Z1143,Z1143⟩,⟨Z2138,(R (R Z7388 u46 46) u110 110),Z2138,Z2138⟩,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨⟨Z332,(R Z4893 u78 78),Z332,Z332⟩,⟨(R (R Z1441 u91 91) u96 96),Z5990,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u111 Z2436 111),(R (R (R Z7714 u28 28) u46 46) u110 110),(R u111 Z2436 111),(R u111 Z2436 111)⟩,Z3594⟩,⟨⟨(R u68 Z581 68),(R (R Z5080 u86 86) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6406 u28 28),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R (R Z2714 u120 120) u124 124),Z3854⟩,⟨⟨(R u65 Z840 65),(R (R Z5369 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1885 53),Z6842,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2940 121),(R Z4150 u86 86)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4750 u15 15) u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 Z1196 32),Z5773,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2185 u110 110),Z7448,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3373⟩,⟨⟨(R u68 Z372 68),(R Z4951 u15 15),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1479,Z6094,Z1479,Z1479⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7790 u64 64),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3683⟩,⟨⟨Z637,(R Z5150 u86 86),Z637,Z637⟩,⟨(R u65 Z1698 65),(R Z6502 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2736 53),Z3879⟩,⟨⟨(R u27 Z922 27),(R (R Z5413 u56 56) u120 120),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R Z1971 u110 110),Z7038,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z2956 57),(R Z4282 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4526,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),(R (R Z5582 u56 56) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2032,Z7132,Z2032,Z2032⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z208 65),(R Z4825 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1288,(R (R (R Z5819 u56 56) u109 109) u120 120),Z1288,Z1288⟩,⟨Z2242,(R Z7604 u64 64),Z2242,Z2242⟩,Z3456⟩,⟨⟨Z440,(R Z5015 u15 15),Z440,Z440⟩,⟨(R u32 Z1513 32),Z6234,(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2560,Z3738⟩,⟨⟨Z733,Z5234,Z733,Z733⟩,⟨Z1789,Z6646,Z1789,Z1789⟩,(R u117 Z2785 117),(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4604,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5709 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2086 57),Z7302,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z277 u86 86),(R Z4871 u78 78),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1336,(R (R Z5853 u56 56) u120 120),Z1336,Z1336⟩,⟨(R Z2291 u124 124),(R (R Z7683 u46 46) u110 110),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3564⟩,⟨⟨Z541,(R (R (R Z5043 u15 15) u56 56) u120 120),Z541,Z541⟩,⟨(R u32 Z1557 32),Z6330,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2660,Z3789⟩,⟨⟨(R u32 Z772 32),Z5297,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u68 Z1848 68),Z6781,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2918 57),(R Z4094 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4696 u56 56) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1161,(R Z5753 u109 109),Z1161,Z1161⟩,⟨(R Z2157 u46 46),(R (R Z7407 u46 46) u110 110),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3323⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4900 u56 56) u78 78) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z6014 u46 46) u110 110),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u111 Z2446 111),(R (R (R Z7723 u28 28) u46 46) u110 110),(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3614⟩,⟨⟨(R u68 Z589 68),(R Z5087 u86 86),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1609 32),Z6442,(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R u53 Z2721 53),Z3861⟩,⟨⟨Z859,Z5376,Z859,Z859⟩,⟨(R u117 Z1903 117),(R Z6855 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2944 121),(R (R (R Z4176 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4760 u78 78) u86 86) u109 109),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R Z5779 u56 56) u120 120),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2189,(R Z7460 u64 64),Z2189,Z2189⟩,Z3384⟩,⟨⟨(R u68 Z379 68),(R (R Z4971 u15 15) u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1496,(R Z6126 u28 28),Z1496,Z1496⟩,⟨(R u111 Z2488 111),(R (R (R Z7839 u46 46) u64 64) u110 110),(R u111 Z2488 111),(R u111 Z2488 111)⟩,Z3692⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R (R Z5161 u56 56) u86 86) u120 120),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1712,(R Z6515 u28 28),Z1712,Z1712⟩,(R u117 Z2741 117),Z3883⟩,⟨⟨Z956,Z5533,Z956,Z956⟩,⟨(R Z1975 u110 110),(R (R Z7064 u46 46) u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2980 121),(R (R Z4299 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4546,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R (R Z5668 u56 56) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2056 u56 56),(R (R Z7163 u46 46) u110 110),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u65 Z218 65),(R Z4848 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1310 u28 28),(R (R (R Z5824 u56 56) u109 109) u120 120),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u60 Z2248 60),(R Z7635 u28 28),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3472⟩,⟨⟨Z464,(R Z5020 u15 15),Z464,Z464⟩,⟨Z1517,Z6254,Z1517,Z1517⟩,Z2585,Z3758⟩,⟨⟨Z739,(R (R Z5264 u56 56) u120 120),Z739,Z739⟩,⟨Z1815,(R Z6670 u64 64),Z1815,Z1815⟩,(R u53 Z2818 53),(R (R (R Z4036 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4622 u109 109),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1093,Z5716,Z1093,Z1093⟩,⟨(R u57 Z2102 57),(R Z7343 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3246⟩,⟨⟨(R Z302 u15 15),(R (R Z4877 u78 78) u109 109),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1340,(R (R Z5865 u56 56) u120 120),Z1340,Z1340⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7692 u28 28),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3572⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5052 u15 15) u56 56) u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u27 Z1566 27),Z6350,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2666,Z3823⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5309 u56 56) u120 120),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u68 Z1857 68),(R Z6792 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2930 121),(R (R (R Z4106 u15 15) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4718 u56 56) u120 120),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1177,Z5760,Z1177,Z1177⟩,⟨Z2166,(R (R Z7430 u46 46) u110 110),Z2166,Z2166⟩,Z3339⟩,⟨⟨(R u4 Z351 4),(R (R (R (R Z4917 u15 15) u56 56) u86 86) u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1464,Z6042,Z1464,Z1464⟩,⟨(R u111 (R Z2450 u109 109) 111),(R Z7740 u64 64),(R u111 (R Z2450 u109 109) 111),(R u111 (R Z2450 u109 109) 111)⟩,Z3620⟩,⟨⟨Z605,(R (R (R Z5134 u56 56) u86 86) u120 120),Z605,Z605⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z6470,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,(R u53 Z2726 53),Z3866⟩,⟨⟨Z882,(R (R Z5386 u56 56) u120 120),Z882,Z882⟩,⟨Z1937,(R (R (R Z6880 u46 46) u64 64) u110 110),Z1937,Z1937⟩,(R u60 (R u57 Z2948 57) 60),Z4198⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4766 u78 78) u86 86),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1235,(R (R (R Z5792 u56 56) u109 109) u120 120),Z1235,Z1235⟩,⟨(R (R Z2212 u47 47) u59 59),(R (R Z7479 u46 46) u110 110),(R (R Z2212 u47 47) u59 59),(R (R Z2212 u47 47) u59 59)⟩,Z3412⟩,⟨⟨(R u1 Z398 1),(R Z4978 u15 15),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1500,(R (R Z6154 u46 46) u110 110),Z1500,Z1500⟩,Z2498,Z3710⟩,⟨⟨Z654,(R (R Z5171 u86 86) u109 109),Z654,Z654⟩,⟨Z1743,(R Z6526 u28 28),Z1743,Z1743⟩,(R u117 Z2747 117),Z3950⟩,⟨⟨(R Z968 u91 91),Z5544,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1998 u47 47),(R (R Z7078 u46 46) u110 110),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 Z3037 121),Z4394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4573 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),(R (R Z5689 u56 56) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2071,(R Z7238 u28 28),Z2071,Z2071⟩,Z3199⟩,⟨⟨Z238,(R Z4853 u78 78),Z238,Z238⟩,⟨Z1317,(R (R (R Z5834 u56 56) u109 109) u120 120),Z1317,Z1317⟩,⟨(R u60 Z2259 60),Z7643,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3500⟩,⟨⟨(R Z487 u78 78),(R (R Z5029 u15 15) u109 109),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1533,Z6294,Z1533,Z1533⟩,Z2609,Z3763⟩,⟨⟨(R u111 Z744 111),(R (R Z5273 u56 56) u120 120),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u4 Z1822 4),(R (R Z6694 u46 46) u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2822 53),(R Z4066 u15 15)⟩⟩,⟨⟨⟨Z88,Z4650,Z88,Z88⟩,⟨Z1129,(R Z5726 u109 109),Z1129,Z1129⟩,⟨(R u121 Z2123 121),Z7357,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3293⟩,⟨⟨Z327,(R Z4887 u78 78),Z327,Z327⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z5966,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R u111 Z2432 111),(R (R (R Z7701 u28 28) u46 46) u110 110),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3579⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5069 u56 56) u86 86) u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1594,Z6382,Z1594,Z1594⟩,(R u60 Z2680 60),Z3837⟩,⟨⟨(R Z809 u96 96),Z5338,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u68 Z1863 68),(R (R Z6825 u46 46) u110 110),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2936 121),(R Z4116 u15 15)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4744 u15 15) u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1181,(R Z5767 u109 109),Z1181,Z1181⟩,⟨Z2178,(R Z7439 u28 28),Z2178,Z2178⟩,Z3353⟩,⟨⟨(R u68 Z365 68),(R Z4936 u15 15),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1472,Z6074,Z1472,Z1472⟩,⟨Z2472,(R (R Z7764 u46 46) u110 110),Z2472,Z2472⟩,Z3651⟩,⟨⟨Z618,(R (R (R Z5144 u56 56) u86 86) u120 120),Z618,Z618⟩,⟨(R u1 Z1663 1),(R Z6489 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2731 53),Z3875⟩,⟨⟨Z914,(R (R Z5399 u56 56) u120 120),Z914,Z914⟩,⟨Z1954,(R (R (R Z6988 u28 28) u46 46) u110 110),Z1954,Z1954⟩,(R u57 Z2952 57),(R (R Z4238 u56 56) u120 120)⟩⟩,⟨⟨⟨Z175,(R (R (R Z4795 u56 56) u78 78) u120 120),Z175,Z175⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5802,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u111 Z2221 111),Z7502,(R u111 Z2221 111),(R u111 Z2221 111)⟩,Z3424⟩,⟨⟨(R u65 Z421 65),(R Z5001 u15 15),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1504 32),Z6182,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3722⟩,⟨⟨Z660,(R (R (R Z5179 u56 56) u86 86) u120 120),Z660,Z660⟩,⟨Z1760,Z6550,Z1760,Z1760⟩,Z2753,(R (R Z3979 u78 78) u86 86)⟩,⟨⟨(R u4 Z976 4),Z5557,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2010,Z7086,Z2010,Z2010⟩,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),Z4414⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4518,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),Z5571,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u111 Z2023 111),(R Z7120 u28 28),(R u111 Z2023 111),(R u111 Z2023 111)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z202 65),(R (R Z4818 u78 78) u109 109),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1279 121),(R (R Z5812 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2232 111),(R Z7578 u28 28),(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3445⟩,⟨⟨(R u65 Z430 65),(R Z5011 u15 15),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1510,Z6214,Z1510,Z1510⟩,(R u121 (R u117 Z2544 117) 121),Z3733⟩,⟨⟨(R Z675 u46 46),Z5201,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1765,Z6630,Z1765,Z1765⟩,(R u53 Z2762 53),(R (R Z4018 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4590 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1043 53),(R (R Z5698 u56 56) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2081 u120 120),Z7295,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R Z3209 u110 110)⟩,⟨⟨Z250,(R (R (R Z4864 u56 56) u78 78) u120 120),Z250,Z250⟩,⟨Z1328,(R (R Z5848 u56 56) u120 120),Z1328,Z1328⟩,⟨Z2272,(R (R Z7669 u46 46) u110 110),Z2272,Z2272⟩,Z3540⟩,⟨⟨(R Z515 u15 15),(R Z5040 u15 15),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1553,Z6318,Z1553,Z1553⟩,(R Z2639 u59 59),Z3782⟩,⟨⟨Z752,(R (R (R Z5288 u56 56) u109 109) u120 120),Z752,Z752⟩,⟨(R u4 Z1836 4),(R (R Z6744 u46 46) u110 110),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2848 117),(R Z4086 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4678 u56 56) u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1151,(R (R Z5743 u56 56) u120 120),Z1151,Z1151⟩,⟨Z2140,(R (R (R Z7394 u46 46) u64 64) u110 110),Z2140,Z2140⟩,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨Z334,(R (R (R Z4894 u56 56) u78 78) u120 120),Z334,Z334⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z6002,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u111 Z2437 111),(R (R Z7717 u28 28) u64 64),(R u111 Z2437 111),(R u111 Z2437 111)⟩,Z3595⟩,⟨⟨(R u68 Z583 68),(R Z5081 u86 86),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6422,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R Z2716 u124 124),Z3858⟩,⟨⟨(R u65 Z843 65),Z5372,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1888 53),Z6843,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u121 Z2941 121),(R Z4162 u86 86)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4752 u78 78) u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1205 u56 56),(R (R Z5775 u56 56) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2186,(R (R Z7449 u46 46) u110 110),Z2186,Z2186⟩,Z3375⟩,⟨⟨(R u68 Z373 68),(R Z4968 u15 15),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1481,Z6106,Z1481,Z1481⟩,⟨(R u111 Z2485 111),(R (R (R Z7793 u46 46) u64 64) u110 110),(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3684⟩,⟨⟨Z639,(R Z5151 u86 86),Z639,Z639⟩,⟨(R u65 Z1700 65),(R Z6510 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2737 117),Z3880⟩,⟨⟨(R u27 Z935 27),(R (R Z5414 u56 56) u120 120),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z1972 u110 110),Z7048,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z2977 121),Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4530,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),(R (R Z5583 u56 56) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2052,(R (R Z7133 u46 46) u110 110),Z2052,Z2052⟩,Z3158⟩,⟨⟨(R u65 Z212 65),(R Z4843 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1294,(R Z5821 u109 109),Z1294,Z1294⟩,⟨Z2243,(R (R (R Z7629 u46 46) u64 64) u110 110),Z2243,Z2243⟩,Z3469⟩,⟨⟨Z450,(R Z5016 u15 15),Z450,Z450⟩,⟨(R u32 Z1514 32),Z6238,(R u32 Z1514 32),(R u32 Z1514 32)⟩,Z2576,Z3739⟩,⟨⟨Z734,Z5251,Z734,Z734⟩,⟨Z1808,Z6654,Z1808,Z1808⟩,(R u117 Z2787 117),(R (R (R Z4033 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4606 u56 56) u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),Z5710,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2089 57),(R (R Z7303 u46 46) u110 110),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R (R Z4872 u56 56) u78 78) u120 120),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1337,(R (R Z5859 u56 56) u120 120),Z1337,Z1337⟩,⟨(R Z2292 u124 124),(R (R (R Z7684 u46 46) u64 64) u110 110),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3566⟩,⟨⟨(R Z543 u91 91),(R Z5045 u15 15),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 (R u27 Z1558 27) 32),(R (R Z6334 u46 46) u110 110),(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,Z2661,Z3800⟩,⟨⟨(R u32 Z774 32),(R (R Z5299 u56 56) u120 120),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u68 Z1851 68),(R Z6782 u28 28),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2927 57),(R Z4098 u15 15)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4702,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1163,Z5755,Z1163,Z1163⟩,⟨(R Z2159 u46 46),(R Z7423 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3331⟩,⟨⟨(R u4 Z345 4),(R Z4903 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6022,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u111 Z2447 111),(R (R Z7726 u28 28) u64 64),(R u111 Z2447 111),(R u111 Z2447 111)⟩,Z3615⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5111 u56 56) u86 86) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1614 32),Z6462,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u53 Z2722 53),Z3862⟩,⟨⟨Z864,(R (R Z5378 u56 56) u120 120),Z864,Z864⟩,⟨(R u117 Z1907 117),(R (R Z6870 u46 46) u110 110),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2945 121),(R Z4182 u86 86)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4761 u78 78) u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R Z5784 u56 56) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2193,(R (R Z7464 u46 46) u110 110),Z2193,Z2193⟩,Z3385⟩,⟨⟨Z387,(R Z4972 u15 15),Z387,Z387⟩,⟨Z1497,Z6142,Z1497,Z1497⟩,⟨(R u111 Z2489 111),(R (R (R Z7845 u46 46) u64 64) u110 110),(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3696⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5164 u86 86),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1718,(R (R (R Z6517 u28 28) u46 46) u110 110),Z1718,Z1718⟩,(R u117 Z2742 117),Z3884⟩,⟨⟨(R Z964 u91 91),(R (R Z5538 u56 56) u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1976 u110 110),Z7070,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z2981 121),Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4562,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),Z5675,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2058,(R (R (R Z7169 u46 46) u64 64) u110 110),Z2058,Z2058⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u65 Z219 65),(R Z4849 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1311 u28 28),(R Z5826 u109 109),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u60 Z2254 60),(R Z7638 u28 28),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3475⟩,⟨⟨Z470,(R (R Z5021 u15 15) u109 109),Z470,Z470⟩,⟨Z1518,Z6274,Z1518,Z1518⟩,Z2605,Z3759⟩,⟨⟨(R u111 Z740 111),Z5266,(R u111 Z740 111),(R u111 Z740 111)⟩,⟨Z1816,(R (R Z6674 u46 46) u110 110),Z1816,Z1816⟩,(R u53 Z2819 53),(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4634 u56 56) u109 109) u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1098,(R Z5717 u109 109),Z1098,Z1098⟩,⟨(R u121 Z2112 121),(R (R (R Z7349 u28 28) u46 46) u110 110),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u111 Z3247 111)⟩,⟨⟨(R Z303 u15 15),(R (R (R (R Z4879 u56 56) u78 78) u109 109) u120 120),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u27 Z1352 27),(R (R Z5871 u56 56) u120 120),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R (R Z7693 u28 28) u46 46) u110 110),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3574⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5053 u15 15) u56 56) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1568,(R Z6358 u28 28),Z1568,Z1568⟩,(R u60 Z2668 60),Z3830⟩,⟨⟨(R Z806 u78 78),Z5312,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u68 Z1859 68),(R Z6795 u28 28),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2932 121),(R (R (R Z4107 u15 15) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4719 u56 56) u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1178,(R Z5761 u109 109),Z1178,Z1178⟩,⟨Z2171,(R Z7434 u28 28),Z2171,Z2171⟩,Z3341⟩,⟨⟨(R u4 Z352 4),(R (R Z4920 u15 15) u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1469,Z6046,Z1469,Z1469⟩,⟨(R u111 (R Z2451 u109 109) 111),(R (R Z7744 u46 46) u110 110),(R u111 (R Z2451 u109 109) 111),(R u111 (R Z2451 u109 109) 111)⟩,Z3633⟩,⟨⟨Z606,(R Z5139 u86 86),Z606,Z606⟩,⟨(R (R u32 Z1630 32) u64 64),Z6474,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R u53 Z2727 53),Z3868⟩,⟨⟨Z899,Z5388,Z899,Z899⟩,⟨(R Z1945 u46 46),(R Z6970 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u60 (R u57 Z2949 57) 60),Z4213⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4767 u78 78) u86 86),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5795 u109 109),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R Z2215 u47 47) u59 59),(R (R Z7484 u46 46) u110 110),(R (R Z2215 u47 47) u59 59),(R (R Z2215 u47 47) u59 59)⟩,Z3413⟩,⟨⟨(R u1 Z402 1),(R (R Z4994 u15 15) u109 109),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u32 Z1501 32),Z6170,(R u32 Z1501 32),(R u32 Z1501 32)⟩,Z2499,Z3712⟩,⟨⟨Z655,(R (R (R Z5174 u56 56) u86 86) u120 120),Z655,Z655⟩,⟨Z1744,(R (R Z6529 u28 28) u64 64),Z1744,Z1744⟩,(R u117 Z2748 117),Z3954⟩,⟨⟨(R Z969 u91 91),Z5545,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2001 u47 47),(R Z7081 u64 64),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 Z3039 121),Z4398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4574 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1030 53),Z5691,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z2077 u120 120),(R (R (R Z7244 u28 28) u46 46) u110 110),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R Z3205 u110 110)⟩,⟨⟨Z243,(R Z4854 u78 78),Z243,Z243⟩,⟨Z1320,(R Z5837 u109 109),Z1320,Z1320⟩,⟨(R u60 Z2261 60),Z7647,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3527⟩,⟨⟨(R Z488 u78 78),(R (R (R (R Z5032 u15 15) u56 56) u109 109) u120 120),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),Z6298,(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,Z2610,Z3775⟩,⟨⟨Z745,Z5278,Z745,Z745⟩,⟨(R u4 Z1825 4),(R (R (R Z6697 u46 46) u64 64) u110 110),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2843 117),(R Z4068 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4658 u56 56) u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1134,(R (R (R Z5728 u56 56) u109 109) u120 120),Z1134,Z1134⟩,⟨(R u121 Z2125 121),(R (R Z7358 u46 46) u110 110),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨Z328,(R Z4888 u78 78),Z328,Z328⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z5974,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨(R u111 Z2433 111),(R (R Z7704 u28 28) u64 64),(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3589⟩,⟨⟨(R u68 Z574 68),(R Z5074 u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1595,(R (R Z6386 u46 46) u110 110),Z1595,Z1595⟩,(R u60 Z2681 60),Z3839⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5359 u56 56) u120 120),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u68 Z1864 68),(R Z6831 u28 28),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2937 121),(R Z4118 u15 15)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4745 u15 15) u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1182,Z5768,Z1182,Z1182⟩,⟨Z2182,(R (R (R Z7440 u28 28) u46 46) u110 110),Z2182,Z2182⟩,Z3355⟩,⟨⟨(R u68 Z366 68),(R Z4940 u15 15),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1473,Z6078,Z1473,Z1473⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z7765 u46 46) u64 64) u110 110),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3674⟩,⟨⟨Z619,(R Z5146 u86 86),Z619,Z619⟩,⟨(R u65 Z1689 65),(R Z6493 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2732 53),Z3876⟩,⟨⟨(R Z915 u86 86),Z5402,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1963,(R (R Z6991 u28 28) u64 64),Z1963,Z1963⟩,(R u57 Z2953 57),(R (R Z4240 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4798 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R Z5803 u56 56) u120 120),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u111 Z2222 111),(R Z7512 u28 28),(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3425⟩,⟨⟨(R u65 Z422 65),(R Z5002 u15 15),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1505,Z6186,Z1505,Z1505⟩,(R u57 (R u53 Z2518 53) 57),Z3725⟩,⟨⟨Z663,(R (R (R Z5183 u56 56) u86 86) u120 120),Z663,Z663⟩,⟨Z1761,(R (R Z6553 u46 46) u110 110),Z1761,Z1761⟩,(R u53 Z2758 53),(R Z3986 u78 78)⟩,⟨⟨(R u4 Z980 4),Z5558,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u111 Z2011 111),(R Z7107 u28 28),(R u111 Z2011 111),(R u111 Z2011 111)⟩,(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),Z4418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4520,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),(R (R Z5573 u56 56) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2026,(R (R (R Z7124 u28 28) u46 46) u110 110),Z2026,Z2026⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4822 u56 56) u78 78) u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1280 121),(R (R Z5813 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2234 111),(R (R (R Z7584 u28 28) u46 46) u110 110),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3446⟩,⟨⟨(R u65 Z431 65),(R Z5012 u15 15),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1511 32),(R (R Z6218 u46 46) u110 110),(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3735⟩,⟨⟨(R Z676 u46 46),(R (R Z5204 u56 56) u120 120),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1782,Z6634,Z1782,Z1782⟩,(R u53 Z2763 53),(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4594,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),(R (R Z5704 u56 56) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2082 u120 120),(R Z7296 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3211⟩,⟨⟨Z254,(R Z4867 u78 78),Z254,Z254⟩,⟨Z1331,(R (R Z5849 u56 56) u120 120),Z1331,Z1331⟩,⟨Z2281,(R (R Z7674 u46 46) u110 110),Z2281,Z2281⟩,Z3550⟩,⟨⟨Z526,(R Z5041 u15 15),Z526,Z526⟩,⟨(R u32 (R u27 Z1554 27) 32),Z6322,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,Z2645,Z3783⟩,⟨⟨Z758,(R (R Z5294 u56 56) u120 120),Z758,Z758⟩,⟨(R u4 Z1837 4),(R Z6747 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2916 57),(R (R Z4090 u15 15) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4686,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1153,(R (R Z5748 u56 56) u120 120),Z1153,Z1153⟩,⟨Z2145,(R Z7400 u28 28),Z2145,Z2145⟩,Z3319⟩,⟨⟨(R u4 Z335 4),(R Z4897 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z6006,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u111 Z2444 111),(R (R (R Z7719 u28 28) u46 46) u110 110),(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3596⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5084 u56 56) u86 86) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6430,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R (R Z2717 u120 120) u124 124),Z3859⟩,⟨⟨(R u65 Z845 65),Z5373,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1891 53),(R (R Z6844 u46 46) u110 110),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u121 Z2942 121),(R Z4166 u86 86)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4754 u78 78) u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5777,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R Z2187 u110 110),(R Z7452 u64 64),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3376⟩,⟨⟨(R u68 Z377 68),(R Z4969 u15 15),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1487,Z6110,Z1487,Z1487⟩,⟨(R u111 Z2486 111),(R (R (R Z7814 u46 46) u64 64) u110 110),(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3689⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z5153 u56 56) u86 86) u120 120),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u65 Z1703 65),(R Z6513 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2738 117),Z3881⟩,⟨⟨Z940,Z5417,Z940,Z940⟩,⟨Z1973,Z7053,Z1973,Z1973⟩,(R u121 Z2978 121),(R (R Z4297 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4538 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),Z5586,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2053 u56 56),(R (R Z7141 u46 46) u110 110),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u65 Z213 65),(R Z4844 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1296,(R Z5822 u109 109),Z1296,Z1296⟩,⟨(R u60 Z2245 60),(R Z7633 u28 28),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3470⟩,⟨⟨Z459,(R (R (R Z5017 u15 15) u56 56) u120 120),Z459,Z459⟩,⟨(R u32 Z1515 32),Z6246,(R u32 Z1515 32),(R u32 Z1515 32)⟩,Z2581,Z3741⟩,⟨⟨(R u111 Z735 111),(R (R Z5254 u56 56) u120 120),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨Z1813,(R (R Z6658 u46 46) u110 110),Z1813,Z1813⟩,Z2806,(R (R (R Z4034 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4608 u56 56) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),Z5711,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2091 57),(R Z7306 u64 64),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u111 Z3243 111)⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4875 u78 78),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1338,Z5862,Z1338,Z1338⟩,⟨(R Z2293 u124 124),(R Z7688 u28 28),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3568⟩,⟨⟨(R Z545 u91 91),(R Z5046 u15 15),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 (R u27 Z1560 27) 32),Z6342,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,Z2662,Z3801⟩,⟨⟨(R u32 Z778 32),(R (R Z5303 u56 56) u120 120),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u68 Z1853 68),Z6783,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2928 57),(R Z4102 u15 15)⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R Z4714 u56 56) u120 120),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1165,Z5756,Z1165,Z1165⟩,⟨(R Z2161 u46 46),Z7424,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3333⟩,⟨⟨(R u4 Z346 4),(R (R Z4905 u15 15) u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1447,Z6030,Z1447,Z1447⟩,⟨(R u111 (R Z2448 u109 109) 111),(R (R (R (R Z7729 u28 28) u46 46) u64 64) u110 110),(R u111 (R Z2448 u109 109) 111),(R u111 (R Z2448 u109 109) 111)⟩,Z3616⟩,⟨⟨(R u68 Z592 68),(R Z5113 u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1620 32),Z6466,(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u53 Z2724 53),Z3863⟩,⟨⟨Z875,Z5381,Z875,Z875⟩,⟨(R Z1919 u109 109),(R (R Z6874 u46 46) u110 110),(R Z1919 u109 109),(R Z1919 u109 109)⟩,Z2946,(R Z4186 u86 86)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4763 u78 78) u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5785 u56 56) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2198,(R (R Z7470 u46 46) u110 110),Z2198,Z2198⟩,Z3386⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4975 u15 15) u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1498,Z6146,Z1498,Z1498⟩,(R u111 Z2490 111),Z3707⟩,⟨⟨(R Z651 u109 109),(R (R Z5165 u86 86) u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1729,(R (R (R Z6518 u28 28) u46 46) u110 110),Z1729,Z1729⟩,(R u117 Z2744 117),Z3885⟩,⟨⟨Z966,Z5542,Z966,Z966⟩,⟨Z1977,(R Z7071 u28 28),Z1977,Z1977⟩,(R u121 Z2982 121),Z4382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4564,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),(R (R Z5676 u56 56) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2060,Z7197,Z2060,Z2060⟩,(R Z3183 u46 46)⟩,⟨⟨Z225,(R Z4850 u78 78),Z225,Z225⟩,⟨Z1313,(R (R (R Z5828 u56 56) u109 109) u120 120),Z1313,Z1313⟩,⟨(R u60 Z2256 60),(R (R (R Z7639 u28 28) u46 46) u110 110),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3479⟩,⟨⟨Z476,(R (R (R Z5025 u15 15) u56 56) u120 120),Z476,Z476⟩,⟨Z1519,(R (R Z6278 u46 46) u110 110),Z1519,Z1519⟩,Z2607,Z3760⟩,⟨⟨(R u111 Z741 111),Z5270,(R u111 Z741 111),(R u111 Z741 111)⟩,⟨Z1817,Z6682,Z1817,Z1817⟩,(R u53 Z2820 53),(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4636 u56 56) u109 109) u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1100,(R (R Z5721 u56 56) u120 120),Z1100,Z1100⟩,⟨(R u121 Z2117 121),(R (R Z7352 u28 28) u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u111 Z3256 111)⟩,⟨⟨Z310,(R (R Z4882 u78 78) u109 109),Z310,Z310⟩,⟨(R u27 Z1353 27),Z5954,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z7696 u28 28) u64 64),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3575⟩,⟨⟨(R u4 Z557 4),(R Z5056 u15 15),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u27 Z1571 27),Z6374,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2670,Z3833⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z5328,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u68 Z1860 68),(R Z6818 u28 28),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2933 121),(R (R (R Z4108 u15 15) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4720 u56 56) u120 120),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1179,(R Z5762 u109 109),Z1179,Z1179⟩,⟨Z2176,(R Z7435 u28 28),Z2176,Z2176⟩,Z3351⟩,⟨⟨(R u4 Z353 4),(R Z4930 u15 15),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1470,Z6054,Z1470,Z1470⟩,⟨(R u111 (R Z2453 u109 109) 111),(R (R Z7755 u46 46) u110 110),(R u111 (R Z2453 u109 109) 111),(R u111 (R Z2453 u109 109) 111)⟩,Z3642⟩,⟨⟨Z608,(R (R Z5140 u86 86) u109 109),Z608,Z608⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z6478 u46 46) u110 110),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,(R u53 Z2728 53),Z3873⟩,⟨⟨(R Z911 u86 86),Z5389,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z1948 u46 46),(R (R Z6978 u46 46) u110 110),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u60 (R u57 Z2950 57) 60),Z4214⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4780 u56 56) u78 78) u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1242 57),(R (R Z5798 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2216 111),(R (R (R Z7485 u46 46) u64 64) u110 110),(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3417⟩,⟨⟨(R u65 Z415 65),(R Z4995 u15 15),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1502 32),Z6174,(R u32 Z1502 32),(R u32 Z1502 32)⟩,Z2500,Z3713⟩,⟨⟨Z657,(R Z5176 u86 86),Z657,Z657⟩,⟨Z1749,(R (R Z6530 u28 28) u64 64),Z1749,Z1749⟩,(R u117 Z2751 117),(R (R Z3974 u15 15) u78 78)⟩,⟨⟨Z970,(R (R Z5547 u56 56) u120 120),Z970,Z970⟩,⟨(R Z2003 u47 47),(R Z7084 u28 28),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z4406 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4575 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),Z5692,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2078,(R (R Z7247 u28 28) u64 64),Z2078,Z2078⟩,Z3206⟩,⟨⟨Z244,(R (R (R Z4855 u56 56) u78 78) u120 120),Z244,Z244⟩,⟨Z1322,(R (R Z5839 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2264,(R (R Z7648 u46 46) u110 110),Z2264,Z2264⟩,Z3530⟩,⟨⟨(R Z491 u78 78),(R (R Z5034 u15 15) u109 109),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6302,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2611,Z3776⟩,⟨⟨(R u111 Z746 111),(R (R Z5281 u56 56) u120 120),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R u4 Z1827 4),(R (R (R Z6698 u46 46) u64 64) u110 110),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2844 117),(R Z4078 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4666,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1135,(R (R Z5734 u56 56) u120 120),Z1135,Z1135⟩,⟨(R Z2131 u109 109),(R Z7361 u64 64),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨Z329,(R (R (R Z4890 u56 56) u78 78) u120 120),Z329,Z329⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z5978,(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩,⟨(R u111 Z2434 111),(R (R (R Z7708 u28 28) u46 46) u110 110),(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3591⟩,⟨⟨(R u68 Z577 68),(R Z5076 u86 86),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1599,Z6394,Z1599,Z1599⟩,(R Z2689 u56 56),Z3840⟩,⟨⟨(R u1 Z814 1),Z5362,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1874 53),(R (R (R Z6835 u28 28) u46 46) u110 110),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2938 121),(R Z4120 u15 15)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R (R Z4747 u15 15) u56 56) u78 78) u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 Z1184 32),Z5769,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2183 u110 110),(R (R Z7443 u28 28) u64 64),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3357⟩,⟨⟨(R u68 Z367 68),(R Z4945 u15 15),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1476,Z6082,Z1476,Z1476⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z7783 u46 46) u110 110),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3675⟩,⟨⟨(R Z620 u15 15),(R Z5147 u86 86),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1692 65),(R Z6495 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2734 53),Z3877⟩,⟨⟨(R Z916 u86 86),(R (R Z5404 u56 56) u120 120),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1966,(R Z7008 u64 64),Z1966,Z1966⟩,(R u57 Z2954 57),Z4250⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4815 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1268 121),Z5805,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,(R (R (R Z7518 u28 28) u46 46) u110 110),Z2224,Z2224⟩,Z3427⟩,⟨⟨(R u65 Z424 65),(R (R Z5004 u15 15) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1506,(R Z6190 u28 28),Z1506,Z1506⟩,(R u57 (R u53 Z2524 53) 57),Z3727⟩,⟨⟨Z664,(R (R (R Z5188 u56 56) u86 86) u120 120),Z664,Z664⟩,⟨Z1762,(R (R Z6554 u46 46) u110 110),Z1762,Z1762⟩,(R u53 Z2759 53),(R Z3988 u78 78)⟩,⟨⟨(R u4 Z982 4),(R Z5560 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u111 Z2012 111),(R (R Z7114 u46 46) u110 110),(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u57 (R u53 Z3110 53) 57),Z4470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4522 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),(R (R Z5577 u56 56) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2030,(R (R Z7127 u28 28) u64 64),Z2030,Z2030⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z207 65),(R Z4824 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1282 u91 91),Z5816,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2239,(R (R Z7587 u28 28) u64 64),Z2239,Z2239⟩,Z3451⟩,⟨⟨Z436,(R Z5014 u15 15),Z436,Z436⟩,⟨(R u32 Z1512 32),Z6226,(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R u121 (R u117 Z2551 117) 121),Z3737⟩,⟨⟨(R Z677 u46 46),(R (R Z5231 u56 56) u120 120),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1787,(R (R Z6638 u46 46) u110 110),Z1787,Z1787⟩,(R u117 Z2784 117),(R Z4028 u78 78)⟩⟩,⟨⟨⟨Z35,Z4598,Z35,Z35⟩,⟨(R u117 Z1064 117),Z5708,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2083,Z7297,Z2083,Z2083⟩,(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4868 u78 78) u109 109),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1335,Z5852,Z1335,Z1335⟩,⟨(R Z2289 u124 124),(R (R Z7678 u46 46) u110 110),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3563⟩,⟨⟨(R Z540 u91 91),(R Z5042 u15 15),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1555 32),Z6326,(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2648,Z3784⟩,⟨⟨(R u32 Z770 32),Z5296,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u4 Z1838 4),(R (R Z6775 u46 46) u110 110),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2917 57),(R (R Z4092 u15 15) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4694 u56 56) u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1158,(R (R Z5749 u56 56) u120 120),Z1158,Z1158⟩,⟨Z2151,Z7401,Z2151,Z2151⟩,Z3321⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4899 u56 56) u78 78) u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6010,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u111 Z2445 111),(R (R Z7722 u28 28) u64 64),(R u111 Z2445 111),(R u111 Z2445 111)⟩,Z3613⟩,⟨⟨(R u68 Z587 68),(R Z5086 u86 86),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1608 32),(R (R Z6434 u46 46) u110 110),(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R (R Z2718 u120 120) u124 124),Z3860⟩,⟨⟨(R u65 Z849 65),(R Z5374 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1900 117),(R (R Z6852 u46 46) u110 110),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2943 121),(R (R (R Z4174 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4756 u78 78) u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),Z5778,(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R Z2188 u110 110),(R (R Z7457 u46 46) u110 110),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3382⟩,⟨⟨(R u68 Z378 68),(R Z4970 u15 15),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1495,Z6122,Z1495,Z1495⟩,⟨(R u111 Z2487 111),(R (R (R Z7829 u46 46) u64 64) u110 110),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3691⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z5157 u86 86) u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1706,(R Z6514 u28 28),Z1706,Z1706⟩,(R u117 Z2740 117),Z3882⟩,⟨⟨Z950,(R (R Z5528 u56 56) u120 120),Z950,Z950⟩,⟨(R Z1974 u110 110),(R Z7057 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z2979 121),(R (R Z4298 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4540 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),Z5665,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2055 u56 56),(R (R Z7159 u46 46) u110 110),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4845 u56 56) u78 78) u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1305,(R Z5823 u109 109),Z1305,Z1305⟩,⟨Z2247,(R Z7634 u28 28),Z2247,Z2247⟩,Z3471⟩,⟨⟨Z462,(R Z5019 u15 15),Z462,Z462⟩,⟨(R u32 Z1516 32),(R Z6250 u28 28),(R u32 Z1516 32),(R u32 Z1516 32)⟩,Z2582,Z3756⟩,⟨⟨(R u111 Z738 111),Z5259,(R u111 Z738 111),(R u111 Z738 111)⟩,⟨Z1814,Z6666,Z1814,Z1814⟩,(R u53 Z2817 53),(R (R (R Z4035 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4614,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,(R (R Z5713 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u57 Z2095 57),(R (R Z7339 u46 46) u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u111 Z3245 111)⟩,⟨⟨Z281,(R (R Z4876 u78 78) u109 109),Z281,Z281⟩,⟨Z1339,(R (R Z5864 u56 56) u120 120),Z1339,Z1339⟩,⟨(R Z2294 u124 124),(R Z7689 u28 28),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3570⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5047 u15 15) u56 56) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1562 32),(R Z6346 u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2665,Z3806⟩,⟨⟨(R Z780 u15 15),(R (R Z5308 u56 56) u120 120),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u68 Z1854 68),(R (R Z6789 u46 46) u110 110),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R (R u57 Z2929 57) u59 59),(R (R (R Z4105 u15 15) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4717 u56 56) u120 120),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1176,(R (R Z5757 u56 56) u120 120),Z1176,Z1176⟩,⟨Z2164,Z7429,Z2164,Z2164⟩,Z3337⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4913 u15 15) u86 86) u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1459,Z6034,Z1459,Z1459⟩,⟨(R u111 (R Z2449 u109 109) 111),(R (R Z7732 u28 28) u64 64),(R u111 (R Z2449 u109 109) 111),(R u111 (R Z2449 u109 109) 111)⟩,Z3619⟩,⟨⟨Z599,(R Z5131 u86 86),Z599,Z599⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z6469,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,(R u53 Z2725 53),Z3864⟩,⟨⟨Z879,(R Z5382 u109 109),Z879,Z879⟩,⟨Z1924,(R (R Z6879 u46 46) u110 110),Z1924,Z1924⟩,(R u60 (R u57 Z2947 57) 60),Z4190⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R (R Z4764 u56 56) u78 78) u86 86) u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5789 u109 109),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R (R Z2210 u47 47) u59 59),(R (R Z7475 u46 46) u110 110),(R (R Z2210 u47 47) u59 59),(R (R Z2210 u47 47) u59 59)⟩,Z3390⟩,⟨⟨(R u1 Z392 1),(R Z4977 u15 15),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1499,Z6150,Z1499,Z1499⟩,Z2497,Z3708⟩,⟨⟨Z653,(R (R (R (R Z5168 u56 56) u86 86) u109 109) u120 120),Z653,Z653⟩,⟨Z1734,(R (R (R Z6519 u28 28) u46 46) u110 110),Z1734,Z1734⟩,(R u117 Z2745 117),Z3886⟩,⟨⟨(R Z967 u91 91),(R Z5543 u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1984,Z7077,Z1984,Z1984⟩,(R u121 Z3036 121),Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4566,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R (R (R Z5683 u56 56) u109 109) u120 120),Z1023,Z1023⟩,⟨Z2067,(R (R Z7198 u46 46) u110 110),Z2067,Z2067⟩,Z3197⟩,⟨⟨Z228,(R (R Z4851 u78 78) u109 109),Z228,Z228⟩,⟨(R Z1314 u28 28),(R (R (R Z5833 u56 56) u109 109) u120 120),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R u60 Z2258 60),(R (R Z7642 u28 28) u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3498⟩,⟨⟨Z482,(R Z5027 u15 15),Z482,Z482⟩,⟨Z1520,Z6286,Z1520,Z1520⟩,Z2608,Z3762⟩,⟨⟨Z743,Z5271,Z743,Z743⟩,⟨Z1818,(R Z6685 u64 64),Z1818,Z1818⟩,(R u53 Z2821 53),(R Z4058 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4642 u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1101,Z5724,Z1101,Z1101⟩,⟨(R u121 Z2119 121),Z7356,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3259⟩,⟨⟨Z321,(R (R (R Z4885 u56 56) u78 78) u120 120),Z321,Z321⟩,⟨(R u27 Z1358 27),Z5962,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2320 u46 46),(R Z7700 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3577⟩,⟨⟨(R u4 Z561 4),(R Z5066 u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1593,Z6378,Z1593,Z1593⟩,(R u60 Z2675 60),Z3835⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5336 u56 56) u120 120),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u68 Z1862 68),Z6819,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2934 121),(R Z4114 u15 15)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4737 u15 15) u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1180,(R (R (R Z5764 u56 56) u109 109) u120 120),Z1180,Z1180⟩,⟨Z2177,(R Z7436 u28 28),Z2177,Z2177⟩,Z3352⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4933 u15 15) u56 56) u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1471,(R Z6058 u28 28),Z1471,Z1471⟩,⟨Z2454,(R (R Z7759 u46 46) u110 110),Z2454,Z2454⟩,Z3644⟩,⟨⟨Z609,(R Z5141 u86 86),Z609,Z609⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),Z6486,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,(R u53 Z2729 53),Z3874⟩,⟨⟨(R Z913 u86 86),(R (R (R Z5393 u56 56) u109 109) u120 120),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1949 u46 46),(R Z6986 u28 28),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z2951 57),Z4215⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4792 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1244 57),Z5801,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u111 Z2220 111),(R Z7501 u28 28),(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3422⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4998 u15 15) u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1503 32),Z6178,(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R Z2506 u110 110),Z3719⟩,⟨⟨Z658,(R Z5177 u86 86),Z658,Z658⟩,⟨Z1755,(R (R Z6531 u28 28) u64 64),Z1755,Z1755⟩,(R u117 Z2752 117),(R (R Z3978 u78 78) u86 86)⟩,⟨⟨(R u4 Z973 4),(R (R Z5555 u56 56) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u111 Z2008 111),Z7085,(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R Z4408 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4582,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),(R (R Z5694 u56 56) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2079 u120 120),(R Z7264 u64 64),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R Z3207 u110 110)⟩,⟨⟨Z248,(R Z4859 u78 78),Z248,Z248⟩,⟨Z1325,Z5842,Z1325,Z1325⟩,⟨Z2269,(R Z7651 u64 64),Z2269,Z2269⟩,Z3531⟩,⟨⟨(R Z492 u78 78),(R (R Z5035 u15 15) u109 109),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z6306 u28 28),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,Z2623,Z3778⟩,⟨⟨(R u111 Z747 111),Z5284,(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u4 Z1828 4),(R Z6710 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2845 117),(R Z4080 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4670,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1137,(R (R Z5739 u56 56) u120 120),Z1137,Z1137⟩,⟨Z2136,(R (R Z7384 u46 46) u110 110),Z2136,Z2136⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z330,(R Z4892 u78 78),Z330,Z330⟩,⟨(R (R u27 Z1367 27) u59 59),Z5982,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨(R u111 Z2435 111),(R (R Z7711 u28 28) u64 64),(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3593⟩,⟨⟨(R u68 Z580 68),(R Z5079 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6402,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R (R Z2713 u120 120) u124 124),Z3841⟩,⟨⟨Z833,(R Z5365 u109 109),Z833,Z833⟩,⟨(R u53 Z1879 53),(R (R Z6838 u28 28) u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2939 121),(R Z4134 u86 86)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4749 u15 15) u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 Z1193 32),Z5772,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2184 u110 110),Z7444,(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3359⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4948 u15 15) u56 56) u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1478,(R (R Z6086 u46 46) u110 110),Z1478,Z1478⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z7787 u46 46) u110 110),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3677⟩,⟨⟨(R Z621 u15 15),(R (R Z5149 u86 86) u109 109),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u65 Z1694 65),(R Z6498 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2735 53),Z3878⟩,⟨⟨Z917,(R (R Z5408 u56 56) u120 120),Z917,Z917⟩,⟨Z1969,(R (R (R Z7033 u46 46) u64 64) u110 110),Z1969,Z1969⟩,(R u57 Z2955 57),Z4274⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4816 u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u121 Z1270 121),Z5806,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2226 111),(R (R Z7521 u28 28) u64 64),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3428⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5008 u15 15) u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1507,Z6206,Z1507,Z1507⟩,(R u57 (R u53 Z2525 53) 57),Z3729⟩,⟨⟨Z666,(R (R (R Z5189 u56 56) u86 86) u120 120),Z666,Z666⟩,⟨Z1763,(R (R Z6586 u46 46) u110 110),Z1763,Z1763⟩,(R u53 Z2760 53),(R Z3994 u78 78)⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5562 u56 56) u109 109) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u111 Z2018 111),(R Z7118 u28 28),(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R u57 (R u53 Z3116 53) 57),Z4486⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21759 ok21759)
