import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s25653 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026938371845161046) (lf 90117) (lf 90117)) (node (lf 3825541159) (lf 98964100251700) (lf 3825541159) (lf 3825541159)) (node (lf 12396576851988690042896) (lf 124809469427768) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3178773) (lf 6936804522011184791584) (lf 3178773) (lf 3178773))) (node (node (lf 1171595) (lf 5637586972) (lf 1171595) (lf 1171595)) (node (lf 3959873587) (lf 102261024522298) (lf 3959873587) (lf 3959873587)) (node (lf 190221619183690) (lf 122055186317324) (lf 190221619183690) (lf 190221619183690)) (node (lf 3457357) (lf 7674701309857208188966) (lf 3457357) (lf 3457357))) (node (node (lf 83572884127876) (lf 810734799982854174) (lf 83572884127876) (lf 83572884127876)) (node (lf 4094124085) (lf 126450683084884) (lf 4094124085) (lf 4094124085)) (node (lf 66527500738601) (lf 990893082621181966) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506559) (lf 999917877149237308) (lf 3506559) (lf 3506559))) (node (node (lf 10805829783) (lf 95665967775790) (lf 10805829783) (lf 10805829783)) (node (lf 8486466154191170060422) (lf 1022421578950361108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859795) (lf 999913476418306068) (lf 1859795) (lf 1859795)) (lf 1035926877187244037))) (node (node (node (lf 1204363) (lf 8456503303) (lf 1204363) (lf 1204363)) (node (lf 3959808043) (lf 102259816349750) (lf 3959808043) (lf 3959808043)) (node (lf 48933972254741) (lf 1022435875957178438) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178785) (lf 7674728328156437577760) (lf 3178785) (lf 3178785))) (node (node (lf 81604190059559036492267526) (lf 102263037575196) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 101716973740197) (lf 1026922978078392378) (lf 101716973740197) (lf 101716973740197)) (node (lf 14967029918) (lf 990910674673270796) (lf 14967029918) (lf 14967029918)) (node (lf 3391835) (lf 855787287454646320) (lf 3391835) (lf 3391835))) (node (node (lf 963857191810515078) (lf 1035914782559354910) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 69823216672815) (lf 1035945570495938646) (lf 69823216672815) (lf 69823216672815)) (node (lf 811051) (lf 990906276760911886) (lf 811051) (lf 811051)) (node (lf 102263641554972) (lf 8560262135479863541828) (lf 102263641554972) (lf 102263641554972))) (node (node (lf 53328528793629) (lf 981880382318870574) (lf 53328528793629) (lf 53328528793629)) (node (lf 15638012103) (lf 124809469149206) (lf 15638012103) (lf 15638012103)) (node (lf 16443539636) (lf 990883187553255446) (lf 16443539636) (lf 16443539636)) (lf 125351036895237))) (node (node (node (lf 122887) (lf 810734797835190300) (lf 122887) (lf 122887)) (node (lf 11409850508) (lf 6443139126) (lf 11409850508) (lf 11409850508)) (node (lf 119311441649815) (lf 127558584336488) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211569) (lf 1044956070567280672) (lf 3211569) (lf 3211569))) (node (node (lf 3288473613) (lf 8456405020) (lf 3288473613) (lf 3288473613)) (node (lf 34638441930775) (lf 1026932871938179148) (lf 34638441930775) (lf 34638441930775)) (node (lf 107598678076773038304280612) (lf 6124994650483552600078) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424615) (lf 936857579513495600) (lf 3424615) (lf 3424615))) (node (node (lf 10805780629) (lf 1026907583170641950) (lf 10805780629) (lf 10805780629)) (node (lf 104466222612640) (lf 1035953266674679908) (lf 104466222612640) (lf 104466222612640)) (node (lf 7449927759) (lf 990879888884105236) (lf 7449927759) (lf 7449927759)) (lf 86865042718725)) (node (node (lf 12013854883) (lf 95665968119854) (lf 12013854883) (lf 12013854883)) (node (lf 14698504387) (lf 1022418281489170468) (lf 14698504387) (lf 14698504387)) (node (lf 13872496543863466164280) (lf 990896381692985366) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 1035930175722176517))) (node (node (node (lf 1646727) (lf 95663954444316) (lf 1646727) (lf 1646727)) (node (lf 96218744414351) (lf 8456503350) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332287348809) (lf 999880490532110348) (lf 53332287348809) (lf 53332287348809)) (node (lf 3440955) (lf 7969930278730879074340) (lf 3440955) (lf 3440955))) (node (node (lf 1220755) (lf 8456699932) (lf 1220755) (lf 1220755)) (node (lf 11511308765289616048152) (lf 125351037239374) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135805324288199) (lf 999889286759481358) (lf 135805324288199) (lf 135805324288199)) (node (lf 3449251) (lf 999903583229427768) (lf 3449251) (lf 3449251))) (node (node (lf 119859250970770) (lf 1035914784170360862) (lf 119859250970770) (lf 119859250970770)) (node (lf 125907840344261) (lf 124809469067276) (lf 125907840344261) (lf 125907840344261)) (node (lf 974931) (lf 122055723188244) (lf 974931) (lf 974931)) (lf 837765197262700590)) (node (node (lf 56628003282983) (lf 837768492375031860) (lf 56628003282983) (lf 56628003282983)) (node (lf 121509793800333) (lf 1044959919260631078) (lf 121509793800333) (lf 121509793800333)) (node (lf 3416479) (lf 999889287967440928) (lf 3416479) (lf 3416479)) (lf 125353386082382)))) (node (node (node (node (lf 155659) (lf 117656804900950) (lf 155659) (lf 155659)) (node (lf 7046766629) (lf 981883681256456244) (lf 7046766629) (lf 7046766629)) (node (lf 114912656949392) (lf 120958896332860) (lf 114912656949392) (lf 114912656949392)) (node (lf 3293461) (lf 999900283083882528) (lf 3293461) (lf 3293461))) (node (node (lf 1663115) (lf 125351036895260) (lf 1663115) (lf 1663115)) (node (lf 12550824099) (lf 102263037788218) (lf 12550824099) (lf 12550824099)) (node (lf 14967070931) (lf 990893082486964236) (lf 14967070931) (lf 14967070931)) (node (lf 3244369) (lf 8560172046994641551398) (lf 3244369) (lf 3244369))) (node (node (lf 1237015) (lf 8412526032412612132894) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 125352379449428) (lf 12685107381) (lf 12685107381)) (node (lf 128108608659625) (lf 7969840194643703595022) (lf 128108608659625) (lf 128108608659625)) (node (lf 8926511111) (lf 7969930293024530235454) (lf 8926511111) (lf 8926511111))) (node (node (lf 122606352326807) (lf 7896044228741662457902) (lf 122606352326807) (lf 122606352326807)) (node (lf 5436416071) (lf 1022431474555158548) (lf 5436416071) (lf 5436416071)) (node (lf 2007157) (lf 1044956069761974292) (lf 2007157) (lf 2007157)) (lf 98964973010996))) (node (node (node (lf 1597587) (lf 125352782102533) (lf 1597587) (lf 1597587)) (node (lf 1532075) (lf 102262634922038) (lf 1532075) (lf 1532075)) (node (lf 12544308436063486509076) (lf 1022435876628267088) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3195173) (lf 7674737335355692335136) (lf 3195173) (lf 3195173))) (node (node (lf 96217938927759) (lf 1035940071326973980) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025301) (lf 981896874993238092) (lf 134702591025301) (lf 134702591025301)) (node (lf 193520556703776) (lf 5534689832924518449166) (lf 193520556703776) (lf 193520556703776)) (node (lf 3318163) (lf 972880879511109680) (lf 3318163) (lf 3318163))) (node (node (lf 3825410071) (lf 8043618172535514284062) (lf 3825410071) (lf 3825410071)) (node (lf 12819325103) (lf 119855223930970) (lf 12819325103) (lf 12819325103)) (node (lf 1958091) (lf 122060555796494) (lf 1958091) (lf 1958091)) (node (lf 9060384796) (lf 990910678565584966) (lf 9060384796) (lf 9060384796))) (node (node (lf 53328528777233) (lf 95665968021550) (lf 53328528777233) (lf 53328528777233)) (node (lf 14564335817) (lf 124805307564064) (lf 14564335817) (lf 14564335817)) (node (lf 8121147479) (lf 122055857405974) (lf 8121147479) (lf 8121147479)) (lf 8456159237))) (node (node (node (lf 1171591) (lf 86866653331484) (lf 1171591) (lf 1171591)) (node (lf 1433647) (lf 117654187327542) (lf 1433647) (lf 1433647)) (node (lf 135804653068487) (lf 5903597691702104670220) (lf 135804653068487) (lf 135804653068487)) (node (lf 3391797) (lf 828752495148138532) (lf 3391797) (lf 3391797))) (node (node (lf 5436219409) (lf 119853210615836) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730989123407855638) (lf 1035940072937799756) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 128108474179749) (lf 999881590177972238) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342697) (lf 122059749982256) (lf 3342697) (lf 3342697))) (node (node (lf 14563942553) (lf 963857190132301854) (lf 14563942553) (lf 14563942553)) (node (lf 13624713411) (lf 1022395190134030348) (lf 13624713411) (lf 13624713411)) (node (lf 7449731119) (lf 6936714443421567451156) (lf 7449731119) (lf 7449731119)) (lf 86870478979102)) (node (node (lf 55528894308389) (lf 1035923580263383086) (lf 55528894308389) (lf 55528894308389)) (node (lf 12249124497688531386436) (lf 124809335046180) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056411) (lf 990900779739562006) (lf 2056411) (lf 2056411)) (lf 102263507894330))) (node (node (node (lf 1384593) (lf 98959670804508) (lf 1384593) (lf 1384593)) (node (lf 1071961176664260774) (lf 126451891093558) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103971162662587912732344344) (lf 999881590043754508) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3244351) (lf 936839987327270950) (lf 3244351) (lf 3244351))) (node (node (lf 12013723795) (lf 7527055295275178770462) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 125352782102606) (lf 1531963) (lf 1531963)) (node (lf 135805189808295) (lf 7674593210272011567118) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375485) (lf 999913478834225208) (lf 3375485) (lf 3375485))) (node (node (lf 18143888187405) (lf 810743596075876398) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026932878448541828) (lf 124804099604494) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2023669) (lf 999900282278576148) (lf 2023669) (lf 2023669)) (lf 95666572001326)) (node (node (lf 88859811084653856798556166) (lf 837768494790950964) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 990904631520952460) (lf 124807320944688) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3211529) (lf 7969741125347505913888) (lf 3211529) (lf 3211529)) (lf 117656804573268)))) (node (node (node (node (lf 548883) (lf 119855693889626) (lf 548883) (lf 548883)) (node (lf 11342766245) (lf 1035926877187604532) (lf 11342766245) (lf 11342766245)) (node (lf 6107619411) (lf 1022431477373730878) (lf 6107619411) (lf 6107619411)) (node (lf 3227927) (lf 8560136014899087638560) (lf 3227927) (lf 3227927))) (node (node (lf 9887797112474236461060) (lf 918836583665713180) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 33538661834773) (lf 981886979791339578) (lf 33538661834773) (lf 33538661834773)) (node (lf 14832845004) (lf 999902480764993548) (lf 14832845004) (lf 14832845004)) (node (lf 3424597) (lf 999917875672842278) (lf 3424597) (lf 3424597))) (node (node (lf 84023517546404981246148614) (lf 837756396002263070) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564735) (lf 8456699988) (lf 1564735) (lf 1564735)) (node (lf 1049465172316979368) (lf 999903580410855438) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 95666571690012) (lf 999917877283455038) (lf 95666571690012) (lf 95666571690012))) (node (node (lf 14966579351) (lf 837765196658720814) (lf 14966579351) (lf 14966579351)) (node (lf 5973286981) (lf 124809469132820) (lf 5973286981) (lf 5973286981)) (node (lf 8121131061) (lf 7010483406417541988374) (lf 8121131061) (lf 8121131061)) (lf 112159112134710))) (node (node (node (lf 172037) (lf 126452763705446) (lf 172037) (lf 172037)) (node (lf 11745452171) (lf 112158642372662) (lf 11745452171) (lf 11745452171)) (node (lf 12618104419557713788950) (lf 120960775381080) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3162407) (lf 7969930276531855818784) (lf 3162407) (lf 3162407))) (node (node (lf 783713206245908614) (lf 125351037091868) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9002857885867424759972) (lf 1026932871938080844) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 811075) (lf 666610813397794830) (lf 811075) (lf 811075)) (node (lf 3473761) (lf 936853181466918960) (lf 3473761) (lf 3473761))) (node (node (lf 5972893717) (lf 837756400565698590) (lf 5972893717) (lf 5972893717)) (node (lf 1564861) (lf 1035947769519194202) (lf 1564861) (lf 1564861)) (node (lf 2056363) (lf 6789077440436839301140) (lf 2056363) (lf 2056363)) (node (lf 125353386082332) (lf 999917878491414608) (lf 125353386082332) (lf 125353386082332))) (node (node (lf 10805829785) (lf 981880382721572910) (lf 10805829785) (lf 10805829785)) (node (lf 1663051) (lf 1022435873407041568) (lf 1663051) (lf 1663051)) (node (lf 8523800631) (lf 7969822184643240591382) (lf 8523800631) (lf 8523800631)) (lf 102259816349703))) (node (node (node (lf 335889) (lf 1035914782559158300) (lf 335889) (lf 335889)) (node (lf 34637904994319) (lf 119853210615862) (lf 34637904994319) (lf 34637904994319)) (node (lf 8191327264458147414166) (lf 999877191997177868) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3424567) (lf 1044925280483147812) (lf 3424567) (lf 3424567))) (node (node (lf 10805715085) (lf 126450683084828) (lf 10805715085) (lf 10805715085)) (node (lf 31339772813353) (lf 8456405070) (lf 31339772813353) (lf 31339772813353)) (node (lf 1044961022799544484) (lf 6936696425724523053070) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3359091) (lf 127558113624112) (lf 3359091) (lf 3359091))) (node (node (lf 14698143891) (lf 981871588641816606) (lf 14698143891) (lf 14698143891)) (node (lf 55531042054213) (lf 1022407284762116108) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958121) (lf 747678905225494548) (lf 1958121) (lf 1958121)) (lf 1035914784774340638)) (node (node (lf 12148056227) (lf 98961684086836) (lf 12148056227) (lf 12148056227)) (node (lf 121510062301387) (lf 124805710217254) (lf 121510062301387) (lf 121510062301387)) (node (lf 25502318652) (lf 990910675344359446) (lf 25502318652) (lf 25502318652)) (lf 112159112544332))) (node (node (node (lf 1646761) (lf 98961684070428) (lf 1646761) (lf 1646761)) (node (lf 8781505959233624260750) (lf 918836587021303866) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311374549144) (lf 990879888347234316) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195205) (lf 6936804525309719674918) (lf 3195205) (lf 3195205))) (node (node (lf 1220629) (lf 783713203023888414) (lf 1220629) (lf 1220629)) (node (lf 1414163272303001642) (lf 117654187327572) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 9076870067985174806694) (lf 828740400520232974) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473789) (lf 1044956072177893432) (lf 3473789) (lf 3473789))) (node (node (lf 1279055281669775372) (lf 837765192095285294) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 98530627489893313900199942) (lf 1022431474152505358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007219) (lf 8560136008302017871892) (lf 2007219) (lf 2007219)) (lf 95665967710215)) (node (node (lf 783718705347707014) (lf 918833288083767348) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12322920481182758518798) (lf 127558583386160) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 3326217) (lf 828750296124882976) (lf 3326217) (lf 3326217)) (lf 9060483156)))) (node (node (node (node (lf 1138823) (lf 8926462048) (lf 1138823) (lf 1138823)) (node (lf 15637749925) (lf 1026919679543509044) (lf 15637749925) (lf 15637749925)) (node (lf 14430134419) (lf 1044959920871243838) (lf 14430134419) (lf 14430134419)) (node (lf 3490077) (lf 7969849211738563002400) (lf 3490077) (lf 3490077))) (node (node (lf 1171471) (lf 981886979388424220) (lf 1171471) (lf 1171471)) (node (lf 33538661720085) (lf 102262635233338) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610245099679) (lf 7969876222341210996748) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277145) (lf 972878680487821360) (lf 3277145) (lf 3277145))) (node (node (lf 118208171532435) (lf 963857187447685150) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638576082975) (lf 117656200675414) (lf 34638576082975) (lf 34638576082975)) (node (lf 892971) (lf 7969885230639977381902) (lf 892971) (lf 892971)) (node (lf 98965106622492) (lf 7969930296323065118788) (lf 98965106622492) (lf 98965106622492))) (node (node (lf 122606218043535) (lf 95663954706478) (lf 122606218043535) (lf 122606218043535)) (node (lf 7047159881) (lf 1022425977131155478) (lf 7047159881) (lf 7047159881)) (node (lf 7852564565) (lf 999889287296352278) (lf 7852564565) (lf 7852564565)) (lf 8926167094))) (node (node (node (lf 1220741) (lf 8926511224) (lf 1220741) (lf 1220741)) (node (lf 11476967565) (lf 125351037091894) (lf 11476967565) (lf 11476967565)) (node (lf 122610110881991) (lf 1044959922616074328) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326247) (lf 990910676015448096) (lf 3326247) (lf 3326247))) (node (node (lf 2214731791) (lf 6443139100) (lf 2214731791) (lf 2214731791)) (node (lf 9002857885867424645268) (lf 8043744298613848326220) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1859747) (lf 990873291411587086) (lf 1859747) (lf 1859747)) (node (lf 3424613) (lf 972885277557686320) (lf 3424613) (lf 3424613))) (node (node (lf 10268893333) (lf 86869472296990) (lf 10268893333) (lf 10268893333)) (node (lf 12685090977) (lf 125352782102624) (lf 12685090977) (lf 12685090977)) (node (lf 7315693645) (lf 6789122476433113088020) (lf 7315693645) (lf 7315693645)) (node (lf 8053293063) (lf 1044957173300133968) (lf 8053293063) (lf 8053293063))) (node (node (lf 11208532131) (lf 981880384734838830) (lf 11208532131) (lf 11208532131)) (node (lf 6107521091) (lf 138003608764448) (lf 6107521091) (lf 6107521091)) (node (lf 16577781975) (lf 7969840199041750106134) (lf 16577781975) (lf 16577781975)) (lf 102263507648570))) (node (node (node (lf 79791760605869320014184452) (lf 95661135872028) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169870) (lf 119855223881782) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076798001593970114710) (lf 6789068428839538032652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277113) (lf 8560118002699601379364) (lf 3277113) (lf 3277113))) (node (node (lf 1204243) (lf 125352379449372) (lf 1204243) (lf 1204243)) (node (lf 66524279119913) (lf 117655797940302) (lf 66524279119913) (lf 66524279119913)) (node (lf 108203214782563847118798918) (lf 7969714093854136991758) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3252619) (lf 990895284463042616) (lf 3252619) (lf 3252619))) (node (node (lf 14698373267) (lf 86869875097630) (lf 14698373267) (lf 14698373267)) (node (lf 97926681115941660810297348) (lf 1022425976460066828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 974965) (lf 846758097833033748) (lf 974965) (lf 974965)) (lf 86870479323166)) (node (node (lf 15369314469) (lf 98964100005940) (lf 15369314469) (lf 15369314469)) (node (lf 121509793849485) (lf 1022425978204897318) (lf 121509793849485) (lf 121509793849485)) (node (lf 1720444884563640382) (lf 1044957169407819798) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 117656804573262))) (node (node (node (lf 9597722763) (lf 98964502642716) (lf 9597722763) (lf 9597722763)) (node (lf 167129056083984) (lf 1035930175722340410) (lf 167129056083984) (lf 167129056083984)) (node (lf 14564262040) (lf 846753699786522636) (lf 14564262040) (lf 14564262040)) (node (lf 3342661) (lf 7010609516003201613862) (lf 3342661) (lf 3342661))) (node (node (lf 83417800140907063963435012) (lf 810734797969588254) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819325099) (lf 117656200593492) (lf 12819325099) (lf 12819325099)) (node (lf 57731273498665) (lf 120955808907278) (lf 57731273498665) (lf 57731273498665)) (node (lf 3383707) (lf 990900782289698876) (lf 3383707) (lf 3383707))) (node (node (lf 34636831121423) (lf 95663954509870) (lf 34636831121423) (lf 34636831121423)) (node (lf 127008023060679) (lf 1022407285298987028) (lf 127008023060679) (lf 127008023060679)) (node (lf 2023603) (lf 990899680093700116) (lf 2023603) (lf 2023603)) (lf 98961281417221)) (node (node (lf 1035923583015338118) (lf 98964100202548) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750412361) (lf 1022431476971077688) (lf 53331750412361) (lf 53331750412361)) (node (lf 3162383) (lf 936836688792387616) (lf 3162383) (lf 3162383)) (lf 8053751815))))) (node (node (node (node (node (lf 155653) (lf 1035945571099918422) (lf 155653) (lf 155653)) (node (lf 7046766631) (lf 8043744285419708792884) (lf 7046766631) (lf 7046766631)) (node (lf 12396644407632368042000) (lf 1044959920468590648) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3195157) (lf 7010591498306157215776) (lf 3195157) (lf 3195157))) (node (node (lf 11476787339) (lf 117653515976732) (lf 11476787339) (lf 11476787339)) (node (lf 12550840499) (lf 1026922976333430842) (lf 12550840499) (lf 12550840499)) (node (lf 14967087323) (lf 6936804511016068513804) (lf 14967087323) (lf 14967087323)) (node (lf 3359055) (lf 990896382766727206) (lf 3359055) (lf 3359055))) (node (node (lf 810731505810817156) (lf 7896017198347805163550) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094124061) (lf 8053850196) (lf 4094124061) (lf 4094124061)) (node (lf 13282128667113555558440) (lf 999900281875922958) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3539327) (lf 122060556173372) (lf 3539327) (lf 3539327))) (node (node (lf 10805829775) (lf 7527109347266800336942) (lf 10805829775) (lf 10805829775)) (node (lf 1035945575462789254) (lf 1022424877485293588) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1859763) (lf 990910675210141716) (lf 1859763) (lf 1859763)) (lf 1035926879402246196))) (node (node (node (lf 1335435) (lf 9060728928) (lf 1335435) (lf 1335435)) (node (lf 3959775267) (lf 102260219002934) (lf 3959775267) (lf 3959775267)) (node (lf 12544308436063486623812) (lf 124809335324742) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3211553) (lf 7969876233336327274528) (lf 3211553) (lf 3211553))) (node (node (lf 81605370651179753903570950) (lf 112155823800348) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103916265447589) (lf 1035930176930496570) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287299617) (lf 999917873928011788) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440987) (lf 882808885621522480) (lf 3440987) (lf 3440987))) (node (node (lf 1253401) (lf 86869472100382) (lf 1253401) (lf 1253401)) (node (lf 69823216672799) (lf 117656200872022) (lf 69823216672799) (lf 69823216672799)) (node (lf 614443) (lf 999913476015652878) (lf 614443) (lf 614443)) (node (lf 112159246352412) (lf 122060556238916) (lf 112159246352412) (lf 112159246352412))) (node (node (lf 53328528793625) (lf 95663954755630) (lf 53328528793625) (lf 53328528793625)) (node (lf 14027399365) (lf 138003608682518) (lf 14027399365) (lf 14027399365)) (node (lf 2023543) (lf 999890386807996438) (lf 2023543) (lf 2023543)) (lf 125351036895239))) (node (node (node (lf 188423) (lf 86865042718748) (lf 188423) (lf 188423)) (node (lf 12617859212) (lf 125351037141046) (lf 12617859212) (lf 12617859212)) (node (lf 135804250415255) (lf 138004280344680) (lf 135804250415255) (lf 135804250415255)) (node (lf 3244337) (lf 1044957170078908448) (lf 3244337) (lf 3244337))) (node (node (lf 5435957261) (lf 117654187327516) (lf 5435957261) (lf 5435957261)) (node (lf 31339772698647) (lf 112158239883340) (lf 31339772698647) (lf 31339772698647)) (node (lf 107598678076771388835266596) (lf 6789077437138304417806) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457383) (lf 122059078811696) (lf 3457383) (lf 3457383))) (node (node (lf 12416393365) (lf 86869472346142) (lf 12416393365) (lf 12416393365)) (node (lf 4765294659) (lf 1035953267077333092) (lf 4765294659) (lf 4765294659)) (node (lf 7449927727) (lf 999887088138846228) (lf 7449927727) (lf 7449927727)) (lf 86865042718727)) (node (node (lf 12013887651) (lf 8486529190285791756334) (lf 12013887651) (lf 12013887651)) (node (lf 14698504331) (lf 1022420480512458788) (lf 14698504331) (lf 14698504331)) (node (lf 13872496543863466033208) (lf 999903580947726358) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 1035930175722176519))) (node (node (node (lf 1187973) (lf 1026916379263352860) (lf 1187973) (lf 1187973)) (node (lf 105015105872015) (lf 1035953265466703926) (lf 105015105872015) (lf 105015105872015)) (node (lf 66526963769431) (lf 8559955859918876213260) (lf 66526963769431) (lf 66526963769431)) (node (lf 3506491) (lf 999913477492047908) (lf 3506491) (lf 3506491))) (node (node (lf 12013707411) (lf 6641611579735509680158) (lf 12013707411) (lf 12013707411)) (node (lf 12416622761) (lf 8053850190) (lf 12416622761) (lf 12416622761)) (node (lf 135805324288167) (lf 6789149494732342476814) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473785) (lf 990900782021263416) (lf 3473785) (lf 3473785))) (node (node (lf 119859250970762) (lf 86869875294238) (lf 119859250970762) (lf 119859250970762)) (node (lf 918844288368394372) (lf 1044959917515800588) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 974899) (lf 6936804515414115024916) (lf 974899) (lf 974899)) (lf 95666437734446)) (node (node (lf 56628540153895) (lf 7896044232040197341236) (lf 56628540153895) (lf 56628540153895)) (node (lf 990906280989769924) (lf 124806918242352) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3514795) (lf 6789149504627947126816) (lf 3514795) (lf 3514795)) (lf 126450682937349)))) (node (node (node (node (lf 286731) (lf 1026940568519524357) (lf 286731) (lf 286731)) (node (lf 3825606697) (lf 981883682867068980) (lf 3825606697) (lf 3825606697)) (node (lf 5839167571) (lf 124809335242812) (lf 5839167571) (lf 5839167571)) (node (lf 3326229) (lf 7674692299359418548256) (lf 3326229) (lf 3326229))) (node (node (lf 1155085) (lf 126450682740764) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 963872581281824826) (lf 12550824083) (lf 12550824083)) (node (lf 14967070923) (lf 999900281741705228) (lf 14967070923) (lf 14967070923)) (node (lf 3260753) (lf 990906278371524646) (lf 3260753) (lf 3260753))) (node (node (lf 47832447049751) (lf 8486313008707584557086) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548475) (lf 125352782102612) (lf 1548475) (lf 1548475)) (node (lf 15638257865) (lf 990895281644470286) (lf 15638257865) (lf 15638257865)) (node (lf 86863432089605) (lf 990906279982137406) (lf 86863432089605) (lf 86863432089605))) (node (node (lf 122606352326799) (lf 837765194645454894) (lf 122606352326799) (lf 122606352326799)) (node (lf 5973286983) (lf 1022435872601735188) (lf 5973286983) (lf 5973286983)) (node (lf 991349) (lf 6125039690877872898070) (lf 991349) (lf 991349)) (lf 98964502642695))) (node (node (node (lf 1597603) (lf 125352782102535) (lf 1597603) (lf 1597603)) (node (lf 1400971) (lf 102263037575222) (lf 1400971) (lf 1400971)) (node (lf 1761367) (lf 124809335406672) (lf 1761367) (lf 1761367)) (node (lf 3227941) (lf 7969885240535582031904) (lf 3227941) (lf 3227941))) (node (node (lf 96217938911371) (lf 112158239719452) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915996881045) (lf 112158642389068) (lf 103915996881045) (lf 103915996881045)) (node (lf 1585320401054597152) (lf 5903624714399380570126) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3375457) (lf 120958896013360) (lf 3375457) (lf 3375457))) (node (node (lf 5972893719) (lf 837756398552432670) (lf 5972893719) (lf 5972893719)) (node (lf 12819325087) (lf 8486529214475047567450) (lf 12819325087) (lf 12819325087)) (node (lf 1958059) (lf 1044956069359321102) (lf 1958059) (lf 1958059)) (node (lf 117656804573212) (lf 999917877820325958) (lf 117656804573212) (lf 117656804573212))) (node (node (lf 10625473221738958618640) (lf 963865984212058158) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15638077641) (lf 1022418281220735008) (lf 15638077641) (lf 15638077641)) (node (lf 8121147447) (lf 6936804516513626652694) (lf 8121147447) (lf 8121147447)) (lf 8926511158))) (node (node (node (lf 1237127) (lf 86867055984668) (lf 1237127) (lf 1237127)) (node (lf 34637904994343) (lf 1026938369496236086) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609976533143) (lf 639588116121894924) (lf 122609976533143) (lf 122609976533143)) (node (lf 3424565) (lf 846766893926055972) (lf 3424565) (lf 3424565))) (node (node (lf 9731956877) (lf 119854821228572) (lf 9731956877) (lf 9731956877)) (node (lf 93696104703966975552176150) (lf 112158642733132) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134705543946405) (lf 6125039686479826386958) (lf 134705543946405) (lf 134705543946405)) (node (lf 3359083) (lf 120960775290928) (lf 3359083) (lf 3359083))) (node (node (lf 14564139161) (lf 8412697169198452523038) (lf 14564139161) (lf 14564139161)) (node (lf 13624729795) (lf 1022398488668962828) (lf 13624729795) (lf 13624729795)) (node (lf 1958119) (lf 7010501419716539875348) (lf 1958119) (lf 1958119)) (lf 1026907583170199557)) (node (node (lf 10773132748219717271556) (lf 95665968316462) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12249124497688531386380) (lf 138003474579492) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056379) (lf 999907978994302998) (lf 2056379) (lf 2056379)) (lf 102263642112058))) (node (node (node (lf 1646737) (lf 837768490630152220) (lf 1646737) (lf 1646737)) (node (lf 1071952929991475342) (lf 126452293746742) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103972048106303450790821912) (lf 720652909414711308) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3350935) (lf 120957419520038) (lf 3350935) (lf 3350935))) (node (node (lf 14161207443) (lf 783713201815928862) (lf 14161207443) (lf 14161207443)) (node (lf 11584834534455804051498) (lf 126451891093582) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 9076870068535266394310) (lf 7969741115451901263886) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391869) (lf 990910677626060856) (lf 3391869) (lf 3391869))) (node (node (lf 33537319477269) (lf 810743596881182766) (lf 33537319477269) (lf 33537319477269)) (node (lf 1630279) (lf 1022418280012775438) (lf 1630279) (lf 1630279)) (node (lf 2056437) (lf 7674692292762348781588) (lf 2056437) (lf 2056437)) (lf 95665565057029)) (node (node (lf 88859811120682653817520134) (lf 837768495193604148) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523106831) (lf 124808529051696) (lf 44535523106831) (lf 44535523106831)) (node (lf 3227913) (lf 990883188224344096) (lf 3227913) (lf 3227913)) (lf 6443139077)))) (node (node (node (node (lf 548899) (lf 125353251864672) (lf 548899) (lf 548899)) (node (lf 12416524455) (lf 98964100350004) (lf 12416524455) (lf 12416524455)) (node (lf 5839151171) (lf 120959030550590) (lf 5839151171) (lf 5839151171)) (node (lf 3277079) (lf 7231979448788838760480) (lf 3277079) (lf 3277079))) (node (node (lf 13758472331) (lf 102259816349724) (lf 13758472331) (lf 13758472331)) (node (lf 33538930286629) (lf 981886981804605498) (lf 33538930286629) (lf 33538930286629)) (node (lf 1810650) (lf 8560136003903971360780) (lf 1810650) (lf 1810650)) (node (lf 3424599) (lf 1044956070969933862) (lf 3424599) (lf 3424599))) (node (node (lf 84023517546408279848181766) (lf 918821190502891550) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638576148527) (lf 981902372954128470) (lf 34638576148527) (lf 34638576148527)) (node (lf 909421) (lf 8560145012202737745934) (lf 909421) (lf 909421)) (node (lf 98959536390149) (lf 122060556189758) (lf 98959536390149) (lf 98959536390149))) (node (node (lf 12819095695) (lf 918829989951537198) (lf 12819095695) (lf 12819095695)) (node (lf 7047028805) (lf 1044959918052671508) (lf 7047028805) (lf 7047028805)) (node (lf 958565) (lf 7969714098252183502870) (lf 958565) (lf 958565)) (lf 8926117942))) (node (node (node (lf 303109) (lf 126452293746695) (lf 303109) (lf 303109)) (node (lf 12550758563) (lf 5637783606) (lf 12550758563) (lf 12550758563)) (node (lf 103367511405016791359471638) (lf 124809335472216) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227943) (lf 990906277968871456) (lf 3227943) (lf 3227943))) (node (node (lf 783713206178758790) (lf 8053702684) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759956) (lf 1035940071327039564) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1876195) (lf 7010429358823966933006) (lf 1876195) (lf 1876195)) (node (lf 3490145) (lf 120959030247472) (lf 3490145) (lf 3490145))) (node (node (lf 3825475609) (lf 918821193455861790) (lf 3825475609) (lf 3825475609)) (node (lf 12819308705) (lf 119855224127578) (lf 12819308705) (lf 12819308705)) (node (lf 1663147) (lf 990874391325884436) (lf 1663147) (lf 1663147)) (node (lf 126450682527749) (lf 8560262142076933308496) (lf 126450682527749) (lf 126450682527749))) (node (node (lf 10805829777) (lf 8412697177994545545262) (lf 10805829777) (lf 10805829777)) (node (lf 5302231115) (lf 124809335013408) (lf 5302231115) (lf 5302231115)) (node (lf 7986798679) (lf 990893083158052886) (lf 7986798679) (lf 7986798679)) (lf 102263641718842))) (node (node (node (lf 335897) (lf 86869471903772) (lf 335897) (lf 335897)) (node (lf 34637770743823) (lf 1026940568519524406) (lf 34637770743823) (lf 34637770743823)) (node (lf 9076798002144061571222) (lf 5903624713299868942348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178809) (lf 6936804524210208047140) (lf 3178809) (lf 3178809))) (node (node (lf 14026940557) (lf 8053850140) (lf 14026940557) (lf 14026940557)) (node (lf 66524279136309) (lf 117654187327566) (lf 66524279136309) (lf 66524279136309)) (node (lf 1099004218327990436) (lf 7010483402019495477262) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391859) (lf 127558247841840) (lf 3391859) (lf 3391859))) (node (node (lf 12550660235) (lf 1026907583170740254) (lf 12550660235) (lf 12550660235)) (node (lf 55531042086981) (lf 124803965386764) (lf 55531042086981) (lf 55531042086981)) (node (lf 1958097) (lf 7010510426915794632724) (lf 1958097) (lf 1958097)) (lf 86870479274014)) (node (node (lf 15369281699) (lf 981883680853508148) (lf 15369281699) (lf 15369281699)) (node (lf 114912724082829) (lf 1022418281623388198) (lf 114912724082829) (lf 114912724082829)) (node (lf 25502253116) (lf 999917874599100438) (lf 25502253116) (lf 25502253116)) (lf 112159246762060))) (node (node (node (lf 7379454317793767374980) (lf 981883680853491740) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1369121227842846736) (lf 102260219166778) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14564376728) (lf 999887087601975308) (lf 14564376728) (lf 14564376728)) (node (lf 3227973) (lf 7674674288259443916838) (lf 3227973) (lf 3227973))) (node (node (lf 46732801122323) (lf 8412499010814847860766) (lf 46732801122323) (lf 46732801122323)) (node (lf 1414164371814629418) (lf 1026938369496236116) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1908841) (lf 846754799298150414) (lf 1908841) (lf 1908841)) (node (lf 3506557) (lf 990896384243122236) (lf 3506557) (lf 3506557))) (node (node (lf 1302559) (lf 918829986595913774) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 1022435872199081998) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056439) (lf 7674701299961603538964) (lf 2056439) (lf 2056439)) (lf 95666572345390)) (node (node (lf 8486285992611741450374) (lf 918833288486420532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12322920480632667160590) (lf 1022420481854636088) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 3195149) (lf 846764694902800416) (lf 3195149) (lf 3195149)) (lf 125353251864660)))) (node (node (node (node (lf 1204359) (lf 8053850119) (lf 1204359) (lf 1204359)) (node (lf 15637881001) (lf 1035926878395613236) (lf 15637881001) (lf 15637881001)) (node (lf 14698569923) (lf 124809335308356) (lf 14698569923) (lf 14698569923)) (node (lf 3522845) (lf 990896382364074016) (lf 3522845) (lf 3522845))) (node (node (lf 25840603766799) (lf 102261024309276) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593337380) (lf 102263037886522) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967062742) (lf 8560172032700990390284) (lf 14967062742) (lf 14967062742)) (node (lf 3293529) (lf 120958627545136) (lf 3293529) (lf 3293529))) (node (node (lf 711652314142883974) (lf 981871586225602590) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 69823216705583) (lf 1026938370838528086) (lf 69823216705583) (lf 69823216705583)) (node (lf 909387) (lf 990900779202691086) (lf 909387) (lf 909387)) (node (lf 3624108037) (lf 990906280384790596) (lf 3624108037) (lf 3624108037))) (node (node (lf 8191210140627843072142) (lf 1035923578652573742) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13490512069) (lf 1022431474689376278) (lf 13490512069) (lf 13490512069)) (node (lf 7852564533) (lf 6936723451720333836310) (lf 7852564533) (lf 7852564533)) (lf 119855693643830))) (node (node (node (lf 1351813) (lf 8456699911) (lf 1351813) (lf 1351813)) (node (lf 12684976269) (lf 126450682937398) (lf 12684976269) (lf 12684976269)) (node (lf 135804653084887) (lf 14899970147) (lf 135804653084887) (lf 135804653084887)) (node (lf 3359023) (lf 999917875270189088) (lf 3359023) (lf 3359023))) (node (node (lf 3288473615) (lf 125351037141020) (lf 3288473615) (lf 3288473615)) (node (lf 34638441930803) (lf 963882478497087564) (lf 34638441930803) (lf 34638441930803)) (node (lf 1876069) (lf 999880490666328078) (lf 1876069) (lf 1876069)) (node (lf 3457381) (lf 120959432949808) (lf 3457381) (lf 3457381))) (node (node (lf 10805780631) (lf 86869874950174) (lf 10805780631) (lf 10805780631)) (node (lf 1548473) (lf 126451891093600) (lf 1548473) (lf 1548473)) (node (lf 893005) (lf 7010483405318030360596) (lf 893005) (lf 893005)) (node (lf 9060679708) (lf 122060556402776) (lf 9060679708) (lf 9060679708))) (node (node (lf 11476967587) (lf 1026916379263762478) (lf 11476967587) (lf 11476967587)) (node (lf 13758980291) (lf 1044959918857977888) (lf 13758980291) (lf 13758980291)) (node (lf 16577773782) (lf 990895282181341206) (lf 16577773782) (lf 16577773782)) (lf 102263641866298))) (node (node (node (lf 1187975) (lf 837765192095219740) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122137102) (lf 125351037239350) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1777753) (lf 7231790286609372577804) (lf 1777753) (lf 1777753)) (node (lf 3309881) (lf 990895283120865316) (lf 3309881) (lf 3309881))) (node (node (lf 1543675923) (lf 125352782102556) (lf 1543675923) (lf 1543675923)) (node (lf 66524279119897) (lf 117656200593486) (lf 66524279119897) (lf 66524279119897)) (node (lf 108203214782563847118798886) (lf 990879888481452046) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375481) (lf 999902483717783608) (lf 3375481) (lf 3375481))) (node (node (lf 14698373259) (lf 8486529181489698734110) (lf 14698373259) (lf 14698373259)) (node (lf 97926681115943860034904068) (lf 1022431474018287628) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 958547) (lf 855765297221992468) (lf 958547) (lf 958547)) (lf 810743599498428462)) (node (node (lf 15369412773) (lf 98964502659124) (lf 15369412773) (lf 15369412773)) (node (lf 121510062301381) (lf 1022431475763118118) (lf 121510062301381) (lf 121510062301381)) (node (lf 210015244697662) (lf 738678303040503840) (lf 210015244697662) (lf 210015244697662)) (lf 119852807864327))) (node (node (node (lf 1155211) (lf 102258474139676) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 102262635085882) (lf 1466419) (lf 1466419)) (node (lf 190221619183690) (lf 936825693676109836) (lf 190221619183690) (lf 190221619183690)) (node (lf 3162439) (lf 7969840207837843128358) (lf 3162439) (lf 3162439))) (node (node (lf 83418980732527781374738436) (lf 6862999530218191224862) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227824150620029098) (lf 119853210615892) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66527500755017) (lf 122055320535054) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408255) (lf 990906279847919676) (lf 3408255) (lf 3408255))) (node (node (lf 34636696838159) (lf 1026916379263418414) (lf 34636696838159) (lf 34636696838159)) (node (lf 127008023044291) (lf 1022408384810631188) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056419) (lf 999906879348441108) (lf 2056419) (lf 2056419)) (lf 98961281417223)) (node (node (lf 1384489) (lf 98964502855732) (lf 1384489) (lf 1384489)) (node (lf 53331750412305) (lf 1022435875017654328) (lf 53331750412305) (lf 53331750412305)) (node (lf 3211535) (lf 972865486348222496) (lf 3211535) (lf 3211535)) (lf 9060679764))))) (node (node (node (node (node (lf 286725) (lf 117655797940229) (lf 286725) (lf 286725)) (node (lf 3288670245) (lf 963869284357554228) (lf 3288670245) (lf 3288670245)) (node (lf 14027432137) (lf 1022421581634715708) (lf 14027432137) (lf 14027432137)) (node (lf 3227925) (lf 7969822190140798730272) (lf 3227925) (lf 3227925))) (node (node (lf 13624270987) (lf 119852807667740) (lf 13624270987) (lf 13624270987)) (node (lf 12148170915) (lf 1035930175722389562) (lf 12148170915) (lf 12148170915)) (node (lf 14832853203) (lf 7231952416195958210572) (lf 14832853203) (lf 14832853203)) (node (lf 3457359) (lf 999903582021468198) (lf 3457359) (lf 3457359))) (node (node (lf 98966046916740) (lf 8043591150937750011934) (lf 98966046916740) (lf 98966046916740)) (node (lf 4094074909) (lf 8456503380) (lf 4094074909) (lf 4094074909)) (node (lf 13282196222757233557544) (lf 7010609502809062080526) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 9059926021) (lf 1044956072446328892) (lf 9059926021) (lf 9059926021))) (node (node (lf 12819112095) (lf 837765193437495342) (lf 12819112095) (lf 12819112095)) (node (lf 1646665) (lf 1130511268542185492) (lf 1646665) (lf 1646665)) (node (lf 1728691) (lf 999917874464882708) (lf 1728691) (lf 1728691)) (lf 98964972961844))) (node (node (node (lf 1597579) (lf 1035953265466703877) (lf 1597579) (lf 1597579)) (node (lf 1433771) (lf 102261024309302) (lf 1433771) (lf 1433771)) (node (lf 12544182333624451366932) (lf 124809469542470) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3244321) (lf 999906880153747488) (lf 3244321) (lf 3244321))) (node (node (lf 81605370723237347941498886) (lf 112156629106716) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101716973625493) (lf 1035930177333149754) (lf 101716973625493) (lf 101716973625493)) (node (lf 193520556769360) (lf 122060555780108) (lf 193520556769360) (lf 193520556769360)) (node (lf 3473755) (lf 891816085010481200) (lf 3473755) (lf 3473755))) (node (node (lf 1677910037) (lf 86869874753566) (lf 1677910037) (lf 1677910037)) (node (lf 69823216607263) (lf 1026940568519573594) (lf 69823216607263) (lf 69823216607263)) (node (lf 13355938164704931299370) (lf 990910674807488526) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 5234720773) (lf 7969930297422576746566) (lf 5234720773) (lf 5234720773))) (node (node (lf 53328528793617) (lf 1026916379263664174) (lf 53328528793617) (lf 53328528793617)) (node (lf 14564270277) (lf 1044959918186889238) (lf 14564270277) (lf 14564270277)) (node (lf 8523817079) (lf 846759197344661526) (lf 8523817079) (lf 8523817079)) (lf 8926462006))) (node (node (node (lf 319495) (lf 837756396002066460) (lf 319495) (lf 319495)) (node (lf 103365502861452) (lf 8053751862) (lf 103365502861452) (lf 103365502861452)) (node (lf 122609976631495) (lf 127558584352872) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260721) (lf 747687701318516772) (lf 3260721) (lf 3260721))) (node (node (lf 3288604689) (lf 117655797940252) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 112158642536524) (lf 34638307581975) (lf 34638307581975)) (node (lf 134705812644037) (lf 6936651389728249266190) (lf 134705812644037) (lf 134705812644037)) (node (lf 3228009) (lf 972891874627551280) (lf 3228009) (lf 3228009))) (node (node (lf 14563877013) (lf 86869874999326) (lf 14563877013) (lf 14563877013)) (node (lf 5570601027) (lf 125352782266468) (lf 5570601027) (lf 5570601027)) (node (lf 8523735119) (lf 8560009907512451268628) (lf 8523735119) (lf 8523735119)) (lf 918821194462494750)) (node (node (lf 8338730055520019054755) (lf 1026916380605972526) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 1022421580024102948) (lf 1679437) (lf 1679437)) (node (lf 13872496543862660726840) (lf 999906879482658838) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 102262634921989))) (node (node (node (lf 1384581) (lf 95665565057052) (lf 1384581) (lf 1384581)) (node (lf 131403384938639) (lf 125352379449398) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526963769429) (lf 7969669056758351577100) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522875) (lf 828753594659766310) (lf 3522875) (lf 3522875))) (node (node (lf 14161191059) (lf 783713200205316126) (lf 14161191059) (lf 14161191059)) (node (lf 12416622745) (lf 8456503374) (lf 12416622745) (lf 12416622745)) (node (lf 128108608413863) (lf 6936723447322287325198) (lf 128108608413863) (lf 128108608413863)) (node (lf 3187075) (lf 7969930289725995352120) (lf 3187075) (lf 3187075))) (node (node (lf 119859250872458) (lf 810743594062610478) (lf 119859250872458) (lf 119859250872458)) (node (lf 8412634141899923931268) (lf 1022407284896333838) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 679987) (lf 7969822183543728963604) (lf 679987) (lf 679987)) (lf 95666571952174)) (node (node (lf 56628540203047) (lf 8043618184630142189620) (lf 56628540203047) (lf 56628540203047)) (node (lf 936861435992506508) (lf 124807186710576) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3383707) (lf 7010510433512864399392) (lf 3383707) (lf 3383707)) (lf 8456355847)))) (node (node (node (node (lf 548875) (lf 1026940568519524359) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 981883683269722164) (lf 7046832169) (lf 7046832169)) (node (lf 6107603027) (lf 138003474776124) (lf 6107603027) (lf 6107603027)) (node (lf 3162391) (lf 990895282852429856) (lf 3162391) (lf 3162391))) (node (node (lf 9887580933094851559428) (lf 8053506076) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 837768498751226002) (lf 963872582892437562) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9224371956933029675210) (lf 7674692288364302270476) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3342673) (lf 999913477626265638) (lf 3342673) (lf 3342673))) (node (node (lf 84022336846697872777953286) (lf 810734802398773278) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685107381) (lf 126451891093588) (lf 12685107381) (lf 12685107381)) (node (lf 15638257833) (lf 999902480899211278) (lf 15638257833) (lf 15638257833)) (node (lf 86863432089607) (lf 999913479236878398) (lf 86863432089607) (lf 86863432089607))) (node (node (lf 10671546511) (lf 8412553062806469427246) (lf 10671546511) (lf 10671546511)) (node (lf 7047028807) (lf 124809334915092) (lf 7047028807) (lf 7047028807)) (node (lf 8121131109) (lf 720658406972850198) (lf 8121131109) (lf 8121131109)) (lf 98965107228724))) (node (node (node (lf 7158066364012550996100) (lf 126451891093509) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 1026932871938015286) (lf 11745452195) (lf 11745452195)) (node (lf 48934106488855) (lf 124809469624400) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260709) (lf 990900780410650656) (lf 3260709) (lf 3260709))) (node (node (lf 711647915559436422) (lf 112158642372636) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702322458773) (lf 963882476215369804) (lf 134702322458773) (lf 134702322458773)) (node (lf 827491) (lf 6051198666989325418510) (lf 827491) (lf 827491)) (node (lf 3408225) (lf 122058407641136) (lf 3408225) (lf 3408225))) (node (node (lf 2214797333) (lf 8412553054010376405022) (lf 2214797333) (lf 2214797333)) (node (lf 12819226783) (lf 1026940569861783642) (lf 12819226783) (lf 12819226783)) (node (lf 1859787) (lf 1044957168870948878) (lf 1859787) (lf 1859787)) (node (lf 119855827861532) (lf 8560262136579375169606) (lf 119855827861532) (lf 119855827861532))) (node (node (lf 10625756950164884619280) (lf 963865985822670894) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15638143177) (lf 1022421579755667488) (lf 15638143177) (lf 15638143177)) (node (lf 8523800679) (lf 7010591492808599076886) (lf 8523800679) (lf 8523800679)) (lf 8456159239))) (node (node (node (lf 1368199) (lf 86867861291036) (lf 1368199) (lf 1368199)) (node (lf 26941189316623) (lf 117655797940278) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804653068439) (lf 7969633027961332547596) (lf 135804653068439) (lf 135804653068439)) (node (lf 3522869) (lf 936838887815643172) (lf 3522869) (lf 3522869))) (node (node (lf 10805715087) (lf 119855223881756) (lf 10805715087) (lf 10805715087)) (node (lf 93696104730988573316399126) (lf 6443139150) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1099005867797004484) (lf 720654008926339086) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3285391) (lf 122060286918704) (lf 3285391) (lf 3285391))) (node (node (lf 7969822190145161576596) (lf 8486484145493424947230) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8338874188302428700867) (lf 1022399588180606988) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958063) (lf 7231862348601457147924) (lf 1958063) (lf 1958063)) (lf 1026907585519583262)) (node (node (lf 10773348921001831055364) (lf 837768490630168628) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12249124496039062568972) (lf 124809469263908) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 25502318700) (lf 990906277297782806) (lf 25502318700) (lf 25502318700)) (lf 112155421147143))) (node (node (node (lf 1384601) (lf 918833285130780700) (lf 1384601) (lf 1384601)) (node (lf 1071961176664260750) (lf 8456699958) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103972048137830297584074776) (lf 6789122472035066576908) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3547567) (lf 122056931147814) (lf 3547567) (lf 3547567))) (node (node (lf 1466515) (lf 783713202218582046) (lf 1466515) (lf 1466515)) (node (lf 1414164371881812018) (lf 126452293746766) (lf 1414164371881812018) (lf 1414164371881812018)) (node (lf 9076870068535266394278) (lf 990883187016384526) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3416479) (lf 999917876880801848) (lf 3416479) (lf 3416479))) (node (node (lf 33537319477261) (lf 810743598491795502) (lf 33537319477261) (lf 33537319477261)) (node (lf 47834058006599) (lf 1022420479036063758) (lf 47834058006599) (lf 47834058006599)) (node (lf 2007267) (lf 990895282047123476) (lf 2007267) (lf 2007267)) (lf 95666438078510)) (node (node (lf 88859811120685952419553286) (lf 918833285265195060) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12322785372643846045710) (lf 15235514416) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 3260681) (lf 999890387479085088) (lf 3260681) (lf 3260681)) (lf 8926265428)))) (node (node (node (node (lf 1138821) (lf 125353386082400) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 98964503003188) (lf 15637749927) (lf 15637749927)) (node (lf 14698602707) (lf 138003474792510) (lf 14698602707) (lf 14698602707)) (node (lf 3293463) (lf 7305766425083811184672) (lf 3293463) (lf 3293463))) (node (node (lf 13758505101) (lf 102260219002908) (lf 13758505101) (lf 13758505101)) (node (lf 33538930286613) (lf 1026922976333529146) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832845004) (lf 990896381021896716) (lf 14832845004) (lf 14832845004)) (node (lf 3211609) (lf 846777889042399280) (lf 3211609) (lf 3211609))) (node (node (lf 118207768879251) (lf 86866653528094) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638576148511) (lf 8486484176279750525014) (lf 34638576148511) (lf 34638576148511)) (node (lf 893027) (lf 7305793436785970806798) (lf 893027) (lf 893027)) (node (lf 98964972404764) (lf 1044956072580546622) (lf 98964972404764) (lf 98964972404764))) (node (node (lf 14966579343) (lf 95663149400110) (lf 14966579343) (lf 14966579343)) (node (lf 5973352521) (lf 1022408384944848918) (lf 5973352521) (lf 5973352521)) (node (lf 958549) (lf 990879889018322966) (lf 958549) (lf 958549)) (lf 5234933767))) (node (node (node (lf 565253) (lf 126452897923174) (lf 565253) (lf 565253)) (node (lf 12550758539) (lf 117653516173366) (lf 12550758539) (lf 12550758539)) (node (lf 12618104419557713690646) (lf 138003475005528) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3260711) (lf 999913477223612448) (lf 3260711) (lf 3260711))) (node (node (lf 1187857) (lf 8456355868) (lf 1187857) (lf 1187857)) (node (lf 9002839869819446395028) (lf 112158239785036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1892579) (lf 7305577264003856629774) (lf 1892579) (lf 1892579)) (node (lf 3514795) (lf 122058541875248) (lf 3514795) (lf 3514795))) (node (node (lf 5972959257) (lf 86867056377886) (lf 5972959257) (lf 5972959257)) (node (lf 1564857) (lf 1035953265466703968) (lf 1564857) (lf 1564857)) (node (lf 1126030763894587562) (lf 999881590580625428) (lf 1126030763894587562) (lf 1126030763894587562)) (node (lf 126452897726492) (lf 122060556337232) (lf 126452897726492) (lf 126452897726492))) (node (node (lf 88521290481808) (lf 8486484154289517969454) (lf 88521290481808) (lf 88521290481808)) (node (lf 6107537483) (lf 138003474546720) (lf 6107537483) (lf 6107537483)) (node (lf 7986798647) (lf 999900282412793878) (lf 7986798647) (lf 7986798647)) (lf 102263507550266))) (node (node (node (lf 598041) (lf 86869874556956) (lf 598041) (lf 598041)) (node (lf 34637770711055) (lf 1035947767908483126) (lf 34637770711055) (lf 34637770711055)) (node (lf 9076770979996205891734) (lf 6051198665889813790732) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211577) (lf 7010591500505180471332) (lf 3211577) (lf 3211577))) (node (node (lf 14027071633) (lf 8456503324) (lf 14027071633) (lf 14027071633)) (node (lf 66524279136297) (lf 1026938369496236110) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892455) (lf 7305631307199385174030) (lf 1892455) (lf 1892455)) (node (lf 3424627) (lf 7010609525898806263864) (lf 3424627) (lf 3424627))) (node (node (lf 14698143883) (lf 1035914782559698974) (lf 14698143883) (lf 14698143883)) (node (lf 97926090784102505085681668) (lf 1022418279878557708) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908945) (lf 999890386673778708) (lf 1908945) (lf 1908945)) (lf 86870345105438)) (node (node (lf 125906229436579) (lf 98962489393204) (lf 125906229436579) (lf 125906229436579)) (node (lf 121509793849541) (lf 1022420480646676518) (lf 121509793849541) (lf 121509793849541)) (node (lf 208914994790460) (lf 122060555862038) (lf 208914994790460) (lf 208914994790460)) (lf 9060384846))) (node (node (node (lf 1138699) (lf 98962489376796) (lf 1138699) (lf 1138699)) (node (lf 167129056133160) (lf 963872580610670650) (lf 167129056133160) (lf 167129056133160)) (node (lf 119311374549144) (lf 8560009903114404757516) (lf 119311374549144) (lf 119311374549144)) (node (lf 3260741) (lf 990893084231794726) (lf 3260741) (lf 3260741))) (node (node (lf 46731190542357) (lf 783713204634501150) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819341499) (lf 1035945568885194836) (lf 12819341499) (lf 12819341499)) (node (lf 66527500755045) (lf 936826793187737614) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539325) (lf 999903583497863228) (lf 3539325) (lf 3539325))) (node (node (lf 18144022421519) (lf 95662746550318) (lf 18144022421519) (lf 18144022421519)) (node (lf 98531217821732469624815622) (lf 124809334865934) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023651) (lf 990896381558767636) (lf 2023651) (lf 2023651)) (lf 918833288956182580)) (node (node (lf 1035920284480454790) (lf 963869282075787316) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1712209) (lf 1022421581366280248) (lf 1712209) (lf 1712209)) (node (lf 3244301) (lf 855771894291759136) (lf 3244301) (lf 3244301)) (lf 126452763508820)))) (node (node (node (node (lf 1335431) (lf 9060679776) (lf 1335431) (lf 1335431)) (node (lf 1044936279962468516) (lf 1035926878798266420) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14698569875) (lf 124809469526084) (lf 14698569875) (lf 14698569875)) (node (lf 3359007) (lf 999903581618815008) (lf 3359007) (lf 3359007))) (node (node (lf 43432789811215) (lf 1026922976333217820) (lf 43432789811215) (lf 43432789811215)) (node (lf 93091568025198314593337364) (lf 8486529196882861523002) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610177982622) (lf 990906276626694156) (lf 122610177982622) (lf 122610177982622)) (node (lf 3342681) (lf 122058139172912) (lf 3342681) (lf 3342681))) (node (node (lf 963853893275631750) (lf 86867861487646) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 69823216705567) (lf 1026938371241181270) (lf 69823216705567) (lf 69823216705567)) (node (lf 909355) (lf 8560181040999756775438) (lf 909355) (lf 909355)) (node (lf 3624108039) (lf 8560226106682844512324) (lf 3624108039) (lf 3624108039))) (node (node (lf 1318945) (lf 95665565319214) (lf 1318945) (lf 1318945)) (node (lf 14027399367) (lf 124809334931478) (lf 14027399367) (lf 14027399367)) (node (lf 7852433461) (lf 7231871356900223533078) (lf 7852433461) (lf 7852433461)) (lf 8926265398))) (node (node (node (lf 1613957) (lf 9060728952) (lf 1613957) (lf 1613957)) (node (lf 12684927117) (lf 8053702710) (lf 12684927117) (lf 12684927117)) (node (lf 122610110881943) (lf 15235530972) (lf 122610110881943) (lf 122610110881943)) (node (lf 3457327) (lf 8560262115688654241824) (lf 3457327) (lf 3457327))) (node (node (lf 5435957263) (lf 126450682986524) (lf 5435957263) (lf 5435957263)) (node (lf 31339772796951) (lf 963882478899740748) (lf 31339772796951) (lf 31339772796951)) (node (lf 57731139018789) (lf 5903633721598635327502) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359079) (lf 122058944577584) (lf 3359079) (lf 3359079))) (node (node (lf 12416393367) (lf 963857187447930910) (lf 12416393367) (lf 12416393367)) (node (lf 1548449) (lf 126452293746784) (lf 1548449) (lf 1548449)) (node (lf 1957999) (lf 7674566191972782178324) (lf 1957999) (lf 1957999)) (node (lf 9060728860) (lf 1044956074325377112) (lf 9060728860) (lf 9060728860))) (node (node (lf 12013838499) (lf 1035923578652721198) (lf 12013838499) (lf 12013838499)) (node (lf 14698520779) (lf 1022408385884373028) (lf 14698520779) (lf 14698520779)) (node (lf 66527500640313) (lf 999902481436082198) (lf 66527500640313) (lf 66527500640313)) (lf 1026922976333217797))) (node (node (node (lf 1253511) (lf 95662746484764) (lf 1253511) (lf 1253511)) (node (lf 91277957943849737030778894) (lf 126450683084854) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53332287348821) (lf 7674512144379207122956) (lf 53332287348821) (lf 53332287348821)) (node (lf 3359035) (lf 990896382632509476) (lf 3359035) (lf 3359035))) (node (node (lf 5570207763) (lf 126451891093532) (lf 5570207763) (lf 5570207763)) (node (lf 11511025036863824265240) (lf 119854821228622) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 108203214755541699262988326) (lf 999887087736193038) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408249) (lf 7674701319752812838968) (lf 3408249) (lf 3408249))) (node (node (lf 102265185779850) (lf 1026907584512950302) (lf 102265185779850) (lf 102265185779850)) (node (lf 112713432342723) (lf 1022435872064864268) (lf 112713432342723) (lf 112713432342723)) (node (lf 958515) (lf 936830091722620948) (lf 958515) (lf 958515)) (lf 95666571755566)) (node (node (lf 8412526037914533249156) (lf 7527109350565335220276) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912724033677) (lf 124809335062566) (lf 114912724033677) (lf 114912724033677)) (node (lf 210015244632126) (lf 7010501426313609642016) (lf 210015244632126) (lf 210015244632126)) (lf 9060483150))) (node (node (node (lf 11476770955) (lf 112155286749212) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 102263037739066) (lf 3691421747) (lf 3691421747)) (node (lf 23220412498) (lf 972854491231944716) (lf 23220412498) (lf 23220412498)) (node (lf 3211591) (lf 990895283255083046) (lf 3211591) (lf 3211591))) (node (node (lf 83418980840614172431630340) (lf 7527082316872943042590) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1548349) (lf 119855223881812) (lf 1548349) (lf 1548349)) (node (lf 66527500754985) (lf 7010591488410552565774) (lf 66527500754985) (lf 66527500754985)) (node (lf 3441023) (lf 999913479102660668) (lf 3441023) (lf 3441023))) (node (node (lf 1288063580436160526) (lf 1035923578652377134) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 963880284776317062) (lf 1022418280415428628) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2056403) (lf 999907978860085268) (lf 2056403) (lf 2056403)) (lf 98965106835508)) (node (node (lf 2751782949) (lf 981883680853753908) (lf 2751782949) (lf 2751782949)) (node (lf 53331750395977) (lf 124809335210040) (lf 53331750395977) (lf 53331750395977)) (node (lf 3244303) (lf 120957016866848) (lf 3244303) (lf 3244303)) (lf 8926511188))))) (node (node (node (node (node (lf 286727) (lf 117656804851798) (lf 286727) (lf 286727)) (node (lf 3825541157) (lf 963869284760207412) (lf 3825541157) (lf 3825541157)) (node (lf 14027432081) (lf 1022425979681292348) (lf 14027432081) (lf 14027432081)) (node (lf 3277077) (lf 990893083829141536) (lf 3277077) (lf 3277077))) (node (node (lf 1400971) (lf 6442893340) (lf 1400971) (lf 1400971)) (node (lf 12148170899) (lf 102262635135034) (lf 12148170899) (lf 12148170899)) (node (lf 14832853195) (lf 7969822179145682452492) (lf 14832853195) (lf 14832853195)) (node (lf 3490127) (lf 999906880556400678) (lf 3490127) (lf 3490127))) (node (node (lf 98966248267908) (lf 810734800788160542) (lf 98966248267908) (lf 98966248267908)) (node (lf 1423171021246464028) (lf 1035953265466703956) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 15638257893) (lf 7674692289463813898254) (lf 15638257893) (lf 15638257893)) (node (lf 8926117895) (lf 990900782423916606) (lf 8926117895) (lf 8926117895))) (node (node (lf 14966595743) (lf 837765193840148526) (lf 14966595743) (lf 14966595743)) (node (lf 4899528773) (lf 1022425976996937748) (lf 4899528773) (lf 4899528773)) (node (lf 9224480056518695862450) (lf 122060555845652) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 98964502642693))) (node (node (node (lf 1335443) (lf 125352379449351) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 1026922976333217846) (lf 1400995) (lf 1400995)) (node (lf 12544308436063486623764) (lf 1044959921408114758) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3277089) (lf 8560172043696106668064) (lf 3277089) (lf 3277089))) (node (node (lf 81605370723245044590043142) (lf 1026932871938015260) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 134702591025317) (lf 102263038083130) (lf 134702591025317) (lf 134702591025317)) (node (lf 193520556769312) (lf 1044956069225103372) (lf 193520556769312) (lf 193520556769312)) (node (lf 3490139) (lf 936852081955274800) (lf 3490139) (lf 3490139))) (node (node (lf 2214797335) (lf 837756397344473118) (lf 2214797335) (lf 2214797335)) (node (lf 11732412989545260630046) (lf 119854821277786) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1958115) (lf 999917874062229518) (lf 1958115) (lf 1958115)) (node (lf 9060335644) (lf 8560226107782356140102) (lf 9060335644) (lf 9060335644))) (node (node (lf 53328528777241) (lf 95665565368366) (lf 53328528777241) (lf 53328528777241)) (node (lf 15638012101) (lf 1022408385615937568) (lf 15638012101) (lf 15638012101)) (node (lf 8121147495) (lf 972859988790083606) (lf 8121147495) (lf 8121147495)) (lf 8053506055))) (node (node (node (lf 581639) (lf 918821190502694940) (lf 581639) (lf 581639)) (node (lf 12617810060) (lf 8456405046) (lf 12617810060) (lf 12617810060)) (node (lf 122609976631447) (lf 5460875833932270125068) (lf 122609976631447) (lf 122609976631447)) (node (lf 3309873) (lf 8560036937906308562980) (lf 3309873) (lf 3309873))) (node (node (lf 5436088337) (lf 117656200593436) (lf 5436088337) (lf 5436088337)) (node (lf 93696104730989123407855654) (lf 1026932873280389196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705812644005) (lf 990874390923231246) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309929) (lf 120960238354480) (lf 3309929) (lf 3309929))) (node (node (lf 12416458905) (lf 963857189729648670) (lf 12416458905) (lf 12416458905)) (node (lf 13356277955) (lf 126452293894246) (lf 13356277955) (lf 13356277955)) (node (lf 8523735087) (lf 738671705970737172) (lf 8523735087) (lf 8523735087)) (lf 86870478929950)) (node (node (lf 1351717) (lf 1026916381008625710) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 1022431475628900388) (lf 44535388872717) (lf 44535388872717)) (node (lf 13872496542763149099064) (lf 7969885235038023893014) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 102263507845178))) (node (node (node (lf 1253521) (lf 95665967710236) (lf 1253521) (lf 1253521)) (node (lf 855780147877691534) (lf 125352782102582) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 66526963769417) (lf 990874390789013516) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244349) (lf 846767993437683750) (lf 3244349) (lf 3244349))) (node (node (lf 1237139) (lf 6862972508620426952734) (lf 1237139) (lf 1237139)) (node (lf 101716906541208) (lf 125352379449422) (lf 101716906541208) (lf 101716906541208)) (node (lf 131407143297191) (lf 7305658328797149446158) (lf 131407143297191) (lf 131407143297191)) (node (lf 3219847) (lf 990906279579484216) (lf 3219847) (lf 3219847))) (node (node (lf 981886983952547978) (lf 6862999539014284247086) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 1026930679425286276) (lf 1022408384407977998) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13651122103079349665842) (lf 990893083023835156) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 95666437783598)) (node (node (lf 88858040197222780681601030) (lf 837768493180338228) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 990906280989769868) (lf 138001326243888) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3178761) (lf 7674593220167616217120) (lf 3178761) (lf 3178761)) (lf 9060728910)))) (node (node (node (node (lf 286739) (lf 1035947767908483079) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 1026919677798645812) (lf 7046897705) (lf 7046897705)) (node (lf 5704933395) (lf 1044959920737026108) (lf 5704933395) (lf 5704933395)) (node (lf 3211543) (lf 999902482107170848) (lf 3211543) (lf 3211543))) (node (node (lf 81000833945388945089052676) (lf 8456159260) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 963872583295090746) (lf 1482805) (lf 1482805)) (node (lf 14832845004) (lf 990895281510252556) (lf 14832845004) (lf 14832845004)) (node (lf 3375445) (lf 990910676418101286) (lf 3375445) (lf 3375445))) (node (node (lf 84023517438318590189256710) (lf 810734802801426462) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1548469) (lf 126452293746772) (lf 1548469) (lf 1548469)) (node (lf 15638241481) (lf 990896381156114446) (lf 15638241481) (lf 15638241481)) (node (lf 86870478536732) (lf 990910678028714046) (lf 86870478536732) (lf 86870478536732))) (node (node (lf 12819095703) (lf 837765196256067630) (lf 12819095703) (lf 12819095703)) (node (lf 5436416069) (lf 138003474448404) (lf 5436416069) (lf 5436416069)) (node (lf 8121131093) (lf 6789122477532624715798) (lf 8121131093) (lf 8121131093)) (lf 102263641554998))) (node (node (node (lf 106501) (lf 126452293746693) (lf 106501) (lf 106501)) (node (lf 12550791339) (lf 112158239719478) (lf 12550791339) (lf 12550791339)) (node (lf 12618104419557713788998) (lf 1044959922079203408) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3309861) (lf 999907979665391648) (lf 3309861) (lf 3309861))) (node (node (lf 783705509597364358) (lf 6443089948) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 6936804533563976614036) (lf 112156629172300) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 843875) (lf 6124985643284297842702) (lf 843875) (lf 843875)) (node (lf 3440993) (lf 1044938474622779440) (lf 3440993) (lf 3440993))) (node (node (lf 3825410069) (lf 837756400163045406) (lf 3825410069) (lf 3825410069)) (node (lf 105015844126878) (lf 1026940570264436826) (lf 105015844126878) (lf 105015844126878)) (node (lf 1859755) (lf 5903633724897170210836) (lf 1859755) (lf 1859755)) (node (lf 9060483100) (lf 122060556255302) (lf 9060483100) (lf 9060483100))) (node (node (lf 10625756950164750401552) (lf 963865986225324078) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8560262142083443769540) (lf 1022431475360464928) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8523800663) (lf 7674674279463350894614) (lf 8523800663) (lf 8523800663)) (lf 9060728886))) (node (node (node (lf 1630343) (lf 1026907583170199580) (lf 1630343) (lf 1630343)) (node (lf 61026184060967) (lf 117656200593462) (lf 61026184060967) (lf 61026184060967)) (node (lf 9076798002144061571270) (lf 990869992742436876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3408183) (lf 120957285302308) (lf 3408183) (lf 3408183))) (node (node (lf 14026940559) (lf 125351037239324) (lf 14026940559) (lf 14026940559)) (node (lf 1515577) (lf 125351037141070) (lf 1515577) (lf 1515577)) (node (lf 1099005867797004452) (lf 6789122473134578204686) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3482023) (lf 14899970096) (lf 3482023) (lf 3482023))) (node (node (lf 12550660243) (lf 981871588239163422) (lf 12550660243) (lf 12550660243)) (node (lf 1613893) (lf 1022405085738827788) (lf 1613893) (lf 1613893)) (node (lf 16040911023) (lf 990882087907393556) (lf 16040911023) (lf 16040911023)) (lf 1035914782559158279)) (node (node (lf 88255274414891845003001860) (lf 98961281433652) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12249124497688531337228) (lf 1044959919126413348) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 208914994790460) (lf 999913476552523798) (lf 208914994790460) (lf 208914994790460)) (lf 1035940073541779532))) (node (node (node (lf 1646745) (lf 98961281417244) (lf 1646745) (lf 1646745)) (node (lf 1071961176664227982) (lf 918836585008037946) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564376776) (lf 7674566187574735667212) (lf 14564376776) (lf 14564376776)) (node (lf 3178821) (lf 1044926379994775590) (lf 3178821) (lf 3178821))) (node (node (lf 1728659) (lf 8043564129339985739806) (lf 1728659) (lf 1728659)) (node (lf 1414164371881812010) (lf 8456699982) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 8781695141208057757862) (lf 999890386271125518) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3441021) (lf 122060556140600) (lf 3441021) (lf 3441021))) (node (node (lf 33537050976269) (lf 810743598894448686) (lf 33537050976269) (lf 33537050976269)) (node (lf 56630687948871) (lf 1022421578547707918) (lf 56630687948871) (lf 56630687948871)) (node (lf 2007251) (lf 999902481301864468) (lf 2007251) (lf 2007251)) (lf 95665967710213)) (node (node (lf 127005338427555) (lf 918833286473154612) (lf 127005338427555) (lf 127005338427555)) (node (lf 12322920481182758551566) (lf 15235530800) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 3293449) (lf 8560036935707285307424) (lf 3293449) (lf 3293449)) (lf 6443139079)))) (node (node (node (node (lf 1204357) (lf 8053850117) (lf 1204357) (lf 1204357)) (node (lf 12416524453) (lf 1026919679140855860) (lf 12416524453) (lf 12416524453)) (node (lf 14430134467) (lf 124809469476926) (lf 14430134467) (lf 14430134467)) (node (lf 3326231) (lf 7674701306558673305632) (lf 3326231) (lf 3326231))) (node (node (lf 918813498284261508) (lf 963872580610506780) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339638464533) (lf 1035930175722487866) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810636) (lf 999903580276637708) (lf 1810636) (lf 1810636)) (node (lf 3227993) (lf 936849882931986480) (lf 3227993) (lf 3227993))) (node (node (lf 118208171548823) (lf 86867056181278) (lf 118208171548823) (lf 118208171548823)) (node (lf 69823216705591) (lf 981902374967394390) (lf 69823216705591) (lf 69823216705591)) (node (lf 893003) (lf 999906878945787918) (lf 893003) (lf 893003)) (node (lf 98959536390151) (lf 990900782826569796) (lf 98959536390151) (lf 98959536390151))) (node (node (lf 14966841503) (lf 963865983540903982) (lf 14966841503) (lf 14966841503)) (node (lf 7047094345) (lf 1022420479572934678) (lf 7047094345) (lf 7047094345)) (node (lf 958517) (lf 999887088273063958) (lf 958517) (lf 958517)) (lf 9060335670))) (node (node (node (lf 1155205) (lf 8456699909) (lf 1155205) (lf 1155205)) (node (lf 12684976293) (lf 6443089974) (lf 12684976293) (lf 12684976293)) (node (lf 122610110882003) (lf 124809469689944) (lf 122610110882003) (lf 122610110882003)) (node (lf 3309863) (lf 8560226086891635212320) (lf 3309863) (lf 3309863))) (node (node (lf 1140973581) (lf 117653516222492) (lf 1140973581) (lf 1140973581)) (node (lf 9002857884217955877012) (lf 112158642438220) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1859779) (lf 7674512145478718750734) (lf 1859779) (lf 1859779)) (node (lf 3539297) (lf 936856480001851440) (lf 3539297) (lf 3539297))) (node (node (lf 5973155865) (lf 1026907583170592798) (lf 5973155865) (lf 5973155865)) (node (lf 1564833) (lf 125352379449440) (lf 1564833) (lf 1564833)) (node (lf 893029) (lf 720657307461222420) (lf 893029) (lf 893029)) (node (lf 8053293061) (lf 1044956073788506192) (lf 8053293061) (lf 8053293061))) (node (node (lf 2617548835) (lf 981880384332185646) (lf 2617548835) (lf 2617548835)) (node (lf 6107553867) (lf 124809469231136) (lf 6107553867) (lf 6107553867)) (node (lf 7986667575) (lf 7010609507207108591638) (lf 7986667575) (lf 7986667575)) (lf 981886982274367546))) (node (node (node (lf 598057) (lf 810743593928343580) (lf 598057) (lf 598057)) (node (lf 91277957943850287122169894) (lf 119854821228598) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9076798002144061472918) (lf 666609713886167052) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227961) (lf 990893084097576996) (lf 3227961) (lf 3227961))) (node (node (lf 936836693155233932) (lf 1035953265466703900) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 66524279136281) (lf 1035945568885194830) (lf 66524279136281) (lf 66524279136281)) (node (lf 57731273252903) (lf 7674566188674247294990) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506547) (lf 7969840217733447778360) (lf 3506547) (lf 3506547))) (node (node (lf 14698373279) (lf 86869472444446) (lf 14698373279) (lf 14698373279)) (node (lf 97926681079912863791333380) (lf 1022420478901846028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15973810384) (lf 828743699055116308) (lf 15973810384) (lf 15973810384)) (lf 86869874556935)) (node (node (lf 12148088997) (lf 1026919677798301748) (lf 12148088997) (lf 12148088997)) (node (lf 112713566560397) (lf 1022421580158320678) (lf 112713566560397) (lf 112713566560397)) (node (lf 210015244697710) (lf 1044956069896192022) (lf 210015244697710) (lf 210015244697710)) (lf 117653516173319))) (node (node (node (lf 1006739467) (lf 98964099989532) (lf 1006739467) (lf 1006739467)) (node (lf 1369121227842846736) (lf 102261024473146) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 119311374549144) (lf 7969741114352389636108) (lf 119311374549144) (lf 119311374549144)) (node (lf 3293509) (lf 8560118003799113007142) (lf 3293509) (lf 3293509))) (node (node (lf 46732801187861) (lf 783713205037154334) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819325107) (lf 117655797940308) (lf 12819325107) (lf 12819325107)) (node (lf 57731273498697) (lf 972855590743572494) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359103) (lf 990899682778054716) (lf 3359103) (lf 3359103))) (node (node (lf 34636831121431) (lf 95663149203502) (lf 34636831121431) (lf 34636831121431)) (node (lf 98531217821735768226848774) (lf 124809469083662) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023635) (lf 999903580813508628) (lf 2023635) (lf 2023635)) (lf 918833289090400308)) (node (node (lf 1035923583082487942) (lf 98962489589812) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 53331750412365) (lf 1022425979412856888) (lf 53331750412365) (lf 53331750412365)) (node (lf 3260685) (lf 882793492458635296) (lf 3260685) (lf 3260685)) (lf 8926462036)))) (node (node (node (node (lf 1597575) (lf 8926511200) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 98964503199796) (lf 1400875) (lf 1400875)) (node (lf 48933972369429) (lf 1022431477910601798) (lf 48933972369429) (lf 48933972369429)) (node (lf 3490079) (lf 8560145022098342395936) (lf 3490079) (lf 3490079))) (node (node (lf 43433863667727) (lf 102262634922012) (lf 43433863667727) (lf 43433863667727)) (node (lf 93091568025196665124454420) (lf 1026922977675739194) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14967062686) (lf 999913475881435148) (lf 14967062686) (lf 14967062686)) (node (lf 3359067) (lf 1044936275599491120) (lf 3359067) (lf 3359067))) (node (node (lf 963857191877664902) (lf 1026907583170396190) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 34638307647519) (lf 1035945570093285462) (lf 34638307647519) (lf 34638307647519)) (node (lf 811083) (lf 7969930266636251168782) (lf 811083) (lf 811083)) (node (lf 9060139036) (lf 990910678431367236) (lf 9060139036) (lf 9060139036))) (node (node (lf 18144022470681) (lf 95665967972398) (lf 18144022470681) (lf 18144022470681)) (node (lf 14564270279) (lf 138003474464790) (lf 14564270279) (lf 14564270279)) (node (lf 16443547829) (lf 7674593214670058078230) (lf 16443547829) (lf 16443547829)) (lf 9060483126))) (node (node (node (lf 1105927) (lf 783713199668314140) (lf 1105927) (lf 1105927)) (node (lf 12617859236) (lf 8456355894) (lf 12617859236) (lf 12617859236)) (node (lf 135804250415303) (lf 16846143708) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178801) (lf 122060555943968) (lf 3178801) (lf 3178801))) (node (node (lf 2214731789) (lf 8053751836) (lf 2214731789) (lf 2214731789)) (node (lf 34638441930791) (lf 981896877409255500) (lf 34638441930791) (lf 34638441930791)) (node (lf 107598678076773038304280644) (lf 6051207674188580175886) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408231) (lf 1044942872669356080) (lf 3408231) (lf 3408231))) (node (node (lf 14563877015) (lf 86867861733406) (lf 14563877015) (lf 14563877015)) (node (lf 1515681) (lf 8456700000) (lf 1515681) (lf 1515681)) (node (lf 8523735143) (lf 7969714097152671875092) (lf 8523735143) (lf 8523735143)) (node (lf 810734803405406238) (lf 127558248792168) (lf 810734803405406238) (lf 810734803405406238))) (node (node (lf 11476983971) (lf 95665565466670) (lf 11476983971) (lf 11476983971)) (node (lf 13758980235) (lf 124805575999524) (lf 13758980235) (lf 13758980235)) (node (lf 13872496543863466164312) (lf 7674701301061115166742) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1026922976333217799))) (node (node (node (lf 1384583) (lf 95663149137948) (lf 1384583) (lf 1384583)) (node (lf 105015105904807) (lf 8053850166) (lf 105015105904807) (lf 105015105904807)) (node (lf 66526426882133) (lf 990873291277369356) (lf 66526426882133) (lf 66526426882133)) (node (lf 3391803) (lf 999903581887250468) (lf 3391803) (lf 3391803))) (node (node (lf 10134659219) (lf 126452293746716) (lf 10134659219) (lf 10134659219)) (node (lf 11511308765289750265880) (lf 119855223881806) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 108203214782563297027211302) (lf 7305649321597894688782) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424633) (lf 990896383974686776) (lf 3424633) (lf 3424633))) (node (node (lf 119857371824266) (lf 1026907584915603486) (lf 119857371824266) (lf 119857371824266)) (node (lf 125907840311491) (lf 124809334849548) (lf 125907840311491) (lf 125907840311491)) (node (lf 974947) (lf 120956211560468) (lf 974947) (lf 974947)) (lf 837765197128482862)) (node (node (lf 1368103) (lf 837768491972378676) (lf 1368103) (lf 1368103)) (node (lf 121510062301325) (lf 124809469280294) (lf 121510062301325) (lf 121510062301325)) (node (lf 1720444884563640382) (lf 990882088712699936) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 125351037091847))) (node (node (node (lf 13624254603) (lf 5234933788) (lf 13624254603) (lf 13624254603)) (node (lf 3959857203) (lf 963872580610719802) (lf 3959857203) (lf 3959857203)) (node (lf 23220412490) (lf 120955674689548) (lf 23220412490) (lf 23220412490)) (node (lf 3342663) (lf 999902482509824038) (lf 3342663) (lf 3342663))) (node (node (lf 810731505810817156) (lf 810734799580200990) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33539064504349) (lf 125351037239380) (lf 33539064504349) (lf 33539064504349)) (node (lf 66527500738633) (lf 7305739393590442262542) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473791) (lf 990910677894496316) (lf 3473791) (lf 3473791))) (node (node (lf 10551816850933027094542) (lf 95665565122606) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1035937878814244998) (lf 1022420479438716948) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056371) (lf 990906277163565076) (lf 2056371) (lf 2056371)) (lf 98964972666932)) (node (node (lf 3288670247) (lf 98962489638964) (lf 3288670247) (lf 3288670247)) (node (lf 53331750395921) (lf 138003474743352) (lf 53331750395921) (lf 53331750395921)) (node (lf 3293455) (lf 122056528494624) (lf 3293455) (lf 3293455)) (lf 9060728916))))))
set_option maxRecDepth 524288 in
private def p25653 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f162598fc49f3b013c7ce446f809611ba822c5451f7138ae2e58e2a81ff00e407f41f1809a07c20f9c04d03e507d602681f483f301340fc4381809e0e021bfc04f06fd0df6027837c8707013c1c141f7809a07da7a3c04d1e8d12362e4848c812f00dc04b41c5897207121a6c4b70699041601c8104820300e408040af809202ba059c049016513c625a84f09eef00e47bb411d80960472090c04b0241047e025811e8163012405840ad809202b2081c0390205046e025811a820f00e408344cf8966133a277c4b509dd13b625a84ec89d712d427541dd807607721b2c03d06c90d8e01e836286d300f41b44367807a0d9a17dc5cb05f5134625984d089a712cc269503d809240f200ec03b00391b2e02686caa087021429a50418906058281fc417083200b27a0ce671d2a0b0c6d246878a7e136a2efc54507de177c7a08686a07b033c81b503b9f02090281cc34b06fd40de04280aca06b0124026826a9f4f151c04f8f7b1f4e0972819c04f08a140c625c852f03ba0902817c3b307ee0fba816cc951aea05a470d502b873e0e941a650299b0e05a4652401d80be00740ee4d7d9b0232ec1f58d7ca04f385466983eb1c2d409600c801b02bd3f4625785430b6a4092375cfd10dd540960f284daa047164c29b85cea04308a41204fa9876e3d127a8c2211ea11b3e208847c8d0b173c2b1cfa90ac5197636786848bab175432e501f84420c4c175501d806e00ec80dc225048118ee37c863aa03307f45f0500d80b2403404850178a9613b235dc6cf0d75136629f84d88bd71b642f580588c5718ac02c50158b2614dc25682b50566071c17e84c12027173c808c6b90dc21bba376c4390882066a306c6e50c191b4e37686d30acd40068008610a01f1a54301c6e70c0540362f985e8a01718940d745ff8c8e1aa42ff500981b6043a803c13f0235401632b86428ca31b8432846d58dc21b542b346498dda1922801c6210bf31b942fc46978d2e400636c86248be71b9c2f94fff81aa01ca7fec34f084517b602c85ed0d313fee02c84030c5717ac36c868882c71b64315416182c600840b04ff98a9a09b27fbcf450b2a145c2e64ff5840a072a7f9c1a109513ebe14582891f7d3db618b86a08d3f3db434f42cd8b6e0b32111c22303951a4e37086928ccb19b433246c38d9e1b0a37bc3171f5d158e37b865d0bb2158c1754ff18d5a129a7f7cf730dd13fb67dd85349fa31bb435646838dd21be43414fb3895e3eca239c4731fa13fae2d6853f0bad0b3608582cc9f7b17947de4fe99aea05ac70d4f7d83423df27f3c3a700e53f963138fe38bda016232bc6d90cad196e354865a9fc313942884fdf883600b27eec595140117862f086ea9fb708bc29a4fd985120a2c7df85349faf1be434f4fbd88fe11f428d8fbc9fab01ac03781b49fa70cdc7894fd18d4227627e7c5450bb91ace04f8d108d4316c42ed45e58dee1bec2f285e10dd21a847e745e38bc61aca7cfc0591f3e0b827e7c47f08fa145c2ad85cc88e70c8c4ec446f81ce048222bc46f00de11ca228c4570aee11427e6c5470b620c842ec4fcb8b9a3f267da8fc78b5a14fc2ec44df895e137a7e2c2150422133a365c4b5097207ca292c5e50d961492353c5e30d4d3d7e37485e50d3e1bdc7af447b876e15142ac855b0bae3dac23d4fc38dda1a827e0c08902b20f040164fbf877e0eec0164f6b9ed61a82360c6c10df93ef62b085d69f7712dc25c802c9f7316bc2eb46818d9e1a0272ac20f041239527dbc4b31f1d3ed67d486f68d831b843604fb386de137a7d8c5df1f4e095a7d7c28105d53eb6110828105e53e8609b8fa09f571a7c7d4c6f90dd1096e2ef8fa704b518f6367863c9f4f18f436786fe9f4b07c42a781f49f4701340f8854f1f013e8616f80591f3f19642f6c6cd0bd93e761a3837e857300ec10881b903b90abe1578571057138f605f81aa81c7039407185869c570a0c17d4437886e10ec2c34e299c5238ac1c48e309c6f38dc71e83971c6138de1cc83951c6d38a61c583951c513e6e25a84e70a693e6615982af0b3e08642884f97809a089411381f29f2b38541c68e1e9f27084411f4e279f26389c1c78e369f270e5c1c98e209f230e6c1ce83e29f1f172c11485349bdf07fc1068dee9f1b082c16e4f8b82ba057c17c848b0a6903fe070814301fd3e262e480971f0f08947c2c3bd0a69111622484450b0d3e0e02783a100e518a637386289f0308447c0433986660ce47504f81809a06e40fa467b8dca19ea2eac5e50dd217527bfc65d0cc617942f186e90d4e11f423f855b0a2e17527bec09f02f93dee2d883230bbd3de67bc85d50dd2179432e86d105d614842b34f798a2a14642b382eb0daa1b843304f7781be04127bac15102aa00b27b9c6f90cb93dc614085b105e63dbe7ab85d89edb1be43554f6b8bc21bea7b4c3f707660f2a7b3c3f709513d9618d8547044217747ab82ee9ec70a0c15b4f6187ee117425244cd896613327afc545076e175c2b0847a9ebb3d0c3554f5b86be00b27acc5db0bba156428985ce9eab3d542f286e90ba215642ae85db05da3d5e37d865f8dda197a7aac65d0dee3d4e17685630bb53d4613f82ea9e9f0fdc2524f4d8d3e1a842f285e10dd21bec7a5c5cd0a26175a7a4c28105e13d1e14481f49e8b103423d4f438df21bda7a0c5e30e01) (q (ReplayFast.packedGroup 6 0xd928b6c07b012d3e56043815e9a77141c1bf405580aa38641c88e13071638541a3838506c6015470c83911c260e5469d45fb8be617ea02ac05508ad377603384089a77385c1ed8e1a80ab45bc709842b027e36440a28d3b01b6052c701805500ae0e147ca8e1707120e5c70a8e1f068e3e741b384e5097613246f28ddd058606dc14b8111039e18bc30a4f958aaa45b47ca40a580ee02928b7c38f1c2e0e4c2aa8e1ea2db10e470e516b898a0d9a8b4c079019602b28b3c5d922cb3d5c175516380fa45860698096a2bf06dc0e781eb097613542884fe7807a3f9a5c2c031006a2e128aec41508a5456e28985d8a2b302ec05c8df8a2af031c05e8ccca2ab00c401a80331a99454e1ca8c2e8d5317bc282c6a90a0945466fe8ecb9d96128c763514f943e1674588514da0d617428a5d03f08a513662d68fc70d8213628a4c5790b0a114a8a3c6b90df945160db81caa2870d9c1f151418b263f2a89fc5dd1eba12a289ec1e50dad44ee7da90e4a2730b0c12e5137828a041a89ac06b036944ce22e80f72263102c213512f819a02c2896c6030c1d44ae03d815ea253151c2ec51278c960a72892c4830925448e1048fe2a243162c2e8511f8a72440288ecfe30d3211aa88dc53b0ba50b2613e82c8a2331c0437985dd0bb6144c2ac85cca22f169487f4fb18a8e3ec288ac3230d41444e19285daa21f0c948875095881a4252888c3011ea1443e2a385dca21b0c2c85c510b8b2a1742884c2250485441e112826ca20b089429a5103881a11f2880c3530985416e2cf905aa1ff17347da85daa1fb16e42c350fb8a3e1202873c32921cd41d62cb90749ef715147bd50f988be10c287bc597213943d609c811aa1e7167c0ed84cea1e31b047e850ef8b7213b2876c4af0b6a1b52875c5e50bb543a61db847ea1cf08bc84650e5860a438e2cb85d0a1c31ae42e150df813e152412c50dd8cce181407c50db8be21ba27f2cfe503550b3614082cca1b301c40368478a1af027c2a4902ea1ab162c82850d38a66090a868c28105d9433e09f811ea19b084c0fb50cb80d201b40da4fed82b6056417c8feca1933eac23f50c785060aca6e9cdd302ea349a862c13b023542de2a28fcf07ee42dc81750c383b6134a860c06708f142fe2ca90511f561b9a84ac5a5212942f613f82f0a1773d7425346d1863a1b4285cc22905f542de0bc84a8a16b0a0c2c350b38dd6129a858c397041e18ae3158400a15f16942c5851aa15742ac37d50ad8a6e164c2e650ab9f8611fa854c2292119429e0e8823ea14b103484a46198de618640b850a38b2a16bc22e90a1a132129a846c3091c55418619490608a373d3424085170a36423284fcfb50bad42562ca90591e9a120437d9094a13b3d347de509b88c6129a84cc6ad0d56425e2f08f431e95425628d85d6a127008c146509189e60dac275508f8d4e11f2846c5d721171bec844c5e10b99421e29b85cca10b17bc3548502a1073ed42e75081868e0df283fd05107ee403680686f2a0fb173c83dcfef05d941e610a81f0a0ef1bcc2e65075860a173a839c59520a141c61aa866b00b141be2df86b50db50d861b084cca0db0b3c15845678d4e159a835c5e10db941a6073813d0235419e0a58478a0cb163427a85c09fe341647f8506384da09bc11681f4a0c308bc17d40b3810202ca82fc0c520bb17bc32382769ee314e47b8505b83b60ac234fc1a10d3d41667e185e11fed415e088860d0bcd415604080aca0a7039c0ae469f88fa1a7c25350518a761732827cfab0ba1413611083030b9e3fbc177504b88ca1292824c0d5036940c621c8476a01b178c2525009876e12027fac0e702353eb62c784650b7d3e9e2f7864704f13e2e29d8fca9f1310542464f7186a612fa7aac4630b7d1be622f85be8dcf0ed47a246e5832e3e2a370c02f20191b7e259903084b7151c12d46d9806e3e2236bc31f1f4d1b461818f548d9b0c5c7b84687895e1a1a364c0432011136625784d8844700cc11146c580663fd235ec3131f59137625784dc897f12b425f40f9806203e20e6c0330399073e01981ce839700cc0e54357806a0d5a1aac03506a90d6601a8358811b00bc046408f805e023a048c02f012104460218110821f010c08741138086044a086c043021903f601880fc8143010405040a580820292051c0410145029e02080a683d301140f441eb808a07aa0f3c04503cd0d6e01a835a83db01140f640fb806203ea1b9c04706e50dd6023837486e3011c1b84377808e0dda26dc4af09b517c637c85f08d6b1be435e461d8df2187233ac6cd0ce918d636686348c5b1b3431645f78d9a17da322c6cd0c891a2e366868a8ce71b64362466d8db219ca319c6d90c65184636c86108c0b1b64302464d8cda193230dc66d0c35187e35a861e8c331ad430c46b98dc21b7a325c6e10c951a4637086908cf31b8435c466b8cd619e2363c66b0d911a76335869c8d1b19ac346467f8cd619fa354c6a90d8d191e35486468c6f1aa431b462f8d5218ba338c6e70ce118c637286308acf1b5c2b345f18da2159a02cc5f100b117be2f780588bd317a402c45e78bce01621e6c3530a7216641e6808b048a071c26144c1895a1302261c4ad098540e60279038a06f012481b502b896e40aa803c04b200d405e25a9016a08f08947fc4fa384223e8a7d2c04d1f49) (ReplayFast.packedGroup 6 0x15a45f28be70542167c72581fd0412399c7f08eaea573052c1cf8475256f10e475652b580ae07ec1a1837106ea0d5426a83f70a220eac75341c980ae014c8cd842103914ace75192b1874e0d9a957c3a107014ab626681dca5570f8404b52a982960eb423a4fff8036005c1d18ffea54f034404b5285a50a33ca952ceaf04064a72951c0ad19e54a8619f8df2a53f0f141e3809718f14a760fa8e66a53705d494cc0e71b494a5e210929586c63a8a949c34707360d8a948c3dd08114a3e2de928d867e3a52945c38906e10b7e094820f021a0b7c944c65b0c294a1e0c0811ea50b098c7505283832a45a2940c17302ea45a4679411d81ce047293fc0790196025a93ec2191f051d563ac875500e549ee10081fd1d2a0a94725527981c2494a8bec04722f949de00b801b00e549d60de828c802b005400c807285430a9c1508586a4d706449354e17808604942f3860d1c2e0442939c3a924e310e41be526f87c20d8a838c047068641c2936c2a103b901fe10d851080fb01f403f8534a4d710f48675173874e45ca921c031248549a60188131072a490a933c34309ae0dca932c03701a201ca931c6710cf949861c2806b0cde46141e28096a4bf10b4087525d8742139481c46978d2e11a2263c4c70571496e2f7865b05b94966022838d09ae17bc31b81eaa4af081c16082dca4ab00940575253828a04020e7c1fd036e073a840c39b2101494601a83911fc5493e1ed8362a49b14bc25984b9248e025c03481dd047d492e2168ba4803b14bc12284b3248e00740498fbaa49302047dd52478a5e090a14ccb7917822fcc14c8b7ca03302e45b84bcf824a036c0864bbd977a40645e7400f801e072a922c135025a2e2a921cfe30c0e03ea122c03b006e091291dc52f0b0612cc25c856d048608fc8f5923aa4833f8c2de865905c148fe0a28478a47b032405d8b70a4770acc0ee5239896612dc9175237828238525e1c13901be04025bccbc316fe0a4c5bc4bc3852a0a5c5e1523597aa0a545bd523380da075c083523187be025a5dec20904062ef2454c0bf018e2d6a453c8a909ea229a917c3e106d12bce5798af6970700c401a8b82a45b006402d8096a4570a9490a5229985e128c61c522780f202ba912d22517e207fc5f05225841a080c5e85223976e488661684a3186d487e5c584a3171148760a5921b873e11e2559c141020d2ac655a8ab309ea2ac2082c0e102094866083805d23d5485e2fc80a0a42b12cc25c91eea4272ff42de8c32a423008404b520f824e043a906c6750c252e66023804317312bd60628fa6917b008408148bb917a13d445d4af3896612d457a84f515e5482e2ba8581096a12dc1bf8454a4130eb42885207896a12e40fa5205976630ac2518c32a407148c2405201896612e410c81dca3ff12cc25b8366a3fb093482e47158e2a1c6403951fb87b60e8c1b251eb807247aa8fccbcf17260a5c60151f796be05a45c6513797662d7c0b49137171947d615c8268a3e7034c20451f182aa05447dd51ef842e07722cdc59b097a0a6a8f6cc25186e10b45d051eb81c201ec7dd4fe187423f822f6c5ed08d13f8610a8fe0904f16f425e8826a3d30d1c1b351e789d207d28f2c21303e9478e06f81390239477e8ef825123c3095473351dfa3be092c67981951d59477e73f819519c94776144823305f5476e278907909d547660ab811a89a70d7c26951d7880a0d741f251b988ca16948d384a6a36f33746cb817b1c393f7e29982331fbe1232870d0e10df9042e0858dd490af218443391b710ce46e443285a50b9a215c28991aba3561b6a8e1c3bd091946de3748f43236d421e80691a090af46e42d2908710c6215c8e1846510bd47560cb849ea0db14dc27a906ca36f21942d291b70bad3fc62328ff08a3716bc208851aa3a7420c2eb51d18b9a41ae83585bea39f009c0f851cd8216365a8e5c13d023d1ad635a86e8a39307447b1500b8bd6402a8e3c6b90b7d47163748f431fd5215e114830b047e21640ed885705a621928e1d1b90b8519062f98640a3830a1c07182b68c93192436e51bf8bb21474175441f8c961ae436a829d083e170a8dec5bd084546ee8a385d88d4b1aec35251b98b1621928dbc54510b946d62d285d6a0db1bfc37e86bb0d7213042e081c720d946ce2bc82b09ec70a0c7b182b1028604028d8c1db047d46be123824303a208ac01651ad8606174a8d5cf430bad46a62cb83010b9d469e7ae85d6a34b261c8d1c31712ed46862ca85cca33f009c0108115229503ae14b81ca81d303ac0748586a33b07bc2a78268a33710848ccc0db01f9465e1ec8534802300441ab519581f20b7432d8608a32705040805191827a084c173518f858a135c0f5463989ae07a41bb867f0c71463601780c30bcd10fe270843f0701462605f802f0086036c2f486032311462e0a380cd1fcd46260b480fa839307241ac51878cfe185a8c2c42106860d528c1c0470086372a8c0c10d001e079a8bfc0e7200d45f61c685eaa2f714cc11f517985c60d028bbc3d30a6945d609880db085a04428b9c4c906cd45c6014837ca2df036c07d4e1f837a0772156c219004e038c1568e19898e0772709c21103e101567098e1900aa0e1423c4e17885611c270ac0e10201384e1c88e13072a385c70d83db0732387c1c88e13071638541a383851a76))) (q (ReplayFast.packedGroup 6 0x26e6ac803100a2036401082a701ce3694092809b1be605a463c8eab2502072c75491451d4a4a140d6839507223a9c75183db22c106b609280430062014406c80291fc6189c309920f08564b040d65285816a031c8b683df1d4d4516021838b085a497c30986171fc61a740d48468839737cc9408125008600c402880d9004200a49378ea31a763a941c381cb012e019c05a8fe30c2611dc215920e83970e1c1e283df20e2031c753409b9ab20a9c0738da500ae392c0e592770136035475380b5024a010c018805101b20e547f1860701fa0a5c94641cb9ab2015c0738da5024a392c018805101b2009c0a481471d523a5414b80fd0c0e18b40e591450026399c1b886971d490dc61c58370854f4a64029c3ad1d5204c41d38ea307423a941a183ab1d4e0e1403580d9004210b4029867b0c1a4a2c92f83eb054d015e02b9298a4e7110c9545271804e011c0228ea50d2e399a23ac475087a3ab2156c421013711e475440578052015c75282ad1d46026c1c8838f1d52483675392731d593e660a480d524ed026e02b8ea5013634ee1d081fd805249c4756409b80ae3a9475481fd01350b4603382e683fb0e840148d3a8137015c75282ad1d460e846ac812500860424018805101b2009c0ee828f050e466c30086070c1a18c47f180b503fa3e6426a84e51cce3d0408681ed02e6026c95f41fd804e07741d0802917ca2f9c28884e1054210641be40579ab200a416880571d5202740fe466f81863a9a04ec42d024a010c018805101b20084013834308420dc48cd828f03ba12ec1ac866f0ce219ec306809d0bd10dc6216804300a2036401086010c0e19ec3068fe3013b0dc492f80b5013a0a9e0b992a280af0b4402b8d59024a010c0188051004e2f945f383ad055a3a8c1a192610bce483433d81dd050e0a9c7cc84d5230e0dd2930c1090036005c01380b500e6052c0a48e951e8237cc16081f101724a12906c3ad004e11e4084814b1e82141c0fa42d1870e0ab475140579ab2049401880571d520ab4751845706860eb4021805101b2006c00b842b02220b44307861309aa19c47f180b500e605246f98511017e031c25d8c791d4e0d5c1e291f2a30f10ac22b42d18222461c1ba42a7850e0eb4010801b002e009c95482a70a2240fc87e42ad805245ca02bc0270052015c0fed1731d45015e8ba860f0c060494906919b09760a3c0ee4053824a010c028802107560e9c7538ea3231a498463c4051804e07ec02b80e71b4a014474a8207041e392c75781fd07420eb41d38ea51d523a8c1568d5900a60a3c16881dd09764832156c0511d2a083c75782071c96080473381fb004e2f945f382ac83fb014474a820f1d5e081c72582011cce07ec0138be517ce07f4156d2b5055907f60288e950402399c0fd802703fa07d2906c421068645d4906835883fb014474a82071c96083c75782011cce009c0fd81fd09c638645f28be724f703b40778586a3cf052493241fd8052014474a82071c96083c75791731d4635641008e6701ce3694147828705663e642b4856f09ca3a940298ea908ae4af422c40e58472465c04b40e389921442028c0e71b4a00a45f28be700a23a94071828f050e07f40728d5924f60adc8b98ea300a63aa495484371d59014e1a1805700a6479c8cd84210976181c33a8358a4f703946ac81fd01c60a3c0288ea501ce3694014859f25623a8c8f38ea902960aa61d6847881cb07f4071828703f6009c5f28be701ca0aa493d85872573399c95ac4e303e9479e216805700a6466c21086010c0e182c33d86750d3a4ad423441fd81ce36940288ea501c60a3c01391e71d5e082472581fb0406399c0f88fa5054a35640fa85b903fa115c754822504860ccc6f9928101ce369402980d900522f945f3925f0c1e3aac301919723360da475143338666441c959c18322d1498e8b4910683fb3abc1048e4b03b6038a0f1c3e11d55038e0fd802700522f945f3926301c63abc10482031c96399c95681f11f4a089417382430a6a01bc1eb836281c7498c0288ea501ce369402b81fb004e00a433e8ea9085a038c25d850703ea399c0fe8e4b22e63a8c1a192b31ab210841ac866f0cf618341ba81e322e94ace0a182e6a54b05cc94d92a283930cd475040e381ce36940fd802700522f945f381dd1c9607f473381f509aa138c0718d5903924aca33ec14b05cd07261a18057085a0dd433e86030ce20722931c0511d4a039c6d2805703f6009c2b491e705ce052c0a18ea91ab210b470c8e4b03fa399c0fa84d50b4212ec2628ea3068610841ba926306b1479e0fd8eaf0406399c0fa8fa509d51a5e27281f480a34aec34b8d5900a24a8234bc1fb004e2f945f3814301c60b9c93d91e71ccd014695d92b91d5207ec010801b002e009c0148be517ce4b1481f92a500a2399c0fa81f109ca16e4757858704120a1c72592ad044a0d8c12183d71f35014695c8ea9258a10ac0738da500ae014c0288029040607f47578e4b22e63a8c21086970946155475346978d2e06b2952c1fb07420de495252c581ce3694029805103f600a496081ad0c46180c8b8806f07360b9c751828f23354b062518ea7073a0df295dd2b903f64aec173806f258245c2961c1f11ccd4b062b7856901ce4af422952bfa0aa33ca95ed1251d5506b60d781ad02d24a0463c52bb8ade) (q (ReplayFast.packedGroup 6 0x5a40e5810918f23aac1d7806b2555026e6d28021013601ac1ce839b1d4e3a8c94f8ead03c607a6063818b1be5078e02b8ea91ab21084021800d1d5e0e64029803100a2009c7f185e90c0e19c48cd835b051e12ec25e81dd1c95028e06380a28317030c05e8c7919e6062c8b4409b9b4a010c0068eaf00ae3aa41cc80531ab245c421581091be6026c756410980620144010802902d2072c63c8eab1d4e4a140d680a3894617b204dd17108563694021800d1d5e015c754839900a63564018805101b2006c00b809b021e185430986170cb63f8c34e80b500e6051c74a85bd08d603dc170409b9d5605cc6d280ed2082418419b8ea102f644bc679405780ae3a941cf81fc80af4a640108d5900ae37cc04d8ea703960ea4029800d1d5e014406c801b002e2f945f38115014602d405f9261017201cc63c810d19e6052c30a860f1d2a18dc30180f9052e392c11c92270492078c132810883c70ea48bb84088147015c6f9809b1d4e04540108d590396028a08ac1730229072e0b48c791d5607260699230822b008494d8cf301cb033c056409b81ca026a084ce6709ae07b2072c173001a3abc6ac803100a6014402b8df3018e45f42fe80271d5a06540cb8cf31d420fac053824903e2477a051c04700a20034757838d00a6356401880571fca37ca04dc051001a3abc0298d590062015c6f980c722fa17d401480a300de019c0728ea30212026c08a410982d2042208ac0571be6031c0148091021331e49378eaa81cb35640188047001a3abc1c6805100a6031c2f4867100420392051cd590062011c0068eaf071a014402980571be6031c2f486710042028c93b83a51d4603961a1929f06ae011c028800d1d5e0e340298d590062031c7f186070bce19ec06c8021004e2f945f384bb097a392c0ee828f01f205a463c8eab22d2039467983eb1f4a499c73340a380d64a64756800d1d5e0e3407680571be6031c6ac803100a203640138eab208241840f88e170212399c7a082c50391015e029800d1d5e014400d80170292015c753839701ce369402181151d4a3ab40c381cb24ca01cc63c80b5019a463467985f907d601dc051817b066e3a820e5c14922690456756839f029240c204dc3c506c5015e1d48f9880a735640978e95025a4a82006cd5900360034029812d026237cc1538ea880a7003402980571c96356404d8ea9075a11e400d82a71be60eb4938803100a20364013813f0296369474a829701f2180430386090bf21834318862d0cb634ec92b8ea51d4204540e5926103e23f8c124826319e64a6c053836d0d91072e06c80f90c0218346f99281021904567338f4122bd026e006927100a6356402880d9002e00a404d80fb0c02181c3188675022a072c1e281e31d460e44928918506b60d5475284bb00260e847c18fe10a22399c26a81e903d609241b88df30172489c67943718276051c7a041cb9ab2014c938800d0052026c908811580a2036405a80d324d23a9a04dc4211d463aac1d3926e801b3564029927118f2026c00683711d5204c41d580d901f615a4028802908ea04540e592430716073e1be8ea4839749dc7548131017e02dc6f98cf30276072c0e78ea48757014406c8385075619bc9214115885631e404d805301b2356400683711d5204c407d86010c1a15bc2b4847524ee04546d2810f022211540b9802720aa1a5c6798f412536051c6f9447581b204c407d860724e2014401480b524d249447538ea3098a101c1b24371a4e2014406c801b002e00a41d6916b1d46039c6d2812506e201cc23b80b524860e1c95b8ea486e3049402881491a7637cc7528387231100366ac8be517ce00340928131025e36947548e9524e603a2006cc790136014c6ac80d90036005c01480fb001a02d405f80c3016e37cc7538cf307563e640398ea90276073c75280f50395073e6d286010c1a0364010925f02e602b20e5c0210036005c014837d015a062c8cf400d98f2026c02980d91ab249c402b8e4b00a200a49218385001a0f140e583912529072e6ac80571c96014c63c809b001a0f1493880d900a2490c1c280291d524a540148387071e4834752400da4e203640289243070a03ec304865b0c0e17dc010801b002e00a45f28be7011e003403b8cf301ce03bc0768da50b0e072c754843f1d4a0e2475380cf00e6052c74a829724ae3a840c980ac839703640289243070a03ec018802906e23a9407ac4e106fd026e938805300ae392c6ac803100a2036400d802901363aa409884211d463aac1d38363078a0f6c75380c3072a3f8c2f485eb0c0e17cc34480f9011e0a5c03b8e9519e6462c6f984a30805026e02980571c96356475583ad0136369409f8474813704941d6803101b2461c6f980bf013603e414b90671d29026e02183ad00a200a43038fe31a763a941c383891d46493c753405380ae392c6ac809b01ea03dc0e5914518f23aac07380ef01da369402981cf1d52461e0a48478839f014c021803100a2009c0148be517ce108494b8ea307b60d9c75384bb098a030c1ca85870bd218a40e792b8a28b008400d80d1012e0a9c754842103c63a8a153c3ad23cd072e07a803100a203640148df302d231e475580e7250a36940218053250206b4754926f1d46072c753838f1fc6184c8c3920e83970f7c8b1823e835b108494b83e11d45) (ReplayFast.packedGroup 6 0x16b43434675824a1b22338c0bb0cdf09dc90b863e8c6f215c42d4631873647a2316c0cb244d185e1d291fe8c2b167c861460b873a40e2304c1b91f45181e1cd8f9c8c030c5c7b786f68a1f05d4681435b850e0d6a284c1691ac50f5e88283d70481141633286f50ba1138e7b982ea86c3143c1b044c9960a13242718a810a0a142430084e10b622902300c3110636268c2fbc54d044a09a2284c2811481141618188b889c714dc57f851304520c2c11f8a41038e076c4ff88b9060a09f42cb85b10bae1bf4325829b05a62c0a264cb0509922902270c5130a32459a264c4c909c22c0a264c7f10fda0c8418b89a3150213242e5822f0b0614ec557854d1fb1138652085b10a2617640ef8a410dfe1bf4361865109c227fc13e82d3058d13860ef85130a6e2bfc87984f30a0e136c58044c986220c5c8868a80898b027c2a483250bb21bfc31e865d04ba148c1f940e3874e038a25dc18d20a912461188265208511d610a84e30a2111b6067819520a911a626481dc887f04dc2f543d581a60f7c8b643af8a5608fa1d5c6450c4d0dde06780ae86e30224043853483fb034c0fe436d9f8a07d21adc28500590ce60dc8e128667056401642ad8b9642d2153c3b3079109be23285c30ac2108a133d07504fa436a12fc39d06fd07b6137852b04cd07ae38185dc83d31bc435d84c2839f073c0be41e3819a41520e7c61f0e0107362b485790565072e012802902b906b66938f3107d63caa0c5c54b09d504562a58556813b12647c4409b824a45ba028cfe30d3211b2006d29900a20034038842b00da026c23b8ea881370144215800d00e200a421681ce811f01dc0474051813a37cc04d80511d29026e0c58ea9025602746f9800d01b2026c08781732195026e0c58ea90256026c08a86170d3a183c301800d01b206b407e82971c96086475783990b7a11aa0d6c00d00e200a42109297054e3a8a0c5d0d90019062603680690223060c0da408f816e023a028c339001a084c73382171c9606dc10d8eaf00e2014401482c50222185431b81eb231e13541bf8ea4822303640c4811081373a9c04d8189824a045204dc09b022b03846ac40fb847214d2009c0130399026e04e8df3013602746f98043001a01b403481e30c2600c402880a51fc63a8c006807100520e5c1c48eaf1d4a0dfc28492b0813b010c006806900a20084014812701de03b40708d59006203ec75380c7013a3f8c30992a50d9103ee0708d59024e036401081150396483c307860301f6062c0c48ea283170034036807105590626006807100520a9c1b14109a2ee025a052c035071e3f8a006c0e10019028e1cf8072813b0e141cb83891d5e3a945f28be7071e0e547518ea922d610fc2c3409b83163ab2006c0e70019015e023900a80a706240da400d801a3abc02b8ea90732014c6ac805101b200a46d280430136027475184212486028c215842d1d5a3a941be839d03d23a9a051c0fb0c161a74300860d0732042436484690b7a06949508e94813b026c6d28043001a3abc02b8ea90732014c6ac803100a20364052809d1be606b407d80a30c023a9c30681150d9106b61cc81ed035a097a0f6c043006201441d18ea7018e07b20d6ceab073200c40288029252e06b41e283db18f23a9c05f84a322fa1a24201425f9d560e64021803100a200a4752839b252606b41ed8c791d4e02fc0f6c4a320150296014842b085a3a941cd837c813b008404e8c7901a2097a04ec0a51d4a0e6c04d8da50086003475780571d520e640298d590062014406c802903da3a540a39277016a03342f4924319e617cc04e41ed9d4a0e6c1cc803100a2036401485bd02124a5c1b384bb03da3a9c153c3db1d5507b602180c30d51042607d900f08d5029604d8da50086003475780571d520e640298d5900a203640108029014a04248ba860f0c1a180c07d8eab255631e48c68ea707460f6c94b41099ab20034757805300ae3aa46d28043013602941cc803100a2009c0f6810918f20a9c67983331d4e0fac05e83770cfe0162199c02103f90a9e6d282a71b4a009c7d281f104c63a8416083331d290426013800d1d5e026c6d280571d52014c6ac835b03e2042406180b71d4e33cc7ff8263028e3a841608e948213010c052839900620144010917d0bce17d430686c91d5605cc08492a286b73694153ce671e820b1419c41ed89aa135c94e410980ee023c75683c509061242052c3990062014406c802900d602d406880cd22fa490c63c8cf30bea027694b8077078a023a04dcda50086003475780571d520e640298d5900620144013809b1d4a10b40848df3013a3a8c0f680b501a2033406a917d0bce31e46798ea70bfa19ec1f580a506ee092426b92c2813b015c754842d001a3abc1cc80531ab210841a1809d1c9612f41ac86710d2a4a3c23541ed801a3abc02b8ea90732014c6ac8051005207b47538fff0746051c74a85bd1d560f6c94b836508d612ec282869a83fb0f7404b41ed801a3abc02b8ea900a6356401081ed03fa31e412fd2ab1d5507f60068eaf00ae3aa40a38e950b7a01bc021839900a63564018805101b2009c0148be517ce030c8c68fe31d56183434c811108d60dc416092971f4a07c475083d504be14d20f6c043073201440108eab255631e48c6860d03c71b240b981b482133abc75483990042)))) (q (q (ReplayFast.packedGroup 6 0x1bbc35c86d5214e1be425682d309e62ce48798a148f3b163c40f879d0f3e298418d831d12f224741168a5d110e4714848481f862a0c5c18989591382207c411822d0a9a17242c788d523e20c0c84886e91ee63d2410f8f8504da09a493f903a8f7703a409047b9944a0bbc54d87b9151629dc54b91590dfa1eea53bc58f15360bbc3dc924f151629dc8288a6f0b922894190898b182712d42a78f8694ef1ba47a187bba08a29da3dcca9b249e0bbc512832312560c844c58499082a16ac3dc87bb0b1e08b454b853f20e2125c537848d0a7614b460991d2a0e32894190898b064624ac3dc87bb23e24982116c54d0932105425a91e906f608b424b848d0a660f0c0a8907104d108b62a685c91f0a021c116929ca3d316e424c841508b2113c27581170551304e17e926120cd0bbe17786010b1e304c7e4c88714c229747e49090a0f73e0411f4c138502163c60982810b56163c83d908986064a54848507b8c02163c468853f1f8e1bec2f085cd0a321b32300c58f0c02221c53090910b4a1ba47a185d90a8a28da300c58f0b560a043008c1391aa2a46181907b2121180614086010a2615142e688af0dd20c0c94946018bb2180437d8519211118062ec86010df60c0418185e110ea466c93242ef944a16ac44d82ef0b1e2a4454b8a9b1f8e3f2c37f86fb0a7614dc36185e114de2a5487284b324c2279c20f898a9523226c54d86d30dd23d0c2ec854514ed1b4e87291e92336279a330c0bb1f4d0bce11291b085df163c2498c13256a2a4420682ef0b561b5433086a305e61b4c54d42f3a4060bca548c4931522232452883031de60c3c19d8a0905a63b7a95ac58f256a0bbc140924e85df221c1778a24a56b2a441408a50a553173487dc6ef0dd21b547eb90fa883f107c7e84f579eae0bca832c54d1f0e4192369c6d30daa1bec377915aa2b31ae48ac82bb214d4a9e81f908308aa0aa42754fb98d9e3dac7dc52a586e20592951c07b254d462e35c86910b1e10a48c585bea36717c434786db23654a861a98f1ea53f09fc2d291678636151c1109166a53b0544016500186e20572345c68b0cb114962a483b30a49044e8008112a53714ac121515ba2b6173294cc35f06993e8e7ce8fa309194a5e426892b120e0c0c872827f252b1ba4949cf431ee646fa947c5450bad4a3627a8686958b0ec429983bd079a2b12945c53f09bd0bbe18182ee89c70c74180827f09c2138c8d4521d88a6487422c528584420bc2848c3030ba110be2d4845f08161a4c35c842f21221be2282c3010a094a0648380f71099440629c9100a4e714cc1e083c3048a00b2938c499082a063c229526f97861152936c03b00720ada880c2cf06a6163c33c869122023dc40e385bd055e03c4214526986c61bba177c5d105de1ba2933c1e509bd49662a39258a4cb42b446752618b9215347c3525f8336020405752598a8a2662282c5051ea1495e2a68fdaa49f2a4484a8a9aa463153488243a5874a11e220bc45308a2105c1bf522782b605647dd52178a0e155a906cd0f1b8205d470d4ac18b9a42b429d8ac0a3d342b454a516b86e245aa8f3d08323b5475e1a791d69ffb163c34886b90b8e170c27985611ffa13321ebc40b07ad477e1de83e6a3af1a4421151bd9ee20d4c8de51b38df2467e8c584228c9b193437a519b8a0e43ca8cad2930999463e7d590ac9ef30a042ca8f78a31b0d6c2c351598b2a102c8ac4f7988163de21abc4bd06ad462e279834f09993de62db8f7885df3dcc7eb840d05dd4626026804f09e118d6299824083cf079c31a8612a30f01c40f943638b5609f41b141b9837207ca344c6890cda0d5a8acc4af22b146161e183c106b600b40e882b0a2eb0ebc2ab5171882a161a37cc58f0df10bbe240852305dd429e2c790a6a2df01ec0b246f98b521be28b5d27b02c9457e7ce8f74a0cf089483390650c1208fa8acc5b30da9107e27990f287af117c21343638b1e107a1a4c22506920894259861503b60f5a1a4c4b30c2a0d241b15157807600dc12350f98b5243e21b1c61521e60e9c1b141678052059a8a2c5b9202d44d66b68c8f02d2383287ac16f1c1936d66de81751a19143e704850f1b69430e639816f1a851b9e0a18e14899f167c26746a58b320d4c35286e698c705ac0b68c62a16b01f404b4c5982d605b462c46a58d4a130a1a4c3490a693d6e29483e2899f13347ad84cea14f16a422f85c2a107013c1bd802ca0e307bc0164f899f121232833c24324fe07b2832c24324fe441a821c04b0092066a818c40d0da53d6e0ea8f5aa01f16942d78af69fff15a48d94fed844e429a7f2ca47062a25127efc317063a245a7ecc3bd1c953f1629b859309813e8e1e1802c9f3b106c1e0848c9f330ef47c743b5876a43248564f898b0214d27b7c65f05e53d06114823e9e6313d47e84f2b8a9a089413482b9047d138e74a86e90a3a138a757c5cf1f6a44520e7c547013e073c2ec4ea78046009c0af4ea5844e08fa74ad0830bb1399e16985ab0b81392e2e58fec9c330e1c8384e178406496211ac2351fbd384e09791948c730e3431c46018b6218026d2c12724ad358e06f90f49a77061c0da4be787164612075c20701d5216e2d3906481c708640714469843211a23f6c2191c311b2610b926c8d37086c33e46998776475a34bc0bd22b11a5606491568d0f) (q (ReplayFast.packedGroup 6 0x407e140901e8be317c436e868f21b7467c7d6506584420baa831c22703e1416e1fa8556a06f0264817481f8932207a7e4c4f30b7a3e1e59a8556982717246094f578a96485a7a3c54b0a0e13341ed85569d2b45a41354ac1844a08fc0eb823f0a9a40d49308ac1066a48ea53bc58b062e16ac53b851921fd399e84c84a496731b7436d85e11e86456a59ac3f509492c960b58d3295cb08fc12181d115c301ec0164ac589e6155a560c2250b9217dc83284b51f012a562c88e6694df48c41974a518a8a46e223ac54b08e913062c6853909810d8e855836293ef089411f49ef873217aa4a9c32d04d1234603e86d886c715142ec42ff8b1e0a0417f41d985020c5c27085cf03b20d8a457c22504d5229693f826a85a301a416844ef8a9613ba285c6e30d863f421bcc50b0b72152c1bc84ea89c73efc271802c903f10542e485b9083e418c2274815842e204e173860180ce207a271c35f07c5018e031833100ca29842d280630622138c19489790a8e176437d85e1110e439485689d5119e296a271c065144a019403183110b1e18047e442c985a60b221b1c4e11d290766374851d1ee61bda032c06500c6138c198833506c60a0c0ec905b1671076603281d9165242b43748fd71f522b92369c48b1c950766032806309c60764198833506c60a0c82d44e380ca018c188858f1536235418190d10cca1bd484841d980ca163c0ec806509c60c2459c806500c60ca44e090ad0de21aec34086c31e622cf425a854b158a3e3a271c06500c60c442c78a9b11aa3d1c59c441f896a3d5a122c1db0c2a0f84123406580c6091419480650b1e138c20f46a18a9616e428384ea89c716ac03183110dd23d0c92c85d8883f2b0482885d1114a0bf41828229236227ba122c06500c60c442c782450dd23d0c3504245a0a21744452830314dd0196122903700c6107c19485ab0b1e01944d888c9164a456437d85e10ba2439417e88cf1411019620f830b206e107c369806309c601947cc84b3102620547ec40658b56456437d85e10dfa018c195858f0a56173428c8515115e21344a980652362241a457c5ab22b21bfc36186fd115e019446881e51fa21b5c2798ae121e627da468cb351422233e0ed8f40915f22bc89e88d089c712d427146d3a06e018c20f8329137612cc27180630652215c18889bd04523f1c8d88a510df9138e2a58f98883f40dc27180630b560c442c7841f05024224369486189c2436a369c6cd10c1107e44d898b152a456437f86fb0d86178487286d313ce107c54b44e3a06e018c19681610b56018c188858f21f218042a688cf0b924a5c2718a0f09663e1a467c2810b9215341a488cf166a0c0c2708fcaa1f32a54259926085ff0b4c07b82ff0539436e74a851d146d3d1e1408f46a06f018c18885ab0bb63d8e37d85e121593d1e181853720f928de2ea82ea85df14a4135406380c629842d2806305de163c85489d5110e0c142e886e91e864a3c51b43d78b1e0f5a528c96b137a12bc032436185060adc0708f6286bb10141ae83e280c70bbc03190a906c5099e25690db2159018e03182458b5642920eccb3911aa285429b82d304fa0c1407b826720e9051e0a381b480c70bbc2c7806303b22324854836114110766177830b048a46cc25982ef0b96056c1148157221a090c0ec8f850ae2161404a84a1077a154426692ab091911d62838a50848b0bbc8d9830b04890d8e2c788d5142a0d86169827d21ca03dc1828267a24e1bba122c2ef02b609140ecc229047e090c0ec809700ce03441738340848b0bbc1de815b23ba10540ac8229221a3edc12285710af2152c2a88361099a0d7c303802d0096017423c845480c716ac177858f08ea018c7a3903716722c6446a84ad0a6e102c1338362a06f46cc2d591e905dd3d1e17790e706163caa23ac5ab05de2ca459288c9095a42b437786e900ca3d0c504915921ce26c2031c2ef0b1e018c59c88d5095a14dc2e686ef00ca0d8e8548a1480cb0b4c182836280c716ac177858f238a125c0318309067601948ca832122b23b7c37d82d30bc243e2032c2ef02ae1054117854d04d209b40329037207a01ac03480670aae11e4288847509ca122c227406580ca0bba031c2ef092e055c2d580632366474a031c15b23ba055c11790610a9a40d4134826d02b215e482a806900c6019c7a391d9254d47162d582ef0b1e0ef48e282fd061201948ca91590df6480e2f085d080cb172c117854d206a09a492b84b9096a07d40329226a38b0ef42d582ef236647148f4d19522b21bec2f0926521ca42b4507519590ae26ec4b59195095a0b4c1829268a3a7496408285d70df61784932919506423bcc6ba80f702d64a040e789f6a38b172c830858324ad46ce85482eea32b42b44dd5159864244a287ed2590bad43e682889eea0e3117c2c791b2a0c70a141bd8f749eaf105487e43cf87ea0f3a545c2e502011b3611085470d9929de18b82811eae176a528d19509dd207e08b81b124bd1ee6013815c8f3b01a4054906285df0bbc3dc879d103e294484a8a60903f1e742c785ab062e2ca440f840d0502147e37786e90daa3f5c28f8f4494bb14847a4479fa14e0b0487c479d8f3a163c3cf8a4914c229743748f43208a28da52ed091110d1e7e3ce831716320c5c2c7879f103f424446a479f88160c5c14085ab0b1e) (ReplayFast.packedGroup 6 0x2c245a281d98b6242920bfc5b103b10046008859f14862c2c53b8a8302fe199c4a0417f8022167c5858acf0022167c0bf89a5013e290c7e686ff0cba151c2b484fd0a32145c36b83f303be07941b58b070a9613c227ec59f00221624521817f134a422c7e643b98a9a17c20bfc0110b3e290c2cf8011161629dc8738a82802305fc03183b92342144c008854b0b4a11942c485d72132129437e83f50d722b147d644d5841e1194252839701f10ee62c4817f0b4a018c23286ef0d72170c7d6820f0d221a7c37985e30dd23d0c008859f09aa2a942eb84a50266151406383970a061b1c3ef805882ff167c2c483b906223024031846521ce0cac4e3895f11b6068425386ab0c3a18ec4af806308ca299c2d584a70d5e1ab457486b90bc2152404f85c3234205fc28c913888470be4725823f03a23f021dcc59f2152302212bc54704420c6c18185630db100464d9859f00220ee400889b30b3e1624031846504ae30242a185a70b3e289c18d85d90df6178436c888884af150c2d3806503ca30243de87bf0d0e0c847e68b3909fa13ec7e586ff0b86146431e8256802326cc2cf8589002219b42d2854708462cac405880d14a60c847e681e50dfe1bf437d863d0d861ae42f08fd109fa13ec03184652342170c28c825785ae097433082568847055c336859f0846018c23289b30cda151c2d2859f051e162485483110bb22ce47e586ff0dfa1c047d685c30a3218f434885e309fa13ec34481e505ae097412b804101763e9c34fc031006a10a2344c7a30f4203e2336c0110b3e2cbc0ab859f1366236c031895f14ce2d0c0f283090492068485483371e822ba40598f81013e332a008c2e90b3e0a3c2c490950cce257c206806308ca1a7c7f890bf20b2068c0d286ad0022412a333c32b2151108e4ad88d700c6068455243b996862a742d285470636176437d85e10db2235a07cc4a7094a04cc063925a80230ee485f840d22163fdc18386a30cce1a44302866d084e108c07c838f00210ee620686ef0dd21a447eb842320123d141c7840107721a224d9c0630b3e298c4e189c70b3e25ec032898d0b4e42944d98aa502ae218c0d088f294c73e1453146878b4e41bc3434f858b1211942d3859f1f0a14fc2eb9099094a1bf41fa86b91f5a3f262798f878a9a155a7c2d0e71811298e2cf8a6300ca3dc687387c29e8f3f6424b4e17864628a2604ca6700ca2a82552c59508ca16948504aa38102414a54bc08102b92a1682e820b041a170253cc5e51f7a43ac2ee86a70ab2144c83b47c3952e1f065518aa514f230243e187c10b4a162c2eb86fd0df61c0435c85e10bc62a1423291b91f5a170c25290ad018e083c09983f9210930c62ee90590df53026552854514f12c86011802702c918ce308863323012c7603b80a0836f06dc70b4ac188c641fa52ec411201122967e2879da02242b23c6c54d044a2294121435d87760d723c4c5cb24ad1b662ca909086af0e4c1ab46c982d243d22f8c5c91f090bce18782f2883f172420f45998b32447a2eac5ad251514862cc8f70837b06f4364451f8b2641b2285c12d248512be2ea90d0881f40a471f43498a9a0d2217fc31511ed09d618a831311ed08b6187824480cb08b42c78a770b5609d420588c721220c0c37786e90de61ae47b985e3203e26bc2a6806508ca3eb42798f8684eb163c53b85ab05020bfc219826721f2103c37786e90d221ae436a8f73084616fc290834f09e612bc266859f04ea21e2257c27511b5103e828909111590bfe2c78a770b560a0421982ff21f2103c2c7826710f2236c2cf9071095e145446f91a10a0e1bbc8eb84cc85ff10cc116858f14ee16ac14088c705fe281c22b826721222c74377859f0daa43b46188f47164110ce2328062881f424418186ef0dd21b547b98a5c85ab011c021843284eb0c0c178422d8a16147c2c78a770502019423282ff04ea1e343c4830321221ba47b985f1203e243c4b7854d065a08b43ce91f102aa1b64178821f207609a213ac06508ca142c28f858f0b560a0456084970606424437786e90d723dcc2e185f1203e0b5c16a841508560c3c7f691571d563bfc60482750daa190c2078611021e36ec025843d01ce3e8a560c0650a16147c2c78a770b560a0418190910dde1ba435c8f731f5a17c480f84f321e62b0447b895f182613d44b04ac1861e455c27990f30b922b0417889c70ee6087c27a91f11f0a152c4e44ac1861e2b02153c353054d142e2c78a7700ca119428591268f1b29dc87c878c8a173f240328a770b560c3c87982f309e6141c4338fad0a16237a7e4c06508ca163c53b85ab11b642b437786f30d72178c7d685c309ea237c2a58fc8a24f43e443c50c18a0e1342818c55723e6090a4dcc06b21810a9e1fb82a692a32d0c8798a1c8c933fbc80f451f94ee147c466858f0b56019423282ff141a0c0c84886ef0dd21bcc35c8f730bc63eb42e1901f09e60b3c4dc854d0c92416c25546498606407c4dc85f112a20cb40ce830f068117c6140831505d90bfe2c785ab05a60bfc32485c28a3f163c53b85ab05021034133851f11b60194893859f206217c2893c4650b1e16ac43c82d30b861b747e19126a29b0c4c4b751279f5222d228fc40d0a3e424235ad0ad0d6a3cc2818c515255117c6232840d0b1e40c42f850f98b560b4c180914d0b85))) (q (q (ReplayFast.packedGroup 6 0xf3427a82d703162c3c59e88df03420dec4b0456b879a004416b84f503162c3c29b856b16790dee0ab87c300ca29aa0c5c4f30ad20dec0c5456b886642cc8d0437b89e604542b484f3202e0ef42b58f9b037e013c16b801107ea1a2c1bd86af160a1ff47ba8945118218ec7f9468b87ea004429b82d7079a1a2c5828af908c6403485646af802214dc1e6868b80c610cc84341e38306078a29ec2d7156e0f3429e8a7100ca28c229ec2d70a7a2afc85487d10fa60bd42a584228a7b00448c782d70a7a2ada31dc6eb2159158e0d0909a8a7b3ea455544f1864625ca26aca771469123e37886ef0d861ae494682bf10b510be7a18fcc879f2a0453b8a4085af0f342d2801105ae15147b185d685af0f342d2801105ae10bc2c4853721fe0c8453b8f4d079e123c53990e71f7a2682247c15714e510be00890ad0dd23d0c1e685a50bae151c16b863b05ae123a200c501040e3f1216bc3cd002214dc21783c50b4a0a3c2c482d709e2175c2a280630866468455286ef2132129435c80c70b8616fc09984ff0a020b74345840085af0f3453b85a5214a16240088537085e0f141e780630866468455286ef0dd2426425286910d723d0c063869f1f5a170c2eb84ff0a020b5c2a2862b0fb6055c3d844af9f523dac947442f879a1694008842f215a1ba47a185d70a8a151c4ca90e7091f0f342d285d70a8a29cc53b8a32885f0f3c1e685a50022167c14785890ad2018c219853711ae1abc55286f10dde1ba487f90990d761a4434986b91e86129434f8fad0b86175c06384ff0a0204cc2a2856308ae10bc0ab848f08160b548de862a891f16942eb854514ea1f5c257442f8b4a018c46b86e91e86175c29e86ef0d723eb42798693214a10cc24784d5085e13ac55c8631254113562d28fad214a2c54407840b0f3e13522b1c3cd0b4a018c00888d70dd23d0c2eb85470a8a14f4552858908661bbc35c85c30266426425280c70d5e42941e785630d7a29544da8f6d1ee11af61e681570f8229dc51d4563879a004403186b91f5a140427f84f30b1210cc348869f0b3e15a427586310d7a12642b187cd0c551af624787db155241741a98eba895f29dc26a43cf879a0f3c03184ae8d5f3d8c7f54661864a0c8442144c58a96451427581df098918767a1928e8b9f15142a38984895f00441e685a5095e173c1818a77110112be25783cf1501173e81186e91e863f7c2ed44af879a16940088661215a1ba47a185d70a8e173a1e7c3cf095e1874330c3cd0b4a00442c4853721fe0c94191863ba1ce25da30ec4af079e0f342d280110b1214dc55290ff03420c9487388568a273c4c0bc8d28898b0dac26244af879e12bc2789114895f0f3c0088f63079a16942ed928f063a28821e7c4f1095e0f342d285d70a26245c1e791a0895f12bc1e685a509e2175c7e685450a41173e87388ec8a4323ac8738926895f148437d85e1002214dc2574521879a169453b85d70a260f3c257d1a1235a212a1e7c3cd051e162437985e30dde1ae42d289170e821d0c2328fad09aa170a1e6c0110c3a0f3485686e91e863dcc29083030cc20f3c008861d0a4242b43748fd71f7a3d0c7b68a56879f162429080110a6e0f3c1e6861d095e42b43748f43148a28f435e8feb0c75148630e8011215a1ba47a186af0f7e14843de90e70b9d148630e8011215a1ba47a18521134e3f3452247bda1ce187400890ad0dd23d0c7eb815722061ef23dfc61d002242b43748f43145216c42eb854514f51abe30e8011215a1ba47a191151452187400890ad0dd23d0c88a910f21ce25fa1e6c0110c3a0f3429b85890d5e3abc44646af8d5e214a330cf6d0cc23d4a35ec6e91e861bc434082a71eda28ba357c61d00220f3481186e91fae1abc44f8f431eda2232357c1571f7a232a2e7c8f51f9a248a1e6c6af117e0f3435e80110a6e18748d086e91e86173c7e688648b9f25fc2a385ce8d7b004429b861d23421ba47a187bf131d0f362a680110a6e22fc8d086f10d021aec17e856d0ad648c411283b122f6090c1e681c711563f141e98ac48d5f22fc30e80110a6e46843748f4321ce1abc42b45dd9f6a177230ec0110a6e0f3c58889a50de21a0457782a715961ba47eb8fa9166623842b69261139618747b98a6d0d7a202c4b149a59622004446bc5372341203622e913090170c7c7be46bd82ae29b435e8aa6879f0f3c59f45cf863617721e7c4f1101a0f3a2ccc30311a50f3e0088537079e2c0c27885890ada2b8c2e786e91fae3ea4593926110150fce7558d0b049a39f21e7c0110a6e16245818ac306a60c3c46b83f30b9e13cc37886bb0d0216640e38247075e022c1e7855691af13c4406c8d306062a64873880b937e3f3452f47df92fe0c5c4c744f18df6178427847bf9f9a28a23deca571f9a26da363c8650d5f3f3444646a387623d121e4c3b10a6e0d4c1f983c909e6416a2b1c4970ac51a2637f910e895f0c0c18b84ae8d0f0c5c52f466d9f9a2932330c31d124518ee0ab8a69111a28a412b8c1312fd158e1a98f228a43439c54344fd861e091a278d0ad00210fce80985208023167c0088a650022167c1f98a9f050216245a285b1062e422446c43f38b3e00445a280110b3e439c4e283f3165a055c4ae8b090b1215b47e686fb0bc241cc56385cd0a323e642a58ae7227a2d021f9c0110b3e) (ReplayFast.packedGroup 6 0x2e5c1618bd49053160c88646bf896a062c3e18583221a12d42598b4304df14bc19888a5038e08fa0c5c18b04de08841408fd11ede1afa0c5c281096a12cc5a1882903164192414c4b50d830c0c46f426f896a12e412481f90fb612cc1378bd317ae083c19b8bd1174e031409986c1105220dc5a2883b09ee3e9a414c4f509f620a44158fa68d8312cc25a882f10662d0c5a384ff1f4d09be1108281049212cc25a81e511a22d0c2c6853704de1b023edc81b066a25cc4bb87db062623ac5eb47db8fb6149c297881b066a09a44cac4b3096a27244e384f5139525de3ed8583067614bc19a82fb096612d455087c309ea2a9a475c335096a149c297881b04d2160c19d82fb11d625cc4ab8be9049a2dbc316824292e71f6c25984b514ce29ac27a8a6c92af0c4c46948eb8fb6149c297881b066a09a425984b51392271c27a88d091a71f0c0f2899091a32d1c53681e51395233e7bb8ba4903b207460f485b90b60e641cb8c2890b7454c61c4857896612dc8fd481d985e135c5ed41e98a6e164c0f490ac903712d425c91e4903312d425b837e902f053c0a98fba901f45344f5480b93b60c0451547db8a5e160c259833b066a0bec3e681c7114a2d146048b0a8faf01ac202809685470a8c12147d1875a0d523e6c52f047d1f06035806906a91efe103820b177d1ef65e28bf5052e2e023cfc20b018a09e23cec3dd06c91d0e13f830105350ed625a84b707691d065e484bd18351be607392488def0a5414b8e5a8d7b1af40be46eb943e286427a8a1c8d83238446d84f511bd1af60318b048d5f0ea423c45d59fd61b042ea46a580c605f2351c5e51fd51a7e21985c28d17104485746879e6a34a41f58f2e8d0b10548e1467780c2017423b464d8a8a46d231dc1751c5a0fac719461f87d6331a14fc30521ca193414f45b3807649f22cfc1d31d491666025804f08b115ae7dd85c90022161c20d91c90059073e19281ce8147013c051456585a20d022a0c54106460c8447a454192fe0c94491453d992e05bc6bb45399de632540b78d748a03082c57a44df9dee35b42108efe8983181c22844ad81da057a22fc54708bd0b3618a82cc87030e741c044018b661002218c0110b9214b41e1918c88171ba42e94355896a12cc288425b8b9223420bec8d306aa14ec5618537166e12cc20586a702fa26fc930825b164d05f60be8a99167e095c581435582fa2a642cc8354885f10bc3744355967e05f454c8687167e05f454c83550a3a297c37b86650dea174a1aacb3f08621ba47a183550bb1117e342845f0aba459222fc5d90ab21a12218c8d302fa46b454c44238b6246fa205cb3f0e02198c0be8a9914be0a042d883170b3246fa200c5411f650f361e0834c86f714ec83a417d91a6297c59f85b102fa284c182859706f6174212dc25b08fd0dee3748f43251e2b8a1b1c30d119d096e1db8ae282fb05f440e830d1032096c1bd8b27158608a411f81db166e071c29c86a5160505f64698b3f0a962cec2d68ae30a9a26fc1b18b2702ae255c04f91130dfe1b0c52f81e502fa3f421b1cb3f0a962cec2d68ae321520c441db836284b72cfc1aa90a90622096c25a84b316762cdc15ec5372281096e854881d10323f6459383111f1e2b8c1d88362833f0c3415e417d8a8e444c37f86c309be0e34380861f064a206c40b825b02fa08340cf8af486ab16c452f43518b9245c21a2c433167e117459142d78102066a16ac011007600e415a42bd80220a0c936837a84cf124c79d40f9881616a422f853711ae099c37886ef0de61aec34886930d72178c16b869f05aa10c437c90a70a020af407c42d786a213fc25f426f860628da111c2f10aca11f20c5cfef2045004613782d7148e004416b826f0a6e062c2c483cd0846230426090230de21aec25f8fc50dd23dcc37786b9095a0a3c2d585c10b7e10041c8853d1352439c54482810daa0d141aa86770c5e088c7a4453d879a004416b826f0316230426090230de21aec7e281c70dd23dcc361856d203e3cc45448b0f0612152c31d44c185fa0c0c5448f410957071c45244278b523d52211c0110b120b5c1378b0520a21bc4340853708463da4568442381160f340c580110b12414437886bb0982071c27e43c98a96476a1dac3a106fd09be0c5826f00210a9e29b879d097d09be29b83cd00c6468437886bb1f8a162421986ef0d72171c34885bf0ac2109c09785ab097e0d44103869f0de6178c16b828f05ba196451f87ad111e3f8c1fd81a90955062e16b8011079a09bc0c582a7076a14f2153c4f5159242fc587426f8316004429b83cd09ea0b5c1378ac9161e2cf48d086f10d020a9c576437b884642a2137c26f079a062c29e82d721aa1ba42b4854b09e613ac0088537095a152c1878557073a2b44818821f044a14944d4426f831614f41e680110a6e018c8d086ef0b121ae41a9869104de440417e86f10d020a9c219859f0ad2152c27984eb0c620b5c2b783c9092e3c7c22b8439091a2b7a0c5c3cd0ad6062c00884f509e60b5c2b6856906f62bf459880650a96405c549830921ce0ce431dd17b1f1d0dee00882d706f642b43748fd721d22b421bdc3cd002214dc27a82d70ada01948d086e91fae3ea45768a7d0a960dea2b5c18b05ae2964008853705ae291c8d086e91fae3ea451f437b8d463e3a0c5c56b0022)) (q (ReplayFast.packedGroup 6 0x1ea227bc4f704dd1c86390873b14ee1c7a338c0770ce11f6e25984b706d230ac1e283e1011e2d6a21fc38b087d1ef6619842d17391eb625984b706d11ea629385568f3b01bc8ff44dd896612dc1d1879c854f13743758c3d04de12d442b8607054e1dc661683eb18490a9e1378617096a181c2c08575089e1dbc8f684b515ae12cc56a8ad90b1a13d4153476f82764a1a375c4dd176d037e02580e701bd1b061d191fe8d7f05240da44dd84de1afc26e439b8736206235fc1871faa47fa2fdc0d1036913de25984b7256113768928bb289b709bc255c0e123fe01bc08043df83ea2f721c0c18103690b562fd808c853315d42c0804b009e115213ac2510ce109be60e826f0906306a138c4b3096a229a137c493183500e60248038833312d425b838083170ea491f41398a4e14bc25a84b9240e432c0c2818304da07e206fc4b9096e00dc57040ab817203145b4401781be005c18887db0b0612d425c910d015607e409c899111a62f4c1608199172904e600b80df01560c4c137818b0622160c886880f060212cc09c90230dde1ae454a89ca84df02ac4ca413995420c4c4e340ab802e0c4413a85270a5e12cc25a84b9096e09bc138910704d2090405581f504d600dc93f802d00e20dfc14c813915d2236c87286e91fae43a47ba8b2e853309d40c580df002e1f6c25a8a1d13f60a646018c2705820dbc5d28119140d0a660c584b3096a1baa09cc527002e0c44297826904d609bc3ed801701be062c09c85270aae0f741ef874084eb005c18880df053212ac498827504de149c29782d48957005c06f82990622149c2978315063e264413782d5a4c6090214cc017062220a2138c5270a5e0124026827084df149c29784b51f0209a20c5c4b50972062c0fc87db01be005c188852f09664234137829905820afc5ca8bd1033227243b789c70ee20b540c584b5097207e400b80df05320afc1608b95009620c216ac20b0b0615b4155833d16f640545d3812f09ee417a0cccbd101be005c189831f04a224c45b3819917bd0a6625a818b097207e43ed8bd30a5e005c188908d01be255c18786bf17e509be3ed85830ada0c3c158418b802e0c443ed85270a5e160c25a856d206a09a41368f81105504e660191f90582233a06fc0df096a29ac3d487ad0966299c3ed84b90b2629b427a85a718062fc409c81df03f23e0412487cd05fa0cf48118bbb0de21bbc09980c50d861ae454284dd071616fa09cc0df17e2005c18885270a5e09a45f0824b1301037e27980df0966299c2c98527002e0c44297826b04d2260425a8a6b0a8613cc17e833d20461bc437786c30d7215545308a6d0b4e16fc26d824b17d6128c5d440df82721f3200bc4b3002e299c2c984b514d629b427a85a701be155453081390f9a0bf4198833d20462eb460886ef0946471a09cc4b30956299a06fc4b5002e29ac2598a6709ea09bc60c4017802e0a6406f818b0fb61b043de8bf517d20b545e28e5500660cf45d68133018a0c3c25984b5143a28643c58138905700e415a47bd81be0a64194801705fa12cc18789eb14320a0429b859320f91b06293852f096a3e041988268802f14bc2938299206a1f6c25a8017065a09a41368f8100721ef200bc52f0a4e0a6481a80df002e166c01cc039097212dc04080e10059005e14c80df002e149c297859b866209b200bc52f0a4e0a6481a80df0fb6005c2cd803b2491166e3de82f5152d005e8b4828f002e008405680690dbd0b56293852f04d209ac60c42998316037c187896f04fa0c2c4c884b3138e14dc2c982fd20f909ae25a84b9042a07d206fc18b0b3609ac60287db17e6160c06f829905a641844e542998fb60a642c1906112dd0a662c18bf3105612d42b682d505620acc40b8f810d81037e3ed85830ada0a645cb80df056618160c78d6281bf037c4b7832d17ca181405d80c116da45a45ab46058fb62fcc06f8299172e2f9410589eb0c0a190c13946058fb62fcc4b78be504160cb46b18b7f025e1e2c3c384b30cae181445285eb05c2303c1c2806506aa03f403680d9106922963c38a1909ee17aa14cc0df0fb62fcc2c184b3096a12e42b68043058604a45ea81f503f2098c7c081fb042a2db45f282b1181e02ec3c38a19027313dc82e40df8fb612d425c828f01be2f540fa8f8100da041c14c40df8fb62fcc14784b309720b0c5cb80df106a01b409c81dd16f1037e14787db17e612cc25a84b9096e037c5bc920103ba303c03884d706fe301a41ac18f023520ae025804d105509ae135818b0b0620d4830883b906e27ac1818878906f0c1418088a0906b25bc182886684d7062c3ed85830ada0ac413588309067149c2978952906315b43ed85830562075c91d46bf93220c0c433426b896a3e04293852f009209ac3b9459b896a062c4e4859b180a0cb435f46c19ac620aa35fc4b50a4e14bc11f82431f023a522cdc4b50b06418436087c28317062c25a84b9049207e4259859b03ca2f5c19b8331174e1afc55086b5154d1afe195852f17aa1f6c5e982430d7e20c40b58b7b1ac647ac5ca80490eb205d45b348318fb615b443c90c70e7a47aa35fc28f243248d22cdc18b096a12e412481f90fb614bc25984b7106a2d0c41887c30d7e20a419888df215a1bbc325823f048648ec0e3807b03ae07a40168a1d01ce09f4182859b1057) (ReplayFast.packedGroup 6 0xc34158442d8456024c120442992b2247418b892a884b00cc891440380220a1c15b43ed8852156c212439b8cc6199435386f50902145c2e9437d866a44321b4cccf1bc609346f840bd817a0fac05342d585822f3a130ccb11aa209546ad42218a660f92056c2971bb500de8ab830b006e02b20ecc0f708ca360a01ec27f22cd00ee18d8220806f07641b4803d203a00dc01d8767063640843da403da03a00ec01e82610a6e1d9c3f984d106fa13cc3fa8fc70dfe1b0c7e8879884c31dfc2cb826121160b52130c5a50fed0886110845e83b3076413042d5a03a44a42ec85450ec5098613082d50f4909863d285a5006e00f437d87010bc2178c8398791214a0e6c3cd41d9a03a07643b68a7704c21d7a1bec03b007a43020ecc1d906fa3f3437d85e120e61c042f18037007a0da43ba878507370ef41f286a508662cd21becfcd0df6197c19085b1222200dc01d837d20421f1a1bec6fd0d721654169869e83b300dc01d81d9102229dc81087b686d300dc01d84fc86af3dcc7a1831d1ea50d2e6a18d810946361216ac64d0f250a8e1368fa503d90a6e169827d05350996021905684c73d3c7ae864c84c30c2c8ab422388fe148c11141ef82663592056c7ab0ffa20e403287c8810b01dc05b82d51639004e25e801306ad020e0208cc9008a368c8c18ba31742020c067808504c2099429a925d0aad02160208cc90106033c03480451b46460c0fb84e709ca155a041c041199201146d19183174602b405780250046020c0428f9b230e0dfa056c041199201146d19183007e011c5d18ba104c2098c13284911b8614d405683b124ba0d2c2ab83f5073a182c1be84e903de0a8c3f2870907da452c32e845b0d62129441042a3a3060a8c3ca8707062e420c0a787b08547010402383ed0a8a197437f85d70c9a16c43d3426f819e0e7492a837e83cf093413941c99f4a441c0f841899126227c0e488a1002221ac2c485a50c9a1bf435c81890b85072644f843311290626169887a819b07240f382a304de033405a825f0a5e08fc2c1856d06d20acc0c44369828248cc0da9207106618b2151c33d0391079e06683d503cd09be19f81c884bf2fb405d8b7483cf072406692b3247a2da405e8bea8393023c0e48baf01922ea20e4c0cd011e0f545d940cd819a030405b8b69011e2ea405a818320a906be2ba858108aa0e749054143828206d2066c0cd16c2050c2368b48828702ec5a940cd96b603245a940ab896a12dc12f409183ce0432047c0c5018e02ac41a8beb00f207245f64057841a083c104805717c50146137861704de12cc25b92b100a1015e2978bbf05464852028c05100ae206c912405780a21b9c02b88971842023c066826f0d82215c61480c7187212cc25b9245171600c48be862506d20f840d78b5c811f09bc259863104de47fc13786c110ae216c02b84dd16ba0144167842d0736023c1e280cd1852031c0378e15248a487c2f481690be60242047c7ad04dd015e13786c110ae033402b80cd0806014413786c110ae216c44b839b026a12cc25b8143006217a42f9836904de1b0442b8897019a128c910803d0aea16041e283e116b605a4047848316e2012437c819508aa12720a1c0cd0806128c028826f0d82215c90f81430be9100e13784b3096e100c1e28368880709bc3608857019a015c360826f10ae216c02888970736033409a82cf08d612ac21680590d1a215c26d8143080617d226dc403171112ae91c826e88d71b04137885710b6014444b839b019a04d425984b7006201642f5868d0c4a06bc917826f10ae100c5ad41af819a05a40d7442d806200cc01784f716950e6e40d883080af02d437588a900f24aaa028c26f0d8212cc25b839b00ae01449178b6280a309bc360839b00ae0334415885710b612cc25b83690c620f141f08b5916ba2d6c5aa80470b7a128c063805117862d2c0188ffa80a32d640238b5d0aea160422a8b4d085a2014028439b873608341078be2873707ec25a84b9180608040fa8be080af11ac066882b04de1b0442b885b073612ac06680bf005e09bc259863100ae309a255c0cd04de05a42558b928737033413784db073605a42558b7c873709bc360885709b611ac06680bf005e20ac42d839b00ae2fda26dc46b019a20ac13786c110ae216c26d80cd017e00bc13784b30c62215c25984b723fe0da403783c50bea3fec0238b9917862e1a2face151711136e23580cd017e00bc415826f0d82215c42d81690736136c2de87392015136e2fa8c2088d70334415826f0d82215c42d84b32452136c90f846b17f617d43188c208beb083c0668169017e09bc02384b3096e0da41e286e088d7033413786c110ae48a426d921f02d2488405f802f0aea20ac42d803d0b0212d42518bf90b7a083c2418897183e011c8be85e900b217d4301869d08d611743ed91ff16e2018403886f9240e115440e8b1e88d7026c2358b9b0856220e0c8849c8d8309bc3608882912f0e6c137488384de12cc25b84dd0a5a0f9c1b444f796a248ac5aa44dd84de13dc26e87a8906b031405f8b529063011c0228bd88f7b1ef4611482b826a1e760998bfa8d9707ec3658bbc8dd7031c80c42a7960213d457f41119872492c61340cd84de1bac153879d019a0442414c88314ee225a0c4c4b3097206240ee42a789ee0a9c1378b7510ae))))) (q (q (q (ReplayFast.packedGroup 6 0xb046d286530caa1834314800f02190b5609282c105aa4a2416e47f7a1d22b32278c153005911f623e8913064223a223ec32509e11036206847c8feb16e422a47f3a15646d2354c2d303ca1aa23f8d1dd06563a9a004c24d00111fb606990b48fcb193444947e3862a223a3f0c7e106320c5442c47e1907e0c4c42143cd82ca0f3401647df8d823e3a3edc2250f9f12cc29a447f8b0611fa211cf731e860a0418b84228f9343c47e647c781c244aa3ddc131026a04dc69c426d8102021c13647b787c245b23a8c0d307464a422c7c58f0ea11ed619c821502111ec672e8edf052e35d20e0c1c103e91eb643e88ad062e22423d5c313111d1e9e66b8de7049a37e23d2ce63052e3ba23cdc313063628c21dac3b508a91e6618d91a28f2f013410a80728f2749ec2c3909302c91e460b7816d1a85033e067819301620ca40b045df813e177a3c2c3210c6d1e066488d6f02d2383a214c429063a1e023c1c8cd11320c5c442478194c20c5454d477f8efe259419288f88eff0c8419188e28efb1df454d8a61062627023bec77d13160c84512477d86360c5c4bc47778eda28ac19289108eeb2644473832312e10bfe18b82fe8edb0c6c189831912491d9e0ce84a68d5316c41634015802a49dc0b244bd897a0e4c3544763944e3f444c6475f8b2e0c040bf4431863a29e21e0c3c108611d6e1a780508a87150c933469f8b1e1a7a362c2d30b56170a31fc16f18d9002e05d86430c7e058c2fc86c5001602823acc80f062e0c844b34633844a418a2fec217048d0426158828503e101f6069823900fa0422175c30105d5158606385c30b7e185c858447da11e4462048c5590ac211f2004c1ff0c6617f40508009001602423a9c43909351d4623290da8e9b06cc0d880728e9300bc01a8c9b190a16f464c4733805e00cc01a80311a9e31541f08d4c853f165c14f44c3806600d429b84c28d0701ec0ae41e9905e1f8c0198035105a162c32686fb0bc21ccc0f490e50ba220943c0830306c61f0a2c9d0d50d06435a261c593098501c60ff82c3052a384a015c1f703f201c4015837e806f00dc40b456b806e15aa218c0370861028e01b80a28e8b00dc8af4743806e3d1a39fc03715c91c8e01b91e68e2b00dc40f44e3806e138a369c0370da51c4601b8f748e1300dc7d14707806e4612382c0372105133e01b84ce86b700dc1ad4333806e0cca11ac03704691be601b91f08dd700dc8a546e5806e40fa36fc0370dbd1b8601b8fae8d8300dc7df46b3806e3e0a016c037005901ce01b80728d63172c2e481608d4300dc8d7469d83fe082c671468d848608ac114815c8b1b1f7c190831b1451123e29b858d215a123c7e54663822e066a23ed04f08f9197e2c085770afa15bc3dd45dd8a3214742ee85cc8c7315142d785d71eba3d82318c129021903e62c780f883cf02ec0f340138412004a21fc047087d0f3e03183ce89d3021c27443818b2e1d0a09dc13b0701014e09d805288bf0a0c22f46258022431a156c01105590ac600882b0856f004415b42b380220aca2d0c0110b41020e02180828c3f060c897461980221fb22cec30b1e81147e008851e8b130dc4372436180220d82282c3250d6513de2cb8504898f17247c444bf806a3862255c011238110be101863886cb004426342eb8bc2197c13f91a90a320baa081c42f20a103ce2ce9132807f16e48c4401f803e1f9c3ac805d0092018441e87ff08f210cc079861f0956349200fc03f0c4a007c030810309ee1d3425f874506ca0fdc3a483531e3512fe01f84f70e9a14dc2c98589077a040c027804d07c60d3c3a9864d0dfe1aec25f84f309ea13bc3a844f78b1200fc27b83bd003e01848a144f78206186427b861f809e0124025861f1b9113de27b86250206017402d8049036a1c8c0d084ab19b51866079810289ef189408183f701e507860ff91fc81e7012402580f2820700fc3a387e11ec6040a01fc631007e1d1c3be81030df617843ea8727060a442a081d1150f2d00fe34686630c4a18c42c48049009613dc250803f01e737342558d20807f12cc02e805b009e017c030803f0eee1a843c185ad24c21c543ad81a1039d00fe027803f0d421f3c7f586fb0bc24394391403f80ba006c8ef8103011600fc18281a10c32439201fc3f907f610ac259804f009a00fc024804b0e0a1ca435092610e6a1c442d6809f039e331c6768cb9034607840f280f320ad1a36318804f0e7e13dc25086a10ea23fac37d85e121ca1c3a331c6250c62012402583f71b9a3484255873f0b2e41443748f430c9a1d4a255c04f095618ea318c3630c6112ae02780490096198c1f584ab1b91198e027804900963734255c17b066e12aa318c01b00320572312c6a50fe1185e09a81330b85162624f85888beb372c1f58dce8be7012402585e982f205dc664458989ee012402587471a5237540ba817b1fa638fa27ec04f009238d466e83eb1c5d13de02780490d0d13a601b823306650ad600882b4827b04f4219817d08ba251a09ec93f127a118c4a1411f827a046c08f844d01d1139e0ff804302560e6482e44e5825e0a5c16e44dd80f6120c0af44db8b16165c7ee44ab9e0e343c1f58f0a893b00c40178c52892309441268e82890333e4676824b1a1d0ebe88381ed0c120eba23fc0370afe3ebc7ed446b804a00a40b2445f8022) (q (ReplayFast.packedGroup 6 0x171c42f89b3066a0474289819b027b04f479d485f961e17f641b8878854312f470a85c90916122423684a1032e0d041fa85551556458c11385c7048e17f458890f3054229cc0e488e70b4615142eb84810df6217c43185e111ad2c46587834510f220dc77f4b0f89b600f41d1897110ca3d9444f43a38b4a1194733403da01e217c4388895060200f21cec3a3073a0d32585ce391ba205d4692499b8bae3fac2a2854713352c1e109906296071644576426388c6098a57ecf0f1e16128c70d4af98b16445a4e3ca770f8527164e3897b131a29dc4e24aed8b4a46ac2e04ae9a49a01ec9234a498b5e16c45244ae793c2277c31c89dc868b0d1457c846308ba2c42572ceff1c1a128c77d4adf95be38fa571c407080a01ca25ec06f1bb9082610484bc95c3089c0164adf9e6a128c79d4ad581c24002568c47b0a352b3e22e81ac9593154c8bb4ac7832e42a201dc17d00c61af4264803b15012b1666e817b1b2d2ade4b18931124a01944a248e7956e2382472c8ed11ca0194473442f849a10ba561d0bb0c99035e20380d692ef25dc6ca4abf9a463b247748e8d134e373a538c5a51f61254e4a98cda905f29dc44243ab9b0e3b3c7778e3f105e0eac3cf43c98b720f2244dc8d5110e29dc44d4993841a08140ff8e46902f205c6a9824d19651e6e4c9879b14e11ee669a8cbb0f7235a255bcab711812ae62a98f5a956f2284032888e9557154c29a403b8076268a554c38d07263c5a54fc3ad0752155a54ec54b0a1a13aa54cca9902ee05d46874a999b8205e46634a95818a02fc64044f789ee37f40608c7089ef031405f8c7e870f01441c98387184d0c6618c84f6952716942c8911505a643820f5c66503d502a62a680a9220d2a267a18fce950b11ec7af85d08f73269c6aa467184a219c2011c0230f71153e2a7916a877f0efc0574a839f9a245253ece3f1baa05d46944a7982fa018c5574a73916a22cc4498a7710fd29b6104820f0c520ae47244a6982fa018c49f44e590a621544228a7710850a366da8e0e83df4334146412d825a07ba103c20709c9079e0ff81e694c704948cc49bf81a226fa44cc20b1131075e18781d687770eec94c41e1808a0782273c03309cd13162dc84c48a3f169c28f47238b721c8a383c0110e0d1c56008871494bf0c9418e87748a27144c71f4a578336410c073802c8bff011c0208d1a879f486c22c427382fa0f3c35e40a78176029c2ff827294ab10ec221819a948b0b0415f8da08b1b02e40628cf8862716345228aa7062629b2522c58d13951c86390873c947728ec06380c51d9128ee6ff80c91c690a3619c81f9050a0ac20e1d275051a070c11f4a37825a359a0dfc1bf047d28d60708164937f48448c9482b937e3902410c8211c8502de41580b6946728cc8618e0e94671e040b6816b103e311a518c289005928be0b58d7e945708ec29a482b818a20aa34bc22704811a5634a869694330a5c16a44919d8e124405d8d20936b02ec004449194323b1a240c491090226d4759407181b601c2514ce331afe05a464e4a1d9b2a05ec66d49c9943a272462b816d1ab128766f98c6b02de34da50ccdcd1dce3a2c6908a138252269a4e4c16902d631e24e1c33b056926fe6c48169194d26864df8dfc8b8b26842e2495392a632e24dfcc7f02d2357a4dbc52d07c50fa629683e8936b095473549b386b60aca4d3c2c30011269669e816f18dd26866318c9302d235c24cac16b02da31724bbcc6702d234ca4b9c8750602226a4b8c89f060221da248c491090125662f5864304e6092c1288cca92af04cc7cf483587c6025a364ce411e0a05ac6c445c78d92171c6a046c9a26a05b40b58c5e8b8f1b2463845c59c2235140b78c74835706ac41a4237846e14d22acc5c50ab2171a4a9c169189d24f608e819a922736ac76a82c51ce102b669b80ad1be123ae02380450082339a46dc031006a00bc62d48a7a55a387c45340c38186236a41ac8351a5e04a469c4821904234b2474c1fb03ee18a2061c0c50185236e06180c9018231ba469c031006600bc62a4167804a059a41cc8391bfd234610b82e6919f233c76e8dbf05863a02467c8cf1b5e0afc6cf48cf85820b1473948a985820b146f148978086225a34ac0c50d2920ce15f8d8a8d2f20cc34a41ab825a1a5a089c127022606aa41cc8391b5120ce0648832914f12e42c348a5871e0e5c75f4899840e083c7284897808a0104660483f808620fa42dccfd02ee330a42bc4a31d9904360868454907f010465e481b841e206a0f7c7bb03dd20d6097812d024a363a17fc2ff1301075e0eb82e3055d030e06180bf018e31ea061cc6b018637e205bc835199a02dc635483982ea33ea34bc133024e34c2065c049019601ca34ac6970d2a33d241ac0bf0172312a419c0bb19ad20c61c48f2c838307047c082b6905f04b40d5482d9e6e128c79e482b8176030462448258732020c7f1482182ea376240fc1751a6920760ba8c6890370e649204817849609446574811831e11ba090c44b0241203e1a3802c888319d4896809a873f0e7c220813f08ed201661f85c909251ff629683e48cbf01140208cca8ca7194c74d82051cad194e103820b1c9d18a63148653041a07fc73b46538c5239941018e9e8c530804107820b1cdd02860d590030141111e223865e821b0644227400f840e) (ReplayFast.packedGroup 6 0x87c28e83b91ff240dc56549ab88fe267c2cb90e50dde1ba435c8fd714ba055c59989a788c61b1452c499f8b2e439437786b915de118c3628a3e83d70c6c0f5906484cf115c13349898b221b12048caa704fe2ccc8a784110ba2024487d4967860a0c0c4b349838d9e090a4b9c1730326063c19883351a1636ec76c89719d56217c73e48d591aa175a495cd671c0e05a464445099906142470048d58b5e235247ac5e50bad1a9e35387010c99239667d83eb1d8523562d285b1149923262c585be918716542c58a8689ab135456c48b789c2193244dc065130122664cf899d14ee25d2270c6fb0bc24482211c3170b620a04181840b8846138420546d5860a0c0c4ef44ed860a0c0c4f244b1860613b2209c4b108261b52352c6a513fd1a2e07d83e488ff11fc3454829865a0eba2dbc6f924c111fe23f82730b6e199c50a45b784e611fc58c859702ae2ca42088a610b6e09f487d90e48a1708a40ab830b1136090a23fc47f0cce09ca23fc27302ae0cac22b8229221a16741858a490486226c24d847f21fa142c37d8b131f863ef223fc54d206a11fa285d259067218b42858fb91131142e414850b02f9226e24a922d254600f244cc30514111f2627987c88d1705f434581571135221e2a585ba9107162c835912087a30f445554791976e2e440b48b608f03327c6c081691c6908ce3c0879118e605ac63041c584660a240e248759a1a3b6c6de8ead10be39fa431cd111dc23ad46e18e8510bf02ec509425584a20954736485d9132217472c82051d3d14a62e48529077a42d20ddc1bb0c3121761068a6c8ffb01441a787fc909b381c6a082971bbd189e5058463140511963138464906f2a1c2318a7e88cb2ab42328aba8eb744143ad83e482cf18940b389b2905b239447a47db8fb608948fa47778a52155a18fc31f0eed20a67568d0d049a39fa40fc045008233ba367c805232d190694d85568c6314ac2ab462788c6117455a44c7808e010466a4291858218c2085c81f197500f601e810b093630f2085c03d0a5e14b429384c7096e12e438884a0807b189c320803d0216041441b810b01c2056c7ce882d0059042e61d8f031b0e198441488d5118621d42d7859705220a5477788870216055c46484110ace1b3a41bc22921520cac3e38242905b07442ce48299e061894330817d110e1a2c0ab810b9186472c085884c904b08a4121481d98e62074628481b9a22370c0ba8e1c902301ec51a468b91aa230c34588c88c83128431381570935189e01e82728c472a6450e920c8c4325cc181830513cd142e4d5868b136110a62c58eae883b10a454d892b064628921d5c45d118904ae1d588be819f04ac06743dd841e45f21d5c463116d033e09b8d8e817f10746fd8cd91c0a364c5098de8814304cc0938db0813709441258cea811b206c69240779ba20b14747403d807a02344418adf013611bc0c68173110620447898ca500ee478c2e340779c7e3cec6948135017e01dc05082511d9d026e073807b01a6059411483d30b962aaa046c03d013620a456f80cf1e063294017808d1e26375471f8f3b0aaa049c0bb816d017e38f479f8ecf0c4e0834412408d994a2b7c07083351d9e0eac195816500ea02340b68e3e811b13dc0468e3f1dde19043cf43ab8d62057c7ca80891555033e070807b0f8e059419590a90209026e01e882907ba171c6528dd51c7e3cec6c38127019e3c4c0bb8e3d0c42188c30686030cea117404d40cf994a38fc05f8adf066a033c53e83aa87bb20a456f8f0301a60f74330850b15bd20a601e849a903734842518cda87070e0c71c450b8aaa3c8c0418f3b0722142a405cce11b3205d46f0450b9d9e38fc79d8f3f1b0e3c8c6ea80c50842083406d850a8fc31b9c2e347ad86460c7443d43a38b2a0e8a330ce3f02d6361a11ac7e1046918e641488c4846b18dc33082348bfb202c18284ed06362592289c837060627aa276c3051399034e069916c871b0e3479244bd905a3902246cc8718ca0b0c63b441d883a031405c8cf6883b37ec05d8cd885ff0bfc3ba43778efe1d644ed435d826e206a131c1291b2504f67208ed11de23a4c6958dd702ea269a01ec03d02ae04f41bb423590aa0c7c447413d807a05640ab85c904c608d4555846f207a29f409e4263807a055c250411d845e0ca47fc403d84c60ef42e49231023a098c8ef8adf25060ef41f18ae5012a12840cb908106821b9c1ae803d06060c144f589e113d22a94232838382d6360a01ecae515fa00f42fe435d86823fb48bc82e50e220d74039403d92e200f45878aa508ca3b2c7948d2507d6094442e437789422b7a131c11d15be17242459231023a2b9456f82630942065c0ca83410dce171c8b6806906ee3fb40e48303090226444c38989130618e44c2437786060c144f58ae713c50a862d0927a84c7047456f84a1032e2bf453988e70f5a0c4c1318828823b047415083bd0b923e742468553155610741b88ae085430ef42e4848908da12840cb815502a248c420283410dce0fd42a985551556089c58382a106ee171c1ee80fb079a13441c184ed0b46136c24089c50a6e42b437486f31e86178c252834521fe175c189854508c6265a1bbcb0f11cd0a861a082e522f22b8a08ec5c9023a15341b891612211047625e8e1507ea17241508f9d1e06154c1b8837722c2))) (q (q (ReplayFast.packedGroup 6 0x2c00b849902aa05440ab82732446004c27985510be209ec113872320f202b419a821b102502b600b817306820c440c7819308a2025643a836b0057144c26c83030f85004e00b8631022a3e1c316823f0672004c19a881480271a543138173068204b4474818f112e1b6c2f68abf15ea215a005c01709320f14045815702e60bf4198833b208608f404a823b0b6e1be439985f10076152c2a8925f0c5a1804268885d0d2a002c22d90d9073e11e40fb838511d6004c0d38fa70bde196c01582bb1cd23ac47268e97057e081a015c8e50c55004e0b8861b0d6e129a005c69510ba04b4313800b00561b047d385ef00b218bc33580130f02215c76082bb17ce3b12009ce431bee004c6ed400b8c4e04b434a80ad0cd20aec3c98f091d8a398468f8ee5013609e414b800a857732dc6ae8d730082131a056c627025a1a5432f80ad05751a9e22886a708a51e0675c84a31d6d1ab6066805104f23e9c321838f0cae233c5c48bf9040e2f1a2acc77707c912c618985590dba178489090e50eb212c22fcd2030d59131e128905c817b1e0405e88570946349c65186711e2102f626380b7093a38a42f3862b0bf2409c66e8e2f1bfe094405e47938f4a3ba440f835d1e7119a62518f1110ae128c04d881f20b902b68aa8695025a19a432f87930bde02b46f8865b0eb20b723c9c65f12b10dce6b68ed90dee0dca3c5c48112cd0f3e0c28181079e114a2b4c5690ade114a337ceb31a1e3b7c6e0885f1d051046816817314ae254c03a82510cdd0f3e2c28419082101de0be80630fd61fbc1e74009825a1a54248878b0946454457e808d1ba23a3c03b80088f1707b4240899913622a144e0478786560d040a587048ef72c946dd477999b637ac6ca8e0710be37f2382c8d10d891bae6ca884d1c0e350416a8e1a85cf052c86c82e68db7365c6ff8e091bda217c66e42d78656410c16b830b221a1fc42bc86ea8c4f18d43138f3307263c62362c33b1e811b06023804107fe346466f8d15104e347234bc4cb0b4119ee38281f88cd319a471883911c4119a61ca838f1c4518d61ca8668825b04b43dd867a877f181c1df83e500d640e2216c635085a1a5c40783e48d7700c40198d488d4f16e41bf40cf826a033a349c3130eb210cc4e84139964204e40fc85b90f250efe1df83e48bd701ec2f5467b9c0a19ce09781331a7d19a61c783971e4118fe0758cde8c4f0e441cc8f1c8a07140c75445ed806200d46bd45eb96421bac08c81648a9f12d42a745cd8086010466244af837a0d0210fc3130eb2087c4ed89cf095e27422d4c17d142a275453b89e68acf20cc6c74561932a269228ec63f1a7114562de8312837b06f4886450b80be017417345039dae36e4684885f1cf5137e6828db710be39e226ac25119c906f60de8f408937342c4b88dba88b3198478144358aca45b2209ce0902d2322a208c07b05f605921ffc047008233fa1e7c3950bd90f2e022804119c50ece8ee8b20870305f4507896b13aa1ad4508437389be0fcc4b443278b0a0f3c22940a388b2436405142eda3c233ca16dc3d314550aee6fa8cd31bca37bc8fe427b8a9a08944c142678d4e3ea210fc9fd13ca01944e940f39b0638e40b48ca081233bf42518e0e802f005c07989f5140e087c00b80f313ea281c2a2815714060244502421f93c60c0c45b8a048353083c92d40f3802e11fc07982bb03522b4482286fd0df61a442f0826702ae09ec18189e90b16118c561821f13c109ee26d85d084cf126c3138266835311fc00b80f305761e2c3c38a1f0b52162c231827b0a2627ac89086ef0dd21bcc35c8f730bc6109c2e184a5094e06a41cb820f07f6069c4b7901f24b509ee50f858b0b520cac16d85cd02ae443428a8a0d04f610442b38a5c85b71ba47eb8a5d02ae283215dc3c513f61de43bd85af13f2162c2319099094a129c2b086dd212e1b6a10fc16b101903ce23f801705760b6c82286ff0df61c0434085e10bc6087c4f888b7060603cc4ee42db93e6287c16cc58b15810aee4fd87790ef627b44fc85af0a7643542c5846315f21bbc3749099094a129c34986b91e860ffc1fe81a7084e170c7f5820f24b6179c15d82c10cf6104c1b98434843f14ec7b4911b02da3d9a0d4c4a50b7e0fd47e44091876e1fca00bc0910352005c87286e91e860b6c26a8a74802f43943748f731fae0c1400b8a8f15b609fc8748b1705b20bc4942821f077226ba16cc47f21ca2b6c5478b230dde192c3788681157a0fdc1d9853b0796022c16c89af2036071c1c082d3149d0b6613f90e50dd23dcc4e241a988fe43943748f43035203cc16c82db8a8a235216ccfeb06561f6456c8ad7006e16942eb8547132e1e24117814f233a1b020d4c59721ca2c8c37786b9068a1b1452740f388ae142a048c47f0b2e0c1404885af0a36426487286ef0dd21ae47a18f73208a3fac2eb85db0a3a151c07981a908c61b1485e8a20835329ec0bf8a3c81e7165c87286ef0d721bc435d817305d203cc23184270b861b1425384a505b20b6c19381a9072e19a4339850309861e542f540f382ae2b72048c47f1356267c182859721ca1bbc37486b91fae297407989a7012103ce23f90e50dde1a4407986b91356267c2cb82ed08c61b1452349c5860a4a12176d0e50dd23dcc378865d002e0c14553827f250a0bb417889cb0622) (ReplayFast.packedGroup 6 0x1bb42ff80a6822b16a43be87b0814f38fc7678f351e5e0e2457a4069802e002c004809d0a5a14a424c868501a61ddc916874500d201ac0a881570386167c28880a38b42107a03acd671c0e05ac76c40098012002c0b9810500ea0364051832b022a0cf40c18539014e361c0b78ca4822b002c004810500ea103a06cc33b067e171a051c07500160024082817301460cdc19e81830a72029c88481bf1ddd029e76c8eab1a16323c1058670814711ac590800b020a05cc49585c7134213dc198820b205a104413c818d0102190c4bb81650c2203641484075802e002403a832b0146029c19d87050f0e045c16b40a3865606c40d9833d0302443411485790b0a028c1e740a786160d0203ac07b0012005c590846b22de046420c8075067e0cd490e8a570b7247942fb862c80eb00240058075033a0cdc19e8183208e045422d80a6822b002403a8183066e411c19e801722de106408c801b001605cc2b4817108a604e42d1866f1e060c1410f4075802e45bc08c801b04e611ac590807b00160024082817300ea0cc411d823d14ae194c08a90d9025e18b493f8b210a9a17dc90381f505b616e42a78f570b4104be5c78bff173e305450c8bca822b05c41c28ade80eb002c004810506820c4403a8f030a26103427640ad815a04cc51b40ad9c0e04bc6a040a7815a3c0a03ac01708560cdc3308331065a05cc76c8d6d1b7625cc33a83390c1e1bdc3018a62801300241858074812b454404684a31ba23a3c42f8eea80eb054c0a785cb030e065c0c8800b002e1fc41a080ff0a160b442e3916d0f0e1b14114838509c647ba004c187032e06540c8800b02e6025417e833b208e002403a89a1125640b44bb895304160b0418982510576029a03acb21020e0384036816503e201d416f866f1cea3a6c68081ff04e9002600b8195032e0254823833b05fa2c840c38191001605cc408916f047a08ec0d580d90ca61bac000858d0012155408a8753079207e416f866f1cea04f46d98e571dc60b140db41158aaa089c1c24009a08e16340d5810d05be002444b866f09223a6c680845b098e0e5c258410da0f204540fc409588d62c840c38197032a064400b800b085605cc1a080ff0a160b442e3904700f645b48b786e501b206bc44b820307ea154c2aa87510fae0f4c04a86c921de004c3bd858d024e483c1bf86130c1a2aa408685e703f619f2101c39f03931a6c33e821722e906be10981c8821b06bc3fa810d155207e42b985e7084a01f44c982031c890e7e823827315ca2bf428984ed06060c4c2e785e523690e162a981af22ee1fb204ac095040e3bca16fc66f090229140df831312ea0aee45b8980844f2e7c61a8c1518862ffc16085bd05bd069e2848c59034d08862098d68834f147470041718b9615cc2f5402b87b60454303400b892e002c0c0800b036206cc0d38017030e00ac2a882150f2e1acc54f84508057002c0d381b10056061c026833d002e05c45718211048d05c62ab85590a9605c2103c77d040e12a20d3c00b066e089c0d3802b0016088424a8181002e12640ab833d067e06cc0d8819d02e6060c15d88748703169c53542bb815a091c22d85b308a10886005833d0056069c2aa80170aa208842dc8379231214343a64221848e090c0718220844f060c0f641a7892e002c19f81810306061c19e8173034e21d20dcc24b09a9069e0158017001606c48a28187030205c42ac840507ea067424981570c42144c36a84790a8a105c25485a3234d05c61d284c0812b188428986d5012a15142d28313227d025631085130daa12a430e86aa8057002c19e833703060f54823802b012a18c42ab823f1f26152c0dc402b8016060c19b81b3208e45b41ec8181030e022c19e833f036206740b981a70aa20aec01581710c361bd411382e79daa137c750402b89e6067400b85130daa02b42a2845b08a20dac359850d00560c4c0df8b030d250aee2e580331e8106fe18981bf0bf9069e005818303020cfc0c3833d02e6069c43a4227a2420c4a0d3c3d5001606cc19b8183208e1edc0ce81a708b602b40ab8492843b0c141c041a7867e18a431883370306411c5598187067a067400b8627034e055c8868579079d081e2fc858b062506fe1698758834f188436a881f0bda02b40d381bf1f4e02ec0648d22837f04dc0988d68834f3b247698e6d1d3a3ad41fd85bd057e3e8205ec0bb0192341a056c6210a261b542538ac30d560c4c544409181223c0204ad079067206fa019d20101f5004e5c18733170a03ea005c105092e002c249848702aa054400b849902ae10542e48173078a004c2a8855507ca1ff41d385f10eb6089c234824705fa0cc419d803b208610b438883c90776180428883a500d207ec09680af0179004e00b849309320f14005848702ae05cc00983db0aae3e1c320854b05fa0cc419d8607007618041d288e9025a11440c680bc8027005c24c83e50466101c202855302aa054424c8157082a1724198833b20861be42db8aab046e18041138073079a19ec10e400b80160f8424b4001806200cc0008d471a9609d4656400b892e0f54249815502a2005c24c8157082a05cc005801321b20b9c1a08311031e064c19680ad09e6154415483ad06aa17c402e82270c660f343918094815b1a540d5811503ee21d436d816b0f723582009c49307aa)) (q (ReplayFast.packedGroup 6 0x9c0038011208205840ae81cb22d208ec00d8287080626cc10b81d9083e070419a85f7044d076622b803c8387135c40140eb886620da06cc1c3004e0364373834081b3009c0e180e1032e1ac407580d90c810726039837903e9070e01391250b8d06ee06f8bc301fd06e6030805f06a906be02e8100827b20dc22e8433151904b68968a6282430114020865f19d2128c67540f38a5614c456a40d3841609dc05ed00505b901d61ed8496806704cc0d74027861e001a00ec57f01da4a92003c027000e02f40008ae91e8200740ac849e804f449400380f3004e0c2c11480010bf6017495190cb00f6172c2ce849f02b20cdc06991dd09c60772013c001004e120c24f4027800e172c079822901a602f403d8001003e009c21a91dd095e42e407684e2804f001c2e580f30452034c00084a122d204742ce8339017a01ec17b8335004e49ac0738f77088e04847fa844d027203ac2c38067106a4514265803315ca0e0c03a84a3145d01d6096869500e900ce0be813d043a0fca013c335000e172c079822901a600042509169023a167419c80bd006645b403381070356009c21d84490b7206e434a81c3034201d671481c8804f0cd4079803322da019c08381ab000e172c0009169023a167419c889705ee08a40698695094202f4013849f0a96154447486c9037607840ec80750922126c1cb816b1abe35e401a8fa683c3001c2e5859d000208a425080f301a60bdc0198027093e06ec8b4811d0aa20cd48b68067020e06ac19c81c30342076634a8e27039335046f58cdb1bfa00c40f040278aae1624013861924f500ce19a800705ee172c079822901a600042509169023a167419c80bd23aa122c2f8803307c6152c0dd843b039206e60048001123a241c0dc88f112aa07941828e70839318a444b8695020a06ac0e181a122a238dc7d380311a81070e0be80630d7a132452086a5060a10a20ddc69706a1034e56480d2837324740be82d3120d06be09481371b2506760ce85ab0b62258a0cec9230b4a24920b1c77f121d04e6044848b02bd03fe8fb8bb281e7001c05e882481d715442c440d98aa6162205ec30b000d003670182c31bc9001e0008007017a051c05e800705a20cd419d800100f6008c0fd8483091617240068835069e01448b49231035e07243c58ef315ca1072006c0010d06039c011846d035e411c3c5800d1de606e418980a7116e188c47b40c395c6034a05ec007000203fc82080d881470854831405393721afa01dc305060623ea003c00100761a0c00d800701a21afc02992a3004607ec24484830916072c7ea90cb0b920cf491d91692462028c07d854b0406087c0f984810aa6259c0538ef91df60fac68540a383f6122c2e4800700760004341801b2196041419e923b246245a42fd812301a2014c03d848303963f5411f8337014620d405e896709020d9c7ab8f96817b000406886bf001a173435d80bd04b23e9c77d83951dfd028e003800103f6432c01d807b01a2014c35f8683020a0cf424585c9003648ec918833722d2120c0fe85550942098c2dc81f70272028c1b9403b83f6120c2458001000e432c08285c90dbe48c430f803b07ce0cf4320868d048e090c0dd802701da49ec8e781dd066e11d42dd8539090209cc1898377105a10dc3ba81d9063a3f9201dc00703f6122c2e4800121961b7c9188483033a04141fa803b066e14e410380a3860a0dda01dc33d000f07ec241848b0002128408285c9014626842e3892b0662082c8168163016600ec05b85550aa620ac28a80f3087a436421d8439226e06ac275823703ee234c18983770386001c27d82d3063e25f201dc5c705fa058c01d800101662684495820b0942030c51480eb24d6112c09680f3072a128c2ff849d1f4d058e2a687db203503ae0d585c7134224ac10580c304f2190c0b18a2900020f9c81682fd016600ec10988d301d63e9c1fe847d0f35084e00082130aae480411b42138c12089a051c1fb0906122c00084a1020a17248b4807b0d06039c0d580a30aaa154c06987510fae084c198823d05b6441c8aa80cd17da20641c386cb000d084e06985530aaa1a0c073801b0b920d041098263047201f41c290d92475098e3e684d10541028e000868301ce009c8b480a30662411c08682278c46070a051c00106821a0c07680a304c6089a051cf570145098e2e483e3069e014453740338aa200ca003c2791f4e190c0b180470082001c1ff863f196903ae0218041000e32a465f80eb1985033e1cb83951061028606780a104c6381212cc20b040a394a11dc0e10d05089e197878d044a41ea10fc37f09421154109c32f0aea4982101cf9106fd051e068814683f700040b041c3890220b20dfc82d156e0c8418d8910836f06e417641718b4a46ec2e141539aee05a470e413d92f226f44e0848f137504e62408eb31d06397478a8dc11a1e3c3c05d84e6825f16ac1c04119832e0bea00bc017122636dc1618e78822b35ac64681691c1502b62a38258814f22644c2409582d2328a034c4671f4d005e48982c1057e366a005cfe91de5002624880950ef100060058017001202740008069067a434a034c00b0002005c0048499020a103a000c00b002e002404e852d09321a14294927f01a64a8c03382d1020e01a4198823d208e055c24c8173015a194c000811515be) (ReplayFast.packedGroup 6 0x42e0858d42820f220453b889481ff227c18b888c81bf0d746e98e3a81b3270c20140cd82d638d2055c92f062e248a047c153192d01fe3f188a080ef151c0f5403784fa00da007c127001d01660b9831e80af16940974051826e19ca020c30b104900e6141856a806f0c84354400f82ee003a005c059006e002c0a4847905520ea43d44037807230cc0058051006a00dc0208c4100ae00e46208051069e0fa41e28c33001614b425a84b7171a1084098820318460444959825e808301441a7803900fd00de01c8c330016014401a80371882010402bcab317860a3c0668b9d00860d740474041807231040288c330722002c01a8b8d084204c407f807716be0f1c61580d5067e2fb402b921301821fe445f911d248e10ac0138199027647b201bc0391866002c02887c100822d7c0558b8d02862f0c01b8273032e036423240ab807201045af8051015603661e38555185502ae01c8c3300a210840208b5f0f82002c2ba8581155e228c232816f1816009c09d84528083014401c8c330722002c01a927f137e2dd412f8b8d17da01040988fa70416023e19f8bfc80ef4a8c005c00b00b301740308479020d002e01c8bb3011e0164028834f08ae26e486c842b00ee037c03983a9136e12d4259803921b21f44620800b1856014406c80ab04e20d4c1fb88b081bf014401c87d118820e4c01a84b50972048c0a2814b027e2e345fe8b9d01b6083c13282c307bd036605580510966046445540ab9372036203bc03900b243643e88c411766023c028834f096a12dc03b83c5136e2b8c202812302960dfc5fe8c23041e12fa03bc059015600e486c87d1188226e403b80d9a4f20362055c03900b243643e88c41096a12cc028839313720d3c2ba85810af615b45868b090e8213e4453828f0ff200e45d9808f117e037c06c4077896612d445d405980a20d3c01c805907d20f1425a84b300ee002c9028bb31866023c09a80ab1846044421091eb1719044601c8051097e08345f6405980ee0164088411986a6236202cc039096a12cc03b800b240a30cc05580510aea160402c845d084210cc1a98b8d24de2c6a02cc051007212d42598077001648145d98c330156308c1a18047026a023c1c9803517da083402c867f0cd60d6408c842b223a13d41ba411980ee00e425a84b30016481461980ab15e61ef423181bb117d044601c84b50966002c9028bb3186602ac6118047026a023c0288393006a15d42c080ff08ca1084219845517da2e34104820d1eee2f2414780dfa45607ea03bc0770072310203bc03900a20d3c03b807f8aaa26da03bc5550072481453c84b5096612dc5d98c331856023c09a80df255e0e847f0842b00fe2f740f9807681bf00e4028817d00c60f1c5af85750b02044457880df08a9044601c8051078e2d7c06f87bc820f0a640dc804f009a012c01c84b518822f7461187bd038503fe25984b51561036601c916d01fd00e601c805d00c211e401c811101b2041a088c1b9009e012c2ba8581096612d42cc867723da201c400880309ea311206cc03900ba016c02f80610a5e160c013848302320362083c2990372013c02584b3096a1cac39d87310e6a13d408840d98906005201cc0d90072050408382132091041e0c887a88073047c29782430322036401c82ab03ea01b4083403981b2149c0c891250aae062c19d8195023e070401c8051006a31145e68c01186e08042de82088323064408fd1eb01b3047c29780d9048506462aa81fc81b3149c1ea855701b2047c2978583067e0acc900823e823f0cf406cc52f023e090c06c852707aa155a08fc52701b24494297811f066207d41088269040e0644109c6f90925081e06c8527224a155c1ea8790823f149c06c855707aa081a06cc55503fa155489285750b0212cc25a80d9043214441d683a12446113c23f811e81b31f342aa81fd047a0cec19880d8832308d460b40d9832215548928051006a037c0d5826b01b21ab45f742078a5e0902102c86b10e221a4032887684030144259804116e62dac4138b6483fb1ff424b41fb80a200d45d9895717f907d6028834f0aea16042bd84b30ada0c3c45341f3840207fc5f141e180c2016c20441c1811e2ea40608b4e832306443df8205178106560ca879d176106be10c82b0832f15d42c083b482330464812411f8b0215d406f8453244647b48b4811f15a503f621080fc832b04dc09a8baa83231efc5f1411f8ee22dda06cc04500862e52037c005032200140138007002201bc2e58d63023e1892037c027000a01bc061c0e70d0501be8208d630b8d002e0be8063054d002600d81ae800b001c0058ac701b2002c2e59283000e0a0c03d80270022030c07087c709ba04e424482ad0b4612842158437088a1fd41b08e150dce3e04037806d00ba08a471581db0e7e0c44288834d0c5207f434a819722a212f413c8643001206540d08b0b000a38b421f8e06832f05f403186bd16022bfc28f85da832b4544004808d034236546f58e2d0c7610ba061c027000e1894141837c801703640f09125032a065c013800700220d048bc86e705ca002c0f980c303b212648b781c124f62e3c5da816b181907060138273001607cc0ec8007087616e48a88ae5011a07041c182510bee0c4c1818433130d07ce02685f709020c4c3b4875d00ca1d820f0c0d900f6)))) (q (q (ReplayFast.packedGroup 6 0x2b8a0cfc005136505f6002821282d300142744039800a00e20afc005078104e60028744822300140cf409d800a1d0a04ac0050e2901ce00286d280c30014939405d800a1c2202dc0050e0d013e00284ce809b00141ad404b800a0cca024c0050d4100fe0028fe6805b0014370401f800a00b200dc00500e5006610f81b915bd003600c88a9001900662b38d90802f215c764401584e63ba2004cf1109463c32002c005067a001419f8005066e002400f805d00b600140da800102e60134024804b037e005418190a90f961d843c7832110c5005602e805b009606d40b98049002d002602e805b1a76001600f80190036001400a815e800b00fc0308005003e002417682ff0cee04e404a403f803e001400482df245a01842e4803f009e012404e81110d0e11642a982148223007c0028009007e013c02483d509fa35f40b588b7035a05f204ec01f0e8e1f543b2815704ae1eca030c005007e007c024804b14fa01841ea8009021602743ee87d50342428c12987d8813b007c00d801902e60574027804900960a1427e827502ea05ac08840618012007c00d801902e60574024804b103a042c119816905ea46da02fc5bb03e500fe04e825d204a00fc24181e0807f208c00f805d00be016c030825d0eaa068404e87d30fce102401f425d800a410c188825d02ae1f2c00f8173013a1f4c29d883d0b16413416d425d803e0056000805b00ba017c0308015158e016c02e805f00c2097400a409d80ba016c02f8061063e027400a800504bb0cac8214005803e012c002409d877a0c7c3f3825d003e012c002809d1012007c0ab87cb0606410c18887ff1ef21eba12ec823003e120c00487ff05f6202433b825d08ba0f5404ace3b012a361218fc7e7003e208c02e805b00360064024805f00c205748128755077a06841038773013e33742418cda85ff11fc53442ed803e0174027804b00c2001417642fb80ba013c025806109320bb623c845085cf169443042df844a153481a42db80ba016c02f80610eaa0cb43b942758092012c40d85f309f906fe026804903d901660df805884bb208c215805d009e01240308471159e1ffa129c05d00c211e413a41ad809e012c02e806108f2114402481ad027304e43fd84630fd104e6219845d100d00fe1fb8e34803f007c01f87350e7a1c840ab86a30e59007e39e801f00ba016c00d80190092012c38781b502ba1cec08e81d1064a206c198833505ee1c7c28782d30e320024159401f803e1c3c39e803f0e6a3fac393873b0b161bf435c86ff0d8616b438f813909321cb4852872882731cec397805d009e012c030872b08ee118c1b784010b860b0c6e3403f8e7a152c390873b007e162c395851b02ae1cb200fc73d009e0134397801f0e6a13bc2a584f30e7600fc2c5871f0e5644548a38426803f1cf47f586ff0cba18f429f817300360064024815d204a04e43588483003e0fd4393820703a2027c192825307e2148c2aa821904ba0be426b8d1285af16d42a140ed81da28c40ae42c98c9217420bbc01106b605da13bc4330755094e2a2809f04ed021629d854520a21bc437486f30d0219747a185e31ed240bc7e790b70bae0214129855f0a49054e04f854921be054c12e42c58592282c50f887700020b1437d8fc322062802164ca1f10ee0004486817d03420b2435584a907ea1ba45009073215a46844f88a170a323d5c1018a1b13b227e489e896c859321dc50f80011e860b16239890c857f389468b81751b890aee52f805883c3078400f40e981d2110c86742ad890a057a09bc395026e17ba155c00103a104d609a89ee854f0a3c00042a1848e4a6c86987da8533039c0c090c4852307ac8b742858bea3322139c4a31dd903a6074900680c705f40318272825b04b433a426da0c20ca413684ac84eb012c8194273960a09d449f8273150222e4333800084ef0fbc32e868884eb09d44d1832509922be40be427584ea27fc58288b9000224fc13b8aaf06f61ba47a18acd1ef6290213bc27704e62a0413dc22f043909de45c827513fe132457d90750dd23f5c3fb427584e6439c540427385d209ca05cc0b9018e0fba138c31d06020d5c17586e90df63d620e8c8670c6e216453b8864836f0a140e84017809a06dc00b875c836f06dc19f82e684d708ac57042698b16474212fc65104bd09960a088670f5622820a0c14110f60c6c42c405985fe1db402c8930815702ac18e8e17125d06fe52f81be84c707ec81e904683a30744158425b84b6272a12fc5ab0591050e0a1889084b726a444d899084b328f457581e51339007619285de8017002c00e40f3801603ca002c00b0009090600583d080df002c0374237801609ea113c00b0d15087e00586ce843b002c1dc421980162aaa07dc00b01f5085e0059000842b002c16d421380161f7a106c00b254901f6005807c8413002c12d420780161e22101c00b24c10806005837083fb002c2f841fb801648c20fac00b1f3107ce00582ac83d7002c93d40e9801603a20e1c00b0955070600591048377002c8cb41b9801645da0ccc00b0889065e0058436832b002c7c74191801614d20bbc00b0b0d041e4608107117d054e0ff8af4828b20bc465414390fa29dc4554141862e1e1209dc5a50b622232097c3350565049e1848624823f05e46d64119a3ba13c2088c2f51a19) (q (ReplayFast.packedGroup 6 0x3fc05c830f0486082406e831710fe2b443c140ff80c6037418b82250b2e146c07f887f0f060b640c4c21d0285037603188a1113e037444e853704b9037644a8189112610cc2d2858b0c9a22dc52886fd04ce1ae47fe918b0b1e185c06e8295043d097644a91a10dd23d0c3f2425585d61bec1808f531fde3d62107c6c711c103a600880e8835323140d48947041e2a343688b22841f083c4d682550df609ec12e420f928e083c3748f43221e2c8a107c25f041e2a3212fc25f21ca0b1213dd0e7058a0c14462425d8bc2442c57b4255928e095459141a99646097454683030352293212ec00104ba1bec2f0825fa15a0d8c58d425d964619b487389ac84ab4454526420f8db22bda0ddc303006d033e067820f03763cca120c2f321e61f2412b421598d205ec628414b875a052c00d40f5874203d2108c2150b8d083e1cb8399071907e65728483012107c6341823281bf037c2874167866a059a0bac6fd02ea097a0f5d0ad129507861b1895e839f00948654097812e363c667817b1c0507061828036837317442e9855b0aba14641cd82f0823f348c2518d26817705540bb40b584aa0aea04bc85b02ea047a03cca3b00f2337405d8dfe80f3078431681b903c201e405a8bb9012e06e45dc8533038106e60f0854d0c59025e0dc8096837f0e841d3809d069a076200bc0171bfd06460f582ad03e505b66ff816d190101c63cc91a50642288a012c187037e0cdc19e81b10366009479585f713ee074c0c84025836606c40c0833d066e0cfc0df800103a208fc0b9802500e2099412a9255023101c67428ef51dc2370c4318eb500e202bc45e8d76804b0ce40128ef51dc20a4c72f402584ca04648ee814f004a07e40f8867b0b722a720dfc187067e0cf40c081b1246e0acc2bc8326832308440df40c794ce29942d2858b018e427452940c794ce031c0c88157144d06464448303018e00041878a65050a25ec101832d20cd031e48f80c7144e299c3688888818f247c0638a5314ce1794887897b0a9a0972063c91f0322299c52d80c71496105444481a1060a275c0f990e71472168c0e7897a8323247c52d8a4322161bc437486f30cba3d0c2f18a67221e06444bd827b1459064685b8a38818f296c53388890b5e1e843d18a650b16118c1409099094a428435c85630c2e031c2df85c3123e0e5c1078001051e496a0c5c4c30e9502762a8819080e701cc19f92370c4901ce039818b0b9600f41558341013a125417c8240813b0aac1a0818b00e600f42a9809c8557062c039803d05ca0b8c0d6849680fb0b94171801a80e70a0c1148e2b00fa062c2e590e706563fd42a98555066a08641588339228a182c228807323a9095612a8cef049633ea03ec2e505060ac42a985cb00fa01020c5c28303160acc0a586ae835f086c0d7407f8f5a01fa153cedb02da322a14fc1f3039605da144c595214616bc82282670df620342f0816b22150a0637786fd1e95099e34786911e861bbc7a5423f800202e2096c12d054e110207bc0f7053d00b6412802d00da17ec19581572172124c133402d904a08a411f92a300f60cdc8ee90a92172387c2b8828b005a3edc00f835f0aa24ab2133c28305120a2c11482f725464acc11f85fb02fa0ebc3048481055502fe05080bf0a0605b42468c7d18ca31344da8c76844747740114009801238720a1c1431159087e86e8306840f038411d868c840b23848908f7f0dd23f5c11141a9862e0a042d8840a817302e4439886f10f20b141338870817321bc43c81a900c60b14326820502ae21ac05c8870840b018c43c82c50c9a1bec2f086fd0d721bfc31e858b0b4a0ef42a287130e2e00dc102820703a20c9443891a123720e8c28c861707f2054a0d4c2c510f221bc2a285a50b16427c828886c8173019437d85e12342145c2ca86fd0d721bfc32e85450e261c5c2d28433154a0e8c7d6821f0c2e02e41fc81a885773a1475a824d1a2109be13782ec842f1ac410b429b8b220a6a098c173057503f609880fc83770e2c0dd42f5831a2a8a176c62d077d004e00988da837b0c2c0de42df8606095a16dc53d1de900ee01d8036850b169418d84e1225109de2b9857d08a509d640d9169192d09ce19f82b284db1d7c43f426b8c72231a08cc14f023100e60ad803884bb0c2c1364257931626444c785a504ba1bf437d86b90bc2261c4c788d71f5a442c4c684f321e6095a12ec98f0c9a261212bc96703a1094e0498048843f1a7c2e1859110e104ae0318277025508560f58682802b0054704421382b6106c02541e1952a37fc0608c7283770e541cc8f26806f210c42a80370dd23d0c2d885d70a8a2122076c32921ce0ebc8b482a0806f0784424885310aa29a407690ad109e1c2c386858b0b4a193437e86510d72448401b8ecf10960e8c552869f07f2185c280403785fa215411b822d03a2210418088450b9608a402081bb1086152c01b885081db127c07681e1908e435442940ed81da448442940ed83c2084c42888551fd61bf43288215108203b42a681d1108600dc429421585fa078410a852b236108561de819509c9084e2a585071096442c07690f310810786856884e81db0c040fa8844800b00140764177800a05da0ecc00504d504660028118839300140ec41bf800a07220dac0050e99059e0028166807b001401e41ad800a) (ReplayFast.packedGroup 6 0xa3441c810b006205ac19a8a7d107e143c09f81ab07aa082c2d486951c6a1b541fc8fa680bf003c0208233001e00ec103405d8f9e0772022c1610d6215bc2bb84850421003e082803b008a02cc01d8331001e008c358901b0a9a17dc131855706ca0ae47ab836c808b017c02080070662003c01d803700ba0684022405f8082001c198803b039600dc07382f5042e07647fc855322fe04c4004804480bb2b14047400f807608f48b480c30476022c01b833b0662025c094803704ea042c4058297158a05e40078cc8808b00ec02080450b2e017413f841d1521017601b8a9b227644545124045806e279c3688a14808300ec01b80dd017209fc02285970602010413882048083232c02088cc808b037405c803b006e011418c81d0808b02e401d803701ba09c447085970b92037413f803700fe223c17585ab05a6193c36e82c70b8207ec0ef84f3078607cc072877680830c74173403b800200ec11f82fd0082074419680dd015217dc53981df21c61bbc374864b0ca23d0c022888f0c9a2232022c59704fe05fc47080650b560b4c165812d0539010606e824904ca3d443328703041e4a7c473403b8076000411f830101b900ee01d800111cd00ee11f803b0002037413f875f00ee09540e883111d5a0004054817302360d0470780c5022636f48c8818d03d900ee00080dd047e04ac24c803b04da22d201dc0dd007623341db90c921c500ee542875f110900de01d89250082243c022805d0b2e00ec01b83050b3a24c416489f711ed0176020803b124a071c487827d006e03dc4a24045808200ec487892505fa00dc87286ef0c9601140e3829b12c50116020803b121e2494185893105fa165c16488f70a9a00ec492830b12620bf4020890f0b2e0b2447b82250b3600ec492830b12620bf4020890f0b2e0b2447b91692035010601d80411262258c0ce858b01261bbc35c804500760104498805d01261bbc35c8691033a017c4924093a15a078202fc12701e20a0c01d90e711ee258c0088945007629a421983d707da3eb44a4834f09e6107c26689610d6a257a02ec03b008224c4025c30902cd01161848073059e0cd42e082612119010601d82e9156d00ee534803b00820114025891700ba031c0dc88d680bb0ba42e489170b2a43cc1a484f3033a248c02c8b391f59012e10f8045808a2444020803b002229a41418309122e248c025841f12423fac28f8363018d012e4918309051e246404c80f9018d011601d804b0126439c02288ed1f9a1bec2f090ad06c62502022c045008200ec17e805f0a961284055815900ba121c0ca405d80ba072419b82228157056c2e480110aee02aa02fc15b0b9200442dd805f0157106c0b48191211a0cdc0e4409980e6439c7ab805f03de084c0ea81c4808b010401d90e7050616c4008841f041215144cd86fb0bc242b48d0851906c629a42d8859505021ae433c804503162574479895b0d3e3eb48dc832103ca13ec0998a70812700ec2d880930f8608242a285d70df61784856919b1259024e7f586fb0bc242b4120892c809716c402586e91e86099a025d10b2242250a020c093008200ec12989291236439c4778fcd0df61784811804a8127024c10f891a81270624020c1bb05fa00ec02089291236253c873807311de3f3437d85e1012625347ab81ea8127439c4778fcd0506147c025c363129501060ce909d08f6082201dc03b0b2e012c2e886e91e86010410488b701563f3a025c1c100750106025803b0082246c10481c11509012e01d8a69006e43943748f430de21974025822f023a087404c82090a8a19348178932809700ec01b90e50dd23d0c1048fcf0c9a1502020c03b006e43943748f4304d500ee534829311c600ec0b1890511f23f3437d85e1006e42b448486ff0d8609ec48081030b3a010447e81d3012608240fa82890a96240c485841505ae0dac1dd804a82c70a4c0b188e30a8e30c4480403b80760a12149c28501da00ea142c2c5116e082213dc5970b2a2402135c5b104cf4a3c104426189e618c212fc00904a2047c66e425d902e0982076c5cb01d900e6186803884370c2c016412d82e604b20a5c21b0295011e023881e826704cc2804253950a0822076c30b01d907367078d0d02f23bd209fc28d0a1e0a54085411b804a04aa041c1cd053d011e0238083027e046c03384ba827f039c0414047831a020a022c045008e1d5c2ea874e825305cc8208622817710542e4917f14aa04fc23c902b0175049609481251ad1059e0208667215201ec3e3816683e714cc177411183e6221c0884209926a094c174893b04121ba47a1825d1506148212ec9390866097447f898912290826104825284bb094c36e85e10413442c10481c111fd094e49389151276087e2118036841342b41b1893683731ba47a189150c9a248a0c4cfbd1f5606e2095c26b015302a447340ff9fda094c00f40a980c616bc06e80a903a20c6c2a385d90e02178c37d85e108560bac05c830f0256041c3b388d720e6072407f8245028503fe0638a7711b102a605485af01ba176c12a86fd0df602e432885e1061e03fc01b8431006e089406e854d048645a445781df059a223444290d5031103fe06e80a900c6095405c830f0b5e176c37f865d105229cc04c8ad10a8a40bc0a18203028902a611280dd06220c7401b854d0152))) (q (q (ReplayFast.packedGroup 6 0x190c30881211f4e00d400181e9021e07946ce40418012097c18980a704b60b7c45b403f87ea3e1c019815102aa00c4000804f00c6055c01283bd08b649e486c89b9015e00fc05d925e807f0fd47c385570a9607dc3188001051e0cd4198818f0356225c12183e10bda23a41fa8695008200fc7d38dff1ac205ac756403f80ae0e5c01f404191d201040238fa707f20e5c1c782591d11011e45285ef0cb60b846f8816b1aad010676d82e10cb2191405282791d4500ce01283f508fe115c00b83f5004a11fc02e823708ae02440ab8031000201442ab854b03de01040048335002a23a4019804701920a3c018830304ae1f0c13c86430cae3e340f28e90808f03241ca84a3008e390c1818fa70b7a1f12028c3f5004a11fc02e82370192115c0488157006200041de85c909e60274051804100120cd400a8033060604f4105828f00620c0c46182790c86195c7c682e10b5623241348b390a6e08b4550404180820c0c12b824b1d2100ce0198bc300a100961fa80250062055c2e48337067a0cfc91b8183105200ea012c337004a128419e9237000e072c007804b00a70cfc0cf404b804600dc018808700f6012c02d40258906001c0078025067a48dc14c914904e50096012805280b704c416d404b806e01ec040805b0095017e19d823280b7432c151404b82e600c400e8d63046500c6025805b0062017c09d90a5020d017e018805b0276017c05c90e703a2151c47a405f8062016c09d90f68063001c018805b01ba051424c800f01ba016c02e8fed02720184032807100e629dc02f888a80e7016c46e82bd11b101c6122849680cb0c440a0820320cd018620a85c90022152c2dc841f02be0a1c0aa81fb0e45017e06e805b14ee162c0078f8b057a050c12280c68063016c01b805f110a001c00787ad027622342ed86fb0bc243540a18031215a031a018c05d0b92076c016803080bf016c01b91150df6178402f800701b9017e02d82e914ee232c02f814320e6041a02fc05b04061b340e8405b800e239a025c007025500e617c80f28017003c005820d01c20aca018c05d0022076c0e184d301fd00b62bc8fff0dce0ada015c02b0ab1007602f881a800f00e400e800100ba03b4016882522d2167419c8105000e011c0008037009633746a180791bfe37b4018824d03fe079c71f864707aa38d402d906922fe382409b8e3a80b7017c40d8d97066a143c09f82c312c9012e01b81a100c5007602e802d045200e405c804b01da07442ce833900ba090c8b4805b046a00dc031806100ca00746688295020a32aa00ec1d1007202e40d1807105a61cdc10788e10e7222cc26d86ff027618f42ee86d702a607941fc88dd003a152c1d8819480e3068c0d2887f0e3a1c6c446888f09b6152409d910f0dfe1bf431e865d0d7201c42ee80ac80e31e7c099864308ce0fe42df83dd07e1019601c80b900c6012c01b805d045203b411a81d10b3a0ce4121916900b601841e58cf1199e340c671869d034a068c24f84a1049e136c032871b111a223c7d3846702e1019601c84db049e02e411481e500ca238445988dd010a152c0fa88aa80cb069413c8643034601942c9807111be22b42a581fc80e316ac0d28a9315da13cc09a84c503d1019639288b51f4e119c5494061813e21fc45a88b305a6443c0ba836880b7012c076859d067200e4168833500ba08a4121916901da074488691dd016a06f403d916d05160014892835f157205f2025c05d007208a4195821b0232053c88691dd0aca0d042b88243037a45b41af84cd0aa205f201cc04b02b200e42bb815b0cce00dc114830d1c56439c1418011051e172c1be83370c4a117c0db805b1ac60ce400f811100e6090c04e91690c52225c34a8061090601bc0cc819703a2018c06780a1011a45447d3809f0e49018601b882124a6037c2288035068e0afa02ec30f00b9017e2f48ac480bb0c2c007403f9192220c13486e3060614dc36187630f8500ee01481b30362003c18781d7056606d42c282870076434c3208049074200fc1a6403b801e0c3c157802903ae06d47f6810d004a115c0c082390c5a00ec00782b3050e16142bc817305fe004414792a305220ef40fe81bf0a9623a402085030606095c04d825d1d320b546d34041862610cc0388344807718b40b9818710c500a6007830f007600a40a382b3050e1a0a014c03b001e0c3c7ea8243045600a406a807d0396067a014c00f061e4a6c121824703b608ac01d90cb1faa3fb42ab833f066e0164288819f05b600a439184a08077003c1878206801f003c19b800f067a0104003800f00761ac402e805f0c3e4acc150405d801e00ec0e5802302c21ac43b780e70186076403081cf00b9017e02f80410daa017c020803b006e0194688809f00ed019602f8041001e0cfc559803b00ca36a4664825100ef411c4b34065806e05ec0928cbb19f6340c0b7829501b60b0469482151f1a17ec06887b70caa052468b860301fa349a02fc00f007600dc0f1805f1dea36f40bd8d0c80bf0a64007c041000e00ec03b854d0166017c0078041006e019441d86d50a0a259a03bc041000e017c007803b0d62010401b80650402081c82986210342387411991691589019601b81cd152e45a4070823280bb4a6c02e824680bf017c003804080bf003c01d8041006e017c11d80c322d2) (ReplayFast.packedGroup 5 0x2b7c015849480030384006927900de00140cd800124e202548a484511ffe0014037819b065a00040f7801111d200140b980bf112e0284037819b065a02dc0318001051e01241a38009004600fa008c1af0742038c30a8510801b0014037819b065a02dc0318001051e05cc93c80a1001a15543da8015017e082c13c86430cae0b74170834514ee03aa006c06f24f200f4050800503360cb405b806300020a3c0b9864100ea091c19c8897017e18a400481a9004611843b5905c80131d240344005800e00140048331066a007a004c007000a038454b8d63006e01bc00e400580de001c0028009001e1ac40068045066a011a006c331000b001401b8009003a45a402f4005800e058401b8009003a45a400781cb01020134008828f0356088415a8063034237fc105804f0492001403c80d3062a0c8c00691cd151e107c7c04005806e37fc00e9169093a09d402a8d910182010c002404f801200dc00e9169000e01640474009800e45fc17a90530112021c02780070d623fe4031821900b20022027c331000e039c0f84029801e075c298853303f608ac02e8029036a0cfc19b803b0566067c2c2839c807f095c4e5842312fd00e619a819e805f158408a4023817e18a40508023054e0da2011c0b7112e0b8432c92511d0e371475e885f1a2d007e007828f006e018c03781a1068200e435881cb004608ec0708a971ac6007c40e883f016e02240179253013a037c41040258c52045c0918001051e198c44b80b7066217144e481a71f4e09e4321865705c20b7427f84fb138e2542002c00520ba37c419d89c8800b496c82e8df505823632001c003007e0fd40128004808f00dc018808300f602045194005877a00dc00381cb001e12142e4821d0a9a3e1c0798231042e414c0028047003a45a41f2917301b1011e19a8331010500fe01f8003004a001c01b832f08de02cc00e403f8006009401f8007006e17241fa800f065e04c401b8063001226e407480b1003900fe00180070396121401283f5007e415417a806b13721a9a01fc485006e172408e821d1f0e003c0e580f3046205dc07a905308a200744dc814b0662067a001c3bd0b9207ec019815107ea000c2a881550062000401280470aa2018c0188001006a00fa023d0d91372052c02e822d036e1c8c904403f806200040ab83bd0b92025400b8041066249c401680e3044d00d60aa83bd031a02bc31689b907ca0254260400380c600cc01283f50aae3e1c2a5803f00060634137845080070fd400b80c90aae152c7c38031000210ac0ab828f02e6010419a8331031e23a400a80910142114416f86070c6a07bc13c80bd04f2)) (q (ReplayFast.packedGroup 4 0xc066400b801201bc004800f000a05cc0c78193065a0044006852b0a66002c0a88013000249e408086e701f60284036802d021207648ae8f9d00660f5434a8abe80270024002819300220034295800b010e14cc196818f001e0cd415782b3033e08e419c85791f3a075c06b86990006006c017814d0aaa0f6c22b901700260092005c011066a002a008c009000a064c0c7800f0afe1724008812e801b00240028193031e00340088233001200140c78193002211ac007807b007100460048811000100360048005065a064c0078063077a07f42a581ef001a49e410c8adf002e07e40018e8d05be093408f87a6801b0024002818f03260cb400781fd0a9607bc1de815502e6086419a8695033e06ac7ce8003157d002600886b102c20cf40068015246e00240258087043a0cba00ad2a3067a003c00881cb0d62002401080488023060c0c38011001e06140d89047246e075c0d68805067e00ea008c00f254601741238243253614c40148011054a002a008c151067a4a8c0078049001a125c7ce400d804e061c0e5800f001a008403d8048801b061c0e5800f02ba03840294009801e057407780e1067e020a000c06f000a066c19a806f001200040b68eac80130384037806302ca0224043800924f2124c01e4009a4f209dc228809d0432) (ReplayFast.packedGroup 3 0xc4003805d000600048b680671c2a002403784590006125a000c00900de08cc0058009000a18140c98000801700241a0800f0022038454540038012003c03788050006002c295820d01c2100c11c82328017000c235800b07660024007806f00c645e41a082e5100a0014006807b14ae18b4065854d153e0062006c00900160d04001800c802301bc119400d89261f82001c009001e002c037917906820b940d68005077a1b9c001821d001a18b401a85c7006600ba006c009000a01bc031800f033624f405d8041002d000e004800b0682003c03786e700c645e417281ad0c620aa456f81f90696))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25653 : (runProg 6 (evenMask 217) (s25653,get4 s25653 0) p25653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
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
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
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
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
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
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h56 h62 h64 h77 h78 h86 h91 h96 h103 h106 h120 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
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
  have u13 := (R u77 Z599 77)
  have u22 := (R u86 Z1076 86)
  have u88 := (R u120 (R u96 (R u86 Z1223 86) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u86 Z2783 86) 117) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have good : Claims4 f s25653 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4600,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z978 4),(R (R Z5379 u106 106) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2053 u56 56),(R Z6522 u47 47),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3412,Z7434,Z3412,Z3412⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R (R (R Z4803 u78 78) u91 91) u106 106),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨(R u57 Z1248 57),(R (R Z5544 u106 106) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2320 u13 13) u46 46) u61 61),(R (R Z6826 u47 47) u88 88),(R (R (R Z2320 u13 13) u46 46) u61 61),(R (R (R Z2320 u13 13) u46 46) u61 61)⟩,⟨Z3675,Z7599,Z3675,Z3675⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4942 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u62 Z1507 62),(R (R Z5769 u106 106) u112 112),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2681,(R Z6988 u46 46),Z2681,Z2681⟩,⟨Z3885,(R Z7760 u47 47),Z3885,Z3885⟩⟩,⟨⟨(R u77 Z732 77),(R (R Z5221 u91 91) u127 127),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1815,Z6134,Z1815,Z1815⟩,⟨(R u121 Z2942 121),(R Z7160 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4293⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4671 u112 112) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1038 53),(R (R Z5420 u91 91) u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2151,Z6634,Z2151,Z2151⟩,⟨Z3469,Z7462,Z3469,Z3469⟩⟩,⟨⟨Z302,(R (R Z4825 u78 78) u127 127),Z302,Z302⟩,⟨Z1316,(R Z5576 u127 127),Z1316,Z1316⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),(R Z6874 u46 46),(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,⟨Z3735,(R Z7643 u88 88),Z3735,Z3735⟩⟩,⟨⟨(R Z545 u91 91),(R Z4961 u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1571,(R Z5810 u127 127),Z1571,Z1571⟩,⟨(R u53 Z2732 53),(R Z7023 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨(R Z3996 u78 78),Z7810,(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩,⟨⟨Z762,(R Z5269 u106 106),Z762,Z762⟩,⟨(R u68 Z1854 68),(R Z6222 u47 47),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7223 u46 46),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,(R Z4345 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4735 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R Z5466 u91 91) u106 106) u112 112),(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨Z2224,(R Z6694 u46 46),Z2224,Z2224⟩,⟨Z3546,(R Z7484 u46 46),Z3546,Z3546⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4867 u78 78) u106 106) u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1347,(R Z5687 u112 112),Z1347,Z1347⟩,⟨Z2582,Z6904,Z2582,Z2582⟩,⟨Z3787,(R Z7667 u88 88),Z3787,Z3787⟩⟩,⟨⟨(R u68 Z583 68),(R Z5015 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 (R Z1653 u88 88) 96),(R Z5854 u124 124),(R u96 (R Z1653 u88 88) 96),(R u96 (R Z1653 u88 88) 96)⟩,⟨(R u53 Z2818 53),(R Z7078 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4061 u91 91)⟩,⟨⟨(R u65 Z851 65),(R (R Z5297 u112 112) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1914 117),Z6358,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z3074 u64 64),(R Z7261 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩,Z4401⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4777 u78 78) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1167,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1167,Z1167⟩,⟨Z2247,(R Z6745 u47 47),Z2247,Z2247⟩,⟨Z3593,Z7552,Z3593,Z3593⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R (R Z4902 u78 78) u124 124) u127 127),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R Z1420 u32 32),(R (R Z5732 u103 103) u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2647,(R Z6956 u47 47),Z2647,Z2647⟩,⟨Z3861,(R Z7702 u47 47),Z3861,Z3861⟩⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R Z5050 u127 127),(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨Z1750,(R Z6018 u47 47),Z1750,Z1750⟩,⟨(R u57 Z2921 57),(R (R Z7115 u47 47) u88 88),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4200⟩,⟨⟨Z924,(R Z5330 u106 106),Z924,Z924⟩,⟨Z1968,Z6442,Z1968,Z1968⟩,⟨Z3331,(R Z7408 u47 47),Z3331,Z3331⟩,(R Z4532 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4620 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R Z5390 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6553 u46 46),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z3418,(R Z7441 u47 47),Z3418,Z3418⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z4807 u78 78) u91 91),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨(R u121 Z1279 121),(R (R Z5550 u106 106) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u77 Z2334 77),(R Z6835 u46 46),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3691,Z7610,Z3691,Z3691⟩⟩,⟨⟨Z493,Z4946,Z493,Z493⟩,⟨(R u96 Z1527 96),(R (R Z5776 u106 106) u124 124),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2696,Z6996,Z2696,Z2696⟩,⟨(R Z3971 u127 127),Z7782,(R Z3971 u127 127),(R Z3971 u127 127)⟩⟩,⟨⟨Z738,Z5226,Z738,Z738⟩,⟨(R u4 Z1825 4),Z6146,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2946,(R Z7168 u46 46),Z2946,Z2946⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4689 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5428 u91 91) u124 124),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z2162 u46 46),Z6654,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3489,Z7468,Z3489,Z3489⟩⟩,⟨⟨Z315,(R Z4844 u78 78),Z315,Z315⟩,⟨Z1330,(R Z5655 u103 103),Z1330,Z1330⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6884,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3756,(R Z7647 u88 88),Z3756,Z3756⟩⟩,⟨⟨(R u4 Z554 4),Z4971,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1581 96),(R (R Z5822 u112 112) u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u117 Z2744 117),(R (R Z7031 u46 46) u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨(R (R Z4012 u78 78) u106 106),(R Z7823 u46 46),(R (R Z4012 u78 78) u106 106),(R (R Z4012 u78 78) u106 106)⟩⟩,⟨⟨Z773,(R (R Z5276 u106 106) u127 127),Z773,Z773⟩,⟨(R u68 Z1862 68),(R Z6302 u88 88),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z3002 57),(R (R Z7235 u47 47) u88 88),(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R (R Z4365 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4740 u78 78) u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1129,(R (R Z5474 u91 91) u112 112),Z1129,Z1129⟩,⟨Z2232,Z6716,Z2232,Z2232⟩,⟨Z3564,(R Z7501 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4876 u78 78) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1364,(R Z5701 u127 127),Z1364,Z1364⟩,⟨Z2602,(R Z6914 u47 47),Z2602,Z2602⟩,⟨Z3800,(R (R Z7675 u47 47) u88 88),Z3800,Z3800⟩⟩,⟨⟨(R u68 Z590 68),(R Z5028 u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1692 65),Z5954,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2822 53),Z7085,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4084 u106 106)⟩,⟨⟨Z879,(R Z5306 u127 127),Z879,Z879⟩,⟨(R Z1945 u46 46),(R Z6386 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7274 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩,(R Z4418 u127 127)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4784 u78 78) u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1177 u88 88),(R (R Z5500 u91 91) u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2264,(R Z6761 u47 47),Z2264,Z2264⟩,⟨Z3609,(R Z7572 u88 88),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z427 65),Z4925,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R (R Z5742 u103 103) u127 127),Z1447,Z1447⟩,⟨Z2659,Z6965,Z2659,Z2659⟩,⟨Z3873,(R Z7720 u47 47),Z3873,Z3873⟩⟩,⟨⟨Z663,(R Z5198 u106 106),Z663,Z663⟩,⟨(R Z1763 u106 106),(R Z6054 u88 88),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 Z2930 121),(R Z7125 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4216 u106 106)⟩,⟨⟨Z940,(R Z5337 u124 124),Z940,Z940⟩,⟨(R Z1975 u118 118),(R Z6458 u88 88),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3352,Z7418,Z3352,Z3352⟩,(R Z4556 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4638 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z999 68),(R Z5398 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u57 Z2095 57),Z6578,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3425,Z7451,Z3425,Z3425⟩⟩,⟨⟨(R Z254 u22 22),(R Z4814 u78 78),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1294,(R Z5559 u112 112),Z1294,Z1294⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z6845 u47 47),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3710,(R Z7624 u47 47),Z3710,Z3710⟩⟩,⟨⟨Z517,(R Z4952 u91 91),Z517,Z517⟩,⟨Z1553,(R (R (R Z5787 u106 106) u124 124) u127 127),Z1553,Z1553⟩,⟨(R Z2716 u124 124),(R Z7006 u47 47),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨(R Z3984 u78 78),(R Z7788 u47 47),(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩,⟨⟨(R u77 Z744 77),(R Z5234 u127 127),(R u77 Z744 77),(R u77 Z744 77)⟩,⟨(R u4 Z1833 4),(R Z6158 u47 47),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2950 57),Z7193,(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4706 u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z5453 u91 91) u127 127),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2212 u47 47),(R Z6673 u46 46),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3498,Z7474,Z3498,Z3498⟩⟩,⟨⟨(R Z332 u103 103),(R (R Z4853 u78 78) u103 103),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1336,(R Z5666 u106 106),Z1336,Z1336⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6889 u88 88),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3761,(R Z7654 u88 88),Z3761,Z3761⟩⟩,⟨⟨(R u4 Z561 4),(R Z4978 u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5831 u127 127),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u117 Z2750 117),Z7042,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨(R Z4028 u78 78),(R Z7834 u47 47),(R Z4028 u78 78),(R Z4028 u78 78)⟩⟩,⟨⟨(R u96 Z790 96),(R Z5285 u112 112),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1871,Z6330,Z1871,Z1871⟩,⟨(R u57 Z3012 57),Z7243,(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4379 u103 103)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4746 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1137,(R (R Z5481 u91 91) u112 112),Z1137,Z1137⟩,⟨Z2237,(R Z6728 u47 47),Z2237,Z2237⟩,⟨Z3575,(R Z7510 u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4884 u78 78) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1396,(R (R (R Z5716 u103 103) u106 106) u127 127),Z1396,Z1396⟩,⟨(R Z2609 u118 118),Z6936,(R Z2609 u118 118),(R Z2609 u118 118)⟩,⟨Z3833,(R (R Z7683 u46 46) u88 88),Z3833,Z3833⟩⟩,⟨⟨(R u77 Z638 77),(R Z5035 u127 127),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨Z1726,Z5974,Z1726,Z1726⟩,⟨(R u128 (R u120 Z2890 120) 128),(R Z7095 u88 88),(R u128 (R u120 Z2890 120) 128),(R u128 (R u120 Z2890 120) 128)⟩,Z4104⟩,⟨⟨(R u86 Z895 86),(R (R Z5317 u91 91) u106 106),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1952,(R Z6402 u88 88),Z1952,Z1952⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z7283 u46 46),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩,(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4789 u78 78) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1181,(R Z5531 u127 127),Z1181,Z1181⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6789 u46 46),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3633,Z7578,Z3633,Z3633⟩⟩,⟨⟨Z440,(R Z4930 u112 112),Z440,Z440⟩,⟨(R (R Z1472 u13 13) u61 61),(R (R Z5754 u106 106) u112 112),(R (R Z1472 u13 13) u61 61),(R (R Z1472 u13 13) u61 61)⟩,⟨Z2665,(R Z6971 u88 88),Z2665,Z2665⟩,⟨Z3877,(R Z7728 u46 46),Z3877,Z3877⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R Z5208 u91 91),(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨Z1787,Z6078,Z1787,Z1787⟩,⟨(R u121 Z2934 121),Z7135,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4251 u127 127)⟩,⟨⟨(R Z964 u91 91),(R Z5360 u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z2002 u47 47),(R Z6486 u88 88),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z3359,(R Z7423 u88 88),Z3359,Z3359⟩,(R (R Z4564 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4662 u112 112) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R Z5407 u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 Z2125 121),Z6594,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3456,Z7456,Z3456,Z3456⟩⟩,⟨⟨Z281,(R Z4818 u78 78),Z281,Z281⟩,⟨Z1305,(R (R Z5569 u112 112) u124 124),Z1305,Z1305⟩,⟨Z2440,Z6858,Z2440,Z2440⟩,⟨Z3729,(R Z7638 u88 88),Z3729,Z3729⟩⟩,⟨⟨Z532,(R Z4957 u91 91),Z532,Z532⟩,⟨Z1567,(R (R Z5801 u112 112) u127 127),Z1567,Z1567⟩,⟨(R u53 Z2725 53),Z7017,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨(R Z3988 u78 78),Z7803,(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩,⟨⟨Z749,(R (R Z5261 u103 103) u112 112),Z749,Z749⟩,⟨(R u4 Z1838 4),Z6206,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2954 57),(R Z7212 u47 47),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R (R Z4330 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4726 u124 124) u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1108 86),(R (R Z5458 u91 91) u103 103),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2220,Z6682,Z2220,Z2220⟩,⟨Z3506,(R Z7479 u46 46),Z3506,Z3506⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4861 u78 78) u106 106) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1340,Z5672,Z1340,Z1340⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6897 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3778,(R Z7662 u88 88),Z3778,Z3778⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z5009 u103 103) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1644 96),(R (R Z5842 u112 112) u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u53 Z2759 53),Z7071,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨(R (R Z4039 u78 78) u124 124),(R Z7840 u47 47),(R (R Z4039 u78 78) u124 124),(R (R Z4039 u78 78) u124 124)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5291 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1888 53),(R Z6340 u47 47),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u121 Z3039 121),Z7252,(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R Z4394 u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4769 u78 78) u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1153,(R (R Z5487 u91 91) u127 127),Z1153,Z1153⟩,⟨Z2241,Z6737,Z2241,Z2241⟩,⟨Z3585,Z7520,Z3585,Z3585⟩⟩,⟨⟨Z387,(R (R Z4891 u78 78) u124 124),Z387,Z387⟩,⟨Z1409,(R (R Z5722 u103 103) u124 124),Z1409,Z1409⟩,⟨Z2634,Z6941,Z2634,Z2634⟩,⟨Z3854,(R Z7693 u46 46),Z3854,Z3854⟩⟩,⟨⟨(R u77 Z644 77),(R (R Z5041 u112 112) u127 127),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1736,Z6002,Z1736,Z1736⟩,⟨(R u57 Z2914 57),(R Z7108 u88 88),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4120 u127 127)⟩,⟨⟨(R u86 Z903 86),(R (R Z5324 u91 91) u124 124),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1959,Z6422,Z1959,Z1959⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7290 u47 47),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4520 u103 103)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4798 u78 78) u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R (R Z1208 u22 22) u32 32) u56 56),(R Z5537 u103 103),(R (R (R Z1208 u22 22) u32 32) u56 56),(R (R (R Z1208 u22 22) u32 32) u56 56)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z6819 u88 88),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3641,Z7588,Z3641,Z3641⟩⟩,⟨⟨Z461,(R Z4937 u91 91),Z461,Z461⟩,⟨(R u77 Z1487 77),(R (R Z5760 u106 106) u127 127),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2670,(R (R Z6978 u46 46) u88 88),Z2670,Z2670⟩,⟨Z3881,(R Z7750 u46 46),Z3881,Z3881⟩⟩,⟨⟨Z713,(R (R Z5215 u91 91) u112 112),Z713,Z713⟩,⟨Z1799,Z6114,Z1799,Z1799⟩,⟨(R u121 Z2938 121),(R Z7148 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4269 u103 103)⟩,⟨⟨(R Z969 u91 91),(R (R Z5370 u103 103) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2035,Z6510,Z2035,Z2035⟩,⟨Z3382,(R Z7428 u88 88),Z3382,Z3382⟩,(R (R Z4579 u106 106) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4604,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z980 4),Z5382,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2056 u56 56),Z6526,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3413,Z7435,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4804 u78 78) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1268 121),(R Z5545 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u77 Z2325 77),Z6829,(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨Z3680,(R Z7601 u46 46),Z3680,Z3680⟩⟩,⟨⟨(R Z490 u106 106),Z4943,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u62 Z1510 62),(R (R (R Z5771 u106 106) u112 112) u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2689 u56 56),(R Z6989 u47 47),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3886,(R (R Z7763 u46 46) u47 47),Z3886,Z3886⟩⟩,⟨⟨(R u77 Z733 77),Z5223,(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R Z1816 u103 103),Z6138,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u121 Z2943 121),(R Z7163 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4296⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4672 u112 112) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1041 53),(R (R Z5421 u91 91) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2157 u46 46),(R Z6638 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3470,Z7463,Z3470,Z3470⟩⟩,⟨⟨Z303,(R (R Z4839 u78 78) u106 106),Z303,Z303⟩,⟨Z1325,(R Z5578 u124 124),Z1325,Z1325⟩,⟨Z2472,(R Z6875 u47 47),Z2472,Z2472⟩,⟨Z3737,(R Z7644 u88 88),Z3737,Z3737⟩⟩,⟨⟨Z546,(R (R Z4963 u91 91) u124 124),Z546,Z546⟩,⟨Z1572,(R (R Z5815 u124 124) u127 127),Z1572,Z1572⟩,⟨(R u53 Z2735 53),(R Z7024 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨(R Z4004 u78 78),(R (R Z7812 u46 46) u47 47),(R Z4004 u78 78),(R Z4004 u78 78)⟩⟩,⟨⟨Z765,(R (R Z5270 u106 106) u112 112),Z765,Z765⟩,⟨(R u68 Z1857 68),(R Z6224 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2999,(R Z7224 u47 47),Z2999,Z2999⟩,(R Z4347 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4736 u78 78) u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z5467 u91 91) u106 106),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2225,(R Z6696 u46 46),Z2225,Z2225⟩,⟨Z3547,(R Z7486 u47 47),Z3547,Z3547⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4869 u78 78) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1349,(R (R Z5690 u112 112) u124 124),Z1349,Z1349⟩,⟨Z2585,Z6906,Z2585,Z2585⟩,⟨Z3789,(R (R Z7670 u47 47) u88 88),Z3789,Z3789⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z5018 u106 106) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u1 Z1663 1),(R Z5856 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2819 53),(R Z7079 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4063 u91 91)⟩,⟨⟨(R u65 Z854 65),Z5298,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1917 117),Z6362,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z3075 u64 64),(R Z7262 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩,Z4403⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4778 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1172,(R Z5494 u91 91),Z1172,Z1172⟩,⟨Z2248,Z6746,Z2248,Z2248⟩,⟨Z3595,(R Z7554 u47 47),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z421 65),Z4921,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1431 96),(R (R (R Z5735 u103 103) u112 112) u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2648,Z6960,Z2648,Z2648⟩,⟨Z3862,(R Z7714 u46 46),Z3862,Z3862⟩⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R (R Z5055 u124 124) u127 127),(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨(R Z1760 u106 106),Z6022,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 Z2922 57),Z7118,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4210 u103 103)⟩,⟨⟨Z926,Z5331,Z926,Z926⟩,⟨(R Z1971 u118 118),(R Z6450 u88 88),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3337,Z7412,Z3337,Z3337⟩,(R Z4533 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4625,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R Z5394 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u57 Z2086 57),(R Z6554 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3420,Z7447,Z3420,Z3420⟩⟩,⟨⟨Z228,(R (R Z4808 u78 78) u91 91),Z228,Z228⟩,⟨(R u121 Z1280 121),(R Z5552 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u77 Z2336 77),(R Z6836 u47 47),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3692,(R Z7619 u46 46),Z3692,Z3692⟩⟩,⟨⟨Z512,Z4947,Z512,Z512⟩,⟨(R u96 (R u86 Z1528 86) 96),(R (R Z5778 u106 106) u127 127),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R u120 Z2698 120),(R Z6997 u46 46),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨(R Z3973 u78 78),(R Z7783 u46 46),(R Z3973 u78 78),(R Z3973 u78 78)⟩⟩,⟨⟨Z740,(R Z5228 u112 112),Z740,Z740⟩,⟨(R u4 Z1827 4),Z6150,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u62 (R u57 Z2947 57) 62),Z7189,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4691 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5430 u91 91) u127 127),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2189,(R Z6658 u46 46),Z2189,Z2189⟩,⟨Z3491,Z7469,Z3491,Z3491⟩⟩,⟨⟨Z321,(R (R Z4846 u78 78) u124 124),Z321,Z321⟩,⟨Z1331,(R (R Z5662 u103 103) u127 127),Z1331,Z1331⟩,⟨(R (R Z2480 u46 46) u64 64),Z6886,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3758,(R (R Z7648 u46 46) u88 88),Z3758,Z3758⟩⟩,⟨⟨(R u4 Z555 4),(R Z4972 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1582 96),Z5823,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u117 Z2745 117),(R Z7032 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨(R Z4016 u78 78),(R Z7824 u47 47),(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩,⟨⟨(R Z779 u32 32),(R Z5278 u112 112),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u68 Z1863 68),Z6306,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z3003 57),Z7238,(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R (R Z4366 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4741 u78 78) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1134,(R Z5475 u91 91),Z1134,Z1134⟩,⟨Z2233,(R Z6719 u88 88),Z2233,Z2233⟩,⟨Z3566,(R Z7502 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4880 u78 78) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1365,(R (R Z5706 u124 124) u127 127),Z1365,Z1365⟩,⟨Z2606,Z6933,Z2606,Z2606⟩,⟨Z3801,(R (R Z7678 u46 46) u88 88),Z3801,Z3801⟩⟩,⟨⟨(R u68 Z592 68),Z5030,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1698 65),Z5958,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7086,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z4097⟩,⟨⟨(R Z885 u22 22),(R (R Z5311 u124 124) u127 127),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1948 u46 46),(R Z6388 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7275 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4785 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1178 u88 88),(R (R Z5502 u91 91) u127 127),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2266,(R Z6781 u88 88),Z2266,Z2266⟩,⟨Z3613,(R (R Z7574 u46 46) u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z428 65),(R Z4926 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1469 u61 61),(R (R Z5744 u103 103) u124 124),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2660,Z6966,Z2660,Z2660⟩,⟨Z3874,(R Z7723 u46 46),Z3874,Z3874⟩⟩,⟨⟨Z664,(R Z5201 u112 112),Z664,Z664⟩,⟨Z1765,Z6058,Z1765,Z1765⟩,⟨(R u121 Z2931 121),Z7131,(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4241 u124 124)⟩,⟨⟨Z941,(R Z5339 u127 127),Z941,Z941⟩,⟨Z1984,(R Z6470 u88 88),Z1984,Z1984⟩,⟨Z3353,(R Z7419 u46 46),Z3353,Z3353⟩,(R (R Z4561 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4650 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1004 68),(R (R Z5400 u112 112) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 Z2097 57),(R Z6585 u46 46),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3427,Z7453,Z3427,Z3427⟩⟩,⟨⟨(R u86 Z264 86),(R (R Z4815 u78 78) u103 103),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1299,(R Z5565 u127 127),Z1299,Z1299⟩,⟨(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),Z6846,(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126)⟩,⟨Z3719,(R Z7628 u46 46),Z3719,Z3719⟩⟩,⟨⟨Z518,(R Z4954 u91 91),Z518,Z518⟩,⟨Z1564,(R Z5789 u112 112),Z1564,Z1564⟩,⟨(R u53 Z2721 53),Z7007,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨(R Z3985 u78 78),(R (R Z7791 u46 46) u47 47),(R Z3985 u78 78),(R Z3985 u78 78)⟩⟩,⟨⟨(R u77 Z745 77),(R Z5257 u127 127),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u4 Z1834 4),Z6162,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u62 (R u57 Z2951 57) 62),Z7197,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩,(R (R Z4326 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4707 u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z5454 u91 91) u103 103) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2213,(R Z6674 u46 46),Z2213,Z2213⟩,⟨Z3501,(R Z7475 u46 46),Z3501,Z3501⟩⟩,⟨⟨(R Z333 u103 103),(R (R (R Z4856 u78 78) u103 103) u124 124),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1337,(R Z5667 u106 106),Z1337,Z1337⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6892,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3762,(R (R Z7656 u46 46) u88 88),Z3762,Z3762⟩⟩,⟨⟨(R u4 Z563 4),(R Z4999 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1638 96),(R (R Z5836 u124 124) u127 127),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u117 Z2751 117),(R Z7049 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨(R Z4029 u78 78),Z7835,(R Z4029 u78 78),(R Z4029 u78 78)⟩⟩,⟨⟨(R u96 Z792 96),Z5286,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u53 Z1874 53),(R Z6334 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z3013 57),(R Z7244 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4380 u103 103)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4748 u78 78) u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1143,(R Z5482 u91 91),Z1143,Z1143⟩,⟨Z2238,Z6733,Z2238,Z2238⟩,⟨Z3581,Z7512,Z3581,Z3581⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1398,(R (R Z5718 u103 103) u112 112),Z1398,Z1398⟩,⟨(R Z2611 u118 118),Z6937,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3835,(R (R Z7685 u47 47) u88 88),Z3835,Z3835⟩⟩,⟨⟨(R u77 Z639 77),(R Z5036 u112 112),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1729,(R Z5982 u88 88),Z1729,Z1729⟩,⟨(R u128 (R u120 Z2893 120) 128),Z7098,(R u128 (R u120 Z2893 120) 128),(R u128 (R u120 Z2893 120) 128)⟩,(R Z4112 u124 124)⟩,⟨⟨(R u86 Z897 86),(R Z5319 u91 91),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1954,Z6406,Z1954,Z1954⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7284 u47 47),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,(R Z4512 u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4791 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5532 u103 103) u106 106),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z6790 u47 47),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3635,Z7582,Z3635,Z3635⟩⟩,⟨⟨Z450,Z4931,Z450,Z450⟩,⟨(R (R Z1473 u13 13) u61 61),(R Z5755 u106 106),(R (R Z1473 u13 13) u61 61),(R (R Z1473 u13 13) u61 61)⟩,⟨Z2666,(R Z6972 u88 88),Z2666,Z2666⟩,⟨Z3878,(R Z7737 u46 46),Z3878,Z3878⟩⟩,⟨⟨Z705,(R Z5210 u91 91),Z705,Z705⟩,⟨Z1788,Z6082,Z1788,Z1788⟩,⟨(R u121 Z2935 121),Z7139,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4252 u127 127)⟩,⟨⟨Z966,(R Z5362 u127 127),Z966,Z966⟩,⟨(R Z2003 u47 47),Z6494,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z3373,(R Z7424 u88 88),Z3373,Z3373⟩,(R Z4566 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4663 u112 112) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),(R Z5409 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2126 121),(R Z6614 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3458,(R Z7457 u46 46),Z3458,Z3458⟩⟩,⟨⟨Z289,(R (R Z4819 u78 78) u112 112),Z289,Z289⟩,⟨Z1310,(R (R Z5571 u112 112) u127 127),Z1310,Z1310⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),Z6861,(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3730,(R (R Z7639 u46 46) u88 88),Z3730,Z3730⟩⟩,⟨⟨(R Z540 u91 91),(R Z4958 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1568,(R Z5804 u124 124),Z1568,Z1568⟩,⟨(R u53 Z2728 53),(R Z7018 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨(R (R Z3989 u78 78) u91 91),(R Z7804 u46 46),(R (R Z3989 u78 78) u91 91),(R (R Z3989 u78 78) u91 91)⟩⟩,⟨⟨Z756,(R Z5263 u103 103),Z756,Z756⟩,⟨(R u68 Z1848 68),Z6210,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2955 57),Z7217,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4727 u124 124) u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1110 86),(R (R Z5459 u91 91) u103 103),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2221,(R (R Z6689 u46 46) u47 47),Z2221,Z2221⟩,⟨Z3536,(R Z7480 u47 47),Z3536,Z3536⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4862 u78 78) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1342,(R Z5677 u124 124),Z1342,Z1342⟩,⟨Z2560,(R Z6898 u47 47),Z2560,Z2560⟩,⟨Z3780,(R (R Z7663 u46 46) u88 88),Z3780,Z3780⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z5011 u103 103) u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5844 u112 112) u124 124),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u62 (R u53 Z2761 53) 62),Z7073,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩,⟨(R (R Z4040 u78 78) u124 124),(R (R Z7843 u46 46) u47 47),(R (R Z4040 u78 78) u124 124),(R (R Z4040 u78 78) u124 124)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5292 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1903 117),Z6342,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R Z7253 u46 46),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩,(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4770 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1154,(R (R Z5488 u91 91) u112 112),Z1154,Z1154⟩,⟨Z2242,Z6740,Z2242,Z2242⟩,⟨Z3586,(R Z7527 u46 46),Z3586,Z3586⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4893 u78 78) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1410,(R (R Z5724 u103 103) u127 127),Z1410,Z1410⟩,⟨Z2635,(R Z6942 u46 46),Z2635,Z2635⟩,⟨Z3858,(R Z7694 u47 47),Z3858,Z3858⟩⟩,⟨⟨(R u77 Z645 77),Z5042,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1738,Z6006,Z1738,Z1738⟩,⟨(R u57 Z2917 57),(R Z7109 u88 88),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4192⟩,⟨⟨(R u86 Z908 86),(R (R Z5326 u91 91) u127 127),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1961,Z6426,Z1961,Z1961⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7399 u88 88),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,(R Z4523 u103 103)⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),(R (R Z4799 u78 78) u91 91),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1235,(R (R Z5539 u103 103) u124 124),Z1235,Z1235⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6823 u88 88),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3642,Z7592,Z3642,Z3642⟩⟩,⟨⟨Z462,Z4938,Z462,Z462⟩,⟨Z1495,(R (R Z5761 u106 106) u112 112),Z1495,Z1495⟩,⟨Z2674,(R (R Z6979 u47 47) u88 88),Z2674,Z2674⟩,⟨Z3882,(R Z7755 u46 46),Z3882,Z3882⟩⟩,⟨⟨Z722,(R Z5216 u91 91),Z722,Z722⟩,⟨Z1805,Z6118,Z1805,Z1805⟩,⟨(R u121 Z2939 121),(R Z7149 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4271 u103 103)⟩,⟨⟨Z970,(R (R Z5372 u103 103) u127 127),Z970,Z970⟩,⟨Z2039,Z6514,Z2039,Z2039⟩,⟨Z3384,(R Z7429 u88 88),Z3384,Z3384⟩,(R (R Z4580 u106 106) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4609 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u4 Z982 4),(R Z5387 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u120 Z2068 120),Z6534,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3415,Z7439,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4805 u78 78) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1270 121),(R Z5546 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u77 Z2328 77),Z6831,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3684,(R Z7602 u47 47),Z3684,Z3684⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4944,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u62 Z1519 62),(R (R (R Z5773 u106 106) u112 112) u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2692 u56 56),Z6992,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨(R Z3894 u78 78),(R Z7764 u46 46),(R Z3894 u78 78),(R Z3894 u78 78)⟩⟩,⟨⟨(R u77 Z734 77),(R Z5224 u103 103),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨Z1818,Z6140,Z1818,Z1818⟩,⟨(R u121 Z2944 121),(R Z7164 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4302 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4673,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5424 u91 91) u112 112),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R Z2158 u46 46),(R Z6642 u47 47),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3471,(R Z7465 u47 47),Z3471,Z3471⟩⟩,⟨⟨Z304,(R (R Z4842 u78 78) u112 112),Z304,Z304⟩,⟨Z1328,(R Z5580 u127 127),Z1328,Z1328⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z6878 u46 46) u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3738,(R Z7645 u88 88),Z3738,Z3738⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4965 u91 91) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1573,(R Z5817 u112 112),Z1573,Z1573⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7027 u46 46),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨(R (R Z4005 u78 78) u103 103),Z7818,(R (R Z4005 u78 78) u103 103),(R (R Z4005 u78 78) u103 103)⟩⟩,⟨⟨Z767,(R Z5271 u106 106),Z767,Z767⟩,⟨(R u68 Z1859 68),Z6226,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z3000 57),(R Z7228 u88 88),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R (R Z4358 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4737 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R u86 Z1127 86) u118 118),(R (R (R Z5470 u91 91) u106 106) u124 124),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨Z2226,(R Z6702 u47 47),Z2226,Z2226⟩,⟨Z3548,(R Z7489 u88 88),Z3548,Z3548⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4873 u78 78) u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1358,(R (R Z5692 u112 112) u127 127),Z1358,Z1358⟩,⟨Z2600,Z6907,Z2600,Z2600⟩,⟨Z3795,(R Z7673 u88 88),Z3795,Z3795⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5020 u106 106) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u1 Z1668 1),(R (R Z5861 u124 124) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u53 Z2820 53),Z7080,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4076⟩,⟨⟨Z859,(R Z5300 u124 124),Z859,Z859⟩,⟨Z1924,Z6366,Z1924,Z1924⟩,⟨(R Z3077 u64 64),(R Z7269 u47 47),(R Z3077 u64 64),(R Z3077 u64 64)⟩,(R Z4409 u124 124)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4781 u78 78) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1174,(R (R Z5496 u91 91) u124 124),Z1174,Z1174⟩,⟨Z2254,Z6759,Z2254,Z2254⟩,⟨Z3596,(R Z7567 u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z422 65),(R Z4922 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1432 96),(R (R (R Z5737 u103 103) u112 112) u127 127),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2649,Z6961,Z2649,Z2649⟩,⟨Z3866,Z7718,Z3866,Z3866⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R Z5193 u91 91),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨Z1761,Z6046,Z1761,Z1761⟩,⟨(R u57 Z2928 57),Z7123,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4212 u103 103)⟩,⟨⟨Z935,Z5332,Z935,Z935⟩,⟨(R Z1973 u118 118),(R Z6454 u88 88),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3341,Z7414,Z3341,Z3341⟩,(R (R Z4551 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4627,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R Z5396 u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2089 57),(R Z6556 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3422,(R Z7449 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R Z249 u22 22),(R (R (R Z4810 u78 78) u91 91) u124 124),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R Z1282 u91 91),(R Z5556 u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2342,Z6842,Z2342,Z2342⟩,⟨Z3696,(R Z7620 u47 47),Z3696,Z3696⟩⟩,⟨⟨Z514,(R Z4949 u124 124),Z514,Z514⟩,⟨(R u86 Z1531 86),(R (R Z5780 u106 106) u124 124),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u120 Z2699 120),(R Z6998 u47 47),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨(R Z3975 u78 78),(R Z7784 u47 47),(R Z3975 u78 78),(R Z3975 u78 78)⟩⟩,⟨⟨(R u77 Z742 77),Z5229,(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u4 Z1828 4),(R Z6154 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2948 57),(R Z7190 u88 88),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4697 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),(R Z5448 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2198,(R Z6662 u47 47),Z2198,Z2198⟩,⟨Z3493,(R Z7470 u46 46),Z3493,Z3493⟩⟩,⟨⟨(R Z329 u103 103),(R (R Z4848 u78 78) u127 127),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1334,(R Z5663 u106 106),Z1334,Z1334⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6887,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3759,(R (R Z7649 u47 47) u88 88),Z3759,Z3759⟩⟩,⟨⟨(R u4 Z557 4),Z4973,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1587 96),(R Z5825 u124 124),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u117 Z2747 117),(R Z7034 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨(R Z4020 u78 78),Z7825,(R Z4020 u78 78),(R Z4020 u78 78)⟩⟩,⟨⟨(R Z783 u32 32),(R Z5282 u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u68 Z1864 68),Z6314,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z3010 57),Z7239,(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R (R Z4367 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4744 u78 78) u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,(R (R Z5478 u91 91) u124 124),Z1135,Z1135⟩,⟨Z2234,Z6726,Z2234,Z2234⟩,⟨Z3570,(R Z7506 u88 88),Z3570,Z3570⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4882 u78 78) u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1367,(R (R (R Z5710 u103 103) u106 106) u112 112),Z1367,Z1367⟩,⟨(R Z2607 u118 118),(R Z6934 u88 88),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3823,(R (R Z7679 u47 47) u88 88),Z3823,Z3823⟩⟩,⟨⟨Z595,Z5031,Z595,Z595⟩,⟨Z1706,Z5962,Z1706,Z1706⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7087,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,Z4100⟩,⟨⟨(R Z887 u22 22),(R Z5313 u91 91),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1949 u46 46),(R Z6390 u47 47),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R Z7279 u46 46),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩,(R Z4471 u103 103)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4787 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1179 u88 88),(R (R (R Z5507 u91 91) u124 124) u127 127),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2267,Z6782,Z2267,Z2267⟩,⟨Z3620,(R (R Z7575 u47 47) u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4927 u106 106),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R (R Z1470 u13 13) u61 61),(R (R Z5746 u103 103) u127 127),(R (R Z1470 u13 13) u61 61),(R (R Z1470 u13 13) u61 61)⟩,⟨Z2661,(R Z6967 u46 46),Z2661,Z2661⟩,⟨Z3875,(R Z7724 u47 47),Z3875,Z3875⟩⟩,⟨⟨Z666,(R Z5205 u124 124),Z666,Z666⟩,⟨Z1770,Z6062,Z1770,Z1770⟩,⟨(R u121 Z2932 121),(R Z7133 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4242 u124 124)⟩,⟨⟨Z942,(R Z5352 u103 103),Z942,Z942⟩,⟨(R Z1999 u47 47),(R (R Z6478 u46 46) u88 88),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z3355,(R Z7420 u47 47),Z3355,Z3355⟩,(R (R Z4562 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4652 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),(R (R Z5402 u112 112) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 Z2121 121),(R Z6588 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3428,Z7454,Z3428,Z3428⟩⟩,⟨⟨(R u86 Z270 86),(R (R Z4816 u78 78) u106 106),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1300,(R Z5566 u112 112),Z1300,Z1300⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),(R Z6852 u46 46),(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3726,(R Z7633 u88 88),Z3726,Z3726⟩⟩,⟨⟨Z523,(R (R Z4955 u91 91) u103 103),Z523,Z523⟩,⟨Z1565,Z5791,Z1565,Z1565⟩,⟨(R u53 Z2722 53),Z7009,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨(R Z3986 u78 78),(R Z7792 u46 46),(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩,⟨⟨(R u77 Z746 77),(R (R Z5258 u103 103) u106 106),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨(R u4 Z1836 4),Z6182,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u62 (R u57 Z2952 57) 62),(R Z7198 u46 46),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩,(R (R Z4327 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4708 u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5455 u91 91) u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2214 u47 47),(R Z6676 u46 46),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3503,(R Z7476 u47 47),Z3503,Z3503⟩⟩,⟨⟨Z334,(R (R (R Z4858 u78 78) u103 103) u127 127),Z334,Z334⟩,⟨Z1338,(R (R Z5669 u106 106) u124 124),Z1338,Z1338⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6894,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3763,(R (R Z7657 u47 47) u88 88),Z3763,Z3763⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z5002 u103 103) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5838 u112 112),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R (R u117 Z2752 117) u118 118),(R Z7050 u47 47),(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩,⟨(R Z4032 u78 78),(R (R Z7837 u46 46) u47 47),(R Z4032 u78 78),(R Z4032 u78 78)⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z5287,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u53 Z1879 53),(R Z6336 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z3014 57),(R Z7245 u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4750 u78 78) u127 127),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1146,(R Z5483 u91 91),Z1146,Z1146⟩,⟨Z2239,Z6734,Z2239,Z2239⟩,⟨Z3582,Z7513,Z3582,Z3582⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4888 u78 78) u112 112) u127 127),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1403,(R Z5719 u103 103),Z1403,Z1403⟩,⟨Z2613,Z6939,Z2613,Z2613⟩,⟨Z3837,Z7688,Z3837,Z3837⟩⟩,⟨⟨(R u77 Z640 77),(R Z5037 u112 112),(R u77 Z640 77),(R u77 Z640 77)⟩,⟨Z1734,Z5986,Z1734,Z1734⟩,⟨(R u128 (R u120 Z2902 120) 128),(R Z7104 u47 47),(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩,(R Z4118 u127 127)⟩,⟨⟨Z899,(R (R Z5320 u91 91) u112 112),Z899,Z899⟩,⟨Z1955,Z6410,Z1955,Z1955⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7287 u46 46) u47 47),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩,(R (R Z4516 u103 103) u106 106)⟩⟩,⟨⟨⟨Z175,(R (R Z4792 u78 78) u112 112),Z175,Z175⟩,⟨(R (R (R Z1204 u22 22) u32 32) u56 56),(R Z5533 u103 103),(R (R (R Z1204 u22 22) u32 32) u56 56),(R (R (R Z1204 u22 22) u32 32) u56 56)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6791,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3637,(R Z7584 u46 46),Z3637,Z3637⟩⟩,⟨⟨Z453,(R Z4934 u124 124),Z453,Z453⟩,⟨(R u77 Z1476 77),(R Z5756 u106 106),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2668,(R Z6976 u88 88),Z2668,Z2668⟩,⟨Z3879,(R Z7738 u47 47),Z3879,Z3879⟩⟩,⟨⟨Z710,(R (R Z5211 u91 91) u103 103),Z710,Z710⟩,⟨Z1789,(R Z6086 u46 46),Z1789,Z1789⟩,⟨(R u121 Z2936 121),(R Z7141 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4266⟩,⟨⟨(R Z967 u91 91),(R Z5364 u103 103),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2030,Z6498,Z2030,Z2030⟩,⟨Z3375,(R Z7425 u88 88),Z3375,Z3375⟩,(R Z4570 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4664 u112 112) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1018 u88 88),(R Z5411 u127 127),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u121 Z2128 121),(R Z6618 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3460,(R Z7458 u47 47),Z3460,Z3460⟩⟩,⟨⟨Z290,(R Z4820 u78 78),Z290,Z290⟩,⟨Z1311,Z5572,Z1311,Z1311⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z6870 u46 46),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3732,(R (R Z7640 u47 47) u88 88),Z3732,Z3732⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4959 u91 91) u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1569,(R Z5806 u127 127),Z1569,Z1569⟩,⟨(R u53 Z2729 53),Z7020,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨(R (R Z3991 u78 78) u91 91),Z7806,(R (R Z3991 u78 78) u91 91),(R (R Z3991 u78 78) u91 91)⟩⟩,⟨⟨Z758,(R (R Z5265 u103 103) u124 124),Z758,Z758⟩,⟨(R u68 Z1851 68),(R Z6218 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2956 57),Z7219,(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R (R Z4342 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4728 u124 124) u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1119 86),(R (R (R Z5461 u91 91) u103 103) u124 124),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2222,(R (R Z6690 u46 46) u47 47),Z2222,Z2222⟩,⟨Z3540,Z7481,Z3540,Z3540⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4863 u78 78) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1344,(R Z5679 u127 127),Z1344,Z1344⟩,⟨Z2576,Z6902,Z2576,Z2576⟩,⟨Z3784,(R (R Z7664 u47 47) u88 88),Z3784,Z3784⟩⟩,⟨⟨(R u68 Z580 68),(R Z5012 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5846 u112 112) u127 127),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2806,Z7076,Z2806,Z2806⟩,⟨(R (R Z4048 u78 78) u127 127),(R Z7844 u46 46),(R (R Z4048 u78 78) u127 127),(R (R Z4048 u78 78) u127 127)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5293 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1905 117),Z6350,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z3072,(R Z7254 u47 47),Z3072,Z3072⟩,Z4397⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4773 u78 78) u103 103),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1155,(R (R Z5489 u91 91) u112 112),Z1155,Z1155⟩,⟨Z2243,Z6742,Z2243,Z2243⟩,⟨Z3589,(R Z7535 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4895 u78 78) u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1415 u32 32),(R (R Z5729 u103 103) u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2637,(R Z6943 u47 47),Z2637,Z2637⟩,⟨Z3859,Z7699,Z3859,Z3859⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R Z5044 u124 124),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨Z1739,Z6010,Z1739,Z1739⟩,⟨(R u57 Z2918 57),(R Z7112 u88 88),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4196 u91 91)⟩,⟨⟨Z914,Z5328,Z914,Z914⟩,⟨Z1963,(R Z6434 u46 46),Z1963,Z1963⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7402,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,(R (R Z4528 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4801 u78 78) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1239 57),(R (R Z5541 u103 103) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u47 47) u61 61),(R Z6824 u88 88),(R (R (R (R Z2318 u13 13) u46 46) u47 47) u61 61),(R (R (R (R Z2318 u13 13) u46 46) u47 47) u61 61)⟩,⟨Z3644,(R Z7593 u46 46),Z3644,Z3644⟩⟩,⟨⟨Z464,Z4940,Z464,Z464⟩,⟨Z1500,(R (R Z5767 u106 106) u127 127),Z1500,Z1500⟩,⟨Z2675,Z6983,Z2675,Z2675⟩,⟨Z3883,(R Z7756 u47 47),Z3883,Z3883⟩⟩,⟨⟨(R (R Z729 u13 13) u47 47),(R Z5217 u91 91),(R (R Z729 u13 13) u47 47),(R (R Z729 u13 13) u47 47)⟩,⟨(R Z1813 u103 103),Z6126,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u121 Z2940 121),(R Z7155 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4272 u103 103)⟩,⟨⟨(R u4 Z973 4),(R Z5374 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2041,(R Z6518 u46 46),Z2041,Z2041⟩,⟨Z3385,(R (R Z7430 u46 46) u88 88),Z3385,Z3385⟩,(R (R Z4586 u106 106) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4612 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z984 4),(R Z5389 u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u120 Z2072 120),Z6542,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3417,(R Z7440 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R u121 Z1271 121),(R (R Z5548 u106 106) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u77 Z2330 77),Z6834,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3686,(R Z7609 u47 47),Z3686,Z3686⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4945 u112 112),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R Z1521 u22 22) u32 32),(R Z5774 u106 106),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R u120 Z2693 120),Z6995,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨(R Z3931 u103 103),(R Z7778 u46 46),(R Z3931 u103 103),(R Z3931 u103 103)⟩⟩,⟨⟨(R u77 Z735 77),(R Z5225 u106 106),(R u77 Z735 77),(R u77 Z735 77)⟩,⟨(R u4 Z1822 4),Z6142,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 Z2945 121),(R (R Z7167 u46 46) u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4309 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4683 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5425 u91 91),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z2159 u46 46),Z6646,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3472,Z7466,Z3472,Z3472⟩⟩,⟨⟨Z306,(R Z4843 u78 78),Z306,Z306⟩,⟨Z1329,(R (R Z5585 u124 124) u127 127),Z1329,Z1329⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6879 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3739,(R Z7646 u88 88),Z3739,Z3739⟩⟩,⟨⟨(R u4 Z551 4),(R Z4968 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1574 u32 32),(R (R Z5820 u112 112) u124 124),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u117 Z2742 117),(R Z7028 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨(R (R Z4008 u78 78) u103 103),Z7821,(R (R Z4008 u78 78) u103 103),(R (R Z4008 u78 78) u103 103)⟩⟩,⟨⟨Z771,(R (R Z5274 u106 106) u124 124),Z771,Z771⟩,⟨(R u68 Z1860 68),Z6298,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z3001 57),(R Z7233 u88 88),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R (R Z4359 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4739 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R Z5472 u91 91) u106 106) u127 127),(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨Z2228,Z6713,Z2228,Z2228⟩,⟨Z3550,Z7499,Z3550,Z3550⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4875 u78 78) u127 127),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1363,(R Z5695 u124 124),Z1363,Z1363⟩,⟨Z2601,(R Z6913 u46 46),Z2601,Z2601⟩,⟨Z3799,(R (R Z7674 u46 46) u88 88),Z3799,Z3799⟩⟩,⟨⟨(R u68 Z589 68),(R Z5026 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1689 65),(R (R Z5867 u124 124) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2821 53),(R Z7083 u88 88),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4080 u103 103)⟩,⟨⟨Z864,(R Z5302 u127 127),Z864,Z864⟩,⟨Z1937,Z6378,Z1937,Z1937⟩,⟨(R Z3078 u64 64),Z7273,(R Z3078 u64 64),(R Z3078 u64 64)⟩,(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4783 u78 78) u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1176 u88 88),(R (R Z5498 u91 91) u127 127),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2259,(R Z6760 u46 46),Z2259,Z2259⟩,⟨Z3601,(R Z7568 u88 88),Z3601,Z3601⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4923,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5740 u103 103) u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2658,Z6964,Z2658,Z2658⟩,⟨Z3868,(R Z7719 u46 46),Z3868,Z3868⟩⟩,⟨⟨(R u77 Z651 77),Z5194,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R Z1762 u106 106),Z6050,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7124 u46 46),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩,(R Z4214 u106 106)⟩,⟨⟨Z938,(R Z5333 u112 112),Z938,Z938⟩,⟨(R Z1974 u118 118),(R Z6456 u88 88),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3351,Z7417,Z3351,Z3351⟩,(R (R Z4552 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4631,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R Z5397 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u57 Z2093 57),Z6562,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3424,(R Z7450 u47 47),Z3424,Z3424⟩⟩,⟨⟨Z250,(R (R (R Z4812 u78 78) u91 91) u127 127),Z250,Z250⟩,⟨Z1288,(R Z5558 u127 127),Z1288,Z1288⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),(R Z6844 u46 46),(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨Z3707,(R Z7623 u46 46),Z3707,Z3707⟩⟩,⟨⟨Z515,(R Z4951 u127 127),Z515,Z515⟩,⟨(R u96 (R u86 Z1537 86) 96),(R (R Z5782 u106 106) u127 127),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R u120 Z2704 120),(R Z7005 u46 46),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨(R Z3976 u78 78),(R Z7787 u46 46),(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩,⟨⟨(R u77 Z743 77),(R Z5232 u124 124),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R u4 Z1831 4),(R Z6156 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2949 57),Z7191,(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4705 u127 127),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z5451 u91 91) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2210 u47 47),Z6666,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3495,(R Z7471 u47 47),Z3495,Z3495⟩⟩,⟨⟨(R Z330 u103 103),(R (R (R Z4852 u78 78) u103 103) u112 112),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1335,(R (R Z5665 u106 106) u112 112),Z1335,Z1335⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6888,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3760,(R Z7650 u88 88),Z3760,Z3760⟩⟩,⟨⟨(R u4 Z560 4),(R Z4976 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5827 u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u117 Z2748 117),Z7038,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨(R (R Z4024 u78 78) u112 112),(R (R Z7827 u46 46) u47 47),(R (R Z4024 u78 78) u112 112),(R (R Z4024 u78 78) u112 112)⟩⟩,⟨⟨(R Z784 u32 32),(R Z5284 u127 127),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1865,Z6326,Z1865,Z1865⟩,⟨(R u57 Z3011 57),Z7242,(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R (R Z4368 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4745 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1136,(R (R Z5480 u91 91) u127 127),Z1136,Z1136⟩,⟨Z2236,(R Z6727 u46 46),Z2236,Z2236⟩,⟨Z3574,(R (R Z7508 u46 46) u88 88),Z3574,Z3574⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4883 u78 78) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1394,(R (R Z5711 u103 103) u106 106),Z1394,Z1394⟩,⟨(R Z2608 u118 118),Z6935,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3830,(R (R (R Z7682 u46 46) u47 47) u88 88),Z3830,Z3830⟩⟩,⟨⟨(R u77 Z637 77),(R Z5033 u124 124),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1712,Z5970,Z1712,Z1712⟩,⟨(R u117 Z2845 117),(R Z7091 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4103⟩,⟨⟨Z888,(R (R Z5316 u91 91) u103 103),Z888,Z888⟩,⟨(R Z1950 u46 46),Z6394,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7280 u47 47),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,Z4496⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4788 u78 78) u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1180 u88 88),(R Z5525 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z6787,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3632,(R Z7576 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4929,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R (R Z1471 u13 13) u61 61),(R (R (R Z5751 u103 103) u124 124) u127 127),(R (R Z1471 u13 13) u61 61),(R (R Z1471 u13 13) u61 61)⟩,⟨Z2662,(R Z6968 u47 47),Z2662,Z2662⟩,⟨Z3876,(R (R Z7727 u46 46) u47 47),Z3876,Z3876⟩⟩,⟨⟨Z669,(R Z5207 u127 127),Z669,Z669⟩,⟨Z1782,Z6066,Z1782,Z1782⟩,⟨(R u121 Z2933 121),(R Z7134 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4249 u127 127)⟩,⟨⟨Z956,(R Z5356 u112 112),Z956,Z956⟩,⟨(R Z2001 u47 47),(R (R Z6482 u47 47) u88 88),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z3357,Z7421,Z3357,Z3357⟩,(R (R Z4563 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4661 u112 112) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),(R Z5405 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 Z2123 121),(R Z6590 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3430,Z7455,Z3430,Z3430⟩⟩,⟨⟨(R Z276 u78 78),(R Z4817 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1302,(R Z5567 u112 112),Z1302,Z1302⟩,⟨(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),(R Z6853 u47 47),(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126)⟩,⟨Z3727,(R Z7637 u88 88),Z3727,Z3727⟩⟩,⟨⟨Z526,(R (R Z4956 u91 91) u106 106),Z526,Z526⟩,⟨Z1566,(R Z5795 u127 127),Z1566,Z1566⟩,⟨(R u53 Z2724 53),(R Z7013 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨(R Z3987 u78 78),(R Z7799 u46 46),(R Z3987 u78 78),(R Z3987 u78 78)⟩⟩,⟨⟨(R u77 Z747 77),(R Z5259 u103 103),(R u77 Z747 77),(R u77 Z747 77)⟩,⟨(R u4 Z1837 4),Z6194,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u62 (R u57 Z2953 57) 62),(R Z7199 u47 47),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩,(R (R Z4328 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4725 u124 124) u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1107 86),(R (R (R Z5457 u91 91) u103 103) u112 112),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2216,(R Z6678 u47 47),Z2216,Z2216⟩,⟨Z3505,Z7477,Z3505,Z3505⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4859 u78 78) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1339,(R (R Z5671 u106 106) u127 127),Z1339,Z1339⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6895,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3764,(R Z7661 u88 88),Z3764,Z3764⟩⟩,⟨⟨(R u4 Z566 4),(R Z5006 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5840 u112 112) u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z7070 u88 88),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,⟨(R (R Z4037 u78 78) u124 124),(R Z7838 u46 46),(R (R Z4037 u78 78) u124 124),(R (R Z4037 u78 78) u124 124)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5289 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1885 53),(R Z6338 u47 47),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z3015 57),Z7248,(R u57 Z3015 57),(R u57 Z3015 57)⟩,Z4390⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4768 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1151,(R (R Z5485 u91 91) u124 124),Z1151,Z1151⟩,⟨Z2240,(R Z6736 u88 88),Z2240,Z2240⟩,⟨Z3583,(R Z7518 u46 46),Z3583,Z3583⟩⟩,⟨⟨(R Z384 u88 88),(R Z4889 u78 78),(R Z384 u88 88),(R Z384 u88 88)⟩,⟨Z1404,(R Z5720 u103 103),Z1404,Z1404⟩,⟨Z2623,Z6940,Z2623,Z2623⟩,⟨Z3840,Z7692,Z3840,Z3840⟩⟩,⟨⟨(R u77 Z641 77),(R (R Z5039 u112 112) u124 124),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1735,Z5990,Z1735,Z1735⟩,⟨(R u120 (R (R Z2908 u88 88) u118 118) 120),(R Z7107 u88 88),(R u120 (R (R Z2908 u88 88) u118 118) 120),(R u120 (R (R Z2908 u88 88) u118 118) 120)⟩,(R Z4119 u127 127)⟩,⟨⟨(R u86 Z901 86),(R Z5321 u91 91),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1957,Z6414,Z1957,Z1957⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7288 u46 46),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,(R Z4519 u103 103)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4796 u78 78) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5535 u103 103) u112 112),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6813,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3639,Z7586,Z3639,Z3639⟩⟩,⟨⟨Z459,(R Z4936 u127 127),Z459,Z459⟩,⟨(R u77 Z1485 77),(R (R Z5758 u106 106) u124 124),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2669,(R Z6977 u88 88),Z2669,Z2669⟩,⟨Z3880,(R Z7744 u46 46),Z3880,Z3880⟩⟩,⟨⟨Z711,(R (R Z5212 u91 91) u106 106),Z711,Z711⟩,⟨Z1790,(R Z6090 u47 47),Z1790,Z1790⟩,⟨(R u121 Z2937 121),(R Z7142 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4268⟩,⟨⟨(R Z968 u91 91),(R (R Z5366 u103 103) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2032,Z6506,Z2032,Z2032⟩,⟨Z3376,(R Z7426 u88 88),Z3376,Z3376⟩,(R (R Z4578 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4670 u112 112) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R (R Z5416 u124 124) u127 127),Z1023,Z1023⟩,⟨Z2140,Z6630,Z2140,Z2140⟩,⟨Z3465,Z7459,Z3465,Z3465⟩⟩,⟨⟨Z301,(R (R Z4823 u78 78) u124 124),Z301,Z301⟩,⟨Z1313,(R Z5574 u124 124),Z1313,Z1313⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),(R Z6871 u47 47),(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3733,(R Z7641 u88 88),Z3733,Z3733⟩⟩,⟨⟨(R Z544 u91 91),(R Z4960 u91 91),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1570,(R Z5808 u124 124),Z1570,Z1570⟩,⟨(R u53 Z2731 53),Z7022,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨(R (R Z3992 u78 78) u91 91),(R Z7808 u46 46),(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩,⟨⟨Z759,(R (R Z5267 u103 103) u127 127),Z759,Z759⟩,⟨(R u68 Z1853 68),(R Z6220 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2981 121),Z7221,(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R (R Z4344 u91 91) u112 112)⟩⟩,⟨⟨⟨Z88,(R Z4734 u78 78),Z88,Z88⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R Z5463 u91 91) u103 103) u127 127),(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨Z2223,(R (R Z6692 u46 46) u47 47),Z2223,Z2223⟩,⟨Z3545,(R (R Z7483 u46 46) u47 47),Z3545,Z3545⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1346,(R Z5686 u127 127),Z1346,Z1346⟩,⟨Z2581,Z6903,Z2581,Z2581⟩,⟨Z3786,(R Z7665 u88 88),Z3786,Z3786⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z5014 u106 106) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R (R Z5851 u112 112) u124 124) u127 127),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u53 Z2817 53),Z7077,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z4060,(R (R Z7849 u46 46) u47 47),Z4060,Z4060⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5295 u112 112) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1907 117),(R Z6354 u88 88),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z3073 u64 64),Z7259,(R Z3073 u64 64),(R Z3073 u64 64)⟩,Z4399⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4774 u78 78) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1166,(R (R (R Z5491 u91 91) u112 112) u124 124),Z1166,Z1166⟩,⟨Z2245,(R Z6744 u46 46),Z2245,Z2245⟩,⟨Z3591,(R Z7536 u47 47),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4897 u78 78) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1419 u32 32),(R (R Z5731 u103 103) u127 127),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2639,Z6952,Z2639,Z2639⟩,⟨Z3860,(R Z7701 u46 46),Z3860,Z3860⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R Z5046 u127 127),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨Z1744,(R Z6014 u46 46),Z1744,Z1744⟩,⟨(R u57 Z2920 57),(R (R Z7114 u46 46) u88 88),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4198⟩,⟨⟨Z917,(R Z5329 u103 103),Z917,Z917⟩,⟨Z1965,(R Z6438 u47 47),Z1965,Z1965⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7407 u46 46),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩,(R Z4531 u103 103)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1242 57),(R Z5542 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R (R Z2319 u13 13) u46 46) u47 47) u61 61),(R (R Z6825 u46 46) u88 88),(R (R (R (R Z2319 u13 13) u46 46) u47 47) u61 61),(R (R (R (R Z2319 u13 13) u46 46) u47 47) u61 61)⟩,⟨Z3651,(R Z7594 u47 47),Z3651,Z3651⟩⟩,⟨⟨(R Z487 u78 78),(R Z4941 u103 103),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1506,(R (R Z5768 u106 106) u112 112),Z1506,Z1506⟩,⟨Z2680,Z6985,Z2680,Z2680⟩,⟨Z3884,(R Z7759 u46 46),Z3884,Z3884⟩⟩,⟨⟨(R Z730 u47 47),(R (R Z5219 u91 91) u124 124),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R Z1814 u103 103),Z6130,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 Z2941 121),(R Z7159 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4274 u106 106)⟩,⟨⟨(R u4 Z976 4),(R (R Z5375 u106 106) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2045,(R Z6520 u46 46),Z2045,Z2045⟩,⟨Z3388,(R (R Z7431 u47 47) u88 88),Z3388,Z3388⟩,(R (R Z4588 u106 106) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25653 ok25653)
