import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s23834 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348368306183) (lf 90117) (lf 90117)) (node (lf 1384489) (lf 15435874332) (lf 1384489) (lf 1384489)) (node (lf 101553310987325458780586000) (lf 1035941172449427534) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507191877809) (lf 2056414) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1646745) (lf 1080962874132037637) (lf 1646745) (lf 1646745)) (node (lf 12148170915) (lf 1135030259721961518) (lf 12148170915) (lf 12148170915)) (node (lf 9076798001593970114710) (lf 16644030584) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 990906276760911886) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 131950321729620) (lf 12013756563) (lf 12013756563)) (node (lf 1548465) (lf 1035926878798266420) (lf 1548465) (lf 1548465)) (node (lf 811043) (lf 1022420479438716948) (lf 811043) (lf 811043)) (node (lf 3162391) (lf 91269800181786) (lf 3162391) (lf 3162391))) (node (node (lf 14966595739) (lf 98959670804508) (lf 14966595739) (lf 14966595739)) (node (lf 14027399365) (lf 8456405050) (lf 14027399365) (lf 14027399365)) (node (lf 9150634525732254580904) (lf 1022425978204897318) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424597) (lf 14899527718) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335431) (lf 117656804573212) (lf 1335431) (lf 1335431)) (node (lf 12416524453) (lf 126452293746716) (lf 12416524453) (lf 12416524453)) (node (lf 132505178579089) (lf 1080987063388209236) (lf 132505178579089) (lf 132505178579089)) (node (lf 811091) (lf 6936669403027247153164) (lf 811091) (lf 811091))) (node (node (lf 1155085) (lf 125353251864630) (lf 1155085) (lf 1155085)) (node (lf 103916265447573) (lf 98964502659124) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709622509721) (lf 9298240003512342544486) (lf 123709622509721) (lf 123709622509721)) (node (lf 1121531562716496056) (lf 6051252713483388846100) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 47832447000599) (lf 1117010363385823239) (lf 47832447000599) (lf 47832447000599)) (node (lf 13624729795) (lf 112158642372662) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229124) (lf 1022431474689376278) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227943) (lf 990883188224344096) (lf 3227943) (lf 3227943))) (node (node (lf 1826959) (lf 123151745204252) (lf 1826959) (lf 1826959)) (node (lf 12249124497688531386380) (lf 1135030259721961530) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941675) (lf 16845766704) (lf 1941675) (lf 1941675)) (node (lf 3424613) (lf 118759604551736) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1351813) (lf 98964972404782) (lf 1351813) (lf 1351813)) (node (lf 12685025421) (lf 123151745204270) (lf 12685025421) (lf 12685025421)) (node (lf 48933972369429) (lf 126458199326806) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859763) (lf 990895281510252556) (lf 1859763) (lf 1859763))) (node (node (lf 3288473615) (lf 1089594) (lf 3288473615) (lf 3288473615)) (node (lf 11437512780695877238806) (lf 9298086853637220974644) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16913244364) (lf 1022425976460066828) (lf 16913244364) (lf 16913244364)) (node (lf 9335178535360133824700) (lf 990899680093700116) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5972893717) (lf 1106046) (lf 5972893717) (lf 5972893717)) (node (lf 1630279) (lf 15435874358) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 124809469181978) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522869) (lf 107762877497376) (lf 3522869) (lf 3522869))) (node (node (lf 15100813457) (lf 13690830876) (lf 15100813457) (lf 15100813457)) (node (lf 8707854107422429315212) (lf 8486466156383682871372) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693645) (lf 1044959920737026108) (lf 7315693645) (lf 7315693645)) (node (lf 3408241) (lf 990900782826569796) (lf 3408241) (lf 3408241)))) (node (node (node (lf 335889) (lf 98959670804485) (lf 335889) (lf 335889)) (node (lf 62125695688721) (lf 136347495596078) (lf 62125695688721) (lf 62125695688721)) (node (lf 12618104419007622332438) (lf 131956428636256) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114357) (lf 6493974567954688507918) (lf 16712114357) (lf 16712114357))) (node (node (lf 14027071633) (lf 113258758045774) (lf 14027071633) (lf 14027071633)) (node (lf 16711622809) (lf 126455917625396) (lf 16711622809) (lf 16711622809)) (node (lf 123710025212065) (lf 1022431474152505358) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293449) (lf 101165136543766) (lf 3293449) (lf 3293449))) (node (node (lf 32437539397643) (lf 1080990363466727526) (lf 32437539397643) (lf 32437539397643)) (node (lf 8486466157489704943750) (lf 138546921832502) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205353373736) (lf 10738229280) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3260741) (lf 990893084097576996) (lf 3260741) (lf 3260741))) (node (node (lf 12148088997) (lf 688156) (lf 12148088997) (lf 12148088997)) (node (lf 8781650092566125297862) (lf 117661569302606) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584210991) (lf 124809469624400) (lf 7584210991) (lf 7584210991)) (node (lf 3375485) (lf 14899871824) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 155659) (lf 98959536390149) (lf 155659) (lf 155659)) (node (lf 7046766631) (lf 1032220) (lf 7046766631) (lf 7046766631)) (node (lf 123709085573325) (lf 1026938369496236116) (lf 123709085573325) (lf 123709085573325)) (node (lf 1085498367919587536) (lf 78074720927756) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1812045835) (lf 1135006070465789957) (lf 1812045835) (lf 1812045835)) (node (lf 31339638579221) (lf 1117019159478976558) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287348809) (lf 1026943868799320160) (lf 53332287348809) (lf 53332287348809)) (node (lf 13872496543863466164312) (lf 122060555796494) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 46731190542357) (lf 138546787287045) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450145) (lf 9298276004821570879540) (lf 1450145) (lf 1450145)) (node (lf 1859747) (lf 124809334915092) (lf 1859747) (lf 1859747)) (node (lf 3293463) (lf 990895282449776666) (lf 3293463) (lf 3293463))) (node (node (lf 1319055) (lf 1008905279020367900) (lf 1319055) (lf 1319055)) (node (lf 15638077641) (lf 1117010363385823290) (lf 15638077641) (lf 15638077641)) (node (lf 893027) (lf 138003608813606) (lf 893027) (lf 893027)) (node (lf 3178841) (lf 999902483180912688) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597579) (lf 125351036682245) (lf 1597579) (lf 1597579)) (node (lf 15637881001) (lf 1135043453861691420) (lf 15637881001) (lf 15637881001)) (node (lf 8265082710607389065360) (lf 1135032458745249876) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056437) (lf 6936696424625011425292) (lf 2056437) (lf 2056437))) (node (node (lf 13758472331) (lf 131950321729590) (lf 13758472331) (lf 13758472331)) (node (lf 134702322458773) (lf 1008905279020417076) (lf 134702322458773) (lf 134702322458773)) (node (lf 136904298930329) (lf 1135033558391292006) (lf 136904298930329) (lf 136904298930329)) (node (lf 1007675) (lf 999887088138846228) (lf 1007675) (lf 1007675))) (node (node (lf 10256777044238889312262) (lf 15435874309) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 55531042054213) (lf 113258154016822) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 124809469149206) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408175) (lf 990888685782564896) (lf 3408175) (lf 3408175))) (node (node (lf 53328528777233) (lf 8456159260) (lf 53328528777233) (lf 53328528777233)) (node (lf 121509793849485) (lf 125352782102586) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958059) (lf 1022431476971077688) (lf 1958059) (lf 1958059)) (node (lf 3359079) (lf 107764756545596) (lf 3359079) (lf 3359079)))) (node (node (node (lf 319495) (lf 112159112134702) (lf 319495) (lf 319495)) (node (lf 846773498378748044) (lf 123151745237038) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 12544308436063486623764) (lf 14362329174) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8389599349) (lf 108861046964236) (lf 8389599349) (lf 8389599349))) (node (node (lf 5435957261) (lf 125353251864634) (lf 5435957261) (lf 5435957261)) (node (lf 66524279136297) (lf 1026919677798547508) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101321423) (lf 138003474382860) (lf 15101321423) (lf 15101321423)) (node (lf 210015244730478) (lf 118757188632596) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 10268893333) (lf 1117015860944044039) (lf 10268893333) (lf 10268893333)) (node (lf 98530627489893313900199942) (lf 1032246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243941) (lf 1022407286104293408) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211577) (lf 114359947362336) (lf 3211577) (lf 3211577))) (node (node (lf 11476967587) (lf 1135019264605519900) (lf 11476967587) (lf 11476967587)) (node (lf 43435743043599) (lf 8412724216084984234060) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175177933) (lf 16845865020) (lf 16175177933) (lf 16175177933)) (node (lf 3391859) (lf 990906280384790596) (lf 3391859) (lf 3391859)))) (node (node (node (lf 79791760605869320014184452) (lf 918833285130780677) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1450153) (lf 1080981565829988398) (lf 1450153) (lf 1450153)) (node (lf 122610110881991) (lf 126459138850916) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 90169483231246) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 1135020364117164037) (lf 1543675923) (lf 1543675923)) (node (lf 11585104750433446215706) (lf 12080627764) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 123709890961617) (lf 138003608616974) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326221) (lf 108861718052886) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236557) (lf 1135043453861691397) (lf 18143888236557) (lf 18143888236557)) (node (lf 5973286983) (lf 112158642372666) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404873) (lf 1022413883442593828) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260743) (lf 990899681167441956) (lf 3260743) (lf 3260743))) (node (node (lf 1368103) (lf 131948912214044) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125265038) (lf 9150548944137946316878) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735119) (lf 124809469689944) (lf 8523735119) (lf 8523735119)) (node (lf 3473789) (lf 1818844) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548883) (lf 3892543493) (lf 548883) (lf 548883)) (node (lf 3825606697) (lf 123153758814236) (lf 3825606697) (lf 3825606697)) (node (lf 132505178595529) (lf 1135024762163740756) (lf 132505178595529) (lf 132505178595529)) (node (lf 1085498367650955440) (lf 6051198665889813790732) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10403029131) (lf 8925954102) (lf 10403029131) (lf 10403029131)) (node (lf 64325255864341) (lf 136347898544174) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526963769417) (lf 1135030259856408672) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775325369) (lf 5903633724897170210836) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 83418980840614172431630340) (lf 14362001413) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416589985) (lf 475190) (lf 12416589985) (lf 12416589985)) (node (lf 107598678076773038304280612) (lf 15234924564) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211553) (lf 14765211674) (lf 3211553) (lf 3211553))) (node (node (lf 1269911) (lf 1135006070465789980) (lf 1269911) (lf 1269911)) (node (lf 13758980291) (lf 15435874362) (lf 13758980291) (lf 13758980291)) (node (lf 909355) (lf 1022418282294476848) (lf 909355) (lf 909355)) (node (lf 3318163) (lf 122060556075056) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 131950321729564) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400971) (lf 98961684070446) (lf 1400971) (lf 1400971)) (node (lf 8855446076609772716176) (lf 1117024657037197396) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056439) (lf 87970325725196) (lf 2056439) (lf 2056439))) (node (node (lf 9961448974183116652550) (lf 138547391594550) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002839869819446395028) (lf 112162266251316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117012018962432152) (lf 1022398488668962828) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14020088513050675347516) (lf 90169885884436) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 963853893275631750) (lf 16643981317) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 97926681115941660810297348) (lf 8456405046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798886) (lf 16845553686) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244337) (lf 8560118000500578123808) (lf 3244337) (lf 3244337))) (node (node (lf 1297089471455625232) (lf 475164) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 121510062301325) (lf 138546921832506) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056363) (lf 138003608961080) (lf 2056363) (lf 2056363)) (node (lf 3178857) (lf 990910677894496316) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1368199) (lf 9060384814) (lf 1368199) (lf 1368199)) (node (lf 1062952877562298508) (lf 1008918473160097838) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1761367) (lf 8486529212276024311894) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 14765096972) (lf 8389566565) (lf 8389566565))) (node (node (lf 9731956877) (lf 136348368306234) (lf 9731956877) (lf 9731956877)) (node (lf 11511308765289750265880) (lf 117659824472116) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332287299617) (lf 1022398488803180558) (lf 53332287299617) (lf 53332287299617)) (node (lf 3416479) (lf 84672461881366) (lf 3416479) (lf 3416479))) (node (node (lf 10805780629) (lf 1080989262411497479) (lf 10805780629) (lf 10805780629)) (node (lf 118211393151171) (lf 1035953265466703926) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642341) (lf 1022420480244023328) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359035) (lf 14765260832) (lf 3359035) (lf 3359035))) (node (node (lf 8338730055520019054755) (lf 13825064988) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 122609573945543) (lf 1080976069211586636) (lf 122609573945543) (lf 122609573945543)) (node (lf 1941733) (lf 1022435875957178438) (lf 1941733) (lf 1941733)) (node (lf 3252619) (lf 14765555780) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1384583) (lf 98965106884660) (lf 1384583) (lf 1384583)) (node (lf 16174686353) (lf 15033172014) (lf 16174686353) (lf 16174686353)) (node (lf 118211661586583) (lf 131956831289446) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 990888684574605326) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 688133) (lf 5570256915) (lf 5570256915)) (node (lf 33539064504349) (lf 1008905281033994292) (lf 33539064504349) (lf 33539064504349)) (node (lf 1013431976714764496) (lf 9530466318) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260687) (lf 14765178902) (lf 3260687) (lf 3260687))) (node (node (lf 33537051025421) (lf 138547525828732) (lf 33537051025421) (lf 33537051025421)) (node (lf 7047028805) (lf 113258154016826) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803301) (lf 1022431475628900388) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440975) (lf 6789194543922755797030) (lf 3440975) (lf 3440975))) (node (node (lf 88859811084653856798556166) (lf 14362001436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843434573) (lf 136353267253326) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194319) (lf 16846094424) (lf 16175194319) (lf 16175194319)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 113258757996572) (lf 1204357) (lf 1204357)) (node (lf 11879653543) (lf 1135032458745249820) (lf 11879653543) (lf 11879653543)) (node (lf 123709085556937) (lf 16107044948) (lf 123709085556937) (lf 123709085556937)) (node (lf 958547) (lf 999880490532110348) (lf 958547) (lf 958547))) (node (node (lf 13624270987) (lf 8926167094) (lf 13624270987) (lf 13624270987)) (node (lf 93091568007182266614972436) (lf 1008905279020384308) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103972048137830297584074776) (lf 1080989263351119972) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1121531563521933528) (lf 6936669407425293664276) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 810731505810817156) (lf 1026938371845161046) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 5570601027) (lf 8456192054) (lf 5570601027) (lf 5570601027)) (node (lf 130307766132933) (lf 1022407285433204758) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195173) (lf 6936714450018637217824) (lf 3195173) (lf 3195173))) (node (node (lf 1826971) (lf 113254932594716) (lf 1826971) (lf 1826971)) (node (lf 1679437) (lf 1032250) (lf 1679437) (lf 1679437)) (node (lf 1958125) (lf 124809469362224) (lf 1958125) (lf 1958125)) (node (lf 3490145) (lf 107764488110136) (lf 3490145) (lf 3490145)))) (node (node (node (lf 303109) (lf 136348502523932) (lf 303109) (lf 303109)) (node (lf 12684976269) (lf 1080962874132037678) (lf 12684976269) (lf 12684976269)) (node (lf 12470386349580669698066) (lf 136347898544212) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 2056419) (lf 91268860657676) (lf 2056419) (lf 2056419))) (node (node (lf 927820697673220230) (lf 9060728886) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 30239992635415) (lf 927840484922605620) (lf 30239992635415) (lf 30239992635415)) (node (lf 138553499295948) (lf 1022407284762116108) (lf 138553499295948) (lf 138553499295948)) (node (lf 1711436585663037500) (lf 990893083023835156) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 3825410071) (lf 16912449543) (lf 3825410071) (lf 3825410071)) (node (lf 8412634141899923931268) (lf 1117010363385823286) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608413863) (lf 1022425977399590938) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391797) (lf 103364830920736) (lf 3391797) (lf 3391797))) (node (node (lf 1319057) (lf 138546787074076) (lf 1319057) (lf 1319057)) (node (lf 8707854109071898132676) (lf 13690896460) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194661) (lf 1022431477239513148) (lf 7584194661) (lf 7584194661)) (node (lf 3457387) (lf 1044957171957956668) (lf 3457387) (lf 3457387)))) (node (node (node (lf 204807) (lf 136347495284741) (lf 204807) (lf 204807)) (node (lf 11142328842871013457934) (lf 117653516222510) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 65426780905495) (lf 9298276023513268551766) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852564533) (lf 5903633721598635327502) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805715085) (lf 963882479503720524) (lf 10805715085) (lf 10805715085)) (node (lf 16711622837) (lf 9298122882434240004148) (lf 16711622837) (lf 16711622837)) (node (lf 1585320401054597152) (lf 1022408384407977998) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178761) (lf 87970996813846) (lf 3178761) (lf 3178761))) (node (node (lf 14563942553) (lf 1135032458745249797) (lf 14563942553) (lf 14563942553)) (node (lf 7896134315035445444742) (lf 126452293746742) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642313) (lf 1022435873407041568) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522875) (lf 6789194542823244169252) (lf 3522875) (lf 3522875))) (node (node (lf 10773348921001831055364) (lf 1080977167783411740) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405666967695) (lf 963883575726997582) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 15235334214) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 14899789894) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1253521) (lf 1026919677798285317) (lf 1253521) (lf 1253521)) (node (lf 3959857203) (lf 16912449582) (lf 3959857203) (lf 3959857203)) (node (lf 8191327264458147414166) (lf 136355548954736) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798679) (lf 990895281644470286) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 125351037140999) (lf 14161191059) (lf 14161191059)) (node (lf 1548469) (lf 9298185932829023305780) (lf 1548469) (lf 1548469)) (node (lf 1013430876934635680) (lf 1022405086275698708) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3227925) (lf 990879889286758426) (lf 3227925) (lf 3227925))) (node (node (lf 33537050976269) (lf 376860) (lf 33537050976269) (lf 33537050976269)) (node (lf 13490512069) (lf 125351037141050) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803241) (lf 16845668388) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293521) (lf 103365233573926) (lf 3293521) (lf 3293521))) (node (node (lf 1035920284480454790) (lf 1117010363385823260) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62128917192781) (lf 8855446074954330406990) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 1859804) (lf 62129454063665) (lf 62129454063665)) (lf 3506559))))) (node (node (node (node (node (lf 155653) (lf 138547525812229) (lf 155653) (lf 155653)) (node (lf 2751782949) (lf 16107044892) (lf 2751782949) (lf 2751782949)) (node (lf 101553901283135817486237712) (lf 9298276019115222040654) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507057856721) (lf 15571116136) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1646761) (lf 1080962875541815348) (lf 1646761) (lf 1646761)) (node (lf 12148170899) (lf 1035953265466703918) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 16912466044) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 114358739402766) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 131950455947348) (lf 14161240211) (lf 14161240211)) (node (lf 1548449) (lf 9150666023434607001652) (lf 1548449) (lf 1548449)) (node (lf 1876195) (lf 1022425976996937748) (lf 1876195) (lf 1876195)) (node (lf 3211543) (lf 96767358402586) (lf 3211543) (lf 3211543))) (node (node (lf 10805764239) (lf 98959939239964) (lf 10805764239) (lf 10805764239)) (node (lf 14564270277) (lf 14362001466) (lf 14564270277) (lf 14564270277)) (node (lf 9150666052579047833768) (lf 1022431475763118118) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3490133) (lf 990893084902883376) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597575) (lf 229381) (lf 1597575) (lf 1597575)) (node (lf 15637749925) (lf 1117024657037197340) (lf 15637749925) (lf 15637749925)) (node (lf 132506252353737) (lf 1135030259721961556) (lf 132506252353737) (lf 132506252353737)) (node (lf 811059) (lf 990876589812301836) (lf 811059) (lf 811059))) (node (node (lf 9887580933094851559428) (lf 126452763508790) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101716973625493) (lf 927840484519788596) (lf 101716973625493) (lf 101716973625493)) (node (lf 136903762043081) (lf 1080990362862747750) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121530463204868280) (lf 6789122476433113088020) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10256632912558071889926) (lf 1117010364392734806) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 14161600707) (lf 963883575726948406) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229092) (lf 1022435872735952918) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260711) (lf 8560036935707285307424) (lf 3260711) (lf 3260711))) (node (node (lf 999887088542466190) (lf 131948911968284) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12249124496039062568972) (lf 123153758814266) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958115) (lf 1022420481854636088) (lf 1958115) (lf 1958115)) (node (lf 3457381) (lf 122060556140600) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1613957) (lf 8925921326) (lf 1613957) (lf 1613957)) (node (lf 15906250893) (lf 131948911968302) (lf 15906250893) (lf 15906250893)) (node (lf 48933972254741) (lf 131955757547606) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 103363488743436) (lf 1728691) (lf 1728691))) (node (node (lf 5435957263) (lf 1105978) (lf 5435957263) (lf 5435957263)) (node (lf 1515577) (lf 927840487741177908) (lf 1515577) (lf 1515577)) (node (lf 138553499295948) (lf 1022431474018287628) (lf 138553499295948) (lf 138553499295948)) (node (lf 1720444884832141422) (lf 107762072190996) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 3825475609) (lf 1026943869269082208) (lf 3825475609) (lf 3825475609)) (node (lf 56630687899719) (lf 16107044918) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076843046387410583718) (lf 1044959918455324698) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408183) (lf 7674737335355692335136) (lf 3408183) (lf 3408183))) (node (node (lf 1335331) (lf 1008918473160097820) (lf 1335331) (lf 1335331)) (node (lf 8707854109071898083468) (lf 136353133035596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389501005) (lf 12617277500) (lf 8389501005) (lf 8389501005)) (node (lf 3457393) (lf 8560181070686570725444) (lf 3457393) (lf 3457393)))) (node (node (node (lf 598033) (lf 98964972421172) (lf 598033) (lf 598033)) (node (lf 1369121227842846736) (lf 138546787287086) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122610110882003) (lf 136354475212896) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980549861) (lf 7674566188674247294990) (lf 16980549861) (lf 16980549861))) (node (node (lf 14027202705) (lf 963883579015348302) (lf 14027202705) (lf 14027202705)) (node (lf 1116994424494424216) (lf 131953475846196) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123710025179345) (lf 1022435872199081998) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326217) (lf 103364159832086) (lf 3326217) (lf 3326217))) (node (node (lf 1270030489893355530) (lf 1117019160351539302) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 1646665) (lf 13690830906) (lf 1646665) (lf 1646665)) (node (lf 132506789404901) (lf 15235022880) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342661) (lf 8560118002699601379364) (lf 3342661) (lf 3342661))) (node (node (lf 15369314469) (lf 123151745450012) (lf 15369314469) (lf 15369314469)) (node (lf 8191291231262545068174) (lf 8412679181188222074958) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735143) (lf 1044959922079203408) (lf 8523735143) (lf 8523735143)) (node (lf 3391869) (lf 127557308317776) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286731) (lf 98965106622492) (lf 286731) (lf 286731)) (node (lf 3288670245) (lf 1026943867054456860) (lf 3288670245) (lf 3288670245)) (node (lf 132505178595533) (lf 1035945568885194836) (lf 132505178595533) (lf 132505178595533)) (node (lf 1085498367919587504) (lf 5534689831825006821388) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1812062219) (lf 1135006071070359604) (lf 1812062219) (lf 1812062219)) (node (lf 33538930286629) (lf 1135033558256893998) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526963769431) (lf 9298240000213807661152) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466164280) (lf 14765113358) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 46732801187861) (lf 138547391594580) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685090993) (lf 1116991672091082804) (lf 12685090993) (lf 12685090993)) (node (lf 1876069) (lf 124809469132820) (lf 1876069) (lf 1876069)) (node (lf 3326231) (lf 103364428267546) (lf 3326231) (lf 3326231))) (node (node (lf 14966595727) (lf 1035926877187244060) (lf 14966595727) (lf 14966595727)) (node (lf 15638143177) (lf 1135024762163740730) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 1044959919260631078) (lf 893003) (lf 893003)) (node (lf 3211609) (lf 103365904662576) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1335443) (lf 125353251864604) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 136347898544156) (lf 1400875) (lf 1400875)) (node (lf 8855378520966094717072) (lf 125352782102612) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007267) (lf 7674566187574735667212) (lf 2007267) (lf 2007267))) (node (node (lf 13758505101) (lf 131950455947318) (lf 13758505101) (lf 13758505101)) (node (lf 6936804533563976614036) (lf 1080962874132086836) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1117015867454570696) (lf 9298276037806919712880) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2072827) (lf 87970862596116) (lf 2072827) (lf 2072827))) (node (node (lf 118207768879251) (lf 15436128358) (lf 118207768879251) (lf 118207768879251)) (node (lf 55531042086981) (lf 688182) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 138003608682518) (lf 1892455) (lf 1892455)) (node (lf 3440943) (lf 96767761055776) (lf 3440943) (lf 3440943))) (node (node (lf 1297054836503805968) (lf 112155286781980) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 121510062301381) (lf 1135039055815114810) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859787) (lf 1022435875017654328) (lf 1859787) (lf 1859787)) (node (lf 3408231) (lf 108864268189756) (lf 3408231) (lf 3408231)))) (node (node (node (lf 581639) (lf 113258623778862) (lf 581639) (lf 581639)) (node (lf 1062952877965000868) (lf 131948912001070) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 102762974708232082422267924) (lf 8486511197877514797142) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121131109) (lf 114358605185036) (lf 8121131109) (lf 8121131109))) (node (node (lf 3288604689) (lf 126452763508794) (lf 3288604689) (lf 3288604689)) (node (lf 66524279136281) (lf 1080962874132299828) (lf 66524279136281) (lf 66524279136281)) (node (lf 14967038159) (lf 124809469067276) (lf 14967038159) (lf 14967038159)) (node (lf 1720444884832141422) (lf 14765162516) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10805780631) (lf 1135030259721961477) (lf 10805780631) (lf 10805780631)) (node (lf 98531217821732469624815622) (lf 1080987063388209206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 1022408385615937568) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227961) (lf 990910676015448096) (lf 3227961) (lf 3227961))) (node (node (lf 12013838499) (lf 112158642372636) (lf 12013838499) (lf 12013838499)) (node (lf 12322920481182758551622) (lf 9298167931624653324364) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1974509) (lf 1022425980218163268) (lf 1974509) (lf 1974509)) (node (lf 3424627) (lf 8560226106682844512324) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1106053) (lf 927840488210939956) (lf 1106053) (lf 1106053)) (node (lf 16174686377) (lf 1117010363385823278) (lf 16174686377) (lf 16174686377)) (node (lf 135804653084887) (lf 136354743648356) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523817079) (lf 7305658328797149446158) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812111379) (lf 1135020364855738446) (lf 1812111379) (lf 1812111379)) (node (lf 94905178115550791936065562) (lf 8412724202890844700724) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709890961569) (lf 1044959917650018318) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162383) (lf 990906277297782806) (lf 3162383) (lf 3162383))) (node (node (lf 33537319477275) (lf 1135043454465704056) (lf 33537319477275) (lf 33537319477275)) (node (lf 7047028807) (lf 963883575726948410) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404841) (lf 1022418281489170468) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342663) (lf 114360215797796) (lf 3342663) (lf 3342663))) (node (node (lf 30239724199971) (lf 136347495596060) (lf 30239724199971) (lf 30239724199971)) (node (lf 8781650092016033906830) (lf 125358150811726) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735087) (lf 1044959922616074328) (lf 8523735087) (lf 8523735087)) (node (lf 3506557) (lf 15571058792) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548899) (lf 9060171804) (lf 548899) (lf 548899)) (node (lf 7046832169) (lf 1035953265466703900) (lf 7046832169) (lf 7046832169)) (node (lf 132506252353743) (lf 117656200593492) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085497268139327664) (lf 6936642381429482881036) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11476770955) (lf 112159246352438) (lf 11476770955) (lf 11476770955)) (node (lf 33538661720085) (lf 98959939256372) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769369) (lf 9298194966416557129828) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905641238745) (lf 6789077440436839301140) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 99516071190675) (lf 1008923970718318599) (lf 99516071190675) (lf 99516071190675)) (node (lf 103366442483872) (lf 123151745237046) (lf 103366442483872) (lf 103366442483872)) (node (lf 107598382910851810972958756) (lf 16845537300) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3244321) (lf 14899429402) (lf 3244321) (lf 3244321))) (node (node (lf 14966546583) (lf 98964502642716) (lf 14966546583) (lf 14966546583)) (node (lf 13758980235) (lf 16107044922) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 1022431476434206768) (lf 811051) (lf 811051)) (node (lf 3375457) (lf 14765391920) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1089541) (lf 136347495137285) (lf 1089541) (lf 1089541)) (node (lf 11879669925) (lf 12080021550) (lf 11879669925) (lf 11879669925)) (node (lf 1728595) (lf 1135039055815114836) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 990882087370522636) (lf 2023651) (lf 2023651))) (node (node (lf 9961593089371192508422) (lf 138547525812278) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9002857884217955877012) (lf 8265060178308352278580) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9150593986187843141784) (lf 1022399588180606988) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1711436586065756220) (lf 990883187419037716) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1253401) (lf 16644087928) (lf 1253401) (lf 1253401)) (node (lf 125907840311491) (lf 14362001462) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563297027211302) (lf 1022405086678351898) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260721) (lf 101165807632416) (lf 3260721) (lf 3260721))) (node (node (lf 10625756950164750401552) (lf 123151745237020) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 130306155323533) (lf 7896134317226884448332) (lf 130306155323533) (lf 130306155323533)) (node (lf 1663147) (lf 1044959920468590648) (lf 1663147) (lf 1663147)) (node (lf 3228009) (lf 999917877149237308) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1630343) (lf 117656804573230) (lf 1630343) (lf 1630343)) (node (lf 1062952877964951692) (lf 1135019264605519918) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 48934106587159) (lf 9150611998930776129622) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389566549) (lf 14899314700) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805715087) (lf 138547391594554) (lf 10805715087) (lf 10805715087)) (node (lf 11511308765289616048152) (lf 8265105214304626065460) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 193520556769360) (lf 1022399588314824718) (lf 193520556769360) (lf 193520556769360)) (node (lf 3482023) (lf 6789122477532624715798) (lf 3482023) (lf 3482023))) (node (node (lf 12416393365) (lf 1080989263955099748) (lf 12416393365) (lf 12416393365)) (node (lf 127007486173379) (lf 125352782102582) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454227529) (lf 1022424878290599968) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391803) (lf 14899478560) (lf 3391803) (lf 3391803))) (node (node (lf 1351717) (lf 1008919572671741980) (lf 1351717) (lf 1351717)) (node (lf 131405666967751) (lf 9298276018015710412876) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484301) (lf 124809335324742) (lf 16980484301) (lf 16980484301)) (node (lf 3375481) (lf 8560226107782356140102) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1646727) (lf 12080021509) (lf 1646727) (lf 1646727)) (node (lf 16174686377) (lf 15301640238) (lf 16174686377) (lf 16174686377)) (node (lf 122609976533143) (lf 136354877866086) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800679) (lf 96766553096206) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 688135) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860085) (lf 8486529193584326639668) (lf 68723570860085) (lf 68723570860085)) (node (lf 1013431976714764448) (lf 16845488142) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293455) (lf 14899396630) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 98959536537628) (lf 18143888187405) (lf 18143888187405)) (node (lf 5973352521) (lf 117653516222522) (lf 5973352521) (lf 5973352521)) (node (lf 132506789388489) (lf 1022435873675477028) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457359) (lf 8560081975002093977638) (lf 3457359) (lf 3457359))) (node (node (lf 88859811120682653817520134) (lf 1008923970718318620) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62127843434569) (lf 138552290541646) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911055) (lf 15235530972) (lf 16040911055) (lf 16040911055)) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 8926167068) (lf 1335429) (lf 1335429)) (node (lf 12416524455) (lf 125352782102556) (lf 12416524455) (lf 12416524455)) (node (lf 132505178579145) (lf 16643981396) (lf 132505178579145) (lf 132505178579145)) (node (lf 958515) (lf 81373255860236) (lf 958515) (lf 958515))) (node (node (lf 11476885643) (lf 1089590) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025196665124454420) (lf 1035926877187260468) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103972048137830297449857048) (lf 9298276031209849946212) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1121531563521933496) (lf 7674539170375017906196) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 98966046916740) (lf 1035945571099918422) (lf 98966046916740) (lf 98966046916740)) (node (lf 13356277955) (lf 963882476215304246) (lf 13356277955) (lf 13356277955)) (node (lf 134705812644005) (lf 1022408384944848918) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260709) (lf 7231862355198526914592) (lf 3260709) (lf 3260709))) (node (node (lf 1237135) (lf 5637586972) (lf 1237135) (lf 1237135)) (node (lf 44535388872717) (lf 1026943867054456890) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941731) (lf 138003608895536) (lf 1941731) (lf 1941731)) (node (lf 3514795) (lf 990906279579484216) (lf 3514795) (lf 3514795)))) (node (node (node (lf 565253) (lf 138547391594524) (lf 565253) (lf 565253)) (node (lf 12685025445) (lf 98964502642734) (lf 12685025445) (lf 12685025445)) (node (lf 14430134467) (lf 138546921832532) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 7674638245168773726220) (lf 2056403) (lf 2056403))) (node (node (lf 1187857) (lf 112155286781957) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 113261777895476) (lf 65424633159703) (lf 65424633159703)) (node (lf 15034196172) (lf 1022408384273760268) (lf 15034196172) (lf 15034196172)) (node (lf 1139548161054703836) (lf 101165002326036) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5972893719) (lf 16912539772) (lf 5972893719) (lf 5972893719)) (node (lf 1026930679425286276) (lf 117656200593462) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143297191) (lf 1022431474957811738) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424565) (lf 7674728328156437577760) (lf 3424565) (lf 3424565))) (node (node (lf 15100813457) (lf 8456192028) (lf 15100813457) (lf 15100813457)) (node (lf 8117504253868195217548) (lf 1135019264605585484) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389533805) (lf 972880880249536572) (lf 8389533805) (lf 8389533805)) (node (lf 3506539) (lf 14899707964) (lf 3506539) (lf 3506539)))) (node (node (node (lf 335879) (lf 138546786975749) (lf 335879) (lf 335879)) (node (lf 11142328842320922066958) (lf 688174) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12618104419557713788998) (lf 1117010363788755030) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7852433461) (lf 7305586271203111387150) (lf 7852433461) (lf 7852433461))) (node (node (lf 11879456909) (lf 1008918475777507404) (lf 11879456909) (lf 11879456909)) (node (lf 136901614280873) (lf 963869284760207412) (lf 136901614280873) (lf 136901614280873)) (node (lf 1585320401054597152) (lf 1022413881966198798) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211529) (lf 90170020102166) (lf 3211529) (lf 3211529))) (node (node (lf 14564139161) (lf 1135032459349426276) (lf 14564139161) (lf 14564139161)) (node (lf 8486430125394151096454) (lf 1135039055815114806) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642281) (lf 124809335013408) (lf 66528037642281) (lf 66528037642281)) (node (lf 3350935) (lf 990888686051000356) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414891845003001860) (lf 1135020364117164060) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 122609439695047) (lf 13825114190) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584211047) (lf 16845946950) (lf 7584211047) (lf 7584211047)) (node (lf 3539321) (lf 127556637229126) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1384593) (lf 1026919680013271092) (lf 1384593) (lf 1384593)) (node (lf 3959873587) (lf 1032238) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571222) (lf 138554572243056) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798647) (lf 103363622961166) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 125353386082388) (lf 10403111059) (lf 10403111059)) (node (lf 16980091061) (lf 1026919679543509044) (lf 16980091061) (lf 16980091061)) (node (lf 827491) (lf 1022407285298987028) (lf 827491) (lf 827491)) (node (lf 3277077) (lf 87971265249306) (lf 3277077) (lf 3277077))) (node (node (lf 10805797015) (lf 123151745138716) (lf 10805797015) (lf 10805797015)) (node (lf 14027399367) (lf 131948912214074) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052579048063176) (lf 1022413883576811558) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3342673) (lf 990906278371524646) (lf 3342673) (lf 3342673))) (node (node (lf 1035920284480454790) (lf 117656200593436) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 53331750395921) (lf 9150611994532729618510) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488510992464) (lf 2056412) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3539327))))) (node (node (node (node (node (lf 548869) (lf 138547391594503) (lf 548869) (lf 548869)) (node (lf 3288670247) (lf 16643981340) (lf 3288670247) (lf 3288670247)) (node (lf 101553901350691461164236816) (lf 1117005965742243918) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057660081) (lf 5903597691702104670220) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7379454317793767374980) (lf 1116991672560844852) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 98968060313746) (lf 1117018059967332398) (lf 98968060313746) (lf 98968060313746)) (node (lf 53332287348821) (lf 8855464099248444571744) (lf 53332287348821) (lf 53332287348821)) (node (lf 2039929) (lf 990910674807488526) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 136348368306260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515697) (lf 9298239976024551850036) (lf 1515697) (lf 1515697)) (node (lf 1892579) (lf 1022431474555158548) (lf 1892579) (lf 1892579)) (node (lf 3227927) (lf 101165404979226) (lf 3227927) (lf 3227927))) (node (node (lf 1319063) (lf 98961684070428) (lf 1319063) (lf 1319063)) (node (lf 15638012101) (lf 1008923970718318650) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052578913616040) (lf 1022435873809694758) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3424599) (lf 8560118009296671146032) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1204363) (lf 1105948) (lf 1204363) (lf 1204363)) (node (lf 12416589993) (lf 1135039055815114780) (lf 12416589993) (lf 12416589993)) (node (lf 132506252353681) (lf 123153758814292) (lf 132506252353681) (lf 132506252353681)) (node (lf 111830139851395718072385586) (lf 84671790792716) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81000833945388945089052676) (lf 126452897726518) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702591025317) (lf 98961684119604) (lf 134702591025317) (lf 134702591025317)) (node (lf 136903762043033) (lf 9298276032309361573990) (lf 136903762043033) (lf 136903762043033)) (node (lf 1024123) (lf 6936696429023057936404) (lf 1024123) (lf 1024123))) (node (node (lf 10256777027746147745798) (lf 1135024762163740677) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8338874188302428700867) (lf 13825065014) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8707908163813707907236) (lf 124809334931478) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309863) (lf 91270202834976) (lf 3309863) (lf 3309863))) (node (node (lf 1318945) (lf 136347495350300) (lf 1318945) (lf 1318945)) (node (lf 12249124497688531337228) (lf 1080989262411497530) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056431) (lf 1022424879901212728) (lf 2056431) (lf 2056431)) (node (lf 3506533) (lf 14765457464) (lf 3506533) (lf 3506533)))) (node (node (node (lf 122887) (lf 9060139054) (lf 122887) (lf 122887)) (node (lf 12684927117) (lf 113254932627502) (lf 12684927117) (lf 12684927117)) (node (lf 12544308436063486623812) (lf 136353804124246) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9224480056518695862450) (lf 990899679556829196) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214731789) (lf 123151745236997) (lf 2214731789) (lf 2214731789)) (node (lf 31339772813353) (lf 12080283700) (lf 31339772813353) (lf 31339772813353)) (node (lf 123710025162959) (lf 1022435872064864268) (lf 123710025162959) (lf 123710025162959)) (node (lf 1720444884832141422) (lf 108861583835156) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 5972959257) (lf 1026943869403299936) (lf 5972959257) (lf 5972959257)) (node (lf 47834057990211) (lf 16643981366) (lf 47834057990211) (lf 47834057990211)) (node (lf 9076870067985174806694) (lf 15234973722) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424567) (lf 108862389141536) (lf 3424567) (lf 3424567))) (node (node (lf 2617548835) (lf 1080976068271767580) (lf 2617548835) (lf 2617548835)) (node (lf 1695823) (lf 138552156323916) (lf 1695823) (lf 1695823)) (node (lf 16175177957) (lf 15235252284) (lf 16175177957) (lf 16175177957)) (node (lf 3482023) (lf 108864805060676) (lf 3482023) (lf 3482023)))) (node (node (node (lf 335897) (lf 98959939239941) (lf 335897) (lf 335897)) (node (lf 11216124826914795094032) (lf 8456405038) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441748167) (lf 138553498501216) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549813) (lf 990879888481452046) (lf 16980549813) (lf 16980549813))) (node (node (lf 7674638256168252850316) (lf 13825064965) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11585104750433446281258) (lf 136351522422836) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 123710025179297) (lf 124809334865934) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195149) (lf 107762206408726) (lf 3195149) (lf 3195149))) (node (node (lf 10403070090) (lf 1135039055815114757) (lf 10403070090) (lf 10403070090)) (node (lf 4899528773) (lf 1008918473160097850) (lf 4899528773) (lf 4899528773)) (node (lf 136904835916005) (lf 16845635616) (lf 136904835916005) (lf 136904835916005)) (node (lf 3162439) (lf 101166076067876) (lf 3162439) (lf 3162439))) (node (node (lf 15369412773) (lf 125351037141020) (lf 15369412773) (lf 15369412773)) (node (lf 8781587041621250719886) (lf 8486466157483194499150) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449927759) (lf 15235416144) (lf 7449927759) (lf 7449927759)) (node (lf 3416479) (lf 14765719640) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 8925921308) (lf 548875) (lf 548875)) (node (lf 3825541157) (lf 1080987063388209180) (lf 3825541157) (lf 3825541157)) (node (lf 114912858316945) (lf 1080981565829988436) (lf 114912858316945) (lf 114912858316945)) (node (lf 8892402629997261095088) (lf 5682263784414951669772) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5033385995) (lf 98964502642695) (lf 5033385995) (lf 5033385995)) (node (lf 33538930286613) (lf 1135039055815114798) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526963769429) (lf 1080987064327864416) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466033208) (lf 14899331086) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 83417800140907063963435012) (lf 138547525812308) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685090977) (lf 1135006070600597556) (lf 12685090977) (lf 12685090977)) (node (lf 57731139018789) (lf 1044959918052671508) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195163) (lf 114359544709146) (lf 3195163) (lf 3195163))) (node (node (lf 1826977) (lf 1080962874132037660) (lf 1826977) (lf 1826977)) (node (lf 5302231115) (lf 15033172026) (lf 5302231115) (lf 5302231115)) (node (lf 892971) (lf 15235072038) (lf 892971) (lf 892971)) (node (lf 3227993) (lf 107763951239216) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597587) (lf 125353386082332) (lf 1597587) (lf 1597587)) (node (lf 3959808043) (lf 138546921832476) (lf 3959808043) (lf 3959808043)) (node (lf 8855446076609906966672) (lf 1080990361923141716) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007251) (lf 990879888347234316) (lf 2007251) (lf 2007251))) (node (node (lf 918813498284261508) (lf 136347495350277) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857885867424759972) (lf 98964502691892) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008925627905540248) (lf 1135039055949430896) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2072701) (lf 7231862348601457147924) (lf 2072701) (lf 2072701))) (node (node (lf 14429659287) (lf 16107044869) (lf 14429659287) (lf 14429659287)) (node (lf 97926090784102505085681668) (lf 123151745450038) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 1044959918186889238) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457327) (lf 6936804522011184791584) (lf 3457327) (lf 3457327))) (node (node (lf 10625756950164750401552) (lf 113254932627484) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 130306155323589) (lf 131949851967546) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859755) (lf 138003474743352) (lf 1859755) (lf 1859755)) (node (lf 3424615) (lf 999913479102660668) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1171591) (lf 5637521413) (lf 1171591) (lf 1171591)) (node (lf 1062946280492531852) (lf 8456192046) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 12544308434414017740820) (lf 8855446079352376918102) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121131093) (lf 118756651761676) (lf 8121131093) (lf 8121131093))) (node (node (lf 5436088337) (lf 131948912001029) (lf 5436088337) (lf 5436088337)) (node (lf 11511025036863824265240) (lf 1135006070466052148) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123160269340878) (lf 1044959917515800588) (lf 123160269340878) (lf 123160269340878)) (node (lf 3162371) (lf 14899380244) (lf 3162371) (lf 3162371))) (node (node (lf 12416393367) (lf 1035953267547095140) (lf 12416393367) (lf 12416393367)) (node (lf 118211393167559) (lf 1135030259721961526) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273498665) (lf 1022413883174158368) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277113) (lf 118757993938976) (lf 3277113) (lf 3277113))) (node (node (lf 11476983971) (lf 113255335444508) (lf 11476983971) (lf 11476983971)) (node (lf 114912858300615) (lf 1026932873683042380) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484325) (lf 15235317828) (lf 16980484325) (lf 16980484325)) (node (lf 3506547) (lf 990910678431367236) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1187975) (lf 98961684070405) (lf 1187975) (lf 1187975)) (node (lf 1450129) (lf 1135024762163740718) (lf 1450129) (lf 1450129)) (node (lf 119311441649815) (lf 138553766936676) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 91268994875406) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 113258758389838) (lf 1812127763) (lf 1812127763)) (node (lf 11585104749883086422042) (lf 8855446060660679245876) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709890896033) (lf 9530269710) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211535) (lf 114359276273686) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 1135043454599921784) (lf 15944730714125) (lf 15944730714125)) (node (lf 5436416069) (lf 13825065018) (lf 5436416069) (lf 5436416069)) (node (lf 136904835915977) (lf 1022420480512458788) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457357) (lf 14765293604) (lf 3457357) (lf 3457357))) (node (node (lf 56628540203047) (lf 138546787287068) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712209) (lf 126457662455886) (lf 1712209) (lf 1712209)) (node (lf 7449731119) (lf 14496325720) (lf 7449731119) (lf 7449731119)) (node (lf 3539325) (lf 15571075176) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 112155286536197) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 1080989262411497500) (lf 7046897705) (lf 7046897705)) (node (lf 123709085573265) (lf 15033172052) (lf 123709085573265) (lf 123709085573265)) (node (lf 974965) (lf 7231790286609372577804) (lf 974965) (lf 974965))) (node (node (lf 13624254603) (lf 113258757996598) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337380) (lf 98961684086836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103971162662587912732344344) (lf 1035953267077333092) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905641107641) (lf 82473304375316) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 810731505810817156) (lf 1008923973335646294) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1597507) (lf 131948912001078) (lf 1597507) (lf 1597507)) (node (lf 107598678058756990325784612) (lf 1022401787874983958) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3277089) (lf 127553684439066) (lf 3277089) (lf 3277089))) (node (node (lf 1269903) (lf 3892756508) (lf 1269903) (lf 1269903)) (node (lf 13893198019) (lf 16643981370) (lf 13893198019) (lf 13893198019)) (node (lf 614443) (lf 124809335144496) (lf 614443) (lf 614443)) (node (lf 3408225) (lf 14899609648) (lf 3408225) (lf 3408225)))) (node (node (node (lf 106501) (lf 136348368306204) (lf 106501) (lf 106501)) (node (lf 11879669901) (lf 1008905279020367918) (lf 11879669901) (lf 11879669901)) (node (lf 5839167571) (lf 131949851967572) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 90169349013516) (lf 2023635) (lf 2023635))) (node (node (lf 9961593105863934074886) (lf 8456159237) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 9002857885867424645268) (lf 9298077846437966217268) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1117015867454455960) (lf 1022401787203895308) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1711436586065690684) (lf 91269397528596) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1677910037) (lf 16912449541) (lf 1677910037) (lf 1677910037)) (node (lf 125907840344261) (lf 1008923970718318646) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777095) (lf 1022418280818081818) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309873) (lf 7674692299359418548256) (lf 3309873) (lf 3309873))) (node (node (lf 1319065) (lf 131948912001052) (lf 1319065) (lf 1319065)) (node (lf 121509793800333) (lf 9298086866831360507980) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023323630321834) (lf 15235219512) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3309929) (lf 118759872987196) (lf 3309929) (lf 3309929)))) (node (node (node (lf 57349) (lf 1105966) (lf 57349) (lf 57349)) (node (lf 26941189316623) (lf 13825065006) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106488855) (lf 9150621006130030886998) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 127552744914956) (lf 8389566517) (lf 8389566517))) (node (node (lf 11879456911) (lf 138547525812282) (lf 11879456911) (lf 11879456911)) (node (lf 12416622761) (lf 8855401024664405458996) (lf 12416622761) (lf 12416622761)) (node (lf 193520556769312) (lf 1022405085873045518) (lf 193520556769312) (lf 193520556769312)) (node (lf 3514795) (lf 7305631311597431685142) (lf 3514795) (lf 3514795))) (node (node (lf 14563877013) (lf 1117018060839911524) (lf 14563877013) (lf 14563877013)) (node (lf 127008023044291) (lf 1117019159478976566) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738633) (lf 1022425977802244128) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440955) (lf 127554087092256) (lf 3440955) (lf 3440955))) (node (node (lf 55528894308389) (lf 1026933971449659420) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912858267791) (lf 1117004866230616140) (lf 114912858267791) (lf 114912858267791)) (node (lf 2072813) (lf 124809469542470) (lf 2072813) (lf 2072813)) (node (lf 3408249) (lf 114362497499206) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1253509) (lf 12080685108) (lf 1253509) (lf 1253509)) (node (lf 16174686353) (lf 16107044910) (lf 16174686353) (lf 16174686353)) (node (lf 135804116066455) (lf 138553901154406) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 7674674275065304383502) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094675) (lf 123151745449991) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860061) (lf 8855464075059188760628) (lf 68723570860061) (lf 68723570860061)) (node (lf 1013431976714698912) (lf 1022399588717477908) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326223) (lf 6936696432321592819738) (lf 3326223) (lf 3326223))) (node (node (lf 33537319477269) (lf 3624255516) (lf 33537319477269) (lf 33537319477269)) (node (lf 7047094345) (lf 688186) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899561) (lf 1044959919126413348) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244369) (lf 8560118003799113007142) (lf 3244369) (lf 3244369))) (node (node (lf 127004935774371) (lf 1035945568885194780) (lf 127004935774371) (lf 127004935774371)) (node (lf 62128917192783) (lf 13825458254) (lf 62128917192783) (lf 62128917192783)) (node (lf 131957436235982) (lf 127558584336488) (lf 131957436235982) (lf 131957436235982)) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 5637373959) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 1080990361923141660) (lf 15637749927) (lf 15637749927)) (node (lf 132506252353741) (lf 16912449620) (lf 132506252353741) (lf 132506252353741)) (node (lf 974947) (lf 82472767504396) (lf 974947) (lf 974947))) (node (node (lf 13624369291) (lf 1105974) (lf 13624369291) (lf 13624369291)) (node (lf 101716973740181) (lf 1080962874132054068) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622509769) (lf 1117018060370149476) (lf 123709622509769) (lf 123709622509769)) (node (lf 1121531563521802424) (lf 990876590349172756) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 98966248267908) (lf 1080981567373705302) (lf 98966248267908) (lf 98966248267908)) (node (lf 13624713411) (lf 13690830902) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 1022418280549646358) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309861) (lf 90170691190816) (lf 3309861) (lf 3309861))) (node (node (lf 14966513807) (lf 117653515976732) (lf 14966513807) (lf 14966513807)) (node (lf 12249124497688531386436) (lf 1035951066443415610) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056429) (lf 1044959919931719728) (lf 2056429) (lf 2056429)) (node (lf 3375461) (lf 114361557975096) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1155205) (lf 138547525812252) (lf 1155205) (lf 1155205)) (node (lf 11879620749) (lf 117653515976750) (lf 11879620749) (lf 11879620749)) (node (lf 14430134419) (lf 123159664394326) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 96766418878476) (lf 2056371) (lf 2056371))) (node (node (lf 1140973581) (lf 113258757996602) (lf 1140973581) (lf 1140973581)) (node (lf 11437512781245968695334) (lf 8855364995867386429492) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 16913268957) (lf 1022418279878557708) (lf 16913268957) (lf 16913268957)) (node (lf 1139548161054703804) (lf 7674692292762348781588) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 2214797333) (lf 1032197) (lf 2214797333) (lf 2214797333)) (node (lf 1026932878448541828) (lf 15033172022) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805189808295) (lf 1022435873004388378) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473717) (lf 990899680899006496) (lf 3473717) (lf 3473717))) (node (node (lf 1843361) (lf 927853678659469340) (lf 1843361) (lf 1843361)) (node (lf 8707800064226900869260) (lf 112158642438220) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194637) (lf 1022435875286089788) (lf 7584194637) (lf 7584194637)) (node (lf 3285391) (lf 127555966140476) (lf 3285391) (lf 3285391)))) (node (node (node (lf 598023) (lf 138547391594542) (lf 598023) (lf 598023)) (node (lf 1450033) (lf 125351037141038) (lf 1450033) (lf 1450033)) (node (lf 12618104419557713788950) (lf 1135024762298269782) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980582645) (lf 82472901722126) (lf 16980582645) (lf 16980582645))) (node (node (lf 14026940557) (lf 1117004865827602437) (lf 14026940557) (lf 14026940557)) (node (lf 136901614280857) (lf 123157382692916) (lf 136901614280857) (lf 136901614280857)) (node (lf 123710025212121) (lf 1022418280012775438) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227913) (lf 96767089967126) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 125353252077668) (lf 1269787) (lf 1269787)) (node (lf 8486466154191170060422) (lf 131949851967542) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807456308923179341512744) (lf 124809469231136) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3547567) (lf 8560081973902582349860) (lf 3547567) (lf 3547567))) (node (node (lf 10773348927599102173188) (lf 113258154016796) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 122609439662223) (lf 1135020364117213262) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523751535) (lf 1022435876628267088) (lf 8523751535) (lf 8523751535)) (node (lf 3187075) (lf 8560262142076933308496) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1646737) (lf 1026919677798285319) (lf 1646737) (lf 1646737)) (node (lf 3691405347) (lf 1026943867054456878) (lf 3691405347) (lf 3691405347)) (node (lf 9076770979996205891734) (lf 16107159664) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 107761669537806) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 126452763508820) (lf 12013723795) (lf 12013723795)) (node (lf 2072765) (lf 8855473082258443518004) (lf 2072765) (lf 2072765)) (node (lf 843875) (lf 1022408384810631188) (lf 843875) (lf 843875)) (node (lf 3293461) (lf 90170288537626) (lf 3293461) (lf 3293461))) (node (node (lf 10805797007) (lf 136347495284764) (lf 10805797007) (lf 10805797007)) (node (lf 14564270279) (lf 136347495596090) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052579048063144) (lf 1022418281623388198) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3342675) (lf 122060555993126) (lf 3342675) (lf 3342675))) (node (node (lf 126455112851590) (lf 15033171996) (lf 126455112851590) (lf 126455112851590)) (node (lf 62128917192777) (lf 9298185947122674466894) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992432) (lf 127558584352872) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 8925708295))))) (node (node (node (node (node (lf 90119) (lf 8925855772) (lf 90119) (lf 90119)) (node (lf 3825541159) (lf 16912449564) (lf 3825541159) (lf 3825541159)) (node (lf 114912858317001) (lf 14362001492) (lf 114912858317001) (lf 114912858317001)) (node (lf 132506789224625) (lf 6493893502061884063756) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1006739467) (lf 1116991671687872519) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 1135032458745249838) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 9298185957018279116896) (lf 66526426882133) (lf 66526426882133)) (node (lf 66527500640313) (lf 118756785979406) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 46731190509587) (lf 136347495596039) (lf 46731190509587) (lf 46731190509587)) (node (lf 1515681) (lf 1080962875072053300) (lf 1515681) (lf 1515681)) (node (lf 1859779) (lf 1022435872601735188) (lf 1859779) (lf 1859779)) (node (lf 3277079) (lf 7674692296060883664922) (lf 3277079) (lf 3277079))) (node (node (lf 14966595735) (lf 12080021532) (lf 14966595735) (lf 14966595735)) (node (lf 14564335817) (lf 1080981565829988410) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 124809469280294) (lf 909421) (lf 909421)) (node (lf 3473751) (lf 101166881374256) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1335435) (lf 123151744991237) (lf 1335435) (lf 1335435)) (node (lf 15637815465) (lf 131949851967516) (lf 15637815465) (lf 15637815465)) (node (lf 8855446076609906966728) (lf 1080989262411497556) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2023669) (lf 6493974566855176880140) (lf 2023669) (lf 2023669))) (node (node (lf 9887797112474236461060) (lf 131948911968261) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 134702591025301) (lf 12080070708) (lf 134702591025301) (lf 134702591025301)) (node (lf 136904298930377) (lf 1117019159881777254) (lf 136904298930377) (lf 136904298930377)) (node (lf 1040507) (lf 7674566191972782178324) (lf 1040507) (lf 1040507))) (node (node (lf 84023517546404981246148614) (lf 15301640197) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1613893) (lf 1135020364117164086) (lf 1613893) (lf 1613893)) (node (lf 9003056068993060733092) (lf 138003474464790) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359023) (lf 7674638256163890004000) (lf 3359023) (lf 3359023))) (node (node (lf 53328528777241) (lf 138546787041308) (lf 53328528777241) (lf 53328528777241)) (node (lf 114912724082829) (lf 1117018059967332410) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958091) (lf 1022425979412856888) (lf 1958091) (lf 1958091)) (node (lf 3539301) (lf 14899675192) (lf 3539301) (lf 3539301)))) (node (node (node (lf 188423) (lf 8925954094) (lf 188423) (lf 188423)) (node (lf 15906349197) (lf 475182) (lf 15906349197) (lf 15906349197)) (node (lf 12544182333624451366932) (lf 138552827412566) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007157) (lf 990900779068473356) (lf 2007157) (lf 2007157))) (node (node (lf 3288473613) (lf 125351036928005) (lf 3288473613) (lf 3288473613)) (node (lf 66524279136309) (lf 1008905279020630068) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101321431) (lf 124809334849548) (lf 15101321431) (lf 15101321431)) (node (lf 210015244730486) (lf 114359142055956) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 5973155865) (lf 1035951068658057312) (lf 5973155865) (lf 5973155865)) (node (lf 56630687948871) (lf 16912449590) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 16845586458) (lf 1908841) (lf 1908841)) (node (lf 3473719) (lf 8560226086891635212320) (lf 3473719) (lf 3473719))) (node (node (lf 11208532131) (lf 1117004865827602460) (lf 11208532131) (lf 11208532131)) (node (lf 44535523106831) (lf 13691240524) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980517101) (lf 12617474108) (lf 16980517101) (lf 16980517101)) (node (lf 3359091) (lf 7969930296323065118788) (lf 3359091) (lf 3359091)))) (node (node (node (lf 598057) (lf 98964972453940) (lf 598057) (lf 598057)) (node (lf 1369155862660448272) (lf 14362001454) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 119311441748119) (lf 15033417824) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443547829) (lf 87970459942926) (lf 16443547829) (lf 16443547829))) (node (node (lf 1204243) (lf 1080977169327194190) (lf 1204243) (lf 1204243)) (node (lf 11585104750433446281242) (lf 138550545711156) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 123710025113761) (lf 124809469083662) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244301) (lf 990900779739562006) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 1135039056419192944) (lf 18143888236565) (lf 18143888236565)) (node (lf 5436416071) (lf 1135019264605519930) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803303) (lf 1022408385884373028) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211591) (lf 103365099356196) (lf 3211591) (lf 3211591))) (node (node (lf 8412526037914533249156) (lf 126450682986524) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8781650092566125297806) (lf 8855401038958056620110) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449927727) (lf 124809335472216) (lf 7449927727) (lf 7449927727)) (node (lf 3441021) (lf 14899937368) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 286739) (lf 9060139036) (lf 286739) (lf 286739)) (node (lf 7046766629) (lf 1135030259721961500) (lf 7046766629) (lf 7046766629)) (node (lf 123709085573321) (lf 1117010363385823316) (lf 123709085573321) (lf 123709085573321)) (node (lf 1085498367919390896) (lf 5903624713299868942348) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 9597722763) (lf 3892756485) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 131949851967534) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426865737) (lf 1117015861346893920) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775456473) (lf 127552879132686) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 83418980732527781374738436) (lf 9060728916) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685025441) (lf 5637619766) (lf 12685025441) (lf 12685025441)) (node (lf 107598678076773038304280644) (lf 9932922900) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178785) (lf 118757591285786) (lf 3178785) (lf 3178785))) (node (node (lf 10403111055) (lf 1116991671687872540) (lf 10403111055) (lf 10403111055)) (node (lf 13893214411) (lf 15301640250) (lf 13893214411) (lf 13893214411)) (node (lf 909411) (lf 16845684774) (lf 909411) (lf 909411)) (node (lf 3277145) (lf 990906279042613296) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597603) (lf 126452897726492) (lf 1597603) (lf 1597603)) (node (lf 1400995) (lf 98959670804526) (lf 1400995) (lf 1400995)) (node (lf 8855446076609906933904) (lf 1135033558256894036) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2007219) (lf 999887087601975308) (lf 2007219) (lf 2007219))) (node (node (lf 1171471) (lf 138546787041285) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 918833285667848244) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1117015867454570648) (lf 1022395190134030348) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1711436586065756268) (lf 990882087907393556) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14429642899) (lf 16107217008) (lf 14429642899) (lf 14429642899)) (node (lf 97926681079912863791333380) (lf 131948912214070) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 15234940950) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211569) (lf 990893083829141536) (lf 3211569) (lf 3211569))) (node (node (lf 1297089471455658008) (lf 5637619740) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 114912724033677) (lf 136347898544186) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056395) (lf 124809469427768) (lf 2056395) (lf 2056395)) (node (lf 3457383) (lf 114361826410556) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1237127) (lf 8926167086) (lf 1237127) (lf 1237127)) (node (lf 1062952877965000844) (lf 13690830894) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 12544308436063486509076) (lf 1008923972731666518) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121131061) (lf 1044956069225103372) (lf 8121131061) (lf 8121131061))) (node (node (lf 5436219409) (lf 131950321729594) (lf 5436219409) (lf 5436219409)) (node (lf 94300641405253634983526424) (lf 98964502904884) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1843297) (lf 15234859020) (lf 1843297) (lf 1843297)) (node (lf 3260675) (lf 127553281785876) (lf 3260675) (lf 3260675))) (node (node (lf 14563877015) (lf 1035953267681312868) (lf 14563877015) (lf 14563877015)) (node (lf 127008023060679) (lf 123153758814262) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642343) (lf 1022418281220735008) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309881) (lf 122060555943968) (lf 3309881) (lf 3309881))) (node (node (lf 12013854883) (lf 963883575726948380) (lf 12013854883) (lf 12013854883)) (node (lf 114912858300559) (lf 9298194953222417596492) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906676941) (lf 1022431477910601798) (lf 15906676941) (lf 15906676941)) (node (lf 3539315) (lf 8560262135479863541828) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1253511) (lf 98964972666932) (lf 1253511) (lf 1253511)) (node (lf 1974449) (lf 117656200593454) (lf 1974449) (lf 1974449)) (node (lf 135804250415255) (lf 15301853284) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147479) (lf 7674638246268285353998) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570224147) (lf 117653516222471) (lf 5570224147) (lf 5570224147)) (node (lf 1548349) (lf 9298167918430513791028) (lf 1548349) (lf 1548349)) (node (lf 123709622460577) (lf 15234875406) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244303) (lf 122060555862038) (lf 3244303) (lf 3244303))) (node (node (lf 33537051025429) (lf 138546921832453) (lf 33537051025429) (lf 33537051025429)) (node (lf 5973286981) (lf 1135020364117164090) (lf 5973286981) (lf 5973286981)) (node (lf 136904835915945) (lf 1022425978070679588) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490125) (lf 14899511332) (lf 3490125) (lf 3490125))) (node (node (lf 88858040197222780681601030) (lf 8456405020) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 53331750412365) (lf 131955220676686) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194343) (lf 15235481688) (lf 16175194343) (lf 16175194343)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 112159246352412) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 1117018059967332380) (lf 11342766245) (lf 11342766245)) (node (lf 132505178595473) (lf 15301640276) (lf 132505178595473) (lf 132505178595473)) (node (lf 958563) (lf 990873291277369356) (lf 958563) (lf 958563))) (node (node (lf 10403045515) (lf 5637586949) (lf 10403045515) (lf 10403045515)) (node (lf 93091568025198314593337364) (lf 12080037940) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103972048106303450790821912) (lf 9298240002412830916708) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136904835801273) (lf 5903651739295679725588) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 83572884127876) (lf 1026938369496236039) (lf 83572884127876) (lf 83572884127876)) (node (lf 4765294659) (lf 136347495383094) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 1022405086409916438) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178789) (lf 6789140497428692369440) (lf 3178789) (lf 3178789))) (node (node (lf 14966546575) (lf 112155286749212) (lf 14966546575) (lf 14966546575)) (node (lf 13893197963) (lf 16912449594) (lf 13893197963) (lf 13893197963)) (node (lf 109412288176133264657432618) (lf 138003474677808) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3440993) (lf 103366441533496) (lf 3440993) (lf 3440993)))) (node (node (node (lf 172037) (lf 136347495137287) (lf 172037) (lf 172037)) (node (lf 11476967565) (lf 1026919677798285358) (lf 11476967565) (lf 11476967565)) (node (lf 5839151171) (lf 1135043453861691476) (lf 5839151171) (lf 5839151171)) (node (lf 2023603) (lf 990883186882166796) (lf 2023603) (lf 2023603))) (node (node (lf 13892722831) (lf 8456159239) (lf 13892722831) (lf 13892722831)) (node (lf 31339772698647) (lf 918833288486420532) (lf 31339772698647) (lf 31339772698647)) (node (lf 139103322218701) (lf 1022405085738827788) (lf 139103322218701) (lf 139103322218701)) (node (lf 14020088513050675347516) (lf 96766955749396) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214797335) (lf 16912523388) (lf 2214797335) (lf 2214797335)) (node (lf 918844288368394372) (lf 1035945568885194806) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777063) (lf 1022420479841370138) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375413) (lf 990895282852429856) (lf 3375413) (lf 3375413))) (node (node (lf 15100813465) (lf 136347495383068) (lf 15100813465) (lf 15100813465)) (node (lf 130306960629901) (lf 963882476215369804) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941613) (lf 16845832248) (lf 1941613) (lf 1941613)) (node (lf 3359083) (lf 14765490236) (lf 3359083) (lf 3359083)))) (node (node (node (lf 139271) (lf 125353251864622) (lf 139271) (lf 139271)) (node (lf 11142328842871013457958) (lf 113258154016814) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 47834326425623) (lf 9150666042126304673878) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852564565) (lf 81373390077966) (lf 7852564565) (lf 7852564565))) (node (node (lf 14026940559) (lf 8926511162) (lf 14026940559) (lf 14026940559)) (node (lf 12416622745) (lf 9150548929844295155764) (lf 12416622745) (lf 12416622745)) (node (lf 193520556703776) (lf 1022407284896333838) (lf 193520556703776) (lf 193520556703776)) (node (lf 3383707) (lf 990879889018322966) (lf 3383707) (lf 3383707))) (node (node (lf 12416458905) (lf 1117018059967332359) (lf 12416458905) (lf 12416458905)) (node (lf 127008023109831) (lf 1135033558256894006) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738601) (lf 1022431475360464928) (lf 66527500738601) (lf 66527500738601)) (node (lf 3473723) (lf 91270471270436) (lf 3473723) (lf 3473723))) (node (node (lf 10773132748219717271556) (lf 1035941170838618140) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 122609573945487) (lf 1135019264740130892) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941709) (lf 1044959921408114758) (lf 1941709) (lf 1941709)) (node (lf 3424633) (lf 14765572166) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1384581) (lf 1008905279020367877) (lf 1384581) (lf 1384581)) (node (lf 3691421747) (lf 16643981358) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 15436071014) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800631) (lf 101164599672846) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 125353251864660) (lf 12013707411) (lf 12013707411)) (node (lf 68723570810909) (lf 9150611980239078457396) (lf 68723570810909) (lf 68723570810909)) (node (lf 1013431976446263456) (lf 1022401787740766228) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195157) (lf 7674566195271317061658) (lf 3195157) (lf 3195157))) (node (node (lf 33537319477261) (lf 5637521436) (lf 33537319477261) (lf 33537319477261)) (node (lf 7047159881) (lf 123151745450042) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803273) (lf 15235055652) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260753) (lf 101166210285606) (lf 3260753) (lf 3260753))) (node (node (lf 92370185240710) (lf 1080981565829988380) (lf 92370185240710) (lf 92370185240710)) (node (lf 53331750412305) (lf 8412724217184495861838) (lf 53331750412305) (lf 53331750412305)) (node (lf 1974385) (lf 1802339) (lf 1974385) (lf 1974385)) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 9060384796) (lf 1204359) (lf 1204359)) (node (lf 11879653541) (lf 1117019159478976540) (lf 11879653541) (lf 11879653541)) (node (lf 123709085556881) (lf 1032276) (lf 123709085556881) (lf 123709085556881)) (node (lf 974899) (lf 5903651734897633214476) (lf 974899) (lf 974899))) (node (node (lf 7453250302387237781643) (lf 123154362794038) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447589) (lf 1135006070465806388) (lf 103916265447589) (lf 103916265447589)) (node (lf 136904298930391) (lf 1135032458879664228) (lf 136904298930391) (lf 136904298930391)) (node (lf 9187586568371679461560) (lf 84672327663636) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1237015) (lf 1117010363385823237) (lf 1237015) (lf 1237015)) (node (lf 14161584323) (lf 1135019264605519926) (lf 14161584323) (lf 14161584323)) (node (lf 134705543946405) (lf 1022425977131155478) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162407) (lf 6789149504627947126816) (lf 3162407) (lf 3162407))) (node (node (lf 1826967) (lf 442396) (lf 1826967) (lf 1826967)) (node (lf 12248998395249496195084) (lf 1080987063388209210) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1941707) (lf 15235153968) (lf 1941707) (lf 1941707)) (node (lf 3391845) (lf 990910677626060856) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1220741) (lf 9060728860) (lf 1220741) (lf 1220741)) (node (lf 15906250917) (lf 442414) (lf 15906250917) (lf 15906250917)) (node (lf 48933972369477) (lf 125358687682646) (lf 48933972369477) (lf 48933972369477)) (node (lf 1859795) (lf 101164465455116) (lf 1859795) (lf 1859795))) (node (node (lf 2214731791) (lf 8926167098) (lf 2214731791) (lf 2214731791)) (node (lf 11437512781245968695318) (lf 9150512901047276126260) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 138553499295948) (lf 1022420478901846028) (lf 138553499295948) (lf 138553499295948)) (node (lf 1139548160517701820) (lf 103364025614356) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3825410069) (lf 1089662) (lf 3825410069) (lf 3825410069)) (node (lf 1026932878649892996) (lf 15301640246) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870068535266394310) (lf 124809334964250) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506485) (lf 8560172043696106668064) (lf 3506485) (lf 3506485))) (node (node (lf 15100813465) (lf 112155823800348) (lf 15100813465) (lf 15100813465)) (node (lf 8707854109071898132620) (lf 8412679180088710447180) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501029) (lf 124809335242812) (lf 8389501029) (lf 8389501029)) (node (lf 3375473) (lf 7674737355146901635140) (lf 3375473) (lf 3375473)))) (node (node (node (lf 204817) (lf 8926511150) (lf 204817) (lf 204817)) (node (lf 62125695688745) (lf 131948912214062) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511405016791359471638) (lf 125359358771296) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712114405) (lf 84671925010446) (lf 16712114405) (lf 16712114405))) (node (node (lf 11879587985) (lf 1135019264605519877) (lf 11879587985) (lf 11879587985)) (node (lf 16711622825) (lf 125356405981236) (lf 16711622825) (lf 16711622825)) (node (lf 123710025212113) (lf 1022425976594284558) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260681) (lf 990893083158052886) (lf 3260681) (lf 3260681))) (node (node (lf 32437539397651) (lf 125352782102535) (lf 32437539397651) (lf 32437539397651)) (node (lf 8486466157489772093574) (lf 136347898544182) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108807751456828358694338600) (lf 1044959918857977888) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195205) (lf 96768029491236) (lf 3195205) (lf 3195205))) (node (node (lf 12148056227) (lf 117653516222492) (lf 12148056227) (lf 12148056227)) (node (lf 131405532684431) (lf 113258154065998) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 124809335406672) (lf 7584211023) (lf 7584211023)) (node (lf 3219847) (lf 14765654096) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1384601) (lf 1035926879268028468) (lf 1384601) (lf 1384601)) (node (lf 3959840803) (lf 1080987063388209198) (lf 3959840803) (lf 3959840803)) (node (lf 9076798002144061472918) (lf 138555109113976) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130791) (lf 108861181181966) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 126452897726548) (lf 14161207443) (lf 14161207443)) (node (lf 1548473) (lf 9150620987438333214772) (lf 1548473) (lf 1548473)) (node (lf 811075) (lf 1022418280415428628) (lf 811075) (lf 811075)) (node (lf 3326229) (lf 990883187821690906) (lf 3326229) (lf 3326229))) (node (node (lf 1319067) (lf 8456093724) (lf 1319067) (lf 1319067)) (node (lf 15638012103) (lf 138546787287098) (lf 15638012103) (lf 15638012103)) (node (lf 8855486620552901755048) (lf 1022424878693253158) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375445) (lf 14765309990) (lf 3375445) (lf 3375445))) (node (node (lf 126455045701766) (lf 15301640220) (lf 126455045701766) (lf 126455045701766)) (node (lf 62128917192721) (lf 9150621001731984375886) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074449) (lf 1859806) (lf 132507192074449) (lf 132507192074449)) (lf 9060139013))))))
set_option maxRecDepth 524288 in
private def p23834 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dc00d81f721421a94021852110be215c464894d1ff209bc27e81ed0cf6179c3ab87ad0f8a151c3d7853090bf09dc32a86a5007a01042df885f108e09bc126822b2045217e0358077003607dc850803d0082217c137824d045617ac2df86551c52232a85ec1ed0a61232e83588caa17700f402082ef217309bc1294e298d4a38a24aec62d08ce1a72450c8630d4a010c2908655112222844218ff90b7e1d4242fc0430a42217c4ae472b8e56095a85bc651216b16fc358c6a50d61428628290a0a167151c12e860aa1633d9c75f828f1f2d42be0b68d328d671a943594ff9845a3fe2850c5670cfe1dc284fceab1c6205b477d50998be2104c307504f8ace3bd62f7860a9c531ac43f7d04f0fdd1dce3e287729c43235c714816d1de9235e0b381731c41217e2df86550d4a235c42f822d04f2408e1728751a0461d4224dc443093542561428644a11f1aa411682e4a1171fec8344e0185b20be41554df18b52183a6edc2031b1534ae0348d2b014d36862f884130c111eb601e80410c1616a412647718bde1502290c5030a4116c63d687d90ee1148632f85710a411096212803d008242642d88da10c0e09323d1c7c50f4536862d28da09b6f178c297477783621ddc3de87149b631f4436e80688eeb1dd403444258b4a10946d0c26f0c1d366e034908b03ad363e3d087d90fcd36260d890a10931214e3c487018fba1c02422c4a90109037e0ab80de8f931f943e48624884b426484a84250c6218a4422869d0c0e214c80f4d31a13e1c12429cdf11b4218ec318804f009a01440298d3119e6363c6ed847d04aa1154429449b8936043c3c5c78b0def1f7c37b472f8e5e099a24dc36f093534ae84e86da99d31c4c0d94845908a10962128421211d1bce39a87910de5211634b86070af236dc27190ab009e34ac0268ce91b1236c44228d9a9b1301446c44db7a11e102c700804d00a2013c6db8da11a6233cc6c78845856e095442250ad81d20492700c085094a3802820c1ab0dcb410437250ab895242a62128084a14f19cc33d8b60a14b09e413d8a9e8e8b1f643a247cb8fb21f2c31247398fca1ce23c6c7d10f19428e38786eb8fba1baa850c78d213f1f4438947878cf2116c3c3852ea13b1f7c372509b82b2037e06f8084a133169484bc26f0c15425631885a50c5215dc3049093870e1a62848c6e50fbe1c0a847c4b91bf538062668e00a11b1dfc224494392862514042508b8e321b6a844cffb0e851b7e24d80690dbe1e3a3bac6dd0fa21dd2843c0d7010909d60ad808484e709d413980848f331aa43cc47858fb21e12842c0e30109420e3ae87588e8f1d1c840c7c50f5d414e35490528fdf1fbc3a886c58d4e1b1430f82e4a0ff404c3f0507d8fca1e5282ac4fd20a941ee1a3852e8d7b171c35e5079871e0ee283bc385010941d638a90738dbe01a23a5c7d10e951d3e3c8874ea0e3172430447b98f72165a368c6d10fc51b262f486c88f3319dc36346d58daa1e62823c069208e0b4a393c5dd20b512be25f8fe8895712ac04084ae88ff413c393447988fe18d423c506f8bd6416a836c397072a00c2835c6a70d5e0f24834c6a70ce6178c362453389fa14ca833c5050be60d5c34185448d73194c35c47b7843a085c29141f98a0a14240fc46d78dae1edc2cb46b78d6e165c3f087f10f6d41962e58f3f03f10e4e1c983910061418e82c87f4a0c3141c2848030a0bf19d4361476d8f8a1db282ec4b70ba61afa82dc6770d851d4e2fe87e30fca1f02394cfef0f7d1b4e2ee86c28793413c3f7425b89fa1d4c3ab86d10da61ca43d587b904b614cc1e485968e571cac82cc7d90f59415e17e9020a0ab0d1c29947878f5e1f143c3505384f60b92828c22d04f60bb2361c6a70d85413e3f887e0a09b1f14396504b80a207da824c2d100d2411e3a686df8f7a1b7a317c31b06b514de028853703f10ad60208217038e079a155c2ab0c5e0ad2822c051043207da0d7c13d01d604340d790438dee41063ef8710a07f03140d540f981f203dc322503d807e198408e4f4386d20dcc7a1502f8a720dfc817503b8a0a14ec2da4f4780a60c841c783589e7f086410b824a9e773cec79f836d1e8d40e62e785c90afd0f6e1ed832106b13cee1ba83711e7515f62be903906be0d741e8831b077140e61bc837b077115f61ed857ca06f17cc81ac38f0b6940be028902ea067014410d8084822b03d408a503181ea054c08a502f83f600bc1ae502d86f60f44217502b80a60dfc04250299eaa17e47a45027815a175c12547198fbe1c62003c21700a2071c0fd4001801a001c000806906921b643b2c7dd0ec9409620c8084a0471b5c3f086b6a0431aac2e686630d79407e16f82e1010940761c48084a037194c3538675086a16262c486b70fc21b5c3a887c705ca164c31245898b12163431282e50f961f643aa501981e6046a80bc079095940563b785970daa1eea809c7f10ea110b6353827b0cee0bb47fe86c4884f109c03e842ca0230fbc1c683a0a01f175417e824ea01b174c25d500b8a061482804c7050fa21bba803c2d9055d40161c18698a0073fbc3c94fff8d563ffa800c65d1fe93ffe2ea86bc9ffb1fcc7fdc7e50ea53fe613c82e49fef1aac35e4ff58d5617543604ff3870a160a7f8c31b06f2197c19d4fef8fe21fba2bec32106c115ee2bd80830af9) (q (ReplayFast.packedGroup 6 0x44ce32986b2a263199417d8ff6a25f1634358512d8656145a836d06d0b69431633390c4a2571abc894c3c90d8d449e24f911ca24b0e3c878c5f321e1448e2e78667201543a632f90e8a243023c018511f8cfe446288ec6812231437e32a90de88bb121c22e511b890e111288cc66105b21a7288bc1e50a454456831825aa2271a0c2a047478e8e0af233dc4fd0cf61f2a888c5470a81443e17b86550d65443632486531861442e37087e0a21341d40d55107810601fc25a50078cc2401a882cc8b05ea2e7a881d103160a0bc45d5510385ee0bd45555101843607f287fc0790861116e21a845aa1fb079487dc5d10a5143e6161868c8eeb19d424286c720061352201c775080543de3f986d10d5d43d62df86510d5d43ce0ef824aa1d319fc87450f186ae0f82877c5650d310c7e18f8336a1db0b6434d47958f2a1e4c875c6d11fde1abc2c386c2a1d31594872c53f0a8616643db90e52095439e1e486b0a1cb071c29150e386360d62813d0270fd542f625b90bc8adb129c2b68698a1c3087482550df85ee1ac286ec6532115436e196876300d1116e243845aa1b3173433186baa1af0df41bf8698a1ab3d347a284551db10cd62e78335201542fe2e690bea1a71b443ea46b7871a1ada868c41509ed433e114857ea19b192c2a5868aa197175485650c982a6046239acf551e9a1a1c79942658db61cd413248d78b82235a863c409096e13d2862c1e50559430e09390c18e021b3a85fc663201542f62e986baa17310241c783e0a16711143c187a4a15b0bf47fb50ab89761aea845c5c30d5d41ee2e98ff6a0cb122c7f350278daa134a35bc6a5045a0bd435b4ff9842241226dbc2270afd1f9613687e49a571934246868892bb1cd413348d78656143a3f8c48b0d110bb611682ec87c7169c1f147e584d202123efc31b06b91f760a190488fb31b3436747d7890e1a223e8c0351a55162635285888f0f13f43c347cf884642aa3e6c05120c906be0b381ae8f8f00f481347c58cf241ea2bec0530af914c627e85308bcf1a9c2f347c38c6a25723dec17511ad1eee3548ff88f73011c85647b389fa36da3d4c5cb2171037e11280de85d31aa4174450f89f6143a086c037021914be27e852e83b300e40ec41db8072076a0ebc03903ad0cbe01d832e865b00ec196433180760cc2051c0350145029601a80a4814f00d40534127808e049a092c047024904a602381288247011c0914111806e0442058c045016102ce02280b2816b011405a41f1809207c20f9c04903e507be02481ee83bb00e40ee410f806e043a1a5c04b06950d2602583488d8f1a9c363479f8fca1e7a370c7f10dc11e6e3f887a8802b1ef400a47618f7a1d82391c7bd0e451c6e3de871a8e671ef439946f18f7a1bc23b4c7bd0ed11d763e887b28e431f4439047058fa21c1237cc7d10df11d063ae87408f071e6c3c1476f8f361dba3dac7c50f711e863e287c28f231f643eb473b8fb21cea3c0c7d90f011d6e3ec87a088731d6c21c47638eb61d8a3bdc75b0ef51dae3ad876a8efb1e443da47358f221cd2392c7910e491c763c8871c8ebf1f7c3af470d8fbe1c32366c7dd0d991c7e3ee871e8c4b1f3c31246e38f9a1892370c7c70c49165e3dd859688731df421c40698dc601a236dc6e100d11b6636d80688d9f1b6403440158d9e00523acc7590eba1fec36146c98d4e1b22172c6a905c90bb635482ec85cf1aa417342eb8d520baa357c6a50d5d1ad635286b48a2313ec288451589f61452289c4fb0a25145e27d8516879b014c1e642718b9609c23b8c5050ee11f8e2e487e2884b1aac21246bd8d561af229bc2190a6d41f610b904a8f6f140c3db462f80a618ba82ec6ab20b940c62f4905e87b7014c1ed502f807e40c280cc21d205d045601f811483f701440fd41ff80a207fa1aec05306b90d86029836086b7014c1ad435980a60d621afc05306bd07f602881fc815b00f405641d18a120742192c5070649046e01f811a822f00fc08b40b9809a02e22a2c5050a893fc601f90188263013c0984119807e046208ec03f0239148e28185228a4f140c29345438a0a150a2a0c5050a8114fe282853e83cf01040f3433980860ce219bc043066d0cf6021833c8677010c19d433f80860cfa292c5030a4914a628185288d831aac36046bf8d561afa35dc6ab0d75215e02088568a43171429041f980a207e2398c0431fe11b3636680148dbb01a436e87d10e62099a191c35d0a0e0c8c322409f8c8a041404f5023887610f40184e019e723ebc2688fb4813f16b404f449b828200ec24d409f8b56027c83045318bc614c21e6c3cd06420d6a545c62b0c661a6249bc65f0ae21a62365c05308f1179e2f386730d95232e27d84fd192509c6138841691431a0423d862d0d391a8e2f585e315151a8635086270d452116253884490d7059c0b98e2290cf12a427b485f894a11e242bc0710042079a3f1c5f10816183a20bc5f1082e183a208c5f10aee104430447af85b20aaa3d6c7590eba422a3a8c6a50ea11cb67f7879c80d700fc0208e0100d5096e27e85e70cf642f20fbd07d0fc501ae49b90bb0d4a010c290806b003601dc45081f721421eb4420887b10ce21fc27d85bf045a09ec17281ed0cf6179c3ab825b0f8a1cb443547ad926e42ec3d688a08e5b1cb43d785f104ae42cc29847ad80d6) (ReplayFast.packedGroup 6 0x52c040808306f204c473e802b01f603cc0fd8e5f1cae05ec221890711de1a1c2458e7711ea46fc0de8287035e399a0a5c0ff1d0e012c73f80491cda4064747829d0262052c0a4814d1cae39dc3508687120e248422184851cfa3a2c4a4831b21c60cdc26483ab09ed0a7602b804b1cfe00b401580f306ba395c0bd829d0cce0cec73e8443120e23e4343850d1cee0a94734429d80ae012473691bf1cee1a1c483888708860a3c73e8e690a3e0cea0bdc04b1cfe0124736853b0c4e1984398865f242a39f473484430a1a23e207fc04b1cfe012473690191d1e015c0a7837d026212c407986610e621a5432f8e571cfa39dc15a8e69051e143443e4057809239b40258e7f19e633bc02b814f08da0df4098802d01fa14f41ae4057809639fc02e80491cda03fc10d821d0d4239dc7438e8f0d0e241c02b8e67124206f4242891281ff33bc679804b1cfe012473680571cce052c2388e7701fe04c401580fd0a7a07ea07fc0491cda052c0258e7f19e633bc07f81cf03f605ec90b834f1cbe46fc0dc830d053a40cc73d8e5702de1ff2238c0571cce06e402b8e6702960124736804b1cfe33cc677847103f600ac0e780ff026111c674380491cda012c73f804f19e633bc29c853d242e3a3c07e8687026220041a7808481ff11c423a864480af015c0258e7f00bb11cc746405b8e221bdc08640579d0e0124736804b1cfe245c29585390a7a485c02b8e8e80b31c4c0d8405799de33cc07e9187009239b40258e7f00ae016402e805b01fe39dc3438907026202040a48e570362110c3898e7d0eba0c6c2af850b067503fe0a691bf02620a0c07f8644922f3a1c0248e6d009639fc3ef8e7d243a001c80c8e690a4e3a3c28688f9122e121c4ab521da03248740a686a0a43b04c480c802b0d42486e10d81fa92273a1c0248e6d009639fc48988f5090e252490b87df1cfa110c72b921981e6052409852178a7214f434c5187809239b40258e7f09a23a0c746837b230e11cc016802f026201fc825521583ce0ad41118540a4271514870853ea42314a4111900aa40b173c1998528822b055408a51df8c96477a801c48d0c0b19ac80184d48c03181430085b48383481435841bf89ee06fc0e092110aee184418886a0a423407c04285790d4143c61c7840b21e1483e2f785670c11483687386c28c2709cc308c6130b321842905c5c9083a18223e2c4fd0f89482632e86bca1a7434c344520784ee19f437052058f361f82901c7e90f4217ea900c3570d0611da674cdb119d147fe87b9030a3fb154434450378a0a40da8fdc2f9055947e68ee8688a3ef1ce43ea51f585fa175435f51f38d86164417244418e761e443e5829708821a328f8c5630bde18228f7c1b7094213da868d1530d8506ee0dd90d0a3db143c1ce91eb8ede1e92802c33f070a40128e7c5dd0cd615448e786c2a3d3092c128826d015941e62049078a3cf18dc15651e58b761ad28edd1db0fed478e0f285d104951f063cf87c0a2db45b43fa51e18aa214448ee868aa3bf154428751dd8f3e1f528edc7a10bf947662dd86aea3af195417986b0a007400c36151d58b76195435751d38bae0ee28e8c3f909a5445e2e89116a39f1ca42fd51cd8ca61aba8e5c57900d602128e4c4270862035c1f5412b805600940959158a38f0a3c0eb40fd81fe03f432246f58ed61bd28e2c443078703a408843bb8b32169c1de43b78786167c1dd43a9876e0ea42da46fd821a0b343a786fca3870d9418b810f23520cb28e0c151022d46fe0a6821b05c540d619d83370b9e40d228cc70102450eb628c83ad067146f6015802702c946ee30185ff0b6946e61518118a36f199c294503986fe14e481c903506b51c2e3b5870a87d3110c18b832c87c70f8c1f451b589a23f9a374c32d0ec61ba28d9c0e3086146c61d88430a35f037421751ad8246003c0f751ab8b32169c1df51a98ec61bfa8d3c15909653fb62fc8feca34b020c03d842e8ea716ec3a951a386d636c28d0c59f0b66092a360c6650d810ece1d383b30b69467e1068039008e04e4839519d87aa02e28cdc3af01ba00a40564101820246660488164a32f147419d5195820219128c9c0e9021d072e0e581e6a32313a425642a9844600ac07c82a90a36079a8c7c10d0012028a8c6c46d0261462e07a8116a3131a5c171518787a211cc1ac5185812202b28c1c71d0df9460618d87df0aca0cea376d09d0dd945fe086914502491b167f790130d8945f6354917922f71ed43ab87f70d8945e630e862322ef1b0c8bacffd05c945ce04980dd015945c610f81e68ea71d4c357516f826e459407686ef0e0a049283bc04320ed45b63c8868aa2d710d460e51698dc21f4a8b3c0c1017e3c9a8b2c08b0165458e06680c31cc1458601b803b00723ab28afc3731bc51df66e88d850a5a37aa2b0c6db0efa15828aec435183d456e86986b2a2b3408c23d51578ce641a483187b2a2ab18dc321847a84b308b412c47df86f21f7a8a9c7910fe945460e281d6a29f402c19a87dea29b055408e514b87921ad28a4c485021610d42245147860e3e5a8a2c6f70e05450e8068ff6a28317ac361513f82160a5a896c6490d65315e2e0912c8d8f19ac3634c0da27e30342468c56a27f122c2428c30a27b197434c513b8be61a0c1ab853ea2730e2c2c2513784ee1f2a89ac2f30f75))) (q (ReplayFast.packedGroup 6 0x4b521d6c38907594b0e1bf92c2a31308a48c45263870a498a94fc21d253d49a61c19268867313bc19c5151840645428efc5b923bd48ee0b4923aa373054c8dc47c58bca1f128f8c5c523e1459e0619166a2c7033c8b145318ce614c23dcc1350f711ece33987b2a0a31aa48284055808a015202bc37900ad48860689220a1fb0e0c49050e38cce43f22cec37921c50f361bd83cc884b1674212462f86f218ba3acc75920a5416e87b905aa5830a0c96050e7a1ce416a2b9d0830fda1aca19ac5730669161e2c3858d22ed4b961c584b484eb089413a52e3844e1612153c153054d4b861bd83d106bd0a9e153926ca5bf1a0c2a152dd808e04ec6d852db841214340e281d8a5b3197c29152d7899611e296ac51d03cd4b4e2e5860ca5a3045c08e81e124e14b3e2d485b307d54b3606e83b123094b2e38881aa8033055400c8116a59316642d4824aa58f1ccc38a4e0d844e383204dc09d013616d2962c0e108614b0e29a83d306b548c606e9230a5830a04018507d838e41f295fc3d701ae10a295ec5f1071e17242da50d7a1ae0a5a844c27b0582422417252bb871a0e7285ec65d21791f0e23c86810f8611da95cc37b06b54ade37587010166002409152b58ace1a82959c7e90f46145a958c64924194abe116842c8f0f0d1c2a58786a32704d48c9478fa0e61e3c24c519586b202541ae410382064652956c087017a0292009c01303b10ece1d980aca55700ec1b690728033007c00c8155070e0212935c37d0109498604592608d2b05a401a80cd026e49aa348c6910d2a03e2954c04b19d11e2e1bd83d506b1125e087878b092d48c61d780ac84a7037491842498492168412952a78e160d2a952c2870221497e0ac925ea54705cc950c1b3231e1c428c4c15b23114a7e29c81fa80b7016c0d6529d9a6206c294dc16d250d4a661c2833aa52f0dfc1ae40ff81fe079a94ac3b501594a4e0ad8697071612c288bd11703554a4606c80aca087043482181aaa51f0c6c1bc8336a51b0ebc214528b870612b2944c0c907360292943c08901494a161b38348a50708a4042528182460b4493fc74f0e1149f62cf83eaa4f7021c05e80b2a4f315c42e2860aa4ef02fc8845275811e0344056527381ea494a8d1c04b234549c600c801f010949be00b801d010949b607c8116a31f42748c7526b808e442219cc38701c210a218ec31d067140f608c903d01f149a61da8336a4cf1a0433f835ca4cb105442240958be61502049c093012a16d2931c51d0671465e1c29196a4c30f1c0594d37806e34da92fc03d01b202121e7c3cf07b216d26d0c5c51b414976075828f0219496e03f80810a72160a28dc51b0569496636d874f0599495e03e807b067600bc0f35255805202e2929c155022d405e03e901683b7080c0e281da800b1da483980050691147e065851ea4a306b4821810ea03b0de41ee90e29c1b038c80e42a7854e1ff23dec7bd1c1a05ac709524f8cca198c0f350ad8baa18ac8564cbf997e05dc0b58cb4a49b079c125524b88aa34b23cfc5110f3e1eaa924c09720c145be05f916ea48f34f42688d3aa48b13446d54da3a46a35ac6d1829319fd490e05f8ce08f5b110c3d6524199f205046ac40a787360324053522f851a04fc0864ddb826a03a40914af78a0614145798af70a9e2bd26bad22f1bb635d291fc29322a148f60a2813d1a0d34de83986fb021d32fe69b8169197d0946020803d04a148ee06292398112028a8b8c5030a1245c291bc15509692c0e06780c119c105260a480f3022d2bfe5818afea46b48d4680828b19f548d6146828f1ad948ce06b808f24630ec4056522f841e08246b34d9b838a366a916d22d02ea05ac67b522d9a02059c69b522b818a0334661518f8dee463a607c3b5067930266048c0e9b3b367465f81731a0136760ba8d9ca453007403680aca44f092c912c2a308e1488e6f184d11bd5488604780b89e7f3cfc0fd4d9d82ee32c26bdcd7b1b3a08146c54d7b842608246bd491786fa245a6f4cde109a237a290fcd0709a2341267acd0308aa33d290ec16701d6126a8e7c87d1c0546fe2dc91ce90fb140c282887ca363054408e518d824a214c24a4cc781ea046a43ec87d198e461e2a7855114252c0e2a48b02a22f146438744718a06142423850d7a0261cda6a9c50d1aa5424e09b81249cbf012c0238d1e9817032c36e4c098a061414605854b18113756319863f0a0a141c23e847b07a20d6a6d2ce031bde1a1c6da4cf39ffa1eea663c5030a0a287650e854b1429288e05b83e692af140c284822303cd25266e684431bdd248628185070675245e282850708d20d72489c25504c9241e6f78de509a2358a47cc3ab07020ce247ac26b0452182a477c2b71a2d0a7601f829c910f35d4686828f1b6521f628185051003285c5118549143d1ff60a9811c8f5b140c28289e913ce15244f2475d8f5a1eea2afccc702e6342229ecd6b0a1a369229dc0dd2361147e6d880588a17037421444758c6618ac1c4909288e718cc31590d688e308840f342a59baa37a422a8d28853b03d40489060850b140c282808100fe15fa0e7c5dd035f19ac361417b8cce445a02ac04700aa39720a6c28f0297046472b4131839e0a1207fc5d1201501760a7918c80af0c6c19d4055809639fc02e8057009239b40258e7f00aa406474780ff1d0e) (q (ReplayFast.packedGroup 6 0x9f6280827d0dc10cce8118393066600c2872c64d0d0a264c1639304a1af4c648ee92eca0a3193499c500d8b1e2cf2655c587241916463f085912026414a2c7c58f18cd2b7617d8adc973b042c17890d70f752b763329131201a3fd2569c26f23c51d0e326933a8e7316fc3a8458fa71a19c439c8b8d04f6175489887430b1e2b7247ac1e521c60ed4124474392f623d43a1917693e71a0c872474385de408239cd38d0b8e44c435386710c9a1a145ce91410fea1e4439c84ab0e8627cc56984871bda414465547398ce24e342e39131173a45043fa87910e8a27f439c827b22ee0bc456e47398b8e44c43268aa927161ce25ceca4912f6163c51a49f393e6262416393028e73171c898867114922aa439c82c704ee2e7499b82bc95a72b4c2c78b84a71b19c45c68c65271a4e729bcc58726f14e7e163908d82160bc414b5051845a09ec338864d086a1f2c3aa905105ca05bc846539d94e227f417a9176a6f348342c887508ee317bc9bc85630d0641143b8535f8d064d7a9b3c01f26cd4e6e2e5860a8ea31d4417253998bde4de28fcc64d065647e2873c5dd21cd4e5e1798440a61b1934986536780de04629a7c4fb221643d299dc2c704ee0bdc89f432586a20c9299bc683267544de243864d266d4396805928f21c9163e1788441858e09ec33586a926b6163c2204ff3a1c644dc0bd81e51fe600a403d822726cd23d65068a0b087f10fc0e7474784424b2447a4743886a30f239ccb130b8e44c45548277058e19c432681ed0e8e0af45cd874320421ce4177934f052d41c62059070a25f3fec368912f05c94dd617a937526d94e5617a9320a6f317149bc5393871210a29c8c5dd20b51b5e11686d6a71f17c4307538d971a09ec59e51f98aa247e48ef538b8a8e49429c4c78308914e1e2ee905ea70b09bc3f153458c9a10d49a253838a0a15ec70153819d7e331c7855339886a4ce2948c09125214dfe13c829aa66f1b843bf87d3266d4df6337908ca6f709e433591778bd608b48bb508d8c9a10d424386e1211910fe2a884fb0cd61a9c32687f70fea1e8c3c8843f0f951afe2e386bea53b032c94e53798ac6182a36bc5ed071a1b5a698cd3102514dde10a910886ab16a4127433386aa0ccc19253758fc23fbc80991f2a6e717a436153718b96093a299c5e30a654dbe13c822d05d54db617a86b2a6d7193421a84870cde36ec3e5457385e615ca9b4c5b90f694d9e0568248a6cb3ed47de86871f2d4d8e33185228d77171c35d517d8bd20e348be536186ae1a0c2f99212a6bf0d5c909472d839e1cb498c535d83ca4b22312c6a70c494d2e3548ffb26954d6e3aa935a8c4b163c31287cb21064d6e3fa91f28b1f164c2c7535982163b2a9abc5dd241915ce2b987baa6ab3ed47d484431d7d4d4e1bf8478a6a318b4240534f821626ca9a6cf511d9605cc7284cab955232ac589534ba65a1f229a4c40b071e0ef219fc381067d4d1e87a8b9aa62b4304092409b81364c5270fc1791c3d4d1633791690fad4d0e1c1833ea02b405495d534180860104294533f8c9a0cac8599318a61b10d4986445d886a117299ec1c704994cee0f48770a673121c99bc7d7264b4c94222460d8a8e183299ac6b326671d043f65331847a0aaa990c27b0ca64c82997c3770f1d4c4632986a5086a4c42996c5930c460b92990c43526410cbe286832ea6570dd46d8532982f62ea2993c32b25754c962a38327201514fe33f853ea6470e343da46b78b8617b435b53218cfa162221fc689087e477a391c05100a615120f7c1ef0e461c1a220c67104ee110298fc03700761132988c4fd262103e607c811aa12b00b40179094a63b42043e24015802a1c1a98dc4450dc71e0c37147d78c9a1f5a981c64d2605446e21a911aa6330cac8ef5317a0261dfa3ebc66f0fad4c560818164a627020403f85848f83177c2a885b906560fc48ef87c10bf547a60f29137005247a2988c6790f95444682687a104ae17f40f49110a61f151c0bd41df8502077a986c487089111063268440a6170e0c19b41df845e077a984c041007a092222ec66f08b944de871817b070a0cda655c671226d0e8e1c683a29943054c8c54c979956325c2a58ca0994b154465251e18b724782983c0930159169e2cc85a70771149e33f854086f3197c2b290e90a46149c1bc831b0b9e0cda982ca2b13f64c0e33784870d194c060aa811886ab014c1aa8030a5ff153c64a52fd8f6e07ea97dc5231fe614a297cc66521954bde13785cb0c1d479e31391e6a1e708bc87952f5816e0f8a288c5bf0ca2144208fc11f0345077e0ef81d0a04b107c81252f38aa245b68b681ce8e5707b439592b0a3b717742dc81cf0aa2476a3a3c1ed0e8e4bc62a5825aa5df0dfc1ac52ed8cb2154492852eb804e08bc8f4479f8b7215243cf92b0a15349448a981ce8847108c85452e9a3ae41fc89a52b18a92096a928c2c70ce21a2a8e5c577239540e610e9038a0b716ec82d50e78b76439a8bcc13d24a1125e0a08496800b012c00246fd827e1bf2191c05306451d6633b8758825719ac958407580ea04aa8a7c5cf229d163e2c79178a4bb04fc92e52618186498291fc203247d23d62e588f487d30da41f451c5827647128e3c20d238d47be26391ee837713240dd5181870a46022b6c67f0ad9433633690cca5cf0e0c25852d58446) (ReplayFast.packedGroup 6 0x994338827b0d521ed43cc8a7918da1fdc3fa87f90bd608b48bb91dd09f6192c3d1904d21021d143c887cb0daa03c497882970866069c1cc80ef24a234ac345868905960b2424184910916281c0b5893518ea311c364844117e6135c1fb80690dba1b6c21c82570e3a0c648a8851481df09ec338826504b21dd453c87b518da1e643fb908125e21aa432584fb0fea1f2c2a88c7b04de06a40778c74835309943ba8a06834f09ec338826504b21dd43cc87f50e8a0a5c53c87b518da1fdc84092f10d52192c27d87cb0f2245dc0ec843f18f609bc2e58a0705e231d45e28ae70bde170487981f101de2fcc344935f0916311a077c5ef126a155c2aa854725a60fb433887f50e8a0a5c3fc86d511e6135c26982bf034e06a424580ef262907c63fb876d20220fbc3fc86d50fe63fec0f884d702ee0b9a479c5470d0e1afe35f92d2887f1dd412c826504f6358421f88df0d911ed63ba825904ca19c43cc87f50f2229e43da8ae702f6151c6958c1c8f6b1dd4132867104f645dc1788a068eeb1ed486682f50c920964338877513c21234344854702f627fc3e9c5bf22551ed686682f305ea261a3bac7d521d61f4a35fc3ed09a517662f8906c858304ec8c642978092011c1604259852e09940ec82590bb2192461190e68bb3099460e45018b864c8a14bc6bf04ca076412c8c15052e09940ec867111e626fc2d485d90bde1b0c3fb90810a02433417a82f315a62612280cbbb185e298c137841d0a02096a14bc39904ca076447985c5183a433417a82f3130a079414b46bf8f6a09940ec82590eea23cc4f189bf0d7d278e33885d90bde1b0c3fb908113c64334611c2f513c1278e61792f114c526fe1328c23219a0bd44f189be98472eec4f1c41d25ed1ed613281d904b209943ba87b50d7f308c35f89e291e730cc35f89e88f6b170427d82650ce21ed486682f513d209bc2e59099139a17a41c686c30fee124c4bb47b58b8213ec619826f0b9642645ee85e9071a1b0c3fb849314c51dd661489e50d7f0bd486644938d5217ac11687b48883132c900426584ca073c3fa87910d7e11040ec84928d93073c3fb87a30fea19c413d86a909f6192c8ed92f3237e477c3e580cf05960b241fe831921b5124e8108add25d9099635f844103b219c413d89e111e223cc60a8c190b8e1af48988647158a0b1c17893391f2e45dc9ad849109260c1c18287911e723e2c92881a90426099235fc4410ce209ec326900d091a1afc0e7843f0fea1fe43c087910daa1a2434685470a9e0b1c364898713fe280433285cd218a41444e8913b13e11b26806848d0c9a19c40e787f50f221a3416386890a9e151c3fc86d50f0209ec21f81d90d524314364817b201a1e043428c6917d644ec2558c3f0eea4c340ba936a8d932b8456f8abb0baa198c828913b15a11afe22081d9201e2b74806848d0c9a19c450189870d7e0b1c13784bb0d1a1f8c3e989d11fde1b22807c44115ba403424681d90ce24ce4571900f09761afa807c48d0c9a09bc3f18abb0d924c6c3fa81a50f2243e4189444183b24084220900f25f2073c3fa879125db305c9768ac4a01f4be413d843f039e1fd439d81d920422b7c65589fe8883403c60c92f915c611041788a02a01f076482e8685037a403a8fec64b23f94ce6338827b058e193c178868d0f224d6a99bd17714bd4c6e2f49002a01f171c89886bd04de0a5c18987471272493c013822f015a403a392c5cb052d114e1378724852f09bc12492c9049645cc97b41f187de07c20ecc2ef219a0bf498182ef04f619c4229935b0f221d1439d9177058e193c9288297052a0afc15e868d0412122c0ec87090f7107660e281d883e307c4808445385de433422982fd26070be457350cd8ce219242c844538c9e114a392c5c7213107c60b484d683b31c9438e81f1219a07626b0c3f9237d114e177867104f618949ad87910e8a1cec6b082c724a20a5c34682bf01d204d41bb8453231949de3809092a2db0d5c24050718be241c2862c3f509a52af62f48abc9ac30be417e82ef0c9a35842208ae69ac319c42c84cab8c9a09ec9cf4b9da5ee182c2b584228b2309ec2c386b10b2232aa4e0cebf1d5605ac0bb8e9f230a386a49cc07b00f20b8a3ebc233047e16d22adc1711c6114062a3861084b3403412c8b970ab62a9c338864d0a022e4c13785cb21322db42f486c30fea1fcc3c886d124a2422c2a3855916c5156e5cb8501172619c43268a4722821fcc368908b16c6107487a8b8f04de4d7497b442da08a0c4a12cc6710c9a09ec12c842d272e4dd44c34559883a1842216cae7058e09ec3268a79173a281a12cc671201a193412c842d04f64dd498d826f0b9642644e885e90d861fdc3f990810da2422c4e0841d0c224bdc4bc85470bde096c500442d98f609ec338864d140e06f42ac854714f217ac1169177085a05ac0b88f511c6209bc26083b10c2115663388a7922821fd43c8868b04de0b0c1894259a01a19349c881cf0fea1e443fb904d04f610fc2ee86a70ce2193449c893518da431462384350fae4c0c31287cb0ab6156416182cb0b2606f421683131ac229e412e816b24ee0962862c1cf0fea1e44338817b03ca151c8b686890586120c86291e70556190c0a484c708f54c6e9ba8a02a60b13ec195931aa55f48840d151dd8bd64aba280c64d2721)))) (q (q (ReplayFast.packedGroup 6 0x43162e190de991f02440184c5b9936323c2428c5aa0db1984020803f0561288e2068a228f0f17943c34bd189f62f42828c10716652d6e5ad81071755080e0248202a0870bd43a85015a0fe42da3f8c66f0fe12b762e08add0921404625e8fe89d0b01147424ff389ee199620e84c08cc319843328ff31732041c5a4500f820e2ca27f9c665183d3e367c6850d1ebd39365ae81071759116e337845a9bef3d340bb8e4c9bdb041c5904d9b820e2c726b0c0ef164534ae59280ef16d92dde7f7906e965b4e445bd477796ee03bc59646678eee1012332c6610cce199223bc4c708ed19963308665195b2d1c0778b96995703bc51f47d381de2d1a333c66b0cce191c3e94b2796de03bc5934c9b891a403258fc0ef163d29162f485eb14892e762f785cb26122e72613c0ef134d1e6633581cf22a647f2330cc270cce326c655866121ea1f847f78799168932ae3308b94993f16fc8e64adda3d62b7264dc6611901315e8188c4492fb25f483789a497a30cac2e08bd09863172c964860e985b1a9c2f4838d22f52f461f78bd0984f19843328c7e9823121462c4bcd8a921f1257ac4911b1e1ac2569c0eb13e704f482146678cce27cc3308c6a8b2319dc2c849f38cce27cc60b4ab18b7647320fbc1f70d651fbe2f5822d05ea1fbc2c74a578096012429949f38cce2e3c0838667167d257e2ef85e114ad235e6138c310a9630b2446c54f0a92326a3edc5710c211f261be835c8f6309bc9b8477f87124a0a3bac5710e8f09bc308473f85fa1af2390c65d21951c7613b865b0f911b361c383e28d9308640ec42038406366a360c7050e4246b233dc6fb0221174e9c4873e8a2314446c790f485d7172417545cd84d61d1a2c9c5032705163e329936c865f0dc4197407580de01d22aec65718ad14ce33985328aab17249a444918cae235a220c5c7226110fe8158085009a0f8a21cc54b19310efe97c8ab087230e1c2144319883a0efc1db91ab07224a6490542eb883a183a164c4bd1fc909f610f831284b3153c2a58af4820f11040778c6904b217dc32680ef0ce209ec3548439063210fc9a7877509221f9c3f087810f221f2c33d901304fa4c7c22484450d1a1a242c984ff064e0dc416485470aba1ec417585c52016199c4c9888d020d0bae50d895f020f0bd408382eb02c21b32248d08b26da272a21fc3190872096432680ef0ce209ec3548555092228b45eb843f0fb64c1427e8b0d193e32a42b1817a89230c6412c844101de1a1424884fb09fa37b46fb84ab09d231bc8f88c76892309642e39131063210e4220864d01de19c413d86a90f921b843ea873721ca32ac82b84908aab110407789fb18ba1f6c2e386c0887f0964077864d0ce21aa4243827b08722f5c9828c9f0b8a1f2489b87d50cce1c7221cc64d063210e43ba86710d5209ec9a7825901de2b4c4c98c11143510e621c80ef190510e618c82590b92110432680ef0ce21a1413d86a9226210e42558ded0f921f544f990e4887309642e4913108821934077867104f61aa482e84b705de37dc3e587c90dc21d543ea87370db643946558a3a8633110407784871891096622080ef18d21934077867104f61aa418c87cb04b21f9c36443198872163c2468685088212ac6f642598872163c246864d01de19c413d86a90f921f5434682c7087e32b45868319193e09642e786670aa910fe21c858f091a193433886a904f61f2c3cb8d2b268a03bc2e9843f0efe198c2e685548eff2f348e88c988ba709ec32686a90ce21b843bf87c90faa34ac21c858f0ba6358433190509ac31234326867101de09ec3548d61063231ba6b0c0ef18f934ae22080ef18911556246864d0f92155212ccc9f04b22c32364c6af26da16ec513445f8096011c22f443988821934077867104f61aa463484390d5a34ac36484c10fce37dc3e54d2b8c9a19c4077844118d21aa413d934f18922824637848726da1f6c2e787e715d2199c56dc7810f22414221cc0ef0872320c22080ef0ce2312463e8bc71412121c8fc87db18de23cc57446c1a2622b6a21cc0ef190603bc2208c690c9a19c413d86a9096e174c86c86c11bee1f2437087d50e6e43946558adb090e10e2634c435189130fe2e69340982309bc17c90e303ca478c96487a9046248c497b4add86562b72603c5630a491b0617d86c097a30e3480a4add87de4aea12cc5d10c9a0be412c4ab7a0fe1b6a220c0ef1412193455b844095a703bc3268ab7956e27ce07785c722622ba41788cab13e61cda220c0ef141219342208ab799060bd49b689ff8fc227ce80989e38db629ea220c44101de28242c7848d0fb62b7457447db8c9a19c41638cab23ee1a32220c0ef18fa1754077864d137e2f1c504913115d232ac86b874118de1f6c331844124a126fe17e905c91e7173489845158b9a198c246864d0f021e4428a47b5864e151c85f47758ce20b1c179915b0d191c7634682c716191b6e13d908e8d931abc84585bb17a1155637087d50efe14569928d2a89232bec9828ab68883151c2a789f318ed10fe3268551260a2f4221ccb0715f60c6627d916923f90b2e074917e852f1a0c8b64265a5f22b8a12cc68503ca05ec87191e91fe64bac2a3928f0b521a2c90982c323cd07c660a848b180d0766117904a8353151c0bd8c6c834f122c60840f18bba17ea077c77504b2) (q (ReplayFast.packedGroup 6 0x31e45f1ce03241637922a6cdcd030e027c0c68d0b02da332a0c3c50300ad027e65a80bd006a37346fc88f91a76011405785a30b560f9469c83c70a9a24846e680430c6618fc32086390c5601cc04f81871a81153669c88f91a7643f469e83730c6618fc28185050a0e0cf494c81490732350c23e8d15027611545f1854d17c92ffe2d1859b0c1122d65ff8dcd1bf213841da88b497ff37342818507181e37ca5fdc5a30a06166c282857b25d6183a5accb591bfd2d8602780fb0a1d2d7e1c0892096b306046b14b538a0614145ff8bfb0a9b15242a68402966303d44908081022d1bb637680a2965318cc31f804f00a611f2590c04d22412bd61d884c291730e1c25940f381e6418245bc3b1116b42b425f4097809a025a30bc5050a0e185a3eac49519361262287c5090a0e00f464741d78e221c6437b813f041a0a3c086800f03ad10e6320862b04760abc8b8426b8b46166c13592490c15102e319862b23e21a6a1fec54b0a9231e20e0d0ad0872425c28787d505de4934319862b0d3a1a6c2828b590a062d4c2d1859b16c216fc32883fd0c1e22d459081c1081522d6319862b249a1a6c2818b5316c219442df854715ea2cc2205c5471172102c2108b2923961f142528b3a87fb140c21c8b530ca216fc84b850f0faa0bbc319862b249a1a6c34e838b0a8e1a142828b59116a22dc2d185ab0b36141c5ae857f04022d7c6c383fd169e127c598929916764a5c57a8b210772137435883e10fd24c7459443fd9b3e36d46b18de50196050c1fe90489b0f14145ac85db0a062d4c2df854707da480c85b4b5f8872425c28783030fab18cc315924d0d361a741c588b90a0616b42cd85051fee0c4c0ac87d50b2615fa3eac5a30b36183c07091ca8a1f425c21c85a30b5a166c2878d870c16183c8ef85938446092a287c50508722d642818b5316be152c2c9830308722d7c84b85a30b3617dc947860f23be08043ea82ef0a062d4c325850516b2152c45a88b7249a367c6da8d631bde032c0a190ad16c216fc85b87e90f46143c1b786dc8fab0bbc282843916b219b42818b530c96152c24186890faa1b4485b90ad16c1425e21c924d212e42d61378d1ea12f09bc6c3c50516b2140c5a9920116bd347e31985030a0a18ac8fb869a91df23bc6a74097807e1424283809701ea00c221cc43914f532a65d88b0d155a0bd44c94bb199520bdc1788bb0995328b417989ba949b346c696852d1a3d23be4778d4a887310e4282850903fe29346c64439887209ec282850319520bbc8478757210642043f6825b192a42b49924ca98c564934116827b0a0a14240ff85030b363fdc85a8313031a361c0f68c95195228843289096a16b18ac319924d216a1a6c34e838b0a0a140c1378db6a16b1414976931b0a0607b464a864b045a09ec2cd862b216a3fdc65485bf2086288285ac50525da4c6c0f6827b05de423c84187ed21694c9685b8ca8a16b0bbc2828503192a192c85690b519514bb6282850903fe363284bc5bf208510e6319862b249a151c34d9097087129365c881ed149949369768e0305fe4bb42d185ad0b360c1428185090c1610e416f82d924994c8e16c85090a060b7c0f382ff060a4bca98dcca716be07b454850978b36168c84b5231a646373a651d31b1aa910e691885030a0a31e421c8ca2a2bf457c1bb83751bb9457e8af8dea91f3140c28388f8a647378c2968d82a637352c2968d5ea62b4c5470152b38b7e194495990f49b971414284921a9adf372c2868d6e99f735cc2218cfaa62b36342968dd8a60b0a843fe52ff9c0637342868d76a577195c95d521d9a2248746a252f38b5a166c12552f196c22a841798b18a5db4bb42d6859b05b20c1417f895704954bb628285030af608a48ef85a325ed42be857817302d233da975c22721e54b4e2d6859b04de092a95dc5bf15e925264a48d10a15f42bc67c529d843207e26b4c20d042235a2947c5a30b36182a941c6330c561a7293ec2110196099a935cd7d0a5a369a6bfcd670a1a35fa6a9cd531a9109ae13581f8a4a30a3c37e4c018bb6177c6005249843a07e2918c505246215442a48ca6a463140c28292ff1939482e2fc8d9ea403152c2c951f78d3a0e2c6db51f381f649228f8c6330a061414315857b043a1a748f4c38b0afd478e1c3842ea31b463463151df871243ca89ec49f227947465868a2d021630ea8dfc5a10b52182a8d6d29d0f7146ae062813d02e606aa8c6d00d1849421e1c390868a6741a48318532a2ff3d447f284d11fbd45ee64d868c8aef15dc2bc8084a2eb3d440b981691d96462c788516d8b3249f28b4c40907c53f667f08fd9078e3a328adc6810969454e039806f095906be2f481ae8a7f159c29f513785ee439a898c2f7221e4ccc14d421b8436412a895c04f00a6120283cc5d720f118861958620a1f302b42e580929d83014c9354e298a1207fc6c346258bd638a2310c10b1d8118763ab861b211d158e2b193628c2f0dec1ae45458cf24152098c4350cea189207ec5050d060d5c2f982970c8a151407e81308b1713ec9b445898fc21ad21d2c6210c2e18743118588873f0e942c5839ea1e714142818580a1d72ddc3f04e299c5243ac30d9174a1d71b0c30a8e28a1cf16ec35850e58cee47ca2cbc4fb0b820e342cb50558bca415286bc6732419433632d810b0535) (ReplayFast.packedGroup 6 0x14b46bf433d8a0a141c95c41fb8712181a0d9c08f04a606ca0fcc317069106ce05d81b3017107be0f7812283670f5c6f941938196367a032cdcd21fa01920c3c36720e5025e1b5907280cb373428185072532025c0c380651bd608246e58d8480cb061c04b81f900c9027e6bd823d1ae901960c38193041206cc04b8dcd1bf223e404f81fb1b06134403241fb9b96025a032c06500c2372c67e8cbb1aea11c414392a2832706cc0c3806500c2025c6e68df911f2027c9118d0d032611c4143829f1b8205d40fd92a1199907ee04b818703f3064c11e8dcb1af506ce0c38097244a064e6e58d74830f025c6e68df911f2457c04f85030a0e061c6ee8193181e054c662918b1a7a1a540a48d228327061c8908dd10326027c6e68df911f237740668deb0a06141c91e8d07006e468c389833d076a06cc66241939b9a37e447c809f034a241a0c3cdcd1bf223e404f8193013e100404b8dcd1bf223e48af912103f2061c0a285030a0e07ec01b86d9213a0cf46e68df911f2027c2688de9028a0e641da8cc302e64124956819719c107ee04f840109a2025c6e68df911f2457c89081f9028a0b0c2818507243e303c0a9833d16b207ec66183990db242743e844019b9a140c28389d71b9a37e447c809f032637e46e688f922be025c890840103f2027c0a282c3123e15340fd8ccf0db242743e88b311a06328469c4b3191f22cc40a9918b1a892cc66828cf7078e33440cb8d0a8a9b15346e6491f9bf2373447c915f012e44840fc809f028a140c28380371b621c4c0d98c0f199d06ce04f8173036510060fc809f028a0b0c6e688f90086140c2838921067a01cc04083b5245607ec36c8069213a1dec2008dcf19861f445ac8d3b02e60294956800119c211548f98d208fa305a494341fb806e00e401a9097196107e66e58d80832702ec68a922b011e4a520c3cdcd0a06015c04f8dcd1bf223e46f180cd244605148af8dd70096064c6668035030e33a20c9cdcd0a9a37e204bcdcd1bf2140c2838193012e07e46078ccc83f337346fc8193012e18cc315869f013e361c47c915f0a06141c19e805707320ed46608cc5198632f4025868709a203340fc8149196200dc62a41f99982012c66286330c7e11f46598455123e1e3a0c9c5ad0b36141428481930426085410782091b2235ac6be823b1e7d064e10085050a1236cc10381fb1b15025e0c9809f1b0e37346fc88f922be025c0c3809f018a00d46e6850300ae4aa46eb4187813e37340b981691a1a2cc46a14097813e373404b818702e605a467f8b311a69061e6e68df911f2025c0c9809f018a00d46c3915f030e4aa46d340978326027c06280350c6618ac34f8d871b9a37e447c915f0a06141c0fc87d11a0e248419e805701020e646e8918b234634f43738169012d1f4604f80c5006a373428186870fa205a402b88f90a06141c490833d01020e645ac8c550096397c0a48d0298ab140c28280690ef61014639854918d52d66682918b1a751f4634387d1013d07e60c9809f018a00d4319862b0d3e361c6e68df911f2457c0b9818703f21a1c3e8c83719d107e60fc8dd08327027c6c38dcd1bf223e48af85032446338c90f81931b5607e402b8dd083f3085404f8173018a373402585030a0e0cf41cc87d08327027c6e68df911f2488c671921f02e637a406280350c6618ac34f8d8722be010c31f850509a236a43438215209244846e7804b23461b6437386f7032612145ac892119c201cc04191f303f211f49188c548327464c0c98d20a243061c6e65049813e05cc6e68df911f203149239049030e373a824c089006a140c28391a30dce275c0524ce3813e031401a8d871b9a37e447c85030a0e248419e805701020e648c59247011205a405286e719c6468c6e884d11b9d338e82482152489025e05292ad0112338c04b8d3ca12f32e49128cbca09308541078da9244a35c269fcd3f02ce34227a1cd3f02d636fa079c04f01e536de96382629b6b051409b8d229b03012c0248d809b0f05140a18daa9a8308040fc8d749a2b03349214c8fa01a2b1a5ffc5a30b5648840d083e095ff37ac9258dd695fb16b42cd817d049d2bde2828af715fe0ff42a88afc96bf03b416049d787320cf204fc09f1ac6275c6774b5389c237fa0c1d20b1c0505f62848507009a023c018863f0c82060c0be810495ff141457f8af693af062c6ff49d5809a09ca057c609239d027e04f80af1b9a24841c08505078a18bc28385032532275487e86330c562ffc34c887c93ab378c1e38dd6859704d416549179b46202a0a3d315123502be04f8b531b9a2d7c6e685030a0e4a6405785a30b56245c1f28dd70b46140c2cd850513ae051c4ea49178b4616ac2cd85050c5e0f9c48b86091516473a5a9cdcd16a62d7c6f24b598a06141c19e8ddf07320ed49568cc28c0f140c28286071b6d2d4e2d583410b4602bc1f683e5013e274245acde708aa3492226c4350899051e2a4860913b1027e6e68b59013e051c6ad854d8a06141c60741479a66011405786330b4616ac28185070c5632dc01a90af017a05c487e8d5b1aa2356447c8187260a3d0c6ab83e51aaa0cf494c8d4f0d3e0f1c1cc8d5f028e1a1c5a9409f96b237342818507116a37e487e88f9030e027c2a6929917fe323c6e28171199d323e319862b260a0c3c34e8be59b4a))) (q (q (ReplayFast.packedGroup 6 0x6c17787a88037006c34a85550bd601dc2e1920d0cee226234ac65510dd155603b88410caa172c2e1803d008209bc85d8847049a09e4115875080ef006c34a871b0b96010402185550b7e213c47b852500ee151c47e90690fee420412d88988aab21d432a871721ee155238bc6ad0cd61c5a29fc5ef0a7d1c6e00d89008e2f172c03589048d2b1a54385c2f90e15189611686248e1700f402087a88d2b00fc02082f911520aac16c86948037006c44d4555807a010c8a086c3109217a42aa884a8d3f0bbc3d740778082010c603401b925e006c49980ef1181006e03b801b20961ab4850806b0b6e194c835892a8d2b00f4020869501de0be43d488ce8d2b00f40208c7905f21ea230bc6d30c0f0f248ec457f8cc243b22a6c0410086173c294453d8bba17f2200c0410086100228cc16902ce386a262c5bb2419125602390c2880f3c5c1498f2c8803197c87d43b99c263a940b48e9886c3232417588d286970d6c240433d8b7641aa175c663187d004e2868013065d076e10e837f0a7215fa0d9cdb70361067606b837b07aa49541ad4193a38e460c92e4183a29a1984936417d826e445a031c41325ed017e12082ea802f067402f81db033a005c0ac805f070e06cc0be86330c7e12d425690b5030615341b04017836605f402f819d002e18cc320862b0326185c19e8de71ba622d41a5823d03f60ab434f8df52362018c604434b833a06cc19e805f002e02ec0c1859b0b5a092c01e8afd24ea0544968840724410cf60d9819d002e09046ca80c119ca062c6f941b3a15a017c57a801682fb017c0ce8017215a05f42768af482fb067400b803d0b5a166c1868311049648940be81839b2a0304672405f833a005c02f81b303060d2c01e817c8367019419385ab0b360ee493a8ddf018633920c1c05f033a005c03283270c8218ac0c1823d056206cc275830f1b46252456241b38306067425e859b0c560c3c7fb418380be067400b803d02fa0cf202fc19d0c8218ac0d991b123f6005c0ce81b300be02ec01290ad0b3616ac0328327015a0ee431985a30a061414315823d097a13ac27082eb0d3a15ec6d28c790306378202fc1510c8218ac02f8119067a08f418782ac8367067400b81b300be0d2e188833d9606336c0618d92836748940ce8017017616b4012830d06221f1a02fc03d0a12141c5904017999e005c06380bd19b603cc6a6818b1b31005e02f80170326185c66780bd01e6019419385030a0a07ec0d9929d0622345c66a8d591abe328c6aa845518a2354c0ca9225215e27d20d9c05f03f6005c0c98617199e02f407986330a0a18ac34f929d0366100419e8d231a5a3474526834a880318cc315869f1a9e14146ac8d5f19460d2e3438b54867b4a7431981fb0c561a7c0c986170a0a36945aa8b390efa1154152818b19bd06ce94e830911dd064e319863f032611f2031c0650a0633ec2218c9b1a1a33d42868c5280bf018c6674017999e03246f2805f199e031c05e80bb070e06740ac81b319b601342a6833d085e10041a5801701711006319863f234e0d860c584808697168c2cd85770c150cf60d98ccf018e02f466d83d71b3106ce0ce805f199e02f40d9854d19dd06ce18881b303f64a74526834b067a33ac66f852d19b10d2e94e86410a06010401f906d06961004935887b061e48d21a5c64120da00fc0208d8b110e36cc15b8862836707ec1c386410a06141494e831103660cf4020803f129a41b4451887f110e0194193850d1afe14f415b8d18867b01340fd8159070e18cc31f862b21361a6c8d3848113aa0f5c8d241b380ca140c2828cd319d6336466e82b7114a2d44451850d2136087c66b419d81e6358a02fcccf01e6017c03184ef09d2356a031c0c91bc9017e66780c90c6618fc02f847d08f6131419e8de480bf333c079819d0366018c1a5805f1a2e13b4692434b9ab213b46f3406380ca0c9c2d5859b078213b46b1405f899e031c079805f00c60194281850503b635346aa81fb253a0c5c22a8ca306962f04628876506561e2424a41db89da37e20d9cccf019203cc6ab8ddf09c237820cecccf017a032428285070c2e0d8467083dd1bc1064e1bd8dd481e7018c03280c5017e064c079922b195e07ec94e8ccd1976153466083170a5a06746598519196a03b40d981db06961c2c84941db8a9a3304228845519963314271838702aa12b20d9c0f3018a06746598063245602fc6578193253a32ec0fd8ccd0a9a330429681b300ca0c5c02680bb0c8214143158cb103b61154662838704ea10e465e82b119720a3c15b8a9a8a33065c66541dba54e1ee20d9c0650a061414020894d0a1a32e20cec0f3018a02fc657819d199503ce0c980cd03663454120804d253a36e46c180f30a32066c0ed4519847a35c414e923f1a09076e06681b30326019411e8d7103b614346f18d15009a00f40479061017618fc3208105044e00f4319863f0a0a141c5ff81a1252e40ac0aa847a81e703340d98193047a35c468a929d1b06013401e808f20c2039c120805f0e2e1c6c37d80f31a42146415b83051b5103ce6dc803d16c203cc9168d05052604320edc193060a06cc0668193253a360c1208db90a0608f46b8805f00c21904282862b1b520ab41458af303b61c643a482cd03da28da0d9c0bf036633ba2a6c3d50679100603283271ade) (ReplayFast.packedGroup 6 0x10ce24182c30d410ae615c84608533244424f8681224e24dc32f869d05861a642a3829920d2181c329865510d90a662f186730d4a13f401c8037114e220432a827705321cf439b90810dc214bc219834108ed1136329844c889724c42f3892910b2112a226c03b006e1132225c87b115e112c32b89088897170401c803b0a2e1e943c18741089624223a0c5c1007600e428b87a70e821d1c3ce879b0d42151c12d885a8e8f00e401b82c305b2218c444444b807600dc241849f089610d449245e7925221ec3a3885911be216c3cf896f0ce6131c264892511d2179c44190548bcf41643fa85e68f3f25bc42d880300722014492849f224e222432c88af0f3e25940dfc41d037d201642d85e70fee420445781ed04b64ac4402854712ca41c4474488383da22ba411c03b006e208c86f844d1222449c439486384ee0a6242cc03900764aca3a3c8dd125221ec4b485bf10c61e743cd8859115a096c2a383fd083a1d1a43fc039006e0bcc9bf487b8e4224c2289c03900761524289487587f20e7a437c0390076196428b47cf8caa09e489843a3806a00ec1d141e384de09442b881e30c221f3c211886785c21a82431c0390076217632885168dfb0a3437e484f83fa07fc041802f06b5006e00d90868aef006c2bb484b80363b02309c01b0c2510fe00d843e8bb3006c2ec433380360cca424c01b2049108e00d8422908f006c9604845803649920dfc01b037d210e00d91589083006c81147e580361f9241dc01b108920d600d909a81bf006c06f47cf80361f3a139c01b04e50e4e00d83929063006c830482b803640ca40dc01b205500c600d8030810b006c042480d83da2012403d07d1ef120162a287dda0c640c23e8c1fd2202087435041b7836e219a3dfd24f1fed1ebe00d838721091eb609c81228f5309bc5ce41878096061a227c143089d05f6076817c8027083c00942038072080a3c4c5c1264d1dde80687768eff1eb4032452987e214a23bec655226d1da62828e288eb3193488d472b871e288a086c135021907e61b281f880d70df4035432588760c9238dc5dd12bd0ab633082ac8567198415942af8cc20aba385c15302aa1a8218cc5c90631176e2ed872a8de3248481a41f1993607c2280c6a50a011b2632d913e8ae719542b9464b8c964782362c01b0716089c84d410d81d2043228dc6610a35061e06681868d3f1b447fd827923ae16341724695a1d6422a334c65b229118061958fc88a7f2ac41e49386838b07140c942b18cc20ac2021c5c90a7e42842828425209e483c02186c91e8e18022b5c56b1de916c600d901e8693006c3bf400d8de21da4059800d06910cc618b83650661160e03e807b0b050f2e29785b10795186632486531835185606287d08b8b0db41ba8fc28ad300dc01a8e0e830705540c1454d8cde122c8fe4529871a177c1e545259d7e05cc7214469805200b40b2444f82d240fa223c0d7233910061b7832c86c304ec09c8f9e80b7050406684d102ea016a1aec66105060aca194c13b02490c2e2278619088d0bae2ea8249049e07240f342758036021413a82270d35097e00d80e31c1a09d434d42518b8a15c496c406b88da0174016835c808717242f7841b0ad21822020d0150db500fe1c787a8807b16ec974403388d212b200dc93f00661c8400d803f110a234401e82f1106900f62a680330e42006c17e85d504a223441758955007a31e42dc85a904564c2412e803f110a17ac38b87bb0cd219cc3ab911112c5006e019803f0082006c12e8694808319ac01e854d119e220c38b82f11061006e01982eb0cd600fc2a6801b23b60d8443d871705e220aa01fd2f90067153400d803f008200cc45888d3045a03bc035869f12d500ce00d888b006600fc020825f00863ac212fc01b0a9a22c433b871711a5010e021828d060a1c6a021c043006601047af40438066006c2a685eb04ba4c24177883b11a608b413c87170d8a185439b8789053500ce00d803d12ce20142a685eb007e00cc021830b04ba097c130930905de0be441d88d3111608b4385875904f21c5c362896b0c2a1cdc200895b1216042c8468ec306520c0c3ee8eaa861714942a685eb003600fc020830b11160b6445888d3055608b417787588617006c2a6830b045a234a185c01b007a259c292840112b616e401f80430a521df43df853d0a1a3b0c149828f1f520c2c7cc4529803600f44b385250802256c2dc854d0bd600fc02080431d6e3e3414985fd11a61b143df4525803614944b5406b80d61532292c01b007a259c29291db12b5149601e801b12ce010402185d121c614a4292888b0c8e151c85488b08f53175c1de477d80361df42a647898216242a3becb7711611c6e01f80411eca0a4c75d471784f245da035c5eb003622c43ac88d2807b00f402087a900360bf42e5871700d625aa38bc01b11a61c2e33582ef0a9a006c8bb827905f2222a2a6c54d00364be442e454d9082153438588068a9b210401f8717109e153475f471780360bf442e470b85e2211a34ac2fd26111536085880680ef0bcc312401b80ee153400d86952722210a2a6c6470ca619442a688f680ef006c34a8849109e43743f08fef00ed1a5600d8695117e15544484695803616ec31282f51036006c2ee865320b620322aac653272101de393884280371c6c385803d0082)) (q (ReplayFast.packedGroup 6 0x58c1dc8e1f1d2d23f60bb8e2291f33cdc71681711df123de4c48a0f05e626ca478ca29136e0bcc4c748ef997e356a456c2150286411a439d1d30159166675e81671e0d0d562cc8354900317dc400479b915a21ca3bac5f70eea1e6c1fa89bc9003461c40048e986fa0d7a472c5dd180109662fb82590aa22bca469c13d22110dae1b8836b1f7d101e2038ea11d460a2c752488d911a329464948c58caa439a022c04b0092011473541cb806e00ec01a8e1481ff03fc0e588c4915f22bc46948df9fa60d947e548978096225a439c8731d2204e475148dd840207f443b48af819622ba469c8af019e031c7154831871e0f922e2c3670b890416082883091a3141c84a48cf819a06b438987151b62061c2e248bf8076033445f48a9819622a244dc89b1151233606680bf1ce922b609e88ac919304dc69881aa9137033c44d48c781fe00bc0e39194918b142432248c1841a08547ae48bf86da33a245dc0471175101e203828d051e3c6245dc0451cb1032606480cd1c6121ce09f813d026a3b4a437c87310dd2046026881083c3078416a82aa916b0adc16748b191623f8c1b58fd491630dd41b38fda915f22bc06280cd1c7522be71380c91e4d229e4538e61017a389a456c143026e3a4a068c04d01a20212454d16722c639ba453c0c5017e381a451c2b724b1226e0608e62875f0ebc9314899827a06aa44bc0451cb5224606080c71c091bb6376927a911f03a409340978096025a445c0dd086122263dc91452325221e01d90da910b115448d48839a562fc2440c047019e430a43fc59b0b560ef237ac3c724c21bd40fc487ba08a3c9243cc8791f06082c7b04879841a08447ad487790ee21e410982051ee921e643b8f7104123e1243bc207042a08447b948759eee08147c348738412085478f486f9e46081c798486d838e4112198d1a9066121a610a932a90cf49fc16647bd82c605dc3de449b8d0611f21dcc16f02e2383a0b1ce210771002e12a800a8023126c22180090022058a432c0ef144d218e33a899c8f6b1fdc1cec5bd0f421db41ce87b50bf521860ab80e1069121768098fef04f6439242dd11520dd006e026801a8a6f0e048d9451d81da0dcc5af8c9b07350e4e2d285af07c90e1606e838125190c760e3853700a20e1428e87d707260c7242cc45501d2125a429c1590959174e83e821d0a5d048e13c810b0ba6433200ac015024521360b38ecc905309e413d8aa0904f020c21848238cee19cc33a8b36902b1344786480384f2200a21fd2f5087d204606a808490133ccc7d084d11f3920162ee8abc900709dc58947dd80a2087404247cf9d9a059c7a9433f9f520cfc7d747a7a2863fd23d2c17902ee3aa23cfc415081e02123ced1b51fc11e6e1fc83ef13b11dd650689c307e2274a32cc2d923ce0aac0c191188b2b13847dd44d59e063c342fc8f1489231a049a98698834b069426a42bd8cee0af2172c65904f21704248832b0f3a47b4809859505c91dbe1b286dc8eb749bc93881648e8f020c03f84ac8ac314341b885608e832c6413b8aac8e7b195417985908e170bc438b46e9836a06e42bb46e39d9645347f242e9845a0ba2370c1751c611b06326917a8ce30b1c338868c8abb0cac859855c8263196c13c81308d3f020487f4657844608a4158462f8a422ea22f3c607270d16e61e884cc8ab303140b4817c8a6703ac928452f855a0a04825452d81d248ba28bc3af066d0ece06e823701260eca24cc035018e41ca1cdc13b0932214c19441ef85e61a7a0b1d28907361ba2058c0ed02c5002e10286c10dde02c4004800b03dd144e0aa928a88ef19fc2b2865f0d35113633b8b568747171c3074351a01249ea14dc2b702f90a6601a8039007600dc7578e11076a3ab2003c2990e420bbc01c8037000e0be449a83511022219432a83a321be1f9c39d851705350e8e49480350b7e16ec46383a311990d4639082f9126a0bbc22688090caa4cd41a8444d8e420be449a8039006e1134439865522610e8e9c287750a4215c41d583a2889b09e413d8860873f19a432d852e869b16ec8a59386800f0be43908533069a12fc00343518caa21fa1a6c94b10ee23142ac8826800f24a43908533073e0bbc00385b9089a144c23b8964800f24a401d8065006a00dc32f85d10c5e179c8058523000e091471b8cc91c2e393c296870b1c8e40f43ef834d06a2499a2f3c0390bcd18be494803500720e8c2f3c5e7048a3db22f3c035007200ec719851d1c890e8e2e8865f2016148c3178007048a391c71b852d1c9d0e7e1778929006a09bc2e5839f0b721484128857124f2001c12285f11c6e393c317852d1c8d0e7e01a803b0b82144c3d2875b0ede1f9c1cf83a3216e0fb49c788e88b7320a42dc88c68a27144c2e0886f111116e64ac88790ab31954862933310fd14ce01c803711be205443487cf117514be21a86e28a2f09dc447444d889a47ac01a803b10e9144e01c803b0b7e217223bcd8f216d11862b8817a889b16e4289444b8fba1f1214cc87b126a24f414c844b11c90cd632f85710ab20cd413984a910cd112e498844b124e23c4226892d125219cc36987f50fe61e0436885bb0ca6208a226c5711b410a662258927125224c414c903108c2225c3fa878108991186494893105320d1c33990310fea14cc406884d05731e1421a82b92621) (ReplayFast.packedGroup 6 0x18be5b48aad218a042c3f3878106160c9c195862e8aeb0bbc25184a510ee1b8c2d486810d622e044878acf077618442108a650b6202142ba888f18551ac63408b9912820eec30884210b6202142ba81650ca61ac457d8a3b0b7e08b482146b194f64ba42df8c6e8b53172c25284a313de26ec4c986b1107e272a1ddc5cb0ae215dc21080ab25ee0eec2d4925704991ac68278a2109fa194c35285c30d621f84445860b0be225fc36b89dc9117151c2b892bb143520fe41f868111161844210897f0b6202142ba8a1b111f16fc974488b8ae2286c2df92e912fd1b8e17c87210906474437146c984ee1b2243bc2f910ee03ac177914d1116223c56588c116f5223e3908653120a223c329859111be268a482caab136a237e08584bd1d95230632a8591165d223e2c88a9c8dc712f4371488b8e4203ac63d487781d631f20fbc1f709a521d698a894e8d9f1b3c75d47778eee3d4a06ac04d01a915067458ef11e2245bc7a8434b8a820d2a426c5bb0c4903ae18080ea905302fc0be46f58dea427a3bbcecd02e6394a3b2c65d09691d061b3800c81d703ac17e84bc8deb213478946ef81ae10c2375c21110e91b3e0b98e3e8bcb237c75b45639e821bd47a2400d8f72003438340b3841e085443b82b51eb1000602a8db100021b3c3778765016607e473e45179d8a05cc724446d826e06aa1f9c72109790f2e07690928503440414043c38c66258a0b2c8290e81027604e8164800f1a1400343c1826a0f0a1dbc135111d0e5610888c083c30be40f043258b8e158a17dc3810a2d098e340913c84bf0e541924259870e097a07ec4cb01f9075e2f283ca82db1c043dc40eb85fe03ac0aa816d25ca12d41c3892a82db1ddc075c2fd03ae05b4131816d03ae2c84228891f1ea23b2c788892b05f60ee407592e50356053c38792771de105b612c816d0bee0e1c44583a708da46ba12cc1d705fa05b459085f7076e098c12c43b7870e46bc25a8159076d075e181816d164224141e084a3094a034448f8f5112563b2c7d282fb0772088c0eb81aa87832c84482891f11363d44542870f0dd601547ef8ecb1f4a3e4c1dc83c1006e08441f99108920b128c0b685f711160e9c8d7825908db0f646fd8df912b109660b68b2104b10f0678891651d1509661228f5104b2247c5428ecb03ae3e921dbc4cb08da068a17dc0cb019a3e3a0b6c3b7078205b40aa82fb126e4b943bbc6810eeb37ec49446e58096241217dc16d05f645321dbc3c102da055422883b70706248425a86810dc90f060b68b210bee0e1c1e092c50862109c06b84cb0292068a2d7c5a50b5e0faa1e0c16d070e055422884b50d020f04372c68502aa05248a68117050e039c54d81831a4e36b409c8125042249fc16943c1a1fa0f02227c18b1fd105b63bb816d03423fa20b6c6e5164205b459083990606113a2bac65f0aea1a6a0b6cfdf02da1dd2372cb210eee17dc5a88a89084e0e64227c8911e223d447658fa51ca24a6c372844e96a30e1c59bc0e1085d2cc63139350964306647f4477789963fa2236c4cb025a11b436684b48de7318c3bb918c84c705649728926816b030405a86f304c52c6629c884e9513035c8f14a85913206ac0a18eb881633cac73380c10015022e04580b08d1f0e2c34784b0950718cc31889588a933f847f68f9484b302fc0658e7080ef223412c85510a922b946538a8900ee2e4212cca850a9e09645418b9100ee3252542cae5193a2e9c03b8a84960703bc59f47298da61ca429e4afda58e06c24c4ca0f0b762622579d219034517e67c48fb90bf23eb255ec143026e3b7a140d07d03fe0a041564ab18cea1c5a4c4ca1112f6283c4d9807713112a6e6cb8d950305293601381cd0f8d28de7a88e5102d23c42511c09101ea05924fac2d90625276632e8ff692d32e841788aee8a4b149479c494b92d2242228cd09f0a32252c74f49d79c3a05cc74a48a7841a081c7ab48919122229a4ead01723c5274e0bb81751c3526f62748426936f04f409b8e94877304f40a18eba82db3c44765816d1ca1089611283b892df211c159496b9caa3d540b98ece92d324c40b9892c917f019467488bf06ca373a4b3c15b0959259605f80c51c11258e31582850d35237e0b98e3c80173cac733895f1db2002c79248cf9e92392c0b98ec686d7233c674836b11bd257e7998ed9056e3c920ebc1d71ed9256e0b381751e1525662eb82390b69249e25e892a9223242426a891102ce249a448c0cb112125560b6816f1c8525362eb824e929705cc71248a9826e050c770489b9152226a49fc1d920fa0932480cf8f12020304740493d818204e40054937897224aa49acf5112673edc0b58f10920324047c7427581b609d2498ce3d1caa17e4725492f80e601bc259492d9d6e3b3c2fc8ec692573f7c7c985f91fd524a66fc818288630e1c21840d581aa09d2493ceb70bf23b3a492cf491d8e059c786490b92163caa3dec7bd1ea1247e7658f5102ce3c42488c4d51212059c763490b9d6e059c7814909a0523caa480ceeb1f363dec74088fd8272240247cc8f911fa39040b48f0891fb05ac47e4905808e3b9a1e0c59b0b560f02082c6410c7e04121f3d1a107cd240615b800a912f011c44b436b919e0dac674486b8096011c76a407d80fa01e425847bd90d63a740b48e168773056c17141638f7a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8442a80b30a860c4a26ac4d5121205a4498454390ee0be48a640b390fe21540ca831305de226c39082f9022a1e6c43284770cfe405c3a384ad10960d8c1c188970a8641f48b080b31b621c4c0d88909107d21963cd889b11ba23a44328897125a242401b81b1116241d22fcc5f918c121fe390885503224864189887785de0be43f58911189a323453f8aed173e2fe4679903090e328444bd89a123ba26ca432cc4d191a2d2c53f8bf9101a31c23b4cdaf19ce366469488510ed1215618484ab10aa09c44294855872a1c84429838b124e2834882883e90a3030447e484d8716214a31bc661055e18dc34d4395870e214a059c39501663d8c1058f84907f31346458c2116964c845cf48318b76452a10dc21b085920564b280bd1ccd0dfe137939a84270dfc92d87dc8167084c059448d80ca0c9c43f41a7834e123460841a7834e30da03cc08100f210ba3cecb7d09162dca376c8151df5146e3ce8f52856b0d5412485cb2736146c15a81c727324bf22a0c0870dd905167f48541028a209e39086f2828b06840cc8541099a0f144138f091f623cdc73c8145017e06c48519164904f15044fe8c6505ea2e32401c8f712d223dc17a82f715511fae4c48a0c8f670bcc42647ab890a27e23b7c9eb0916277a3aec1f118351ce601d80391e3515067f4819f0a8116e605f828d15a515067f4917f099a16e40d083c5164215047f28ef108aa3f5a006c45500191cce04082e28e2f3edc7a881771ca11b8e7a881751d9514362868c788daf19d433b899c8d470bc45b7462f97622ab417a8b0c8c43440c4c68a2505e626d2300c0dd230917fe2ff848d090a29aa2ffca61091629622e0c6530ca2195456445a98d3e24e441382e28aef09bc4fa45759762264a2b8cb67163e2f4a1ddc9b9077628a22b0c6750cee2cd21b0cc5b1826122c2428c3885bb2af41b08ed680f70b7403d4531841e1582290c21320e514462668fe684cf099c5d0450d9c9a30d219bc3371455136e63c89b510ca268a226c0ef133d108671b8eb302e63c821e3d27d01962bf21ddcc271459099e1338c90872332345cf80ef16950ce672b82551d690cde4f789bb020e26a218fc5a30b362fec304430b86ce0db47e042e598fe32b4641427187160e1c308426781de2d320fbcbab160a1c5c546400186ca0f1c00040078e42001a0e5c0d50036183a003c007097a37e209ec04d00a60f8a075c5f11061001e075826f000d03ae3908007094a128c075813d12061f9209ec0eb05de31f463d80bb9726194c2c88b4281372e8454091dd169901ee16d8084808b013c0d1400785f207dc2ba868110ee10940c182ef000e011425186810136172c8278721098601ec19b850c80f71c8426185470d2e3b2c7d280bb027a28c403d8a5c827b18942b985c3155d02ee5528b7900f70a3c288404589461a0404d85cb209e1c8426184a517762dfc4f6890d1852232c19b85770b8209c45318bdd045a30b2003c1f709461a0443b809b26861c842e5904f098610940c180eb000e18448df860b0be20e44285833900f602ec06b824d056a079c0e5802f06b601147c98fd11d963fac7458f511efe084c1b8813d1225026e212865f0a420c7c468930a800f21dc39085cb209e07dc26185750d0210940c184a5094603ac17785470ae24d0c04d800704ce0b9418582710776294495d8a7c8777194c1d283bb17921adc5fb43bb8b7e4aec9748ab2861715c42bc85470aee250c95d88da85cb270c95d8a0a84cf2d9495d8b9a800f194c34b85cb209e1a14177848322663e4c7e88ecb1f4a1fa43f58007027e084484086d505ca1644168874d0e66099c93e80cf09b50b962a388c3172215dc52b87b301761dba04dc57126861c842618681084a060c04d8a0f17962bbc3108c8681371c8435185712686151c2618681084a060c5cb809b25ee17c417283bb0616294c54383ef0c010eee5da8ac10c422ff2185c22d0d4e0c2c83487f31ff61eec55a8bd115f10c2e5e78bd119250b964e48a1915ba276a04dc5470ae22e5c1f682e5094a17fc34985cb084a026c138893b0aed026e26186810306128c285833901361ef2172c9c913220b9450c41f790ee15d418582f9094a1a0425182ef090611341dd861107da108460a853103ee1a6c2d888710ae621420fbc64703ed14c62418aa50caa07da286c985135e279c3ae89768777172482787e30ae20eec47088fb11fe17a42df865121ad11362e4904f0e422b345bf8c2f04f219cc8bb8a6286170be422688770b92413c2ba82ef0b52184417f862f0d02120c34d865f07da1b5c1858a710ca608b42868a9915d609ec39c450da5d216fc62f430b97222aa45898b9b1492042c40181ed216e1fa43f390810f021cec298830b0a1a433236bd027226518be4d88653226616443f0898112ea404c89a45a9889a194c43b85c9209e1f8c2ba84a505de15c41dd88c30b521fbc42a45a9903220b441785e90b7e435a226c8770b92413c2ba872105de0be453c8b97214a423c84187fb20d211348a0457585f21b8c3408877084a060c17785750e42130c2d483370ae218bc6158b81159e42dc13c87e12026423c53243378b96128c30891bf0c1617c41c8850b067201ec3de824d08d20cdc29086b1a37a079a317c4830c5e194c2e5904f0a8e059489793590f562c0451d825b1541) (q (ReplayFast.packedGroup 6 0x6f41a682ef05ee0cf45538b91118615b2174c5bb05ea189427f82e8867b0cf43288a47162215945c7930f10b50ba62dd82f50c4a0ba43f0885d1479112e335867517110de6329864916f9078e6b08be880832c0c635403d80822e5c0208c83007a00646238a790cea1ad41bc81e305de06f42bb41e38cea45043f98ffb045a414c5a34041803200f402081e3173229145c18b6d148e2e5433a86490d861fcc368908b16c6107497b85ef0a01078e0f18c8105ea44b42b08b4883c7220c2c382f50896078c53b444b8cea0bd48a087f31ff61b6c0f18b448083006401e8041173201045c18041089514065c8880d1621112e5b68b11148e20345c885ef0ace0dfa020c04118920cd617a861b169101062258be114ce010402188230669112e33a844b066a13fe51f939514b50cd62f482f5045a45043fb87f31ff61b4436d932d113a140458e90b7066a2cfa225cb25272a2f6a224ca9f01de2c221e4c32b0b2e1e0c3ac43a597aa37b45de41e3835e0f248964041845a0bd422481e30b860e3402083a5092618720f1c2f511b22edc58d865304f61d442df81e3177d112617a8b2317b22ecc13d865309fd10ce13c86b685cf30148078bde85730214139856a80830bd4173403d807a312401e8c470aaa00f6020803d190506a661d8b0d23a21b242198448807b010401e8b9918ee19e427e8c1f0d4a09ec5a44041857231ec01e82b90352010463a844b0a9e31fa0d4cb9711ca19d436187f7210214a41788bf318ea2b9c2258bcd035114a633a86c30fe61fdc84087730d4e2fcc63a84fd068e112c5e685290a8e31b45e2865f229e45ac60e8b471f561c7498142b9807a150c5c885e30cea417c3fb87f521022db41a3854516220ae45ba4543807a150c5f78c711686203453a454385ea150c41890308a870bd42a18b24807b00f46248c470aab15545c14587988a03bc5994555966619dc2c3403d807a00621bcc7d318fd01065938c02807b15546418555173215545a4803d272a0bd402085891901010616c847714ca0104615403d8aaa2d241bc803d0b130bd4896856185ea27fa01ecb0b152200f463c437984f619f417a83790b82158487387e120264cb435285908aab16242aa8b970d720a1c07781bd18fe24ec981856c8d7319d435acae70e1629e22aac6b517261ad42aa8b748d6b19d413d82f520360bd435a93368b132d1c2c48b108adb198488f856d13ea12a43f245898cea1ad45a1458784f60bd442e85870b111ade085937c8c374c8460f45918b221b6c5324561986a158464c460785ee0bd4551456585ee0bd4553456189f61a921bcc67f0cbe43a42b2837908ee15b42ce8221118d13fe2e18750886f13fc21b87ca8a4f404c53886db167911862f98526803327f44138b8d18ca006462782f5169e4c84612401985ea00642b086070de60bd430d8a410b2219442308a7c8c371fbc60a46078c0e09e413d8a988c0f45dc9bc8655146913161c88c628033319c00c8c630722006463184c51742192430381ce898b006463182670032318c32482f50989006663380190c362e7c5c28ba117224e1c3fb87f321021b443be8aa916261adc5cd817b1492151c42d46b7a562292230dcc610032319430d86b58bba1b0c2c7c7f30da20ba617a91e4803300641748b9f170a2e849c387f30da21df455486b5268d0ba600c82e919162d2c17a85910caa194457686b519090ba600c858f0d6a31942b085dd05d21b0a35ac6610cfe43ba174c2f505d1163e2b085dd0d861fcc3688c650efa163c56346a58d4a194c21a910b0b1d150e42e87e123c913162ee856109890b9e1d286b680330064255425182f21b8200cc9fd0e420064627854310aa120c25e8c2519221ad45d184350ca60b9c12846b5886a32443298c8d17460f1c173c7e70f021124085893505f22bc2128c65305ea42dc644825108c2074c0918af080331c8400c82e7099a12f42f8854310aa172c80b8425082212b40aa87bd126a09043f190f91a7e356a339d22d1aa1187e75f8f3902ce3c2a30dc6750ce6312a2fcd14d123d0b9e390854305cd179625e891e85cf12f442a893505f2200c17342e98fe61b441744543833200621e3c2f50b761ae2173cc6105ce30f20b2c16520610ba685b8c5e85cf19d42ee86c31062319216fc7cf1e2505967fe82e881671794795409b8dc63eda00cc01904de215400c827122a6405c2d884ad026617dc39084bd1f223e8c1e38f4e80331c8442a8019060a0c0404d80b313fa0b7c0aa8117050612f4156823d11f102ce40180b281370c0418287210d0a05740ca819110e2026c93982ab047a05943d28e2f02ea38620b2c28702c9026e401809a85bf4cc40b141659e723e5c73d88a9017e06c4389874b05a6081c1068f7920fa3d9a00cc85500321a5c18982ef0e4202ce6308c650b761ad463387e11fde1b4c39386751669006642a80b300321c8425e893513f900663a3901701661c8442a84bd18c224ac1c3801905f231843f58911123e14ec37a40b3832a02cc42a81650626056c16f9017095a212c36641658e42057417782f9013720fc04d82e70b76186c30f935702c90b9e04d883f0b760b9a04dc09b19210b9e35a87e11fde404c1738ba3173e1c9c58940b393aa02cc0ad872110aa0c4c1778549107d02ce39080b305fe0b6440185f88167) (ReplayFast.packedGroup 6 0xfb430687f0812b1fc42a386be807b06bc05a8015007a06a40b48675270e1fd408487910f020254562815f15c904269c387f50f0219d4334813d16e9025626780950cd22b7c2a68ae4812b1d7460d91fd182d00f60d780b5007a05840848ad715b219ac04a861682130424327866b0c2e2e2c3858a6c807b19d401e8621025607da01ec675270e1fcc36881b7154e045417a803c836f4e1c3f986d10cea1df408a41af816a00540d78c4905fa2ba4267836109562e6435482f104f236ec640866f073e307a0d7c0b5002a31242678c81091612ac164416198f22b54335816083532e0c5688c450cd61c2c533416997262b8c33a870b14e9059633a8b950e1629da0b0cb870e1629a20afc4350a29042663c8b8918b21ecc53540b5816a4e1408440b58e42005408484cf097e17c41e285cb25ee09bc1bf8411209e15e40fe8fe91f263dfc95f82051d16095405a41239f2a3e047d38e8d10a23bca084c7210212310c5688c4723aa1f848098a67226a2e0a084c109024631ec095cae30cea443c3f08fef228229d2091c1230aca0d32091c675022b1ad45cb41098e42005408a85f10b964e14137841706fe15e40e0842521f2172c137904f127e133c25f81091efd04563178c8318fa47943f090131732278c5a4410b897a3eda084ca7b18ee07b45a4406380c61b0a02fc4e900bd018e33a8062812b192432a8ad680fb19dc599403d8bba16ec3be812b15c9005600c803d002a01f45c184c9037a1c8486582fd218e191c3318b9516c62dd45c78435090e157499f81d30e4a2e4a03ec015007a006409181090d5213240de872100fa312463e815f1902104c57484f7021610cc8a68d0e80fb1c8403e84c9037a431c35486ab215a175486582fd25f2198c04a811502c6453427b8041082613ec6218c7908660992091c109024504f63858a5a8247114c60c410982461c8408490511889048e97c81090e4201f426481bd218e1aac85685d521960bf43138663012a048c6408bc7027a31ba091c07d037a132408a8163229a0a9c08d8af309ee3eec189802b07b20f541e782f104ba2a5c0209213045628cc2ed8ae0822b49d49838af30be6187c09182f101de2b9204accc7230a025203ec07d037504263908131183d017e9a68115146d005600a8b990212005401e80190e422e0c5b6844b16ea10d45c98161096e417486c8b9506322e3c2438787172217bc02f4161886a2e545b1864d090e40c43fa87810f22111434483270656151c85f8b8e821300545cc8015003200f40b08109170612dc5ba8b95090e1e6486c8b8e8213006401e801502c22db45c185dd20621fdc3d18b63071a2dd45ca931902122e3a0b0cb9916da2e0c2ee90bd20621fdc3b68b7516c60e341f881090f122e3a091c6a9152e2d145a081231665005601e80150031057e220850c827b121c33791f88263306c0778b2a824713f4219411f81de2d0a084c3f10739018e33586771671005600a8a7b0e4232ac53b401580c600544df8c1f045a2fd42f6872118d21aa463e8c49178e32042208487079219345748c6f05e210cc09184fd03a60c9463b4015937e018c2f5822d0d52005417782f120420efc08f8109026204f4621844115a104f61e4826508822b7a098c72118f21104572410997de110455d4015826203bc335813d02d22ccc326866b01de10d40b28487206205840af87f50fe61e043c2934b261a4c7c22d845d08be09fc0848345002905a65f08bef08822aec08587bb262e4c3209ecc1908821c2c56241318e4231e42208c4515622b92031c9bf0e42018c53d871b149e296c53b8a550f820e341f881af0f6a29ca031c71b00c608b435483a5183e2fd46248c810792415c637406380c60bc41df82f105de408408f85bd02620e341f8813d039e315a09ec7f70fe61db42498ffb0742188c0b882ec82632fc43968bea823f4be45624063845a047c2de917d02622fc4396806311e62faa098c5bd22fa2f6a08fcbb91b362f0a031cbdb157604c45f0403d80c600f45cb40b79e72390c0b48f0a812b2704128852480f7198403d406b9ca23edc0bc8eca807b00f40318334807f223464b403d803200f403184c9007e01ac20a840909822d1c53c8c75045a429c0f680950fa23dfa04ac4ef0952025405b8117005600940ff8eff1e4205a40568e36816f24d43de82ef24ea047c8444095a37a18048c581ff084101ae00c803d00c606f401f8b4714f2132427a84c105d213dc25381b7027a025403585b1107602dc113854706260bbc36d87572102096c63a40b7867a04743f2891118f501ae05b92f500d6068a04ac4c909ee11a43e4819522d100fe2f9867f0e4613240de803f082a102420785b109822d1c2798a79108a15bc04a869b03ea191c330842d05de1b6c3aa87810e760d4c62e915d03510d4e36d90830ff641ba01fc4c9037a17cc33f87230a0a13d427b84c1094e0e3c39590b90b6220ec1a984770ade0cec04a869b03ea18a42168959007d0cd663f87d319050ba62f884c90e561724209813d036e472c8384063807a0ba42f8806300310ba6174833518f901ee03d869c866b0ba419a8b98867b0be43f289f4866b0bd419a8b3b18260f1c3f090130db629ba174c2e91726310c33a82f5067a09ec9ca9336867b290c3f78b2e85d300641748b83067a0de49c88b10867b))) (q (ReplayFast.packedGroup 6 0x1540ce84c1099e11441da80ab0532466442580e70402049428f8ee506da3bb2000c06300ba0654267889b032200f402b8cc70f360c4c122812f03621c3c38084f509ee12748f784c108a20ed405582991d9a1d6c3dc82010001067675b87b91db904be02b8063007a01740c880c1198e1e6c15c819502ba0c4c1778451025e002e44d800b016a06bc484412f9136023e7a48eab1e8a399c76c8fd90e8101760318057062600f404782f100ba0ae2047c06300ae0c4c01e808f1fe201760cd812d025e013c26784510a32247c485824502ce13dc492805d093a130402a83b501560a640428201033a0ee428f836706da3f120cecefb0ac6399a0b3c3b10981023e01e805700c60c4c060819d229a1e6c0fe84c103b6068c026851904724abc04783df020a0ea46898d4702ce35920fec1a30f7a13d4957840924e9076e59884a1093a068c2678519123e242c1228247255e49d406884e905320f148928399076a080490889250af6033c2e289110806199c435419d807a015c03181a308f213cc27b84c107620674341813d80ea146207cc683033902d609e80b480c7404402bc057033200f426385e480af06840cf803d0996131c18980c108a203e403186850d02001c1f9869d0cbe11f4350811d02360b74314862b00ae076c03c82a9066a08ac44d917f120221e4128836d06e63f32031c03d0332131c18982ef0182099c8a68063097a28da031c06300fe04720dfc5f51505018e2658063015608e426380f90342067c0df902d097a45fa07cc62d0c7618d431f80f8837f018c24d847d0bea07f4318863307520d4a091c3191f4500067748ee51cba000477640c184de03040df81228573127c45041bf8b9646f415c4123818206540c8819902450306137803d018206fc0da81bd219606340c2825b04e21d9215cc32920950ad62d08df0837f030418182b9056a06fc1a280c08573030418181bf05721c9483e834485730c940608303037e06e40da85c908360d14028907d057229340ff4345830a06241a9432581820c0c0c28189037e06e430882e706a506fe06081bd097903060df80c11fd106fe0df914d01820b7a0dfc31305fa06fa126c51b0de506fe060803d049a013c19283f3037e1302192c0c11fe600f40608313049a3fc428c82ef15ea146c133424d8b96068c23c84bd09ee4264223819d2442009c11886830ee217bc90a824c81830d142fc8345033e00f4265839d064a030495a87d0864b171c35d86270c5a11f458c8ef5109d03061ce907d068a06840cf803d0996131c18982ef0bee114413385cb22fe03041c28325127e0ca62b581fe818321e416e8335018201547f28fd11f260dbc60540c19e5222ec76b8f4b1e7a399477c80ed06520dbc06090c0873b0d140d0819f06a73bc47bf8fa51f262144745426798c6099c3f08fef0a4e1b1c5d1434586260bf401e84c709790cd601d80391ed10c960e6933c86333a247c88eef10a23df2178c68100e9099e631912d04cd0bb67f7937285d3030c24a42e782d24382164c62f22ae2e4417882f5089109fe7f88162822b181c351811484f33fc466381a284cb11e4029884284b7189c316847a84a306c43898d891d0a36c2115ce651e423b5c79788511e51084e1ba8880823f101c08f41cf8d0e4cba0ddc1cf03763f741b88fc683ef00dc01a8003024a382a0d7c2130a72160a0afc15f035d073e1b981ce83eb4b241f340598f1a01620f8c0810231078e28683f505ce2dc20e7c36d06ea3f3a0ddc36f06ee3f2a0dbc4a5094602120d7c5991e69047e08f81af036e0fd426b87931fde2ba40e78ae4836f2c1c63c8acb100a400a0d7c11f15862afc55c8805193618120d4ccbf1aa105a60e38a4c82cb134428e41618a6a17d20afc15f02d605d474d415f9dee05bc75340b5960a02d463c413d98f204ac09e910f0fce1f8439d901326de2dec3a18b14827b2d6c619412b9496297c0838a42823f323c6314075823a046c8a68074822b181c560410986f610ba03ed1071095010e0a8903c807b0054021872100fa311401e84cf099a010c39084ab03e23f9a03ec10900fa010c3908ae4821300540218721099e12ac245803d0a2101f60218721002a133c01e84cd095641945ca82f1190219d43858721099e12ac17e85ff1f65018e26784bf084e45fa021c04315a2010c5738043007a2aec03190310fe61b442b291331589018e574804380fa311c01e804300fa312488787e11fde018c0f18b6a80c717a4031407d807a005408a807d00862fcc63f864f20621fd43c8848b0ce22d1a03ec1090cea44a48874043807a047c0958c47007a047c0958015099e443c3f08fef099a010c2f4807d0d85010e00a910f0fc23fbc8348c41099e04f40218be6827b1c9c591412b825604f400a90310fea1e043348c1c827b2fcc095c6550bce443c3f08fef20d240c45f68015099e13340218bee823f312408ac1091905010e02184ae8213005488787e70f0219a460f40b5a2062aac51c8a9d0db641fc896404180822e3a04ac11f172500f601e85cb0be2025435590ad04de1cfc17e83a30cc60dfc9c287250766088c1754095835e00f42f880b5002a09bc0d485cb02122b9457386750c9202548a08a32821319d40b281090229025624587f50ff21e4436a80948213193c2458675221e1e543f384d30f22) (q (ReplayFast.packedGroup 6 0x131c00a418f8c6618ac9398ca10d3905b60b681150002198435e84bc82f3007c037811682db04540cc8934828b12ac0a2416799361e720b1c37725b9057e63189450a96251a0aec2410165054e039807121e504be8e291a907d1047e09c81431db1045617c800081f3168c969826f12ae4e6a060c2551eed02de6ce8cb71aa205e467c40b38abe356a058c0e12059024e3768f0e804f009c00e802504621762005c61f0162002c755408f870210a203fcc79181a0e4203bc3b10a1501d62b88bd6807b030405b403181520e3c1d483e5045e014c0184001807a0c1c000405d8cd64344346403d807a47d4000812f00ba00f4390822500ea056c25b8077229a1dda03bc7210d5624e417180ad04420bf485685d52592024a03ac03d00ba0004390815b05c6020c3b290ca807b00f4097807505e2017424f8007013601d401e805d093e12f203ac00100c61ff4047406380ea0174000822500c613a43fe84cf02b64624171820109820e644a588af016625ac4678375080a25743bc407580ba018c274800100fe00f402e822500c612740ad80d1045201dc3fe819505fe01d203fc0010ffa01fc047c2ff013501fe000805d02b60b8c110803d025e089403184e92312127449c882b01f2057426782ff032211a496481f522260d6c44d80010ffa04bc01e84511fb2023c08a89b700fd03e6000805d044a1ff48c482ff0c2201d648891030c3d018e000805d02b6441c171405d800204bc02e8063205e1dda031c03d00ba018c03a851880c7017401e812f00c61a0407c406380ba146402e8063007a04bc0008ff12192054c23c802505c60c14114844709aa184428d84c480c704bc00081a305fe09fa02ec11f025e000401e806309ee13cc06e92cd0762094c914917324ea009c0d182ff060a04b410d834900ba098c0b3405d807a04bc0d1812d00020b8c04182210b9a092c964842b0baa17448b691130682017430f4063825e00f40af8163031e018a0b1c11f02c61c842f2416382be49d408f81630762247a0b1c12f0499057e0af803d025e00040b6816301221a040c891bd04c905b61f9815e82c70bfc49a415f800200f409786f31fd2146c9668af50762068c17e85a9025a1734171412f833204ba09ed02105d504be0c6803d000204bc3fe84cb098e0b0c17e91f50e4240840b184bb07621bcc0af813d03c60674182891102d9067611487330b0905b663c866b0d8e1fd43c886c1183104f617e90210e4209bc2e6861107460b8c2f780810b0104be01e84c70bca047e3fe800081f304f401e40e58d0219744ec80070d390306060855b1df503060b581771c4902d605a80c104823e5a060c6cf1e6502d679981751d7501d6263807480ff3ce47c58ee3235a4e0203bd2750fc64882022d2cd00f900163e1881b0d410006000803d000a01dc0de8045016a331c17e807e816b00f403a8519123e036c25b82411382187c058c95b02de3bea022c077000a000401e8045198e0c0403fc1bd013601f406d92cd04d247bc27b849d0eb501f603f8524808b01dc0de8005000200f403a8519123e059c8f784f704d2127406880450fc901d67f8811d04f2453403a91ef01f211e203bc001061201da03cc25b00fa2cc203bc005007a01dc16f8191000a00f403b80790eed01fe4e98e3102f23aaa03cc03d0182000400280770f360b7c22880db048246140ca8269047a026c1da83b1053201e403f8721204244e48cc91bd01ce41140588ed910de399c4af8f3b05d23d22058cecd02ea3eea03fc4bd013501e6450824c80ef3fc48a6806384b6432c808405f92ca2054718405d8b6e0b2403b9102800b017417e805d0e4200f426584c7000203041848199000a058c30f823d023e256c005c16b1d3d001601e84c700ba1c8437981990342067c00083092042132c0608451023a4534002811b010201fc0998e01101200b401580e706764b8c82581e70376229c02f800b1e91017e02f84d102d63c3a02fced91cce1ce44af82e880bb00f4263800100ba0c3c0c091b1097a015a02ec03d098e000425e8f5106020664499400b82d63c32000c00b000206d40de803d030a0c0c0c687a704b62cc41be87648017000400581bd2021015e7658f1102de3eda005c18d00030c4c17e8000800b01e408e4001818200f4228805700c6133c02e8191032a0ae4663879b0002224400284790166002c0d8870f0e0207dc02a89d70f7204a475d8ec9056e08440e78eb5035e3b3a005c03d08a2030403184cf00ba06440ca80570572331c000800508f202cc448879b0ad222ec7a680b11e6606bc10881cf1ea90016002800100be018a002c06300ae13dc02e81950002039401e91ef000a212c100889103220304663879b05720574267831305de114405980b5001606cc4a581b113ae06bc387816d0671001602b8063007a13dc24e805d032a000407291ef112206440608cc70f360ae40ae84cf06260bbc22880b31fb2023c46780b50362145c4a5871506ce1f743758004800301740c8803d0182015c0318cc7032a133c18984510472091c00092cd0c0210241d3841908d24664073843d025e12041ad879b1f26067406581b10e1e1c040928ef0833b02c46b2903a825f1a0c0df4001862601740c8805700c6331c3cd8195099e13dc27a889b025e06c43878701000200f48f7824508a2) (ReplayFast.packedGroup 6 0x4c17b8d6c816700445fd80810239027e024805b053a00442d1859b013e18248e78d631b8a05ac6a2409f8092016c03187fd050e140c284823d0276005c2d681a9002214142bd87cd01c9018e2d6859b244e02ca02dc04900b619045b0816f00c608f4159809f015f00442d1859b015d027e28180110a0a03e42bd4063802201942d185030b361414307857b10fa2f8c6f58d0d088627a202dc049013e143c07384cf00b608f407f85a30b361824320823d0566005c0c781a900224a746a08063035e06ec0a040ff8c820acc00b818f035200442d685030a0a14242bd80ff0f9a368c072405b8022019419385a30a06166c282860f016615ec5f1810508e20a1c02d89490022140c28288d680b7004428285030b46166c307857b1b8237ac6af8de300b63432082c091002216b432082b312721f1a04fc04902de041400885a30c82166c04f823d0566041c05780ff80222fec04080fe820f190415980111b46260c4c28981020e263a07fc22700220b8a04fc0a9013d012602480f3891a130204fc0110b46140c2cd85050c1e15ec0994049813e0122059c0110b46140c2cd85050c1e15ec5f2409f8022168c281859b0a0a0904307857b17c631e49828da4809313041208399031e06a4267801100ca0c9c2d185030b361414307857b17c631e46d280ff1b96027c059804912a235fc6c540b38022141428185a30b36183c2bd8be301e6019401d80690ef610146f2401182ba004409f801f238202cc32085032646401c42b8916827f04fc00881cb02b24c8c0708387010a05742cd86330b5a18ac12c85930d3504fe0e580110c6618ac0ed813f0d8a1a6a09fc15d0396076c05986330c821414315869b027e151c156914d1b4626044c5897310b607020edc01106221a5c2d1859b0c1202cc03283270a062f8c50a82d908e24bfa0e5c62b0c664c8c34e415d8c6618ac0ae81cb0d3505760ae838b1bf2001c008815909d612b20e5c30d002106ce0d98215041235f20d9cdb3040e362a008c0110366072c32081db055a08f42d687b11a3d076e0d981cb1a3e00448b892d283af019419385030a0a4bfc43a41cb860a06ce008831305b2004423892f2827f18cc2d185030b361414315860f03ee1a6a099cbe3026500460088df88267019428189e9142a0cac4e240118022001c319862b0266055498281d7027d001e24f8006827f12b41c5869a82670044099872109d212f2099c1db0c6618ac34d801103b60e2c0998065064e16ac2cd8241077a04fc3908065064e16ac2cd8241077a12fa09fcd1f002202cc03285030952072c13941338022076c09985a30a06166c28284390446183c8f441338716168c2cd860f036603cc142813303b6102c00880b30a0a141c267849f09ba1f246c08065007635746d78d0b027e22fa0edc1d70a0a141c00880070f921a5c07f80b300ca0c9c2818dcb262a4bfc50941d78022075626e8dfe81ff019419386330c7e18e4281862b04420a7c07f40119bf21c8400884bc81e703cc6ab80cf1a9900460089282839f019401d8d750db21e3c38c8d731b0a4b6c6f5401180220b841f680b30c66140c2cd85050c561a6423a854703f608a48679099083a108c4178b291042206440b8679068e0e340eb41cb905a207c1958816802318ac31980110d3906fe26392188023076c00840e59aee080c6c64011899e039400841419b7a37043bf8d0081cb2a2c2d185030b3614140df8b61028208f430780e5219d05060ae84cf0c820acc0a041bf8d0a133c6b18065243a37ba0ddc06500761b64674871919f2352c91f8d48836706ec6b4820b1ad504ee6da813a835301941b6836f1bb9063e91e9240802301946f7836f01661a140328def1bca34440088cce828302cc342806500760c9c2818def1292358c6bb8d1106de05044c2881d13ca03cc0ea86de82bb18cc31582ff0d390396239836301661a1403283271bde25246ec8d1110b234ba059c1cf016605640ae800105b20e1c31985a30b3618ac072869b0dd215e40e581fb009e06343b4415d8166168c0ae831125ee347a0aec59b0b46183c00082d901cb03940e786330c82140c282862b03fa1a6a072c1cf016606cc0038395039e06cc00380b30c6618ac072884d0d3503962d180b30b36073c0d9830f0c1e001c28285070f92142434b921b17c64c5463840b3839e02cc0ae818f02ba02cc07281cf036622dc93981e282bb02cc0e7815501ca0e1c0d98133800e12b2059c0e5016602dc0b792cd1b7e356c0ba8d088167073c0d980e5070e001c0df8967016609140ae8d9500ca141428387c91ba60d94256814f1cbe005c099806500760f0c2fb826b03521b720c7d27302e1039600080e50c6618ac87640e583ce073c34b81b300ca0c9c2d5859b03ea0ef410d80e5000e130c0c788ee8437073c0f38155071606cc25641f5839e05541c58697036618cc2d186410a06166c282862b03ea05e42568275000e183c0fec2ad03ef088c8f441f5a29a073a0f3c1cf0d2e168c32085030b3614140008657056247a421c860e835306a40dd41e39e86356a0edc2d90ff9073e3199119000106fe39081b3097906ee6b48d9080271c643af8012836706746ff413b9ab204ec68b41af8092011c68d416f8ce648b4699816f19f106a610582051acd05c665f81a9196e05c4699419d899e)))) (q (q (ReplayFast.packedGroup 6 0x126404b83651d1e4b5473e4069850e01a2075c06f003e0534143814b00de1144075804f1cba014c73f84551d0e3a3427188b90d0a0144095889f07da1ffc0a6828708ae116409c82c319da33c402a828f051a0a441448e691cf61f2c42b879708ee08ec12284d9114a022c4b283431ff103ae0278e5d00a639fc22a8e8708a201440958e6d040e04e4037807301d61d34258868505a1061e1439366829b013c72e80531cfe3a3422a8e8708a20144736806f00e60534075874d007e1a1425984dd1d1503ae0298e7f1d060d9c028804f02561ffc72e8e8d08aa3a1c7368207027201540c390731cce139444f83f707fe0fec44a88ab01d6224a0a6c04f1cba014c73f8e8d08aa3a1c228806f00e6138c256406980de007c0a6404b840e0adc24a4039899e0c5c01d804b041e01a43b58763065e0fe41f78039250a1a1422884aa8363094c008802503e1022e0458e7303423e520d7c451003101661b9801908a20162045c1af02da3cac045816b022a3e2a045c1b11dba05b47958137017e022c38692ca811706c40458edc83671bdc38888988363067c7ca41af9e0606647ca416d831a3e52014c029064221ca0aec08304020d6418a88868207040c8cc407787a21672008c2530a7601dc2e5801081ab03a48cf828f0cf5034e2f99067027e1edc0ec40a788ce119421d843d08c618ec2518681094a0354003849f08a20f141f0859f0b660e3c7fb86f109723f7c7c98fd71fa23bc4372830b019e07e401d87670ed64274053820100d204d409c8ecb1f4a0b6c98040a7894a128c02680d1036e39440699175014d016602c87d48263071c825412b9cda0adc72e4105825631e207fc02709e5027e10c809e816f013c36540af850e0002050c18d0129027e83e852e812b06740b6408189ba009a020c095004e12a4253849f016e027c24f80b70952129c356804101020cf42ba40818dae1b4c3f986d1067a020204fc33d013d01060578040813f1ab44d189b513ee27a43109320812b02542b3802709d2129c2548612812b009c274849f094e12a413986130a8e1a5c18982ef0fb60ad421280a102ba02dc0208095013e27c2050c6ad0981009e01380a101f328244cf89b101de1c8450240e582622dd205ec0e513550286013807ba5f20002022c0450015009e0138a07004e041426780150002130420f841900f60b9204fd0310fee1fcc84086d10f8a42dc5094095939e27344cc9321135901064fd89ef13524c844dd4027820a199408280270982102407c8041140628244e88a05013e19ac17687e08083041401384c101f20eac000840907da186407f80a10fd21e8405e80950b7603c42a385512246010207fcc7d17ea32042dd85df23b21fa43d085fb0a8e154407f40f98832107c1f6807b035e280c50485bb01f21fa43d080f10a8e16c435041af883e106403d8000804f041426784c10812005450189f113c228244e885bb0ca647fa008c011004d06a600891ba8063004401840438022010a0c7c0110639060e008865882e300443eb416f8022060a0afc011054d057600892bc82a700441e741038022040a0a3c0110d2105060089038827f00442da413b8022191203dc68100f504ce16a82d7084504162608105140e26c450484f70992131c4e889f101ce27844d88a090ca6267c818827b27221fd49888a030b92483c50040b393de02cc4f540a18142041e04a8c78820b067427b40ffa24631ba07cd1d923aa194c56240f38d5e027c88640e7889a2812072c99701de271a06dc66b0cee269205ecc79168a2e542c78726812b025463e40b7899e0052059c99b01de26ba050d1e501424762057d1e50fc23fbc369872710c5028617a8378813f4764329864913d502068ec91d50ca62612032c1370361018e267836080b7028440a4049817a150201fc139007d005e2518016807300e4298403f840e22d200bc25b0921004e1068532802337e400980170c7e18cc02d84eb002201cc8d3818d2255005e8568013002e00fc024405b80262ca4008815300a6014402785051bde34bc98a88851bb10126008815300a6013c319863f0a061414895892f054a248c48c891b0a9637f201fc0490026007401f825300b5012600980110a06141441e8839105a20bc024864921ea19b42a5848321a5016e009806f00da01c403981150eb605c2024cb290022054c029804f0a0614144108839105a20bc2a58afe807f005c008801302a601cc057811500b648dc024803e80b700440a98053009e140c2828b29120e24540af8afe802f0044009815300a6014402786330c7e141400b912b00b613a4152814680b7004c00b863f0c6644ac0378073002212c427b40178022004c0a9805300a201cc26e84df063e016c5f1806303ae380c6e2823d002e21f2031c4df0022004c0a984dd00e60c7c02d8be300a6014411d81d680b72ca4008815300a6013c2818505123a254c4b083fd15fd01263208001016e08f41594013a15a004a01fc03f033205ba01fc0110b46166c30591ce802712f400984df1bfd004e0ea90ad16a6004a00bcd6302ee333a009c0f300b613dc0df805b009206a4267801100ca00ec31985a30c8218e4281859b0a0a18ac00b813b00c608f406d809f055a4a740d780b30c1236940d986d9023a046c0408025015a073c1cc845106462bfc01f887d15ee) (q (ReplayFast.packedGroup 6 0x390c1e28e7b06a20492085c03b08a240841c380251d7e061c77184b5220e056c16590b1050e1ac201dc02502ca042c0b7803b1f7505be1c38721234d05960bf804480773ce401d838712ce057e7cb81871dc6009475f80e913e611b4858870f0e02376c15b880682a306cc087411d831639ea012c02501fb06347dd407782a213ac07e403b819a02fc7d78e7b07ae063a019c0771f5100967dd8025005b037c7db4025823a3c2c01980251f6a3eec79c81871dc637247db89fd1c0200ec721814708a211540408fab25c20f441bd867f06b2057c34e802d0cc2046a0a3c3cb0e06427430a8399097504760cc8fba80673eec0ce8033198e19847db8073a28612f2019c0251b923c2c01e8fb7004e00cc01dcaf525f206c2019cf391f6e009c0c38ee31f6a3ebc70081af02c900967dd8f39030e3b8c0238dc902aa01cc08e811724e605bc7db8287005a009401e846b0d1e1374019926904a612ac7de88b11f521a140a3814d007622b47cb40739f7601cc26e8fb680e727f47db8f39029a05547dd81871dc604dc0238dc900663eac0e084ad0a2612ac039836307163ea47d78fbd007600e47b381bf26ee3e5a0e0cfbb1b9211ac0b740fd81fa05ba0dfc1472371029e0c38ee32526406405341bb8b3a1f7c3989181242e11820a6c0c5029a390a0dbc4e91f6d063e06280bf1c86488473d4187833e3eea0bcc01112a905d62758fb682973e5c106814b1ecd05ce7db802713f905b681084c2829f08d412181532441053606680bf1f6e3ebc9198e7a82973e5c6e48207042208547bc8f8b1f7a063c0169196818f3afc85882ab00020b2a025c20100460884111821701163e5c7de8f7906e20adc0258213018e3ebc1d88e42827b0a0c156413b86d20dbc7d5831b1f5104ce16a827d0559008e10f80228233466c17d40ff89da009a07ed15b0959039618d92c3075a4a7c29c81cd079a04fa027c227009d01ce1c3919080e30864011402f870601c496a8223005e0724039894d24c5037e270801c812f131c06940818de6025c3b7407b8102010603d8c1d16ea308c7db807b097a01ec60f80e5183a06f4020407b80f62782040c11513c1006e1ab801a803b007404040d3803a03fa065c01d0265009e00e80268083007402040b7803a2182056c01d036d025600e896e812700743744085803a1eba039c01d24bd01c600e86c480df00743d4406d803a0cca029c01d1091014600e8846809f007483b404d803a2102018c01d0fc9008e00e88348043007406f401f810a0076412800125f200840268053003a007c1f1806d104a008c47188ed11d60d3417a88bc8047007c00e80d280430134029801d003e0f8c010806e803f06340cc804f104a01b40388019003a014400f889d00460c04182800b015a257c929816b0125008e412806d00e20134000801d00a613341c9801f00460be4005803d126a0c4c91482a3259200c2038c19d104901b603681bd009a01b4263804f0196068a036c825022a01b2037cfd911cd01b604a882500de01b4038807302f21d6c0054095831a02dc0378825000201cc1838303023212d2022c0450135007606580950042014c00e804d00e604ec59b92c5060e06341c7830906060fac07e825306a904ee04a882500a6013c26784e709de11e400a4095904a000441282f9126a209417c801d04a600f202ac4e509d63fa2010c095060602541838021104a0254028804d009e0c2402a816d11860bd405691471dc624f47bc41198d0244ac0bc8643055d03f6028804d009e0d4a069c053009a3f6204ac095019701bc036807100e61d6a04ac825009e013404a81a280430084390893a8043008406589708043110400e802100e2432c8fa82fd04de493c61882530279032e45988d501de25b2056c051009e3b8c053cf79056e3e5a025c1390095006e08c80a7052e053c89d92e50d0617cc391913b0716419c10e80a7052e053c04285670d2602b497a840d003640148e485af04be0e5c06580fc814f44ec1c59067043a1a0c2f9872301a64b940428007014e038c00d80dd22da4b3c12740d388ce18b42f980d307c244942cf813a81a7217c316913b01a643c4301813ba15612ba069c63b0c5a44ec989869f071e173c06940a78c5a029c1f14119a2760e2c833821d0d0617cc39184a10f3e10fa075cab70d65032e3308847027502b61ab90e8812f326c3d5403386fa137401940698662043a02ac05501d639ec0348e6702ea05e472b405580aa03ac73d405580de01c40368097003a02b42eb801f00420bbc02a81191016395c1498e690f7e052a02ac0551cee013c72e8287060a0c1c0458e67019605e472b80e913e5025e0348e671c1201bc00f80970232395c0b9880b01d639ec1498e6910ae40840a5c83d05e6204a075c05505fe39da04bce0900d2016c73380551cee013c72e8287012e0a8472b80e902e627ca04bc0551cee0b64143804f1cba01a473381371c12016c0288e6d1cf605dc407883905760c1404582050492074c0f282a3105a395c325918f0e5d01a602a83071ced015602a81791cae013c72e80eb00a204ac1db81391cda081c433405580de007c14380691cd201541228e7b051a052a02ac287004201a473480eb00a2013c0958e6d040e397409c80531cfe01547048035030e395c1db828d0e0e39ec11d808b018e) (ReplayFast.packedGroup 6 0xfc2604065808e04e445140578a8e15440bd8b3e809716fc50a4045871206a40a9842e808712f401fd2f9000203e200dd273022e052414181a30266204200bc303060e063400b8185037a0c2401f804320fa0a042e992c90a5e0ab48f382ab00360dfc041863d0c8611ec59b80771256041a021c185060e06241848353030a0c0c0dc81b5037a005c0c68043097900fe0dc81b5037a06141818017060e06340218189001a0c240458001007625e401f88f100420b1c0608022808701e47ff403f8606063400b81bd061206e483e824925920b9c0b4837f03fe412c26d936101062cdc2a4401783121a043908303001a06140de8309036a06e4183818d002e001425e83530fba085c2bf803b1bf63db402182931d950066069851b003100ee00089868073200450e8c78806f02f44e54033804e13e200dc35700364b5a017c2f905b209bc18981850cc21094049818d03121a8434d863704e219fc03b8281024500b607486fc8053037c25e402589d203fa002c0ad0009008e0958e76804326544c082f3134d007608a844f12690046318863b08f5001e003911c801b003407e814d1e71003600e8011001a3eec0c68e00801b3eec00e84cf030e3b8c0128ebf01d204d4011800d1e7201140a8400d803a133c006802300423eac1bd80111f6a061c77180251d7e03a409a80471b92038405884290b920e640148451091216741ac92e107b63ea418a85ef02ba221c196813f003e1d8c0ab86ff1f2e044410890b104663e2a014c01d099e008c0c38ee3004a3afc444801d099e00847d5837b0302012a010c00d003a133c0088fb5030e3b8c0128ebf01d204d4023836908aa3eec0118021005a03840148fa9005e00cc1cc80af025d00ce0508426805f00447da81871dc611541b480251d7e03a409a8497238601a41cc855727263ef2016c0251d7e061c77180451111008e1f680111f6a009475f935508863edc1d5816d067d00360118e7b00223ed40c38ee3004a3afc1e2802f005a00347d5402f80223ed41b48fab005b0f447dd402380463eea014c381005d008e00e801100523eac0168022805f08040a58157003d00b60088fb5030e3b8c22a80d707ae062c2678011004a3afc0c38ee3008a3edc44493550756023a014c01d099e00440128ebf030e3b8c1ee8029005a062c70080d706f610a47db83ab26aa2222016c02907ba133c0088fb5030e3b8c0128ebf01d204d42288485203a3ea408786fb0ec2008c06b837b0f1610a418a8399080100a600880290047062c700401d804a00bc0198fbb004600740c58197001500a60128045032e139c1bd804a804700447da81871dc611547d58fbb08a20dcc1b7802c803b009475f81871dc604d401980231cf600bc22880111f7600741838f9701aa3d9c7da84551f5600dc0238dc90032037c273805700d60364948823d0bae08dc045857d206e0844428859d0dbe3de401485a702824d9200ec0250136007400c4033805e00447da81871dc6009475f80e900660b04017803300223ed40c38ee3004a3afc0748fb7073600e464d403380223ed40c38ee3004a3afc074813500ce0dcc1b7837706d204ec7d78fa91f7a3eac02280b71f2e00cc09387090e061d3c37b803b21620f0424782ce8077498c1d783ab00d500ce0c38ee31b920adc0728f78805f3edc017859513f900be0088172805b00cc7d7402380223ed40c38ee308aa3eac228802526aa121c01181bb18c5008e0168fba8023061c77180251d7e03a409a8dc71b86004426780231e720534017803b22f206b438787110e021bdc3dc8ddb021a114421a865b04ee0b149038f970e6e4a4c14a820f1f7900ee0088023004a026c01cc0df1f7500be00880231e72053426781871dc6009475f8135006e011c01c80451f5e00bc6d8871300c900e600880231e72053426781871dc6009475f8135006e011c674802f036e3eba017c01100463ce40a684cf030e3b8c0128ebf026a0d9c1ba836d1f563ef47d4831b005e06b438787010f72376c22880a6805f008c012852524d2026a011c1750021008601b8d3720e6000437d92a4802300447d7802101060d8c1c1837d07163edc7dd802301fa004479c80731f7a3eac7d48faf030e3b8c0128ebf026a00dc023802f1ef204c47b3820f00720daa017c037008e08244694023819a030c08e8f38804300447d781871dc6009475f80e9026a00ec0ac8853096a114434281250e121c1c3a780211f2e008c01f8f7900e2022c10882d28043061c77180251d7e04d401b804700421a5c0458fbd019e0dd42904023850e061c77180251d7e04d401b80471f2e42c4011808b019e084483992ab06ea3ea40178fbc8077009401d809b00e701cc3308000807700447d78f39019a3edc03984bd0eca056c0af4011802203f479c4011870e00ec025814d1e16061c7718dc91f6e00447218089004a3afc09a814708a2405c2559041014a0e6426192090861012e78580251d7e37240bc8056807700940b2810b00763ea47db83ab098500ee085803b09863eda01dc03b08a205bc1c380e102b2007c0c38ee3004a3afc0748135006e3edc0258307018d05be01d8451030e3b8c0128ebf01d204d409287010e1e3ce40b791ab1c8505be9668fb6821700ec22881871dc6009475f80e9026a042c32e9001241241ec96689bd0dde))) (q (q (ReplayFast.packedGroup 6 0x5e06e882b0561004e006819d003a068a008c00d033a003c069802524e6002404d400f837a003601f8043022a013a005c00900f9000e01b80031362039c50440038006001a004c2f9000f000401d800905de25e44d887bb21061fb43fd800b000e26c43dd90830ff602849bd833680172314038872700e500260068001007626c417980768007005c0014007814a0022001c0070005002603d800900d62e4c17a8a028013002405d806a80132eb40358a2705ea194c5ae80eb151d000e00189f4800b06f404b40038016000c436821f00220c1412e819f04da09bc01b812d000a00c400481e509b6024c0258a0901b61ca42a38039069e4b7a004c003033e002c1828301002200dc096821f04da001400689b1011e008407780828007006c005823d04de0c24017811f043e0044180800d060a004c02f80031aca00647188e67006a021c02480a3078a1b9c37c87050a5a04a4755845100123d5400790d502c24bbc1908170801f0e2c0144009808e085443481631e9202147a64003808e08f4236870f0e021c7c0048e09004623243d692b70006003c1e2803308a2081c0f991090a560d0c1b1835f1c91008e15b803280131c4484e870f0e02028c00480870f5a41f40114013801608f4015802d018a004a016c00b047a0c2401580c900c2065400d8233047e09b4017811f043e0044180800d060a359400c8efb1e9200b407681531d564a040d080b9010a026439a80d3008900ae0ca801b001608f4008802f060a0c2401580191c623bec076923921221eb2015c02b1c4a0a6c019d07d1c7100ae2368711213a1c3c38080a3247600243d682b720fa3c0200dc00b047a0c24017811f00223b6470e80c503561c4484e80a32476021c76881951cb90066436895e80270684729400b802609bc0cc8f6f0016006a009c26f0026002e1808305055a18f40054013805e0c0400683050612004c00c801b1db60adc7ab842d005600ec146811b1d61006e01783010082003200cc011005e0c04184819b1fe2006477d8f1d1d56064c0e281c310f5006600680410065004e1378011005e0c04006830904ba01e400c819b1fe2004c00d80339dfa39a42dc8eb080330c04006807904de0044017830904ba014400d8d791db63bf400c80330ab2033471a814f1ed5006e1458a9d00d22a4c54a8a2f0bba08b400d40519e3a0106145803a80673b6c0be8efc80273aac77d80131e39006e1068143059a1d2438c81dd22a2327c23f825680333c7476d8e6910523bf2008c00106020c24008803d047a0c0418282ad0c7a09bc005c183001500461848011099e066400a80d30942127400d401186020c14184801100fa08f41558000802300440ca802f0602003418280010332064404f8fe900020a1c137830924e6006496680751bee394c01a817700b63b647a08f2506de0192008c0f504de0c04182830924e600cc071809d000206640c8801108f2455408482ad07a605c2019d2730002066488e824c805f0c04006830506123ccc01780b51f4a05ac0bb8f051c7e06540c892cd24e622a44048f9d0066233402c8fa0805f0c1401781991f4d00be182802f00823b82017c3051e0a0c24799813700a2068473b80bf03561c3c380802f079501461828fa68083067c7d3402982aa00c2005c04101260c2402780430082024c18480510052009c02b835d2332002a02bd253060a04f2028c093009f026c38b8a2312690106020800d05ea0cdc26d80db0b7625e48a087f30da203ca020c37904ba01042868baf0b7647643f48a470f4217842fe85470aa24ca2020c00d136201041bc866104ba015c63c8b1504d209b408285eb20de1a543fb87f50fe601bc82686d10bae473487a805d0b1a2e9411a80a904ae148c8db92fb15b648140f4804f170e014404a81d1022601b202bc37904ba17748ec87530fc23fbc523906f00ae2c5a020c379008101761848717005301f401e800d0292328493980291bee0ab4013915500ba01fc37982f500c6059c5c4853f0f3901d61d5853680df2d8c17a807480bb0224379404197022cb45874037805e27c200dc00106120c04182801b266201f2017ca0900ee267c01b89b10e7a261c17c802f14064e443298040806f26c44bc805d134a477413d8037037a020433a85eb0d861fcc04981ef130e0be436887f50e8a1fdc3d0822d08a21aa4045831305860b5c15f82bd024203b410281ed03d6287c03784db0b76098404680f107da00cc97390f521c602b2046c833106e151c0bd8a170ca2162c2a98437011a1f6202ec037037a02044d889790cea17ac36187f3012607bc4c382f90fea1e44077864906260b0c02e868b0906015c01980cb09b502064d889790cea17ac36187f3012607bc4c386d10fee1e8412e826f09b616ec29e854702f602ba01bc0a704de27f433a89b112f217ac36187f90daa1fcc3688451012607bc4c382f9010202cc0d28c9f21ba051405688f5006d02be87a80ad967e03bc50b40a78126136c29f80b2809716ec02540a580ee26c44bc802f0ae6261a050c97d145501961038064807f063401f408582aa021201fc03f2021008601f8020812700fc1dd408f807e32a203ac03f00e9022601f81a6805300fc0144083807e23c203cc03f25e101de01f8a0680e700fc4d34071807e28b2035c03f18f501a601f8a9e80cf) (ReplayFast.packedGroup 2 0x3c8f780ab03c2007a008c00f001a13d402a84f0801f00342678015001a067400780d3070e000433080250942004400b9273269a026c12280910c02040408c801303be41e402984690206466402686570b4a03ec1a540178eea247a009c38724e64d340808016802300340ce800f01a6009423780110025)) (q (ReplayFast.packedGroup 1 0x54005800d001e47bc00080072316045c07b81bd000a068c24e80090266034401e400b8292001e00681bd0016003400384cf002a0044013849d00ce) (ReplayFast.packedGroup 0 0x600340ce800d099e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23834 : (runProg 6 (evenMask 217) (s23834,get4 s23834 0) p23834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h79 h86 h91 h95 h96 h106 h109 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23834 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3963,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z970,(R (R (R Z4878 u45 45) u78 78) u109 109),Z970,Z970⟩,⟨Z2052,(R Z5746 u127 127),Z2052,Z2052⟩,⟨Z2895,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z172 68),Z4297,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1270 121),(R Z5296 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2241,(R (R (R Z5836 u45 45) u109 109) u127 127),Z2241,Z2241⟩,⟨(R u121 Z3028 121),(R Z7023 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4574 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z5411 u127 127),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6130,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3422,(R (R Z7331 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u79 Z735 79),(R (R Z4784 u78 78) u91 91),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u68 Z1857 68),(R (R (R Z5550 u93 93) u106 106) u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2716,Z6422,Z2716,Z2716⟩,⟨Z3710,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4016 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),(R (R Z4897 u78 78) u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2072,(R Z5770 u106 106),Z2072,Z2072⟩,⟨(R u57 Z2926 57),Z6769,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z228,(R Z4346 u91 91),Z228,Z228⟩,⟨Z1326,(R (R Z5326 u91 91) u127 127),Z1326,Z1326⟩,⟨Z2275,Z5864,Z2275,Z2275⟩,⟨(R Z3103 u128 128),Z7068,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z503,Z4611,Z503,Z503⟩,⟨(R u65 Z1698 65),(R (R Z5453 u91 91) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2607,Z6210,Z2607,Z2607⟩,⟨Z3501,(R Z7419 u46 46),Z3501,Z3501⟩⟩,⟨⟨(R u95 (R u79 Z751 79) 95),(R (R Z4806 u78 78) u91 91),(R u95 (R u79 Z751 79) 95),(R u95 (R u79 Z751 79) 95)⟩,⟨(R Z1948 u46 46),(R Z5570 u93 93),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2741 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3778,(R (R Z7726 u64 64) u128 128),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4190 u87 87),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1116 86),(R (R Z5215 u87 87) u91 91),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2140,(R (R Z5791 u45 45) u109 109),Z2140,Z2140⟩,⟨(R u121 Z2943 121),(R Z6844 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4390 u45 45) u93 93) u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1367 u31 31),Z5371,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6002,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3209,(R Z7148 u46 46),Z3209,Z3209⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4648 u45 45) u109 109) u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1765,(R (R (R Z5483 u45 45) u91 91) u109 109),Z1765,Z1765⟩,⟨Z2661,(R Z6282 u47 47),Z2661,Z2661⟩,⟨Z3570,(R (R Z7467 u64 64) u128 128),Z3570,Z3570⟩⟩,⟨⟨(R u96 Z804 96),(R (R (R Z4841 u45 45) u78 78) u109 109),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1975,Z5675,Z1975,Z1975⟩,⟨(R u53 Z2759 53),Z6562,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3827,(R Z7799 u46 46),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4253 u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1192,(R (R Z5274 u87 87) u106 106),Z1192,Z1192⟩,⟨(R Z2215 u47 47),(R (R Z5819 u45 45) u109 109),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2976 121),Z6934,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4516 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1439 96),(R (R Z5392 u45 45) u109 109),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2484,Z6078,Z2484,Z2484⟩,⟨Z3357,(R (R Z7247 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z607,Z4696,Z607,Z607⟩,⟨Z1817,(R (R Z5508 u91 91) u127 127),Z1817,Z1817⟩,⟨Z2692,(R (R Z6345 u64 64) u128 128),Z2692,Z2692⟩,⟨Z3637,(R Z7518 u46 46),Z3637,Z3637⟩⟩,⟨⟨(R u86 Z901 86),(R (R (R (R Z4860 u45 45) u78 78) u106 106) u109 109),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z2024,(R (R Z5717 u45 45) u109 109),Z2024,Z2024⟩,⟨(R u53 Z2810 53),(R Z6662 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3873,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3985 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),(R (R (R (R Z4882 u45 45) u78 78) u109 109) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2058,(R Z5755 u106 106),Z2058,Z2058⟩,⟨(R Z2906 u128 128),(R (R Z6730 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u1 Z180 1),Z4305,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1291,(R Z5304 u87 87),Z1291,Z1291⟩,⟨Z2247,(R Z5842 u127 127),Z2247,Z2247⟩,⟨(R Z3073 u64 64),(R (R Z7031 u46 46) u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z453,(R Z4581 u106 106),Z453,Z453⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5415,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6154 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3428,(R Z7358 u46 46),Z3428,Z3428⟩⟩,⟨⟨(R u95 (R u79 Z739 79) 95),(R Z4792 u78 78),(R u95 (R u79 Z739 79) 95),(R u95 (R u79 Z739 79) 95)⟩,⟨(R u68 Z1863 68),(R Z5556 u93 93),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2722 53),(R Z6440 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3725,(R Z7649 u47 47),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4025 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),(R Z4901 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2078,(R Z5777 u106 106),Z2078,Z2078⟩,⟨(R u121 Z2931 121),Z6783,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4354 u91 91),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1334,(R Z5333 u93 93),Z1334,Z1334⟩,⟨Z2287,(R Z5868 u127 127),Z2287,Z2287⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7079 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4629 u45 45) u109 109),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1726,(R (R Z5463 u91 91) u127 127),Z1726,Z1726⟩,⟨Z2611,(R Z6222 u47 47),Z2611,Z2611⟩,⟨Z3538,(R Z7430 u46 46),Z3538,Z3538⟩⟩,⟨⟨Z773,(R (R (R Z4812 u78 78) u91 91) u127 127),Z773,Z773⟩,⟨Z1959,(R (R Z5576 u93 93) u127 127),Z1959,Z1959⟩,⟨(R u117 Z2745 117),Z6510,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3784,(R (R Z7747 u64 64) u128 128),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4206 u87 87),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1123 86),(R (R Z5228 u87 87) u93 93),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z2159 u46 46),(R (R (R Z5795 u45 45) u109 109) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2947 57),(R (R Z6868 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4398 u93 93),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1403,(R Z5376 u106 106),Z1403,Z1403⟩,⟨(R u79 Z2436 79),(R Z6016 u46 46),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R Z7166 u64 64) u128 128),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4663,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1787,(R (R (R (R Z5487 u45 45) u91 91) u109 109) u127 127),Z1787,Z1787⟩,⟨Z2667,Z6294,Z2667,Z2667⟩,⟨Z3582,(R (R Z7478 u64 64) u128 128),Z3582,Z3582⟩⟩,⟨⟨(R u65 Z843 65),(R Z4847 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1990,Z5687,Z1990,Z1990⟩,⟨(R u117 Z2782 117),(R (R Z6568 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3835,(R Z7804 u46 46),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4265,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z5281 u87 87),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2220,(R (R Z5823 u45 45) u109 109),Z2220,Z2220⟩,⟨Z2999,(R (R Z6958 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z389 1),Z4545,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1471 u31 31),(R (R (R Z5396 u45 45) u109 109) u127 127),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2491,(R Z6092 u47 47),Z2491,Z2491⟩,⟨Z3380,(R (R Z7277 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨Z654,Z4721,Z654,Z654⟩,⟨(R u4 Z1827 4),(R (R Z5531 u93 93) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2698,Z6354,Z2698,Z2698⟩,⟨Z3647,(R Z7542 u46 46),Z3647,Z3647⟩⟩,⟨⟨Z917,(R (R Z4864 u78 78) u106 106),Z917,Z917⟩,⟨Z2028,Z5722,Z2028,Z2028⟩,⟨(R u53 Z2820 53),(R Z6678 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3877,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3993 u78 78) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z987 4),(R (R Z4888 u78 78) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2062,(R Z5759 u106 106),Z2062,Z2062⟩,⟨(R Z2910 u128 128),Z6734,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4314 u91 91) u93 93),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1304,(R (R Z5311 u87 87) u127 127),Z1304,Z1304⟩,⟨Z2259,(R Z5852 u127 127),Z2259,Z2259⟩,⟨Z3088,Z7038,Z3088,Z3088⟩⟩,⟨⟨Z464,(R (R Z4589 u45 45) u109 109),Z464,Z464⟩,⟨(R u96 Z1649 96),(R (R (R (R Z5423 u45 45) u91 91) u93 93) u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2582,(R (R Z6166 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3470,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R u95 (R u79 Z743 79) 95),(R Z4797 u78 78),(R u95 (R u79 Z743 79) 95),(R u95 (R u79 Z743 79) 95)⟩,⟨(R u117 Z1903 117),(R (R (R Z5561 u45 45) u93 93) u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2729 53),Z6450,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3756,(R (R Z7682 u46 46) u47 47),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4034 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5198 u87 87) u106 106),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2082,(R Z5783 u106 106),Z2082,Z2082⟩,⟨(R u121 Z2935 121),(R (R Z6792 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4362 u91 91),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1338,(R (R Z5355 u45 45) u109 109),Z1338,Z1338⟩,⟨(R Z2292 u106 106),Z5958,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3180 u64 64),(R (R Z7094 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4637 u45 45) u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1736,(R (R (R Z5472 u91 91) u106 106) u127 127),Z1736,Z1736⟩,⟨Z2635,(R (R Z6232 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3547,Z7442,Z3547,Z3547⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R (R Z4818 u45 45) u78 78) u93 93) u109 109),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1965,(R (R Z5586 u93 93) u127 127),Z1965,Z1965⟩,⟨(R u117 Z2750 117),(R Z6524 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3793,(R Z7759 u46 46),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4216 u87 87) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1127 86),(R Z5251 u87 87),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2189,Z5802,Z2189,Z2189⟩,⟨(R u57 Z2951 57),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4410 u93 93),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1419 u32 32),(R (R Z5382 u45 45) u109 109),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2472,Z6030,Z2472,Z2472⟩,⟨Z3331,(R (R Z7187 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z583 68),Z4679,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1802,(R Z5494 u91 91),Z1802,Z1802⟩,⟨Z2677,Z6310,Z2677,Z2677⟩,⟨Z3589,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨Z859,(R (R (R Z4851 u45 45) u78 78) u109 109),Z859,Z859⟩,⟨Z2008,(R Z5704 u127 127),Z2008,Z2008⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6634,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,⟨Z3854,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4276 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1224 86),(R (R (R Z5285 u45 45) u87 87) u109 109),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2230,(R (R Z5828 u45 45) u109 109),Z2230,Z2230⟩,⟨(R u57 Z3003 57),(R Z6978 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4557 u45 45) u106 106) u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1506,(R Z5402 u127 127),Z1506,Z1506⟩,⟨(R Z2501 u128 128),(R (R Z6099 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3386,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z660,(R Z4732 u127 127),Z660,Z660⟩,⟨(R u4 Z1834 4),(R (R Z5541 u93 93) u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2703,Z6378,Z2703,Z2703⟩,⟨Z3683,Z7567,Z3683,Z3683⟩⟩,⟨⟨Z940,(R (R (R Z4868 u45 45) u78 78) u109 109),Z940,Z940⟩,⟨Z2033,(R (R Z5729 u45 45) u109 109),Z2033,Z2033⟩,⟨(R u117 Z2835 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4008 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),(R Z4892 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2067,(R (R (R Z5764 u45 45) u106 106) u109 109),Z2067,Z2067⟩,⟨(R u57 Z2917 57),(R Z6745 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4330 u91 91) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1312,(R Z5320 u91 91),Z1312,Z1312⟩,⟨Z2267,(R Z5859 u127 127),Z2267,Z2267⟩,⟨(R Z3099 u128 128),Z7058,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z490 u106 106),Z4600,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u1 Z1668 1),(R (R (R Z5430 u91 91) u93 93) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2598,Z6178,Z2598,Z2598⟩,⟨Z3489,Z7401,Z3489,Z3489⟩⟩,⟨⟨(R u95 (R u79 Z747 79) 95),(R (R Z4802 u78 78) u91 91),(R u95 (R u79 Z747 79) 95),(R u95 (R u79 Z747 79) 95)⟩,⟨Z1924,(R (R (R (R Z5565 u45 45) u93 93) u109 109) u127 127),Z1924,Z1924⟩,⟨(R u117 Z2737 117),(R Z6482 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3762,(R (R Z7711 u64 64) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4040 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1110 86),(R Z5204 u87 87),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2105 u45 45),(R (R Z5787 u106 106) u127 127),(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨(R u121 Z2939 121),(R (R Z6817 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z330 u87 87),(R (R Z4368 u91 91) u127 127),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1355,(R Z5363 u106 106),Z1355,Z1355⟩,⟨(R (R Z2395 u106 106) u109 109),Z5974,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7124 u46 46),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4643 u45 45) u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1761,(R Z5478 u91 91),Z1761,Z1761⟩,⟨Z2649,Z6266,Z2649,Z2649⟩,⟨Z3564,(R (R Z7452 u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z4824 u78 78) u93 93),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1971,(R (R (R Z5664 u45 45) u106 106) u109 109),Z1971,Z1971⟩,⟨(R u53 Z2754 53),Z6546,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3806,(R Z7766 u47 47),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4241 u87 87),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1153 u31 31),(R (R Z5268 u87 87) u106 106),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2209,Z5814,Z2209,Z2209⟩,⟨(R u57 Z2955 57),Z6902,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4480,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1433 96),Z5388,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6050,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3351,(R (R Z7201 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z590 68),Z4685,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1813,(R (R Z5502 u91 91) u127 127),Z1813,Z1813⟩,⟨Z2683,Z6330,Z2683,Z2683⟩,⟨Z3596,Z7501,Z3596,Z3596⟩⟩,⟨⟨(R Z887 u22 22),(R Z4855 u78 78),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2013,(R Z5708 u106 106),Z2013,Z2013⟩,⟨Z2806,(R (R Z6650 u64 64) u128 128),Z2806,Z2806⟩,⟨Z3861,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4289,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z5290 u45 45) u87 87) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2237,(R (R Z5832 u45 45) u109 109),Z2237,Z2237⟩,⟨(R u57 Z3013 57),(R Z6997 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4567 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5406,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R Z2506 u128 128),Z6110,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3415,(R Z7303 u46 46),Z3415,Z3415⟩⟩,⟨⟨Z669,(R (R (R (R Z4776 u45 45) u78 78) u87 87) u109 109),Z669,Z669⟩,⟨(R u68 Z1848 68),(R (R Z5545 u93 93) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2710,(R (R Z6400 u64 64) u128 128),Z2710,Z2710⟩,⟨Z3694,(R (R Z7596 u64 64) u128 128),Z3694,Z3694⟩⟩,⟨⟨(R Z966 u87 87),(R Z4873 u78 78),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2044,Z5734,Z2044,Z2044⟩,⟨Z2878,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2878,Z2878⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3966,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z973 4),(R (R (R Z4879 u45 45) u78 78) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2053,Z5750,Z2053,Z2053⟩,⟨Z2897,(R (R Z6710 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z173 68),Z4298,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1271 121),(R Z5298 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,(R (R (R Z5837 u45 45) u109 109) u127 127),Z2242,Z2242⟩,⟨(R u121 Z3039 121),(R (R Z7026 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4576 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u95 Z1635 95) 96),Z5412,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6142,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3424,(R (R Z7342 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4785 u78 78) u93 93),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u68 Z1859 68),(R (R (R Z5551 u45 45) u93 93) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2717,Z6426,Z2717,Z2717⟩,⟨Z3713,(R Z7639 u46 46),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4017 u45 45) u78 78) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),(R Z4898 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2073,(R Z5772 u106 106),Z2073,Z2073⟩,⟨(R u57 Z2927 57),(R Z6775 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4350 u91 91),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1328,(R Z5329 u93 93),Z1328,Z1328⟩,⟨Z2276,(R Z5865 u127 127),Z2276,Z2276⟩,⟨(R Z3104 u128 128),Z7071,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z514 u15 15),Z4612,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u65 Z1700 65),(R Z5455 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2608,Z6214,Z2608,Z2608⟩,⟨Z3503,Z7421,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4809 u78 78) u91 91),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1949 u46 46),(R (R Z5571 u93 93) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2742 117),Z6494,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3780,(R (R Z7727 u46 46) u47 47),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4194 u87 87) u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1118 86),(R (R Z5218 u87 87) u91 91),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2151,(R (R Z5792 u45 45) u109 109),Z2151,Z2151⟩,⟨(R u121 Z2944 121),(R (R Z6847 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4392 u45 45) u93 93) u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1394,(R Z5372 u127 127),Z1394,Z1394⟩,⟨(R (R Z2400 u78 78) u106 106),Z6006,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7151 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4650,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1773,(R (R (R Z5484 u45 45) u91 91) u109 109),Z1773,Z1773⟩,⟨Z2663,Z6286,Z2663,Z2663⟩,⟨Z3574,Z7468,Z3574,Z3574⟩⟩,⟨⟨Z811,(R Z4842 u78 78),Z811,Z811⟩,⟨Z1976,(R (R Z5684 u45 45) u109 109),Z1976,Z1976⟩,⟨(R u53 Z2761 53),(R (R Z6565 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3829,Z7801,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4254 u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5275 u87 87) u106 106),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2216,(R (R Z5820 u45 45) u109 109),Z2216,Z2216⟩,⟨(R u121 Z2977 121),Z6940,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4520,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1444 u91 91),(R (R Z5393 u45 45) u109 109),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2485,Z6082,Z2485,Z2485⟩,⟨Z3359,(R (R Z7256 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),Z4698,(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨Z1818,(R (R (R Z5524 u45 45) u93 93) u109 109),Z1818,Z1818⟩,⟨Z2693,(R (R Z6346 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3641,Z7520,Z3641,Z3641⟩⟩,⟨⟨(R u86 Z903 86),(R (R Z4861 u78 78) u106 106),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2025,Z5719,Z2025,Z2025⟩,⟨(R u53 Z2817 53),Z6666,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3874,(R (R Z7842 u64 64) u128 128),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3988 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z982 4),(R Z4883 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2059,(R Z5756 u106 106),Z2059,Z2059⟩,⟨(R Z2907 u128 128),Z6731,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u1 Z186 1),Z4306,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1299,(R Z5305 u87 87),Z1299,Z1299⟩,⟨Z2248,Z5848,Z2248,Z2248⟩,⟨(R Z3074 u64 64),(R (R (R Z7033 u46 46) u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z459,(R Z4582 u106 106),Z459,Z459⟩,⟨(R u96 Z1643 96),(R Z5416 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2560,(R Z6158 u47 47),Z2560,Z2560⟩,⟨Z3430,(R (R Z7361 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R u79 Z740 79),(R Z4794 u78 78),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u68 Z1864 68),(R Z5557 u93 93),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),Z6442,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3726,(R (R Z7651 u64 64) u128 128),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4026 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z4902 u78 78) u127 127),Z1023,Z1023⟩,⟨Z2079,(R (R Z5778 u106 106) u127 127),Z2079,Z2079⟩,⟨(R u121 Z2932 121),Z6787,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4356 u91 91),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1335,(R Z5336 u93 93),Z1335,Z1335⟩,⟨(R Z2289 u106 106),Z5869,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7081 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z523,(R (R Z4630 u45 45) u109 109),Z523,Z523⟩,⟨Z1729,(R (R (R (R Z5465 u45 45) u91 91) u106 106) u109 109),Z1729,Z1729⟩,⟨Z2613,(R Z6224 u47 47),Z2613,Z2613⟩,⟨Z3539,(R (R Z7433 u64 64) u128 128),Z3539,Z3539⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4814 u78 78) u93 93),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1961,(R Z5582 u93 93),Z1961,Z1961⟩,⟨(R u117 Z2747 117),Z6514,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3786,(R (R Z7753 u64 64) u128 128),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4210 u87 87),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1124 86),(R (R Z5231 u87 87) u93 93),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2160,Z5797,Z2160,Z2160⟩,⟨(R u57 Z2948 57),(R (R Z6873 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4402 u93 93),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1404,(R Z5378 u106 106),Z1404,Z1404⟩,⟨(R u79 Z2445 79),(R Z6018 u47 47),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨(R (R Z3237 u31 31) u47 47),(R (R (R Z7169 u46 46) u64 64) u128 128),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R u68 Z577 68),Z4665,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1789,(R Z5490 u91 91),Z1789,Z1789⟩,⟨Z2668,Z6298,Z2668,Z2668⟩,⟨Z3583,(R Z7479 u46 46),Z3583,Z3583⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4848 u78 78) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1998 u47 47),Z5691,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6602,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,⟨Z3837,Z7806,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4270,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u86 Z1221 86),(R Z5282 u87 87),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2221,(R (R Z5825 u45 45) u109 109),Z2221,Z2221⟩,⟨(R u57 Z3000 57),Z6964,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4548,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1472,Z5397,Z1472,Z1472⟩,⟨Z2493,Z6094,Z2493,Z2493⟩,⟨Z3382,(R Z7279 u46 46),Z3382,Z3382⟩⟩,⟨⟨Z655,Z4722,Z655,Z655⟩,⟨(R u4 Z1828 4),(R Z5533 u93 93),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2699,Z6358,Z2699,Z2699⟩,⟨Z3651,(R (R Z7556 u64 64) u128 128),Z3651,Z3651⟩⟩,⟨⟨Z928,(R (R Z4865 u78 78) u106 106),Z928,Z928⟩,⟨Z2029,(R (R Z5726 u45 45) u109 109),Z2029,Z2029⟩,⟨(R u53 Z2821 53),Z6682,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3878,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3996 u78 78) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z989 4),(R Z4889 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2064,(R (R Z5760 u106 106) u127 127),Z2064,Z2064⟩,⟨(R Z2911 u128 128),Z6738,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4324 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1305,(R (R Z5313 u91 91) u93 93),Z1305,Z1305⟩,⟨Z2261,Z5855,Z2261,Z2261⟩,⟨Z3092,Z7042,Z3092,Z3092⟩⟩,⟨⟨Z469,Z4595,Z469,Z469⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5424 u91 91) u93 93),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2583,(R (R Z6168 u64 64) u128 128),Z2583,Z2583⟩,⟨Z3471,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4798 u78 78) u127 127),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u117 Z1907 117),(R (R (R Z5562 u45 45) u93 93) u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),Z6470,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3758,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z35,(R Z4037 u78 78),Z35,Z35⟩,⟨(R u86 Z1103 86),(R (R (R Z5200 u45 45) u87 87) u109 109),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2083,(R Z5784 u106 106),Z2083,Z2083⟩,⟨(R u121 Z2936 121),(R Z6802 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4364 u91 91),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1339,Z5356,Z1339,Z1339⟩,⟨Z2293,Z5962,Z2293,Z2293⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7103 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z546,(R (R Z4638 u45 45) u109 109),Z546,Z546⟩,⟨Z1744,(R (R (R Z5473 u45 45) u91 91) u109 109),Z1744,Z1744⟩,⟨Z2639,Z6234,Z2639,Z2639⟩,⟨Z3548,(R (R Z7443 u64 64) u128 128),Z3548,Z3548⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4819 u78 78) u93 93),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1966,Z5654,Z1966,Z1966⟩,⟨(R u117 Z2751 117),Z6526,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3795,(R Z7760 u47 47),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4220 u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1128 86),(R Z5256 u87 87),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2193,Z5804,Z2193,Z2193⟩,⟨(R u57 Z2952 57),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4414 u93 93),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1420 u32 32),Z5383,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6034,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3335,Z7191,Z3335,Z3335⟩⟩,⟨⟨(R u68 Z586 68),Z4680,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1803,(R (R Z5498 u91 91) u127 127),Z1803,Z1803⟩,⟨Z2678,Z6318,Z2678,Z2678⟩,⟨Z3591,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨Z864,(R Z4852 u78 78),Z864,Z864⟩,⟨Z2009,Z5705,Z2009,Z2009⟩,⟨(R u117 Z2787 117),(R Z6638 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3858,Z7821,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4281 u45 45) u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1226 96),(R (R (R Z5286 u45 45) u87 87) u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2233,(R (R Z5829 u45 45) u109 109),Z2233,Z2233⟩,⟨(R u57 Z3010 57),(R (R Z6981 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4559 u45 45) u106 106) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1507,Z5403,Z1507,Z1507⟩,⟨(R Z2503 u128 128),(R (R Z6100 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3388,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨Z663,(R (R Z4768 u78 78) u87 87),Z663,Z663⟩,⟨(R u4 Z1836 4),(R (R Z5542 u93 93) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2704,Z6382,Z2704,Z2704⟩,⟨Z3684,Z7576,Z3684,Z3684⟩⟩,⟨⟨Z941,(R Z4869 u78 78),Z941,Z941⟩,⟨Z2036,(R (R Z5730 u45 45) u109 109),Z2036,Z2036⟩,⟨(R u117 Z2844 117),(R (R Z6690 u46 46) u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4010 u78 78) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),(R (R Z4893 u78 78) u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2068,(R (R (R Z5765 u45 45) u106 106) u109 109),Z2068,Z2068⟩,⟨(R u57 Z2918 57),(R (R Z6747 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4338 u45 45) u91 91) u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1313,(R Z5322 u91 91),Z1313,Z1313⟩,⟨Z2268,Z5860,Z2268,Z2268⟩,⟨(R Z3100 u128 128),Z7062,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4604,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u65 Z1689 65),(R Z5445 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2601,Z6182,Z2601,Z2601⟩,⟨Z3493,Z7403,Z3493,Z3493⟩⟩,⟨⟨(R u95 (R u79 Z748 79) 95),(R (R (R Z4803 u78 78) u91 91) u106 106),(R u95 (R u79 Z748 79) 95),(R u95 (R u79 Z748 79) 95)⟩,⟨Z1937,(R Z5566 u93 93),Z1937,Z1937⟩,⟨(R u117 Z2738 117),(R Z6484 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3763,(R Z7719 u46 46),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4042 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1113 86),(R (R Z5207 u87 87) u127 127),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u121 Z2123 121),(R (R Z5788 u106 106) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),Z6823,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z334,(R Z4373 u93 93),Z334,Z334⟩,⟨Z1361,(R (R Z5365 u45 45) u109 109),Z1361,Z1361⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5978,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R Z3205 u128 128),(R (R Z7127 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4644 u45 45) u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1762 u106 106),(R (R Z5480 u91 91) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2658,Z6270,Z2658,Z2658⟩,⟨Z3566,Z7462,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z4825 u78 78) u93 93) u127 127),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1972,(R Z5670 u106 106),Z1972,Z1972⟩,⟨(R u53 Z2755 53),Z6549,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3808,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4245 u87 87),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1155 u31 31),(R (R (R (R Z5269 u45 45) u87 87) u106 106) u109 109),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R Z2210 u47 47),(R Z5815 u127 127),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2956 57),Z6910,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4488,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1435,(R Z5389 u127 127),Z1435,Z1435⟩,⟨(R (R Z2480 u46 46) u64 64),Z6054,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3352,(R (R Z7214 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z592 68),Z4686,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1814,(R Z5504 u91 91),Z1814,Z1814⟩,⟨Z2684,(R Z6334 u46 46),Z2684,Z2684⟩,⟨Z3613,(R Z7508 u46 46),Z3613,Z3613⟩⟩,⟨⟨Z888,(R Z4857 u78 78),Z888,Z888⟩,⟨Z2014,(R (R (R Z5709 u45 45) u106 106) u109 109),Z2014,Z2014⟩,⟨(R u53 Z2807 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3864,(R (R Z7832 u64 64) u128 128),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4290,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5291 u45 45) u87 87) u109 109) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2238,(R (R Z5833 u45 45) u109 109),Z2238,Z2238⟩,⟨(R u57 Z3014 57),(R (R Z7000 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4568 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1539 96),(R Z5407 u127 127),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6114,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3417,(R (R Z7306 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4777 u78 78) u87 87),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u68 Z1851 68),(R (R Z5547 u93 93) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2713,Z6402,Z2713,Z2713⟩,⟨Z3696,(R Z7619 u46 46),Z3696,Z3696⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4875 u78 78) u127 127),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2045,Z5740,Z2045,Z2045⟩,⟨(R Z2880 u64 64),(R (R (R Z6700 u46 46) u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3967,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z976 4),(R (R (R Z4880 u45 45) u78 78) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2056,(R Z5751 u127 127),Z2056,Z2056⟩,⟨Z2901,Z6716,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z174 68),Z4302,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z5300 u87 87),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2243,Z5839,Z2243,Z2243⟩,⟨Z3052,(R Z7027 u46 46),Z3052,Z3052⟩⟩,⟨⟨Z436,(R Z4578 u106 106),Z436,Z436⟩,⟨(R u96 (R u95 Z1637 95) 96),Z5413,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6146,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3425,(R (R Z7352 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u95 (R u79 Z737 79) 95),(R (R Z4789 u78 78) u106 106),(R u95 (R u79 Z737 79) 95),(R u95 (R u79 Z737 79) 95)⟩,⟨(R u68 Z1860 68),(R Z5552 u93 93),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2718,Z6430,Z2718,Z2718⟩,⟨Z3719,Z7641,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4020 u45 45) u78 78) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),(R Z4899 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2076,(R (R Z5773 u106 106) u127 127),Z2076,Z2076⟩,⟨(R u57 Z2929 57),(R (R Z6778 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z250,(R Z4352 u91 91),Z250,Z250⟩,⟨Z1329,(R (R Z5330 u93 93) u106 106),Z1329,Z1329⟩,⟨Z2278,Z5866,Z2278,Z2278⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7072,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4613,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1706,(R (R (R Z5456 u45 45) u91 91) u109 109),Z1706,Z1706⟩,⟨Z2609,(R Z6218 u46 46),Z2609,Z2609⟩,⟨Z3505,(R (R Z7422 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨Z758,(R (R Z4810 u78 78) u91 91),Z758,Z758⟩,⟨(R Z1950 u46 46),(R Z5573 u93 93),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2743 117),Z6502,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3782,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4196 u87 87) u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1119 86),(R (R Z5224 u87 87) u93 93),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z2157 u46 46),(R (R Z5793 u45 45) u109 109),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2945 121),(R Z6859 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4393 u93 93),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1396,(R (R (R Z5374 u45 45) u106 106) u109 109),Z1396,Z1396⟩,⟨Z2432,Z6010,Z2432,Z2432⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7157 u64 64) u128 128),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4652,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1776,(R (R (R Z5485 u45 45) u91 91) u109 109),Z1776,Z1776⟩,⟨Z2665,(R (R Z6290 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3575,(R (R Z7473 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z814 1),(R Z4845 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1977,(R (R Z5685 u45 45) u109 109),Z1977,Z1977⟩,⟨(R u117 Z2780 117),(R (R Z6566 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3830,(R (R Z7802 u64 64) u128 128),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4257 u93 93),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1207 u32 32),(R (R (R Z5276 u87 87) u106 106) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2217,(R (R Z5821 u45 45) u109 109),Z2217,Z2217⟩,⟨(R u121 Z2979 121),(R Z6942 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z384,(R (R Z4521 u45 45) u109 109),Z384,Z384⟩,⟨(R Z1469 u31 31),(R (R Z5394 u45 45) u109 109),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2487,(R Z6086 u46 46),Z2487,Z2487⟩,⟨Z3373,(R (R Z7271 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),Z4713,(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨(R u4 Z1822 4),(R Z5525 u93 93),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2694,(R (R Z6348 u64 64) u128 128),Z2694,Z2694⟩,⟨Z3642,(R (R Z7521 u64 64) u128 128),Z3642,Z3642⟩⟩,⟨⟨(R u86 Z908 86),(R (R Z4862 u78 78) u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z2026,Z5720,Z2026,Z2026⟩,⟨(R u53 Z2818 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3875,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3990 u78 78) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),(R Z4885 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2060,(R Z5757 u106 106),Z2060,Z2060⟩,⟨Z2908,Z6732,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z193 1),(R Z4311 u127 127),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1300,(R Z5308 u87 87),Z1300,Z1300⟩,⟨Z2254,(R Z5849 u127 127),Z2254,Z2254⟩,⟨(R Z3075 u64 64),(R (R (R Z7035 u47 47) u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z461,(R Z4584 u106 106),Z461,Z461⟩,⟨(R u96 Z1644 96),(R Z5417 u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2576,Z6162,Z2576,Z2576⟩,⟨Z3443,(R (R Z7387 u64 64) u128 128),Z3443,Z3443⟩⟩,⟨⟨(R u95 (R u79 Z741 79) 95),(R Z4795 u78 78),(R u95 (R u79 Z741 79) 95),(R u95 (R u79 Z741 79) 95)⟩,⟨(R u53 Z1874 53),(R (R (R Z5559 u45 45) u93 93) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2725 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3727,(R (R Z7666 u64 64) u128 128),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4028 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),(R (R Z4903 u78 78) u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2080,(R Z5779 u106 106),Z2080,Z2080⟩,⟨(R u121 Z2933 121),(R Z6789 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4357 u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1336,(R (R Z5339 u93 93) u127 127),Z1336,Z1336⟩,⟨(R Z2290 u106 106),(R Z5871 u127 127),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3158,Z7087,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4633 u45 45) u109 109),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1734,(R (R Z5466 u91 91) u106 106),Z1734,Z1734⟩,⟨Z2623,Z6226,Z2623,Z2623⟩,⟨Z3540,Z7434,Z3540,Z3540⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4815 u78 78) u93 93),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1962,(R (R Z5583 u93 93) u127 127),Z1962,Z1962⟩,⟨(R u117 Z2748 117),(R Z6520 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3787,(R Z7756 u47 47),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4213 u87 87) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1125 86),(R (R (R Z5234 u87 87) u93 93) u127 127),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z2161 u46 46),Z5798,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2949 57),(R (R Z6877 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4405 u93 93),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1415 u32 32),(R Z5380 u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6022,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3317,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z580 68),Z4674,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1796,(R Z5492 u91 91),Z1796,Z1796⟩,⟨Z2670,Z6302,Z2670,Z2670⟩,⟨Z3585,(R (R Z7482 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4849 u78 78) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2004,(R Z5697 u127 127),Z2004,Z2004⟩,⟨(R u117 Z2784 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3840,(R Z7808 u46 46),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4273 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z5283 u87 87),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2224,(R (R Z5826 u45 45) u109 109),Z2224,Z2224⟩,⟨(R u57 Z3001 57),(R (R Z6970 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4552 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1473 u31 31),Z5399,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2495,(R (R Z6097 u64 64) u128 128),Z2495,Z2495⟩,⟨Z3384,(R (R Z7282 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z657,Z4724,Z657,Z657⟩,⟨(R u4 Z1831 4),(R (R (R Z5534 u45 45) u93 93) u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2700,Z6362,Z2700,Z2700⟩,⟨Z3675,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3675,Z3675⟩⟩,⟨⟨Z935,(R (R Z4866 u78 78) u106 106),Z935,Z935⟩,⟨Z2030,(R (R Z5727 u45 45) u109 109),Z2030,Z2030⟩,⟨(R u53 Z2822 53),(R (R Z6685 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3879,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4001 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z990 4),(R Z4890 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2065,(R (R (R Z5761 u45 45) u106 106) u109 109),Z2065,Z2065⟩,⟨(R u57 Z2914 57),Z6740,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4328 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1310,(R (R Z5317 u91 91) u106 106),Z1310,Z1310⟩,⟨Z2264,(R Z5856 u127 127),Z2264,Z2264⟩,⟨Z3094,(R (R Z7052 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R Z487 u78 78),Z4596,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1659,(R (R Z5427 u91 91) u93 93),Z1659,Z1659⟩,⟨Z2584,Z6170,Z2584,Z2584⟩,⟨Z3472,(R (R Z7397 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u95 (R u79 Z745 79) 95),(R (R (R Z4799 u78 78) u91 91) u93 93),(R u95 (R u79 Z745 79) 95),(R u95 (R u79 Z745 79) 95)⟩,⟨(R u117 Z1909 117),(R (R (R Z5563 u45 45) u93 93) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2735 53),(R Z6478 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3759,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4038 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1105 86),(R Z5201 u87 87),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u57 Z2086 57),(R (R Z5785 u106 106) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2937 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4365 u91 91) u127 127),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1340,Z5361,Z1340,Z1340⟩,⟨(R Z2294 u106 106),Z5966,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7106 u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4641 u45 45) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1750,(R Z5474 u91 91),Z1750,Z1750⟩,⟨Z2645,Z6250,Z2645,Z2645⟩,⟨Z3550,Z7447,Z3550,Z3550⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z4822 u78 78) u93 93),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1968,Z5661,Z1968,Z1968⟩,⟨(R u117 Z2752 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3799,(R (R Z7762 u64 64) u128 128),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R (R Z4224 u45 45) u87 87) u109 109),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1135,(R (R (R Z5260 u45 45) u87 87) u109 109),Z1135,Z1135⟩,⟨Z2198,Z5808,Z2198,Z2198⟩,⟨(R u57 Z2953 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4416 u93 93),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1431 96),Z5386,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6042,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3337,Z7195,Z3337,Z3337⟩⟩,⟨⟨(R u68 Z587 68),Z4682,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1805,(R Z5500 u91 91),Z1805,Z1805⟩,⟨Z2680,Z6322,Z2680,Z2680⟩,⟨Z3593,(R (R Z7488 u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨Z879,(R Z4853 u78 78),Z879,Z879⟩,⟨Z2010,(R Z5706 u127 127),Z2010,Z2010⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6642 u47 47),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,⟨Z3859,(R (R Z7822 u64 64) u128 128),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4282 u45 45) u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1228 96),(R (R (R Z5288 u45 45) u87 87) u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2235,(R (R Z5830 u45 45) u109 109),Z2235,Z2235⟩,⟨(R u57 Z3011 57),Z6986,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4563 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1510,Z5404,Z1510,Z1510⟩,⟨(R Z2504 u128 128),Z6102,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3390,Z7297,Z3390,Z3390⟩⟩,⟨⟨Z664,(R (R (R Z4769 u78 78) u87 87) u91 91),Z664,Z664⟩,⟨(R u4 Z1837 4),(R (R (R (R Z5543 u45 45) u93 93) u106 106) u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2707,Z6394,Z2707,Z2707⟩,⟨Z3691,Z7586,Z3691,Z3691⟩⟩,⟨⟨Z947,(R Z4871 u78 78),Z947,Z947⟩,⟨Z2038,(R (R (R Z5731 u45 45) u109 109) u127 127),Z2038,Z2038⟩,⟨(R (R Z2857 u87 87) u127 127),(R Z6694 u46 46),(R (R Z2857 u87 87) u127 127),(R (R Z2857 u87 87) u127 127)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4011 u78 78) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),(R Z4894 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2070,(R (R (R Z5766 u45 45) u106 106) u109 109),Z2070,Z2070⟩,⟨(R u57 Z2920 57),(R (R Z6763 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4340 u45 45) u91 91) u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1317,(R Z5323 u91 91),Z1317,Z1317⟩,⟨Z2273,(R Z5861 u127 127),Z2273,Z2273⟩,⟨(R Z3101 u128 128),(R Z7064 u46 46),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4608,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u65 Z1692 65),(R (R (R Z5446 u45 45) u91 91) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,Z6190,Z2602,Z2602⟩,⟨Z3495,(R (R Z7410 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4804 u78 78) u91 91),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1945 u46 46),(R Z5567 u93 93),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2739 117),Z6486,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3775,(R (R Z7722 u64 64) u128 128),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4044 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1114 86),(R (R Z5213 u87 87) u91 91),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u121 Z2125 121),(R (R Z5789 u45 45) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2941 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4380 u93 93),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1363 u31 31),Z5369,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z5986,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R Z3206 u128 128),Z7131,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4645 u45 45) u109 109) u127 127),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1763 u106 106),(R (R (R Z5481 u45 45) u91 91) u109 109),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2659,Z6274,Z2659,Z2659⟩,⟨Z3568,(R Z7464 u46 46),Z3568,Z3568⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4838 u78 78),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1973,(R (R Z5671 u106 106) u127 127),Z1973,Z1973⟩,⟨(R u53 Z2756 53),Z6550,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3823,(R (R Z7768 u64 64) u128 128),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4246 u87 87),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1182,(R (R Z5271 u87 87) u106 106),Z1182,Z1182⟩,⟨(R Z2212 u47 47),(R Z5816 u127 127),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2973 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4501,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1436,(R (R Z5390 u45 45) u109 109),Z1436,Z1436⟩,⟨Z2481,Z6058,Z2481,Z2481⟩,⟨Z3353,(R (R Z7237 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z599,(R Z4690 u127 127),Z599,Z599⟩,⟨Z1815,(R (R Z5505 u91 91) u127 127),Z1815,Z1815⟩,⟨Z2689,(R Z6338 u47 47),Z2689,Z2689⟩,⟨Z3620,Z7510,Z3620,Z3620⟩⟩,⟨⟨(R Z890 u22 22),(R (R Z4858 u78 78) u127 127),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z2021,(R Z5715 u106 106),Z2021,Z2021⟩,⟨(R u53 Z2808 53),Z6654,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3866,Z7835,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4291,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1250 57),(R Z5292 u87 87),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2239,(R (R (R Z5834 u45 45) u109 109) u127 127),Z2239,Z2239⟩,⟨(R u57 Z3015 57),(R (R Z7015 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4570 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5408,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6118,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3418,(R (R Z7319 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4781 u78 78) u87 87),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u68 Z1853 68),(R (R Z5548 u93 93) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2714,Z6406,Z2714,Z2714⟩,⟨Z3706,(R (R Z7627 u46 46) u47 47),Z3706,Z3706⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R (R Z4876 u45 45) u78 78) u109 109),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z2047,Z5741,Z2047,Z2047⟩,⟨(R Z2881 u64 64),(R Z6702 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z3895 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3982 u78 78) u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),(R (R (R Z4881 u45 45) u78 78) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2057,(R (R (R Z5753 u45 45) u106 106) u109 109),Z2057,Z2057⟩,⟨Z2904,Z6719,Z2904,Z2904⟩⟩,⟨⟨(R u1 Z176 1),Z4303,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1288,(R Z5301 u87 87),Z1288,Z1288⟩,⟨Z2245,Z5841,Z2245,Z2245⟩,⟨Z3072,(R (R Z7030 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z447,(R Z4579 u106 106),Z447,Z447⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5414 u127 127),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6150,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3427,Z7356,Z3427,Z3427⟩⟩,⟨⟨(R u79 Z738 79),(R (R (R Z4791 u45 45) u78 78) u109 109),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u68 Z1862 68),(R Z5555 u93 93),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),(R Z6438 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3721,(R (R Z7642 u64 64) u128 128),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4021 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),(R (R Z4900 u78 78) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2077,(R Z5775 u106 106),Z2077,Z2077⟩,⟨(R u121 Z2930 121),Z6781,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z254 u22 22),(R Z4353 u91 91),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1330,(R (R (R Z5332 u45 45) u93 93) u109 109),Z1330,Z1330⟩,⟨Z2285,(R Z5867 u127 127),Z2285,Z2285⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7076,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z517,(R (R Z4625 u45 45) u109 109),Z517,Z517⟩,⟨Z1712,(R Z5462 u91 91),Z1712,Z1712⟩,⟨Z2610,(R Z6220 u46 46),Z2610,Z2610⟩,⟨Z3536,Z7428,Z3536,Z3536⟩⟩,⟨⟨Z771,(R (R Z4811 u78 78) u91 91),Z771,Z771⟩,⟨Z1954,(R Z5574 u93 93),Z1954,Z1954⟩,⟨(R u117 Z2744 117),Z6506,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3783,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4198 u87 87) u93 93),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1122 86),(R (R (R (R Z5227 u45 45) u87 87) u93 93) u109 109),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2158 u46 46),(R (R Z5794 u45 45) u109 109),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2946,(R Z6865 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z346 4),(R Z4397 u93 93),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1398,(R Z5375 u106 106),Z1398,Z1398⟩,⟨(R u79 Z2434 79),(R Z6014 u46 46),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R Z7162 u64 64) u128 128),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4656,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1782,(R (R (R Z5486 u45 45) u91 91) u109 109),Z1782,Z1782⟩,⟨Z2666,(R (R Z6292 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3577,Z7477,Z3577,Z3577⟩⟩,⟨⟨(R u65 Z840 65),(R Z4846 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1984,(R (R (R Z5686 u45 45) u109 109) u127 127),Z1984,Z1984⟩,⟨(R u117 Z2781 117),(R (R Z6567 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3833,Z7803,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4258 u93 93),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R (R Z5277 u45 45) u87 87) u109 109),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2219,(R (R (R Z5822 u45 45) u109 109) u127 127),Z2219,Z2219⟩,⟨(R u121 Z2981 121),(R (R Z6945 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z387,Z4540,Z387,Z387⟩,⟨(R Z1470 u31 31),(R (R Z5395 u45 45) u109 109),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2489,(R Z6090 u47 47),Z2489,Z2489⟩,⟨Z3375,(R Z7274 u46 46),Z3375,Z3375⟩⟩,⟨⟨Z653,Z4714,Z653,Z653⟩,⟨(R u4 Z1825 4),(R Z5530 u93 93),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2697,Z6350,Z2697,Z2697⟩,⟨Z3644,(R (R Z7530 u64 64) u128 128),Z3644,Z3644⟩⟩,⟨⟨Z914,(R (R Z4863 u78 78) u106 106),Z914,Z914⟩,⟨Z2027,Z5721,Z2027,Z2027⟩,⟨(R u53 Z2819 53),(R Z6674 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3876,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3992 u78 78) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),(R Z4887 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2061,(R Z5758 u106 106),Z2061,Z2061⟩,⟨(R Z2909 u128 128),Z6733,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4313 u91 91) u93 93),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1302,(R (R Z5309 u87 87) u127 127),Z1302,Z1302⟩,⟨Z2256,(R Z5851 u127 127),Z2256,Z2256⟩,⟨Z3086,(R (R Z7036 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z462,(R (R Z4588 u106 106) u127 127),Z462,Z462⟩,⟨(R u96 Z1646 96),(R (R (R Z5421 u91 91) u93 93) u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2581,(R (R Z6165 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3469,(R (R Z7391 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R u79 Z742 79),(R Z4796 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u117 Z1900 117),(R (R (R Z5560 u45 45) u93 93) u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2726 53),(R (R Z6448 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3729,(R Z7674 u46 46),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4032 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5193 u87 87) u91 91),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2081,(R Z5781 u106 106),Z2081,Z2081⟩,⟨(R u121 Z2934 121),(R Z6790 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z281,(R Z4361 u91 91),Z281,Z281⟩,⟨Z1337,(R Z5353 u106 106),Z1337,Z1337⟩,⟨(R Z2291 u106 106),Z5954,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7091 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4634 u45 45) u109 109),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1735,(R (R Z5469 u91 91) u106 106),Z1735,Z1735⟩,⟨Z2634,(R (R Z6230 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3546,(R Z7440 u46 46),Z3546,Z3546⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R (R Z4816 u78 78) u93 93) u106 106),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1963,(R (R Z5585 u93 93) u127 127),Z1963,Z1963⟩,⟨(R u117 Z2749 117),(R Z6522 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3789,(R (R Z7758 u64 64) u128 128),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4214 u87 87) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1126 86),(R (R (R Z5250 u45 45) u87 87) u109 109),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z2162 u46 46),(R Z5801 u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2950 57),(R Z6879 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4406 u93 93),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1418,(R (R Z5381 u106 106) u127 127),Z1418,Z1418⟩,⟨Z2454,(R (R Z6026 u64 64) u128 128),Z2454,Z2454⟩,⟨Z3323,(R (R Z7172 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u68 Z581 68),Z4676,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1799,(R (R Z5493 u91 91) u127 127),Z1799,Z1799⟩,⟨Z2671,Z6306,Z2671,Z2671⟩,⟨Z3586,(R (R Z7483 u46 46) u47 47),Z3586,Z3586⟩⟩,⟨⟨(R u65 Z851 65),(R Z4850 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2007,Z5700,Z2007,Z2007⟩,⟨(R u117 Z2785 117),Z6630,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3841,Z7810,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4274 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R Z5284 u87 87) u127 127),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2225,(R (R (R Z5827 u45 45) u109 109) u127 127),Z2225,Z2225⟩,⟨(R u57 Z3002 57),Z6976,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4555 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1500,Z5401,Z1500,Z1500⟩,⟨Z2498,(R (R Z6098 u64 64) u128 128),Z2498,Z2498⟩,⟨Z3385,(R (R Z7287 u46 46) u47 47),Z3385,Z3385⟩⟩,⟨⟨Z658,(R Z4729 u127 127),Z658,Z658⟩,⟨(R u4 Z1833 4),(R Z5540 u93 93),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2701,Z6374,Z2701,Z2701⟩,⟨Z3677,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3677,Z3677⟩⟩,⟨⟨Z938,(R (R (R Z4867 u78 78) u106 106) u127 127),Z938,Z938⟩,⟨Z2032,(R (R Z5728 u45 45) u109 109),Z2032,Z2032⟩,⟨(R u117 Z2833 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4004 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),(R Z4891 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2066,(R (R (R Z5762 u45 45) u106 106) u109 109),Z2066,Z2066⟩,⟨(R u57 Z2916 57),(R Z6744 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4329 u91 91) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1311,(R (R (R Z5319 u45 45) u91 91) u109 109),Z1311,Z1311⟩,⟨Z2266,Z5858,Z2266,Z2266⟩,⟨Z3098,Z7053,Z3098,Z3098⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4599,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u1 Z1663 1),(R (R Z5428 u91 91) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z6174,Z2585,Z2585⟩,⟨Z3488,Z7400,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4801 u78 78) u91 91),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u117 Z1913 117),(R (R (R Z5564 u45 45) u93 93) u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2736 53),(R Z6480 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3760,(R (R Z7696 u64 64) u128 128),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4039 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1108 86),(R Z5202 u87 87),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u57 Z2097 57),(R Z5786 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2938 121),(R Z6814 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z4367 u91 91) u127 127),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1349,(R Z5362 u127 127),Z1349,Z1349⟩,⟨Z2388,Z5970,Z2388,Z2388⟩,⟨(R Z3183 u46 46),(R (R Z7117 u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4642 u45 45) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1760 u106 106),(R Z5476 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2646,Z6254,Z2646,Z2646⟩,⟨Z3563,(R Z7449 u46 46),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4823 u78 78) u93 93),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1970,(R Z5663 u106 106),Z1970,Z1970⟩,⟨Z2753,(R (R Z6532 u64 64) u128 128),Z2753,Z2753⟩,⟨Z3801,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4230 u87 87),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1151 u31 31),(R (R Z5267 u87 87) u127 127),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2204,Z5811,Z2204,Z2204⟩,⟨(R u57 Z2954 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4418 u93 93) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1432 96),Z5387,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6046,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3341,(R Z7198 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z589 68),Z4683,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1808,(R Z5501 u91 91),Z1808,Z1808⟩,⟨Z2681,Z6326,Z2681,Z2681⟩,⟨Z3594,(R (R Z7500 u64 64) u128 128),Z3594,Z3594⟩⟩,⟨⟨(R Z885 u22 22),(R Z4854 u78 78),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2012,(R Z5707 u127 127),Z2012,Z2012⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6646,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,⟨Z3860,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4285,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1239 57),(R (R (R Z5289 u45 45) u87 87) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2236,(R (R (R Z5831 u45 45) u109 109) u127 127),Z2236,Z2236⟩,⟨(R u57 Z3012 57),(R (R Z6991 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4566 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1519,Z5405,Z1519,Z1519⟩,⟨(R Z2505 u128 128),Z6106,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3413,Z7301,Z3413,Z3413⟩⟩,⟨⟨Z666,(R (R (R Z4774 u78 78) u87 87) u106 106),Z666,Z666⟩,⟨(R u4 Z1838 4),(R (R Z5544 u93 93) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2709,(R (R Z6398 u64 64) u128 128),Z2709,Z2709⟩,⟨Z3692,(R (R Z7587 u64 64) u128 128),Z3692,Z3692⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z4872 u78 78),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z2039,Z5732,Z2039,Z2039⟩,⟨Z2859,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2859,Z2859⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4012 u78 78) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R Z4895 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2071,(R (R (R (R Z5767 u45 45) u106 106) u109 109) u127 127),Z2071,Z2071⟩,⟨(R u57 Z2922 57),Z6764,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z225,(R Z4344 u91 91),Z225,Z225⟩,⟨Z1325,(R Z5325 u91 91),Z1325,Z1325⟩,⟨Z2274,(R Z5862 u127 127),Z2274,Z2274⟩,⟨Z3102,(R (R Z7067 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z493,Z4609,Z493,Z493⟩,⟨(R u65 Z1694 65),(R Z5452 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2606,Z6206,Z2606,Z2606⟩,⟨Z3498,Z7412,Z3498,Z3498⟩⟩,⟨⟨(R u95 (R u79 Z750 79) 95),(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109),(R u95 (R u79 Z750 79) 95),(R u95 (R u79 Z750 79) 95)⟩,⟨(R Z1946 u46 46),(R Z5568 u93 93),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2740 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3776,(R Z7723 u46 46),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4048 u78 78) u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1115 86),(R (R (R (R Z5214 u45 45) u87 87) u91 91) u109 109),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2138,(R (R Z5790 u45 45) u109 109),Z2138,Z2138⟩,⟨(R u121 Z2942 121),(R (R Z6838 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4382 u93 93) u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1364 u31 31),Z5370,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R Z2398 u78 78) u109 109),Z5990,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3208 u128 128),(R (R Z7136 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4646 u45 45) u109 109) u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1764 u106 106),(R (R (R Z5482 u45 45) u91 91) u109 109),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2660,(R Z6278 u46 46),Z2660,Z2660⟩,⟨Z3569,Z7466,Z3569,Z3569⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4839 u78 78) u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1974,Z5674,Z1974,Z1974⟩,⟨(R u53 Z2758 53),(R Z6554 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3826,Z7797,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4250 u87 87) u127 127),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1189,(R (R Z5273 u87 87) u106 106),Z1189,Z1189⟩,⟨Z2213,(R (R Z5817 u45 45) u109 109),Z2213,Z2213⟩,⟨(R u121 Z2974 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4505,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1438 96),(R (R Z5391 u45 45) u109 109),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2482,Z6074,Z2482,Z2482⟩,⟨Z3355,(R Z7244 u46 46),Z3355,Z3355⟩⟩,⟨⟨Z605,(R Z4691 u127 127),Z605,Z605⟩,⟨Z1816,(R (R Z5507 u91 91) u127 127),Z1816,Z1816⟩,⟨Z2690,Z6342,Z2690,Z2690⟩,⟨Z3633,(R (R Z7511 u64 64) u128 128),Z3633,Z3633⟩⟩,⟨⟨(R u86 Z895 86),(R (R Z4859 u78 78) u106 106),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z2022,(R (R Z5716 u106 106) u127 127),Z2022,Z2022⟩,⟨(R u53 Z2809 53),(R Z6658 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3868,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4294,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1253 57),(R Z5294 u87 87),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2240,(R (R Z5835 u45 45) u109 109),Z2240,Z2240⟩,⟨(R u121 Z3027 121),(R (R Z7021 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4572 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u95 Z1633 95) 96),Z5409,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6126,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3420,(R Z7328 u46 46),Z3420,Z3420⟩⟩,⟨⟨(R u95 (R u79 Z734 79) 95),(R (R (R Z4783 u78 78) u87 87) u127 127),(R u95 (R u79 Z734 79) 95),(R u95 (R u79 Z734 79) 95)⟩,⟨(R u68 Z1854 68),(R (R Z5549 u93 93) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2715,Z6418,Z2715,Z2715⟩,⟨Z3707,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3707,Z3707⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R (R Z4877 u45 45) u78 78) u109 109),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2050,Z5744,Z2050,Z2050⟩,⟨Z2891,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2891,Z2891⟩,(R Z3914 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23834 ok23834)
