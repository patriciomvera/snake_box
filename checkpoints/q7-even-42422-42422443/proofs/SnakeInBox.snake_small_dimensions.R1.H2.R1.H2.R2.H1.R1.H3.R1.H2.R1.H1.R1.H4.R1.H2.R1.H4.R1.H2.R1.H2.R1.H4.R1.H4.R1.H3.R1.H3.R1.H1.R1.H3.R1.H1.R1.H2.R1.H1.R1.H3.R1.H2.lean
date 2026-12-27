import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s27322 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 10805821584) (lf 9150620983040286703660) (lf 10805821584) (lf 10805821584)) (node (lf 7047028805) (lf 1022431477239513148) (lf 7047028805) (lf 7047028805)) (node (lf 7449731119) (lf 14765391920) (lf 7449731119) (lf 7449731119))) (node (node (lf 1646737) (lf 12483338298) (lf 1646737) (lf 1646737)) (node (lf 33538393350181) (lf 15435874388) (lf 33538393350181) (lf 33538393350181)) (node (lf 1071971074416623758) (lf 87970325725196) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 8523800663)) (node (node (lf 14026940559) (lf 1026938371710943318) (lf 14026940559) (lf 14026940559)) (node (lf 12685090965) (lf 1022413881831981068) (lf 12685090965) (lf 12685090965)) (node (lf 136903762043033) (lf 990883187419037716) (lf 136903762043033) (lf 136903762043033)) (lf 3178761)) (node (node (lf 85231410240267290920763402) (lf 1144031961552699420) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16980091053) (lf 138003474497562) (lf 16980091053) (lf 16980091053)) (node (lf 66527500755045) (lf 7969741125347505913888) (lf 66527500755045) (lf 66527500755045)) (lf 3547567))) (node (node (node (lf 1335431) (lf 1105925) (lf 1335431) (lf 1335431)) (node (lf 15369347237) (lf 963865983540953134) (lf 15369347237) (lf 15369347237)) (node (lf 5302231115) (lf 1022431477910601798) (lf 5302231115) (lf 5302231115)) (node (lf 1941737) (lf 107764890763326) (lf 1941737) (lf 1941737))) (node (node (lf 13624270987) (lf 14362001413) (lf 13624270987) (lf 13624270987)) (node (lf 103915460010125) (lf 15301640288) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 990899679556829196) (lf 5839167571) (lf 5839167571)) (lf 13872496542763149099064)) (node (node (lf 10403111059) (lf 1135043454465704056) (lf 10403111059) (lf 10403111059)) (node (lf 12819161239) (lf 1022413881966198798) (lf 12819161239) (lf 12819161239)) (node (lf 120410684874907) (lf 990876590483390486) (lf 120410684874907) (lf 120410684874907)) (lf 3277077)) (node (node (lf 33537319477275) (lf 783713202218582046) (lf 33537319477275) (lf 33537319477275)) (node (lf 17114325151) (lf 15235022880) (lf 17114325151) (lf 17114325151)) (node (lf 15638241449) (lf 103364830920736) (lf 15638241449) (lf 15638241449)) (lf 3391829))) (node (node (node (lf 1613957) (lf 774706000279355399) (lf 1613957) (lf 1613957)) (node (lf 7046766631) (lf 136351925076026) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 1044959922616074328) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 127557308317776) (lf 974899) (lf 974899))) (node (node (lf 1171471) (lf 15435874309) (lf 1171471) (lf 1171471)) (node (lf 105015240155303) (lf 9298086866831360507980) (lf 105015240155303) (lf 105015240155303)) (node (lf 12544308436063486509076) (lf 87970459942926) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2056411)) (node (node (lf 10671562903) (lf 13825064988) (lf 10671562903) (lf 10671562903)) (node (lf 1515673) (lf 1022425976996937748) (lf 1515673) (lf 1515673)) (node (lf 827491) (lf 107762206408726) (lf 827491) (lf 827491)) (lf 3178789)) (node (node (lf 34636696870935) (lf 126454441230366) (lf 34636696870935) (lf 34636696870935)) (node (lf 55531042086981) (lf 1022413883576811558) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941707) (lf 127554087092256) (lf 1941707) (lf 1941707)) (lf 3490139))) (node (node (node (lf 335889) (lf 1144001175226662919) (lf 335889) (lf 335889)) (node (lf 15637881001) (lf 136353133035596) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132620) (lf 990873291277369356) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8121131109)) (node (node (lf 7600842271574581174406) (lf 1035940073407561804) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959233624260750) (lf 1144050653250650196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108004270019068054) (lf 7969669061156398088212) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1720444884832075838)) (node (node (lf 5973155865) (lf 113256140750876) (lf 5973155865) (lf 5973155865)) (node (lf 105015911211163) (lf 124809334931478) (lf 105015911211163) (lf 105015911211163)) (node (lf 8707908163813707907236) (lf 7674692296060883664922) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3260721)) (node (node (lf 855771900802154638) (lf 9150620975343705309214) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 127007486189767) (lf 1022435874480783408) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315497005) (lf 7969840207837843128358) (lf 7315497005) (lf 7315497005)) (lf 3309929)))) (node (node (node (node (lf 286727) (lf 3416479) (lf 286727) (lf 286727)) (node (lf 11208532131) (lf 113261375242286) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 15235252284) (lf 13490512069) (lf 13490512069)) (node (lf 1958063) (lf 108863999754296) (lf 1958063) (lf 1958063))) (node (node (lf 7379454317793767374980) (lf 102261024309255) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 90673421238057828838834188) (lf 119861129461846) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750395977) (lf 7969741114352389636108) (lf 53331750395977) (lf 53331750395977)) (lf 2040055)) (node (node (lf 11879587985) (lf 1117010364392734806) (lf 11879587985) (lf 11879587985)) (node (lf 12684927125) (lf 1022425976460066828) (lf 12684927125) (lf 12684927125)) (node (lf 1117012018962432152) (lf 7674692292762348781588) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3293449)) (node (node (lf 102815008776331) (lf 126450683084828) (lf 102815008776331) (lf 102815008776331)) (node (lf 69823216705583) (lf 1022407286104293408) (lf 69823216705583) (lf 69823216705583)) (node (lf 66527500754985) (lf 7674638256163890004000) (lf 66527500754985) (lf 66527500754985)) (lf 3211591))) (node (node (node (lf 1597579) (lf 229383) (lf 1597579) (lf 1597579)) (node (lf 10846892702916925472774) (lf 9298122879135705120814) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6107521035) (lf 15235334214) (lf 6107521035) (lf 6107521035)) (node (lf 1941681) (lf 14765506622) (lf 1941681) (lf 1941681))) (node (node (lf 1155085) (lf 14630469637) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 17046683744) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430134467) (lf 14765096972) (lf 14430134467) (lf 14430134467)) (lf 16712114393)) (node (node (lf 1220629) (lf 981871586225405980) (lf 1220629) (lf 1220629)) (node (lf 104465954029718) (lf 1022431474152505358) (lf 104465954029718) (lf 104465954029718)) (node (lf 9224362949183415074970) (lf 990879889018322966) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227927)) (node (node (lf 18143888187405) (lf 7600896314765679738910) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570601027) (lf 1022413883442593828) (lf 5570601027) (lf 5570601027)) (node (lf 909421) (lf 990899680899006496) (lf 909421) (lf 909421)) (lf 3359063))) (node (node (node (lf 319495) (lf 10604290078) (lf 319495) (lf 319495)) (node (lf 3825606697) (lf 9150512904345811009594) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301387) (lf 15571116136) (lf 121510062301387) (lf 121510062301387)) (lf 2056437)) (node (node (lf 96216999387275) (lf 16643981319) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015105904807) (lf 963883576398102606) (lf 105015105904807) (lf 105015105904807)) (node (lf 12618104419557713788950) (lf 7969786151448175050766) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 14020088513050675347516)) (node (node (lf 14429708439) (lf 786460) (lf 14429708439) (lf 14429708439)) (node (lf 16711622809) (lf 138003474448404) (lf 16711622809) (lf 16711622809)) (node (lf 1859779) (lf 14765178902) (lf 1859779) (lf 1859779)) (lf 3309861)) (node (node (lf 88521357615255) (lf 8486421095098641645598) (lf 88521357615255) (lf 88521357615255)) (node (lf 125907840311491) (lf 1022424878693253158) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958091) (lf 96768029491236) (lf 1958091) (lf 1958091)) (lf 3408225))) (node (node (node (lf 598057) (lf 1026915279751708679) (lf 598057) (lf 598057)) (node (lf 3959808043) (lf 117661569302606) (lf 3959808043) (lf 3959808043)) (node (lf 44535523106831) (lf 82472767504396) (lf 44535523106831) (lf 44535523106831)) (lf 7852564565)) (node (node (lf 2214731791) (lf 113258758144078) (lf 2214731791) (lf 2214731791)) (node (lf 1369121227842846736) (lf 9372062999808240975958) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1777753) (lf 6125012668180596998164) (lf 1777753) (lf 1777753)) (lf 1148555360443678910)) (node (node (lf 14563877015) (lf 1135020364117164060) (lf 14563877015) (lf 14563877015)) (node (lf 1126003273486385306) (lf 1044959918186889238) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 57731273252903) (lf 990896381961420826) (lf 57731273252903) (lf 57731273252903)) (lf 3309881)) (node (node (lf 53328528793625) (lf 102266124582956) (lf 53328528793625) (lf 53328528793625)) (node (lf 7896134315035445444742) (lf 1044959919931719728) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941677) (lf 108862791794726) (lf 1941677) (lf 1941677)) (lf 3457387)))) (node (node (node (node (lf 286739) (lf 3539325) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 11677728814) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 1044959920871243838) (lf 14027399365) (lf 14027399365)) (node (lf 17114718415) (lf 127555697705016) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812062219) (lf 13691314252) (lf 1812062219) (lf 1812062219)) (node (lf 103915460059301) (lf 138552827412566) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396644407632368042000) (lf 96766418878476) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 16577781975)) (node (node (lf 1204243) (lf 1144034160575987719) (lf 1204243) (lf 1204243)) (node (lf 134152767963284) (lf 138003474382860) (lf 134152767963284) (lf 134152767963284)) (node (lf 1558312547387064394) (lf 990899680093700116) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3260685)) (node (node (lf 120409073868939) (lf 1035953265466703900) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819325103) (lf 1022418281220735008) (lf 12819325103) (lf 12819325103)) (node (lf 13282196222757367775272) (lf 8560081971703559094304) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3457357))) (node (node (node (lf 7158066364012550996100) (lf 5637373957) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745419427) (lf 112162668904506) (lf 11745419427) (lf 11745419427)) (node (lf 13758980235) (lf 124809335406672) (lf 13758980235) (lf 13758980235)) (node (lf 15638077617) (lf 114362363281476) (lf 15638077617) (lf 15638077617))) (node (node (lf 81000834017453136398098436) (lf 786437) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8707709974640019669132) (lf 139653278580836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 981902380672499858) (lf 82472901722126) (lf 981902380672499858) (lf 981902380672499858)) (lf 136904835801273)) (node (node (lf 10268876947) (lf 11543085084) (lf 10268876947) (lf 10268876947)) (node (lf 135252682260630) (lf 16845488142) (lf 135252682260630) (lf 135252682260630)) (node (lf 16913244378) (lf 96767089967126) (lf 16913244378) (lf 16913244378)) (lf 3162395)) (node (node (lf 1302559) (lf 9371783745845017919518) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 1022424878559035428) (lf 13624729795) (lf 13624729795)) (node (lf 909387) (lf 7969930276531855818784) (lf 909387) (lf 909387)) (lf 3490135))) (node (node (node (lf 1368199) (lf 927828393717252126) (lf 1368199) (lf 1368199)) (node (lf 11879653543) (lf 9150620990736868098106) (lf 11879653543) (lf 11879653543)) (node (lf 114912724033677) (lf 990869992742436876) (lf 114912724033677) (lf 114912724033677)) (lf 2023651)) (node (node (lf 113811198713999) (lf 16912449543) (lf 113811198713999) (lf 113811198713999)) (node (lf 131404458746023) (lf 1035945568885194836) (lf 131404458746023) (lf 131404458746023)) (node (lf 119311441748167) (lf 990895281644470286) (lf 119311441748167) (lf 119311441748167)) (lf 16980549853)) (node (node (lf 2214797335) (lf 16912449564) (lf 2214797335) (lf 2214797335)) (node (lf 34638576115755) (lf 1022405086409916438) (lf 34638576115755) (lf 34638576115755)) (node (lf 107598678076773038304280644) (lf 7969714100451206758426) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260711)) (node (node (lf 105014166282383) (lf 963857187447930910) (lf 105014166282383) (lf 105014166282383)) (node (lf 1026930679425286276) (lf 124809335062566) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056363) (lf 104464611000356) (lf 2056363) (lf 2056363)) (lf 3391845))) (node (node (node (lf 1384583) (lf 11677319175) (lf 1384583) (lf 1384583)) (node (lf 11611234443) (lf 126457662455886) (lf 11611234443) (lf 11611234443)) (node (lf 114912858267791) (lf 7969687071156861091852) (lf 114912858267791) (lf 114912858267791)) (lf 16980549861)) (node (node (lf 3288473613) (lf 1035941173053407310) (lf 3288473613) (lf 3288473613)) (node (lf 11879702697) (lf 1144050653250650208) (lf 11879702697) (lf 11879702697)) (node (lf 66526963769431) (lf 84672327663636) (lf 66526963769431) (lf 66526963769431)) (lf 2072825)) (node (node (lf 12416458905) (lf 6443139100) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860077) (lf 1022413882771505178) (lf 68723570860077) (lf 68723570860077)) (node (lf 131407277777063) (lf 990906277566218266) (lf 131407277777063) (lf 131407277777063)) (lf 3506491)) (node (node (lf 10625473221738958618640) (lf 117659287601196) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8486466157489704943750) (lf 1022431476971077688) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484301) (lf 8560118009296671146032) (lf 16980484301) (lf 16980484301)) (lf 3424627)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 139649654702126) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077641) (lf 124809335308356) (lf 15638077641) (lf 15638077641)) (node (lf 16040927441) (lf 114361826410556) (lf 16040927441) (lf 16040927441))) (node (node (lf 11476770955) (lf 13825531982) (lf 11476770955) (lf 11476770955)) (node (lf 97318390243469) (lf 126458467762266) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432137) (lf 7969840193544191967244) (lf 14027432137) (lf 14027432137)) (lf 66527500640313)) (node (node (lf 1812127763) (lf 1117018060839911524) (lf 1812127763) (lf 1812127763)) (node (lf 16577454265) (lf 1022401787338113038) (lf 16577454265) (lf 16577454265)) (node (lf 12765696388194831515674) (lf 114359142055956) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260687)) (node (node (lf 981886983952621706) (lf 1144050653250650140) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 140200551866543) (lf 1022431475360464928) (lf 140200551866543) (lf 140200551866543)) (node (lf 16712016103) (lf 8560118000500578123808) (lf 16712016103) (lf 16712016103)) (lf 3244369))) (node (node (node (lf 565253) (lf 126450682527751) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 119859250413626) (lf 1384489) (lf 1384489)) (node (lf 14698504387) (lf 124809335472216) (lf 14698504387) (lf 14698504387)) (node (lf 958547) (lf 14765572166) (lf 958547) (lf 958547))) (node (node (lf 774698310208405636) (lf 15301640197) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91277957943850287122169894) (lf 138555109113976) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12544182333624451366932) (lf 6789122473134578204686) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1007707)) (node (node (lf 10256524826167014998022) (lf 1026916379263352860) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1405189058262794264) (lf 1022407285298987028) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 193520556769360) (lf 990895282181341206) (lf 193520556769360) (lf 193520556769360)) (lf 3244321)) (node (node (lf 18144022421519) (lf 117658348077086) (lf 18144022421519) (lf 18144022421519)) (node (lf 1613893) (lf 124809335046180) (lf 1613893) (lf 1613893)) (node (lf 109412288176133264657432618) (lf 990910676015448096) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359067))) (node (node (node (lf 204807) (lf 981871589245796382) (lf 204807) (lf 204807)) (node (lf 12416524453) (lf 119860458373196) (lf 12416524453) (lf 12416524453)) (node (lf 130306960629901) (lf 6051198665889813790732) (lf 130306960629901) (lf 130306960629901)) (lf 1859795)) (node (node (lf 113811198828687) (lf 17046683655) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715651750) (lf 125351037239380) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 118211661586583) (lf 118756785979406) (lf 118211661586583) (lf 118211661586583)) (lf 2089087)) (node (node (lf 3825410069) (lf 1035940071326973980) (lf 3825410069) (lf 3825410069)) (node (lf 94905178115550791936065562) (lf 1022420479572934678) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 130307766132901) (lf 990888685379911706) (lf 130307766132901) (lf 130307766132901)) (lf 3408175)) (node (node (lf 105014031999119) (lf 1116979577060229150) (lf 105014031999119) (lf 105014031999119)) (node (lf 56630687948871) (lf 1022418282294476848) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693645) (lf 6789194543922755797030) (lf 7315693645) (lf 7315693645)) (lf 3359079))) (node (node (node (lf 1384581) (lf 95663954444295) (lf 1384581) (lf 1384581)) (node (lf 12550758563) (lf 14362001492) (lf 12550758563) (lf 12550758563)) (node (lf 1071971074416656582) (lf 6936696424625011425292) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 8523817079)) (node (node (lf 5436219409) (lf 125351037140999) (lf 5436219409) (lf 5436219409)) (node (lf 797232803100295312) (lf 1022401787203895308) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 103971162662587912732344344) (lf 990879888884105236) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3416479)) (node (node (lf 32437673631771) (lf 117654187327516) (lf 32437673631771) (lf 32437673631771)) (node (lf 1423205656064000028) (lf 1022425977399590938) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 9076870068535266394310) (lf 14765211674) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277117)) (node (node (lf 10625756950164750401552) (lf 126455380754476) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5973286983) (lf 15235219512) (lf 5973286983) (lf 5973286983)) (node (lf 7449927759) (lf 108863462883376) (lf 7449927759) (lf 7449927759)) (lf 3424633))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 88521290481808) (lf 102266258800686) (lf 88521290481808) (lf 88521290481808)) (node (lf 5973352521) (lf 1022435875286089788) (lf 5973352521) (lf 5973352521)) (node (lf 1958119) (lf 127555160834096) (lf 1958119) (lf 1958119))) (node (node (lf 1384601) (lf 12482723847) (lf 1384601) (lf 1384601)) (node (lf 26941055082509) (lf 16643981396) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071970524325265550) (lf 7969732107153134878732) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 7986798679)) (node (node (lf 10805715085) (lf 1026938371845161046) (lf 10805715085) (lf 10805715085)) (node (lf 12416491669) (lf 1022418279878557708) (lf 12416491669) (lf 12416491669)) (node (lf 136354006221000) (lf 91269397528596) (lf 136354006221000) (lf 136354006221000)) (lf 3211529)) (node (node (lf 85232590831888008332066826) (lf 119853210615836) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 138551150198956) (lf 15234973722) (lf 138551150198956) (lf 138551150198956)) (node (lf 57731273498697) (lf 91270202834976) (lf 57731273498697) (lf 57731273498697)) (lf 3227973))) (node (node (node (lf 1597575) (lf 94566925828124) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 95663954755630) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107537483) (lf 1022435875957178438) (lf 6107537483) (lf 6107537483)) (node (lf 15906709713) (lf 108864402407486) (lf 15906709713) (lf 15906709713))) (node (node (lf 11476885643) (lf 14362386518) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884133) (lf 15435874400) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107603027) (lf 108861046964236) (lf 6107603027) (lf 6107603027)) (lf 16712130793)) (node (node (lf 14161207443) (lf 1144052852273938439) (lf 14161207443) (lf 14161207443)) (node (lf 16577454247) (lf 1022418280012775438) (lf 16577454247) (lf 16577454247)) (node (lf 1126020867820241098) (lf 84672461881366) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3293461)) (node (node (lf 15944730714125) (lf 7895990176750040891422) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551768223) (lf 16845635616) (lf 140200551768223) (lf 140200551768223)) (node (lf 16712016073) (lf 990896382364074016) (lf 16712016073) (lf 16712016073)) (lf 3424597))) (node (node (node (lf 1105927) (lf 783713199668314119) (lf 1105927) (lf 1105927)) (node (lf 3288670245) (lf 138550948364346) (lf 3288670245) (lf 3288670245)) (node (lf 12249124497688531386436) (lf 1859804) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 679987) (lf 14765719640) (lf 679987) (lf 679987))) (node (node (lf 43433863667727) (lf 15436128358) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524477583) (lf 112156629172300) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761367) (lf 8560009904213916385294) (lf 1761367) (lf 1761367)) (lf 2056379)) (node (node (lf 14429659287) (lf 688156) (lf 14429659287) (lf 14429659287)) (node (lf 2039993) (lf 1022431474555158548) (lf 2039993) (lf 2039993)) (node (lf 843875) (lf 108861718052886) (lf 843875) (lf 843875)) (lf 3195173)) (node (node (lf 34636696870927) (lf 136350046027806) (lf 34636696870927) (lf 34636696870927)) (node (lf 97926090784102505085681668) (lf 1022418281623388198) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941675) (lf 7010510435711887654948) (lf 1941675) (lf 1941675)) (lf 3539291))) (node (node (node (lf 598033) (lf 11543085061) (lf 598033) (lf 598033)) (node (lf 1400875) (lf 138552156323916) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 81373255860236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121131093)) (node (node (lf 7600842271574514024582) (lf 113258758045774) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1450033) (lf 1035945568885276758) (lf 1450033) (lf 1450033)) (node (lf 9076770979996205891734) (lf 990874391325884436) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14093884496544902529086)) (node (node (lf 10268893333) (lf 1026933971449659420) (lf 10268893333) (lf 10268893333)) (node (lf 1126004373065261226) (lf 138003474464790) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 9003056068993060733092) (lf 7969840201240773361690) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3309873)) (node (node (lf 855771350710796430) (lf 9298194927933650157598) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 118211393151171) (lf 124809335144496) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941733) (lf 103365233573926) (lf 1941733) (lf 1941733)) (lf 3342697)))) (node (node (node (node (lf 548871) (lf 3441021) (lf 548871) (lf 548871)) (node (lf 11476967587) (lf 11677630510) (lf 11476967587) (lf 11476967587)) (node (lf 14027399367) (lf 1044959920737026108) (lf 14027399367) (lf 14027399367)) (node (lf 17114718439) (lf 114361557975096) (lf 17114718439) (lf 17114718439))) (node (node (lf 1138699) (lf 1026922976333217799) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 14362083414) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395921) (lf 91268860657676) (lf 53331750395921) (lf 53331750395921)) (lf 17114783975)) (node (node (lf 14027071633) (lf 119855827910746) (lf 14027071633) (lf 14027071633)) (node (lf 103366442385556) (lf 1022431474018287628) (lf 103366442385556) (lf 103366442385556)) (node (lf 1117012018962432152) (lf 990895282047123476) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3326217)) (node (node (lf 120407194820747) (lf 136347495694364) (lf 120407194820747) (lf 120407194820747)) (node (lf 69823216705567) (lf 1022408385615937568) (lf 69823216705567) (lf 69823216705567)) (node (lf 66527500738633) (lf 7969786161343779700768) (lf 66527500738633) (lf 66527500738633)) (lf 3342663))) (node (node (node (lf 1335443) (lf 1105948) (lf 1335443) (lf 1335443)) (node (lf 10847144904496058220550) (lf 8412697177994545545262) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893214411) (lf 16845946950) (lf 13893214411) (lf 13893214411)) (node (lf 15906513073) (lf 127556100358206) (lf 15906513073) (lf 15906513073))) (node (node (lf 42334217805837) (lf 14630821978) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 126459138850916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134419) (lf 127552744914956) (lf 14430134419) (lf 14430134419)) (lf 16712016089)) (node (node (lf 10182728842672787832836) (lf 1035914782559158300) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135252682408102) (lf 1022435872199081998) (lf 135252682408102) (lf 135252682408102)) (node (lf 1126020317460381850) (lf 87970996813846) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3277079)) (node (node (lf 33537319477269) (lf 837756397747126302) (lf 33537319477269) (lf 33537319477269)) (node (lf 13356277955) (lf 1022418281489170468) (lf 13356277955) (lf 13356277955)) (node (lf 893003) (lf 8560172043696106668064) (lf 893003) (lf 893003)) (lf 3408215))) (node (node (node (lf 581639) (lf 10603446279) (lf 581639) (lf 581639)) (node (lf 7046832169) (lf 981886979388637242) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082829) (lf 5903597691702104670220) (lf 114912724082829) (lf 114912724082829)) (lf 2007267)) (node (node (lf 113809185431691) (lf 16644104312) (lf 113809185431691) (lf 113809185431691)) (node (lf 96218744414351) (lf 9298194954321929224270) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511405016791359471638) (lf 96766553096206) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1711436586065756220)) (node (node (lf 7895918115861830975622) (lf 15301640220) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1531963) (lf 15234924564) (lf 1531963) (lf 1531963)) (node (lf 1859747) (lf 127553416003606) (lf 1859747) (lf 1859747)) (lf 3326245)) (node (node (lf 105014166282395) (lf 927828390294700062) (lf 105014166282395) (lf 105014166282395)) (node (lf 125907840344261) (lf 1022425978204897318) (lf 125907840344261) (lf 125907840344261)) (node (lf 1958059) (lf 990893084097576996) (lf 1958059) (lf 1958059)) (lf 3440993))) (node (node (node (lf 79791760605869320014184452) (lf 1116987274514333740) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745468587) (lf 119860592590926) (lf 11745468587) (lf 11745468587)) (node (lf 12322920480632667160590) (lf 5903651734897633214476) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 16980582645)) (node (node (lf 3288473615) (lf 1026933973664432206) (lf 3288473615) (lf 3288473615)) (node (lf 1369121227708629008) (lf 9150621008329054142554) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 53332287348821) (lf 6936669407425293664276) (lf 53332287348821) (lf 53332287348821)) (lf 17114833145)) (node (node (lf 10805780629) (lf 1144027563506122780) (lf 10805780629) (lf 10805780629)) (node (lf 1126004372998013082) (lf 1022405086678351898) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 108203214782563847118798918) (lf 104463939911706) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3326265)) (node (node (lf 53328528793617) (lf 112161729380396) (lf 53328528793617) (lf 53328528793617)) (node (lf 8486430125394151096454) (lf 1022420481854636088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980484325) (lf 114360350015526) (lf 16980484325) (lf 16980484325)) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 3359103) (lf 548883) (lf 548883)) (node (lf 10773096719422698307588) (lf 125356003328046) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14564270277) (lf 1022425980218163268) (lf 14564270277) (lf 14564270277)) (node (lf 17114718383) (lf 104466221613116) (lf 17114718383) (lf 17114718383))) (node (node (lf 5033385995) (lf 13825064965) (lf 5033385995) (lf 5033385995)) (node (lf 95119232770189) (lf 139652339056726) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448525) (lf 990893082486964236) (lf 14027448525) (lf 14027448525)) (lf 2023655)) (node (node (lf 1543675923) (lf 126452897726560) (lf 1543675923) (lf 1543675923)) (node (lf 134153036398740) (lf 15234859020) (lf 134153036398740) (lf 134153036398740)) (node (lf 1558312547387064346) (lf 990900779605344276) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3293453)) (node (node (lf 837756402512576650) (lf 1117018059967332380) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12819325087) (lf 1022420480244023328) (lf 12819325087) (lf 12819325087)) (node (lf 13282196222757233557544) (lf 7969822190140798730272) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3490125))) (node (node (node (lf 106501) (lf 5637373959) (lf 106501) (lf 106501)) (node (lf 15503515811) (lf 113262180548666) (lf 15503515811) (lf 15503515811)) (node (lf 13893198019) (lf 138003474939984) (lf 13893198019) (lf 13893198019)) (node (lf 1712305) (lf 990910678431367236) (lf 1712305) (lf 1712305))) (node (node (lf 95117487743115) (lf 1089632) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488437388) (lf 136354877866086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972369477) (lf 990876589946519566) (lf 48933972369477) (lf 48933972369477)) (lf 9187586568371679461560)) (node (node (lf 83572884127876) (lf 94563637493788) (lf 83572884127876) (lf 83572884127876)) (node (lf 1515577) (lf 1044959917650018318) (lf 1515577) (lf 1515577)) (node (lf 138553297944780) (lf 7969822184643240591382) (lf 138553297944780) (lf 138553297944780)) (lf 3408159)) (node (node (lf 18144022454295) (lf 112160789856286) (lf 18144022454295) (lf 18144022454295)) (node (lf 14161600707) (lf 1022425978070679588) (lf 14161600707) (lf 14161600707)) (node (lf 909355) (lf 990906277968871456) (lf 909355) (lf 909355)) (lf 3227993))) (node (node (node (lf 1630343) (lf 86870344761374) (lf 1630343) (lf 1630343)) (node (lf 12416524455) (lf 113263388508236) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301325) (lf 78074720927756) (lf 121510062301325) (lf 121510062301325)) (lf 2023635)) (node (node (lf 96217938911371) (lf 16912539772) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384938639) (lf 1144031961552699476) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748119) (lf 103363622961166) (lf 119311441748119) (lf 119311441748119)) (lf 16980484317)) (node (node (lf 3825410071) (lf 17046683676) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550665770) (lf 1022407285433204758) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 107598678076773038304280612) (lf 990879889286758426) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309863)) (node (node (lf 87421577519247) (lf 981871586225848350) (lf 87421577519247) (lf 87421577519247)) (node (lf 1026932878448541828) (lf 11140882470) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1663147) (lf 108862657576996) (lf 1663147) (lf 1663147)) (lf 3424613))) (node (node (node (lf 1646727) (lf 11678048302) (lf 1646727) (lf 1646727)) (node (lf 11745452195) (lf 136353267253326) (lf 11745452195) (lf 11745452195)) (node (lf 131405666967695) (lf 990876589812301836) (lf 131405666967695) (lf 131405666967695)) (lf 2072821)) (node (node (lf 5435957261) (lf 1144027563506122759) (lf 5435957261) (lf 5435957261)) (node (lf 11879702673) (lf 9298276032309361573990) (lf 11879702673) (lf 11879702673)) (node (lf 66526963769429) (lf 6936696429023057936404) (lf 66526963769429) (lf 66526963769429)) (lf 17047716088)) (node (node (lf 14563942553) (lf 125351037141020) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860061) (lf 1022418280818081818) (lf 68723570860061) (lf 68723570860061)) (node (lf 128108608413863) (lf 114359544709146) (lf 128108608413863) (lf 128108608413863)) (lf 3522875)) (node (node (lf 87046200935750735069642768) (lf 119858310889516) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1646665) (lf 1022435875017654328) (lf 1646665) (lf 1646665)) (node (lf 16980484269) (lf 7969840213335401267248) (lf 16980484269) (lf 16980484269)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (node (lf 15369281699) (lf 8412634127599762243630) (lf 15369281699) (lf 15369281699)) (node (lf 15638143177) (lf 138003474841668) (lf 15638143177) (lf 15638143177)) (node (lf 1958097) (lf 990910677894496316) (lf 1958097) (lf 1958097))) (node (node (lf 13624254603) (lf 688133) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577765) (lf 136354072559706) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027432081) (lf 990895281510252556) (lf 14027432081) (lf 14027432081)) (lf 13872496543863466164312)) (node (node (lf 10134659219) (lf 1117018059967332359) (lf 10134659219) (lf 10134659219)) (node (lf 12416508055) (lf 1022405085873045518) (lf 12416508055) (lf 12416508055)) (node (lf 121510733439179) (lf 990910675210141716) (lf 121510733439179) (lf 121510733439179)) (lf 3178773)) (node (node (lf 981886983751221386) (lf 94568603549726) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 140200551866527) (lf 1022435873407041568) (lf 140200551866527) (lf 140200551866527)) (node (lf 15638257865) (lf 7674692299359418548256) (lf 15638257865) (lf 15638257865)) (lf 3260753))) (node (node (node (lf 1155205) (lf 136348368306204) (lf 1155205) (lf 1155205)) (node (lf 2751782949) (lf 12483035194) (lf 2751782949) (lf 2751782949)) (node (lf 14698504331) (lf 138003475005528) (lf 14698504331) (lf 14698504331)) (node (lf 958515) (lf 990910679236673616) (lf 958515) (lf 958515))) (node (node (lf 918813498284261508) (lf 15301910628) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91277957943849737030778894) (lf 139654620758136) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544308436063486623764) (lf 7674566188674247294990) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1007675)) (node (node (lf 84023517438318590189256710) (lf 12482723868) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1405189058262794264) (lf 1022408384810631188) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 193520556769312) (lf 103364159832086) (lf 193520556769312) (lf 193520556769312)) (lf 3277089)) (node (node (lf 34636831121431) (lf 119857371365406) (lf 34636831121431) (lf 34636831121431)) (node (lf 55531042021443) (lf 138003474579492) (lf 55531042021443) (lf 55531042021443)) (node (lf 1958125) (lf 118757993938976) (lf 1958125) (lf 1958125)) (lf 3391835))) (node (node (node (lf 335879) (lf 1035914782559158279) (lf 335879) (lf 335879)) (node (lf 15637749925) (lf 13690994764) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132676) (lf 6124985642184786214924) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1126035163149254866)) (node (node (lf 6420178585566483398790) (lf 17046757502) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781442908838841073806) (lf 126450683084884) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804116066455) (lf 14765113358) (lf 135804116066455) (lf 135804116066455)) (lf 1720444884832141422)) (node (node (lf 5972893717) (lf 1117004865827602460) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124557991190806554) (lf 1022425977131155478) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 128108474179749) (lf 990893083426488346) (lf 128108474179749) (lf 128108474179749)) (lf 3457327)) (node (node (lf 720663361889681550) (lf 963857188119035934) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 98531217785703672605851654) (lf 1022420481317765168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693613) (lf 8560081975002093977638) (lf 7315693613) (lf 7315693613)) (lf 3408231))) (node (node (node (lf 1646725) (lf 95666572099630) (lf 1646725) (lf 1646725)) (node (lf 12550758539) (lf 14630469716) (lf 12550758539) (lf 12550758539)) (node (lf 936862535504150670) (lf 7674566187574735667212) (lf 936862535504150670) (lf 936862535504150670)) (lf 8121147495)) (node (node (lf 9731956877) (lf 136348502523988) (lf 9731956877) (lf 9731956877)) (node (lf 3959840803) (lf 1022405085738827788) (lf 3959840803) (lf 3959840803)) (node (lf 103972048106303450790821912) (lf 87970862596116) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3449251)) (node (node (lf 50029859676187) (lf 1026938369496236060) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107373) (lf 1022431474957811738) (lf 12685107373) (lf 12685107373)) (node (lf 9076870068535266394278) (lf 127553684439066) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309885)) (node (node (lf 88521290481808) (lf 136350985551916) (lf 88521290481808) (lf 88521290481808)) (node (lf 7047028807) (lf 1044959920468590648) (lf 7047028807) (lf 7047028807)) (node (lf 7449927727) (lf 114361021104176) (lf 7449927727) (lf 7449927727)) (lf 3449251))))) (node (node (node (node (node (lf 90119) (lf 3375485) (lf 90119) (lf 90119)) (node (lf 10805772432) (lf 8412553062806469427246) (lf 10805772432) (lf 10805772432)) (node (lf 7047094345) (lf 124809335242812) (lf 7047094345) (lf 7047094345)) (node (lf 2089199) (lf 7969840217733447778360) (lf 2089199) (lf 2089199))) (node (node (lf 1646745) (lf 12483354682) (lf 1646745) (lf 1646745)) (node (lf 33538393350157) (lf 16912449620) (lf 33538393350157) (lf 33538393350157)) (node (lf 1712209) (lf 990882087370522636) (lf 1712209) (lf 1712209)) (lf 16712130791)) (node (node (lf 11879456909) (lf 1035945570965700694) (lf 11879456909) (lf 11879456909)) (node (lf 16443187365) (lf 1022420478901846028) (lf 16443187365) (lf 16443187365)) (node (lf 119311374549144) (lf 990888684977258516) (lf 119311374549144) (lf 119311374549144)) (lf 3227913)) (node (node (lf 102815008776339) (lf 1144034160575987740) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564735) (lf 16845586458) (lf 1564735) (lf 1564735)) (node (lf 57731273498665) (lf 8560036935707285307424) (lf 57731273498665) (lf 57731273498665)) (lf 3260741))) (node (node (node (lf 1204363) (lf 229381) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 1035923578652622894) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 124809335324742) (lf 6107553867) (lf 6107553867)) (node (lf 15906709681) (lf 114361960628286) (lf 15906709681) (lf 15906709681))) (node (node (lf 13624369291) (lf 14362001415) (lf 13624369291) (lf 13624369291)) (node (lf 130303739076749) (lf 16643981408) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107619411) (lf 990910674673270796) (lf 6107619411) (lf 6107619411)) (lf 16712130777)) (node (node (lf 14161240211) (lf 10603446300) (lf 14161240211) (lf 14161240211)) (node (lf 16577454231) (lf 1022420479036063758) (lf 16577454231) (lf 16577454231)) (node (lf 1126020867820241050) (lf 6789122477532624715798) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3162391)) (node (node (lf 33537051025429) (lf 8486285987109820284958) (lf 33537051025429) (lf 33537051025429)) (node (lf 1144019321196232862) (lf 1044959918857977888) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 16712016041) (lf 104464342564896) (lf 16712016041) (lf 16712016041)) (lf 3473749))) (node (node (node (lf 122887) (lf 837756396002066439) (lf 122887) (lf 122887)) (node (lf 3825541157) (lf 139650460008506) (lf 3825541157) (lf 3825541157)) (node (lf 12249124497688531386380) (lf 2056412) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 111830139851395718072385586) (lf 15571058792) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81604190059559036492267526) (lf 16643981317) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015240155279) (lf 8486484170782192386124) (lf 105015240155279) (lf 105015240155279)) (node (lf 48934106488855) (lf 7305658328797149446158) (lf 48934106488855) (lf 48934106488855)) (lf 2072701)) (node (node (lf 10671546515) (lf 14362001436) (lf 10671546515) (lf 10671546515)) (node (lf 16711622825) (lf 1022435872601735188) (lf 16711622825) (lf 16711622825)) (node (lf 1876195) (lf 114359276273686) (lf 1876195) (lf 1876195)) (lf 3227941)) (node (node (lf 34636696838159) (lf 138549069316126) (lf 34636696838159) (lf 34636696838159)) (node (lf 97926681079912863791333380) (lf 1022420480646676518) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958115) (lf 91270471270436) (lf 1958115) (lf 1958115)) (lf 3318163))) (node (node (node (lf 335897) (lf 11543814188) (lf 335897) (lf 335897)) (node (lf 3154485291) (lf 139651667968076) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898083468) (lf 7969669056758351577100) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8389566565)) (node (node (lf 1187857) (lf 963883579015348302) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 9150621006130030886998) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1108004270018969750) (lf 82473304375316) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 17114783935)) (node (node (lf 10805780631) (lf 1035941170838618140) (lf 10805780631) (lf 10805780631)) (node (lf 1126004373065261210) (lf 15234940950) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9003074083391570215076) (lf 990895282449776666) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227961)) (node (node (lf 1318945) (lf 95669054717996) (lf 1318945) (lf 1318945)) (node (lf 127007486173379) (lf 138003474677808) (lf 127007486173379) (lf 127007486173379)) (node (lf 2072813) (lf 104464745218086) (lf 2072813) (lf 2072813)) (lf 3359083)))) (node (node (node (node (lf 155659) (lf 3473789) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 117659421818926) (lf 11476983971) (lf 11476983971)) (node (lf 14564270279) (lf 1022431477373730878) (lf 14564270279) (lf 14564270279)) (node (lf 16040911055) (lf 118759604551736) (lf 16040911055) (lf 16040911055))) (node (node (lf 1006739467) (lf 1144016568389681159) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511147) (lf 126458199326806) (lf 103915728511147) (lf 103915728511147)) (node (lf 101553310987325458780586000) (lf 7674638245168773726220) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17114783959)) (node (node (lf 14027202705) (lf 1026940568519524359) (lf 14027202705) (lf 14027202705)) (node (lf 134153036562596) (lf 1022435872064864268) (lf 134153036562596) (lf 134153036562596)) (node (lf 136354006106264) (lf 103364025614356) (lf 136354006106264) (lf 136354006106264)) (lf 3195149)) (node (node (lf 120409073901723) (lf 138546787385372) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216607263) (lf 1022413883174158368) (lf 69823216607263) (lf 69823216607263)) (node (lf 66527500738601) (lf 990888685782564896) (lf 66527500738601) (lf 66527500738601)) (lf 3391821))) (node (node (node (lf 1597587) (lf 112155286536199) (lf 1597587) (lf 1597587)) (node (lf 11745435815) (lf 1135002771931267118) (lf 11745435815) (lf 11745435815)) (node (lf 13758980291) (lf 1044959921408114758) (lf 13758980291) (lf 13758980291)) (node (lf 1908945) (lf 990900782826569796) (lf 1908945) (lf 1908945))) (node (node (lf 80999653353768227677749252) (lf 14630469639) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 136354743648356) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569923) (lf 990873291411587086) (lf 14698569923) (lf 14698569923)) (lf 16712016057)) (node (node (lf 83418980732527781374738436) (lf 1134993975837704220) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135252682408086) (lf 124809334865934) (lf 135252682408086) (lf 135252682408086)) (node (lf 139103053766861) (lf 90170020102166) (lf 139103053766861) (lf 139103053766861)) (lf 3293463)) (node (node (lf 33537319477261) (lf 7896044219945569435678) (lf 33537319477261) (lf 33537319477261)) (node (lf 13624713411) (lf 1022420480512458788) (lf 13624713411) (lf 13624713411)) (node (lf 892971) (lf 108862389141536) (lf 892971) (lf 892971)) (lf 3424599))) (node (node (node (lf 1171591) (lf 10604306462) (lf 1171591) (lf 1171591)) (node (lf 7046897705) (lf 1144016568389894202) (lf 7046897705) (lf 7046897705)) (node (lf 121509793849485) (lf 7674485122781442850828) (lf 121509793849485) (lf 121509793849485)) (lf 2007251)) (node (node (lf 96217938927759) (lf 16912449541) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015105904783) (lf 9298276019115222040654) (lf 105015105904783) (lf 105015105904783)) (node (lf 12618104419557713690646) (lf 101164599672846) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 1711436586065690684)) (node (node (lf 1253401) (lf 15435874332) (lf 1253401) (lf 1253401)) (node (lf 34638710399003) (lf 1044959918052671508) (lf 34638710399003) (lf 34638710399003)) (node (lf 1876069) (lf 6936696432321592819738) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 88521357582479) (lf 8486430102297896402974) (lf 88521357582479) (lf 88521357582479)) (node (lf 918844288368394372) (lf 1022431475763118118) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859787) (lf 7969840206738331500580) (lf 1859787) (lf 1859787)) (lf 3490145))) (node (node (node (lf 1187975) (lf 1135001673023848492) (lf 1187975) (lf 1187975)) (node (lf 11611234467) (lf 13825212494) (lf 11611234467) (lf 11611234467)) (node (lf 114912858300615) (lf 6125012663782550487052) (lf 114912858300615) (lf 114912858300615)) (lf 16712114405)) (node (node (lf 5435957263) (lf 1035941172919189582) (lf 5435957263) (lf 5435957263)) (node (lf 97318524526761) (lf 1035953265466703968) (lf 97318524526761) (lf 97318524526761)) (node (lf 66526426882133) (lf 7674539170375017906196) (lf 66526426882133) (lf 66526426882133)) (lf 2089213)) (node (node (lf 12416393365) (lf 117653516222492) (lf 12416393365) (lf 12416393365)) (node (lf 1548349) (lf 1022407285701640218) (lf 1548349) (lf 1548349)) (node (lf 108203214782563847118798886) (lf 990900780007997466) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359035)) (node (node (lf 53328528777241) (lf 113261241024556) (lf 53328528777241) (lf 53328528777241)) (node (lf 8486466154191170060422) (lf 1022424879901212728) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676941) (lf 118758396592166) (lf 15906676941) (lf 15906676941)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 136351119769646) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012101) (lf 1022431477776384068) (lf 15638012101) (lf 15638012101)) (node (lf 16040714415) (lf 990899682778054716) (lf 16040714415) (lf 16040714415))) (node (node (lf 9597722763) (lf 13825515598) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059277) (lf 14630518874) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448521) (lf 101164465455116) (lf 14027448521) (lf 14027448521)) (lf 2023639)) (node (node (lf 1812111379) (lf 139646433230855) (lf 1812111379) (lf 1812111379)) (node (lf 12819308711) (lf 1044959917515800588) (lf 12819308711) (lf 12819308711)) (node (lf 1558312547386998810) (lf 108861583835156) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3162383)) (node (node (lf 981871590588432522) (lf 1117019159478976540) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 17114325179) (lf 1022424878290599968) (lf 17114325179) (lf 17114325179)) (node (lf 15638257893) (lf 990893083829141536) (lf 15638257893) (lf 15638257893)) (lf 3408207))) (node (node (node (lf 172037) (lf 117656804573212) (lf 172037) (lf 172037)) (node (lf 15503581351) (lf 12482936890) (lf 15503581351) (lf 15503581351)) (node (lf 14698537163) (lf 15235416144) (lf 14698537163) (lf 14698537163)) (node (lf 1071986469257216176) (lf 14765555780) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 112711552835723) (lf 786439) (lf 112711552835723) (lf 112711552835723)) (node (lf 1433647) (lf 138553901154406) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 84671925010446) (lf 48933972254741) (lf 48933972254741)) (lf 1024123)) (node (node (lf 1237015) (lf 11677319196) (lf 1237015) (lf 1237015)) (node (lf 171527639466008) (lf 1022401787740766228) (lf 171527639466008) (lf 171527639466008)) (node (lf 16913244364) (lf 101165136543766) (lf 16913244364) (lf 16913244364)) (lf 3178785)) (node (node (lf 18144022454287) (lf 113260301500446) (lf 18144022454287) (lf 18144022454287)) (node (lf 14161633475) (lf 1022431475628900388) (lf 14161633475) (lf 14161633475)) (node (lf 811083) (lf 114359947362336) (lf 811083) (lf 811083)) (lf 3277145))) (node (node (node (lf 57349) (lf 86870478979102) (lf 57349) (lf 57349)) (node (lf 15637749927) (lf 13690896460) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323533) (lf 5682263784414951669772) (lf 130306155323533) (lf 130306155323533)) (lf 2056419)) (node (node (lf 113810124955787) (lf 17046683653) (lf 113810124955787) (lf 113810124955787)) (node (lf 131404458745999) (lf 119853210615892) (lf 131404458745999) (lf 131404458745999)) (node (lf 135804250415303) (lf 104463134605326) (lf 135804250415303) (lf 135804250415303)) (lf 16980353213)) (node (node (lf 5972893719) (lf 112156629106716) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665754) (lf 1022408384944848918) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 107598678058756990325784612) (lf 87971265249306) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3440941)) (node (node (lf 105014032031895) (lf 86867861733406) (lf 105014032031895) (lf 105014032031895)) (node (lf 1026932878649892996) (lf 16845684774) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9224444023323630321834) (lf 990910676283883556) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457381))) (node (node (node (lf 1187973) (lf 927837189810274350) (lf 1187973) (lf 1187973)) (node (lf 12550791339) (lf 138552290541646) (lf 12550791339) (lf 12550791339)) (node (lf 113813078204559) (lf 84671790792716) (lf 113813078204559) (lf 113813078204559)) (lf 2007269)) (node (node (lf 3288604689) (lf 117656804573268) (lf 3288604689) (lf 3288604689)) (node (lf 11879686313) (lf 1022395190134030348) (lf 11879686313) (lf 11879686313)) (node (lf 66526963769417) (lf 7674566191972782178324) (lf 66526963769417) (lf 66526963769417)) (lf 3195139)) (node (node (lf 14564139161) (lf 136347495596060) (lf 14564139161) (lf 14564139161)) (node (lf 68723570745373) (lf 1022420479841370138) (lf 68723570745373) (lf 68723570745373)) (node (lf 131407143297191) (lf 990910675612794906) (lf 131407143297191) (lf 131407143297191)) (lf 3195197)) (node (node (lf 10625756950164884652056) (lf 11543511084) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4899528773) (lf 124809335210040) (lf 4899528773) (lf 4899528773)) (node (lf 15906480301) (lf 103365904662576) (lf 15906480301) (lf 15906480301)) (lf 3375481)))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 11611218085) (lf 927837187193028654) (lf 11611218085) (lf 11611218085)) (node (lf 8560262142083443769540) (lf 15235317828) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958065) (lf 118759872987196) (lf 1958065) (lf 1958065))) (node (node (lf 10403045515) (lf 1089620) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511117) (lf 138553095848026) (lf 103915728511117) (lf 103915728511117)) (node (lf 941365585509941392) (lf 103363488743436) (lf 941365585509941392) (lf 941365585509941392)) (lf 13872496543863466164280)) (node (node (lf 10403094675) (lf 1135033558256893959) (lf 10403094675) (lf 10403094675)) (node (lf 16577405095) (lf 1022407284896333838) (lf 16577405095) (lf 16577405095)) (node (lf 121510733439131) (lf 118757188632596) (lf 121510733439131) (lf 121510733439131)) (lf 3195157)) (node (node (lf 18143888236565) (lf 95668115193886) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819226783) (lf 124809335013408) (lf 12819226783) (lf 12819226783)) (node (lf 16712016101) (lf 7969840204539308245024) (lf 16712016101) (lf 16712016101)) (lf 3342673))) (node (node (node (lf 1220741) (lf 136347495137287) (lf 1220741) (lf 1220741)) (node (lf 3288670247) (lf 125356808634426) (lf 3288670247) (lf 3288670247)) (node (lf 8043708269824413548682) (lf 15235481688) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974947) (lf 118761215164496) (lf 974947) (lf 974947))) (node (node (lf 918828891447050372) (lf 15301640199) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015240155307) (lf 139654889193596) (lf 105015240155307) (lf 105015240155307)) (node (lf 102762974708232082422267924) (lf 7969714093854136991758) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2072827)) (node (node (lf 10256777027746147745798) (lf 1144016568389681180) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1405189058262794264) (lf 1022418280415428628) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 193520556703776) (lf 990896381692985366) (lf 193520556703776) (lf 193520556703776)) (lf 3293473)) (node (node (lf 34636831121423) (lf 10603986974) (lf 34636831121423) (lf 34636831121423)) (node (lf 55530505183301) (lf 15235055652) (lf 55530505183301) (lf 55530505183301)) (node (lf 1941731) (lf 8560262115688654241824) (lf 1941731) (lf 1941731)) (lf 3440987))) (node (node (node (lf 598023) (lf 1035914784774340638) (lf 598023) (lf 598023)) (node (lf 12416589993) (lf 125358016593996) (lf 12416589993) (lf 12416589993)) (node (lf 8117504253868195217548) (lf 6936642381429482881036) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007157)) (node (node (lf 7600770206283894702214) (lf 112156629106695) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781505959783715651726) (lf 139646433230932) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1108004270019068102) (lf 127552879132686) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 14093884496544902529086)) (node (node (lf 3825475609) (lf 113255335444508) (lf 3825475609) (lf 3825475609)) (node (lf 105016045559963) (lf 1022431474689376278) (lf 105016045559963) (lf 105016045559963)) (node (lf 9003074085041039229124) (lf 101165404979226) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211569)) (node (node (lf 855771900802187414) (lf 9150548917749667250206) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 113812943986883) (lf 1022424879364341808) (lf 113812943986883) (lf 113812943986883)) (node (lf 8389501005) (lf 101166210285606) (lf 8389501005) (lf 8389501005)) (lf 3424615))) (node (node (node (lf 1253521) (lf 1026916379263352839) (lf 1253521) (lf 1253521)) (node (lf 6862972516324592599178) (lf 786516) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781587041621250719886) (lf 7969714092754625363980) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8121147479)) (node (node (lf 10805715087) (lf 138547391594580) (lf 10805715087) (lf 10805715087)) (node (lf 3959840787) (lf 1022407284762116108) (lf 3959840787) (lf 3959840787)) (node (lf 103972048137830297584074776) (lf 7231862348601457147924) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3514795)) (node (node (lf 50031738724379) (lf 1035945568885194780) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091067) (lf 1022435873004388378) (lf 16980091067) (lf 16980091067)) (node (lf 9076870067985174806694) (lf 990882088712699936) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162431)) (node (node (lf 88521290481808) (lf 138550008840236) (lf 88521290481808) (lf 88521290481808)) (node (lf 5436416069) (lf 1022424880169648188) (lf 5436416069) (lf 5436416069)) (node (lf 8523735119) (lf 990910677089189936) (lf 8523735119) (lf 8523735119)) (lf 3473785))))) (node (node (node (node (node (lf 155655) (lf 3391869) (lf 155655) (lf 155655)) (node (lf 2617548835) (lf 112161863598126) (lf 2617548835) (lf 2617548835)) (node (lf 7047159881) (lf 138003474776124) (lf 7047159881) (lf 7047159881)) (node (lf 1958095) (lf 104465953177656) (lf 1958095) (lf 1958095))) (node (node (lf 1646761) (lf 927843786880041018) (lf 1646761) (lf 1646761)) (node (lf 33538124849165) (lf 17046683732) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750412365) (lf 90169349013516) (lf 53331750412365) (lf 53331750412365)) (lf 16712130775)) (node (node (lf 14026940557) (lf 1035945571099918422) (lf 14026940557) (lf 14026940557)) (node (lf 16443187349) (lf 1022424876948422668) (lf 16443187349) (lf 16443187349)) (node (lf 136354006220952) (lf 990893083023835156) (lf 136354006220952) (lf 136354006220952)) (lf 3260681)) (node (node (lf 120407194820755) (lf 125351037239324) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576082975) (lf 1044959918455324698) (lf 34638576082975) (lf 34638576082975)) (node (lf 66527500755017) (lf 6789194540624220913696) (lf 66527500755017) (lf 66527500755017)) (lf 3342661))) (node (node (node (lf 1335435) (lf 1089564) (lf 1335435) (lf 1335435)) (node (lf 56628003282983) (lf 1116988373153251374) (lf 56628003282983) (lf 56628003282983)) (node (lf 6107521091) (lf 138003474858054) (lf 6107521091) (lf 6107521091)) (node (lf 1941713) (lf 118760007204926) (lf 1941713) (lf 1941713))) (node (node (lf 7453250302387237781643) (lf 14362402902) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 16912449632) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698602707) (lf 118756651761676) (lf 14698602707) (lf 14698602707)) (lf 16712114409)) (node (node (lf 945840594210685075) (lf 86867055984668) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 16577257623) (lf 1022425976594284558) (lf 16577257623) (lf 16577257623)) (node (lf 1126020867820175514) (lf 7969714098252183502870) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3211543)) (node (node (lf 33537051025421) (lf 102265185058846) (lf 33537051025421) (lf 33537051025421)) (node (lf 4765294659) (lf 1022408385884373028) (lf 4765294659) (lf 4765294659)) (node (lf 9150634525732254580904) (lf 7305793446681575456800) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490133))) (node (node (node (lf 188423) (lf 10603446277) (lf 188423) (lf 188423)) (node (lf 7046766629) (lf 9150503897146556252218) (lf 7046766629) (lf 7046766629)) (node (lf 12249124496039062568972) (lf 127558584336488) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2023669)) (node (node (lf 81605370651179753903570950) (lf 16644087928) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 131403519221903) (lf 113256140800078) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104419557713788998) (lf 7674638246268285353998) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1711436586065756268)) (node (node (lf 14429642899) (lf 14630469660) (lf 14429642899) (lf 14429642899)) (node (lf 16711622809) (lf 124809334915092) (lf 16711622809) (lf 16711622809)) (node (lf 1892579) (lf 118757322850326) (lf 1892579) (lf 1892579)) (lf 3260709)) (node (node (lf 10551816850933027127310) (lf 139648580960286) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 97926681115943860034904068) (lf 1022421580158320678) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 2056431) (lf 7969786163542802956324) (lf 2056431) (lf 2056431)) (lf 3375457))) (node (node (node (lf 598041) (lf 918828887084204039) (lf 598041) (lf 598041)) (node (lf 3959791659) (lf 13825114190) (lf 3959791659) (lf 3959791659)) (node (lf 1695823) (lf 990874390789013516) (lf 1695823) (lf 1695823)) (lf 8389566549)) (node (node (lf 1140973581) (lf 981897977524863054) (lf 1140973581) (lf 1140973581)) (node (lf 1369121227842879528) (lf 9298276023513268551766) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1108003719927611542) (lf 5903651739295679725588) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17114718399)) (node (node (lf 12416393367) (lf 1117005965339246620) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150619963546) (lf 16845553686) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 103364428267546) (lf 1892455) (lf 1892455)) (lf 3277113)) (node (node (lf 53328528793629) (lf 8412499018511429255212) (lf 53328528793629) (lf 53328528793629)) (node (lf 127008023109831) (lf 15235153968) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941709) (lf 107763280150566) (lf 1941709) (lf 1941709)) (lf 3391851)))) (node (node (node (node (lf 286731) (lf 3506557) (lf 286731) (lf 286731)) (node (lf 1017906985415508131) (lf 119858445107246) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 15638012103) (lf 16845881406) (lf 15638012103) (lf 15638012103)) (node (lf 16040911023) (lf 14765457464) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812045835) (lf 13691297868) (lf 1812045835) (lf 1812045835)) (node (lf 97318390292621) (lf 136353804124246) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396576851988690042896) (lf 7969786150348663422988) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2089207)) (node (node (lf 7674638256168252850316) (lf 1035947769988956250) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134153036562580) (lf 124809334849548) (lf 134153036562580) (lf 134153036562580)) (node (lf 1794139) (lf 104463537258516) (lf 1794139) (lf 1794139)) (lf 3244301)) (node (node (lf 120409073868947) (lf 139646433230876) (lf 120409073868947) (lf 120409073868947)) (node (lf 1432213954964602910) (lf 1130500274231050272) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 13282128667113555558440) (lf 96767761055776) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3440973))) (node (node (node (lf 1597603) (lf 113258757996572) (lf 1597603) (lf 1597603)) (node (lf 15503532199) (lf 9298276001523035996206) (lf 15503532199) (lf 15503532199)) (node (lf 14698520779) (lf 1022435876628267088) (lf 14698520779) (lf 14698520779)) (node (lf 1908913) (lf 108864805060676) (lf 1908913) (lf 1908913))) (node (node (lf 81000833945388945089052676) (lf 14630838362) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 138553766936676) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569875) (lf 81373390077966) (lf 14698569875) (lf 14698569875)) (lf 16711884985)) (node (node (lf 10182981046451145187332) (lf 1144001175226662940) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 135252279607446) (lf 15234875406) (lf 135252279607446) (lf 135252279607446)) (node (lf 14832845004) (lf 91269531746326) (lf 14832845004) (lf 14832845004)) (lf 3326231)) (node (node (lf 33537050976269) (lf 8486340030305348829214) (lf 33537050976269) (lf 33537050976269)) (node (lf 14161584323) (lf 1022421580024102948) (lf 14161584323) (lf 14161584323)) (node (lf 909411) (lf 8560181050895361425440) (lf 909411) (lf 909411)) (lf 3473751))) (node (node (node (lf 1237127) (lf 918821194462494750) (lf 1237127) (lf 1237127)) (node (lf 11342766245) (lf 9371927876426256826426) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301381) (lf 7969633027961332547596) (lf 121510062301381) (lf 121510062301381)) (lf 2056439)) (node (node (lf 113810124972175) (lf 16912523388) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015105872015) (lf 117654187327572) (lf 105015105872015) (lf 105015105872015)) (node (lf 12618104419007622332438) (lf 7969840194643703595022) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 14020088513050675347516)) (node (node (lf 1677910037) (lf 16643981340) (lf 1677910037) (lf 1677910037)) (node (lf 33539064487963) (lf 1022401787874983958) (lf 33539064487963) (lf 33539064487963)) (node (lf 57731139018789) (lf 7674566195271317061658) (lf 57731139018789) (lf 57731139018789)) (lf 3227943)) (node (node (lf 105014166282391) (lf 9298086841542593069086) (lf 105014166282391) (lf 105014166282391)) (node (lf 8412634141899923931268) (lf 1022435873809694758) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859755) (lf 103365099356196) (lf 1859755) (lf 1859755)) (lf 3514795))) (node (node (node (lf 1253511) (lf 11678031918) (lf 1253511) (lf 1253511)) (node (lf 12550774955) (lf 125358150811726) (lf 12550774955) (lf 12550774955)) (node (lf 114912858300559) (lf 6936669403027247153164) (lf 114912858300559) (lf 114912858300559)) (lf 2040053)) (node (node (lf 2214731789) (lf 1035941170838618119) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 1117019159478976608) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348809) (lf 990876590349172756) (lf 53332287348809) (lf 53332287348809)) (lf 2089209)) (node (node (lf 14563877013) (lf 119852807913500) (lf 14563877013) (lf 14563877013)) (node (lf 33539064438813) (lf 1022408385213284378) (lf 33539064438813) (lf 33539064438813)) (node (lf 108203214782563297027211302) (lf 108861986488346) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391803)) (node (node (lf 53328528777233) (lf 11543412780) (lf 53328528777233) (lf 53328528777233)) (node (lf 8486466157489772093574) (lf 1022425979412856888) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15906676909) (lf 127554489745446) (lf 15906676909) (lf 15906676909)) (lf 3359091)))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 1138821) (lf 1138821)) (node (lf 11611185315) (lf 138550143057966) (lf 11611185315) (lf 11611185315)) (node (lf 14564335817) (lf 1022435875822960708) (lf 14564335817) (lf 14564335817)) (node (lf 1958121) (lf 990906279847919676) (lf 1958121) (lf 1958121))) (node (node (lf 10403029131) (lf 13825064967) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511141) (lf 125358956118106) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448465) (lf 7231970430594467725324) (lf 14027448465) (lf 14027448465)) (lf 2039929)) (node (node (lf 3422724115) (lf 1035953267547095140) (lf 3422724115) (lf 3422724115)) (node (lf 12819308695) (lf 1022399588314824718) (lf 12819308695) (lf 12819308695)) (node (lf 12765696388194831515674) (lf 990906277163565076) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3244303)) (node (node (lf 981886983952621714) (lf 1135033558256893980) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015911243935) (lf 1022425977802244128) (lf 105015911243935) (lf 105015911243935)) (node (lf 136904835916005) (lf 101165807632416) (lf 136904835916005) (lf 136904835916005)) (lf 3457359))) (node (node (node (lf 303109) (lf 125351036682247) (lf 303109) (lf 303109)) (node (lf 8486285992611741450374) (lf 117660227125306) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893197963) (lf 1044959922079203408) (lf 13893197963) (lf 13893197963)) (node (lf 974965) (lf 118760544075846) (lf 974965) (lf 974965))) (node (node (lf 112711552868493) (lf 1106016) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189316623) (lf 139653412798566) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308436063486623812) (lf 6493974567954688507918) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1040507)) (node (node (lf 47830836387863) (lf 918829986595848220) (lf 47830836387863) (lf 47830836387863)) (node (lf 171531867463720) (lf 1022405086275698708) (lf 171531867463720) (lf 171531867463720)) (node (lf 53332287299617) (lf 7969840199041750106134) (lf 53332287299617) (lf 53332287299617)) (lf 3211553)) (node (node (lf 34636831121435) (lf 10603888670) (lf 34636831121435) (lf 34636831121435)) (node (lf 8338874188302428700867) (lf 1022435873675477028) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 614443) (lf 8560226086891635212320) (lf 614443) (lf 614443)) (lf 3293529))) (node (node (node (lf 139271) (lf 963857190736281630) (lf 139271) (lf 139271)) (node (lf 11879653541) (lf 117661435084876) (lf 11879653541) (lf 11879653541)) (node (lf 121509793800333) (lf 5903624713299868942348) (lf 121509793800333) (lf 121509793800333)) (lf 2056403)) (node (node (lf 113811198697611) (lf 17046741118) (lf 113811198697611) (lf 113811198697611)) (node (lf 7010555477762724118670) (lf 1135026961187029076) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441649815) (lf 107761669537806) (lf 119311441649815) (lf 119311441649815)) (lf 9335178535360133824700)) (node (node (lf 2214797333) (lf 1026932871938015260) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550600218) (lf 1022418280549646358) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 107598678076771388835266596) (lf 91269800181786) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457325)) (node (node (lf 105014032031887) (lf 1035914782559600670) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630279) (lf 1044959919260631078) (lf 1630279) (lf 1630279)) (node (lf 8389501029) (lf 14765293604) (lf 8389501029) (lf 8389501029)) (lf 3506533))) (node (node (node (lf 1253509) (lf 981880382318559239) (lf 1253509) (lf 1253509)) (node (lf 11745452171) (lf 139651802185806) (lf 11745452171) (lf 11745452171)) (node (lf 131405532684431) (lf 6493974566855176880140) (lf 131405532684431) (lf 131405532684431)) (lf 2023543)) (node (node (lf 5436088337) (lf 125353251864660) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 1022398488668962828) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769369) (lf 7969714097152671875092) (lf 66526963769369) (lf 66526963769369)) (lf 3227907)) (node (node (lf 1269787) (lf 139646433132572) (lf 1269787) (lf 1269787)) (node (lf 1423171021246398492) (lf 1022424877887946778) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 135805189808295) (lf 118757591285786) (lf 135805189808295) (lf 135805189808295)) (lf 3244349)) (node (node (lf 10625756950164884619280) (lf 125355869110316) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5436416071) (lf 138003474743352) (lf 5436416071) (lf 5436416071)) (node (lf 8523735143) (lf 104465416306736) (lf 8523735143) (lf 8523735143)) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 15369314469) (lf 9298086850338686091310) (lf 15369314469) (lf 15369314469)) (node (lf 1663051) (lf 1044959921273897028) (lf 1663051) (lf 1663051)) (node (lf 16040730801) (lf 14765490236) (lf 16040730801) (lf 16040730801))) (node (node (lf 11476787339) (lf 1106004) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577741) (lf 139652607492186) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 104463000387596) (lf 1728595) (lf 1728595)) (lf 13872496543863466033208)) (node (node (lf 14161191059) (lf 1144040757645852679) (lf 14161191059) (lf 14161191059)) (node (lf 16577405079) (lf 1022408384407977998) (lf 16577405079) (lf 16577405079)) (node (lf 121510733373595) (lf 14765162516) (lf 121510733373595) (lf 121510733373595)) (lf 3227925)) (node (node (lf 18143888236557) (lf 7600842271570151194654) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325167) (lf 138003474546720) (lf 17114325167) (lf 17114325167)) (node (lf 15638241481) (lf 990895282852429856) (lf 15638241481) (lf 15638241481)) (lf 3375445))) (node (node (node (lf 1351813) (lf 138547391594524) (lf 1351813) (lf 1351813)) (node (lf 3825541159) (lf 126456320278586) (lf 3825541159) (lf 3825541159)) (node (lf 1679437) (lf 16846094424) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 14765654096) (lf 974931) (lf 974931))) (node (node (lf 918828891648401540) (lf 15301927012) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524510351) (lf 8486430127586663841868) (lf 97318524510351) (lf 97318524510351)) (node (lf 12544308434414017740820) (lf 990879888481452046) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2089211)) (node (node (lf 10256777031044682629126) (lf 13690830876) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1515689) (lf 1022420479438716948) (lf 1515689) (lf 1515689)) (node (lf 1859683) (lf 104463671476246) (lf 1859683) (lf 1859683)) (lf 3326241)) (node (node (lf 17044242358287) (lf 125354929586206) (lf 17044242358287) (lf 17044242358287)) (node (lf 55531042054213) (lf 1044959919126413348) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056429) (lf 14765260832) (lf 2056429) (lf 2056429)) (lf 3473755))) (node (node (node (lf 204817) (lf 1116979578067157022) (lf 204817) (lf 204817)) (node (lf 15637815465) (lf 126457528238156) (lf 15637815465) (lf 15637815465)) (node (lf 8707800064226900869260) (lf 7231790286609372577804) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8389599349)) (node (node (lf 7600842263877932630150) (lf 1026932871938015239) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715618958) (lf 1117019159478976596) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 972895731106496662) (lf 5903633724897170210836) (lf 972895731106496662) (lf 972895731106496662)) (lf 1720444884832141374)) (node (node (lf 5972959257) (lf 963883575726948380) (lf 5972959257) (lf 5972959257)) (node (lf 103916399583387) (lf 1022435872735952918) (lf 103916399583387) (lf 103916399583387)) (node (lf 9003074085041039229092) (lf 7010609509406131847194) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244337)) (node (node (lf 855771900802187406) (lf 9371927861033094037534) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 118211393167559) (lf 1022431476434206768) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389500973) (lf 8560118003799113007142) (lf 8389500973) (lf 8389500973)) (lf 3457383))) (node (node (node (lf 1384593) (lf 12482723845) (lf 1384593) (lf 1384593)) (node (lf 1417261) (lf 15301640276) (lf 1417261) (lf 1417261)) (node (lf 1071971074416656526) (lf 990879888347234316) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 8523800679)) (node (node (lf 11879456911) (lf 117656804655190) (lf 11879456911) (lf 11879456911)) (node (lf 12685090981) (lf 1022408384273760268) (lf 12685090981) (lf 12685090981)) (node (lf 136903762043081) (lf 990882087907393556) (lf 136903762043081) (lf 136903762043081)) (lf 3383707)) (node (node (lf 50031738740763) (lf 1117010363385823260) (lf 50031738740763) (lf 50031738740763)) (node (lf 139100906021037) (lf 124809334964250) (lf 139100906021037) (lf 139100906021037)) (node (lf 1908841) (lf 6789149504627947126816) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 10805821592) (lf 139649520484396) (lf 10805821592) (lf 10805821592)) (node (lf 5973286981) (lf 1022425979681292348) (lf 5973286981) (lf 5973286981)) (node (lf 8523735087) (lf 118759067680816) (lf 8523735087) (lf 8523735087)) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p27322 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb141d24f918bee15aa7c7c79b0fd61cea382c7f30e0a01aa39fc79d03e61dfc39f4f619ec201aa7c6c99d0712269a7b1c06b1ec6084a7c5c6650bae1504188830f04220db42a986c91f131f4c3fd880a9f0f059c04442c1858208da392c8010e493db60b88f6c9eeb07cc7ba87288e3b200c38e4f8580d602b47c1cf730e053e0639c81f89eff057475e4f7d85d23ace19d875f8eca1d7a386ceb30e193dee1f684829ef3013c02883308fe31fec3f886449eef1cd438ac8010e291ece0f987b31eeb1fcc39c4ecb8d06131c765856a9ee7200c3864f7181fe11fa7b7c149065d3db608480889ed7013c028832e9ed3042c0444f678d8214c27b2c3b9096d3d8e3a187028e0f01ac38387b49ec31c143f987989ebf0bdc0444f5d809a0b823a2c7f30e891f0608080888dc705d404441998d02129428987c10f9e1dc440e83570b661b8a0cbc199004a065a7adcaaf0bbe27da7acc26706e20d5a7abce530cce16ac363451986ae3d4c28c4f5586620cac090816702953d4e3b987810f853a2674487b89ea3042410147ad8ff61eb27a7c10d01113d363c087728fbf1fb43ef481387ce15e23b6c8130eda1b7635b86dd0c820d4a7a5c7c90a753d2674688049e8f16fc2dd83a11c8d3d1625285109e871aec0bf85149e833b742ea478d8f1a3cfe40487c89d9b150c7664f3d8cfe17dc36d4f3b81fe037279cc5cd0cb214a276fc7cd1dbd11162f080ab08893cde249847c9c9b1b0c72683689e6b1cd4398c8010e613cce39d8f318e0e01aa726c6c30ba609e413d8e4c9e5f1ce43b2c7f30ec91ede3db87698f8a1da23f4c4a509911bfe37f86da8b731fa42dc4f2d8bd210d47824ec7895a00c237cc6f9100d1bfe35c8813102e1bfc37c88050f763b1c2d586cc9e5705dc1b24ed78d72108c2ee8ed69e5309d42ea4f2781b211fa781cf030f593c9613783629e4720543dc4edf8d72145428985b11dbd1b8635b86e09e431b0c13d819106d13c7e1f382009e3b17f43704f1b8c0e3a923e6c6b51026205c37f86f9100a1eec78d46fd8dfa1f3272fc6c31cbd3c6e28a85130b5618e43634f198186336a78bc12103293c5613d81891e270e4c1b543638d860d8a1b2c6c307260d92788cdbf0a6e38fa77cc6c306c9141e2ef8ef90db5140e28180850a0d3c3e361839b0dd13c3636183951c8d3c2e361818d1ca93c2634a814906613c1e34a833089cb052426fc4e50ca6137a782c6070ba93c0e3fd88189e0310dc21980309dff1adc3638ecf1dfb1adc33f85f70db915be2a1856e9df7151c30683e70d2215f277ccecf0d993bde12a824f0abd3bd62a3854b046d1f9637f87e50b713bce2f48dab05560bbc11b4ef18dfa1f02777c6b71dda1b1c73cc8050dfe1ee44098e789ddb10942fe86b70c6e18e436d8e870a213bae40487ba9dd302940c7843900613b9e218842d00613b9636d8e879d0e1eea771c02d03293b8605283b5024a00c23eec7dd10313b7e31f86da9dbb15242a5803086d71b0c1b54edb8d021b6a3c8c7ed0f213b662fa8ea49daf205c37c87bb10261bfc40286c70c72144276ac6b70db93b4e2a286710bd6157a768c69502920cb2767cec110251f763fd87dc8fcf1f9c2dc4ecd87b215ba765c7df0fda1eba764c5b90f7e1fb43f4436387260d8a741ce830dc53b1e35c85110c721b2a762c4a1098d1b6e35b86da9d871ee4760c81510091d6e3f6875a9d7f038c070802500fa052a75ec33b00d61d9c383c7eb0e0d3aee32d812306593ae61d583ea9d6f042410240b980760a7405c41f582ae045409581f51d6b1c74759c8030e6d3ac625385249d5f03bc0f8411f823e196a6dec005000e06026dbc6950295080634982009b3336646c3824d1b213666124824b1b3136c66db8dbd080a36c26dbc407080636da756c03d02da0222755c5470aea1752754c209044536be028826b04da08da6d5c251049e0aaa6d3cda71b5e0fd46d54da787f610046d34ea78812102c22d4ea58d8609bc2ea4ea3801e000414082129d43014412980889d3f092419a4e9d84d617d474dc42f0ba93a66029840f01113a5e150878e9cd71e3c05d85f505551e3e01d80b88e87200c3a1476f82e2080a399c76f10121cca367c6b50eda1dc437f86fd100a1f0428985150c7216ac36741c7870e030c0e347558d8239aa37dc3c10cd202ac2a085570fa61bec3aa878f1cc216dc2234e9580fa1412749c4a109d6131a748c61509053a3e0c3818b00613a3640a876c9d1739cc29c4e89902a1f1a743c6f9102d3a160a481e2888b121c21084449c97392c2954e618bc23982741ce6706ad3a0627585389cff15142ae4e7d8e521fcc38b4e7b8d2a196a73cc6b70bfa109436d863f0a2139de35b838b02f20dbc13383569ceb05fc1ad4e739c9e1f1a738c3c9006139be10e80889cdb1b042538e6b886a148a72bc6c11cad39a636183629cc71adc0bc8e630dfe201436586370c761b7c1aa8e67902e3996404876e9cc71adc3b6881306aa190436f4e6181560a2272fc27506c5397624385389cb71adc3dc87bb0dfe1be440288170d8e16a436d4e5982fe09a4289864306b5395e21a8e55894e14aa3f3c8090fcd394e35c84a30a21394635c817f06ad393e40a88129c9b14a4725c4ad095e00c2100c5470c1e08d42be41ff83fe01f41004e4987620fc2723c68f0dd1) (q (ReplayFast.packedGroup 6 0x203a814c5d909d619a425083c1096e110c3c887a4a04f05e47ef50258cc212942769006819309dc06482dca047203c36350219de2207479e501f9dd6144280ec6671fc9406e0558c80a033392c23e47cf8f9e1fd21e5c5ed079639fa80bc33306193fe62f58ff8a00f0f048035015813a036a809c6f90fed404633085810d39403e2758f4b9ffe3d2a806c38b0ee60d52805c09d01c51d8e381876305d140262c08f558bb23d52803cf8b1d054016110830ca0073b0c36450018bbe1b227f7c1e702f63fba7ffceeb0df220527fec66f061d3fee39286f69ff319c473f4ff7813a3cea7fac09d01b93fce09081929fe310ac23c4fef8a263fb6744853a9fd715447f4c4b71fcf1e9c3eb4fe58bba1b1a7f1cec30d953f7e1348fde9fc33b0c3634fdf86e61b247eecf4906ad3f6e08080e09fb313cc29c41fd821607f27e9c6fd0a713f3e2528f97884614427c8c4250a213e2e25b87a30f793dee33184f30d353db6381876305d53d6607e80889eaf129c2914f55878215427a2c4f10d353bce134835a9d971eb42634ec181fe038223dc5c908f53afe1d583ec9d4713b434d4e838846394a73ac0331f2d39ae35a8f8a8a331aec28c4e59870e3962731c2671fa5392e0268fce98df00747bd45438a863b2a283c6b50a0d207e7bc8f5483331aec0cc48158d6a3d5a404c0511de507d60ce81f490071b047254801807639aa37dc5e10df51fee1b98e628ff31aec73a456d8a8615b23f9c1ab18dd1fbe2a18f908583014416047ed84ba3db23f5c6b71d811f8e35d8f588fc31ae47a247d9809e3afa3e9c2431d450d5e35d83568aa315042a8412b806a04aa2b5c5430ad5085601b8214842700dc10943c580720f121e1c039078502b601980ac815f00cc05740b1806602c209ec047027904ee023813a827f011c09f4139808e04e2062c0450189031e02280c6845701241154229809208a2097c035025d0f1e01c83c6825b00d409643db80960f6a36fc6b70dbd1e8640487a08fa320243e84645902a19123e7c8150fb11ea640a87a88f0b1fac3c247518fd61d423a3c7eb0e8d1c463f587108ec31fac3b047198fd61c623cdc7eb0f3500563f980148f071fcc3c1474f8fe61d3a394c7f30e511c7e3f9871e8f631f3c3d847a78f9e1e9a3c9c7cf0f2516e63f685b88f8b1fec3fc47a38ff61e8a3c3c7fb0fa51dfe3bf87868f3b1dfc3f1478b8efe1e723bec77f0f151dee3e287e08eeb1f143bd47638f8a1d8a3a9c7c50ea51d263e287488deb200c37a474d90061dd2385c8010ef91c26400874c8c8b1fbc322406b8e1601aa381c70900d51c06381806a8def1c0403540158dee005237ac6f500291eee1e085d90cd2111c05482b10422155a3c0c3890bfe1adc0be82691d051dce3b98781103e3b521aac38b02fe0d5432186b706ae16dc32085b31daa205c40487bb0a2d3c7635b8f1c86a71aec1a9435b8d760d6a1aac6bb06a90d6635d83588d8f1ad436346cd8d6a1b3228ac6b90a29144635c85108a271ae428945178d72145a2a9c5410aa515562a085548aaf15042ab4fbb80a63eea236c05308d93ee60268fb89e77013479d4f958a8e3e527d8c4931f6136de0278db68173041405c4ef78a8a3bda75cc0531d713f5e2fe8eda9cab1b0472a4eb18d823ac2754c24f1d513f5604b8e96846f014411b43ed80a60fb21f8c05307e10fae02983ea87d3014c1f443ef80a60fba724c0531c911ba635f86e89c8f1afc7234223807e088a293c6c10a4d149636085248a571b0429545238d82148a294c6c10a5102f601d80bc817700ec05d420f8a96083a1dbc549076d04ce01e813281bf013406f40e3809a038a2bec5470af9052e027814a81c3013407040db809a036a06ec04d01b902fe01d80be8abf15142af45638a8a158a2bdc5470af515e62a38578879f01041e743cd80820f321e9c04107a50f4602083d087ab01041ea43678d860d9a1b4c6c306d115862a285608acb15142b246d78d7a1b5a7dec04d1f7915762f1855c9f3b17a47ce4f398d823ce277ac0511de93f4e1b88e5182fe1b3c7284fd1836614ea7e7c0db013e3f3605085d49f9701ac095871d0e053f261f685490766196a7e3c65b024e3f027e2c5cf04f609e432d8fc3895212ac0184fc18b9e17340538edc9f7f0ed421e8025096115b62fb856c9f7b04042378fb888db11b47ddc3b107d53ee605080dc9f6f013402882da85c7151c11a82e29c6b0e4c78448138d0e181c2a3859910250d1e02984de868b0d1c1a24dd79c8a375c2a78e349ef700a421b8f7a9f6b05cc1024fb3833a06a46394fb18c0e10ac23f4345868a02227d7cd1f035232a27d6cd19195e11a468a4cbf9aa634a40df8cbe9f57007400f81949f53271455381e712a13e9e344834702820cb279fc5d70cca09a41c48fa6900f3cfc4034fa78bfe353635a8d4c9f4b19942eb86c98d6a1b223abc7ed0ead3e8e2128e529f430f6461441818e620602365c6b50d950b8e2cc86851f290ae611282e305713b0625285129a9b1b243b6cec10ed91e5e3f6879698f331bc63c81a31a9931be0ce81a918dd3e7e268865a9f3b00ec01f82ef04d60ab27cdc66f007a00fc1a183109f3308ec5eb4f839f0601aa7cbc06b1f0602c27cac6030af51ee63dc88150f8e14e22aec5450cda16742ae47d58fda1f527c9c6bf0d86) (ReplayFast.packedGroup 6 0x194432c8547057a124c2f3842b0c0e18d47b88fb103ae11e429587331d4e04fc55986f10a6104fe233843f0926151c30385e70c6a0c5415e8f711f6207440ec842b08f243bc026854b0ca203548808ebf0e660fcc60b825d21e2117c14e80ff0742021409f4c17985e2f3c6208b9b16be305c024824101ee05447b0413f8856124c30384790926181c2f386350a8e192c09f84ed09e22b6a7f8c403186d3dc62158ff11ee211fa886c2070455441e2a2854908be10241e84f718ca219542a3842b01fe0b1487980db1d7e025422f42bd892610ac30382bd08f12b666118bcf0ad2310215ec5670926179c2158607057a130c75f845b220e2b6437886ad0c6a3dc47b3cf670ba94426381877b0b253dc62b384c308563afc22f854b020a116c02990ef08fe025416280db03ae200c2984ad98bce124c2158567057a130c75f845f0c0e11fc884910715b244347b88634a21b098420785a70a8a175487bc6bf0de53dc687b86f295b3179c2b384c31d7e117c04a845b07ae0e1435e86ed0daa17542a4854507da021420782050c6a0b1406d81d71ee230f48858aa50b0213b456c510b89d613c45414f7198822e947b88c3718162e1c29b81a1131d442621584930c0e03ec23f5107892610ac303847f0bce124c2158567057a130c75f845f21de181c07d90f50c6a098488150f584ba43d2516c05304c2103c2d386751f910af602985670856179c249860706860af431a857f04c2103c2d3854508fe441c35f86ed0dca175433a8fc9062e027c166867500a60f5c21590ef06661384880849f2212082c33d8565077228b432f869d0ffa1fdc3ef86f90ad616a43634a2d950a19ec331869d0ffa1fdc3ef87a10ad612dc2fd84f31459442604f86bf085643bc1c2864d094e3f0c7e2826d0742270c52089fb1572398c54d51078926181c2f382bd0c6a0d0c2b38261081e169c18b8319070a0f5c2bf8f71085611fc2a29107221217541668a18a20f10ac2bf856704c2103c2d3854508fe0c6418b838507ae3dc488385d52213195c2708a92a20f0ad42b38261081e169c21590ef21fe44161d280cf22070d0474c51019f86138287fc09f0ba20c6402990ef0726036c07d845f0cea3f1475f4f718cfe3bf43ee87ee857b124c21586071ee218bc2b385e70926181c15e90f788561afc372847f058a43cc75f845f012a0e8406d4ebf88123afa879c25d00a610ac87783e307be02240b384e10c9a196487990f721fb0f4422f42bd86861bcc35e831504ba18bc02984930bce10ac8778607062e0d04339808908123a9c22f86d5027e175415e828f05f104fe10285e7092610ac87780530112102422f83df07960fcc21f854b0b9e43e41898133004a044408e878f06d209fc17783a5036204fc6008b7b173230545da8c370342153c4bd413f88ce04fc5b2813d0e5a1cac3a4879b091e018407b8b8b171243ee1038212827f017c24787990e5204fc5af815f16a143e614c82229ec300e47b050f78baa11fc87ac28f21e143ce02985450abe175432d820b08fe027c7e150f1858a03fc17c50ef808200ec22f47338a9219641f6847f03b213820e3c38704d2071c3998356a1db0dd4875c5df0d9943a6361866f06d2173c32d50e78d8639ea872c4a109753d667ac82dca1c7040c05f50e181fa038286fc60d046615f286ec71d0e4d436e04b8194a1b317fc76a50d78cbe1b2a86ac6672001434e275853aa1a3176484c50cf8e221c82866c391219709d41b550c98846111a863c6790dbd43163e5853aa18708d419850c18bba1b3285fc121029542f631f90bb8b6214427fec3431ff942e640e880f0dc21b7c2d486370d8d42be3e18ef11e9a207485750b780fa04ca85ac12906660c3a859c60d0d220f9c2bc50b1871a1b7a857c38b0dc21b7c2d9864106b542b61c685ff0dc142ae33386caa1530d0c18650a784d60aba852c26b05b9428e33a865aa14309ac2ea509f82fe0d6284ec4a30a25426e30983990dd142661e08556a12f088418950959f8a39a2849c4250c0211aa848ce870a29423e78085d4a00b19d4802508d9f8a0da2822c60d2089422e33a8e7e8b6b16d42885089812a00c2843c5df0d8d06660be8198a10b08842af50838f9a1b7a840c27b06cd41fe3bb871f0255191632288049e673ccc0f8507d8106143283dc65f1fc941e62e982aea0ef040c22f4f418322063c1b08f40a0eb02041e7507382e614340408202a0e31bf43ff506f8ebe0baa836c3e5006141ae1ae8196a0d3351c0dc8cd885470a8c2ea5067844217bc2b250658cce3f947618e82a0c716ac363506186fa1b5a82fc6150ba9417625084b6a0b71a0427586df20b339cc29d47fb87161fea82bc66709d61b2c403853aa0ab10141268f619ec2123a829cef1103a1b7a828c6790cbe396a827c6f90d8d41362eb86650d8d3f4637e84c91fa2144a825c09f01c541261378e68a08f02643c75035894640d2822c3e708f1410e333868109d6410681d853aa07f0ebc1e64e5b9cb614442d585b10d8e3b3c36d50358cce3ffc72d8511102e40d281ece670dbd40ee3e487c70df2393c81cc6c70b521b6a81bce4f0a2240d62d886da8f4b0f042ec8669094212dc3d2879f0faa1ea42a884c7206715fc1eb8578a0633bc4289502f9d9e1b223d3c7a7101d40b61d583e8a0573f942438fd39fa6))) (q (q (ReplayFast.packedGroup 6 0x117c4ad91db23e62d3458a8c1f186e2f5c0ab80ef08820ff40248e7512b2089c49b51f58e0a1c0438790f38e3a43ca8f9d1db23e315144a5894f0a8e16044a6495b8a8a151c5c98ba515f62cdc5cc8b95035e11044ad89590b02255a8f7c171040a042408182aea3db009409951eb88ae0f4a8edd1db160a06a459f51db8356476a8f4c5c50a8e152c11b91e7862a42928f2c01d00da02ea8f1cc370a6e31028f0c54503422ddc5b6854f1541477e0248045163d477604a80dea3b706b457b4bc197822fa411e8bd69783092c1208bc0a3b3302c0d58378a3af2e848eacc350a6e30f28e9cb450a6e2d0a8e8c175081a14328e7c165239b073c0fd51cb8a8a151c5418a7f0b022a028e3c19f238d472649f89430782252a8e3c0ef011e06cc056870d03e5471639a87250271470e20891aea38315142a389890b02261a83ec5470a8a106c83e85a6a37f153c5ca47858f0a1caa5adc04b008e2d6a8dec0f51ed946ee36a8c42a373033c23f51b7973a46d661885371871466e328919a9fd717641e08feaa3672e5425a8b9aa363129428951af8a8a15241e851ada35a2e2a3bdc77b0e0546b62b48b96a357113c20883ce9ed719447b55197807a465a8d4c6510a8e152c196832f073a08da8d3c07500ee08128d2c1e7136d468e58781a9168d46862a28549233f104c1e84bed9756153c5f6519d82e201d4102519b828e0cba7d0c18b030e3b72489c6510b8a173432c8547009e0134029891309ce120c47f8fa111d146666148c3d098a2d928cbc11d012e3b728cac07f0409421621285148f6f19d484247078e0e13e227dc33b0f6e13ea48dc6990a9e246a8c9c3ab07a1464621a847e89b7136426d865aa31f1c740954db79b6e196a8c6c1050f1d43d625290f4a3171a4c196518984f239a28c3c56504b639fa6fac5f50561373e64e8dcf050637d28c2c105021a117a83bc10b20ed44e62798679227214ea0e2ccc11a5607146d2461f8c56187c2ea41e3809e01340f14ec78ba609e47638522a307140c6dd5181831a45fe1b5917d8ba609e413d8802a2f704247da51798c0a3c328bbc42b092641128bac5e70c6945ce2798f4aa2e31fd434f516f8d120cb272dc681094a396a8b6cef1103a3f5a8b5d02f0db545a60b2814aa2cf1b1c7618f90a2cb1ee47c851578d16455a8b1c67d09e2458636390130d35457e3088e46a2bb085c8a2515b87ce1a4426e4f818e0a3e028acc68922a53c2e785818d0ba60daa8abc395223545561dc8550a2a71b0c32d51519c9e3cf28a7c42f1ca9453638780aca29706341b251498fa21a6a3ebc69b0f9e15aa3c9c3851cd1111e22387930fad165e2cb86b2a28f1afc347865aa02f206c40c87d50f8a154c34e8211202d4516189830d228705b409945ef844217bc15547d18fa21fda8a0c17303f944fe15982af042e09c4018513d8ca61aca89dc68906860cb289cce730db544de0b78504a10b17bc84250958d86425289ac6670d8d44ce08f9120a26303a40da81f0a25f048c32d512d812a03ec3c780bb1cc6036c2158615220944ae01380fd039a08c406d51298efa1bda893c16909ae052a232c5bb0b92117a22ec4650b82117239fc459089a1752246c0f70e7e1232009c0130789449613c8368a24704ac19a87690e4544860b58132a23f03dc39c879903e612340d884671cc51df63928709027208a40d882b501b5186631186190ba91ac6358841b0b4e159435885e30b4d1cbe33a856489031df4397447b88f6120288ec04b008e350a88dc60b0dd1446604380830a09004609c80110451445e0b88204a22b090473a5113881e0fba888c0810409443e2dd85c908c144162fa90a0a207046c09950ff82063ed287ec3fb0e0943de349860f046a15ea3a4c5c10ba60aaa389c5f30ce61b5a22ac44b08aa1752034c47101bd019e23883ee80c7019c031806904261d24391871321e704ac00680ac825b019c031800f002204b2867c11d026504b605690cf025943be22783cca1bb025c05d4ea78256437409d4e63812a03ec06e46dd9c9e3a3436e4aeb8ca20cba528ce6706a528b621a852a94030964111455b8d120caa1a2c55b07a904fe30384930bce0d1431a86ad1d4e04fa4fcc0cf01a20e9209fc607092610ac2f38479068a18d435690f706320c5c09f8a2d13c3129c270413f8c0e124c21585e708f20d1431a86ad21ee0c6409f8a2c857b1e843fb413f8c0e124c2f3842b08f211fc09f85d5013e0c5c02990ef220209b430384930bce10ac23c847f068a18d43568261081e04fc2ea90f70b4e43f416682630afe0af48779105070a0ccc37683a113c22ad451f8a0106e227e2500c65f21e61b2a4f0caeb14a22bcc5008e6313c143f6166842b21fd43de3038493085611fc2f38479068a18d4207826121de0f942ca90fd01f6440a87ac67d09e2131a879c80b100a1f14746869d1ecf19041a943458c0e124c215847f027e179c31783450baa43d422f8607092610ac23f80ff08f2179c18c911121e63afa1a2c3451d4f1af487b43458c0e124c215847f0bce04fc12e82c501fe11e402990ef0de20d14753910f1ecd444618c83151f29443e040840905f20a3c22f4f7181d603a46c44f618122031a65bc0f701da32da60bc72902711cce349857c827f10ac24986070a8e151409f86ad04c2169c2078478827f) (ReplayFast.packedGroup 6 0x2dd40cf8b04811746ec2e785f3011625641588257055d25662f991bb011601fc32586d70752171486e845312b2095c31a49598b9e0bd4155408b825e022c037801f0c9646ec56f408b8c9646ec097808b00fa2ffa045c5f3237604bc56c834f0b9e30040448b71029a17cc8dd812f15b215242a2864b069e0f441d480b10b9e300413f830f023a05bc76e808b013a25644c58af518162ff45828c03164a101c126803901de1a640228ebc95eb06b458a8b07161a2bd4203824d16f1262e5f581ad160525664ac8b951816300c34c8633044e262a600c03f00760ac21a7c12f0c9646ec042834f17ff433c1874b958d8a0de43bc871123e22c5407780ac92b32fec5f989590c6614dc5f84b7980721a6402280e91d792dc6325829895b3173c32582af232e0c3a1a7c3f3075202c409785f30c9646ec36b827f069e256c576815d16f22b645ca81a1170e2dc45bb824d01ea00e43bf8bff169d2e560ae83f300f601cc6058bdb17fa093407a8039172a3b7408d8b5917ff011c7b64b95810a47b219ccf310d320ce25bcd1bb01620d3c097864b15de2dd40cf829916092bbe32581ad03422be414cc29906192bb65f581a116e50d3e043834f0aab46ec1d480b1025e09fc36291f1170e302c2a2854b0c960c341bc90f90ef22c54388853f81de023c056434f8b9e46ec1f983a90be609fc15582110d8a1bb41a784b3a3e2302a1a7c5cf06d214fc2a285470c9647c41a78b86878747c45fd43a9816204bc2f9864b23761b5c2e785450a8e09fc362857f0c5a1bb431782af05562b64108825b061e169c03983f30836103c8cb83a917d62fcc5f88b730a6e06844a443a98b9e0da429f85450a8e192c57783a9069e2dc4124882915d90ea61138948869f0de44a7894b127625344a987770cf6198435d834d069e3bf43c1881b1032405c3ea87c50fe217642aa869b09660ea41e14aef95de012c27bc4f704922f6c0d08b7095df2ffc0d08b7889ef057457681a117b613dc5fe4aed82ba2dc45bb84f7807246f2058c64b237602c427b8ae5025e0c3a572c16f0a192b7e099830e89ef192c8dd812f09ee0c3a41cc085222113de0588503081a1dfc328865909cd02c609785f30c9646ec36b86510cb215142a3854b0a9209fc27b8ad907a20204042808707e6104420a840910720b041e9843f08ae08145c88b9b174a2e2c5cb80b10d3215a43bf8adf15de138c2758ae49073192c8dd812f0ca220e41874ad98b9e15142a491eb055d20e6196877f82c6440a3a5c10902d608121d1c3a30dd113de27b812f2376151c2a5862f05ea18cc17b82ef046e1d2c102816515d51d2e2a58547046e15145c88b9b172a2e945cc8db11716058401c824d0d32012438490f915f603cc75e43398ece0ce2384c64b061913de09785f30c9646ec36b85c50b9e15142a3827f055e0aac27b821d0b262e445cd8b95171a058401c83ff04921c2431a8b990b4e03e42078f6d00962e5a384c5450c5a114c5d28699239629841e08aac8b2705ac081820489ef46ec097864b061d089e6008537180504be09785470a8a09842d3841b0be646ec2e7862f05560c0c31691ef23ae2e844a48b4b03563022097c5f30b9e46ec32586d70b8a15142a3854b044e04bc4048dab21f247a431a8101012a0f1e22980ba825f17cc2e791bb0c961b5c8f788391726089c2e28b8b025e18cc229810705562e3486e80bb06062dac04a8b3716360b6c0d282b7126904be2f985cf2376192c36b91ef10722e941208049044e00ec2e2827f0c6a2e6412e829905ee10145c48bc5040e2e542a782150e821d2c3a187470e121e743bf87210456164c2b48b9700a604bc86e9197087e2cdc1e391d1236504be0298b95006e2e4c2a28b6b025e02242068b9b154213dc279870109160f1a097c14d02da05d459b91b3034a04ba41cc2270be6192c8dd85cf0dae17142a3854b04fe20e456c86350532202457691f0978b15142a491ea9763091c1208ba6967f00e401b8bb0966b10142008c1495db15142a48b3502da47ac8678aed03da07bc5e281a116da2dec59f8b6e978b2eb46008bc5167f00dc12384050092081c7b14aed8a8a151c8f08bad178a2ff459f854f23a22bb42b48bfe967f2eb46008bc5180600dc12380f7080a0124103815f1ec52cd6325831295b3173c3198453020e0aac86e830323e2256e4ad81ab03422cd24adcb3f033a2dd241cc2270be6173c8dd864b0dae09fc3628c0b107218cc2298107055643741818b87169a069408a815720fe476241cd1bb1816089c2f985cf0b8a151c2a5827f0d8a18d414c8809177e2f5c11d8207107206ac0d08b4d170e24de0b690ce9073084c3a2877706f1089e2f991bb0b9e47bc13f82b1055e0964181863305de089c2a585f32376173c15882590a8e47bc15782ef046e18cc18185cd0a8a152413f8995087e441c1e883f3082602c48ed895b126e25648e98157132620e429b84f316162f3441e91149073151c56c8bcf161a20e488a40b197262e9457d8b3717322e2c5cd8033035e03cc05880490482056c7c149958a8a15241e9495ba3b624dc4ac91d3006a055c09787210e3a256c4c9c0ef01ee2c2a4adc5450a8e256c4c9883713221624798495b92b6265441e85851e61256e2c0858d10721c024acd1c1131524de8f18948844f152c2a382370b9a)) (q (ReplayFast.packedGroup 6 0x4abe1298236a55b184c78652ab820e48aa954c3d91c6d4a9e3bf8310a033172c2e785d320314a960b4814aa1871a4c86152a38946145a950c04f009a078215ec2bd0d354a7e1da84b09e770b6479d82e0a53b00a406e4ef79dee08da94dce690b96391a90cc02d243139c610d8e70a53343342538191095a207c1188030a52f179c303842b1f6211e4883919308bd3c9e30a8f26a52b09d41cb836aa03f10ac2f38fb1220e11827cacedb094a407c40b4adf812e02f2500cadf023a0c4c500830e95bf4514111808304b22b7a15cc6030c6a0ae47ca52938c8e0c32948c16702954a3e11a869321ee0cac2bf83330d394a3608d814aa51710bc2f38f40841f09cc118820ea513175c3328552a50f10bc29352858a4a149c257843b00614a0e25684390a454a062178ed8a4ff085c107527d82f63b7a93dc60708fd49e693a9124a4ef09ac2f485d48a3305fc37086df0b6616c431f851887d3103c1f44f1b8bd210d478d5275804e00ac0ca4b07804e09b4583502fa05e3b528e0c151238113ee0b084faa11b1b0c8464f418d863d02115c24104553b1e13d8ec695b316f456c512382b2448a7e2c6c31f893f260298fc89cb31aec72c4df58cea37d292ec07d219d495e2039256a0bb199c82e413b823204ea909c119242548360a8920c8d63098435850078cd2401a0fac03503e904f60aa813c9ed3013c7b4409181da0242851c5452145471e0a891c6966b03fc59a50118cf64042284c4130a1148be207925ca3c30df491750fb82c6478211dc23b21f514fe0cf853e8ab70d0c2ad50df8d26437a87cc25721f13dc60768f70996f03e465b456d8cfe15b23f7c67f0fdd0b0612882c0a4bf03ec92f5107812a441a8c9c4092325477607d91dca4e70e848af511b8d16446a833c67520cd40b6204902c88db102c2364eb988123ae2754c03f1d5149c630a80d905c133360dc8ccca4df0e547344df58442419c22b8df4a4db0bbc85343cb8b3e0f2a935c17d0a2949a62968712a4cf48042bc52659d0e3b52931c41b0a191b8e12e86e2860f05b41835219879a48641e85261820e02fa183c307239504f626281190279497e04a8e630c2a036a845d08b04453f36336855e96b303fc06f8b591f9949762b983eaa4b7181c31a85c108fd496630a847c868b10541a25257849a058438252558bd218d2929c133004a006410e878ea4a30414915412d8b96174c2414063825a018a927c10b04091c3638681f8a49b041c22990dca49706d457c52498ec21cea923c68709cd49160858fb4a487040406f5241814a028c2ea523f8c0e10ac2f385d4a47b200c91dc18f00613da60b28f68a473179c2158fb1246f0afc91ac0ff1c95110e2108442a46713cc34f863f096d48c620583ea8e4b05ac0fd42df8e2a1c94063800d02710b5e16f85cb05ad48be7348673245b170c36b5225a44a116a915c0970f1d48a613880a6a44f336471e84691c6d48962fa878f08b9488e3018578a443180c31a454387b216042a147b59e621ed427e521f879a48041d68478a43b049432d521b811a486a8cac0832329486e07380aea43317b42af52178526175290ac455017544c62068088812302448985213806603dc0a881b3008e0aca908c40b08e20fa21e3c107078d483e35486a5225d48360ce81b303e50ace798872b02710aa615485c30565482e0d191faa41310541e85207881e0fb28c7c45701751e268c787889d6b04ac75a81f0a40b040c3c752038c8e0c7c1875201875610241e651ff882614128fec0f3088202ba8fdc08f015d3dd634690ee827705440d98f750275080e07e8202a3f31da439651f7839242fa8f9d12f02953cbe0f88f2f067547c6192865aa3df1cdc0fc51e9812a03ec05d511183a644428f0c11b03b2052a8ecc3190cb5200604b8800a3a304745bb50fd809643f200cc019003e022200bc017003a02228ddd1bb0265472e08f8132860b0c1432d50f39ee643ca8e2c07d010214328e0c04703663cca8ddc66f023d46ce13085a6a2cb18342bd40998132026c2ea513188d2031a88ac1d7202944460b490bea20f03ec3c751038076040c044446f88de11cc2ea50ef8c221ba2389c3810e253e661d783d29f0711d423b85d4857f0afc16385d49ec700bc1f282369d2b08fc19a4c55881e15cc7dd4bff8e062ff63b48334845701241fd85690e061d4c1154bb182a204640d98f7502712e5636a86f296f30fbc1f880810052037a5bbc16f02652dd60408e9496e308dc01380da96b3027c15f80de966b0b0c11b802701bd2c9620890ee95f3024406247f38fe631540d08c5c92b325640d681a115f12c1e15582b1020a02ea3bcc4c516d11d366d582c106591b1627b81a1044d155604e8edc89ef2df429b8b7a8967302c0d08b868787128c8b243a981d22ca2045c6f101150de63bf8b50869f053c089813885332cd460f83fd186d04be5d88f99177d02c60af81571689022e8dd827f0d8a04bc05883a9069e022c2aa829909ee0f0c0ae84b323e22fa45c3824901ea0de43bc874d0ec21cdc172913103e20ad459981b115df03ec04a80da95db47140f844f7a37615242a283d104fe256c576877f15de06846058bfd09ee2d62577cb8716ee2d3c27bc401008e13da14cc5552376192c09782988aab022c058812f0be646ec2e782b1055e095c2aa8aef12b3) (ReplayFast.packedGroup 6 0x12f69d4938a857b4eac9c58a9515420af41be8a3a857b4e2c36a938b0a8a19c49d88aa90cf217944a486970e264de44fa8a8b0a061284276903d2642296c05584bd194a0af456f90e3061235d46dc81f51a354c862a2938b0ce24ec4554871326f22a2c27684a10bca198c80f8a6d1fae20643d187c5264140f61c5903d1ced4ec6376938aa75f129c873539b8bfe22dc4598ed5070a0e349cd53ada482064a9d5d38b27522a5455093a10cf24eac40c86daa7574e2c33885450bb31f143d1938b0cc64de454584a109da17629d4c6ed15514e9e74385128a231fc43de8510a74b3c9c2e982dca74706d479953a18bfe17dc508932515453f9e1e08f551fce41723f2c60108421f923f1c3710fc643529cfc39514754c0e21293029d973b2c40c539d8b960aba9cdd181137939fe2f18e7ea73317a4156539784620caa9cac3c9076d4e4e1188f3aa7230934891538f8bd20aba2b7c5f70add418e77586f920c64a8a86cc38921b14e2e9c586970de54e369599189046d4e2e8bc866321320e141d0839f14762a9c4a489bd14220dcc0bc826927133f74365538786e61b2a9c2c42f1ead40ce33e84ed09421eb43e284c720663a8a59ac25116694e0e07e80dca653192c2a28ea9061942d699488188bb312ec85a8d58861717641854c018ba610e421d8c0100614e069bc85cd1ead25564aa83c1130d1f8e7a487e2a56b4cd495a537f882211e29bec6050dd14c669bc854b0b9e4c641b4537b8a6a39b29bcc6c1094e1a549ba5377807e00f418953758ce6196a9b9c673228d4dc634686e8a1331814723430b86660f0433187870f4642647aa82110d320c2c09484c0a51b058c946536f8a5e1c4a3a4c6030e914b4e2f286d68f771e443ea85410bb24b4c3dd4ee59dca3a0a9b6c5952165499e13885d49d0b0e7474247498b2a499c73f42d781b20b5a223c5d90782179435e860905de4284135841f0e920abc10880a9088e4262857c17f215e144a9b5cef11d054da60c69294a6cf14b436b45b58fe23bac2da53658c0e124c31a5053a0a61faa98dc0d91f614b2e249931b25954d8e1278236943b17fc50e4ea1931a41344c34e9d8d82182474e47cf83c203649af43cb8b0240443e7856c8193182411883410d2a3de41e590a31d423f0c17980c8a6c307840ee809d01bd28762fe8a1c9e53182479452778c1249da9afc4e109be12a41f5535d84a20be2931c14324c54d6e0c8818f1db94d6692092f08c271afc3098e9ca5af124c96b535788aa0aba80fc493203d4d562ca8634a6a71a34787535181863362965c5e709264b2a9a7c4930856117a9a6c3a11c8d4d2e1bf9048a6933fb47d1534786fa4a6a9a2c30d060e0c4a9a1d097060e4012635c1af18d54d0639f82ae9beb09bc6fa533fa38a3ed299ecfed21394cee3058578a14317cc04590a0a673121423d53378d1a0e8a3dcc4870f723a0a99ac041007e159295ad2b507994cce34684dc9d133a2474153318742446a1d1c6130745401e2519006a65f0ccc6ac52d589424b52996cf3b04623ba2995c2750c120bbc7db8f9d0d820e4486682d90322063c1188edd1dd249da994c7a3096d4c9e0a384ab024d4c962ca90f6a64713b4990cea3260f4c1c25b4f6f8d2a3dba98fc21705593c4e32883931e2606247bc81851db94b5e21586070bce11e47d8919325ae117a98ec6951f894c6e883847ca633192c2a28a00a5af02d405b80daa193201479192bb0946202c3d1880d0f224b5c86453178b9a196a98ac60d0af126160bf817913094c4e34389e0841f009c10782310416172421a8f3aa6231dfc89d530f8d1219bc986c3430d654c2e2f6845ea27b193489e5309834631fa983c57f077239fa982c6850af14c0e30085b8a5bf3a3479184a302fa4b7a980c19d097515f602880530af91d462e982ac845308a43a8872aa5ff021c11b52fd84120cba97dc209046d4be61ca92c0a5ef3ddc0f944bf806a00e425f47998f321e0c1e2529b872a4a6a97ac70f0a7d49be137926ea5e710d429352f1a43a064a977c4351e4d42a633790a8a5db0e7486152eb825212ea974c39d1da10f2e33a83caa5cf12d46dc52e582fa4b6c7a9cf5306ad4b8e253865a9d47198c75152e19dd6399496fc5170b6e0d5a6acc6631ab14b7630a84350ba911761e8845c857b1cbc1dc82bca5b705f495d4e3b9c76110465242bd8cc6157c188857f02520af2751c67d1d451e8607b813a897b198c19982ff0d3e1cbc3fb83b90f4212da15ec2bd09794b6618c830693bf05f44ef52d7834612fa2bdc60b0d1615ea96ac4ed09754b4e13185b8a5a3128c2128516a4ff09b493f52cf8c260e7c72343cd8e5e0f342af52cd805200b40c943cd882a0f32965c42b08c1425e33a90969d37179c74d52c9810601f417c52c79a16326c0d48d9ea58b097417c4d35835e367a666cd97199a34d2961c26f06f60da2960c37b20910d9e13a8366a57f45f41b44e718cea39c295ec77f03c1432e1ca836b0b963c321ccc39921954aee25192ba9ab71a1c2704c939ab636540cf8c92a577108c28b52b9813202ea95bc105017d48b62dd85c908b50eb61d683d29a7348b41b44cd199a2367c0dc8d389ce317b473f8e710abd4ad610d8030a5670e4472f4ee380523b8a958c3971cbd36360bd8d529ab319f4276869e9a0b3634682819d1ab1)))) (q (q (q (ReplayFast.packedGroup 6 0x4c1e4fb8a971d3a2972970c67515554a5e33a92cf142549969458534a05317f436d47eba4ca1faa557c425252d1dee3398675155d10862438421205116463bd8590a083199c279867920813fce04e8ff2a5bb11e496dc40d07d94b5604e8192a5971a1c3594fe18bba18fc31b8fe11f2d420e76b90b90dbe3bc431f8f96a0471f3476f90830dc23bc431b85a920454ad60bd8d54a52f17f47ca5267886a3f7291ac53907ae4ce2850c4871d013c2634486b29d0b0e8484c44e58cf21b6a1efc27321410b760a486950c2a03641ce8e8503c248d47848231045a499c88084e501460f7c16e87ed0659499e0b98089081a105c23d4f09873a3c2291ac0d90c2a042c08493a49d23009c015819a8e9f036421a8e8f07c63a42394c6350bca1bca008c7290e9e0042046c08d0189483614e9250a2ef196c90e851d03353dde07f92350c0e0382371c4130082013407f86e295f306e4074920d1eee2be28aac42b0926116a894c0bd15be09ec1b4505f84ea417a868d23f14ed42d68f6918ca1634a247c4904ca10b05f4842435587160d52794c6c31e510e6e1cd9180a147199c9c34d35835234d2850c6c125b93a6e3608e9a9aeb178c6ba50958cd243422b7c67f0add423e2f3934e9e27173c7894f558cd23d52827c04922512bd60ae8af49f5f3ebc6df47598d164cea15dc759057540868838ebf269d405e24984788fc33bac3f044cb8096011c26544478f461f142234f579eae4132809c5eb26691e363c6853888870f04221500d901a1e44221500980fa12723e8c58105f61f447bd4f578b023d5a7eec0d91d21110e24384429f33179430486bd01161c4c177826b07024d027abd0131ef53ac62f5867109e6198c3d187c5260e3dea753c1131d4d26be13483528d231a444d74e7787560f3a733c2ef0c69398629a92f29aeb180c9aa4d5f8c6a116c2bf9154960f181c8474aa3842e2c1a3c2c6bd0f09287e2fe91388a3325440be8a9c86ab0d547338518943b16c428b49af87ce139a4cfc5ff133d26a613582da934b0a2c14d85d4933f17f450f48b7933e42cc4d248b5935242cc4d745ed8bda3b9c45a80308e4f1e8c39348b58792116a223c663088d22ce1b9938702f23f72393c1ab0e4d1fc629a85228fcb09bc17c47db8cea4ad23dfc37312911eee21590b48f0b185485042218442419c22b82a88f033b3c82647498c0640ca393c66325a91bee12e8eac8c8b1504322904c8deb0f8c1db45ef883e1bea2dac02b032515b62f286710e9115967678fd68a9b129c295854d1d61157e3b9835a8a9b10bc29a4429a09e1fda1e6c2690fc90f1613585ee874f10bc2968f5685f7198c80442bda0421faa064c2bd129203242518a3b05f60e141c88393273e28444de8aa90bfe05ec33c93a71da90bee17d8a8b019228ec15e938b06fa397c77c8a1102ee4d1c55485ff06a31fac7438eda85f7032451d938b116e22cc34a867306fa42520ccd241033504a635c86db103216d440b40c98d2e032428182bd12922a2c0be84ed0cfa04a41c2819920a62aa20ccc94902fa0d2c28783a1032e35da094c0c9151619f427682bd129205f445a88b10d2e140c25186b92716198c1d3854127622aa43f587bf0f7a1f0c3d187ad0f8a1fc47a684bb096e1fa417e82fb02520eec09a83c506da0e040cc878106aa27d41a88a11069e176c861872715461bd42fb84290b710f16339932f061d0e9e4a4817d151619cc251850f154217ac1e68aa90fd61efc3de87c30eae1e8c3d68f4d097612dc3f484c707720fd41d3856520ce08444fa836f04ce39dc730834f0f0a0f121e6c545129219cc1a586bd0d1e4dcc3dd89f506de0f346ba86d51ac50f3690e84b10052066a1e5c493252d032606482bd07960e149d88aa90cf225240be938b0ce6128c33190af137a0e7450885ff1daa205c77592e125a24b6c28b836d14da296c2d59177202e160455143cb857a0324251938b27621794554894902fa22dc459854d0d2a19cc28786bd215e26f40a48ed11e120ccc1a0822507962a8c2a38603218608cc9ba91cb142212ac7e1838924820f3436a8d68879b19cc35e92d30a5e0c4c77392671d5103269c582bd275219e434a84a312922a840be87bb13ea0dbc064838525c2205c9d08ed4819319e44a486950f7627d41b786bd214612a42f5817d116619cc28793a1201a26f47688f09044a287417f855f079a15fc2ca80c9154628442b6838925c21f6a50ec6bd0d2a151418389490f7627d41b790a30bd622dc459867325a60c4c297821b01923f0c77b8a110c060e249208d5e8f77151435e838126851ade754832e897b1a4c98a444789424c8a15ec2bd097a2a5422386790d6e4e2c51d85e51f324d2c0458f1b06fe4cac1c98a6d142228744de90b110364b2c52d84210f754b2e934938aa16b181c24992cb2326116a7ccc6792716198c339837d26324b4c9598a8b0a5a284425084ed14b64e6c1e090b48df705dc29545d98be24d9a223d38b0df6022c33c86630ce61c4c1c0852d0bb2296c40c844721b2284237dc54d27161a5c37d86d527022a2c28184ed264229b480f875514b63e641e08e32a64313b425085fd1fae150c40c8aa3207b180c34990328df727d44a4836f271627d44a4854d0ce64b4c2968a5b078202ac37d8211061a0c4c1a08133005a00941e980bd192d) (ReplayFast.packedGroup 6 0x284e826880d0bae1ad42a0857f0b02275c3fcd0b3139622f487b89a08edb413440587ad0bae458c87a857f0b020f5c3ac89d6879b26b40098357209a20147468f231f22232c51a817f1e86144c2db84250c8612943fc8a79070a3dd453343578cba26b41ab8fe50eda299c40283571fd626b400985d70a82409c50583cd14a90d5e53d9037070a3fac4d688cb0026193432586051d36098c217852b02ee41344028e8d14260d5a81bc8cb100f191c9be476d8eda232c32390368edb29ec46586750ce6193432390ef100e20543b64fe59fca295281bc39f21dd40a60bf909f0c86144a813d2cf11953fae7c88a349e933d247d24e598362130c278850319b239643ec900b1a8e06cc6bb47d78cfa0f642fc87d69f23232c323839526f93e3e1b0917c9e8b19f47a245fb881e0faa2b5c5fb0ad51aee2f4926c879b1aec1e64f678b7611e27adc1e71d4641c48694f5781923d5633d8f569e1f3d543ea87fd09e63dec31f8fea9dff082c13e4a6f94de3d52761c37312a5394e1c39026940f03fc161935c93cf279c53286a18d42182c9a689b28d43004c75a85d71ca6197488d838514624b3c5039027127d17be27987e710161e8c0c0880f0dfa1f1440687d50bae3dec2a892890d4218fc1df82450976024c00391228b730e1440681c70026150432e864d259e28c450382690c0216e42f7835a9d6b19cc5314e879cb2471483980e1198139666dd90e119b1394e4f3915714c92ff653a8a9117fa2ad2413c88110de07a44134bfda1661a44931915a955b0db47d24aab89da1e9e1e0901d0f4e41723ebc5810fad29be7c4901c94bb19cc54e4a498c0e11e2396c13917fa1cb2523c42f1d1e395251ecf8f091d28ae791903694533e8c7439028944f13cc06447818f023cf250dc3e308f1284e1b98942940b17fc89c49e78db2232e33788ca935b19cc54249a3a1ee28a245ac8b5135922de45b89a2927319cc4e241c78cde071c465c6730de521f6340897e8fcf175c89a47e389d643923bdc3890dc11dde13287e68eeb0e2c1ab475587ce1a4482290df028e3c022d9c6e10dbe16cc7b341c78c0a19bc0e3934d1385071e3378aa50eea1d54465894f06e605e40f381c70eed1d563bd866f1536232c3ba86750cde19cc326864b0c92191c5418a7321de1d5421a8385100e14ac0bb87e313f649dc43e48cb8ef6181433786730c9a191c4f38a9b1196231c502893914e5281632389e70cde18143bd8a9b1e1e270c55288c7119619cc5029371129e07fc2a681e724ca36fa502c6470c0a279c3bd866f15363c3c5418aa50026140c54784eb140a10845304a0588ce270c552864b0bce10bc74d8f29129e07fc8258a1503ce030c65e49e78cde290249cd0ef0eaa10d4932852a8ef71dec33787750026175c32e858f150522f613493028ef71dec939866f138619bc3ba8013117a4b3c0bf904d100a3c8c84e8e8d1e46396451348bd8cde2a0c0d887750cea19bc32586490c8e4df41ca8a4920ca291c91f8815059a3ec2459d0031f4521f629a8815a5ae0f2a403ca2d0ed6075c7d8479d84de0dec1b14799894213ac25b47838d0240d23bdc66f14e51dde9678a148eeb19bc3398ab88edb19cc326876b8a6a1d522c7c4a322cd161e08a81571d69109e306823308fe11e406a906c802719bc33a8aad0cea29fc2c384270cf21dec81a80130cea197432586030b1e4074843876b1456286c4f3928112711dae3bd84270b1e1974843901d0cea19e481a864b260d163e32e84270cf20324279880b0f8a1a7c7bd87a30302203c37e85870cea163c43e824d09e614e420280928b1f109c33c80c910161f147bd857f21ee004a2c3c4270bfe0324279877b0cf2004c2b3865d20821b6c81d88190a721f147bd869f049a10140ae858f066a1e743b54427884e19d451e86750ef64c64009911b0b0e0e1432e89bf259e284c13488b312951cf6217852a8e37201c365458988be14d22c3c01326624c62213d31922ae004a1adc4f3101620143d187c51d1a0d6c321864105fa12ec7bd93910d3d0e6e95d8ec32039004e00980c883d317fc134838906e61db48514013802619d45588a050cea1dec55585fb0cf60e6c51e83891daa205c37c81e8873719d43bd8a05155619ec81a839b070a0e344df88bf1176460454b439b8cf61dec81a865d0cea19cc3258eff12962a5c7ad8f1b258629bc0c68a1f03ce26fa0c0c03500721302009c0c90ef619d40098aab030207a6851894a830319ec33a88b9117a13cc32e880b101e1f1437e8f7b0d3e16242c380938a7614e40ae80f717fd004e00984f30ef619d4339864b147a18147a5853b152e1f2437c901d226a29749408f5a802719d40098a3d0cea22fc45d8a97073626fc0f3894a8027128c279877b0cba41947ff87c91fb203dc0498fef03d2060483284a32156421c40a83770f7a1ddc3d1871f0f0612ec25b812b07fa004a0c0c4a3101620143d18f23096e3e4472983fd091e109c3cc40938946060440588050f463c8c25d909d02ae06740494181894642ac84388150f7a1e8c25d81ab02ae07c41bb87750e79024e251880b100a1e8c79184bb213a394c08a812b0126060438d52978bce3ca2502c675252e284a49cca05214624e294bd29725c24c5498cc67515614c5632e877b0cf619d432590351e7a205c37c901d210e)) (q (ReplayFast.packedGroup 6 0x20147918a8707364b448688a648faf1f5c3ff88070cce2a0a403cab90fff198c32f8a848ff31b643eb86f28fbb105c28647c1882e1f022b7cf3d0fba15ba3edc0c915491f5e1c987d1829244ea3e7d295090208da3e5c02f04660faa283c50702920e4c00d90c3266e01ec76886950f961f3c35786f28f970e4c8ce8ed08a0f006c1be92b280370e4c00d8e351da2094c11b911b0f96004c9bb92c106fa0db4432886f118e235c46785ff0cf2141a3e5c393029238d476880750036094c11b91170b3242cc9b047a9882a487a3d2c6790cc6289c51591708f37289c34f47918b46169404447899c7e336c2348e388aa310d42a8477780de01cc377850c8ee701cc03785048edb181c029804d08563cda3b5c5fd09c91a2e305868b0af91d6e206841708f11d6679385431fb91c7e9418e8f25091a862cc93048ceb177c3bb46738782325a337c67b0fa119ae33591588cbb013c02984e68c933b7436080130cb612b48ae80308c8f227444f80888c8b02ec05f85e9013117be02991308b7309ec1b5458f84923df2263c5ff098d16368a888048b170cac0ea832e8ad7036c80a90808acf06d466a45518c22120a2a1c40b07d90f3634183cc8a831b0498b852a812712b425785c1012513b621b80d50905132e2a385450b4d131e6a684c70c762942263ced50c6e353225fc51b0a5d123e12d8222890309e41b54443813202e21edce4f1e46129450e8eda879b17e476643bb88720eda1abc37b2586425c49b900485f7025c01842b98d824b8a131c6430c7e0e243b98ef2838f289c57884eb15d106060ee809d03c1045e009803f007a0c42061c0132689024e21d842f0fb5004e32e8013038e098c1ab867d094213b404986b90186175c8268645101a202c40287d50f461eb43e28f23057212dc25d869f0d363e8c1dd811702b216040c084c70fd20f6c240813883033e8c25084c7213a0f6c0bd87888187024c0e3835704c613b4250867d030219cc32e80c9138a030c34d87f70fea1ffc77587a91fa1030e1ab8093038e232c064801304c6409475a86470ce6060432e8605018629d424985e70c9619242bf92390c69030e27684a10cfa3e8c24787bd1e461e8c3e290330f8e12fc25b869f0d360efc12683cc8127030c22186730c9a024c3b58093038e0d5c13184ed0cfa004c339865d09960bec3d38f57157d0bee5658ac10b02452417d44cb838e0d5c13184ed0cfa232c00986470c161e943504093838e0d5c13181811196004c33a86730c96191c2a080c90126182c2a189cf20661f2c26545438c161f9c819880a8127071c1ab80c904c6004c32e809304c6071c1ab88cb019219cc009864b0cea06042a0876d159616047ad89688997132c4b44541902a184c1e544438a82159c00981c706ae098c2768a5d0f4e110c0618a6b0bae232c33e86750ce61974214842b0cba1a6c2bf87590bce124c8c9853108b515063398a99153a004c2eb865d038e098c33e835709da16048b040c3838e0d5c13180130cba030c04980c88187071c1ab81810ce603240618fa90ce606040e383570cba004c13184ed0fae191c4f187492189030e4658263038e0d5c064866f08ce19cc9678e590186285a265c1e721a5123e2fc8542802b1c7c00a80590255060646583a1100d024e250867d09da175c3f3880d1016203c3ea87a30f5a1f1437e82b90302132c7518d590b1a024a221c8cb0d422b121adc42b202d098e0e3835704c60322185c1e7128d098e32388cb26fa123c4658385072a0e841cf826312720c2c4d3899d0026071c1ab8f550bae1f9c40687910886150432e835b02ee26ec8a789b886b709a47ef835a8617004c0e383570fce2014746880b0f463d5427986750cba163c2a083c114de0c2c25b857f06da190c45b89af11690ae61df858b0aa1098e1318013038e0d5c2b58f5511960e7c1d08395091e193415c8a8914d622bc4558a991eea42ca15cc6750ce6193415c88150ed50c2e3f3880b0f8a1e8c1e0830b24650ae600985d70cba28245198e531281098e00981c70ad60d5c3f3880f0dfa123c279865d0a7614e40f384850bde15fc00985d706ae071c3f3880d0f22110c3ad8f5511960e7c1ca83850c8e098c51c8a591532179c507860104d20ae2131c8cb0dce004c2eb8357038e1f9c406879108861ad41ca83850cba193432585b9085e3a6c295893b04c605dc1ad456b91960e7c1d081c706ae13cc33786730ad6119c50b80c31f523a1a2b5c8cb073e0e841ab81c7002619d433786730cba19342b58bfd0b023c3a3b6c9cf1eaa27322c7c815136915064f389c8891f0d5c46581c7002619d4339865d206e15042eb904d0b1e123c4054541873e0e8427990070a8215ae53a881514c515062798fa92691123e27984a30f4612dc1df84bb200e41348b98fff100a055c3e48f231fb2427407b9301022a04ac390879b091d0f3648e809286af232c323835707424df21abca7d06ae004c4d68f911196071c32e864d209a203440587df0f8a0f344d5876d13a2284c2a089d70cf61a6c2749333259e0f5c2b589a08a833e444d683570026071c82683cd0cba26ac465876d13a2214c42a880d0bae1ad42a0864d0ff222f44e58f758c5a1d5245ecf91135a0d5c00981c7209a0f3440587c50cba26ac465880d0bae1ad42a09167117a18fc4d0839f251d) (ReplayFast.packedGroup 6 0x151455889cb0c662aa48f18ba5040a445c0b289ae821f289c54340a9821e0b6c35680a885b72af42a28ab10cca175c2a38ab7021e0ccc55d8429202102a655e82db021e0ccc05485450a8e192c5588ab706862aec80887fd0fee1f5437c92891f4a08441b6831285b7043c18080a91816043c2e785bd06062af45df82db162a0ac414389fe85b7236c2e7919706d23b0c52241eb95f62e341418b88839f088c17f82ae821f043c46a88d911ae151455881cf05b61c247b580a90ca217142a481eb065a2bac17389c71e2646a41c188ab0472095413f8bfb24aa2e945f48c4702ba2c9422991bd183e0ef453242e783d62bac328832d12a6043c325831111ae073c3848f6b015206c41738383148a0e944558179059e465c1f9cb4f163206e45b5433784aa08da173c6510a8e152c1968aeb06ba0e4411b8255174a2da40d98b8685b726bc0f5c10f0c964a9a0e7c5470a96073c4d7810902ca07ac128823705de0b6c1c190cd039207ea16dc10f0e1107ae0e789af02ca19441f9832a839f073c32881eb065a05940ff91a7040a3c4c040807f05b507ae19081ff232a46a20e7c65106560cbc0e781fe82e7020403f84ca821f1bcc01f86510a8a152c32581eb0d661694247862f021e0cdc7b586510cb2173c2de864b061e2b641578163026205ac87491a91dba02d404a8abd12a629144e3853506e63342087c6510c9607ac359862f0a8a152c24785a50b4605cc01f8f6b0b9a19642e785bd0a8e1e44173832d15d646a411b82cf021e2b6415780b7220614d42948aa912a6271c54f91b51b19043e15081ff021d0b9e328864b03d61acc7b5862f0a8a152c24785a305ce0cde184833685b73dac16d83210f9d0cde05485450c962ac47358abc85cf00fc325830f0236275a0f5c1731ed602a42e285cd0a8a16f42a584e90d5618d44d790f902d222748d084ff08be26820b9c28902e607aa144c6510c9618b435941eb815207ac34b8f6b05122fec0ae863317d2236446a824901ea22d2144c2110a8a152c318848f15622af4944878710162ab420b864b061e05bc2c1422b849203d417541eb8d2e00fc7b585450a962e945c886310b4a123c5c6827f04920b9c14482b51dea2baa054c6510c9615fc55e89cf139a1a5c35988bd045618cc22880a903d505ce01f84171ed6194408581730112093c40341eb882e19442a285470a962adc2c2833704463aa403f81ea866f00fc7b585470a9609fc10e828915d646a411b82b522820b9e5c88b8d066e1d7c1734289882e05a47b4808917222e34072906f066d07ae041832b065e16448e691ac81530844328857f0c961acc20b86330cca175c34b89e3061e0db47d2880d0faa1d5c2ab80390802192c187836d042219442a28547156e2aa42c285071d5227fc0f5832b01520a241338265148a0e4450c450791b209fc4a981ef03da3dfc8de8bd883d72aa401f8f6b0ca215142a582231d52020c195832f0a0e07ac993850483d723647e081d9138e07ac7bf8bf88a0f19441978f6b0a96152428381210061278e20b8f6b02de0c242c189ff23a2194432c90e9148a0dc46044583807e173c2de82af043a041c044445188a219442bf89cf0c962734359924504551146328864b0afe273c4e6822b0c6622f435986970a8e468459f8bed135a09340ae845101ea2adc46c858288a32ea42a78bdc879b11441e7422b917a2734328864b0afe273c35986971ed617142de8635135e05a41e68591113a4684115489d8a8a152c01f82571ebe088a115c5c50b7a15fc31a8f6b0a8e152c1158251046e0bcc08b808884572fb42bf8299135e194419583f3045516462a3854909ae0fb21f9c10923990f36328857f139e192c4e686b30b8a16f431a89af02d222f434b8abd0a8e152c03d8081010e0fcc27f8413081a0f3416091cd0b2208ac5f645918a8e152c16089af1ed619442a2864b10aa43e4187811b251a43ec2c58fc08457093459f89ad02ba2274024822b176a2ecc07b85690b2108ae2a78207182a304c07b822a913b2e9c2a78bc8879b17142de857f0c6a19442e685470a960cac1128237113a49642a3904d101a1f7c55b8a93079a29da4ebcedd0b7a152489f80b31cdd273e1a189cd8a8a2ac42a389cb956e160455d49c983ce254a4d7c6510a8e152c19682c115d526b68df8b88915719442e785bd055a26b417782f5065e0e94455814503b23f024d6c5cf0b7a0ab417782f51de912ce1b681ab096647445a649ab9842304c2208b0893432ac455e8a87152629943328fe692d3095477a49398ca2196432a864b039e072c7e348cb8a8a152490445fb8a8e15242fd48bd8a8a2ac245bc6d50a4522d62a28ab1150e3af41f983bf235e307a283c65106560d7404e858b0a0e0e92455c6510a8e152c11b832b0b160e9244ec651058a0b0c19548558a8a152c14b885384ae088a16dc65106560cbc0b281cf0b8a173c1d2820305b5201e0fd832b039e0cba3ffcbb90a9e30623fcc5cd0a8a16f42a484110faf11841e945838b063af22aac1210aa91f3e2e285cf1eb23bd2283c5c50b9e08b416d439b81922b72129cf150a0e3c4c71a83930d2a3de412982331f86004c87342539c6a0e4c7688253271a0df41c9839b0d2a4df21cdc7d70ff20e4c71a8ed104a61f3c0bb938d06be0db42838f131e161b0c54f8abd0d96))) (q (q (ReplayFast.packedGroup 6 0xd461c83cd186202e44ca843f023602c41bc8591236a1ed42468b2d223e43f492b824117ea0c6c5e8448d836a12322c2c5450a8e25f42c2897a8f6b2d84562813a817330740488379079a046c05c877996fe06745a345858b0a16043da40b98b8a16f45a381ab180a483431a40918ef2433c05c811b060202443fccb7f03423012048c5bd01720c0c60e83cd06f2164408d91b50b8a18d444e80910efe1cea048c5c50b7a30741e68635020a0974181811b0122232c09787f9009a441c75682ef081215a23fccb1d0ff22c7a465c9a106362ec458b489d970e2df45b6815f006e091c3fc8b6f13422c640228f808ff300dc0248f808f43013c4ef40b986f230741e685c50a8a16f42a5864b0c6a43e418680b9004a29723bccacb18391d4e07a80ef16011cee0af815116bd1c56025804917951b8e0af846782ba2fca048c045023630742a381b50dc607cc15a87350e761c547b084671d721c0c7988037176a02445d9470384723bd409746e3836a4bdc92543a981ee0ea2246c469091915a62e285cd08f247722aacb87186e2da43d08c410ef230b223ec0fd0409046e60e87f902350de64658c1c823711f460e85450a922c6c90491c312ba15545cc804d0082152c2a4837901e62bec04a8031023626bc2aa804d0a92152c0208b9906f203cc57d80950062046c5a891a11736268407f86510cb2151c12e8ead08122e5c2b484e3098a2a321bcc89d134215545c58049174a2e642028b89048e00dc1bc87030ea62e2c5d282470a8a464c2b4910c86f346845cd815506f115565d28b99080a2cdc4af8afb01e625742aa815902b62e443718b9a8aab22745c489a11716081c0248ba5048e00dc02085450a921c047b9855516d6258c905455593422e2c07f804d0a96152404e855500622d44088904e92c710fc1e9496193421944198495fa3d2115c5ce489d974a22745c8824d23862e6420285450a9615248d08b9b02c2257442990f910aa089c27e8afb172609fc1e9919316d603cc21f8b97034e012c73a495d8b8a16f431a489d974a470c5cc85450a960964181822305fe2cdc8d08b9b02b62e7444e845723d1227601a8b9304fe10142e785bd15f60abc07981af21e622744c58b8a905f0984756447d983a151c23e84671d7246bc2088ac08ff320e48d747ed829e3a9a23ec7f9183a1fb423e854523262e5a23ecc1d238615142a48c1d241217142de847d02d63adc31a447d92c22b645a08c2d0a8a15244af8b09006a20bc20285cd0b8a030423e80ed008a15142a3843f243646844b289630e1e308c2c2815b0e0920be2a2919318411fb63fc80c1183a010432885c50b9a15142de85470c960f5c4ae8add1196470c23e8c37234225944b1882f0b02259c359863510721fb256ed1c31731258662185450a92115c4afc839079d25763fc8c1d07ae17342e280c1090a11f432886592342257426e895f187a13ac4b04ac5987213145b04abf86e21b223fccabf018230742e285cd158a1fe48d0858315b211f456e8ae90efe46645608a6895d32ba45c14aeb80de0812574cb4b03462c4a56ecad92342194432c84dc95b315148c94acb810a46ba562cc1d0a8a15248f58c42879b15142a4841107992afe5d08abf183a2ab46214abf983a2afc3fcc7f9235d2afe0608c1d0b8a17342a3858308fe3ae455f8ac1986a11a46144abf983a46842a38eb90cb2194426e8ab9233229a255cc16523ed2ab62a28549012e115c83a918e85f7013c09082fa95131b542984a6f823a29768d78085026529462a48c1d0a8a0f4a50ec6510cb2013c02984e29427013484449e788a614d24f1c41715c9277e08d8edc93af114c93049cfa3da1e3a4e6c16b249d1c2604190ce89fb01343844203839a080a27cc4f9144e13f24e5c1cb03fd26b608481ea85f7152c2a4803b05f52686128898b85863bd24c2c10b222d22f61629114916b022c29a4787822a1e1a455c1d32029227602482410e01214e3258855061d201e0898fca8ffb0a8488347cf812a02e23c3c15702551d7e07480f516411d5e3ab81b3036a2c5a2a9c55300a217142e783971eba154a392c0fd0e491d5e5a881bf16351c2601e854b0a92027408e80308d8b26144ef892e8bb72fac5c881ab1316465c59e45698ad22e5a2c8c591080e101461745919fe231022c1c5450a9246aa2b4cb8b0ad22e922a9c507252914a64d68ba48a0f06140c48edc88a329147618abc821f07443b740a981521bc40874429802e1e3a20ac41b05b50b9e3bf89ae85b7097c26542278a8a152c42941eba22e08140b281ff010646a2087c5450a8e2ac455d89cb05b6043c0b982e7085202a416d8aa9011615142a58abb0a8e2ac44e5810f091e19844ff85db156e236c325895308a2169c0428415040a07ac36a830d06260ccc80887fd0faa154c25982270d8a0a041439197160112ce5c68281172507ae2e685bd08b646d405f81ea88a32aa4041820523ad10a616d85451576151c55889cb20fa043a173c5451576151c55889cb05b618b4087c547156e19ec2a28ab10cc202a404589ff0bb62fa408784e90d361ff43ea855305020b9a087c10f18810ef60f389c685b7151c2a28ab1139618bc16d8109021a2e941de91e315510b6e31785470a8a2ac44e582db077b02a44a9917b174a12cc173cc470daa302a16dc62f0a8e) (ReplayFast.packedGroup 6 0x6cc0a88aec815f14d439e853080c338c42348e2e80bf023c02f8b51015e039403283b90b9a16f40878b5d01da2c5c8f4910708b608140b58060821f023c02f8b51015e043c22988b521c5043e5b0805f81ca07ac02f40b18d3213ea030c06f0076196404580b50a623b74093818703fd017e04780e500be01845cc80ed01f22c6c5c688bd12c10186057805f011e49345ce405f815e023c02f806101622c6c07586331719018602f808f015e00941e38b9c80bf023c5b58119015e15142a58b9901da03e458d8b8d012a441c87c827f011e2e244d08b8b040e017c03080e504761df43a040b18076152c2a48a12815f2c4c05780f117cd02be3198b1301e2039c079808f01ca2e645948bdf135e2684328810f0661023e04780ef1625023e04780f700be039403283b90a8a151c2a5864b007643e405883a90f9e2ed4026809513423b745e681110236153c61b81cf03f22dec0f987a1015e04bc5a18c0d0e4606dc3b481f51d2a2fc435891d483f3152c2a290f9176a08ec13f925083e703dc058808f00ca152c2a290f9176a046c2a78c3707522684026803b012a3b7407286510cb2049c198825f0076194432c85470a920b142b492071d3205bc27041cf81ee02c42a5808f0a8a43e45da83a913422f34103804d0076025476e81110f9e017c03080e50e821d1c390812f0efa2d72097c03b039d046e07b854b011e151487c80b1176a0ea44d08bcd040e013401d80951dba04443e7805f02361d043a38721025e2d740e7c2fb0f42256c0958b42825f017c03080e50ef9046e1038061042a09fc8c640b98a8e152491840b18c66023a057c1d9058a036a048c2290271023e07a80f70ebe1d4c5ef8095078e2f8a046c2390496093412381cf17b101ae1fd8f3080cb30748d08c1d0a8a152490485450a8e152c035823900ca3104057824b04822f845e790f9025e08da032cc1d012215142a491eb00d602e412080b1011e30740488583023602345e6853700c90236058806b0172091c04782390496073c030831b0119073e2e785450b7a152c0e78ba8811b151c2a58237056a0c5408d89a1025e2ce457e8baf16a62c740dd808d1cfa0d3a097c5450a96088c42a86ba80cb07e40328061047215142a58b3b17822bfc0978b550352088c13f90f3238e1cdc5b781f3037206ec58f813b178d07e60328061047215142a5831b16762bfc097822304fe06a40fc40b9816201ac03280610472023c60e80910b06046c2a2854b23c62d3405c822305fe09fc60581ab05ce2c540fcd0f323dd04ee07f88bc8173018408d8c1d025e1c0c5df8315056a090c18d8c1117d22da40dd89a1069e2ccc3958af90e322e1c0468aad162902c6035808f183a02442c1811b0a8a15248f5830302da464c09790cf063602bc05891e3162a1f5c2aa40b1860604bc18d8061048e02e457e83cd16a62db429b819f027502be6208247176d01ae0478c1d0122160c2c8811b0a8a15240358c2f015e47ac0b68b0d219e2df4909877f16bd02be03584c5184602bc08d8c1d0122160c61780f7188215142a480b1168a00d487e873907a6115c0fc8b0c815f30742a29193011e0ccc173837900d62c3408d8c1d0122160c61780f70b221b8c528843f235e02bc5be92130e2a2d7c38787050efe02c2057cc1d0122160c2c8806b05ce2c34047833306f21b8c528843f023630bc07b8085219e02c48e9870103523dcc38e80ae80d7138c03544918e023dcc38a406b983a15142a48963183a02442c1811b0b0a024460e85830b22023c26286e30236057c199883d113a0de4589870100d63dcc3c587150b062d2c0b684910f6922765e28c1c907b024460e85830b22023c26286e30236057c2a28549006a1c1439c81f923d62c4a0fcc11b035207e238ac19f23f50de601a803700660de457b46e38e2a0c6c5ad458581ca0ea44c98095231d0b9e60e8bc50121023e60e80910a8a1524173808f0b0a47ac58a4585983a0244173808f0ca2192c359811b0b0615142a483d308ae2c345858b030d3214dc55242e78ca2173c2a285bd0a8e152c11c82e704960934123824117b22eac5e1822310aa214c3bf874c85cf2fec124824517d22efc1738852811f138c08d86e3183a02442c18591011e1f5c08d80ef006630742a291930b0a30b23ebc11b183a06a40cf8b4d14de2e1a047c11b183a023c3eb81a9033e2cf45378b728faf30740488583011e138c08d80ef00661b8c2c88ad917de16160258f80811f138c08d80ef0066194432586b30dc630742a285490b0a1f5c5a291af07a6464c042843f1846433c87e8b7d0e1e067c04747d78d322a923dacb43219e2dea2c2c4e3023603bc01986510c961acc3718c1d0122160c2c881a915b2161434c883d1f011616611824d023606a40778033183a012c87e870f00661c0438e85450a920f4c21f80af815e003409544e382363074048858323a9131656c8c1c812330748e18090891b0a24265408f815e486c0478b2b09fa2df21e6c303025e2ecc262831b16a50de657e83031605024660e85450a9216f404885cd0fad02e6126824717e20c0c5da4091823630741e6809101ee30c2048c379188e02e42a28c1d0cb202448c9811b01620f341bc8591236a194461c8b47184a00d4025848d16fe0bec2718ac50b0912362a28c1d0122464c612804b168e)) (q (ReplayFast.packedGroup 6 0x3f8c28946b5895a129c1f843d18bfa1a0436d8e732141087e00d84171e9d043e0a98138810f043c0418087026600b410f83d083eb03bc0fa40e58232039233ac6b50ce91cf634087ea8e5f199c45946dd8ba21b722aac0a30aa91c8e32b81108e3b1b0c82f411b871a046a246c41909191c662ef8abe84c717fc13147158cce418a095c14f02551bd60ce8786822f10dc08b43cd87220f32004c287001112a625486f48e1f004c8a9430d80260c32189c01306250c3e009830e8017011c005470d8bce357a382c01314011c0e2f387ba8dbb170c80c46c98c0e48e235dc0131cd51a862e08c008d3b004c8a2412b822604aa323c0130ae63f22320d15325e118ae1b993888c4b2a940648a7c899f129426790930f2e1eba311c3310656048c94845b3803606442e484352659164600d935b1e7116160af815d0d3d160e3558ff88aef014c02784a7248d15d66a184691a8915a6026804f037a06ec658456180a601346da8cc108d236b22aac01b04f248ea188c013062113e63d984f889f713ec5138aa509d6277227dc9d513a213c44ec449180661242263c0ef0e2904460b78110898b0d0c0098ffd06220dec75444c180364d6c15c44b9805200b40cd435380260dec1864069820201a20fac19f0e1a14fa08bc27701ae029a03dc4c10c7212e203cc7711e9a3bc440885170b561b3203bccb91afe0adc6c340758bc616747e64041865a0b04197403f8036013c7c3403b8cce400c951401b822e006c46b8f9b118e00fc320867b0076230c1c2911a807f07d41b684c5007e19942eb86c910161f147cd8333118e131401f866500ee01d403c807b098d00ee0fa836d09f6220401d886f04d2131401f8f4906a500fe01f80410aaa1cbc45d45558bc622ea27dc01b22f2235a271ccc3056e3612262c8cf0dda006c46b406180c2335a1a7c013228d081e2128ec91f45006e1a784c5003609942ff807700ea01e403d84e3040e07d41be88bb11020e2436e87f51f36231c08b86790cc20ccc263c69f144e191a00dc1f50036131c46744e38036233a263c38110c9131601d886e84770e2411d446d8d0245aa204c6030d4108ee13484c6803708ec00d803b104d006e7cd81f5022e0dec1b683330cce00ec463886f10ca19e42ff85df21aa40bc405838d0f8a21246ac801b11450a2e33385dd20063a0a123d0ab100a3a34727838b0b6507ce67d8d190a6e347201dcf9b007500f62eb86670782432201dc23b051607cc01e88c70cf200ec02082470f0240d44028e4f0ed610242bf90f7121e23b484788e107822aac0328213120910260f9803d118e19e4123880b0f8a197c34e8333022d0a2e0f98247100a393c79e828b264a230a145c8c703e6091c4028e4f051615fc3b5880b0f8a23dc48b88eb1d463c7c4804247807a091c2ef88c70cbe1b241a7c36d03e90a2e01f804121ee245c2f18560848f3e74432403d919e00f412388c7111e01dc03a807900f6191c08b83330cc207cc33c803b0082289c34f87f5211e393c3b58894807b102403d803d00ee01e403a8646807b00f436a81f4807b081c01e803b00820a2c48c883b0782344465081af015638541c0886a851701dc03a803d007600fc03d8713022e445c2868a27069e37546528d1b051606a414188228813102441f80ab1f3a21b2145c28b0c6637f2204c07700f6248447e843f00761434513853519490f862118f9487a73974739876a879b09d48668f1f046a1a4c938881e878f0a146e443a99e8616dc81441bf837e34aa1a7c03d00820d3a1bcccf92612354a1a7cda925ce33e2173cc5d19e6067c675428b80760104145429b8d1a2782145ce3b1c65097e1ec8ec4848f081c45d423b80ee01d403c807b0c8d08a632f9162842b1a540a492ed26bd084e34a80130571081e338901283eb004c9bb41f3a59e235a0e7c051009e194c198404380a201342e985c905c1002e00585e7001644742f1804303ea35140248d2f03e6002c2f18ea91a5a073c634844110ce237c141854f1a6218946a541f5809234bc0f9800b0bc63aa469681cf18d24474205862b0c4639dc6988d4b1a820a0c2a7886883e717a400541cf801617a402291071961015608084710939010e6a08015881239da005c04519620124697911d16ce2d940058081002a0b2c16980d103e6175200ac0451962002c08080ff00fe02040248d2f223a2d9c5b280431f061f2c11b85750029010e0228cb1001603fc080807f009234bc88e85cb041a08dc00ac5730c69002e0248d2f223a2d9c0228cb116ca07d40fc8f83041a08541098573040e11dc725847100b618d40058d3f222a07445038d231a5609fc14781cf18d21d1497a400b809234bc88e8577008a32c4021838500163394503827f051e0a3463480091a75002e756832c801301540058009000e001402b81af002a453210ac0491a5e08bc109d11d009234bc0fa8b67008a32c40fc8b651f06083423b8471046e094412a8634840f021c1f0823683f3037c0148027013e028475592ff07d507d60228cb1009234bc88e8b6716ca0b2c16182d31f06175462a863521ee11b20f9cc5521ee3eea0e7c0491a5e44740048b6716ca09fc0fa81cf051607ca0fac27f053607ce1098d2c839f0b0c7c18b350aea2d62097ca1902370e2c50141118026472a087c083010e04cc009921881cb) (ReplayFast.packedGroup 6 0x2ea581cd09033a3582580c5c120f116ee2dd939c95ff2c0457f8cf896034b1c0d681ab18c12bfe69a8c7e95f310341f742a385220a8a1e7c413079d2bde1ca832c854b0a9490b47518b821d42579c15d1e5d2bc60258049008a3312576c035007200cc62f40ed95da03d40764aed81da03e40788c7a95d306ec68742a980ca0aa45808bdb17d223845d44ae7849208f46bf40dfa59e1a3c06f927315dd037e07d809501be398a56ec47b08660fb2556c0f5155929be5378aac95b306cc0dd8d6a95972b2c6984a6f81f229ba566c5371bfd2406126833881e7013448040ed81da03bc07b8c8c81db31dc0798d8881cf2b3407380f301da312a073cc7b01ce32ea566c0ef01ee03a46264acb8372332a562c22306212afe02680fb01112ab67b88cb7198d2a3612b825d062115f6307857c829f055c0a742e59d660b92537c0eb1975235e0ab81f087470a0c46b40df8746037a52ec2430e0d2946203800b1e61291e0dc8d4a945f06e4672415b837231a20a7c15b029e349a50cc15102be338201fc33f007d284e2a585bd21160c42035c04b00d50ce62038338940f483c0a54a019ee60014056410f8232043a4f0c5e722a9277e327832c93bb1b0435e8531188927662de85cd08bd275663e81a71aa127466408d55034e36824d8c2431b95268e4d189b1049608f46ef49b1934637641208df0934708fc12682491bb526860b485ee933f420401847a589461e924cac4a301891fce15b81ad0fe5264e84884e485cf06940d38c56856f31e4173400d856e00320dfc97b037e06cc658498b927624940bf894692f735540df8cc08a232dd47da41298a2204a24b2c1070c890eee0cd83bb0061258e2a9871c92c3004c2a386930cb5257e3af8ed88dc3257c2518fff2156205c40286e11e4642ea4afc38b071a40d43c190ab0cfe2014791927d1dbe3e8c0bb8935219a28fc5198f1f146d24e6009865a818f00d48fa4001808e0b7c06380010ded20be029840f105d115e22b90dc924304849484919a25e45a248bc01320c106fe0da81be921f00ac012827c826b04d465f81b3037232ca482c6c51361240607f8088830306040cd48fd995235e40d18d1e91ef1f1c29d43d58f42205c79e4015802a4dfc1ea48ed835e06b467d43c79b9e0f1c140828719210f1e1e38c8691d7327468681a91b41238614388d78a9e27da467c283193100660be80c4802f005c00c819a919b348c0dc8cb491973884715854f1ba1231e2a784012211230e1668fbd0ba91e867328eeb02fa49ac28985b70f412306247830c917b004c1be8d389177147c0ca48b98ab63aa445448b5871605fc81148b39d5242a2458c01306fa4b4a454c3430621228e0c28ef8914304740ca479b8cc61e6a44eca272679226e7448fd8879b0f047f4909485c3183c13a8391046a43341e68f3b013a0b82130c25b04c20c4244ac55d15611d063ac839d0ba61dc411892708e6708d4399469b822a448a2d7c10705260fe604c9214827b011c09e83f91ff50f9e2a383e68b0b03dc34f869b0b0a4152288c5b10b5e14422d9c275219a0e4402185b2818b40c443f4091a6d621fa008c6370c7e1d02007c87f0dbe1b8477890bc801b08f40088717018a00340078090911f05bc8ff47338c1a1ccc1f280d9073a0b8413b827300620514976487fa17221fa02ac40b00a921fe44d887f112a2074447489b912a207477e8ab4911f1b7c3708681111d21fe44a881d218e203c43f4895903a431c77e86f115661bc437085ff0dbe1a0478e8a15151e3c7c539487f8dbe1a0477e8f1d0dbe1b8431b85a90bfe1b1c43f488f8bfe16644d1881305c6267a43fcaf315ce28bc78f8acc8f833d4c9684755924a05f4315421b84363bda348c32f061a093e12792fa8c33125c8dc43e78d2618342be8efb07ce42cc11982550cae1ebc21b90450906027c30c4255a1663bec12a823307ce1a4c306857d0eaa1374348814702d21dc43e08482904300cc01b8039006a33fc62c845719f9155e352811080f72304462887f00f62284447850f104222542ab88b8912b1a1c01c80650cda0ae2447c8a90dde235433f9035113521fe37888cc80f722c443f88cd00f61bac46a407b913613ac4478039006a01ea43fc8b1006a1bbc46a8f3d10321e8c44d86670fc5218e2ce87b6904b025c0c94821904a0db41b98375104222a443f886325863c840c786890c91223e8a8879e8aaf175c2ab8fa491031dfc18847a18c860d622abcf89006e00e43328556821f07040a9810f23f23a7a00dc01b0f411f0600d87c08aa7006c2a945078036141a437c01b12711e4600d87908c93006c32445ef803617ba436c01b22fd1c7e00d871e90d7006c523486980363e3a3aac01b0ea91d3e00d874e884f006c213486780364992432c01b160d17b600d85ec9093006c95f483f80363a3a41ec01b263920ee00d8f12904f006c738482380364a6240fc01b2515204600d8f689007006c91e47eb803646023ebc01b1d8d1f3e00d917c8f97006c7d047bb803644fa3dac01b21191ece00d91008f5f006c7e1479780363d023c5c01b1f891e1e00d8fc68f03006c770477d803639323b8c01b1e011da600d8ee88ebf006c77347538036200a3a3c01b1d3100c600d80308113006c04447458d861b040cb473d8bfe1cf221ec0a508790b7600d82dc8e83))))) (q (q (q (ReplayFast.packedGroup 6 0x442e6854b0a921a1c097823b05163ce4123801d003e064c1ae8f78848f0044097828b09fe140434b85910d561abc123428b825e15dc29a8011025e13fc2e285cf0b7a192c28086ab05e60e0c397863508a6126c156821d011104be008844303fe04bc027804d1f560fcc426412f888614c400881ff173a3ea40478065007213fc8d785cd0a8a16f4280869706da1aac35786ef188e2fd4123824d02ba04bc42a863317721ffc22d88c711be243414588f8888700443578f6b002214c435786ab0a0213fc34b883b048f311c5fa824d0b8a16f41c1872f04fe18d45f19245173a0574759822a825f0044054836d048e04bc3dc42f38d0e15dc260854c847708ec2bb886a81e708cc01840118de20bcc343870d0dde14c417986c30d0e04443ab80110a0213fc354861d0c5245ec3e084430e1e2a3426880f3081225ec7d789268f83134c8ac475784a60bce37782f285eb05f43e042f38de2004428084ff06da1f441c182ef05e90bc617882f301110bd614b82f500ea234c44288731e7e22fa397c38305eb0bd417b808880231bbc008470d894e1c3a11dc4a70fe10046109823b00221bc4123ca7b06da2a143ab8a6710261174540870d14a900463788011048e08ec39787b986da26ec54e90ab100a393c8568f3d141e0b8454c472f8022091c11d836d025f1cbc37087b913c2204c22e8ab5025e298a3dccfa31de2207443f838d142e0b8479e8ab48e5f271453f88d708ba278211dca8706da1bc454f84e9157a1ee4333872f0476175c1dc8894848f004451e82470de21f5452589d315ae1fec4b747d5936e28d445a8a84848f28f400886f106da1f544dd8a39048e2a723eac36d101a278422e8a7f0dc21f540488a6294ff2d4c4d949e194ea1b844da480d9f463bc4407887f21561f564e2838b14851f4627489e08f732af454f8a7705161174532401184a600423abca7b11ae2a1238dc609019a4292097c5f7025d1c3676b8f3c88bb1aac1e1c5e726c908ee2518f8b1f4500463788a3d06da0e0c4318011150a28d453f85d70476282c1ce87d08023084c008403d947600ee0f48a1080230e0c431836d0a6200445538949152a28ec550866702fa175c7d2803d0eae00ec4068a5b0c0e107c3ea84930e1900461c185e9147a0db427487b90d561c6c00886070c6a12141e18a9d147222bc0f48ba2878711741e1401194ea29ac519903502fa004238dcbdf153a28e40f4871b141e1214304863497bf235c1e14a3d89d21bc44f0ca4506da0e0c55e886315623e9410988051e46202c3d18a87157a199c4a98531153e128c01e9085096e299453b83b913c1235e7768e790d951ee60d8836d09d21aac3dc8a9d147222bc85588051c9e235c535881305ba2a6450783891df9235e78e8f3d07122a641718a0e8f73128c1e18667215611741458f4b1016201407b87a31e4612ec25b8fa311ae0ff451e43c3878629d43038813156a17dc33f8ee514c6124c8ba43c38f7228a41e18a630cfe12142f3922115692e8e16e8a0e958728ac3e3471b9fa642aa2dac0270b6918de1248f7e88bb14e422e87c70c7218dc515445d8e3614e215fcfb9057d10b62168460858f0b1c760442d885a11724bdcdbf1a9206e466d48cd954a032456141bf837e23344bd4b3197462e140da8b3097bb1b5429a492992522e8a57bc531229e14d250cc12121b524be6b981b71c4921be0e8886e8e9f1d3c72b41bf82ee06fa30cc6070c3124b63478af69257055c50c4723885a4e521adc60706b512a63298722886710cc25448238722208a248c0ef092124a660781b71709249e494892b125e24b44938bdb8cfe40d25ecc19f161d2f468a98196825f19fc772411b825e046c1c38a44955b02645564bcf968624925e6c1b712492f2e883829508dd2f263bf81da978317342e2847e8a0f1b0c283865a955b2ab43c7475197821d447b34bc785423a5c03f8222978b398c57791e9220e10ac3c24bc18ea20ab42e58478976f15242a385cd0b8a4b720fbd24903ed2ed66218baf188a44b25d9ce1f1af206846df4b2597662c9467c81a119dd2c965d981ab16492ece6858d9f033a35925d8cd791a3e06746df4baf995235e40cf8dbe899b1a0436d8f0309992eae60381a117012ea69288afe974f055c6834437886e48a25d2caad25552e5e6568c51034632ca5a1cb431b7d2e1e0809014970704740cd4b7d87060a841884b7ba1ba076a523ca471b812dce4618e4a95972b2c6c749fd86de0dcc4fe4b6f82ea14125b6c3af09612ab62fa82950ba91d5e5538a6d152a1cbc53e43f38eae0fca537caad14dd0036075800c96d303ac58b4b67858a3b025b0c07300de142a5acc0bb054e02625a9c9b7138a0a2c4dd4b4f84923cca1bcc29d256d0b9e1738378968b0dac1c14b439af206cc6a44a47948e33725a0d2831dc52c5e0a9800c8fe71fcc6d94b0b96162c5c64d819f1ac92c5e0d08b16967f3c341c14b3d8b7a173422d4b3b8b7a1734231499fa312228c4cf4b3586ba0e0a596c26d0ea52c960d28d52826b06fc09a8d209643147429847f39a2e06746b842e79f6633bc0cf8c60856f1fcc15b82e718d6339a58fc9a706e6271258cc9a703ce28ea58bc1ad18e52c2e6cf8c7f034e354a158cd291b4607046a9429f8b7a173c158428f851e0a7c2ea4b098b7a173c1574b07a44a) (q (ReplayFast.packedGroup 6 0x4b0c3be818d0a3239842b2428f8cf20a3c3e08aa48acb2a9c5458a5b14da1594860441f951629b48b6841e83ef28442ff81f68fd70df48a54517a55e0cc220fca95094a145c20f842512c629b2021c43b0872010a0e7c1cf0fd5010e02180308dff2a5437f8aa683c706340f187ea8fcb2a848268aa680771df401d47418e661d0238dc5e71f6240841ad403b947600ec553459b8c061a4c2cd92550816488a01dcaa90e360e7401d8a7c8e3718943f2803d2276156c987804f028216743c8862f0e360e0c45947e58c4a00f489d855b261e25e4104877f1151149605785248b2f1a143368596807b00f428147cb84ea1f92224c44907f51e0e96185188ef31de45ce43e192b62e4a147c6810cfe2b8a146c2e70daa0ada0fbca9515160f8452d403d8dde2524378803c80eb2e845a581a9162500f603a803d0a2207dc5ba8531175e2ecc5d8829d02de273a0fbc075007a144429891d11f5e36fc68f920d0356387a03ac94916ea1dcc01e851100ea07dc378828c83ef149479c84a903ed0a3629a80af0cb212a430e842f0d823a6c3e7828d0706411c15b428d851a0a3c15b40758de247443e5818d16ea1dcc360803d0a221abc30e80750e3e117457f8ba911f20a3a22ec383042e0c4203ac6a90d4a1f2c0c5818d0d8245da01ec51100ea00f437887830de214c45d88c451886155a0fbcf3903ed00f64a486c10ee61aa422d855700ea2dd428881f70d821dcc354845b0aae1bc435580750a2214d422e85e709a2114c31a860923ba077c1c98aa9154e00f453e46298a5a4a1a22dc6590ca227620fbc2e711f2149a03ac511036201d437887830a6247445ba86af0c5238046df8d1f1c1e09fc0ab81f680eb252437887cb23a22dd43b98511122610bc2f386c123a22784941871f0c5209b403a83fb233e116a4f0c51d0d8225d2489c18d0a6a437438f8aff070617a4136931e91db3ebc36a88eb91da23aa3e5c9130f9523b64768c810356318a4ecc7cb0a81274e56e8f2688b311645ac80be88b3116455648f98d8217042e4842f257107060e088f91b4913d6495814f19ed13be27a84ef151d26c603283b913b1260e11383128b43192c32886b28b3f16842cf808883070014003818288f7260c23d925a931f17042e486349307181c23f925b0b322b724bfc09515de08c401841c191f207024bcc599066d25d6344893892df00a4908496599b206d46bb492793ba1cfa2b3c927036e159a493cd6b037a32d247cc8f915b2348a480c5c30b9618d247cc1b7036634fa386c6c1086a2cb438648df945e32ba0adcc8102b6314a467ccd51a7e06e46d24783931a263c4bc89830f0625c238bc097170511ee207847a8def085c18644f389e613ac4bf42df91be25d2001c155119d000616f80010dee1c5c0018c1691bf13c44b648bf820e22fc93048cf82c23492074c0e91b1632f46c98d27162e3602463c15d02a234ca143c2871b9a233c6f948bfa08e11520e0cd55038234aa45ac0f701c922566df81ab1a3d221635386a30cb50a1e4428c8f050e371a442c2850502320a074c88501ea03a466448859b1603ac65e487382c22402435c1531a4d20ee77f830c8faf0e3449a44118822102c1db46b78baa026477f421998861adc10c877d8de218923abc77f04951ade10c86b714f2390c27986f1151d1ade378910b1c8519268858a7909e62a3a1b9c01325a50c7627983d284970d0c85486890d6d071e0e38ad309e213ac57042198496086428c8e1e84330dcc3ab877d031e064494180310c92085c93f831d252501d610c80748fab199c8b5475784961d5c70f424b9c3e0dcc3ea877d031e1b043e887d70c363a6c12547d58faa387c406c80d13fa27a41ba8a42901b24ec498837112a11ffe70d8d9f0a6e385a24cc49b093202223f8c08520111f561b987d504de1b0470f8dbf049610bc3f847d59c3e0dcc36087d5085e092a3eac7d506e61b0438f826d07f61f423eac3730ffe10bc3ea85268fff0dcc360824a8fab4a0c360852324ee04943ea87f101461fee13680308fe31b041fd8e3f0a6e390a3eac3a51b72368c08d89b709d626e23d3c4eb0f4d1f467888e428f7f1b0479647b9842e030a1b9c3730f71146655389f506ea25221b9ce1f0a320dcc361824b9c8636fc0af85371c7e18cc316861b1c02391412584070f7e259465447bf80660a140d68829237914661b98e1f0f72179c7218dbf0a6e38fc319861b0926126c28c87bf128e25144a8894112a63bb472d47bf9b7e06b45d9922b19511466361826f26ad0dce1b98a4306e6387c54e8a9108a2129485789510a32271400c8351071217dc2fe8a17156a1ccc53a437386e628dc51c8a450f0628d21b9ce1f06e6254c1b989470f7e1bca3e0c599261d1efe1b9894506e60dc472d86651262218c4a547b995162a545548aa70f0629f23abca3b0f7e2a9a1fdc61b07f51c362f48f048137441c05e9261013611fa314cfaf24562ec22c8d0590ed508ae3bf84d083ef08ac07a81f689a3134467d8c8103463552268c4d119e2067c63144d18352067463a446188c2186c2ea4129894604a2221c24913610fee31385d487e70fec2008e2c85e7106c20b863485630ac417981bb036635a2179cd21036e34f2145cae919c9091e303848281df03d40778c9084771604858412f8b9a1f2c72a40118de2) (ReplayFast.packedGroup 6 0x12c0228b26816f01941fe83ff185d01d61c68924800302dc00081030a8a152c357917b061a01d45848a70816f040c0088511000101d600090ff020500060818075016e0fac05b80750002040c4f391d1021102de081807502de000420b80110a0901d60008075035e0f849268c05173a06ac5a340758206000420b801100ea2dbc51781070ef23f54188407580ea279c000c10300020bb400891d10212040c1768011000247444ac816f09fe17ec03283b90b7a152c357830d24a601fc845808b016e14d2176c00102060bb417d83eba3a2256217dc10300020bb403283b90b9a16f422f8bdd23a2298a176c0010bf6040c32886590c9647442a082ed0d5e042403283b90b7a152c2989119061a022c84542ed820600042de85c50bf618d40b7810500bf0a744e740018002040c03283b90b9a16f4325805f035e28bc22f86af0daa14cc7b5845a80bf040c2a2854b1512025c357830f178e0c42000c065077217ec14c81030d2e00e432886590b9e16f42a385490002004432e84ff0a0206bc1f082fb00be139c1f58bc115de03ec8838abf05da08e46d5880112c6096452e8ebd0bb5000603a8103176e151c2a492db0bf6398c3578a8905f62d6c52e805f00ca0ee414c8ba1186a2fe46148c49165e2d94234824d037200022fdc6ab0205164e150848e8207040c2fd89cd0ca2192c9868065077217342de86ad0b26117c3fc47098a8a152c38447f98ff2310a2c9c5fb0b26040a3fcc5450a9614d4384c08b0daa23022fdc1030ff213f41a185a10bf61c2424645fb8ca219648eb8bc10bf6137401d928d23322a523fcc7f90cb2298c4ac86d5015d1fe60818a8b02061fe42d0862d0ca219648eb886f0076137427085fb003603545e0486f8ca21964437801b251a025426e8bc10bf521be8eb86510b8a173432c85470a92138490384792332398c0df89da8ff31fe4081830321511fe618081028d6f096c186426192b62e6a084c7f91739040e54e8103021207240ff4109953a17142de91170216042435686348207040c03283b90ca2173432c85bd0c96150443785a104c2123422f852f0d6d21be32586590ca215040818a9d00ca0ee42e685bd222e41dc29788fc844721bc3744103953a15142a58103222e1684130831104460c3a54ecc4300ea2a2432886590a8e15244f382fb23ae138401d8a99240e0fc45e08aef220e17142de8e669533196432882fb09c2475c2e285cd08f246647318a9595922b045974a898ca21964325854107c22a243bc49e793ce022c4eb42238542088a0b0c16102be2e42545ca7f232d2a065cd815516a1258e024804716a9256e58681ad18050f861f0895b16d6069459b495992b2258c57d81a716d5298e5318b9c8d6f2dfc58781a3168d0a9615286b69347048441244e393e627bc51489ec80ef01dc6c888731b0d01de4d1876309c621cc03b4a7f803e01bc0994a7597562e7a349c32d061a0ca4349936294e346541114a6d80e601c42654a6397b22dfa52eca5d1722054c5a84a5d82a205745ab417982f605e451c4a5b9386289c4db4a4b842614ba521c5e31d5128f677f83109477113c29a41afa3b62bec5c981af166d145e28b832c945f468c5ce49d58652462c11b48c7804e0074012827110c921ae0be89ba8007000c463886b1b25242e48589d5035a06846384a238d2a0cba4cfc99f031200c2508d1e916f527a634389e8886f035421b49fd84de411a4fac1a9194d27a659084e08e9f15cc19b415982b205745d341599b2a056467c43f9820e0fe2097c12f07be1d3a3eac7d51c3927866d38f6d171e2e341fd492b8bce263c22f414f9256053a47cc5cd11f10a9e14a82a70ba91ece26f80530f65135626a8f9e93b3344c0ce8d6c89eb069c640414f829e13d40aa8cde9327264c62d819f19d1264e0d4819d18d923de47b89928007057c001490b9b3a242c6b14913922637ca4c9cb031b35100e2018a5c92c725645c949139c0a34dc6678b691bc1242e0cf8c989167022c45940b9817226c247fc26d0f5d23de47b81a1035633b247bcd4f034a33d244ac8951c3d22ce13785f30b762c042ea444b88962e920f5c5bd0b9a01940f583b920ed21ee3e887e58daa3682341c06d15d5097e341825e8fb728ac47b47d59c3214dc6d042299e8a08a43fb85ab0fc11f360f68bfe8f8309345ff478d884a264a222c4870f1a11123c1cf3d1fae29c239eca7707b22ada399c6d51af11bfe70e86d51c8515f60d58e1c8acb013402982468aa70ecc1f8409b8c0e441c7d8809a883f00bc1f640f38d2612f48b283e501e50f6e3e68f1c875b0dbc4f943979f463bc440e876a8393072c0e4916e86af048c94f428f907e1d4a00ac3ad002907de349857d0e6500f63b58ecf21ad00ee01d86ef0c4900ee4a48aa900760e5c01e837d0de24ac43ed8acf15aa288c2ff8f2b06a100f61cb81f70bce00f4147803b0d860d5c28c83db0aa609d494a923f02ee107a1edca110bfe1bfa1abc03d051e4b041ab83850dbe205c37c87e4872f07dc009803b072e0df42ec4397807606349619369007a0a3c3c18aa7142227d453e85df0bfe1f520fbc03b0aca0e5c1be92b103ed0e5e01d8565007a14cc1cb851903ee4a540bb8aa715162a5452d83db100a43021cbd2c125860dec1c2839702ee072c10c88ff12161cf443d4565831a))) (q (q (ReplayFast.packedGroup 6 0x1514379863513c602e410883031d5202dc03bc95904c213f41ff91df00ed02e62e785bd055e151415483a325362032047c00100121bcc18485c500c616f42e782ad167d023605c8063801219648cb80ae801300244d68063011e023404580e4811f018c2e785bd011e0abc06380e583d60c4a063c08f017318b4072408f8b8a16f44f386350012018c140830e80c7002400086510b8a018c5ca822303fd023612b800880c717142de89e704ae18d2004c009011a018c045898280c70024031863301c90236004808d00c61b5404780010ca2171411d8b350dd21bca047c00100ca0ee432885c50b9a19642a384150c620b6c8eb89b1081e2a940648adb119a137423c89ab159e0f64563408d801218cc04580e500c700242a2854b21f20c4c00481050a8a152c87c80010ca20a7436a86f307060c4484d92c48013019401c85cf0a8a16f412d80b902060abc0d784ff03d6097415483a3011e27dc0048401011a153c57e8b3905d6055c3ae8a01237900260478065177e2d3458a82430012055c06383bf00c5040e12d85c50b7a279c31a40b98daa000432886590de64df405c8b35015d02e612d82e505fe084413f821d0a521b542de85c50c6a279c32585350a620f0c24d849908b63fd405c814d016e040c27f85bd0b8a18d40328039077217342e782ed1b322782176c0010c4a15142a38fa903ce26dc4e189c11eaa26fa172c6d50b7a171412d863513ce173c15680010ca21964379838326fa0d74057425b85ca15142e785bd0a96096c157848f0625096e000862d0ca219642a285470a960bb4247825b0116169c20d840f23ae1374057803b15310bb618982e58daa18b417280e482e700040b942e585ca15142a5859285cb1b5400086f30c5a0c440008065077219642a285470c961ac48d9840f015e3a1454c42aba1f2039211dc0650772173c5a28a8d0476284a03bc10909fe019401c83b912b2098427e85db10e601dc57a8c0a8533022c00085450a8e1c240b691b30102273a144c41b15c90a0600085450a8e445c04091b284af000412b425d8b9e16f41558065077215142594257907246542654241a19e14aa11dc25d0ca2196432a864b062e43c43c341eb85f60c3a0b1cb1f124904fe08285450a9643e42a3862f0cb2194427080650772173c2a486fb083a0fc44048bc1066204fc8f440b7800215142a3894d12a2252c11d894e808b151c31784fd1782058c03283b90ca219642a4864b251a0fc4283841d0e5d006e08480b7003607ac00080650a8a01145958b2312362c720f5c0b700ca00e43838c3c8037019401c8c411666011438340018002006c3578f6a8003006c50e8053009e00048cc88348037006c120924503d50906120828903d5090600d898503d505760ae8c0883d70f84378801b03d6192c00d821f83fe116c299415d80ca15146248b1311c22ef202fc5c50c69006e1768f6b05020bb402f830d00360cf40b78257043e15142a590f904821aac00090cf00ca0ee414c85cd0b7a118c5ce8c4717ea30c45878b7f02ba0934220882d0921090600d833d05da0a0402f82e4847f08fc1268241178508fe5fd823f17ad0b960b785450a960c3487c8257044e087c172433d85da017c187428180be006c03283b90a020a0459e8b3b082e041c176830f061a05bc92942818a02017c00d85cf0b7a0cf422982af05da0c3c994841702de14148cd8b7681533cf44a6408f85020a1457e405f803601941dc85cd0b7a02a404783eb02de0de459d918500bd0de600d808f10aa02a400083790d5618cc032854518622ee46238b0f0a9e11044ab43eb8036023c35788550621023e05485470a92006c00892db0d2e019401c8b9d184a2f8c047804b07ea1abc31b8bf487c3000403283b9167a11a2054c0a90036474429440a980360f8424280110daa13a400083eb0dde02a21f5c54507d6151c79e8991131225f44cb85390d02199481d43eb902e207437c86fd0a723a821f0c2ed067a214c188433d8b7a171431a86ab00350bb6357801b800201941dc83430b420f8435b848d0bf60bb400d86f106790f86176801b068616840008065077217342de83e1219e29fc0419197091a117c28843e186860a2436a82ed00360cf603283b90b9a16f4545858885db0bb41a185a10c5a475a176c343061e0d0c2d0857f00020bb4144800100ca0ee459e83ea85db151436a89870d76263200dc3430512006c0008065077217ea00dc52900360d0c2d086b70919006e1a185a10c5e006a172c08b01cb01941dc85cd0b7a162200dc5cf0a520d0c2d085450b7a152c00d82af1181006e29483430b4215142a588c108ce0d0c29482ed0a82168400085cf0b7a0aac12d801b01ca2e441248b8c81cb13dc3bf80e50e75006e13f82ed016e0d0c08485a100021a5c032803900362e445c6833d05ca1d9c15a8f3112d201245c5401b816e019401c84f723821cec00d8163012a02cc3a383e102064e8a39dcb5d0a6e2d7a2a0cffd0a53192c32c86510daa150429844b3971214a425989f68bf72cf4288d1b707d514060008468874701942a28b05175a0e8c60544ff811e2e340788afa88d301942a291c888cf00044a443eb80ca15144aa897087c32c6c594853716550bee03283b90b7a152c12c908a85db023c5cc80f91719058639d8a80821305842338b9a8207) (ReplayFast.packedGroup 6 0x414a35dc4df09611ade34783951ef115a6026804f119e15a42b046b18eda213a34dc1db037e215a335c06f00a601cc1a3850d081215dc4788bdb11cd1776029804f00de01cc28684df009a489c2ee88fb09e223d22eeca2709d624222aac89f09d6229a1f1c5fd0f19091e5778ca6832317748069134805f395c0c8818f086a1b0430385e3048211542aa827907c6159c5c382468047008c014802d005e09f41ff418183020772334c4f11f9e1ef479187ad0f8e48d487a465d8bea090413888fe8a2318141d145078bd21b04288850688c33d948474355886200942d780b508c1045e4a9894706aa24ea04cc099022d196e69d81b31b410ffe35e85e507fd16860df877f0b4119666aa8d67035606b46788c750efe0a640df46558556134c95246518a3a0652325c2bf1e0d07e68e2801116e90156080805508e2179c0fc4647889e14ba322c51f0a65107e207874f0ae6107a101c165040501ae126806a876300a41d88b068c8717a428845758aea32c231fca7714ce265453545b78a6e38322afc5e507e900660be801910fe18fc3218ef124d616dc2d8855e8c8305f48d8463789a241ac475406180c23eb425a92268c630044965460f8c2a183c75c4347809e0d1a311cc8118ea06dc64f461f82220c3a309c24f11510ae634382b88bab097c52f44bd89d61752079c4bd00a603ca2fdc1cb2585176e25187da8aaf412c2ab80e28bab3bc437e87b1236214ec29c88b50fd1173e0b5830e8b9b187412045c59ede00ea2dec6811db612947654105820a260433e89988b5f09c43fd41b599b636fc0da8d788b4333ec65781b519e1164e32f916082bb1b1449e815d149d16260fb80d913a5161e28e823e848717a412145678ee2286c0184557814209022a7c253151d152e3bf81be8a9302749214547837e249221ec51f1dc610f219dd2cd03d50b063e582c084930924837833a8a8b3f6c16a84668a8314744b0452982023fd2000c0011495144600088c687f300041fc44498002112226ac00109a90a9e00082a688b3000422c450780021c32280c001124d13fe000897487bf00041ef44fd8002221227cc0010f7113de00088be87f700041fd44e980021efa152c0010549139e000866a89bb00049d644618002118226dc0011795132e0008aac896700045e844a9800247ca24dc001257112460008b72891f00049ac444b8002112a151c00105451236000893888df00044af44698002281a233c0011185118e0008918833300040cc445f800216ba22dc0010aad1156000871c88a7000494b44398002269221bc0010c81109e00084a88427000410941118002044220ec0010c89106e0009236882b000473d42b980020ae2061c0010185100e0008f76880300048bb43ff800221921fac0011e510fae0008e9c87c3000492043cd8002184a1dfc00125b10e8e0008e9a86f3000493b437580023c6a183c001060d0d3e000923e867b0004364433980021c3a04cc00101310cc6000846e860b000490e42ff8002472a17dc0011f050bb6000830485cb00048ec42db800246ea160c0010c3d0afe00084da8557000489742a9800236da14fc00122a50a66000912c85170004899428980024412140c001069d0986000873e84bb000422a425b8002392a08fc001023d095e0008eba8487000475242418002175211fc0010cb508ee0a387b28443088431787b684731fd42c242278db63cf4340897c84470f646d6421fa2520ada0f5c029005e10e43a9417982f221ac4d340bd95be02f20e1d189133d02fe1ae8cd2817b47a405e80bf037e009403e814a835f266c1ba89c482e70e3450a4161847a090c6e1415f805601020aec17b1209055646f8cfa827f3b0400080ff057d04f68348dba821303244a941058cf221f2081c28b19f5039e07385671aaa070c66040e78ace3692072c435086e1d4a064c925071624ea063c00123e102e600093ae816f00048ac408f800214748a9408d809a25fa045c19d0b0d00e6329803880ef194c311406582be2942031c15f09f10146028842680bf055409e4045881e191a01cc4af1045006e33483cc8013091434d4001988600240008a6d00a6013c32886590a8a151c32e8b612332242448189070b023122004c03900121d2c01c863300720114045822700360c3401c8045011600240b6808d216a26c42974045807218cc01c801b0172002402285450a960aac00d830c808b475c00086510b8a1bcc3748317008a14646044045860604fc14f401b807200243a580390c6600042e286d50de62cfc000803900120c0402f854b0a8e19442e280b923ae2a9436a86f30dd20b0411f80c910aa173432c829d0a6214ac27e89af01ce0114261801a80bf18bc01cc009007227342de805f04ae00e601c80630116002403283b90a8a16f42a580b9018e275c27f86d5016e0c0c8458ea9021208e403b8829011d01de03b8064818f00e44ae40b98012000432886590a062b94206877f09cd00e60048001051200240318299000218b42a284ff0ca2022c2a5848f02e6019401c865923ae2a940648709105e1b8c26e803b251a2f9c61a8c3d177a05848cc8402811b00242e686590481018e004808d139a0234031864b1362087a05bc5cf0b7a0abc0ae408f80ca00e46248bf9067230f2046c0630b9e16f404782af011a002400080650b8a)) (q (ReplayFast.packedGroup 6 0x173a07bc1191af2119c0e88dbf023235e423391e901f6441c38981d9258611cc8ee842b188a4a1c00985f5033a11f414a84cb09b60bec91680f702a207ec191823f023e04441d786ba82a32df418a8d0081ef046423991dd220e47a42fa8c4508fa136c21580fb099648b414a82fb053a1ff46bc819d08ce07440ec822503f6208468289d90fe6338c11e83f702a203da0fdc1d9060217141978a230bda1a240fd447d9af2046423381d1176511ce08c8d79073a119e14c86c30d8205e2198c2c31d8104666bc8119175d0ac623984670ad20cc20fdc16f0a11046608c88fd01fa05ac0e881fa848b3ef41fd41538c9e195c270411991fa04640b5847c823323f4585830119260c242b382450efe0ac408c81528acf35f40cf8c8482a7319c0cf8d28823304640a9872c821f38040878e0e896b12d42208a54822b04540d191228567103428240f78232011c0d980f705651306036930a87b710e41ed929e8143028429543e98ace098c9d343b392c243dc10084c103ee0ecc1f44361895e00c20e1c8a303850af61be92b0824f049c01842078d72081a062c66906fa0d84958801314f6179436b865d02ee061429780c5070a4b048c482530e0a06242ca82bd0bfe0d4453c42bd94420af451240c580260df42f286d706c21974297866914f619ac009837d001e206c3ef8177018a127c362818525621af4960918903861c140c487230afe16541eb874f0fde192c568466b87260d8232ec37d06ca0d864a186f10cd229ec35e8a7d03fe46946df852f0cd626dc505865d256a0e341a783611b4919ae35e8275069e197654189b70cba299a334c6ed150d0bb63f28dbe8313062417687048cbb05ec1f145ed83a21f422eece571cda1b44369848e8bb3197c278902a8a9706946d044f3976a152c5d842df8c4a13cc16f45b7860a20920b8c1710ede3d4407e91e71351018e29b80628b5f05542ba441182aa104208dc11b1f1a271a2cfca7b144e2a6a254c013251a480c254403d807a365a2bbc33f043a0c322bac69509190e5e2518679144e0e5c3318a2b0fb61ba44498897047112462e586e71cd107a6080849081273c84256809303d113060a492ec81df03bc6c780f119010a7e0e98121053e130401c814b00fa22aa2b4c5cb0b86040412d4469895e28b20b4c01102d211a22b3c5ff0ef515969888ffc851301b414442298cbe08a2017c5030fa1005e00b802e8ac3005c32e4507802e141a1aac01706a90ffe00b83fe8aab005c2d74515802e159a19dc017067507ae00b81ea81cb005c07241c3802e070a097c017025d0a3e00b828e8a1b005c2cf4219802e086224cc01709310bc600b82f088df005c23743bb802e0eea285c0170e81130600b84c089bf005c3c84093802e024a241c01710d9115e00b871e85bb005c16e444b802e219a21ec0170bd910a600b884887b7005c35043a3802e20fa1a3c01710790bb600b88268073005c01c421f802e207a0f4c0171005071600b91028373005c3e7418d802e1eea0adc0170f69055600b87ae817f005c3cb4089802e1e2a039c0170f0101c600b877080df005c3b4406d802e1d7a030c0170ea500c600b803080a7005c044404f802e21a41d1404d959a37ea01ec5b71c15008671385371c49007e324813c803b46c428a842314ad005e3418017003e0074010821f007a0654026876d25420e14457908311210136010803d003a007c0ca92a1004200f41c2821f02ee005c45783db113100f601e8053009a181c21a8482807b00f4027882b14fe0bb41bf87730aaa0d1a01ec82b00da29fc039806f00e210a436491e5009e1b0410f8021002e014c02680bf007a1e2444a861b089500f6415806d14fe013c10f8021002e014c026924d08ae15847d681ab007a0184552857706fd018653f8053009a17742bb877300c2227a05fc82b10a2238c43a818d03d2221a027c21f0042005c415804d009e25ec28f856502b6493453f8155017e23a447181e7208619ac47240bf9056007c00e81b10326014c026804f0aea15842b481b9035602fa0adc01f00de04cc415801f003a06c40c9804d009e056c0aa88eb03520d740e243479b7627d468e421f843e236a010c04d009e076c010421f80de01b41028777068e1bbc3458053009a013c10f81db037e1a6c4de885d10be13c495488510aa21ac43348858843f087c742884c86ff00ec4de421f803e00740d886b70325005e469801f043e007400b819300da01bc0fd8021809a013c0df884c802f005c0108683105614b453f801d00da1c1a176c06f00a6013c03985770a1a137a010c01704261a0c37892a1003a1c4c00b821f0d7a01bc01080730a1600ec3e886fb07f60e7413e4017843e01bc036804d009e01c4039801705d90c66302824085db1a0c0ed421f843e1a0c1c992a0843f179448b821f23ca0dfc2968faa843f1c241be806d00de07ec00985e5122e1af400f82ed0bb2087c34e826f271e0dd4961861d087a10e2176c37d00da20ac03781fb003e00740ca8133056d087e48b837d00261af4415801f0bb229fc34e821f061e147418c82ec8e1301b4415806f03f60074960878f14fe23b2383c0bb11d90dfe037806d00e201cc21489fd06fe0da237dc06d00e610d4217849c8dd32b0c29c469b809a013c34d46e39d161b6a364c26b05de18247db46c58d02) (ReplayFast.packedGroup 6 0x191410c410786861bbc24c86f102ea0c3c114810b020e08640748243229614ca121c6f1251a092c51d855c845305d426f930e82eb08a47fe8229061e05d43ee422982de1f7434486c3022108960b78218843f0cfc1a08052832317fc2fb8935076625320b1c047006a201a094c17b0cb102fe2518a2b0fea1e7c3318a270f4a3dec09484bb049a0bf48914019842600ea007c0190dde02fc4e08017138a003c4d989b7138e163480e40bf803226f400b89c5001e26cc4db8409240215744df83c1017e06444da40bf8032003c20492010aba26fc2cc89bd136e005c4e289b321661e9c4dc401982c6005c4de89c5001e26cc4db8019136a270c2ec89b920f620147918fa30a1626ea00cc00f136626dc00c83c1137e270c05f89b9043e19ec9b689c0817f058c00789b3002e27144e1907b100a3c8c7e780bf1375087e4e189bd002e003c4d989c520f6202c3e289b71ef615fc00c83c1137e0ee40098e7e82c7005c3794019801e26cc4de8017138a270c83d880b0f46296c4db866703221e6425b89b51372128c9bd89ba802f26f400789b3136e249435e81ff002e26e42758019137614bc8038e43137e140c35286a908b6160c5d88413207e12ca00cc019136e005c4dc84eb03fe003c49286bd043e181c37885031b76390c36a86d102c6387417f81ad00fa10746534019802e07fc49286530bca087c00c84350c0e28b41fb8523023a1a240b1c9b7137213ac2818d1d1b761b542be4019936e005c4dc84eb124a003c4d9821f06ea28b44cd8adf01561bc42818ca6802f1a5400b800f1366087c2538a2d0bca1af430383e104aa27044db86f1138619bc4df86710449005e37689c703fe003c4d989b7124a212c42389bb0a5e128c7cb86f11b7e1ef44e181ed03de1f1433c889b0f4a3dec24487c0801f003c00c801701ef17c42968916802f058c4e38019001e26f44db89c5124a005c4da85fd01ee26e425393850452201472786db0cee0ce2114c9c50cce421c85587e713360db46fa89be81ef199c82186811fae13dc40b87e30df206ac85540178032003c07b842f08a6005c40a40f7803210bc00786c30c0e124c12184531f62205407b871a82c745e40074019936e003c00c816322f226ec4e38229136a0b8c37889c485c73e8c778887f070a203c33388d7210e0db4824899a8453271c37889c5206a19fc40989c082c726dc4dd84a3137a003c21f884b108e270c52d866322f2271c33c87db0dd228ac5148238803326dc00791790799003e4de843f136e212c423800f0c0a00644dc84eb0dda271433386ef1386140c33e868f02c626ec80782291ffe15fc3d587c90fee43d4740858507ae0f642bc89c082c726f44dc84eb0a220a0425784ad0aaa058c1c18e1c8033003c376800f0c0a269c4db89c50cce00642178e55067a4dc40bb83850a95006600792cf001e26ec4db89a7133a09a44e286670c0a391c1c28754801f26dc4e383c30032271410989bb094640d47ff90510cfe205c4e189c1001e0b8c1d74019938e0e9c4de843f1376128c4d3892502f2006428983af1de2207479e89c10de23c7c1cb89c2878726dc4de89b9138e1a041e683c3138a199c27b85090f321bcc3d683b91d2615741eb89bf0812175c0b189c10bee11b21e6c9b9138e26f44dd8473155e0f5c1ad89b48787271c34089a7136e14b437883c31032436479e8fd7133a27044da83eb264a1c0a1e1c9c3137a1a0425087c5207a3a8c4e085811d6226fa19ec26704d2266c1e6899c843f26d437886ed138e26dc4e189bd14b60c743b589b3103214b421787ad270a148c4dc86530e92097c4e040bf8dda10d436089c3138a197c4db850b137213ec33e80bf0a56141c326899b137a177c8438593101615fc3d18799077239fc4df8aab13660cf41e140bf8c0a391c4db84350c0a158410f8243017e0d7449289b31336026c0d785e3015626fc00a86728ac30e140bb89c50cbe269c1cf899d04d2152e31589248a17129c14045099016206481c44f78f3e1e8c727880b2071100e06c80d504f90b167c990f1058a17a4201417382e62aea074c26f271d003600180e9122606b46478c65189e003464444e19c22380c6a58def16d233721bbc5350431044e089837689bb02744bd44db924a065c0df44cba31216d218cc6bf063106760d88b310cb216840ce854a804300846d24377a0fe0dda11dc02500561a5411d43a9859e2dc21b8c26706e205fc36783a906b23bc431d880f0e3112fe0bf90d70d9e201479183a888fb1a042528a2b100a1b342d485ab1f2911ce27586811d2616f43d585b10fc1113622684be88cf004c172830e88bf0384303825a87e739147008dbf1c1e0fcc07a8b4e876f12b41db443785ba16221fbc74509b90ec606f8b9682f305e44c5421585ba08521d7c6d9023502661f080988647195c2b042fb8d8622ca14ec5d10ad10a560e98ff282531ae409442258e8a10da0fdc45f09ed054616e850a8233462495989d4821f004c360828b061d03de2f1841b1ae9037e06f8119188a0a6206fc11901ee441c0a887130ffa1dfc06f88a90de503de07b8e2901ee077408c910702a20a7407d91171af2043c6a441d1891a13e40aa417187560ec20a8c15104061dfc592415181ee0464883815105322bbc92f8a7502e2277a0a8c11901ee03ec0ee8205222e)))) (q (q (q (ReplayFast.packedGroup 6 0x14b421a85f307022a8c07280c7021e0a3c0598a10801b00ec36a87eb025a079401d8625002606c429684350d7a006c36986070c32090424d82130a061924485851d0316061c2008961041a008c19e85770aaa00546d783b707ba087c0299293028210e419481d70019006e3f5812d03ca00ec21a86bd0da6181c120801b00464bbc0978099092a1d6425681e080471fac4878023004e082c41d91430625008e3f58023086a18643038403074611fc0ed8495007e062200dc43500761b4c35e86ed0c0e18643f580130a5a1e1455186430a0e0cf449a83a302ee100400a83b708660f7416f821f252608444a9893b127e250c4a58263003504b6096827d0426140c16f8dba84fb00ec37684350c32081488b816b04f904b610983370c0e10d430c85e50d7a0904146833f030e00ec376812d2242445c13ecb95061d04b601d83370c0e10d430c85e50d7a0904146833f0a3a04b4106d2ef092a078606c848d073a0784193814105e20b5a096c5030bca1af430383e10c4a008c77f827d041a04b41898a3d06da087c24a887a825b1dfc8678937065202140eb83ed02590cfe01d84350d7a395451681eb0ca61d641a4809f09da31bc205847e851b10d42f286bd0c0e090419b803b013618642968099121e0cfc51686530ada0da4013809f051a4654890911715890a360ed877f05190da635e83499dfe1b54061433f8d7a150401d433780761bb429684350d7a17cc1c08aa30c0e190c2748507051e14740c3833d002a0cdc1f283ba867b419c3db862d0f510cde30385f30d7a186424d864307022a8c31281b1002a10cc1dd850307ba15dc10f830d061e36bc2d3843922421dfc39480670c92003201dc6ed00750be64588713002625144a9893b1262032434086df04ce205c732877506da4b4a01dc8b1086a148c25786530a4e39b435e833708ae00ec0c587130bca181c30c86f107be090428182f9041a1f442c58495043d0cde19b811b074a38a219bc615086a1794199c5270a4612bc1fb42f9a242445c51e42eb847a155212cc6bd04b104c6240813106d50ba634488b91f4e0b6a172c5030c92390a12dc0c51499096634a85dc848f3cf449a82e11299021e96482f90a1a461c0438a8c807300e42d9852284030ecc4b08201046a192c03b423d80560094182806084771b0c1b485c30b96174c12d847e80f31b2c36686390c7616b403c8358825706fc09540678816019a0d2d1071901058e26985748257076c49241259d0a1bca083c107001d019621380ae806b00d429b8ded1a8e08f409587210ec20ba417582b5050a091a01ac0351c7a35146f5812b047a1c840b1806509de1ab4720404d809a363a086c3050ca20ce2075c7d511ee04340d581a51aa9031e7fe8145028204ca00bc0c7002e008437386090749005e35e87d10daa031c00b825505320e14073800e818f172c3e886d501d60084063836881d7172c3e886d50f25005e063802101d61bac00b40eb8c12046a00bc0c70b961f4436a8e690b6a005c475877f126e182434940178b961b5473486bd053220944d1823b002d031e3e886d50da21af437383330c0e1874304861720160e9412c8097018e065450c812505ca03aa063c7d10da21af405c851d018e005a199c7d10da21af434483050666209404b865109cd0cce35e87d10daa1b44475877f077e1a24784832f05a215c411f83370a3a49d212cc6bd11d61dfc1df92b30c06181c805869111d61dfc34a801684ab1f54485825904a90bee1f088bb04810b8e35281cb8d5e187a085c1ff021647840e588bc8217042c0ff914b1e4a3c541c98365240a462445181c383861c1429783c909810b76513827a8133183421a83df24ce02641f2828e8583289c40c881d0f8a1bf47bd879b0a7214ec202824d09161f3213dc6630cf2128c3d28a2b06660c3c3cf92ea844f46442a18550840f46c422387bc83ef081c4b382dd03ee04144a28227097a2072103ca290c7a081a12cc537034235ca12ac7d509ea3552121ca270bb507ee1b787a083131dfc1874185808614aa0bac43b0061043624281f2820f24bc6da403d807a003434c84e081eb185c3108240803f042c313862d0c6604340838175003e0c3c0c2928d031203ae0078ccd027a291c56586991192231443980f501d506263618fbd02020fd422f4185a2f205d4085810d030a0864249914b0a5d0616958801f061e042c1b2854907264af2075c0eb1981007e00f816d0d86433c1df8ef8803f45e40ba810b021a086408386f30c4e18b4319861b0d860c4c12c81fb05f6007c8a582430a5e06148bc81750216043410c862d0d8606242244243a24a191c845401f8c4e186c18986c303f645e408386f30216007c77c828d03d20c5c2a3401fa2f205d4085810d020e1bcc490801f002e189200fcfbd0abe2e1a00bc01f002d042e08589cd222e0c3a0c4c27904de0622098c27b0061043600986c304a60d1c2ba80b924f20da403983fa820f05d4009810706921bbc086862d259504360ba810706920c3c0b586f102620432114c0130c5a3c22098c49306ed04360838349061e04c41868175021a085c30d846f0fe10436316816b01061b0c31387f10432112422782792115041e0ba81070b4a4c3a083c1071ffa1a1c36182da820f126437881750d861bbc083810d0f960b0473483691396) (ReplayFast.packedGroup 6 0x1ae34b86250cf2003451c82431469007601d869700d6021c99f801702fa20e40ff81e50d2e189444e83e307d2022400e8f230f8e14ec29e84f1090a283421b8a68811307fc41c82151415021e01d8017000200341d68089001a021a044c697267d01ae01d80170d2e0004006806b075a4cfc043ca7b144e1bfa035c01702fa07fc0f2803b0d2e189444e83e907c6282c98d8a66807700ec37886ed157500ee3788aa5001a2a6c36c803b002e01ac1b6836f1482021c0ff800f03ce05ec0448385132a0312044ce5f02e63692043c017007601ac1b78a41057a28542ff836d001a2a6c0448017007601ac1b78393148101ae552800d1536005c04382ed03ce003c0358a4106fa0af450a83930bfe022677c817706a2153a043c1ff00d6290403ac37d021501ae0068a9b002e1af40be83d507d22acc1d98a1480771bc400089fa802f005c0008930802f250c378806b128a023c4a78013007601d435e8087124a005c044837d05ba25ac1a3834e811302441b682dd12a5005e03a894f011e021c513800d0d7a1a340448197128205e421586111aee1ccc08891c50eb6005a048c00d022d021e35e894f0aea12ac0a482530d2a06c4513806b001a021c1968181060e4cfc68e87ed1a8d021e4a782530026289c03a85f100021af41ce809108560d3c80f8fb106b60f2c04d86190daa035426a80871dfe0a1a048c941011f253c01d8fa31de220743b586ed12a5022634680130be21af41be88b109220ce40ad808926a612ac17d4075807601d449d806b128a099c4a486ed127e178425186bd12a602447cb8385071203247788ed1126a064440e834309ca07da03ac00d0a5e22c2037c5971ded01ae03586f1129d01ae37689530d0200344a3894909e2250c13d80bf06fa24ea021c17706fa004c000800d04b6081c382403f8562151201dc00d128d0006378800080731af423340238b9a0aba000c001001a4dba000c381004600040068625007207940858649007600fc53d8a9b0dda3e6454f8a05141d00fe0be933d14f23fb4320403b8c92003451a8a41147209ec3768a448073189400086490c4a008c01c81e7001e0004281800d1c3a06840d581ad1aee3474653879d0e2d00e60009182805f077400740238e260e04110800d128e00044a786ed020a0b7c1c08949087e008c13d8952804725b4418883312ee25cc2528aaf0dd21f6c3308a2b047100062f986bd00460004120827104da16ba000c3810e261af400085750d2a13e40aa80b50c3a16ea011c6950e26003401186bd07020742011c4310a5d008601381d0803318ec17e8f450d3e04e4035872a801b1bc4006401593da294c0558ca8801b00bc00c8023002a003435e82130042225c4498a7314ce29a433c89410072294c160878321b20ecc5044039842600ea010c0190046084c3248039004227ec1e9803b13d500860118019042600e401086490a061c4c1c0852d1c3a00fc52a83d3150500fe01f8a6107a22a3a01fc76b07a6164440c872714ad00860118019001a0084934893080730064011800d007200ee29682e5003100e63248021088a298452a8a570ed620643d6903d0ba900be01180390de2290433c800d146617f400c8a35063a289c89c8a310dc60794242802e80731fac00a40238046006600c80148047008c4a98015001a25044a186eb129e289c9a682810426182c35a89450a064aa44a6402f8a5a0e9c017402380460e9c29686f105c9008e3768a87001a29dc532848704262a4c21084eb1562008c22289fe80471bc43db85030c5a38f200ac6f10c4a005400682130dda192428181ff001e36ec4e481e7004325044a78943063a24fa00ac2130de2189428186490a5a1bc431281ff01ee10bc2f8800f002a18a41998e291b7605dc37381e705f1006e11e824107ee09dc1398060802b003c00a801b070a10a400685e5231201bc1fa900b03fe1bc431282130a0619246dd81bd19b1006e0ff86f10c4a1bb41c2800d0d7a046c19d80130402084c1f88503001e006c0e389c91b7500563788385001a1af4010864d0ca6008c01c85c9002a391c08d403983fe0e143788021004600e436a85268073129c3128503095e1af428e81930fa2028c1fd4023894e189428186530c9a1af4241835f011e07fc29083fb0fa10086010838500460df408d40239c8e172445b4021a59e008c010800e80471b5401c40218de2003435e8961042607fc19d862507e2006c4e48dad0e7a2a4a00dc1ff0716032451f8a33146e2c6411140158ba6172421d9393008612bc11f400d80761b5401d800d086a005400d90cf023a01f4369860707ee115400f901524f5006e21480150efe00340ff86ed08d204cc0b68a2d0ca6006c0e0800e80370e9419782c904620ffa00ac6f1002a00ec00685030da2181c05c8258802b005424b8495002f087c187401580761af400a84a70da2105200acffd0076003400a8bc50c4a005c18781ff0dda10d435e86d30c0e2924120841b0626082c04f872900c2103c28e821f08ce0344010893500ea254a00bc00d03fe23aa00ac00d03fe10d47fe8625002a3ff400681ff0d7a249416f830f068212a409e4015802e11fa006c00d00761af427f84af095a054400a86d506861a2400986bd2152031c30f824b065e17ac2cb821a802b00ec35e800d09fe147425683430d12)) (q (ReplayFast.packedGroup 6 0x429240c980021462063c00116f903160008b44817f000459a40b980022c7a057c001015d02d600084508167000422540ab80021532051c0011f510286000891c813f0004491409b80020e0a04cc00111a102560008a16812300044a8408f800214c2046c001152102260008abc810f00045424083800214ca03acc8118d206cc63a407381e23e12035cb250b6e2bfa02fc0010a69015615b892480872bbc11680fb00a608c4731925f012a052c04680710822145201cd099000224a407381b10532188c01c8ef903821dfc15b80431b4a35ac68786f50e421c4429f827f1019010e0d881088083051c253852b041e061201ec7d901c6129c05040399c26359c0db8da0806f005c01ac0010de500660008019002e1bca00cc68f26fa1afc140860525f20e7c00b85e903fe1894281801905260fe4152844d0fa100660008013042e1a3c14092f9073e1afc302801903fe00742f48035023e0bfc1fb83db031a01f419d845f0a622c2c26d40358d1e005c009821705024be41cf86bf0c0a00640ff85030c4a007410e85e9061e053c18a8037063210e41388039124a0b7c68e8dbb027a38740778dff053a00d201cc2b708022bfa01bcb0100e60b1415b812a803b0c5c946830e8033085c18482a303fe01cc01d8001054214c41ab82e7179d005e13f8343003a085c00b830f06f60a441508297006e053401c84ff007a006402186ef0081010e27f83430d12004c89d8257001a1acc07a803b253d010600083a506f201cc01d83570a6218dc5e74019803a00dc0a08018807b00dc00e81ff02ca00667d3839d0dde006201cc00106861a5c360853117ee2f9458880f1049100de00e8343002e0c3c14b82a105220dec10b88630d1217a400980370d66137c00083430d12004c35985a30dde08a401c86c10a6210b45a48b11187630cc1a284b5183500e600085a30686004c27f80f5007614c4216803880770ed4257817480730ed434484b11f7e095c4fc847a806f000400e8343002e0c3c14b82a1042e087434485e9002607e428284df040a17bc20984170b360bcc576892b006e171c3048535001a08dc0d8832b0b1607641738af102b20fca01bc68922de0cbc020824f05a20bca00bc001003a0c243778217043a0d0c34485e900261dfc197803705fe005c2e886c101020bdc5ba82af0a62071410c4037800205bc01686b30a6a14c41f58978802f1a241a1877f065e00741848217043a17a400982ff09be014c2e385d11e12005c17984090e9900b60b58224803b00041a1868900260c4400e82290d6618bc2cc85a3006e481c7e4802d0ba21b049cc81330a6201f40b84037803a0d0c34480130d66185c2d285990c5e08a41a983110bd21dfc1978daf273200dc27f82db023e090403e88f9253d00de000877f0d8214c438b8c2717ca2eec6198443170230ec5b1803701f2017a00ec34306221a240b782b308120074099877f02bd00761a1831102de1a2408885c70bd20bcc28240198d120d0c19788630bd2004c97e824f12f2180c2048f09002e0c3c2628291052e0e9492a924513ba1234120805500e6076a00bc40d226d0056000880c801b0aac95240018dda00ec34b8625002e007435e8015003200f401c88eb000200342ba8502801b00ec34b8625002a006401e8039003a005c4758001121600ec34b86250d7a15d43244001802e010c00e8001001a1af43298427018614bc3bf825503b6077400f8449059a027c77f403980761a5c0218625002a00f400c801d002e000488389d703b601ac075803909a6140a01cc0430002005400e803d00d6441c01c81de80d700740218001012100f636a8019802e010c00e8001175e02445d8401580761a5c3128017003200742f28001001a1af40bb803d06e6245c25c806b11da0c2408e81990c0e185c30d910f002a3b4c3e883e3079e375c54b406b80024aac91591c50fa100f636a803b0d2e189400b801d00d623ac08e91d10bca005c02181b1003a00ec00686bd219e24dc3bf808300ea3a440cc819b0c12180c30e86170c36027411b803c80eb010c000800d0726007c8c481c280d700ec34b8625003219e400e801700020034955809b2456138c8e2925d0faa07cc1b781ab00d636ec51380c4808700ec34b80170086003c0f386248087007400b8001001e010c6aa84f30daa0bb40ce81a70349010e006801d0efa006401d86970d7a010c009807514f6167c50f8dbb230629ac26a835a80eb000400689f3002e2b7c80d8a58808700340cb8177008600ea00cc01d002e003403a8019077a021c00b807500320ef401d800d153e003c0bd8043913a031200cc0170032007401d8001001a1af44ff8a9f04a615d40a48a45150e127c255826706de05f4513866303020e1417a92df0c7e4b943cf809b08c2299200cc0750076179400c834b06fa02240478a9306c60d9413c8042811f003454f4089801a2a7c00b800f152612942788fee8033007403a8089036200ec00b8001001a023c0f681ef13fe235454f8a45152605f432081fb04ce0dbc252867d09e21f0c3d587f71e9a132487a801906b102468838bc8811f007400b800113fe29141b782ec8113005c00683bd010f065c0ae8d5480eb0e6c01d401d807600741cd801700ea003400e8a9f02fa00ec0f2889d150d01d603a8a45003b00ec00e807503ca) (ReplayFast.packedGroup 6 0x3fdc16385c11aae0d9c06780f0808b0e440248043001a398c645800b008a0a546ab4045809204146c140438406002a006c0490086011400680bd012a355c06c811a808b012c02480431bd211dc04a8d57017a003400580451bca01c46c181cd00a603541c3817f10ed01c6024804300e2378c0228de5009637a423a8477012a355c05e800b036e033c07880d50292006206ac8430712391c43040cf97aa067c0858c8a80e3012402180451bca012c6f48477012a355c05e800b069a014c6c181a101e1014e50181cd108a0e34723888c808b0124021800b03b202546ab80bd001a046a021c00b0642002c02180d9019e0354022927300a501161278141028a0112029c0bd0086036406780d50016004c0a0814502920114030804301b202f404a800d0096388c6b5841f1d7e232c2b1890d111605f441b40518636002a004cd6f1c1234540048dd2808b08bc11980f300a601c420c80508087002c18d8043251a011418841298092012c430856f10b5011600680bd008a046e44188ad02fe003a06bc4d1003101160058043064e43bc05e8095009635ac6b78b8508ee11c402280d70586046a06bc63524aa290a021c04300cb002c26c89dd0ae9010e005831b064e043c0a1804300ca02540258d6f1c4637e465180d7004e44ac104939701b636b46e98101036e0a0c3a8884081af012c00583271c4643bc05e812902aa035c08d4129809630ac2ba40fd8092012c51f856f111902f604a90cd001602f4190812901fa473a094c00b017a076457780950092360c64580491aae04160cf8828817b025400580bd01fa07342dc80da817b025405e81050d86002c414847508ee08ac085c2a7220d041604a834b0016012c6b78e23020a042c6d680f12582032a085c0fd039a1b741b540f180ae01640db80f0820b012c04a8d6f0696002c02b805906d609bc14e81b1039a36b406580f19b7a3cd40f840cb833e441c65140bd812a02f42388ef9009601246f48321001502f604a800d115a02f41b286c3109604a441440bd812a002c07e81cd219a08ea04ac00d0016074c04a40b5813a04840e991890a2a42fc03e92b311550036109800c80ef0a540054061910621c41c488d8801b00340058077064e0c6c360877f00c20a6405a829500260a7a05ac6c1090628b400c864d08c61342030c4350efe074c06a806104120c4203bc00d086a002c024804b1bd211c46f580b51bc601dc0e981cd03c6355c6c181a1003102d6024804b1bd211c46f5800d08ee10d4360800b0efe01dc0e981cd019e078c9798d83003211644c940778092002c3bf8d030d8201dc14c852b19162ae48888d831bda14dc0d48948801b1b04005804900960764109928d062e0c941908d031bd211c46f580b507222bbc645830f06ba004c6ab8203001a068c6c181051bd902d600581d904260c84360800b251a0124681829900320a5464581a31aad01ce22088dc806703c4142803300e5025604e8f1681131a2401a40738e0201cc3a187d2810f0e4c2b2406d895601b419140198032251203cc91510f20e244444065866203fc161825107ce2dc2027c36d036207fc027808f00ca01e4865808f036207fc6df80a313920c2c370894280f306c40ff84f280cb023c0d884f31291013e0d881ff25861b0c009807901560194312848301a206e40448653085e013c301834301ea1acc0b481f9223206fc1d4832e80cb021c032807903ce02ac1b68483072a2a1c82b8a92811306c402f80bd0215021e03280130d8602d4044406580f2079c05580cb012a01940434095871a433404a40cb83ce4b0c00980cb21da201472790ad042604b482190cd141504b68668a0c819727bc820904313f60ae44f84079a5860db406590cd00f224d2065c6c30026254c05ac68f047e12bc2568395026101e604890ad102e1be485590eb1265006605a894900f2006404886ef129e197c27880cb002a24c4800880b0d1e0e7c3d687c521de3d144a0857f21ee253412f8942819702441f5826b127e13a42ec894080f300640488e85124a24ec4a3817923620dc47788931101e0bbc826807912960db41e240199d0a130c49a80cb128e249449d838704d2024435f8e5106da005434780190185032e26180cb0dde140a065c93b126a3a144a4892503fe0e1c30286bf0dde253c2788e271b761b940968435025e0ccc06582810a3a2592065c43504820cec22f81e9019603ec136808c825f17a431380fa825b13c449a8091124a25042ec9351127e179c2ab412b8bd21afc1758318816b00d4054c6890152026c00a8ffd0eae3ff41a1855d023e223c0888213025502a604886ef025a0db405a80372152218c4a582130422175c33289470d8e3bbc8588805128215fc72790b3015104b6377812d006e084c04789490686004411480130c6216643e88343002607fc9748f6f049e22a44ee828a825b2524377812d0d4e18b435580371ffa084c04787ff02560a2a096c6ef006e4c3c10981cb0257023c603406f8cda01ba092c2650cea0aea08fc66d0b3a3c22085c0df02160b9a08bc5fb2581043e0a3832c80034744000410b8efe04d2084cb4306fd041629b894881f7026c00a87d481f3196c6b3408d8d820d842464065a0b60232000c00100c903de000812481df000457b40eb800206ba073c00113d10396000845c81a3))) (q (q (ReplayFast.packedGroup 6 0x4c4c93c80e700361eca012c03d03fe01042538025261d010601e8687001e49e404184dd0f6500f68bc8034801b4a0c006402f838200ba01cc1970e8a1934329851d00d500ce007829905ce001c15b402b8d1e0222014c6c30726073c27f400986ba0022013c04f1df100963518338803717d400d401f868608a200dc02906a900363088226800f02bc32b81b1053203bc00381c1251a1342003c1b100be02bc32b808f085e07ac25786530c9a0034003801b04821b9c1d2401b8aaa026a006c05f0bea026a002c29901f2001415b4009809e10a2003c2d50035001614c836d000a1c94004877f000e02e403a81ad13a1001e214808e800b0db404e811d0326007c04e811d03261c941b680071cbe0012003c09d023a001c85b80da800f1c9414c813b01da0db404e811d032603a400488a10a3a474400380470efe0ad495682cf01d60324009810d03ce013401a8697126e13f4342800315ce36c403d876280131c941b6829916162d0404e811d0062064c265813b01d200248e887d101910026392836d05322c2c04e811d168200c40c982790489001e392877f053231a40d68d2a800b2bbc003856b00fe040407f800f0072402c0028e690232172c05a4005a2be00e404e80e923120d2c0028e690b96174c05a84790012003418188eb020600943eb8952804b327c6d28df71a7e055c1428112801b002401c8313078e04744f289ff006214541c68f63075627c464f8da51bee389469f8dd11c4204dc0d6816107fa00ca003c0070072003a003c00715de402c96a811d001a23ac00c400d80561a541f38516801334ec70981bb1b41001e577829500721dfc02a40058016003401e8005000e014c870904b06420dac00485c7181e24a406a8844801300f40058005001a001c19080e3004e038403f82372236412c029836b0fb2012c004802509b201e47114025807a0014006800701c6009c070807f12c208da004c03d00160014006800706423f6c8708053020e1f64004804b0a6e01946d64007807a002c1938231000e00940aa833900ee001c005803d064e08c4012815500860b3c0878005028601149678235219a0104024812901fa0e2c0bf891080932e1400982a8804b010c01e82cf00160c9c003810f098601149678235001200340028e6300ba016c02580c1005202740988041004a48bc09480fd071623cc04f891f122210942fc817f08d635746bd87950e2a02c2012c00b00b6012c6518e091ade04543bf8d14800f00f411a800b008600340028e63000e016c025928d009200a4012809d07e245a42688d1522463822024c00b000a4a340068e6301ba4e0c03e90bf219a035a022c03d046a0b3c002800d0096388c02283ef07e2020494e4045807a012c1678e23181e002c26c85748087014401e40098026001401e800d0016012c190831b064e010c00487d9046a154c57c8c3f0919010e0098c2b1c6e095c0b192a48013135c61f82be800b010c066803d05860ad400581cd00ae0164025831b028208b40028dad1b1e365c4d087471b7601246e04005801600f402182350292033406982d3059600340028009205a39240338b070a0202ea004c005001600f4021831b046205140a080cd01a60b4c16581d3009630ac6b791e904c20a2412e843d01963aa44e78008800b002c01e831b03a606c402b805900b6012c0028d6f194638240cf81f10e721d9419a40058362002c0e981d90086033401e831b028208b41618045046a052419382b5001a26843a3855300c235740028c9480c306c40308005170a1232030c05700b2329c6558c9100931a642c74005800a015c02c80490096067c75787350e6e1cc43858f7303060e3c26380ad0ade17844778eef01410116005805700b6012c7118d6b193e381c4d08747033e2bcc71386991c55010e00581d903a606c401e800d00ae016c023804b23ba011418d81490086388c6b58c9f1c0e2de42b9819f15e6446c7158871112e229446c86990c021332021c00b008a00348ee81d30086012c6b78ca310e201c41c48e8511b10116006800b03b207340258dad1b4a010e0ec804700960304438889702922de4452911b00c223640f18681099e22b201ec00d0016010c01e81cd21c100f60248d83008a0124005800d0086014c6ab8fdb007a1f62029c1d3201500f60248d83001a010c8ee8c8b033e002c0258de909ae37b42618deb0a6e00f40d88052807b01246c1800d00864774645819f02ee002c060803d179a01245e9805910e2026444b81f5115a18042128124808b0124006804323ba322c005805700b206c40e98d57033e07c439b8f7302920112029c05700ba018a022c049001a010c8ee8c8b009637a4002902d1bce47f46f5896f00d1010e02280490016010c0ec81cd1b06074c6ab800d252a014c0098049009637a48168de71bca06c45ea800b00ae022c4418d03069a378c1d9831f0ab60c2457c91131bba37142b18ded123637ba029c0430016074c94a804903b237940e68d831aae06c402b808b1106340c1a68de306020caa022c00b0292010e02180530092360c0228de5001a398c64580771aae067c5e640538092360c0228de5001a398c645804b1bd2002c1a5827500a60b643078de700e2355c0908529224e37ac2328ded0a6e01ca038c19f01e1014e1a58049008a37945ea800d027e) (ReplayFast.packedGroup 5 0x6c4a3847d06da021a00dc0150052006200ac0090db200d400a8947094e02a43438338802b005412980090036002400780150d86143c33c867f1fc2253c49f894d0bce180c17088130aae24d44a0808f1e31005600480a9129e19e400d400992a6009c00c868d127602a430280090d7e251c4a7802f127e00c400784bf06da0054010806d050100c67428952805f009c054894f12a600244a3893b0c0a108c83d88051e463d0c9a6800e804f45e44a94025a26a250a011c00f215a091a00ec01d25fa0c32006c1970009002e01a800980123a1400240098c0a391c4e580090dde1894006860501661afc3478e85025e002a006c9cb25060034377862500121afc3e886e50046115c009848d0a420fec095820b017e030a011c7d10c4e003c01f897a801b084c37786250012181435f81d502422ae49468317217e021403e92cf1e1a0c8480a802325061f4431686270af60f84006849d0a22155451e4023864a1afc28e848c8017004c24740098dde084c2814005800a002404781791af100264ee8009053203040ff80070efe0014007808f0762252400586770d1e36fc051830b1392006e81a89428017001c4ee877f001203040028299011e0ec44a481ff001e006c00580268037277400d823f0d52432c01a401b93ba002414c80c103fe001c3bf8005001e19343298027011e0ec44a4865500171f44313803e801307fc00781b5000a023a003c005001e07fc0478b42800b002c29584af094e00140a592a5000e0014005852b095e129c0a581670d821dfc0ff81eb00320c3c1888033013603940638291014e00c2003c1670a561b040dc801b00790016002842903fe003c004802e800b002c0ff800f037e14ac25385270d8200640038004803703d489e400b8046006c253800b1ab60a6c01a401b801607fc011801b086a17242e081eb0d82003c01781bf05322d9c2ab82cf004a00ec1cc8035131e13f428d87d1021100ee21d85d30b82026c156927f061200ec093402581f210a48538014804707fc21a800b0156003c0df8b751f71006e21a8fbd0045002e00d877f085e0094109814b003245a403e88f90015009621d8435085e433407181ff001e017c0da4023885e003c3f881fd037e02ac0a5801b82460342005c05f05cd000e1bd803d00061dfc7fe4003803600f40ff86c300061a9435483050016065200dc5e904de1b0c05280970045002e137800f0d8613a4995900b0b0e25ea001c03d03fe1bbc2f4800f0d2e09bc361827f00360864005808f0686063c28f800305f60fec07a80230c06187492f8a4714de2b2c09e8ccd049a101c03d8f6c803700f43618687004a)) (q (ReplayFast.packedGroup 4 0x49bc96685b5032e0a04046851d013a07fc4bd877f0071001e0008005000e002e01e80010016065a006c0010009001e00b800106f6084c00640018002004c003801b0136007c01083a1073a00ac01a8037068600443188f6f02a6166414586128043007c89d80f6803f052474280368037001c8ca88390002045c1c9803d068645bc2ad8fa70392204475b80c5252a12044bc8900800f001c1c981e304a61b0c009801b01ee1a241a180b70aba095c5b6401b800e3a14000803507260dec36182e8800f0004009809b01ee0d0c00b8213029218c49748f6f12f2023c74880df000d00060008ffd01ed00067428001010e00d2000c01b1d0a00d485483430026007c00d8e85004200040b790cf14e9008601a801b00261a241a190a90222007e784801f023e00841a180170dee4ba44bc8f6e804303ec75485c48037006c2df8f47006a0b8c310930e803705ac4e680210efe006a010c34302d6004c01580350d7e0bfa00dc30d1d6e006c01592fc80370c3400d83a1073a00d4015832f049e25e4910401b80560cb200cc00f000a00343a2811d25aa1dfc27f851d12f500560478a74800f076c00340098122006c00a80190012000c00240098036005400c80090046205c37c89310bbe009200dc00900361b6401a401b802a251400480150032) (ReplayFast.packedGroup 3 0x12000400380031ff9000600080048007001c0008003001a00160058004801b026c3618343001a02fc89d88b902d2047a006c04f001d001e0018001001e001c04d830906022204006916f06ba013a006c003000e0c0404d8309110224b401a400780020014005800103fe1a2400381110d821d1400a40078efe0034344800103fe000c3a28007060e159427f824b042600740498018800f04743a28689032e49d495983070e0a1a74987832f0ab201ba001c007000200343a2800309fd001e0088034800700040068003000207fc008800d000e065c01c82130a3a00b4867401180020034003800f0d1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27322 : (runProg 6 (evenMask 217) (s27322,get4 s27322 0) p27322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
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
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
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
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h46 h47 h64 h78 h90 h91 h96 h106 h111 h112 h120 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s27322 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z5184,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1834 4),Z6546,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2822 53),(R (R (R Z7682 u46 46) u47 47) u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4370 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1087,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1087,Z1087⟩,⟨(R Z2028 u111 111),(R (R Z6790 u47 47) u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z367 68),Z4598,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u90 Z1326 90),Z5982,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2278,(R Z7103 u46 46),Z2278,Z2278⟩,Z3351⟩,⟨⟨Z620,(R Z4875 u78 78),Z620,Z620⟩,⟨(R u90 Z1544 90),(R Z6280 u46 46),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2668,Z7418,Z2668,Z2668⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3922 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z908 90),(R Z5268 u106 106),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u53 Z1874 53),Z6630,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u128 (R u120 Z2896 120) 128),(R (R Z7773 u47 47) u111 111),(R u128 (R u120 Z2896 120) 128),(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4433 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1119,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1119,Z1119⟩,⟨(R u57 Z2086 57),(R Z6859 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u65 Z424 65),Z4722,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1384 91),Z6054,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2339,(R Z7184 u46 46),Z2339,Z2339⟩,Z3417⟩,⟨⟨Z655,(R Z4927 u106 106),Z655,Z655⟩,⟨(R u91 Z1598 91),(R (R Z6338 u47 47) u111 111),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u120 Z2705 120),(R (R Z7450 u47 47) u111 111),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3708⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4051,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z5518 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1937,Z6682,Z1937,Z1937⟩,⟨(R u57 Z2922 57),(R (R Z7840 u47 47) u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z281,(R (R Z4449 u32 32) u96 96),Z281,Z281⟩,⟨Z1160,Z5661,Z1160,Z1160⟩,⟨(R Z2162 u46 46),(R (R Z6943 u47 47) u111 111),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u91 Z525 91),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 (R u90 Z1423 90) 91),Z6142,(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7269 u47 47) u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3488⟩,⟨⟨Z717,(R (R Z4986 u32 32) u96 96),Z717,Z717⟩,⟨Z1729,Z6402,Z1729,Z1729⟩,⟨(R u117 Z2740 117),(R (R Z7486 u47 47) u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4119,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1016 68),(R (R Z5595 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1974,(R Z6744 u46 46),Z1974,Z1974⟩,(R u57 Z2948 57)⟩,⟨⟨Z332,Z4494,Z332,Z332⟩,⟨Z1181,(R Z5787 u106 106),Z1181,Z1181⟩,⟨(R Z2238 u111 111),Z7048,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u4 Z566 4),(R (R Z4852 u78 78) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1487,(R Z6218 u46 46),Z1487,Z1487⟩,⟨Z2609,Z7356,Z2609,Z2609⟩,Z3548⟩,⟨⟨(R Z756 u111 111),Z5048,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1797,Z6474,Z1797,Z1797⟩,⟨(R u53 Z2763 53),Z7592,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3875,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z840 65),(R (R Z5236 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),(R (R Z6558 u47 47) u111 111),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z7715 u47 47) u111 111),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4395 u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1101,(R (R Z5617 u32 32) u96 96),Z1101,Z1101⟩,⟨Z2041,Z6813,Z2041,Z2041⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u68 Z377 68),Z4612,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u90 Z1331 90),Z6002,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2292 u106 106),Z7131,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3357⟩,⟨⟨Z639,(R (R Z4884 u78 78) u112 112),Z639,Z639⟩,⟨Z1568,Z6294,Z1568,Z1568⟩,⟨Z2675,Z7428,Z2675,Z2675⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z938 u27 27),Z5283,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u53 Z1891 53),(R (R Z6642 u47 47) u111 111),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u128 (R u120 Z2900 120) 128),(R (R (R Z7791 u46 46) u47 47) u111 111),(R u128 (R u120 Z2900 120) 128),(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨Z228,(R (R Z4437 u32 32) u96 96),Z228,Z228⟩,⟨Z1123,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1123,Z1123⟩,⟨(R u121 Z2123 121),(R (R (R Z6878 u46 46) u47 47) u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u128 Z3090 128)⟩,⟨⟨Z440,(R Z4743 u78 78),Z440,Z440⟩,⟨(R u91 (R Z1388 u89 89) 91),Z6078,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2346,(R Z7198 u46 46),Z2346,Z2346⟩,Z3425⟩,⟨⟨Z663,Z4968,Z663,Z663⟩,⟨(R u1 Z1668 1),Z6354,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u53 Z2721 53),(R Z7464 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3716⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4070 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z987 4),Z5539,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1952,(R (R Z6702 u47 47) u111 111),Z1952,Z1952⟩,(R u121 Z2931 121)⟩,⟨⟨Z310,(R (R Z4459 u32 32) u96 96),Z310,Z310⟩,⟨Z1166,(R Z5718 u112 112),Z1166,Z1166⟩,⟨(R Z2212 u47 47),Z6977,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u91 Z538 91),(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u90 Z1436 90),(R Z6156 u46 46),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z7287 u46 46) u47 47) u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3495⟩,⟨⟨Z732,Z4997,Z732,Z732⟩,⟨Z1744,Z6418,Z1744,Z1744⟩,⟨(R u117 Z2744 117),(R (R Z7509 u47 47) u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4167,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1038 53),(R (R Z5599 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1984,(R (R Z6761 u47 47) u111 111),Z1984,Z1984⟩,(R u57 Z2954 57)⟩,⟨⟨(R u4 Z339 4),(R Z4528 u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5815,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2242,Z7055,Z2242,Z2242⟩,(R Z3263 u111 111)⟩,⟨⟨(R u68 Z581 68),(R Z4857 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1498 u89 89),Z6226,(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨Z2623,(R Z7366 u46 46),Z2623,Z2623⟩,Z3586⟩,⟨⟨Z765,(R (R Z5102 u32 32) u96 96),Z765,Z765⟩,⟨Z1813,Z6486,Z1813,Z1813⟩,⟨(R u120 (R u117 Z2783 117) 120),(R (R Z7615 u47 47) u111 111),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R (R (R Z5240 u32 32) u96 96) u112 112),Z864,Z864⟩,⟨(R u68 Z1857 68),Z6594,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2846 117),(R (R Z7730 u47 47) u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4424 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1107,(R (R Z5623 u32 32) u96 96),Z1107,Z1107⟩,⟨(R Z2056 u56 56),(R (R Z6826 u47 47) u111 111),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u121 Z3039 121)⟩,⟨⟨Z387,Z4647,Z387,Z387⟩,⟨(R u90 (R Z1338 u89 89) 90),(R Z6016 u46 46),(R u90 (R Z1338 u89 89) 90),(R u90 (R Z1338 u89 89) 90)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7148 u46 46),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3376⟩,⟨⟨Z645,(R Z4889 u78 78),Z645,Z645⟩,⟨(R u91 Z1590 91),Z6306,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2691 u56 56),Z7432,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4009 u78 78) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z954 91),(R (R Z5509 u32 32) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1907 117),(R Z6658 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2904 120),(R (R Z7805 u47 47) u111 111),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z254,(R (R (R Z4441 u32 32) u96 96) u112 112),Z254,Z254⟩,⟨Z1127,(R (R Z5642 u32 32) u96 96),Z1127,Z1127⟩,⟨(R Z2131 u106 106),(R (R Z6914 u47 47) u111 111),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3098⟩,⟨⟨(R u90 Z469 90),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R (R Z6092 u47 47) u111 111),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R Z7235 u47 47) u111 111),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,Z3441⟩,⟨⟨Z705,Z4978,Z705,Z705⟩,⟨(R u65 Z1698 65),Z6370,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2728 53),Z7474,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4080,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),Z5578,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1963,(R Z6727 u46 46),Z1963,Z1963⟩,(R u121 Z2936 121)⟩,⟨⟨Z317,(R (R Z4463 u32 32) u96 96),Z317,Z317⟩,⟨Z1173,(R Z5756 u106 106),Z1173,Z1173⟩,⟨Z2217,(R Z6997 u46 46),Z2217,Z2217⟩,(R u128 Z3196 128)⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1458,Z6174,Z1458,Z1458⟩,⟨Z2581,Z7302,Z2581,Z2581⟩,Z3503⟩,⟨⟨Z739,(R Z5012 u106 106),Z739,Z739⟩,⟨(R Z1762 u106 106),(R Z6434 u46 46),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2750 117),(R (R Z7536 u47 47) u111 111),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4203 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),(R (R Z5603 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2010,Z6774,Z2010,Z2010⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z346 4),Z4536,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u120 Z1215 120),(R Z5851 u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2248,(R (R Z7065 u47 47) u111 111),Z2248,Z2248⟩,(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4861 u78 78) u106 106) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1509,Z6246,Z1509,Z1509⟩,⟨Z2646,(R Z7384 u46 46),Z2646,Z2646⟩,Z3595⟩,⟨⟨(R Z779 u32 32),(R (R Z5118 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1817,Z6510,Z1817,Z1817⟩,⟨(R u117 Z2787 117),Z7641,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,(R (R Z5246 u32 32) u96 96),Z897,Z897⟩,⟨(R u68 Z1863 68),(R Z6614 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 Z2891 120),(R (R Z7756 u47 47) u111 111),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4428 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1114,(R (R Z5627 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u120 Z2068 120),Z6843,(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3072⟩,⟨⟨(R u1 Z398 1),Z4682,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1374 91),Z6038,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2321 u47 47),(R (R Z7160 u47 47) u111 111),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3386⟩,⟨⟨(R Z649 u78 78),(R Z4902 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1594,Z6326,Z1594,Z1594⟩,⟨(R u120 Z2697 120),Z7442,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4031 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,(R (R Z5513 u32 32) u96 96),Z970,Z970⟩,⟨(R u117 Z1914 117),(R Z6674 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2917 57),(R (R (R Z7827 u46 46) u47 47) u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4445 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1151,(R (R Z5650 u32 32) u96 96),Z1151,Z1151⟩,⟨(R Z2158 u46 46),Z6935,(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z514 u27 27),(R Z4778 u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R Z1418 u26 26) u27 27),Z6114,(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7253 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3471⟩,⟨⟨Z710,(R (R Z4982 u32 32) u96 96),Z710,Z710⟩,⟨Z1712,(R Z6386 u46 46),Z1712,Z1712⟩,⟨(R u53 Z2736 53),(R Z7479 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4092,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1010 68),(R (R Z5590 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1970,Z6734,Z1970,Z1970⟩,(R u121 Z2942 121)⟩,⟨⟨Z327,(R (R Z4467 u32 32) u96 96),Z327,Z327⟩,⟨Z1177,(R (R Z5768 u106 106) u112 112),Z1177,Z1177⟩,⟨Z2230,(R (R Z7028 u47 47) u111 111),Z2230,Z2230⟩,Z3211⟩,⟨⟨(R u4 Z560 4),(R Z4844 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1472,Z6194,Z1472,Z1472⟩,⟨Z2599,(R Z7339 u46 46),Z2599,Z2599⟩,Z3538⟩,⟨⟨Z748,(R Z5018 u106 106),Z748,Z748⟩,⟨Z1782,Z6450,Z1782,Z1782⟩,⟨(R u53 Z2759 53),Z7567,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4227 u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2024 u111 111),Z6783,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z353 4),(R Z4567 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1229 u96 96),Z5966,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2264,(R Z7078 u46 46),Z2264,Z2264⟩,Z3331⟩,⟨⟨Z602,(R (R Z4869 u78 78) u112 112),Z602,Z602⟩,⟨(R (R Z1526 u26 26) u32 32),Z6266,(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨Z2660,(R (R (R Z7392 u46 46) u47 47) u111 111),Z2660,Z2660⟩,Z3602⟩,⟨⟨(R Z784 u32 32),(R (R Z5122 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1827 4),(R (R Z6522 u47 47) u111 111),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2818 53),(R (R Z7670 u47 47) u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z5222 u32 32) u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u4 Z1836 4),Z6550,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z7685 u47 47) u111 111),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4371 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1088,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1088,Z1088⟩,⟨(R Z2029 u111 111),Z6801,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z371 68),Z4600,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u90 Z1328 90),Z5986,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z7104 u47 47) u111 111),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,Z3352⟩,⟨⟨Z621,(R (R Z4876 u78 78) u112 112),Z621,Z621⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z6282 u47 47) u111 111),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2669,(R (R Z7420 u47 47) u111 111),Z2669,Z2669⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3978 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,(R (R Z5270 u106 106) u112 112),Z913,Z913⟩,⟨(R u53 Z1879 53),Z6634,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2897 120),(R (R Z7779 u47 47) u111 111),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4434 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1120,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1120,Z1120⟩,⟨(R u57 Z2089 57),(R (R Z6866 u47 47) u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u128 Z3083 128)⟩,⟨⟨(R u65 Z428 65),Z4731,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1385 91),Z6058,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2342 u111 111),(R (R Z7185 u47 47) u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3418⟩,⟨⟨Z657,Z4928,Z657,Z657⟩,⟨Z1599,(R (R Z6340 u47 47) u111 111),Z1599,Z1599⟩,⟨(R u120 Z2709 120),(R Z7457 u46 46),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3710⟩⟩,⟨⟨⟨Z88,Z4055,Z88,Z88⟩,⟨(R u4 Z982 4),(R (R Z5519 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1945 u46 46),(R (R (R Z6690 u46 46) u47 47) u111 111),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2928 57),(R (R (R Z7843 u46 46) u47 47) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z301,(R (R Z4450 u32 32) u96 96),Z301,Z301⟩,⟨Z1161,(R (R Z5665 u106 106) u112 112),Z1161,Z1161⟩,⟨Z2189,Z6944,Z2189,Z2189⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u91 Z529 91),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 (R u90 Z1424 90) 91),Z6146,(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7275 u47 47) u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3489⟩,⟨⟨Z719,(R (R Z4988 u32 32) u96 96),Z719,Z719⟩,⟨Z1734,Z6406,Z1734,Z1734⟩,⟨(R u117 Z2741 117),Z7492,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4137 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1023,(R (R Z5596 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1975,(R (R Z6745 u47 47) u111 111),Z1975,Z1975⟩,(R u57 Z2949 57)⟩,⟨⟨Z333,(R Z4516 u106 106),Z333,Z333⟩,⟨Z1182,(R Z5797 u112 112),Z1182,Z1182⟩,⟨Z2239,(R Z7049 u46 46),Z2239,Z2239⟩,(R Z3237 u47 47)⟩,⟨⟨(R u68 Z574 68),(R Z4853 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1495 u89 89),(R Z6220 u46 46),(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨Z2610,Z7357,Z2610,Z2610⟩,Z3550⟩,⟨⟨(R Z757 u111 111),Z5049,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1802,(R Z6478 u46 46),Z1802,Z1802⟩,⟨(R u120 (R u117 Z2780 117) 120),(R (R Z7594 u47 47) u111 111),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3876,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1851 68),Z6562,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2843 117),(R (R Z7720 u47 47) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z175,Z4399,Z175,Z175⟩,⟨Z1103,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1103,Z1103⟩,⟨Z2045,(R (R Z6815 u47 47) u111 111),Z2045,Z2045⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z378 68),(R Z4624 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u90 (R Z1335 u89 89) 90),Z6006,(R u90 (R Z1335 u89 89) 90),(R u90 (R Z1335 u89 89) 90)⟩,⟨(R Z2293 u112 112),(R Z7133 u46 46),(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3359⟩,⟨⟨Z640,(R (R Z4886 u78 78) u112 112),Z640,Z640⟩,⟨Z1569,Z6298,Z1569,Z1569⟩,⟨Z2680,Z7429,Z2680,Z2680⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z941 u27 27),Z5286,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1900 117),(R (R Z6644 u47 47) u111 111),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2901 120),(R (R Z7794 u47 47) u111 111),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z248,(R (R Z4438 u32 32) u96 96),Z248,Z248⟩,⟨Z1124,(R (R Z5638 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u121 Z2125 121),(R (R Z6881 u47 47) u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u128 Z3095 128)⟩,⟨⟨(R Z461 u26 26),(R Z4746 u78 78),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u91 (R Z1389 u89 89) 91),Z6082,(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R Z2347 u111 111),(R (R Z7199 u47 47) u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3427⟩,⟨⟨Z664,(R Z4969 u106 106),Z664,Z664⟩,⟨(R u65 Z1689 65),Z6358,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2724 53),Z7466,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4071 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z989 4),(R Z5543 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1954,Z6716,Z1954,Z1954⟩,(R u121 Z2932 121)⟩,⟨⟨Z311,(R (R Z4460 u32 32) u96 96),Z311,Z311⟩,⟨Z1167,Z5745,Z1167,Z1167⟩,⟨Z2213,(R (R Z6979 u47 47) u111 111),Z2213,Z2213⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z541,(R (R (R Z4832 u32 32) u78 78) u96 96),Z541,Z541⟩,⟨Z1447,(R (R Z6158 u47 47) u111 111),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7290 u47 47) u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3496⟩,⟨⟨Z734,(R Z5002 u106 106),Z734,Z734⟩,⟨Z1750,Z6422,Z1750,Z1750⟩,⟨(R u117 Z2745 117),(R Z7518 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4178,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1053 117),(R (R Z5600 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2003 u47 47),Z6764,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u4 Z340 4),Z4530,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5829,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2243,Z7058,Z2243,Z2243⟩,(R u128 Z3291 128)⟩,⟨⟨(R u68 Z583 68),(R Z4858 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1499 u89 89),Z6234,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨Z2634,(R (R Z7367 u47 47) u111 111),Z2634,Z2634⟩,Z3587⟩,⟨⟨Z767,(R (R Z5115 u32 32) u96 96),Z767,Z767⟩,⟨Z1814,Z6494,Z1814,Z1814⟩,⟨(R u117 Z2784 117),(R (R Z7620 u47 47) u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z885 u26 26),(R (R Z5241 u32 32) u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u68 Z1859 68),Z6602,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2847 117),(R (R Z7738 u47 47) u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4425 u32 32) u96 96),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1108,(R (R Z5624 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u120 Z2059 120),(R Z6835 u46 46),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u1 Z389 1),(R Z4656 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 (R Z1339 u89 89) 90),(R (R Z6018 u47 47) u111 111),(R u90 (R Z1339 u89 89) 90),(R u90 (R Z1339 u89 89) 90)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z7154 u46 46),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3378⟩,⟨⟨(R Z646 u78 78),(R Z4891 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u91 Z1591 91),Z6310,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2692 u56 56),Z7439,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4011 u78 78) u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u91 Z958 91),(R (R Z5510 u32 32) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1909 117),(R Z6660 u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u128 (R u120 Z2905 120) 128),(R Z7808 u46 46),(R u128 (R u120 Z2905 120) 128),(R u128 (R u120 Z2905 120) 128)⟩⟩,⟨⟨Z257,(R (R (R Z4442 u32 32) u96 96) u112 112),Z257,Z257⟩,⟨Z1128,(R (R Z5644 u32 32) u96 96),Z1128,Z1128⟩,⟨Z2138,(R Z6928 u46 46),Z2138,Z2138⟩,Z3102⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4758 u78 78) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1394,Z6094,Z1394,Z1394⟩,⟨(R (R Z2398 u78 78) u112 112),Z7243,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3462⟩,⟨⟨Z706,(R (R Z4979 u32 32) u96 96),Z706,Z706⟩,⟨(R u65 Z1700 65),Z6374,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2729 53),(R Z7475 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4082 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5587 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1965,(R (R Z6728 u47 47) u111 111),Z1965,Z1965⟩,(R u121 Z2937 121)⟩,⟨⟨Z321,(R (R Z4464 u32 32) u96 96),Z321,Z321⟩,⟨Z1174,(R Z5760 u106 106),Z1174,Z1174⟩,⟨Z2219,(R (R Z6998 u47 47) u111 111),Z2219,Z2219⟩,(R u128 Z3198 128)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1469,Z6178,Z1469,Z1469⟩,⟨Z2582,(R Z7303 u46 46),Z2582,Z2582⟩,Z3505⟩,⟨⟨Z742,(R Z5013 u106 106),Z742,Z742⟩,⟨(R Z1763 u106 106),(R (R Z6437 u47 47) u111 111),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2751 117),(R (R Z7549 u47 47) u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4204 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),(R (R Z5605 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2013,(R Z6775 u46 46),Z2013,Z2013⟩,(R u121 (R u90 Z2979 90) 121)⟩,⟨⟨(R u4 Z347 4),Z4551,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u120 Z1218 120),Z5866,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2254,Z7072,Z2254,Z2254⟩,(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨⟨(R u68 Z590 68),(R (R Z4862 u78 78) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1510,Z6250,Z1510,Z1510⟩,⟨Z2649,(R (R Z7385 u47 47) u111 111),Z2649,Z2649⟩,Z3596⟩,⟨⟨Z780,(R (R Z5119 u32 32) u96 96),Z780,Z780⟩,⟨Z1818,Z6514,Z1818,Z1818⟩,⟨(R u117 Z2788 117),Z7647,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z899 90),Z5252,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u68 Z1864 68),(R Z6616 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u128 (R u120 Z2893 120) 128),(R Z7759 u46 46),(R u128 (R u120 Z2893 120) 128),(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1115,(R (R Z5629 u32 32) u96 96),Z1115,Z1115⟩,⟨(R u120 Z2072 120),(R Z6844 u46 46),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z415 65),Z4683,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1375 91),Z6042,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2326,(R Z7163 u46 46),Z2326,Z2326⟩,Z3412⟩,⟨⟨(R Z650 u78 78),(R (R Z4908 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1595,Z6330,Z1595,Z1595⟩,⟨(R u120 Z2698 120),Z7447,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4038 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1917 117),(R Z6676 u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2918 57),(R Z7833 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4446 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1155,(R (R Z5651 u32 32) u96 96),Z1155,Z1155⟩,⟨(R Z2159 u46 46),Z6940,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z515,(R (R (R Z4813 u32 32) u78 78) u96 96),Z515,Z515⟩,⟨(R (R Z1419 u27 27) u32 32),Z6118,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z7254 u47 47) u111 111),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3472⟩,⟨⟨Z711,(R (R Z4983 u32 32) u96 96),Z711,Z711⟩,⟨Z1720,(R Z6388 u46 46),Z1720,Z1720⟩,⟨(R u117 Z2737 117),(R (R Z7480 u47 47) u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4103,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1971,Z6735,Z1971,Z1971⟩,(R u121 (R Z2945 u89 89) 121)⟩,⟨⟨Z328,(R (R Z4468 u32 32) u96 96),Z328,Z328⟩,⟨Z1178,(R (R Z5769 u106 106) u112 112),Z1178,Z1178⟩,⟨Z2235,(R (R (R Z7031 u46 46) u47 47) u111 111),Z2235,Z2235⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u4 Z561 4),(R Z4846 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1473,Z6206,Z1473,Z1473⟩,⟨Z2602,(R Z7349 u46 46),Z2602,Z2602⟩,Z3540⟩,⟨⟨(R Z753 u111 111),(R Z5022 u112 112),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1788,Z6454,Z1788,Z1788⟩,⟨(R u53 Z2760 53),Z7576,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4228 u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2025 u111 111),Z6787,(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z361 68),(R Z4580 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1253 57),Z5970,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2266,(R (R Z7079 u47 47) u111 111),Z2266,Z2266⟩,Z3333⟩,⟨⟨Z603,(R Z4870 u78 78),Z603,Z603⟩,⟨(R u90 Z1531 90),Z6270,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2661,(R (R Z7395 u47 47) u111 111),Z2661,Z2661⟩,Z3603⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5124 u32 32) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u4 Z1828 4),Z6526,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2819 53),(R (R Z7675 u47 47) u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z5229,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1837 4),(R Z6554 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7692,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4372 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1090,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1090,Z1090⟩,⟨Z2030,(R Z6802 u46 46),Z2030,Z2030⟩,(R u121 Z3027 121)⟩,⟨⟨(R u68 Z372 68),Z4602,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u90 Z1329 90),Z5990,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z7114 u46 46),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3353⟩,⟨⟨Z637,(R Z4882 u78 78),Z637,Z637⟩,⟨Z1553,(R (R Z6284 u47 47) u111 111),Z1553,Z1553⟩,⟨Z2670,Z7421,Z2670,Z2670⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R Z5272 u106 106),Z917,Z917⟩,⟨(R u53 Z1885 53),(R Z6638 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2898 120),(R (R Z7784 u47 47) u111 111),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4435 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1121,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1121,Z1121⟩,⟨(R u57 Z2095 57),(R Z6874 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u128 Z3084 128)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1386 91),Z6062,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2344 u111 111),Z7191,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3422⟩,⟨⟨Z658,Z4932,Z658,Z658⟩,⟨(R Z1603 u96 96),Z6342,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u120 Z2710 120),(R (R Z7458 u47 47) u111 111),(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3712⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4067,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z5520 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1948 u46 46),(R (R (R Z6692 u46 46) u47 47) u111 111),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2929 57),(R (R (R Z7849 u46 46) u47 47) u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z302,(R (R Z4457 u32 32) u96 96),Z302,Z302⟩,⟨Z1163,Z5682,Z1163,Z1163⟩,⟨Z2198,Z6964,Z2198,Z2198⟩,Z3158⟩,⟨⟨(R u91 Z531 91),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1429 91),Z6150,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7280 u47 47) u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3491⟩,⟨⟨Z722,(R (R Z4989 u32 32) u96 96),Z722,Z722⟩,⟨Z1735,Z6410,Z1735,Z1735⟩,⟨(R u117 Z2742 117),(R (R Z7498 u47 47) u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4138 u32 32) u96 96),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1027 53),(R (R Z5597 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1976,Z6759,Z1976,Z1976⟩,(R u57 Z2951 57)⟩,⟨⟨Z334,Z4520,Z334,Z334⟩,⟨(R Z1203 u32 32),Z5808,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2240 u111 111),(R (R Z7050 u47 47) u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u68 Z577 68),(R Z4854 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1496 u89 89),(R (R Z6222 u47 47) u111 111),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2611,(R Z7358 u46 46),Z2611,Z2611⟩,Z3583⟩,⟨⟨Z758,(R (R Z5060 u32 32) u96 96),Z758,Z758⟩,⟨Z1803,(R Z6480 u46 46),Z1803,Z1803⟩,⟨(R u120 (R u117 Z2781 117) 120),(R (R Z7602 u47 47) u111 111),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3877,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R (R Z5238 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1853 68),Z6578,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2844 117),(R (R Z7724 u47 47) u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4419,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1104,(R (R Z5620 u32 32) u96 96),Z1104,Z1104⟩,⟨Z2052,Z6823,Z2052,Z2052⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z379 68),Z4627,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u90 (R Z1336 u89 89) 90),Z6010,(R u90 (R Z1336 u89 89) 90),(R u90 (R Z1336 u89 89) 90)⟩,⟨(R (R Z2294 u106 106) u112 112),(R (R Z7134 u47 47) u111 111),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,Z3373⟩,⟨⟨Z641,(R (R Z4887 u78 78) u112 112),Z641,Z641⟩,⟨Z1573,Z6302,Z1573,Z1573⟩,⟨Z2681,(R Z7430 u46 46),Z2681,Z2681⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4003 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z948 91),(R Z5296 u112 112),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u117 Z1903 117),Z6646,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u128 (R u120 Z2902 120) 128),(R Z7799 u46 46),(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨Z249,(R (R Z4439 u32 32) u96 96),Z249,Z249⟩,⟨Z1125,(R (R Z5640 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u121 Z2126 121),(R Z6897 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u128 Z3096 128)⟩,⟨⟨Z462,(R Z4749 u78 78),Z462,Z462⟩,⟨(R u91 (R Z1390 u89 89) 91),(R Z6086 u46 46),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2382,(R (R Z7212 u47 47) u111 111),Z2382,Z2382⟩,Z3428⟩,⟨⟨Z666,Z4970,Z666,Z666⟩,⟨(R u65 Z1692 65),Z6362,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2725 53),(R (R Z7471 u47 47) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4072 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z990 4),(R Z5550 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1959,Z6725,Z1959,Z1959⟩,(R u121 Z2933 121)⟩,⟨⟨Z315,(R (R Z4461 u32 32) u96 96),Z315,Z315⟩,⟨Z1169,Z5750,Z1169,Z1169⟩,⟨(R Z2214 u47 47),(R (R Z6989 u47 47) u111 111),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z546,(R (R (R Z4833 u32 32) u78 78) u96 96),Z546,Z546⟩,⟨Z1450,Z6162,Z1450,Z1450⟩,⟨Z2560,Z7297,Z2560,Z2560⟩,Z3498⟩,⟨⟨Z736,Z5007,Z736,Z736⟩,⟨(R Z1760 u106 106),Z6426,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2747 117),Z7526,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4182,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2004,Z6766,Z2004,Z2004⟩,(R u121 Z2974 121)⟩,⟨⟨(R u4 Z341 4),Z4534,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1209,(R Z5838 u112 112),Z1209,Z1209⟩,⟨Z2245,Z7062,Z2245,Z2245⟩,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨(R u68 Z586 68),(R (R Z4859 u78 78) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1500,Z6238,Z1500,Z1500⟩,⟨Z2635,(R Z7379 u46 46),Z2635,Z2635⟩,Z3589⟩,⟨⟨Z771,(R (R Z5116 u32 32) u96 96),Z771,Z771⟩,⟨Z1815,Z6502,Z1815,Z1815⟩,⟨(R u117 Z2785 117),(R (R Z7624 u47 47) u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z887,(R (R Z5244 u32 32) u96 96),Z887,Z887⟩,⟨(R u68 Z1860 68),Z6606,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2848 117),(R Z7744 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4426 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1110,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1110,Z1110⟩,⟨(R u120 Z2062 120),(R (R Z6836 u47 47) u111 111),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u1 Z392 1),(R Z4671 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1372 91),Z6022,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z7155 u47 47) u111 111),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3382⟩,⟨⟨(R Z647 u78 78),(R Z4895 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u91 Z1592 91),Z6318,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u120 Z2693 120),(R Z7440 u46 46),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3682⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4016 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z961 91),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1911 117),(R (R Z6662 u47 47) u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2908 120),(R (R (R Z7812 u46 46) u47 47) u111 111),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z264,(R (R (R Z4443 u32 32) u96 96) u112 112),Z264,Z264⟩,⟨Z1129,(R (R Z5645 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2151,(R (R Z6929 u47 47) u111 111),Z2151,Z2151⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z493,(R (R (R Z4771 u32 32) u78 78) u96 96),Z493,Z493⟩,⟨(R (R (R Z1415 u26 26) u27 27) u32 32),Z6106,(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R (R Z1415 u26 26) u27 27) u32 32)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R Z7245 u47 47) u111 111),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,Z3469⟩,⟨⟨Z707,(R (R Z4980 u32 32) u96 96),Z707,Z707⟩,⟨(R u65 Z1703 65),Z6378,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2731 53),(R (R Z7476 u47 47) u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4084 u106 106),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u68 Z1006 68),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1966,Z6732,Z1966,Z1966⟩,(R u121 Z2939 121)⟩,⟨⟨Z322,(R (R Z4465 u32 32) u96 96),Z322,Z322⟩,⟨Z1175,(R (R Z5761 u106 106) u112 112),Z1175,Z1175⟩,⟨Z2223,(R (R Z7006 u47 47) u111 111),Z2223,Z2223⟩,(R u128 Z3200 128)⟩,⟨⟨(R u4 Z555 4),(R (R Z4842 u78 78) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1470,Z6182,Z1470,Z1470⟩,⟨Z2584,(R (R Z7304 u47 47) u111 111),Z2584,Z2584⟩,Z3530⟩,⟨⟨Z743,(R (R Z5014 u106 106) u112 112),Z743,Z743⟩,⟨(R Z1764 u106 106),(R (R Z6440 u47 47) u111 111),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2752 117),(R Z7557 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4212,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1064 117),(R (R Z5606 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2016,(R (R Z6776 u47 47) u111 111),Z2016,Z2016⟩,(R u121 (R u90 Z2981 90) 121)⟩,⟨⟨(R u4 Z351 4),(R Z4556 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u120 Z1221 120),Z5954,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2259,Z7076,Z2259,Z2259⟩,Z3319⟩,⟨⟨(R u68 Z592 68),(R (R Z4865 u78 78) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1520,Z6254,Z1520,Z1520⟩,⟨Z2658,(R Z7388 u46 46),Z2658,Z2658⟩,Z3599⟩,⟨⟨(R Z781 u32 32),(R (R (R Z5120 u32 32) u96 96) u112 112),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u4 Z1822 4),(R Z6518 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2789 117),(R (R Z7649 u47 47) u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z901 90),(R Z5261 u112 112),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1865,(R (R Z6618 u47 47) u111 111),Z1865,Z1865⟩,⟨(R u128 (R u120 Z2894 120) 128),(R (R Z7760 u47 47) u111 111),(R u128 (R u120 Z2894 120) 128),(R u128 (R u120 Z2894 120) 128)⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1116,(R (R Z5630 u32 32) u96 96),Z1116,Z1116⟩,⟨(R Z2078 u112 112),(R (R Z6845 u47 47) u111 111),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z418 65),Z4703,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1376 91),Z6046,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2328,(R (R Z7164 u47 47) u111 111),Z2328,Z2328⟩,Z3413⟩,⟨⟨Z653,(R (R Z4924 u32 32) u96 96),Z653,Z653⟩,⟨(R u91 Z1596 91),(R Z6334 u46 46),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u120 Z2703 120),Z7448,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4039 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z5515 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1919,(R (R Z6678 u47 47) u111 111),Z1919,Z1919⟩,⟨(R u57 Z2920 57),(R (R Z7834 u47 47) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4447 u32 32) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1157,(R (R Z5652 u32 32) u96 96),Z1157,Z1157⟩,⟨Z2160,Z6941,Z2160,Z2160⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z517 u27 27),(R Z4825 u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R Z1420 u26 26) u32 32),Z6126,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7261 u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3473⟩,⟨⟨Z713,(R (R (R Z4984 u32 32) u96 96) u112 112),Z713,Z713⟩,⟨Z1724,(R (R Z6390 u47 47) u111 111),Z1724,Z1724⟩,⟨(R u117 Z2738 117),Z7481,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4104,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1013 68),(R (R Z5592 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1972,Z6738,Z1972,Z1972⟩,Z2946⟩,⟨⟨Z329,(R Z4487 u112 112),Z329,Z329⟩,⟨Z1179,(R (R Z5773 u106 106) u112 112),Z1179,Z1179⟩,⟨(R Z2236 u111 111),(R (R Z7034 u47 47) u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z563 4),(R (R Z4849 u78 78) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1476,Z6210,Z1476,Z1476⟩,⟨Z2607,(R (R Z7350 u47 47) u111 111),Z2607,Z2607⟩,Z3546⟩,⟨⟨(R Z754 u111 111),Z5026,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1792,Z6462,Z1792,Z1792⟩,⟨(R u53 Z2761 53),(R (R Z7585 u47 47) u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4231,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1070,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z1070,Z1070⟩,⟨Z2026,Z6788,Z2026,Z2026⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z365 68),(R Z4582 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1254 57),Z5974,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2267,Z7087,Z2267,Z2267⟩,Z3337⟩,⟨⟨Z609,(R Z4871 u78 78),Z609,Z609⟩,⟨(R u90 Z1533 90),Z6274,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2665,(R Z7407 u46 46),Z2665,Z2665⟩,Z3606⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z5125 u32 32) u96 96),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u4 Z1831 4),Z6538,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2820 53),(R Z7678 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3874,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z814 1),(R (R Z5235 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1838 4),(R Z6556 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z7702 u47 47) u111 111),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u68 Z173 68),Z4380,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1093,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1093,Z1093⟩,⟨Z2032,(R (R Z6803 u47 47) u111 111),Z2032,Z2032⟩,(R u121 Z3028 121)⟩,⟨⟨(R u68 Z373 68),Z4604,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u90 Z1330 90),Z5998,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z7124 u46 46),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,Z3355⟩,⟨⟨Z638,(R (R Z4883 u78 78) u112 112),Z638,Z638⟩,⟨Z1567,Z6286,Z1567,Z1567⟩,⟨Z2674,Z7423,Z2674,Z2674⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z924,(R Z5274 u106 106),Z924,Z924⟩,⟨(R u53 Z1888 53),(R Z6640 u46 46),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u128 (R u120 Z2899 120) 128),(R (R Z7788 u47 47) u111 111),(R u128 (R u120 Z2899 120) 128),(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨Z225,(R (R Z4436 u32 32) u96 96),Z225,Z225⟩,⟨Z1122,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1122,Z1122⟩,⟨(R u121 Z2121 121),(R (R Z6875 u47 47) u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u128 Z3089 128)⟩,⟨⟨(R Z436 u89 89),(R (R Z4741 u78 78) u106 106),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u91 Z1387 91),Z6074,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2345 u111 111),Z7197,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3424⟩,⟨⟨Z660,(R (R Z4966 u32 32) u96 96),Z660,Z660⟩,⟨(R u1 Z1663 1),Z6350,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2716,Z7461,Z2716,Z2716⟩,Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4069 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z986 4),Z5529,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1949 u46 46),(R Z6694 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z2930 121)⟩,⟨⟨Z303,(R (R Z4458 u32 32) u96 96),Z303,Z303⟩,⟨Z1165,(R (R Z5710 u106 106) u112 112),Z1165,Z1165⟩,⟨(R Z2210 u47 47),Z6976,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1430 91),(R Z6154 u46 46),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7284 u47 47) u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3493⟩,⟨⟨(R Z729 u47 47),(R (R Z4990 u32 32) u96 96),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1738,Z6414,Z1738,Z1738⟩,⟨(R u117 Z2743 117),Z7507,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4143,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1977,(R Z6760 u46 46),Z1977,Z1977⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z335 4),Z4524,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1204 u32 32) u56 56),Z5814,(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨(R Z2241 u111 111),Z7053,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u68 Z580 68),(R Z4856 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1497,(R (R Z6224 u47 47) u111 111),Z1497,Z1497⟩,⟨Z2613,(R (R Z7359 u47 47) u111 111),Z2613,Z2613⟩,Z3585⟩,⟨⟨Z762,Z5067,Z762,Z762⟩,⟨Z1808,(R (R Z6482 u47 47) u111 111),Z1808,Z1808⟩,⟨(R u120 (R u117 Z2782 117) 120),(R (R Z7609 u47 47) u111 111),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3878,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z859 u89 89),(R (R Z5239 u32 32) u96 96),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u68 Z1854 68),(R (R Z6592 u47 47) u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2845 117),(R (R (R Z7727 u46 46) u47 47) u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4422 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1105,(R (R Z5622 u32 32) u96 96),Z1105,Z1105⟩,⟨(R Z2053 u56 56),Z6824,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z384,Z4630,Z384,Z384⟩,⟨(R u90 (R Z1337 u89 89) 90),(R Z6014 u46 46),(R u90 (R Z1337 u89 89) 90),(R u90 (R Z1337 u89 89) 90)⟩,⟨Z2295,(R (R Z7142 u47 47) u111 111),Z2295,Z2295⟩,Z3375⟩,⟨⟨Z644,(R (R Z4888 u78 78) u112 112),Z644,Z644⟩,⟨(R (R Z1578 u27 27) u32 32),Z6304,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R Z2689 u56 56),(R (R Z7431 u47 47) u111 111),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4008 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z952 91),Z5310,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 Z1905 117),Z6654,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u128 (R u120 Z2903 120) 128),(R (R Z7800 u47 47) u111 111),(R u128 (R u120 Z2903 120) 128),(R u128 (R u120 Z2903 120) 128)⟩⟩,⟨⟨Z250,(R (R Z4440 u32 32) u96 96),Z250,Z250⟩,⟨Z1126,(R (R Z5641 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u121 Z2128 121),(R (R Z6898 u47 47) u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u128 Z3097 128)⟩,⟨⟨(R Z466 u26 26),(R Z4750 u78 78),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R (R Z6090 u47 47) u111 111),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R Z7224 u47 47) u111 111),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,Z3430⟩,⟨⟨Z669,Z4974,Z669,Z669⟩,⟨(R u65 Z1694 65),Z6366,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2726 53),Z7472,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4076,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),Z5565,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1961,Z6726,Z1961,Z1961⟩,(R u121 Z2935 121)⟩,⟨⟨Z316,(R (R Z4462 u32 32) u96 96),Z316,Z316⟩,⟨Z1172,(R (R Z5754 u106 106) u112 112),Z1172,Z1172⟩,⟨(R Z2215 u47 47),Z6996,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R Z3183 u46 46)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1453,Z6170,Z1453,Z1453⟩,⟨Z2576,Z7301,Z2576,Z2576⟩,Z3501⟩,⟨⟨Z737,Z5010,Z737,Z737⟩,⟨Z1761,Z6430,Z1761,Z1761⟩,⟨(R u117 Z2748 117),(R (R Z7528 u47 47) u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4202 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),(R (R Z5602 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2007,Z6769,Z2007,Z2007⟩,(R u121 (R u90 Z2976 90) 121)⟩,⟨⟨(R u4 Z345 4),Z4535,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u120 Z1212 120),(R Z5844 u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2247,(R Z7064 u46 46),Z2247,Z2247⟩,(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨(R u68 Z587 68),(R (R Z4860 u78 78) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1508,Z6242,Z1508,Z1508⟩,⟨Z2639,(R (R Z7380 u47 47) u111 111),Z2639,Z2639⟩,Z3591⟩,⟨⟨Z773,(R (R (R Z5117 u32 32) u96 96) u106 106),Z773,Z773⟩,⟨Z1816,Z6506,Z1816,Z1816⟩,⟨(R u117 Z2786 117),(R (R Z7630 u47 47) u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z895 90),(R (R Z5245 u32 32) u96 96),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u68 Z1862 68),Z6610,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u128 (R u120 Z2890 120) 128),(R Z7755 u46 46),(R u128 (R u120 Z2890 120) 128),(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4427 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1113,(R (R Z5626 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u120 Z2066 120),Z6840,(R u120 Z2066 120),(R u120 Z2066 120)⟩,Z3052⟩,⟨⟨(R u1 Z395 1),Z4674,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1373 91),Z6034,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2320 u46 46),(R Z7159 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3385⟩,⟨⟨(R Z648 u78 78),(R Z4896 u78 78),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1593,Z6322,Z1593,Z1593⟩,⟨Z2694,(R (R Z7441 u47 47) u111 111),Z2694,Z2694⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4027 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z966,(R (R Z5512 u32 32) u96 96),Z966,Z966⟩,⟨(R u117 Z1913 117),Z6666,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2914 57),(R (R Z7824 u47 47) u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z270,(R (R (R Z4444 u32 32) u96 96) u112 112),Z270,Z270⟩,⟨Z1135,(R (R Z5646 u32 32) u96 96),Z1135,Z1135⟩,⟨(R Z2157 u46 46),Z6934,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z500,(R Z4772 u78 78),Z500,Z500⟩,⟨(R (R (R Z1416 u26 26) u27 27) u32 32),Z6110,(R (R (R Z1416 u26 26) u27 27) u32 32),(R (R (R Z1416 u26 26) u27 27) u32 32)⟩,⟨Z2472,Z7252,Z2472,Z2472⟩,Z3470⟩,⟨⟨Z708,(R (R (R Z4981 u32 32) u96 96) u106 106),Z708,Z708⟩,⟨Z1706,Z6382,Z1706,Z1706⟩,⟨(R u53 Z2735 53),Z7477,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4088,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1008 68),(R (R Z5589 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1968,Z6733,Z1968,Z1968⟩,(R u121 Z2940 121)⟩,⟨⟨Z323,(R (R Z4466 u32 32) u96 96),Z323,Z323⟩,⟨Z1176,(R Z5766 u106 106),Z1176,Z1176⟩,⟨Z2224,(R (R Z7013 u47 47) u111 111),Z2224,Z2224⟩,Z3209⟩,⟨⟨(R u4 Z557 4),(R Z4843 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1471,Z6190,Z1471,Z1471⟩,⟨Z2585,(R (R Z7329 u47 47) u111 111),Z2585,Z2585⟩,Z3531⟩,⟨⟨Z745,(R Z5016 u106 106),Z745,Z745⟩,⟨Z1765,Z6442,Z1765,Z1765⟩,⟨(R u53 Z2758 53),(R (R (R Z7561 u46 46) u47 47) u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4223,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1065 117),(R (R Z5607 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2022,Z6781,Z2022,Z2022⟩,Z2999⟩,⟨⟨(R u4 Z352 4),(R Z4566 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u120 Z1224 120),Z5958,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2261,Z7077,Z2261,Z2261⟩,Z3321⟩,⟨⟨Z599,(R (R Z4867 u78 78) u106 106),Z599,Z599⟩,⟨(R (R Z1521 u26 26) u32 32),Z6262,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2659,(R (R Z7389 u47 47) u111 111),Z2659,Z2659⟩,Z3601⟩,⟨⟨(R Z783 u32 32),(R (R Z5121 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u4 Z1825 4),(R Z6520 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2817 53),(R (R Z7657 u47 47) u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z905 90),Z5266,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1871,Z6622,Z1871,Z1871⟩,⟨(R u120 Z2895 120),(R (R (R Z7763 u46 46) u47 47) u111 111),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1118,(R (R Z5631 u32 32) u96 96),Z1118,Z1118⟩,⟨Z2083,(R (R Z6853 u47 47) u111 111),Z2083,Z2083⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z422 65),Z4707,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1377 91),Z6050,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2330,(R (R (R Z7167 u46 46) u47 47) u111 111),Z2330,Z2330⟩,Z3415⟩,⟨⟨Z654,Z4926,Z654,Z654⟩,⟨(R u91 Z1597 91),(R Z6336 u46 46),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u120 Z2704 120),(R Z7449 u46 46),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4042 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z5516 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1924,(R (R Z6680 u47 47) u111 111),Z1924,Z1924⟩,⟨(R u57 Z2921 57),(R (R (R Z7837 u46 46) u47 47) u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4448 u32 32) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1158,Z5658,Z1158,Z1158⟩,⟨(R Z2161 u46 46),(R Z6942 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z519 u27 27),(R (R (R Z4826 u32 32) u78 78) u96 96),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 (R u90 Z1422 90) 91),Z6130,(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,⟨Z2507,(R (R Z7262 u47 47) u111 111),Z2507,Z2507⟩,Z3475⟩,⟨⟨Z716,(R (R Z4985 u32 32) u96 96),Z716,Z716⟩,⟨Z1726,Z6394,Z1726,Z1726⟩,⟨(R u117 Z2739 117),(R (R (R Z7483 u46 46) u47 47) u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4112,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1015 68),(R (R Z5593 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1973,Z6740,Z1973,Z1973⟩,(R u57 Z2947 57)⟩,⟨⟨Z330,Z4491,Z330,Z330⟩,⟨Z1180,(R Z5780 u106 106),Z1180,Z1180⟩,⟨(R Z2237 u111 111),Z7038,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u4 Z564 4),(R Z4850 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1481,Z6214,Z1481,Z1481⟩,⟨Z2608,Z7353,Z2608,Z2608⟩,Z3547⟩,⟨⟨(R Z755 u111 111),Z5035,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1796,Z6470,Z1796,Z1796⟩,⟨(R u53 Z2762 53),Z7586,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4369 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1076,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1076,Z1076⟩,⟨(R Z2027 u111 111),(R Z6789 u46 46),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z366 68),(R Z4596 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u90 Z1325 90),Z5978,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2276,(R Z7091 u46 46),Z2276,Z2276⟩,Z3341⟩,⟨⟨Z615,(R Z4873 u78 78),Z615,Z615⟩,⟨Z1535,(R Z6278 u46 46),Z1535,Z1535⟩,⟨Z2666,Z7412,Z2666,Z2666⟩,Z3613⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z5126 u32 32) u96 96),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1833 4),Z6542,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2821 53),(R (R Z7679 u47 47) u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27322 ok27322)
