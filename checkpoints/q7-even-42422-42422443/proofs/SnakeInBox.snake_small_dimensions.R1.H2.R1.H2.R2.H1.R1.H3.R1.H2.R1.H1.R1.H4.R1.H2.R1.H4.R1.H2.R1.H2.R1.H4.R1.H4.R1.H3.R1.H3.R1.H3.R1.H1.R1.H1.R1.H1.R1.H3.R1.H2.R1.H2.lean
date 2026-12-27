import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s37291 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3244303) (lf 6936723453919357091866) (lf 90119)) (node (lf 8486285992611741450374) (lf 123154362925152) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14161584323) (lf 136353804124246) (lf 14161584323) (lf 14161584323)) (node (lf 53332555800657) (lf 96763667677232) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 10403045515) (lf 3309887) (lf 828750297735561248) (lf 10403045515)) (node (lf 130303739076749) (lf 9150422825756193669166) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107521035) (lf 9150548944137946316878) (lf 6107521035) (lf 6107521035)) (node (lf 108807751456828358694338600) (lf 5534662810227242549260) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 84023517546404981246148614) (lf 3441003) (lf 855775194974240806) (lf 84023517546404981246148614)) (node (lf 12282388627) (lf 8412643138097551884340) (lf 12282388627) (lf 12282388627)) (node (lf 101553901350691461298454544) (lf 1144034160576168026) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449927727) (lf 7010609501709550452748) (lf 7449927727) (lf 7449927727))) (node (node (lf 87971266216078) (lf 1144013269854748679) (lf 7969849227131725791292) (lf 87971266216078)) (node (lf 1116994424494424216) (lf 7600977394952135344186) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 104576584825608357357895706) (lf 137998776270870) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712007896) (lf 855762000834707470) (lf 16712007896) (lf 16712007896)))) (node (node (node (lf 1335435) (lf 3490077) (lf 828746999200677914) (lf 1335435)) (node (lf 11879653543) (lf 810742498443296812) (lf 11879653543) (lf 11879653543)) (node (lf 8412634141899923931268) (lf 126459138850916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859683) (lf 1022421581634715708) (lf 1859683) (lf 1859683))) (node (node (lf 9961448974183116652550) (lf 3457357) (lf 7305793446681575456800) (lf 9961448974183116652550)) (node (lf 91277957943850287122169894) (lf 918829989012013102) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132727140365) (lf 1144027563506401358) (lf 51132727140365) (lf 51132727140365)) (node (lf 893003) (lf 7969669056758351577100) (lf 893003) (lf 893003))) (node (node (lf 729113) (lf 3219847) (lf 7010609521500759752752) (lf 729113)) (node (lf 103366241173668) (lf 102266795671606) (lf 103366241173668) (lf 103366241173668)) (node (lf 102762974726248130400632900) (lf 9372063007504822370404) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584161841) (lf 8117459182130410602508) (lf 7584161841) (lf 7584161841))) (node (node (lf 11476967587) (lf 15033475168) (lf 891817185193279550) (lf 11476967587)) (node (lf 105015911276699) (lf 9298122885732774887482) (lf 105015911276699) (lf 105015911276699)) (node (lf 51133398294605) (lf 1022438072027676698) (lf 51133398294605) (lf 51133398294605)) (node (lf 139104127525053) (lf 7010456384819777716246) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1630343) (lf 3260711) (lf 972862187813601306) (lf 1630343)) (node (lf 11611234467) (lf 11543642156) (lf 11611234467) (lf 11611234467)) (node (lf 118211393151171) (lf 8265069198701746569292) (lf 118211393151171) (lf 118211393151171)) (node (lf 1062977070778040516) (lf 1022424880303865918) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 2214731791) (lf 3473751) (lf 7305658340891777351716) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 9298140893534214635566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062962225558880396) (lf 1135026961187029076) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958059) (lf 720652911562194956) (lf 1958059) (lf 1958059))) (node (node (lf 14698111115) (lf 3342721) (lf 7969876242132420296752) (lf 14698111115)) (node (lf 101717107859607) (lf 138550679928886) (lf 101717107859607) (lf 101717107859607)) (node (lf 118761685926038) (lf 792710506875322380) (lf 118761685926038) (lf 118761685926038)) (node (lf 2056371) (lf 6125012664882062114830) (lf 2056371) (lf 2056371))) (node (node (lf 99517145063587) (lf 17046757502) (lf 990900775847329862) (lf 99517145063587)) (node (lf 8389107765) (lf 119860458373196) (lf 8389107765) (lf 8389107765)) (node (lf 123709890977997) (lf 124805307940896) (lf 123709890977997) (lf 123709890977997)) (node (lf 8523849849) (lf 7231916392896497319958) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1646725) (lf 3375413) (lf 747685504442744864) (lf 1646725)) (node (lf 90673421238059478307651620) (lf 1008900882047959084) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973352521) (lf 9298185946023162839116) (lf 5973352521) (lf 5973352521)) (node (lf 1071984270166999206) (lf 124809065988176) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1204243) (lf 3342687) (lf 1044925280483409956) (lf 1204243)) (node (lf 97318457409680) (lf 113261777895476) (lf 97318457409680) (lf 97318457409680)) (node (lf 113813011087502) (lf 1008923971792142422) (lf 113813011087502) (lf 113813011087502)) (node (lf 8389500973) (lf 6789194529629104635916) (lf 8389500973) (lf 8389500973))) (node (node (lf 6241624097) (lf 1008901982968873006) (lf 8117414170323392626744) (lf 6241624097)) (node (lf 11511308765289750364184) (lf 1135007169977909302) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 136904298930391) (lf 846754801915494414) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147479) (lf 747675609777618958) (lf 8121147479) (lf 8121147479))) (node (node (lf 56628540203047) (lf 123154362794068) (lf 56628540203047) (lf 56628540203047)) (node (lf 105015911309487) (lf 138552290541646) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825364451415) (lf 1022413883576811558) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326211) (lf 82469680971798) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 286739) (lf 3178773) (lf 6789194537325686030362) (lf 286739)) (node (lf 1384489) (lf 139646903238768) (lf 1384489) (lf 1384489)) (node (lf 8338874188302428700867) (lf 125358956118106) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332555735073) (lf 1022435874480783408) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 7453250302387237781643) (lf 3195205) (lf 7010609512704666730528) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 11677630510) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 981897975981359182) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915977) (lf 6936615359831718608908) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12282159251) (lf 3285391) (lf 990883183661285414) (lf 12282159251)) (node (lf 1482805) (lf 1144013269855010868) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 1026943867859796064) (lf 6107603027) (lf 6107603027)) (node (lf 17114718439) (lf 8117414146134136815628) (lf 17114718439) (lf 17114718439))) (node (node (lf 104463940632718) (lf 963870384875814966) (lf 882808886426894396) (lf 104463940632718)) (node (lf 94905178124558541550665770) (lf 927843783457488954) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733439131) (lf 1044959918186889238) (lf 121510733439131) (lf 121510733439131)) (node (lf 136904768684216) (lf 8560172033800502018062) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 1597603) (lf 3244321) (lf 7969840201240773361690) (lf 1597603)) (node (lf 12416524453) (lf 819749697698054188) (lf 12416524453) (lf 12416524453)) (node (lf 1630279) (lf 139653278580836) (lf 1630279) (lf 1630279)) (node (lf 811043) (lf 1022425979681292348) (lf 811043) (lf 811043))) (node (node (lf 9731956875) (lf 3408207) (lf 8560172043696106668064) (lf 9731956875)) (node (lf 97318524510351) (lf 8265069182209072152622) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114947084) (lf 981902372551442516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811083) (lf 6493947545257412608012) (lf 811083) (lf 811083))) (node (node (lf 10805780631) (lf 3441021) (lf 7969840213335401267248) (lf 10805780631)) (node (lf 34638441930775) (lf 9150422830154240180278) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775720983) (lf 9372063008604333998182) (lf 52232775720983) (lf 52232775720983)) (node (lf 958563) (lf 76972122832908) (lf 958563) (lf 958563))) (node (node (lf 12013887651) (lf 15301927012) (lf 104459913527358) (lf 12013887651)) (node (lf 9224227824150619963546) (lf 9371927876426256826426) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241869901) (lf 1022408385615937568) (lf 6241869901) (lf 6241869901)) (node (lf 1139548160517701820) (lf 6789122477532624715798) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 598033) (lf 3391789) (lf 8117540254620284813338) (lf 598033)) (node (lf 12550791339) (lf 7600977387255553949740) (lf 12550791339) (lf 12550791339)) (node (lf 7896134315035445444742) (lf 981896874993287244) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1062975421309026468) (lf 1022425980218163268) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 3288473613) (lf 3227993) (lf 6936768495413189017636) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 9371954891426951331886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1695823) (lf 1144037459110920276) (lf 1695823) (lf 1695823)) (node (lf 2056363) (lf 8560009903114404757516) (lf 2056363) (lf 2056363))) (node (node (lf 981886983751221386) (lf 927836090298646572) (lf 8560181059691454447664) (lf 981886983751221386)) (node (lf 855785096552530086) (lf 9298077847537477845046) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1777753) (lf 1022424876948422668) (lf 1777753) (lf 1777753)) (node (lf 137454121795762) (lf 7231817309306648477710) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 99517413531813) (lf 112159246647372) (lf 990900775981645894) (lf 99517413531813)) (node (lf 139100906021037) (lf 13691125836) (lf 139100906021037) (lf 139100906021037)) (node (lf 123160135155916) (lf 1022413883442593828) (lf 123160135155916) (lf 123160135155916)) (node (lf 8523817057) (lf 8560081966206000955414) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1384601) (lf 3178809) (lf 6936768493214165762080) (lf 1384601)) (node (lf 97318390292645) (lf 1144008871808729132) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270279) (lf 9372062994310682837068) (lf 14564270279) (lf 14564270279)) (node (lf 62129454243941) (lf 15234482256) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403111059) (lf 3424613) (lf 792724799251415078) (lf 10403111059)) (node (lf 3691421747) (lf 123157382692916) (lf 3691421747) (lf 3691421747)) (node (lf 1071970524325265550) (lf 9298185951520720978006) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 15906676909) (lf 7305703363693911605260) (lf 15906676909) (lf 15906676909))) (node (node (lf 10478164998020239933452) (lf 1144009971790233646) (lf 8560145035292481929272) (lf 10478164998020239933452)) (node (lf 101717107974313) (lf 112162668904506) (lf 101717107974313) (lf 101717107974313)) (node (lf 136904298930377) (lf 137998239399950) (lf 136904298930377) (lf 136904298930377)) (node (lf 8523800631) (lf 792711605111881742) (lf 8523800631) (lf 8523800631))) (node (node (lf 88859811120685952419553286) (lf 136348502523988) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 140200551866543) (lf 15033172052) (lf 140200551866543) (lf 140200551866543)) (node (lf 12913288357932669026390) (lf 1022421580158320678) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3514795) (lf 6493974574551758274586) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3326229) (lf 7305703371390492999706) (lf 1204357)) (node (lf 7046766631) (lf 1144050653854679160) (lf 7046766631) (lf 7046766631)) (node (lf 55531042086981) (lf 138553095848026) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510288929) (lf 1022420481854636088) (lf 6510288929) (lf 6510288929))) (node (node (lf 112711552835723) (lf 3162439) (lf 8117414157129253093408) (lf 112711552835723)) (node (lf 1433647) (lf 125356003328046) (lf 1433647) (lf 1433647)) (node (lf 14698504387) (lf 8486511193479468286030) (lf 14698504387) (lf 14698504387)) (node (lf 1117020816129425608) (lf 639588118269378572) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7896026202252887867526) (lf 3391859) (lf 990883183795601446) (lf 7896026202252887867526)) (node (lf 93091568025198314593337380) (lf 9298140896832749518900) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134467) (lf 1144037459111051360) (lf 14430134467) (lf 14430134467)) (node (lf 17114718383) (lf 7969849200743446724620) (lf 17114718383) (lf 17114718383))) (node (node (lf 1297089471455625232) (lf 927843786880041018) (lf 972880879511273532) (lf 1297089471455625232)) (node (lf 94905178124557991190806554) (lf 9371873833230728282170) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126020867820175514) (lf 1022418280818081818) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1007675) (lf 990869989521752078) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1613957) (lf 3178789) (lf 855768596964950042) (lf 1613957)) (node (lf 15637881001) (lf 112161729380396) (lf 15637881001) (lf 15637881001)) (node (lf 98531217785703672605851654) (lf 139653412798566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859747) (lf 1022435875286089788) (lf 1859747) (lf 1859747))) (node (node (lf 113811198713999) (lf 3244369) (lf 990879885126402080) (lf 113811198713999)) (node (lf 105015240155279) (lf 1008901980485746734) (lf 105015240155279) (lf 105015240155279)) (node (lf 112713566560397) (lf 117655261069396) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958125) (lf 693631313797922828) (lf 1958125) (lf 1958125))) (node (node (lf 14563942553) (lf 3359103) (lf 7231979457584931782704) (lf 14563942553)) (node (lf 93696104730989123407855654) (lf 113261912113206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 9372081032898448162936) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974931) (lf 990868890144440332) (lf 974931) (lf 974931))) (node (node (lf 55528894275619) (lf 1106032) (lf 891820483728162884) (lf 55528894275619)) (node (lf 33539064504365) (lf 1135009369001164858) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510321749) (lf 1022420480244023328) (lf 6510321749) (lf 6510321749)) (node (lf 8523735103) (lf 6125057705276382412822) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 9740205152083657228294) (lf 3522861) (lf 6125057710773940551712) (lf 9740205152083657228294)) (node (lf 6862972516324592599178) (lf 918828889500385324) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1646665) (lf 1144026463994544204) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 124807723860036) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5436219409) (lf 3391835) (lf 792723700679311396) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 9372080992216517935150) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 43435743043599) (lf 1135043453861691476) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194661) (lf 7305649320498383061004) (lf 7584194661) (lf 7584194661))) (node (node (lf 221197) (lf 1116987274514333740) (lf 972874282844225584) (lf 221197)) (node (lf 855784546461073558) (lf 9298086854736732602422) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 48934106603545) (lf 1022435872064864268) (lf 48934106603545) (lf 48934106603545)) (node (lf 8389566565) (lf 693632414249074702) (lf 8389566565) (lf 8389566565))) (node (node (lf 6641602578041397330052) (lf 1008919575289135182) (lf 1044956066809086032) (lf 6641602578041397330052)) (node (lf 138551150198956) (lf 13825114190) (lf 138551150198956) (lf 138551150198956)) (node (lf 138553499295948) (lf 1022421580024102948) (lf 138553499295948) (lf 138553499295948)) (node (lf 8389533793) (lf 7969840199041750106134) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1138699) (lf 3309881) (lf 792721500716531744) (lf 1138699)) (node (lf 103915460059277) (lf 8043600166933097791534) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638143177) (lf 1026933971449708622) (lf 15638143177) (lf 15638143177)) (node (lf 62129454243913) (lf 1022438076188426328) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14161240211) (lf 3424615) (lf 828753596270444582) (lf 14161240211)) (node (lf 3691405347) (lf 136351522422836) (lf 3691405347) (lf 3691405347)) (node (lf 44535523155985) (lf 1144031961552912470) (lf 44535523155985) (lf 44535523155985)) (node (lf 1135037413527748780) (lf 8560081960708442816524) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10805764239) (lf 918833288956182580) (lf 990893079265935416) (lf 10805764239)) (node (lf 136901614297241) (lf 119859250413626) (lf 136901614297241) (lf 136901614297241)) (node (lf 1117015867454570648) (lf 1044959917650018318) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2039929) (lf 828740402130911246) (lf 2039929) (lf 2039929))) (node (node (lf 100617059377319) (lf 1035945571099918422) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325175) (lf 16643981396) (lf 17114325175) (lf 17114325175)) (node (lf 53332690051153) (lf 137999850012710) (lf 53332690051153) (lf 53332690051153)) (node (lf 3227913) (lf 720660608143589402) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 792718203121172506) (lf 1204359)) (node (lf 3825606697) (lf 9371729710346070769708) (lf 3825606697) (lf 3825606697)) (node (lf 11953940565911115726917) (lf 15033303136) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 123709823844512) (lf 138001057972280) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 7527046280383705464964) (lf 3342663) (lf 855771895499833376) (lf 7527046280383705464964)) (node (lf 34637904994319) (lf 138550143057966) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535388921925) (lf 1026933972255146062) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117020816129196200) (lf 5903633720499123699724) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3825410071) (lf 3252619) (lf 828759093828583472) (lf 3825410071)) (node (lf 103916265447589) (lf 9298194940028278063156) (lf 103916265447589) (lf 103916265447589)) (node (lf 981902380672499858) (lf 9371981942711529554020) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 62129856716849) (lf 882782499087351820) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1335331) (lf 1089620) (lf 972880879913992252) (lf 1335331)) (node (lf 103916399648939) (lf 1144016568389894202) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555817045) (lf 1022425977399590938) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056379) (lf 990869989656068110) (lf 2056379) (lf 2056379)))) (node (node (node (lf 581639) (lf 3309861) (lf 8560172040397571784730) (lf 581639)) (node (lf 3154468899) (lf 119858310889516) (lf 3154468899) (lf 3154468899)) (node (lf 118210990497987) (lf 138555109113976) (lf 118210990497987) (lf 118210990497987)) (node (lf 107598678076773038304280612) (lf 103360737558588) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13892968591) (lf 3424597) (lf 972865486751203360) (lf 13892968591)) (node (lf 105015105872015) (lf 963865985285799982) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886822541) (lf 1008926169741606996) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941675) (lf 6493974566855176880140) (lf 1941675) (lf 1941675))) (node (node (lf 6107389979) (lf 3473791) (lf 8117423173124600873008) (lf 6107389979)) (node (lf 101717107957927) (lf 123157516910646) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 1022401787203895308) (lf 119311441748119) (lf 119311441748119)) (node (lf 679987) (lf 7305586271203111387150) (lf 679987) (lf 679987))) (node (node (lf 10773348923201055662114) (lf 16912523388) (lf 107758448410692) (lf 10773348923201055662114)) (node (lf 68723570860077) (lf 9372080998813587701818) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718556749) (lf 137999447359520) (lf 68725718556749) (lf 68725718556749)) (node (lf 140204511707326) (lf 8117315072439892623382) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1646727) (lf 3178801) (lf 738678305187987488) (lf 1646727)) (node (lf 26941055082509) (lf 9371873825534146887724) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028807) (lf 9298140910026889052236) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777063) (lf 1022435875957178438) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10805715085) (lf 3539291) (lf 7010609514903689986084) (lf 10805715085)) (node (lf 97318524526737) (lf 102266661453876) (lf 97318524526737) (lf 97318524526737)) (node (lf 100949364644899552838074382) (lf 981902374027870294) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389501029) (lf 6936723446222775697420) (lf 8389501029) (lf 8389501029))) (node (node (lf 270349) (lf 927837189810274350) (lf 7010609525898806263864) (lf 270349)) (node (lf 66524279136309) (lf 9298140897932261146678) (lf 66524279136309) (lf 66524279136309)) (node (lf 103972048106303450790821912) (lf 1044959917515800588) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 7852564533) (lf 720654011073822734) (lf 7852564533) (lf 7852564533))) (node (node (lf 8412526040113757855876) (lf 1144027564110495822) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823216705591) (lf 125358150811726) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690001999) (lf 137999715794980) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162371) (lf 882787995705966614) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597722763) (lf 3440955) (lf 8560081971703559094304) (lf 9597722763)) (node (lf 103915728511117) (lf 102266258800686) (lf 103915728511117) (lf 103915728511117)) (node (lf 5167996995) (lf 1144027563506171982) (lf 5167996995) (lf 5167996995)) (node (lf 62129454227497) (lf 124809334472796) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1243039680132481042) (lf 3309929) (lf 846767994779959334) (lf 1243039680132481042)) (node (lf 12148170915) (lf 8265060178308352278580) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192781) (lf 1026940569324912730) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211023) (lf 7305739392490930634764) (lf 7584211023) (lf 7584211023))) (node (node (lf 12819062935) (lf 1035926879268028468) (lf 990893079400251448) (lf 12819062935)) (node (lf 1116994424628740264) (lf 12483166266) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1794139) (lf 846759199962005526) (lf 1794139) (lf 1794139)) (node (lf 8120901689) (lf 8117414147233648443406) (lf 8120901689) (lf 8120901689))) (node (node (lf 127005338427555) (lf 1117012563281772634) (lf 127005338427555) (lf 127005338427555)) (node (lf 4765294659) (lf 123159664394326) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 1022420481317765168) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195149) (lf 8560009910810986151962) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155659) (lf 3260687) (lf 7010510430214329516058) (lf 155659)) (node (lf 8486322021408760414342) (lf 125353386180708) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13624729795) (lf 138552827412566) (lf 13624729795) (lf 13624729795)) (node (lf 6510321753) (lf 124806381568048) (lf 6510321753) (lf 6510321753))) (node (node (lf 13624270987) (lf 3350935) (lf 8117396142730743578656) (lf 13624270987)) (node (lf 130304812884109) (lf 9297996778346138517550) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893214411) (lf 9298122896727891165262) (lf 13893214411) (lf 13893214411)) (node (lf 108807751488355205353373736) (lf 5903597691702104670220) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10256777044238889312262) (lf 3457387) (lf 8117450189224807006246) (lf 10256777044238889312262)) (node (lf 12550824099) (lf 9298086853637220974644) (lf 12550824099) (lf 12550824099)) (node (lf 101553901350691461164236816) (lf 9298276025712291807322) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523735119) (lf 7231970430594467725324) (lf 8523735119) (lf 8523735119))) (node (node (lf 104464343318678) (lf 1144013270459334708) (lf 8117423179721670639676) (lf 104464343318678)) (node (lf 1531963) (lf 8265060181606887161914) (lf 1531963) (lf 1531963)) (node (lf 104576584816600607743361050) (lf 1022435872735952918) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16712007864) (lf 7305793436785970806798) (lf 16712007864) (lf 16712007864)))) (node (node (node (lf 1597579) (lf 3522845) (lf 8117396139432208695322) (lf 1597579)) (node (lf 12416524455) (lf 100067101294636) (lf 12416524455) (lf 12416524455)) (node (lf 1026930679425286276) (lf 15301738596) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 827491) (lf 882808887701962812) (lf 827491) (lf 827491))) (node (node (lf 9961593089371192508422) (lf 3490125) (lf 882793493264105504) (lf 9961593089371192508422)) (node (lf 91277957943850287122169870) (lf 9371864819434403758126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132458639373) (lf 9298276019115222040654) (lf 51132458639373) (lf 51132458639373)) (node (lf 892971) (lf 8117243009348296425484) (lf 892971) (lf 892971))) (node (node (lf 3825475609) (lf 3375485) (lf 7231970450385677025328) (lf 3825475609)) (node (lf 103366442524836) (lf 8043618185729653817398) (lf 103366442524836) (lf 103366442524836)) (node (lf 1761367) (lf 9372081021903331885156) (lf 1761367) (lf 1761367)) (node (lf 62129454063665) (lf 891789698342109196) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013838499) (lf 15033491552) (lf 891817186132803646) (lf 12013838499)) (node (lf 105015911211163) (lf 9371909862027747311674) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725718605909) (lf 1130524463084568602) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105000063196) (lf 693636811356061718) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 204807) (lf 3309863) (lf 990876586591518746) (lf 204807)) (node (lf 12550774955) (lf 136350985551916) (lf 12550774955) (lf 12550774955)) (node (lf 127007486173379) (lf 927853680941187148) (lf 127007486173379) (lf 127007486173379)) (node (lf 1062977070778040484) (lf 1022425979815510078) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 3288473615) (lf 3490135) (lf 8117315080136474017828) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 9371927869829187059758) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1062970472097464460) (lf 1144034160575987796) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1859787) (lf 7969714092754625363980) (lf 1859787) (lf 1859787))) (node (node (lf 14698373275) (lf 810742499852582956) (lf 8117450194722365145136) (lf 14698373275)) (node (lf 105015642841255) (lf 139650191573046) (lf 105015642841255) (lf 105015642841255)) (node (lf 972895731106496662) (lf 1022418279878557708) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1859795) (lf 6493947546356924235790) (lf 1859795) (lf 1859795))) (node (node (lf 99517413499043) (lf 112159112200268) (lf 108857960038470) (lf 99517413499043)) (node (lf 8389107757) (lf 123158993305676) (lf 8389107757) (lf 8389107757)) (node (lf 139103322218715) (lf 137999447474208) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523849841) (lf 792716003158392854) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1253521) (lf 3473717) (lf 8117315077937450762272) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 9371954890327439704108) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047094345) (lf 1035940071998275660) (lf 7047094345) (lf 7047094345)) (node (lf 1044962122311188646) (lf 138003205521488) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 188435) (lf 3514795) (lf 6936768496512700645414) (lf 188435)) (node (lf 97318457376912) (lf 12080283700) (lf 97318457376912) (lf 97318457376912)) (node (lf 1071970524325265550) (lf 9298167937122211463254) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7315497005) (lf 6936768482219049484300) (lf 7315497005) (lf 7315497005))) (node (node (lf 499725) (lf 95666438012974) (lf 846777891324133432) (lf 499725)) (node (lf 94300641405253634983526424) (lf 1144014369366868022) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 123709622509721) (lf 1022424877082640398) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121147447) (lf 6789194530728616263694) (lf 8121147447) (lf 8121147447))) (node (node (lf 88858040197222780681601030) (lf 125353251864660) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819325111) (lf 139651802185806) (lf 12819325111) (lf 12819325111)) (node (lf 69825364451407) (lf 1022418281623388198) (lf 69825364451407) (lf 69825364451407)) (node (lf 3416479) (lf 1044917583902015510) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548899) (lf 3195157) (lf 6936768489915630878746) (lf 548899)) (node (lf 2751782949) (lf 139647037456496) (lf 2751782949) (lf 2751782949)) (node (lf 1613893) (lf 126458467762266) (lf 1613893) (lf 1613893)) (node (lf 6510321697) (lf 96763667791920) (lf 6510321697) (lf 6510321697))) (node (node (lf 1155085) (lf 3260741) (lf 7231970441589584003104) (lf 1155085)) (node (lf 8707709976289488486540) (lf 117659421818926) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893198019) (lf 9150566958536455831630) (lf 13893198019) (lf 13893198019)) (node (lf 136904835915945) (lf 7010402336126691033100) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14429642899) (lf 3482023) (lf 91265773994022) (lf 14429642899)) (node (lf 4094107701) (lf 963869283820683316) (lf 4094107701) (lf 4094107701)) (node (lf 5704933395) (lf 1035951067114553440) (lf 5704933395) (lf 5704933395)) (node (lf 16040911055) (lf 846753702068322316) (lf 16040911055) (lf 16040911055))) (node (node (lf 1318945) (lf 100064618741814) (lf 882808887366418492) (lf 1318945)) (node (lf 94905178124558541550665754) (lf 8265069188806141919290) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733373595) (lf 1022405086678351898) (lf 121510733373595) (lf 121510733373595)) (node (lf 1024123) (lf 7969885230639977381902) (lf 1024123) (lf 1024123)))) (node (node (node (lf 7158066364012550996100) (lf 3277089) (lf 8117414153830718210074) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 102266124582956) (lf 15637749925) (lf 15637749925)) (node (lf 56630687883331) (lf 15435956326) (lf 56630687883331) (lf 56630687883331)) (node (lf 1876195) (lf 103360737443900) (lf 1876195) (lf 1876195))) (node (node (lf 96216999387275) (lf 3440975) (lf 891800692518862880) (lf 96216999387275)) (node (lf 105015240155303) (lf 8486430111093989425198) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939107644646129676) (lf 1008923970718318676) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811051) (lf 6789095450437302304780) (lf 811051) (lf 811051))) (node (node (lf 12416393367) (lf 3473789) (lf 8117414165925346115632) (lf 12416393367)) (node (lf 31339772698647) (lf 9297996782744185028662) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 9372081023002843512934) (lf 48934106488855) (lf 48934106488855)) (node (lf 958547) (lf 1044912086343876620) (lf 958547) (lf 958547))) (node (node (lf 8338730055520019054755) (lf 15436128358) (lf 8117540274411494113342) (lf 8338730055520019054755)) (node (lf 9224218816401005428890) (lf 1008908578629353530) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389369947) (lf 1022413883174158368) (lf 8389369947) (lf 8389369947)) (node (lf 2089087) (lf 720658409120333846) (lf 2089087) (lf 2089087)))) (node (node (node (lf 335897) (lf 3440941) (lf 972862188216320026) (lf 335897)) (node (lf 11745452171) (lf 7896125292435443646508) (lf 11745452171) (lf 11745452171)) (node (lf 8486430125394151096454) (lf 1008918473160163404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 124807723745348) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 3277145) (lf 7010555471708161441828) (lf 5435957261)) (node (lf 1450033) (lf 1035923579323858990) (lf 1450033) (lf 1450033)) (node (lf 52232238784583) (lf 1117018059967332436) (lf 52232238784583) (lf 52232238784583)) (node (lf 1663147) (lf 6493992581253686394892) (lf 1663147) (lf 1663147))) (node (node (lf 270363) (lf 94566926155820) (lf 990888681219424304) (lf 270363)) (node (lf 855785096552530070) (lf 9371864823832450269238) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 53332287348821) (lf 1022425976460066828) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121131109) (lf 7305604285601620901902) (lf 8121131109) (lf 8121131109))) (node (node (lf 125905692598437) (lf 1117004866700378188) (lf 990910671452045392) (lf 125905692598437)) (node (lf 139100905971885) (lf 136353133035596) (lf 139100905971885) (lf 139100905971885)) (node (lf 138553499295962) (lf 1022418281489170468) (lf 138553499295962) (lf 138553499295962)) (node (lf 8523751521) (lf 828744800177422358) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1646745) (lf 3211577) (lf 7010555469509138186272) (lf 1646745)) (node (lf 103915728511147) (lf 98967723868206) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638012103) (lf 9372081008709192351820) (lf 15638012103) (lf 15638012103)) (node (lf 66527500755045) (lf 16845094992) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013723795) (lf 3457381) (lf 8117360117232259432486) (lf 12013723795)) (node (lf 3959857203) (lf 125356405981236) (lf 3959857203) (lf 3959857203)) (node (lf 44535523156041) (lf 9371972927815693402198) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980484301) (lf 792710505600253964) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805797015) (lf 12080685108) (lf 882806687403638840) (lf 10805797015)) (node (lf 101717107974297) (lf 113262180548666) (lf 101717107974297) (lf 101717107974297)) (node (lf 136904298930329) (lf 1022435872199081998) (lf 136904298930329) (lf 136904298930329)) (node (lf 7986798679) (lf 8117360104038119899150) (lf 7986798679) (lf 7986798679))) (node (node (lf 88859811120685952352403462) (lf 139647037456468) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17114325179) (lf 15301640276) (lf 17114325179) (lf 17114325179)) (node (lf 12913288357932669026382) (lf 1022424878693253158) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3383707) (lf 6789122479731647971354) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 3162391) (lf 792718202181648410) (lf 1335429)) (node (lf 3288670245) (lf 1144052852877934716) (lf 3288670245) (lf 3288670245)) (node (lf 11953868503918762827842) (lf 139652607492186) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 6510223393) (lf 1022421581366280248) (lf 6510223393) (lf 6510223393))) (node (node (lf 112711552868493) (lf 3211591) (lf 846764697184600096) (lf 112711552868493)) (node (lf 34637904994347) (lf 126455514972206) (lf 34637904994347) (lf 34637904994347)) (node (lf 14698504331) (lf 1008919573745631310) (lf 14698504331) (lf 14698504331)) (node (lf 1117020816129425576) (lf 7969633027961332547596) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1253401) (lf 3424627) (lf 6936804530807277813808) (lf 1253401)) (node (lf 103916265447603) (lf 1008905280094470196) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134419) (lf 1035953266137808996) (lf 14430134419) (lf 14430134419)) (node (lf 16040714415) (lf 8117423153333391573004) (lf 16040714415) (lf 16040714415))) (node (node (lf 15100813465) (lf 13691297868) (lf 990895278289190972) (lf 15100813465)) (node (lf 105016045559987) (lf 963872580610719802) (lf 105016045559987) (lf 105016045559987)) (node (lf 9224362949183415074970) (lf 846761398985261082) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2072827) (lf 78071634460686) (lf 2072827) (lf 2072827)))) (node (node (node (lf 122887) (lf 3195173) (lf 8117423161029972967450) (lf 122887)) (node (lf 1400875) (lf 113261241024556) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 16643981424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 990895278759051324) (lf 1876069) (lf 1876069))) (node (node (lf 11745222795) (lf 3260753) (lf 87967239110688) (lf 11745222795)) (node (lf 131404458762415) (lf 1144009971320127534) (lf 131404458762415) (lf 131404458762415)) (node (lf 121509793849485) (lf 1117010363385823316) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941731) (lf 8117261023746805940236) (lf 1941731) (lf 1941731))) (node (node (lf 14564139161) (lf 3383707) (lf 7305766433879904206896) (lf 14564139161)) (node (lf 93696104730989123407855638) (lf 12214501430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 124805710831654) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974899) (lf 8560280119092047478796) (lf 974899) (lf 974899))) (node (node (lf 55528894308389) (lf 16644087928) (lf 891820484667686980) (lf 55528894308389)) (node (lf 4094124085) (lf 1144016568390123578) (lf 4094124085) (lf 4094124085)) (node (lf 68725987057741) (lf 1022424878290599968) (lf 68725987057741) (lf 68725987057741)) (node (lf 8523604031) (lf 6789149499130388987926) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1187975) (lf 3408175) (lf 6493992592248802672672) (lf 1187975)) (node (lf 1417261) (lf 9298077842039919706156) (lf 1417261) (lf 1417261)) (node (lf 4899528773) (lf 963882477960216652) (lf 4899528773) (lf 4899528773)) (node (lf 108202919607636519910162470) (lf 1044959921273897028) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 9731956877) (lf 3440987) (lf 8560081973902582349860) (lf 9731956877)) (node (lf 11216124826914795094032) (lf 100067638165556) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232104534031) (lf 1144050653250650196) (lf 52232104534031) (lf 52232104534031)) (node (lf 8389533805) (lf 738667310071709708) (lf 8389533805) (lf 8389533805))) (node (node (lf 499739) (lf 11678031918) (lf 990888681353740336) (lf 499739)) (node (lf 1515577) (lf 9371873831031705026614) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 1022438071088152588) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389566549) (lf 6493974567954688507918) (lf 8389566549) (lf 8389566549))) (node (node (lf 8412490009117514285188) (lf 1035941173053407310) (lf 127550328914000) (lf 8412490009117514285188)) (node (lf 138551150149804) (lf 117661569302606) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332690034775) (lf 1022424878559035428) (lf 53332690034775) (lf 53332690034775)) (node (lf 8121098337) (lf 8117414151631694954518) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 1006739467) (lf 3326265) (lf 7969786161343779700768) (lf 1006739467)) (node (lf 103915728511141) (lf 8264961095818015064110) (lf 103915728511141) (lf 103915728511141)) (node (lf 1044953874296258756) (lf 1035941170838667342) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129454243881) (lf 124809066037336) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 945853788618670227) (lf 3457383) (lf 828753597209968678) (lf 945853788618670227)) (node (lf 3691405331) (lf 138550545711156) (lf 3691405331) (lf 3691405331)) (node (lf 62127843434569) (lf 1008926170815397978) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 6936804511016068513804) (lf 1957999) (lf 1957999))) (node (node (lf 12819112087) (lf 98964972666932) (lf 101161378644024) (lf 12819112087)) (node (lf 136901614280873) (lf 123157785346106) (lf 136901614280873) (lf 136901614280873)) (node (lf 1117012018962432152) (lf 1022401787874983958) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121147497) (lf 7010609502809062080526) (lf 8121147497) (lf 8121147497))) (node (node (lf 127005338443943) (lf 117656804786262) (lf 127005338443943) (lf 127005338443943)) (node (lf 17114325167) (lf 16912449620) (lf 17114325167) (lf 17114325167)) (node (lf 6510338141) (lf 1022435873809694758) (lf 6510338141) (lf 6510338141)) (node (lf 3260681) (lf 7969714100451206758426) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335431) (lf 3293463) (lf 8560081968405024210970) (lf 1335431)) (node (lf 7046832169) (lf 98967589650476) (lf 7046832169) (lf 7046832169)) (node (lf 125907840311491) (lf 136354475212896) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709823844512) (lf 1022435875017654328) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 918828891447050372) (lf 3375437) (lf 7969849211738563002400) (lf 918828891447050372)) (node (lf 25841409253391) (lf 139649654702126) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388921869) (lf 9371972923417646891086) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117020815994978472) (lf 6493929530858903093260) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 5972893719) (lf 3449251) (lf 8117396151526836600880) (lf 5972893719)) (node (lf 846777897163571364) (lf 9371981916323250487348) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6241853525) (lf 1135032458745348196) (lf 6241853525) (lf 6241853525)) (node (lf 62129722695761) (lf 8560172032700990390284) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2617548835) (lf 1106004) (lf 990895278423507004) (lf 2617548835)) (node (lf 103916399648923) (lf 8043744288718243676218) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555817037) (lf 124804905173018) (lf 53332555817037) (lf 53332555817037)) (node (lf 2072701) (lf 5903651740395191353366) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1171591) (lf 3162407) (lf 891797393983979546) (lf 1171591)) (node (lf 3959808043) (lf 123156845821996) (lf 3959808043) (lf 3959808043)) (node (lf 118211393167559) (lf 139654620758136) (lf 118211393167559) (lf 118211393167559)) (node (lf 107598678076771388835266596) (lf 124807186989116) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7600842263877932630150) (lf 3473749) (lf 990879885260718112) (lf 7600842263877932630150)) (node (lf 131403384938639) (lf 9298122879135705120814) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629901) (lf 1026940568519524436) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958115) (lf 6789122472035066576908) (lf 1958115) (lf 1958115))) (node (node (lf 12550627475) (lf 3506559) (lf 855780692532379696) (lf 12550627475)) (node (lf 101717107957911) (lf 126456051843126) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 1022405085738827788) (lf 119311441649815) (lf 119311441649815)) (node (lf 111830139851395718072385586) (lf 675618014800035854) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10773348927599102173218) (lf 16912539772) (lf 1044942872669454404) (lf 10773348927599102173218)) (node (lf 8389107771) (lf 113263388508236) (lf 8389107771) (lf 8389107771)) (node (lf 6241820749) (lf 1022435873407041568) (lf 6241820749) (lf 6241820749)) (node (lf 17114808510) (lf 6789194535126662774806) (lf 17114808510) (lf 17114808510)))) (node (node (node (lf 1187973) (lf 3244337) (lf 8117306070738196004896) (lf 1187973)) (node (lf 33538393350157) (lf 1144008871808499756) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436416069) (lf 8486511192379956658252) (lf 5436416069) (lf 5436416069)) (node (lf 128108608413863) (lf 1022438074980466758) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879456909) (lf 3244383) (lf 846766896207855652) (lf 11879456909)) (node (lf 797232803100295312) (lf 837768494254080052) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 113813078204559) (lf 9150566962934502342742) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315693645) (lf 7010510422517748121612) (lf 7315693645) (lf 7315693645))) (node (node (lf 499745) (lf 95666437783598) (lf 7231970454783723536440) (lf 499745)) (node (lf 66524279136297) (lf 9371927874227233570870) (lf 66524279136297) (lf 66524279136297)) (node (lf 103972048137830297584074776) (lf 1022401787338113038) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7852433461) (lf 720654012013346830) (lf 7852433461) (lf 7852433461))) (node (node (lf 1368103) (lf 117653516222471) (lf 1368103) (lf 1368103)) (node (lf 69823216705583) (lf 126457662455886) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701911) (lf 1022435873675477028) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195139) (lf 891795195900248086) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10403029131) (lf 3473723) (lf 6936804522011184791584) (lf 10403029131)) (node (lf 130304812916909) (lf 8043618181331607306286) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107537483) (lf 8043744299713359953998) (lf 6107537483) (lf 6107537483)) (node (lf 66527500738633) (lf 138003474006108) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1237015) (lf 3342697) (lf 7969840207837843128358) (lf 1237015)) (node (lf 12148170899) (lf 9371864822732938641460) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418129) (lf 9298194960918998990938) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584210991) (lf 828739302619283468) (lf 7584210991) (lf 7584210991))) (node (node (lf 12819062927) (lf 98964972896308) (lf 1044936275599802424) (lf 12819062927)) (node (lf 1116994424628740248) (lf 136351925076026) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 52233044189211) (lf 1022420479572934678) (lf 52233044189211) (lf 52233044189211)) (node (lf 66527500640313) (lf 8560136005003482988558) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 127005875298467) (lf 1026943869403299936) (lf 127005875298467) (lf 127005875298467)) (node (lf 5570617411) (lf 125358687682646) (lf 5570617411) (lf 5570617411)) (node (lf 6510338129) (lf 1130506872374657072) (lf 6510338129) (lf 6510338129)) (node (lf 3244301) (lf 6493992588950267789338) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 286731) (lf 3293455) (lf 747682205907861530) (lf 286731)) (node (lf 8486322024707362447494) (lf 126452763590758) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14161600707) (lf 139652339056726) (lf 14161600707) (lf 14161600707)) (node (lf 53332555800609) (lf 96765278289968) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 11476885643) (lf 3547567) (lf 828750298675085344) (lf 11476885643)) (node (lf 6936768500368374268044) (lf 112161863598126) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980291) (lf 9371909873022863589454) (lf 13758980291) (lf 13758980291)) (node (lf 136904835916005) (lf 6124958620587021942796) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12282175639) (lf 3506539) (lf 8560172046994641551398) (lf 12282175639)) (node (lf 12550824083) (lf 963869282075836468) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 9372081016405773746266) (lf 1728595) (lf 1728595)) (node (lf 8523735087) (lf 846753701128798220) (lf 8523735087) (lf 8523735087))) (node (node (lf 104464343318670) (lf 12214902838) (lf 855787289602146364) (lf 104464343318670)) (node (lf 34638710399003) (lf 9298077849736501100602) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584825607806998102042) (lf 1022438071759241238) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16711876792) (lf 882783597659455502) (lf 16711876792) (lf 16711876792)))) (node (node (node (lf 1335443) (lf 3178785) (lf 828747000140202010) (lf 1335443)) (node (lf 15637749927) (lf 7896026213243641315372) (lf 15637749927) (lf 15637749927)) (node (lf 1026932878448541828) (lf 136354743648356) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 843875) (lf 1022424880169648188) (lf 843875) (lf 843875))) (node (node (lf 81605370723237347941498886) (lf 3539277) (lf 8117450185926272122912) (lf 81605370723237347941498886)) (node (lf 91277957943849737030778894) (lf 927837186387722286) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939109294114947140) (lf 9372062995410194464846) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909387) (lf 8559964867118130970636) (lf 909387) (lf 909387))) (node (node (lf 5972959257) (lf 3391869) (lf 7305757426680649449520) (lf 5972959257)) (node (lf 1499191) (lf 8264979114614571089974) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 1135033558256975974) (lf 48934106587207) (lf 48934106587207)) (node (lf 7583965233) (lf 972854491232206860) (lf 7583965233) (lf 7583965233))) (node (node (lf 11476983971) (lf 15301910628) (lf 972881979022901310) (lf 11476983971)) (node (lf 9224227824150620029098) (lf 8265123232001670463546) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241869909) (lf 124804905287706) (lf 6241869909) (lf 6241869909)) (node (lf 139105000063164) (lf 8117261029244364079126) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 204817) (lf 3326247) (lf 84668704227354) (lf 204817)) (node (lf 11611234443) (lf 138550008840236) (lf 11611234443) (lf 11611234443)) (node (lf 127008023044291) (lf 9371873843126332932172) (lf 127008023044291) (lf 127008023044291)) (node (lf 8707908163813707907236) (lf 138001460625470) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 5435957263) (lf 3178841) (lf 747687704405524516) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 1008901981559586862) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854107422429315212) (lf 123152819290196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859755) (lf 8117288045344570212364) (lf 1859755) (lf 1859755))) (node (node (lf 120409073868947) (lf 11543814188) (lf 8560172052492199690288) (lf 120409073868947)) (node (lf 105015642841239) (lf 8265060179407863906358) (lf 105015642841239) (lf 105015642841239)) (node (lf 118761685827734) (lf 846753702403866636) (lf 118761685827734) (lf 118761685827734)) (node (lf 1859763) (lf 6936669404126758780942) (lf 1859763) (lf 1859763))) (node (node (lf 125905692565667) (lf 963882479503720524) (lf 1044943972181082182) (lf 125905692565667)) (node (lf 103916399665325) (lf 125358016593996) (lf 103916399665325) (lf 103916399665325)) (node (lf 139103053766861) (lf 1044959918857977888) (lf 139103053766861) (lf 139103053766861)) (node (lf 8523849825) (lf 8117360108436166410262) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1384593) (lf 3424567) (lf 747685505382268960) (lf 1384593)) (node (lf 90673421238057828838834188) (lf 1026915280557473836) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047159881) (lf 1144026463994773580) (lf 7047159881) (lf 7047159881)) (node (lf 1071983720075411622) (lf 124809334456400) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 221203) (lf 3375461) (lf 7010555472807673069606) (lf 221203)) (node (lf 97318323159184) (lf 117659824472116) (lf 97318323159184) (lf 97318323159184)) (node (lf 130855776895118) (lf 9371954913417183887446) (lf 130855776895118) (lf 130855776895118)) (node (lf 16980484325) (lf 7010555458514021908492) (lf 16980484325) (lf 16980484325))) (node (node (lf 761869) (lf 95666572230702) (lf 855785089639366712) (lf 761869)) (node (lf 11511308765289750265880) (lf 9298276005921082507318) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136903762043081) (lf 1022425976594284558) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523800679) (lf 6936768483318561112078) (lf 8523800679) (lf 8523800679))) (node (node (lf 88859811084653856798556166) (lf 9060614228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551866551) (lf 14362001492) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364418639) (lf 846767996055027750) (lf 69825364418639) (lf 69825364418639)) (node (lf 3449251) (lf 972859989193064470) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 9518817198302440800262) (lf 3227925) (lf 7010555466210603302938) (lf 9518817198302440800262)) (node (lf 3288670247) (lf 1135043454599921784) (lf 3288670247) (lf 3288670247)) (node (lf 55530505150531) (lf 14630649946) (lf 55530505150531) (lf 55530505150531)) (node (lf 6510288977) (lf 1044959919931719728) (lf 6510288977) (lf 6510288977))) (node (node (lf 5167751181) (lf 3293509) (lf 846764696245076000) (lf 5167751181)) (node (lf 8707709974640019669132) (lf 119858445107246) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698537163) (lf 9298140911126400680014) (lf 14698537163) (lf 14698537163)) (node (lf 136904835899593) (lf 7231763265011608305676) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 118209782145171) (lf 3539313) (lf 1044926379995037734) (lf 118209782145171)) (node (lf 3825639461) (lf 9298122882434240004148) (lf 3825639461) (lf 3825639461)) (node (lf 6107619411) (lf 9298194964217533874272) (lf 6107619411) (lf 6107619411)) (node (lf 16040911023) (lf 8560136003903971360780) (lf 16040911023) (lf 16040911023))) (node (node (lf 6509830169) (lf 12483338298) (lf 891816085681651772) (lf 6509830169)) (node (lf 94905178124558541550600218) (lf 927843785336537146) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126020867820241098) (lf 1022408385213284378) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1040507) (lf 8117459183229922230286) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1155205) (lf 3326241) (lf 8560136011600552755226) (lf 1155205)) (node (lf 12416589993) (lf 837764096207568940) (lf 12416589993) (lf 12416589993)) (node (lf 56630687948871) (lf 136354877866086) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892579) (lf 124807186874428) (lf 1892579) (lf 1892579))) (node (node (lf 11745239183) (lf 3457359) (lf 8117459193125526880288) (lf 11745239183)) (node (lf 97318524477583) (lf 9371873826633658515502) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114897932) (lf 1026938369496236116) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 614443) (lf 6936669403027247153164) (lf 614443) (lf 614443))) (node (node (lf 14563877015) (lf 3506557) (lf 846773493277622320) (lf 14563877015)) (node (lf 34638307680279) (lf 9371783759039157452854) (lf 34638307680279) (lf 34638307680279)) (node (lf 47834326425623) (lf 1135043453861691504) (lf 47834326425623) (lf 47834326425623)) (node (lf 958515) (lf 8117540246923703418892) (lf 958515) (lf 958515))) (node (node (lf 1351717) (lf 1089648) (lf 972881979425620030) (lf 1351717)) (node (lf 9224227823600260169882) (lf 9371954898024021098554) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555767885) (lf 1022418281220735008) (lf 53332555767885) (lf 53332555767885)) (node (lf 8523800671) (lf 8117288050842128351254) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 598041) (lf 3457325) (lf 990876586725834778) (lf 598041)) (node (lf 12550758563) (lf 8265060173910305767468) (lf 12550758563) (lf 12550758563)) (node (lf 8486466154191170060422) (lf 112157702914124) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273252903) (lf 138001863278660) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288604689) (lf 3342681) (lf 792723699739787300) (lf 3288604689)) (node (lf 26941189365777) (lf 1135002771931398190) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535523106831) (lf 138546787516500) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224444023323630321834) (lf 6789140486433576091660) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214813709) (lf 963864887317676076) (lf 96763332132912) (lf 2214813709)) (node (lf 828762948696850582) (lf 927841584434233398) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 48934106603593) (lf 76972458377228) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121131093) (lf 693632413309550606) (lf 8121131093) (lf 8121131093))) (node (node (lf 125906229469349) (lf 1117004866834595916) (lf 118753564754000) (lf 125906229469349)) (node (lf 103916332548268) (lf 138552156323916) (lf 103916332548268) (lf 103916332548268)) (node (lf 1135030266232520908) (lf 846766896543399972) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8389599345) (lf 7010609507207108591638) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1646761) (lf 3227961) (lf 7231916398394055458848) (lf 1646761)) (node (lf 103915460059301) (lf 9371756733043346669614) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564270277) (lf 963883575726997582) (lf 14564270277) (lf 14564270277)) (node (lf 57731273498665) (lf 127558583386192) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14161207443) (lf 3506533) (lf 792724800190939174) (lf 14161207443)) (node (lf 3557187619) (lf 126455917625396) (lf 3557187619) (lf 3557187619)) (node (lf 53331750412365) (lf 9298194958719975735382) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484269) (lf 8117360102938608271372) (lf 16980484269) (lf 16980484269))) (node (node (lf 10805797007) (lf 12080021511) (lf 882806688343162936) (lf 10805797007)) (node (lf 136901614297269) (lf 12482936890) (lf 136901614297269) (lf 136901614297269)) (node (lf 1117015867454570696) (lf 1022438071222370318) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7986798647) (lf 792711606051405838) (lf 7986798647) (lf 7986798647))) (node (node (lf 100616656707747) (lf 1008923973335646294) (lf 100616656707747) (lf 100616656707747)) (node (lf 12819292335) (lf 15435874388) (lf 12819292335) (lf 12819292335)) (node (lf 12913288357932668993614) (lf 1022425978204897318) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3178761) (lf 6936696432321592819738) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3211543) (lf 7969786158045244817434) (lf 1597573)) (node (lf 3825541157) (lf 95669054717996) (lf 3825541157) (lf 3825541157)) (node (lf 11953940561512800755778) (lf 125359358771296) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 123709890961569) (lf 1022424879901212728) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 774698310208405636) (lf 3227975) (lf 8560136014899087638560) (lf 774698310208405636)) (node (lf 34637904994343) (lf 11677859886) (lf 34637904994343) (lf 34637904994343)) (node (lf 8043708269824413548682) (lf 9298167932724164952142) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1049465172316979368) (lf 8117206980551277395980) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 204823) (lf 3473779) (lf 7010591507102250238000) (lf 204823)) (node (lf 101716973740197) (lf 9150611980239078457396) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569923) (lf 9150621013826612281444) (lf 14698569923) (lf 14698569923)) (node (lf 1144045712428351662) (lf 855760901323079692) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 15100813457) (lf 13691314252) (lf 103360401899580) (lf 15100813457)) (node (lf 105016045559979) (lf 102262098264122) (lf 105016045559979) (lf 105016045559979)) (node (lf 1126020317460381850) (lf 1022420479841370138) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2089211) (lf 1044913185855504398) (lf 2089211) (lf 2089211)))) (node (node (node (lf 188423) (lf 3227941) (lf 855768597904474138) (lf 188423)) (node (lf 3154485291) (lf 11543412780) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821735768226848774) (lf 16912449648) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731139018789) (lf 1022438074309378108) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13892706443) (lf 3342673) (lf 1044923081460154400) (lf 13892706443)) (node (lf 131403519221903) (lf 8043744282121173909550) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306960629957) (lf 1135024762163740756) (lf 130306960629957) (lf 130306960629957)) (node (lf 2056429) (lf 693631314737446924) (lf 2056429) (lf 2056429))) (node (node (lf 972878685320454294) (lf 3408255) (lf 855780691592855600) (lf 972878685320454294)) (node (lf 93696104730988573316399126) (lf 117659958689846) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038389123694614) (lf 138001326563388) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 811091) (lf 6124994650483552600078) (lf 811091) (lf 811091))) (node (node (lf 55528894341157) (lf 16643981319) (lf 8560181070686570725444) (lf 55528894341157)) (node (lf 68723570860085) (lf 9298276008120105762874) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321741) (lf 1022425977802244128) (lf 6510321741) (lf 6510321741)) (node (lf 115457101795695841518534718) (lf 7305658333195195957270) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1253511) (lf 3440943) (lf 6789140497428692369440) (lf 1253511)) (node (lf 24741897609229) (lf 8265069181109560524844) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416071) (lf 8265123241897275113548) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563297027211302) (lf 1044942873944719428) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10805715087) (lf 3473755) (lf 828752496758816804) (lf 10805715087)) (node (lf 11216124826914660876304) (lf 7896026217641687826484) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232104501263) (lf 1144052852273938516) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584194637) (lf 738667311011233804) (lf 7584194637) (lf 7584194637))) (node (node (lf 761883) (lf 11678048302) (lf 8560280138883256778800) (lf 761883)) (node (lf 31339772813353) (lf 8486466144289054965814) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526963769429) (lf 76972458491916) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389566517) (lf 6789122473134578204686) (lf 8389566517) (lf 8389566517))) (node (node (lf 8412526037914533249156) (lf 113258624057422) (lf 1044953867785846872) (lf 8412526037914533249156)) (node (lf 1564735) (lf 119860592590926) (lf 1564735) (lf 1564735)) (node (lf 53332690034767) (lf 1022425978070679588) (lf 53332690034767) (lf 53332690034767)) (node (lf 14167666970339759226976) (lf 855766397941694486) (lf 14167666970339759226976) (lf 14167666970339759226976)))) (node (node (node (lf 1812062219) (lf 3359035) (lf 8117360113933724549152) (lf 1812062219)) (node (lf 97318390243469) (lf 819750797209681966) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 113257214541902) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 1044959922616074328) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 696345) (lf 3506535) (lf 8560118003799113007142) (lf 696345)) (node (lf 12282405043) (lf 139650057355316) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192783) (lf 9298167939321234718810) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211047) (lf 7010591487311040937996) (lf 7584211047) (lf 7584211047))) (node (node (lf 12819112079) (lf 1008905281503756340) (lf 1044936275599687736) (lf 12819112079)) (node (lf 136901614280857) (lf 125356808634426) (lf 136901614280857) (lf 136901614280857)) (node (lf 9150593986187843141784) (lf 1022405086409916438) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121032793) (lf 846754800640425998) (lf 8121032793) (lf 8121032793))) (node (node (lf 127005875314855) (lf 1117010364392734806) (lf 127005875314855) (lf 127005875314855)) (node (lf 1144019321196298414) (lf 17046683732) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332690018385) (lf 1022418282294476848) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293449) (lf 8117288053041151606810) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3326231) (lf 6936804518712649908250) (lf 1597575)) (node (lf 7046897705) (lf 7527082324569524437036) (lf 7046897705) (lf 7046897705)) (node (lf 125907840344261) (lf 138553498501216) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101296800) (lf 1044959920468590648) (lf 15101296800) (lf 15101296800))) (node (node (lf 918828891648401540) (lf 3391821) (lf 8117423164328507850784) (lf 918828891648401540)) (node (lf 34637770743823) (lf 7600977388355065577518) (lf 34637770743823) (lf 34637770743823)) (node (lf 51132727140421) (lf 9371981930616901648462) (lf 51132727140421) (lf 51132727140421)) (node (lf 893027) (lf 6936651388628737638412) (lf 893027) (lf 893027))) (node (node (lf 270361) (lf 3473785) (lf 828759094768107568) (lf 270361)) (node (lf 103366442524850) (lf 1144013269855240244) (lf 103366442524850) (lf 103366442524850)) (node (lf 5973385285) (lf 1144039658134306916) (lf 5973385285) (lf 5973385285)) (node (lf 7584194609) (lf 891789697402585100) (lf 7584194609) (lf 7584194609))) (node (node (lf 87650737709102135901454371) (lf 14362386518) (lf 1044938474623057980) (lf 87650737709102135901454371)) (node (lf 103916399583387) (lf 8265105217603160948794) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057755) (lf 137999044706330) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389500989) (lf 6493947550754970746902) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1237127) (lf 3211559) (lf 8117459189826991996954) (lf 1237127)) (node (lf 3959775243) (lf 125355869110316) (lf 3959775243) (lf 3959775243)) (node (lf 127007486189767) (lf 139654889193596) (lf 127007486189767) (lf 127007486189767)) (node (lf 130307766132901) (lf 1044938474623098940) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1187857) (lf 3490133) (lf 8560280130087163756576) (lf 1187857)) (node (lf 131404458745999) (lf 9371909855430677545006) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062970472097464516) (lf 119854284357716) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056431) (lf 6936696424625011425292) (lf 2056431) (lf 2056431))) (node (node (lf 14698111123) (lf 3539327) (lf 8560145030894435418160) (lf 14698111123)) (node (lf 105015777091751) (lf 12214730806) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 1022407284762116108) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056419) (lf 7969669057857863204878) (lf 2056419) (lf 2056419))) (node (node (lf 10773348927599370608674) (lf 17046741118) (lf 990899676470018116) (lf 10773348927599370608674)) (node (lf 4094074925) (lf 13690896460) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 1022438072430329888) (lf 8389369941) (lf 8389369941)) (node (lf 140204511707326) (lf 6936768487716607623190) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1253509) (lf 3260721) (lf 8560027928508030550048) (lf 1253509)) (node (lf 33538124849165) (lf 963864885774172204) (lf 33538124849165) (lf 33538124849165)) (node (lf 5973286981) (lf 9298167931624653324364) (lf 5973286981) (lf 5973286981)) (node (lf 131407143297191) (lf 124807858077766) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879587985) (lf 3277151) (lf 8117423166527531106340) (lf 11879587985)) (node (lf 97318457409704) (lf 9371783757939645825076) (lf 97318457409704) (lf 97318457409704)) (node (lf 131405532684431) (lf 9298140915524447191126) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315693613) (lf 747674509326467084) (lf 7315693613) (lf 7315693613))) (node (node (lf 761889) (lf 963865986829303854) (lf 846777890384609336) (lf 761889)) (node (lf 66524279119913) (lf 1008906379606097974) (lf 66524279119913) (lf 66524279119913)) (node (lf 103972048137830297449857048) (lf 1022405085873045518) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8523817079) (lf 6494001589552452780046) (lf 8523817079) (lf 8523817079))) (node (node (lf 56628540153895) (lf 117656804573268) (lf 56628540153895) (lf 56628540153895)) (node (lf 69823216672815) (lf 13825343566) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701903) (lf 124805576376356) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260675) (lf 972859988790345750) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11476770955) (lf 3506491) (lf 7010591498306157215776) (lf 11476770955)) (node (lf 103915460010125) (lf 8264979110216524578862) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167996939) (lf 8265105228598277226574) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642313) (lf 1044959922884509788) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10256632912558071889926) (lf 3359083) (lf 8117414160427787976742) (lf 10256632912558071889926)) (node (lf 12550856883) (lf 7896134304032744914996) (lf 12550856883) (lf 12550856883)) (node (lf 62128917192777) (lf 9371981937213971415130) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735143) (lf 8117396131735627300876) (lf 8523735143) (lf 8523735143))) (node (node (lf 12819030159) (lf 1116991672560844852) (lf 7231979464182001549372) (lf 12819030159)) (node (lf 9150418326558640242840) (lf 138550948364346) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 104576584825608357357961290) (lf 1022424877619511318) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 113643491687329514818043960) (lf 7305766415188206534670) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 127005875364007) (lf 1035951068658057312) (lf 127005875364007) (lf 127005875364007)) (node (lf 13356277955) (lf 126458199326806) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 1022421580829409328) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162383) (lf 8117306067439661121562) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 548875) (lf 3326223) (lf 8117315074638915878938) (lf 548875)) (node (lf 8486322024707295297670) (lf 126452897808486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161633475) (lf 123159932829786) (lf 14161633475) (lf 14161633475)) (node (lf 6510321745) (lf 138000521101360) (lf 6510321745) (lf 6510321745))) (node (node (lf 13624369291) (lf 3178821) (lf 8560118000500578123808) (lf 13624369291)) (node (lf 8707709976289488486564) (lf 113261375242286) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698520779) (lf 8265123242996786741326) (lf 14698520779) (lf 14698520779)) (node (lf 128108608659625) (lf 6493893502061884063756) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14429659287) (lf 3539307) (lf 891803991993270310) (lf 14429659287)) (node (lf 6863008549520194945170) (lf 1116991671688134708) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5839167571) (lf 8486529217773582450784) (lf 5839167571) (lf 5839167571)) (node (lf 7449731119) (lf 7969840193544191967244) (lf 7449731119) (lf 7449731119))) (node (node (lf 104464343285902) (lf 927841587856785462) (lf 8560145037491505184828) (lf 104464343285902)) (node (lf 33539064487979) (lf 9371864826031473524794) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439179) (lf 124804636852246) (lf 121510733439179) (lf 121510733439179)) (node (lf 136904768684216) (lf 882783598598979598) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 1597587) (lf 3211553) (lf 846761397710192666) (lf 1597587)) (node (lf 11879653541) (lf 8486322023603420708908) (lf 11879653541) (lf 11879653541)) (node (lf 1026932878649892996) (lf 138553766936676) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 811075) (lf 891816086956720188) (lf 811075) (lf 811075))) (node (node (lf 9961593105863934074886) (lf 3359055) (lf 882793494203629600) (lf 9961593105863934074886)) (node (lf 105015240155307) (lf 8043708253324154880046) (lf 105015240155307) (lf 105015240155307)) (node (lf 100344237589254090412032012) (lf 9372081009808703979598) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909355) (lf 5903651734897633214476) (lf 909355) (lf 909355))) (node (node (lf 5973155865) (lf 3416479) (lf 846773492338098224) (lf 5973155865)) (node (lf 34638441930791) (lf 837769593765707830) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775721031) (lf 9298276032309361573990) (lf 52232775721031) (lf 52232775721031)) (node (lf 111225344864161882050265136) (lf 990868890010124300) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12013854883) (lf 15301640199) (lf 990896377800818750) (lf 12013854883)) (node (lf 9224227824150620029082) (lf 9298140900131284402234) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605901) (lf 1022407286104293408) (lf 68725718605901) (lf 68725718605901)) (node (lf 139104999932092) (lf 6493974572352735019030) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 335889) (lf 3375405) (lf 1044919782925271066) (lf 335889)) (node (lf 11745452195) (lf 139649520484396) (lf 11745452195) (lf 11745452195)) (node (lf 127008023109831) (lf 963882476215369804) (lf 127008023109831) (lf 127008023109831)) (node (lf 1044961022799544484) (lf 1130524465500487742) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 2214731789) (lf 3211609) (lf 6789194542823244169252) (lf 2214731789)) (node (lf 8781505959783715618958) (lf 9298167915131978907694) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062970472097415308) (lf 1135030259721961556) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056395) (lf 720652912501719052) (lf 2056395) (lf 2056395))) (node (node (lf 120409073868939) (lf 11543830572) (lf 891809488611885104) (lf 120409073868939)) (node (lf 100617327796375) (lf 918834387058524214) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211594469526) (lf 1022420478901846028) (lf 118211594469526) (lf 118211594469526)) (node (lf 1728691) (lf 7010456380421731205134) (lf 1728691) (lf 1728691))) (node (node (lf 125906229436579) (lf 1008918475777507404) (lf 972886377472131142) (lf 125906229436579)) (node (lf 139100906021045) (lf 126457528238156) (lf 139100906021045) (lf 139100906021045)) (node (lf 139103322218701) (lf 1022408385884373028) (lf 139103322218701) (lf 139103322218701)) (node (lf 8523817073) (lf 792716004097916950) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 1646737) (lf 3473719) (lf 6789194540624220913696) (lf 1646737)) (node (lf 90673421238059478307602444) (lf 1035922479812231212) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13490512069) (lf 9298276018015710412876) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 138003473989712) (lf 1908841) (lf 1908841))) (node (node (lf 1812127763) (lf 3391845) (lf 7305703377987562766374) (lf 1812127763)) (node (lf 1466419) (lf 119858847760436) (lf 1466419) (lf 1466419)) (node (lf 130855776862350) (lf 1026938370301657174) (lf 130855776862350) (lf 130855776862350)) (node (lf 15906676941) (lf 7231916387398939181068) (lf 15906676941) (lf 15906676941))) (node (node (lf 761917) (lf 1116988374025961518) (lf 8117423177522647384120) (lf 761917)) (node (lf 11511308765289616048152) (lf 9372080996614564446262) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043033) (lf 124804099866638) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523800663) (lf 7010555459613533536270) (lf 8523800663) (lf 8523800663))) (node (node (lf 88859811120682653817520134) (lf 136348368306260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819325103) (lf 14630469716) (lf 12819325103) (lf 12819325103)) (node (lf 12913153249393756520526) (lf 1022420480646676518) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3482023) (lf 990874387702579222) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 7231916395095520575514) (lf 1138821)) (node (lf 3825541159) (lf 1144050653720461432) (lf 3825541159) (lf 3825541159)) (node (lf 55531042054213) (lf 136354072559706) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332287299617) (lf 846777891659677752) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 9887797121270329483274) (lf 3342661) (lf 7969840204539308245024) (lf 9887797121270329483274)) (node (lf 8707709976289488437388) (lf 123156980039726) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893197963) (lf 9371927887421373104206) (lf 13893197963) (lf 13893197963)) (node (lf 136904835899561) (lf 7305550241306580729868) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14429905047) (lf 3359091) (lf 972868785286086694) (lf 14429905047)) (node (lf 4094074917) (lf 981883682330198068) (lf 4094074917) (lf 4094074917)) (node (lf 14698602707) (lf 1135030259722092640) (lf 14698602707) (lf 14698602707)) (node (lf 17114718415) (lf 855760900383555596) (lf 17114718415) (lf 17114718415))) (node (node (lf 6509830161) (lf 12483354682) (lf 8560181066288524214332) (lf 6509830161)) (node (lf 94905178115550791936065562) (lf 9298086856935755857978) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126020867820241050) (lf 1022413882771505178) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1007707) (lf 972855590743834638) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1351813) (lf 3522851) (lf 7305766421785276301338) (lf 1351813)) (node (lf 15637815465) (lf 9371783753541599313964) (lf 15637815465) (lf 15637815465)) (node (lf 98530627489893313900199942) (lf 138553901154406) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859779) (lf 972880880249536572) (lf 1859779) (lf 1859779))) (node (node (lf 13892722831) (lf 3178833) (lf 972865486348484640) (lf 13892722831)) (node (lf 131403519221927) (lf 963865983540953134) (lf 131403519221927) (lf 131403519221927)) (node (lf 121509793849541) (lf 1035945568885194836) (lf 121509793849541) (lf 121509793849541)) (node (lf 109412288176133264657432618) (lf 7010456379322219577356) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12416458905) (lf 3539325) (lf 8560136023695180660784) (lf 12416458905)) (node (lf 34638307581975) (lf 112162400469046) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 1144052852273938544) (lf 52232641372183) (lf 52232641372183)) (node (lf 974947) (lf 972854491634925580) (lf 974947) (lf 974947))) (node (node (lf 55528357404707) (lf 917511) (lf 990896377935134782) (lf 55528357404707)) (node (lf 1548349) (lf 9371972912422530613306) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 846764697520144416) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523735135) (lf 720658410059857942) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 598057) (lf 3506477) (lf 8560280126788628873242) (lf 598057)) (node (lf 12550758539) (lf 8486421102795223040044) (lf 12550758539) (lf 12550758539)) (node (lf 8486466157489772093574) (lf 1135019264605585484) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798918) (lf 1022435875822960708) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5436088337) (lf 3359067) (lf 8117360116132747804708) (lf 5436088337)) (node (lf 62125695688749) (lf 1144009971320356910) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232238784527) (lf 139646433362004) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941613) (lf 6936714439023520940044) (lf 1941613) (lf 1941613))) (node (node (lf 6241394715) (lf 1008900883457245228) (lf 1044931877553176624) (lf 6241394715)) (node (lf 855785096552431766) (lf 8265069186607118663734) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 66526426882133) (lf 124803965648908) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131061) (lf 8117261024846317568014) (lf 8121131061) (lf 8121131061))) (node (node (lf 125906229502117) (lf 1144026464598868044) (lf 120952588042320) (lf 125906229502117)) (node (lf 138551150198964) (lf 139651667968076) (lf 138551150198964) (lf 138551150198964)) (node (lf 138553297944780) (lf 1022420480512458788) (lf 138553297944780) (lf 138553297944780)) (node (lf 8389599329) (lf 846759198686937110) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 7379454317793767374980) (lf 3277113) (lf 7305703374689027883040) (lf 7379454317793767374980)) (node (lf 95119232770189) (lf 100067235512366) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012101) (lf 981897974504915022) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642343) (lf 138004279394384) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013756563) (lf 3408231) (lf 8560081975002093977638) (lf 12013756563)) (node (lf 3959873587) (lf 12080513076) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434573) (lf 1135024762163953750) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906480301) (lf 792710506539778060) (lf 15906480301) (lf 15906480301))) (node (node (lf 12819112091) (lf 12080701492) (lf 8560172056890246201400) (lf 12819112091)) (node (lf 136901614297257) (lf 117660227125306) (lf 136901614297257) (lf 136901614297257)) (node (lf 1008925627905540248) (lf 124804099981326) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986667575) (lf 8560081961807954444302) (lf 7986667575) (lf 7986667575))) (node (node (lf 127004935774371) (lf 1026938371845161046) (lf 127004935774371) (lf 127004935774371)) (node (lf 140200551833775) (lf 917588) (lf 140200551833775) (lf 140200551833775)) (node (lf 1843297) (lf 124805710479398) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 7010483408616565243930) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3227927) (lf 8117360110635189665818) (lf 1138823)) (node (lf 7046766629) (lf 783720900679024684) (lf 7046766629) (lf 7046766629)) (node (lf 11953940565910847266882) (lf 126458870415456) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15101296856) (lf 124806918438968) (lf 15101296856) (lf 15101296856))) (node (node (lf 918813498284261508) (lf 3260743) (lf 7305766425083811184672) (lf 918813498284261508)) (node (lf 26941189316623) (lf 136351119769646) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 9371954909019137376334) (lf 1679437) (lf 1679437)) (node (lf 9150634525732254580904) (lf 639588119208902668) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2214797335) (lf 3506547) (lf 7305739412282139934768) (lf 2214797335)) (node (lf 103915996995749) (lf 9371972909123995729972) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698569875) (lf 9298194966416557129828) (lf 14698569875) (lf 14698569875)) (node (lf 7584210993) (lf 8117450174931155845132) (lf 7584210993) (lf 7584210993))) (node (node (lf 123156108083344) (lf 13825515598) (lf 1044938474622943292) (lf 123156108083344)) (node (lf 105016045559963) (lf 1116994970223018042) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810525) (lf 1022424877887946778) (lf 1810525) (lf 1810525)) (node (lf 2056411) (lf 972855591146553358) (lf 2056411) (lf 2056411)))) (node (node (node (lf 319495) (lf 3260709) (lf 8117450182627737239578) (lf 319495)) (node (lf 3959791659) (lf 117659287601196) (lf 3959791659) (lf 3959791659)) (node (lf 98531217821735768159698950) (lf 17046683760) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 107598678076773038304280644) (lf 1130524465366270012) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 113811198697611) (lf 3375445) (lf 8117540257918819696672) (lf 113811198697611)) (node (lf 105015105904783) (lf 8265105211006091182126) (lf 105015105904783) (lf 105015105904783)) (node (lf 121509793800333) (lf 1144031961552699476) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941707) (lf 8559982881516640485388) (lf 1941707) (lf 1941707))) (node (node (lf 1269787) (lf 3441023) (lf 7969849220534656024624) (lf 1269787)) (node (lf 105015777091763) (lf 119858981978166) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441748167) (lf 1022399588180606988) (lf 119311441748167) (lf 119311441748167)) (node (lf 811059) (lf 6493929531958414721038) (lf 811059) (lf 811059))) (node (node (lf 10773132750418941878306) (lf 16644104312) (lf 990899676335702084) (lf 10773132750418941878306)) (node (lf 4094124077) (lf 9372062984415078187066) (lf 4094124077) (lf 4094124077)) (node (lf 8389402717) (lf 124805307826208) (lf 8389402717) (lf 8389402717)) (node (lf 17114808558) (lf 747680006884605974) (lf 17114808558) (lf 17114808558)))) (node (node (node (lf 1384583) (lf 3457327) (lf 7305649331493499338784) (lf 1384583)) (node (lf 33538393350181) (lf 927836088755142700) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973286983) (lf 981896876469731404) (lf 5973286983) (lf 5973286983)) (node (lf 131407277777095) (lf 124807857963078) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879456911) (lf 3490139) (lf 8560118002699601379364) (lf 11879456911)) (node (lf 97318524526761) (lf 9371765743541136310324) (lf 97318524526761) (lf 97318524526761)) (node (lf 100949364644900102929465414) (lf 8265123247394833252438) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194605) (lf 6494001588452941152268) (lf 7584194605) (lf 7584194605))) (node (node (lf 4093861901) (lf 918829990421299246) (lf 1044931877553291312) (lf 4093861901)) (node (lf 31339772813337) (lf 9298122883533751631926) (lf 31339772813337) (lf 31339772813337)) (node (lf 103971162662587912732344344) (lf 124803965763596) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7852564565) (lf 7010483402019495477262) (lf 7852564565) (lf 7852564565))) (node (node (lf 8412526040113556504708) (lf 113258758275150) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 34638576148527) (lf 123159127523406) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701915) (lf 124805576261668) (lf 69825498701915) (lf 69825498701915)) (node (lf 1729451534465302624) (lf 8117423158830949711894) (lf 1729451534465302624) (lf 1729451534465302624)))) (node (node (node (lf 2885804043) (lf 3391803) (lf 792721501656055840) (lf 2885804043)) (node (lf 130304007577765) (lf 9297978763947629002798) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302231115) (lf 1117005965339295822) (lf 5302231115) (lf 5302231115)) (node (lf 62129454227529) (lf 120952923603036) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 696373) (lf 3178857) (lf 7010609516003201613862) (lf 696373)) (node (lf 12550840499) (lf 7600977391653600460852) (lf 12550840499) (lf 12550840499)) (node (lf 62127843434513) (lf 9371954915616207143002) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523751535) (lf 7231952416195958210572) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403111055) (lf 1026919680013271092) (lf 972878680890736696) (lf 10403111055)) (node (lf 833265998702641304) (lf 126456320278586) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1117015867454455960) (lf 1022418280549646358) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8121032761) (lf 7969840194643703595022) (lf 8121032761) (lf 8121032761))) (node (node (lf 100617059360931) (lf 119854284357639) (lf 100617059360931) (lf 100617059360931)) (node (lf 1597507) (lf 119861129461846) (lf 1597507) (lf 1597507)) (node (lf 6510338137) (lf 846773493613166640) (lf 6510338137) (lf 6510338137)) (node (lf 3326217) (lf 720660609083113498) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204363) (lf 3375389) (lf 7010591495007622332442) (lf 1204363)) (node (lf 11342766245) (lf 8264952087519248678956) (lf 11342766245) (lf 11342766245)) (node (lf 918844288368394372) (lf 139653010145376) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101264032) (lf 855787289937690684) (lf 15101264032) (lf 15101264032))) (node (node (lf 1171471) (lf 3440973) (lf 855771896439357472) (lf 1171471)) (node (lf 34637770711055) (lf 8265060175009817395246) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388872717) (lf 1135020364117442638) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007725) (lf 675616915288408076) (lf 1007725) (lf 1007725))) (node (node (lf 466969) (lf 3187075) (lf 8560118009296671146032) (lf 466969)) (node (lf 101167217918116) (lf 9372062981116543303732) (lf 101167217918116) (lf 101167217918116)) (node (lf 6241820741) (lf 9298276031209849946212) (lf 6241820741) (lf 6241820741)) (node (lf 7584161873) (lf 7969885229540465754124) (lf 7584161873) (lf 7584161873))) (node (node (lf 11208532131) (lf 14630821978) (lf 882809985938522174) (lf 11208532131)) (node (lf 105015911276715) (lf 963872582355566650) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321755) (lf 1022435873004388378) (lf 6510321755) (lf 6510321755)) (node (lf 114852565098911132447113276) (lf 6936669408524805292054) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1368199) (lf 3227943) (lf 891797394923503642) (lf 1368199)) (node (lf 11745468587) (lf 126455380754476) (lf 11745468587) (lf 11745468587)) (node (lf 127008023060679) (lf 8043708269816829296716) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108474179749) (lf 1044959920737026108) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1140973581) (lf 3424599) (lf 1044923081460269088) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 8265123225404600696878) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 990904631520952460) (lf 1117012562409111636) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1958091) (lf 7010483400919983849484) (lf 1958091) (lf 1958091))) (node (node (lf 12550627467) (lf 3277185) (lf 882802289357127728) (lf 12550627467)) (node (lf 105015777091735) (lf 136351656640566) (lf 105015777091735) (lf 105015777091735)) (node (lf 118761685926086) (lf 1022408384273760268) (lf 118761685926086) (lf 118761685926086)) (node (lf 2056403) (lf 675618015739559950) (lf 2056403) (lf 2056403))) (node (node (lf 10773348927599370633253) (lf 17046683655) (lf 972886377069412422) (lf 10773348927599370633253)) (node (lf 68723570810925) (lf 117661435084876) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389369933) (lf 1130524463487221792) (lf 8389369933) (lf 8389369933)) (node (lf 140204511707326) (lf 7010555464011580047382) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1384581) (lf 3309873) (lf 6494001599448057430048) (lf 1384581)) (node (lf 90671650296583557193433100) (lf 981879284283686956) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047028805) (lf 9371954907919625748556) (lf 7047028805) (lf 7047028805)) (node (lf 1071984270166999238) (lf 1044959921408114758) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 792721505079378060) (lf 3318163) (lf 90166262366244) (lf 792721505079378060)) (node (lf 797232803100295312) (lf 112162266251316) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 130855776895174) (lf 9371927891819419615318) (lf 130855776895174) (lf 130855776895174)) (node (lf 8389501005) (lf 8117315066942334484492) (lf 8389501005) (lf 8389501005))) (node (node (lf 6241394701) (lf 981880385204600878) (lf 7969840217733447778360) (lf 6241394701)) (node (lf 11511025036863824265240) (lf 9371954895824997842998) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622509769) (lf 1022408384407977998) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147495) (lf 747675608838094862) (lf 8121147495) (lf 8121147495))) (node (node (lf 56628003266595) (lf 123154228576340) (lf 56628003266595) (lf 56628003266595)) (node (lf 1432213954964701238) (lf 136353267253326) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 52232909938767) (lf 1044959919126413348) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293443) (lf 990874387568263190) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13624254603) (lf 3522875) (lf 7305739403486046912544) (lf 13624254603)) (node (lf 130304812884133) (lf 837765195719196718) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107553867) (lf 963883577471844430) (lf 6107553867) (lf 6107553867)) (node (lf 108807456308923179341512744) (lf 127558583386206) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10256777027746147745798) (lf 3391851) (lf 855775194034716710) (lf 10256777027746147745798)) (node (lf 12282388643) (lf 8265069185507607035956) (lf 12282388643) (lf 12282388643)) (node (lf 101553310987325458780586000) (lf 1135026961187209306) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449927759) (lf 828739303558807564) (lf 7449927759) (lf 7449927759))) (node (node (lf 855771900466610318) (lf 1144013270325116980) (lf 855787288662622268) (lf 855771900466610318)) (node (lf 1116994424628641944) (lf 139650460008506) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 104576584825608357357961242) (lf 1022425977131155478) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136904835801273) (lf 855761999895183374) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6715398561535624495238) (lf 123154228707424) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13624713411) (lf 14362214486) (lf 13624713411) (lf 13624713411)) (node (lf 6510338081) (lf 1022424879364341808) (lf 6510338081) (lf 6510338081)) (node (lf 3211535) (lf 6494001596149522546714) (lf 3211535) (lf 3211535)))))))
set_option maxRecDepth 524288 in
private def p37291 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ca607180fe99cb1e549948c8599ca174c2ea85d7190933969958c970bbe3392995c5e10bc631f2994c7970f2a4ca467b8cd7990e179466b53298f2e1e549938cdf99be176464753278bb6177463d5325983e301c2f08bf898bb4c949938c5d0b42331a993c5990b36313a992ccf518b216b4660532382920602990cc3d07b62a6298fd31718794c7648d8864a6371d64489c91b12261cea98cc91911911ff648f87fc99bb24644144c83a632320c66e53198bc21794646531796fa0f645a0531591e621ea94dc76b0a624a6c32747f992421fe2989c10f06994c46098930f81ba01ba986c05103724c2e41987ee8fe701443f988caa60f4c1c3f8530991924c1e48c88b0a60b00ec1645303806601cc05f80a103764c064008835923220d297fc13300dd235e3b385e10a1a15fc46b88e310fa24ec1c686a70f69320e2f18c82a5fb0e3497b8584a5f7143c2028448a5f3084c0db52f790fe221446c47b98f2a1c243dc48bf923622fa47fc6f909de1abc47f84d6a4231e4409c85a924214bd6442887ea5e7219c479c90b11e54a56357929510f54a463c883d925214bc690e8922a5df1ad435883f10f7d4bb628685d30af94bae03682e4914f24cc453529d8c4a4a72974c6c30e86164a973c42d0c9d485e2da86e3011a485a972c22d07014b8e046841109554b8624184bca3c311bc03751dd8f3247741d591e106060c1495e52df90564b763f98050a3bb1e64365824d049e477296dc82910db246443648ff91fe249c454487191be21c296cc50d0a651fae3f588469207240c35752d78b861e9a95dc7990e8e0c0c18292bb0b29249628a802a8fc71f8c492529385fa21da467c0b909c90fa63cc83e90e221efa3dec933119d15c63cc82fd252515b62b6806b0ae10b863cc87bc85bb0b8403282dc8f7b0fac3de52d58f320fac3dd52d38f32050c8f452d1821e0d42967c48f091600aa966c44709bd19563128654a59718b438584470cc94b26241925c87df0fbc3dc52c7844a087c32152c58c5a18c410048fd8fd623f435752c38d5e0a8447f892710a54b063cf86af124624cc47e52bf9146238c42747e98fd2235a468c92711a14af624992bb892200aa95cc489090a00aa90dd21b11a14ade043840701e200aa95ac3c90dda0a1a959c6690ca14ac69518936a55f18bc318802a9143242c45052038b8e480a956c6d709de11dc04684a8a4bb1bbc92e52ab8a1216842be52a98c561b9432152a5817209241f382c490ef043c1a547e78c4a21dc43d87e30fce214c4778903054a4a9432a52a78e8e151a952c4d10d5d215642a92a3923623c2950c23b05414a7e11a82cf05410dee1bd86aea53b10b432a529b91e6242c460529981b60b8a941c7b525060a8294bc6af11aa4a564858902a5270f8c1d25213a4261ed2948c2ef07114a3e11d82ef07214a362838530a517143c944c10f0a8d4a1e2be84a9119e24cc44d51578e4a1c7c8ab5285919e24cc49148579216215a941c857121624e2940c1ff0e1a080a3f9c9090fe549fe180874901da0d2a93ec3fd089549ee01f8659055e080293cc02f043e067c0ea5277867e0dda93ac0dd032d49ce01f8221055607fa04ac02d04f20252938c50f0b1d49be17b83a4a4db0bd41a5526b8e8e14fa928c65b08d64942934c62d0cba1b32933c19f063a0742932c19f03a5498e020840309061122930c62b0c5e1082850d0a108aa114c85150a1a156116c850525f88ce12f292ec79904861b3292dc13308e2495a92cc70b09061b32927c23f249d494601f9250a4af00fc111806ea4ab08641af5253847e1bbc24386cca4a3080c014844ca49f1c34161524d808211ac037524b86fa1a140ea52498e421c9485a524784f20b92922c7950e91490e13e923aa4830c841bb523f86320dda91ed23b012e1bbc143523b805a0252419c921106548e610f803f033e080a91bc2ab246548d601f82230406004c0375233807e08841024001800e0004028842f0fda224648f8890a4631e2c43a887d0fd61fa449188d70afe160439586a10f3d207e3c8847b0272207c3f58875119e48461c787390b05207e40f889b242205a2917c1b5077a1f92916c7930dca1e92915c7530f1a1d9c2839229a44e1e7c49187eb10ea243c1c486ab0e75489e34e86a30e760e24912c913123621e28fec79723f91f962dd84110eae0234311863b11d21f94425889f23ea1ab4255522380c615ba482c8a30d5e1fa448252218e2613a290fc13d028200aa8f5c50f0f2e47ac2ca8491089548764998874a4371f8c49a5219821e062290bc4ed08ee12a28edd1db0b2948568be8f01093e45fa8fac6e323e9484e8fc838ca3e3188c3ac86dd23e1484630984a8a41f1bac2e4520d821e1502905c2f7064122de467850908221fac45b8520a413060c1588180a40f18ac3205205902e246440052038dd61ea2900c46d0f0147fe20d802aa3fb12342c651fb8f2e47aa8fcc93523ef249c43b51f5811a09928f9c2eb071147c60da863aa3df11bc34c51ed8ffa247c45751eb891a47a6287859486f7249c47f437986f601a41bc51e785de0e3a8f2c2fd0606080a8f1c78f0a12168c2be4931926624c28f0c5930e8e0eaa8efc5ad0a4147762c991db8a2a145c01551d98c5a1c340fe8664a3af176423b842d09ad1a4e031806905c91a46348806d0d25) (ReplayFast.packedGroup 6 0x48a291fc62b26f948f6312929aa42311ec90848d78f22235a8edc79723b5489e0179266a3e700b491e469f8d3e489a320c62b0c8147ae3b592e6a3cf1e5c96b51d7808247aa3f2c6e30fc9461e37f91d6928318949c643ef8f2a0fba499c15d26f1249e0ad935892431e448f9491f806a4ca248dc625268d246601f933e922f08b498749158f1a461a487c78f25d9242e095927692131bec94f490787ae4a3a481c78f25552406114923e91cf036c92346538c4a194a1c6c791071918de31186368c9f18943274101806a040207fc03501fd040e01a810281fb00d407e40a180660282052c0330149028e01980a2814f00cc05341e5806e07920f3c03703cd078e01b81e283d700dc0f541e9806e07a2471c79123cd10c601c8430886700e4219442f807210ba21bc039086d10d601c84348ca318943284849924e212244ec927113922ce49388e68fef24cc3fb47dd92121f72445c909111521064848840906f242441b485d92122172401c9091005225e48488b2912b242444b483f923220fa40bc919102d203648c880c910b246444a419d910a0672428c88510a1208e44288229187238c46148bd91c622f2451c8e311452086471882091c3242c48148b9923622e2441c88311c1223e441888e91f7220c47d48cd9106233245ac883116923e644189409133220c44c48df91be23e2440c8df1101217e46f885e9087237c421483991be20e23edc9210fb5222649088888fb3247c3ec483b923e20ea39dc9170e7520be48a873a8fef243c39d46af920e1aba3fac9010d5d0676417819c80a31fdc02847ef8fea01423f6c7ef00a11f863f68050801b1f8400647dd8fba00323efc7df00191f6e3ed800ca4270f6c382878d027208ec909487f90fe221449e87b4a5671bd431292b287131e441c443918f220e421c5c79107150e3e3c8838e8f3f1e2c3cf47b58f1a1ed22c0c78f0b0116163c785848afb1e3c2be457f8f1e15fa2c1c78f0b0518e631186388c77188c31d522f8dc648ba9c5c04127154cc63179330a5f7010497d527b844249ea940c03f2501025606d8094a58f18ac963527d808249f295ac24325694a9638992a4a4071e4c90151e98f2e47a2938c79724e149be3cc926ea4cb087c9325251844a49429cfc07b248507fe01f81fe840300fc1004203807e080a103c03f040d1136020844c88970104225444980821122227c041089d1eee3ca87ba8f6f1e543db47bf8f2a1efa102c03f0409074e01781d2a3cb00fc8f245918f2e16422c7c7970b1d0eb63cc83ac8b2b1e5c2ca458d8f2e16322c9c7970b251e9e3c987a6813700b404d4097805a025a0d5c631035510263178408817700ec05d46658c5a1992088c03d022102660168098813b00b404e46438c56190a323c62b0c8d198e31686628cc318b4330465f8c5a197a0e8c02f03a1076601781d883ab00bc0ea41d7805e075a210c0310841107e018841e884b00c421244238062108a213c031084d0e963cc83a4874f1e641d343a98f320ea21d5c7990755191631586448c9318ac32447a98f261ea23d2c7930f491e8e3c987a2a5d31e5c97452c5807e4b12930c03124c11f663ec800ca73b0344983c455260d4e6e54a81e11855020e04186cca21b1c84392910ca73330d454c82cf14893e6e226862f080a1d2274cce9902a23e6a9cbc74901e64e429cac6c5049e09349c9c74923231444289802aa11f4644846860d211d4646309861123214e4636286c301124aba9c7d0e322260cac7de538d8dfa19429c5c40308954e2601d803f05854e1e31586430f0608a49ba53858dba06d4130538385fa0f8c968537fa6fe4e060208544a6fb18c436281d505114db60ba861e86e30dc49b64641a4021902646cc8d26f94dfe2a28541080a112a646c5dd0bae32329becc950bc633d29bdc48f016a02229b3c131032d4cc6234846d081131662b49330989f4d9c62785a518b14de60a581591d654dde096812b0f094dd63c0878302660dda9b9c56b0c3d4dc624184e4a6df159c2a2536d86de01ba9b5cc2f085a300a8d1c15d02b23cc284bcf81235213348d14f57a12e3d5c2669098a6d300f401f83509ea33d440a88e96a6cf16ec2d48cc090eb40dc0a88f16820b0dc4082834a90cb1894380876d03c219423f5c7eb10e9218629c87848623188c47288610c720c4433383530f050cce43c891b10ca0cca426c90b1099478e23f91e2a6cb05446c55363885a39729b0c02f24154d7e7f481511d7147ce11d91f2a6bb09ac36651878a1a17842bf517da2fa461a456c90b115945f631a917ca6b74d6475e81511fd94d660a581591d594d5e29b8748a6ab0c1c3a448eb8f2208ec1eb838890c70c44475890b10c523a6474891b10954d4e42b887aa44b489439d5351805e4d3e17a836d063d4d362b0878091e323c448d88aaa697242c4754dc38bf6370a9a4c3db1c894d1e37e864ea68b173c30e47f192321fc402853078a024c1c028530b80a24c2c0db534391d2246c4945341825601ba99fc2ab04014cf629d8186a6772a3c99ccc1703c22ce299bc7b3183d4cd6988930f0f094cce4628813923e204a998c56b00dd4cbe2168bc6a65b23cc46a48c991922464995c82903214c3e097930e9223249c488873a99bb337440b480b9242202a625c59d1895315665c85b918a9312e2d385a31895)) (q (ReplayFast.packedGroup 6 0x201aa9fd5310fc154f628e953b81c603e2a9cc6b10d7e1302263c6650d2912fe26386b7097d54de25d84b30d9954d617c82ff06ed54ce3748642aa63204c07e552f81961f82a96c6b90d96130aa95c12f01aa4782a8bc4712a2d54a60d984169063226440e44e78a3a0fe420944e189c2139a0f2c1e510615276034949c801303f400481e2aa4f04bc0cb552585c608b4a91c22f0f1154860b787baaa3f1ac435f84c2aa3b1bbca33551b826215d2a8cc12f12014c3633886692619545e3bf8698aa2b03741718069032d544e06c9366aa2311643f8550f80da0b8aa86c2f506914a9e08792a725a1542e38681fd0cc1542637687a8aa0f08c4238877f0d35541609080e30a560402a81c045008e1dec1b1550181de01ec1cd8148a9ff23cc41741e590760792a7ec725183153ee0778748a9f3068c0ea54f78a4615baa7ac33b0e9153ce31f842291bb200c46e54f180f6025aa77ccb3196e1f1c65854ed87fa4a7c3428422a9d71f043e48c1ca9d320e440d54e787fa151aa72c7cf1879538e03980a4a9c312342ca54df844e07528f0c03123c1537605c83f4a9b7143c2a04b078bc2484a3a5c7570eb21d2c58354d98a1a141c66054d785de48a2a6ac20d04164332a69c0c3018241c2a68c0750145533e06780c51ea54506230845b228153362308e6c9be739646f9864d1ce9532e73585291b01532628685071985531e19f812b06fd1d3e3a78b1f0eb6334a3a7c74d0e9e2c22a62d1910a81530e3a38540a98303cc01554bf84760a8a94fc467253d52f60cd81b6a97709d40e954b987660ef451554b78562035c16d54b58f8a30d2a40c799290152ce12183a8a963333c6328b1d1a3a48bc534547ba8f630d2a4dc2fd293552be06c809ca95b1c2c0fd8664a957202c40a54a98e161b32a53c1ad23e9529638287b4a9470f1c17b87a50d720eaa8c3c4ed242e461c453889a961732c407b8b0aa943085c96e549f87864f063a993c0a90f0bf41f29487291118ee36d863aa93b018c171549b87c209241d6549988f612aaa4bd3330ab152563828ac4a9274e541d254918dda0f243d2548f83fa0d42a46c1cf063d522e1b6946ea9130f943df54878d820eb2a42c3c715dd520e37687a4a9030bf43a4547f8c1a1292a3ec1ad08161922a3dc7c51831499e3829266a8f31c2c223865ea8ef06d43ac8638a8eb1ab41c854738e661ed2a38c3b5124151be17a831c87df1c441f7546d8ebe244aa35c36d0f0951a611f828aa8cf08fc36654658af2172aa31c41b09815186284857e8c77104431d545f839e0c82a2ec2f7272a49baa2dc22705c551661cd8748a8af1f3c619545590b621b41b35231877604e4918545389064a3a1dfc7550dc20efa565c7051595514609c88d6a7eb1d549fa544f8a9e1482a26c6df2785512e0e78642a8931db40f0886525e74bcc19843bf877e1e7aa23c6250eda244a1d3c2f7074d4aae38392aaa88b12d436654438fee248aa20c7f1100150fe35593e4a87b1b2c145543b8a1a1424658543985de0e2a918d231071550de06c84c0a86b088c10254338d621efaa18c12f06fd09fe13f86cca7e3141c9f8542f839e50b63748648a857018c2bb54298dce108aa13c2eb071d509611b838ca847141c290542184860e92a0fc2f70e915076121926ea837070c1435419825e01ba9bcc48726f1505e2e0861c904320840b454158802107aa09c7090f6d50463ad891291632214458540fa69618daa06c7810cbe15242148530a817008418354038d0a500aa04c7e90afd500e32f86630d621c34963940303fd501e386865ea80b068c0e85403833e190aa00c3fd08914ffe36d854b0eae141c2d684110a42129445088baa7fb171c9db53fb8ad21a243c040ab849602ac16253f9844a07fa9fbc1a703fd4fd61e0879ea7e7104c4478050a7e3153c29853ef8dca1e8a9f6c46927d711ac3c046418d1a19029f4c6e7083a481a9f3c24905914f963f4873aa7c71b94903530f88224c3a9f0c78327bf11c43c252c188ee4b029eed3d90f014f6e0998576a7b308c434a53d784621a629eac1cf0d294f4e1168376a7a314c445f88d2a79f217c3f753cd84920e923bec66b0ef90c460da8310a7971fbc42f82d2a79319ac97ec6db25f945ee3bc877522f547568ea9176a61f16849878902a78f171c30e53c5926a234448153c3a50a1e7a9e0c6e10f3d477e208854b0a0e1d5c8ef53bf8fb61ffa9dec1012777204c3f053b98ace1e129dbc6eb0f454ed635b87a2a767120c26f491b8ed624e449b88f3117e246c29886670a921e22487c59b08f6243a9d8c7110f6d4ebe31b8521275b22f447653ab8b921e8a9d4c6eb0b8a1e8a9d3c4ed230d4e8e11d93a2a74b12342e1858ca7470eec3cf92f107194e8645688d4a73b1bac3d251d58eee47529c6c6eb0f514df628685a708f615f29bcc5c10b194d6635f87b6a5831e2c11d83bb25814d1e1178694a67f1424994c47f0af94c3e29088b911a54c1e287858ca5fb104431b52ed8db21e7a973c23b07214b5e1178698a59b1c3c3db48ab915622fc29852ab846a2382270c6bf09c14a7e1fe844ca5370dec477490388f6240a188c75906211f9e38387e6a51f1c2c966481f8b52207a943c03927394a0e01c9306a4ef1e4497e48ff88ee23fa933c78d2505492e3c79286a48f08a492552298f16) (q (ReplayFast.packedGroup 6 0x4ff46d58e1d0f0618ac31784251c2a2bac07b8e16a50f19a46164e178c5618b45f88beb0cd62fb26d5d3fd0c5618bc2128e150c5a1a449f0934715d637d470b80f70e4a2fba11ccdab04720f2c3c1877725072bc491fc0f717e136ae11c80f5079618ac3178dc527fa10947298aeb2baa09f4ae34aeb95c62bac2088ade9a0f1ff4050423984720f2c07a862b0c5a1bb49fe86911aee1e14317862d0ac211342f786c50c561a549a38dab00ca0824144809700f601e46838d8f8296366a683c1230296363c6ad8d071b3134263928dc89a0f1c94943460989964a0a11cc4710363187c07ad5e90dda0f2c07a86090362341c6848dc51aee08e45744d098ee218ac31686312ba648fc0cb806b00d2075434b95d515d1341e30480f50c5618b46848c16836357a430480f50ee20f2c315862d0dda06c4aec8dc52bae341c33a8d0aabaf57a437683cb036203d43b895d91b8a1824aeb55d98c5618b4118869700d60e02aebc62b1a11335e315863119ad3426335866f1a115716315862d0d214ebe08b80fea61b222c40c510d807200d46bf4dad8b3e2f9a657c62b0c5a32bc3358cac935336b43ba87771c35182607a8771079618ac31686ed0c1206c4ae9923f26ce065c03580690d2e26a46d6ce1d0ef239d24d4c62d13521f4c61549a98c5619ac3378c228c1303d43b8862b0c5a1a443048dc50fa626a2304c7710c5a18ac34895e50c1218ac31689a9985619ac61146098c5618b433786751841181605784e4831b063430786091ce1063673286051cc103d61e586ed1b5a5764af695c5031a03d423889a681eb0f2c37695d92bae57b4ae28dad079218acaf080f5005a2694af785c513262664208930c92db1ab42c140f5879657643768dad2bda57140c689a91aee03d4571896d047136ae11c8dab1b6e1c945774d778c5618c411581d492db18ac31686950456578c18686131c2d103e115828881eb576437683cb1b5a57b4ae2818d2bc226a4add80f4831f1b6c20893ae81eb18ac07b8aeb12de03d43c286c500de15bc104822b045e2bbc144910d15be0244957930d081e063c6d587251b6d063e291896d031e1fbc96e810b10e220641b3891f1aed4c36af38db2a21b13e42088e4a93531dfc4d3d5db2bbd063637683cb2bb257b4ae28dad0c5618b41298783135201b41048223045a08a4af095eb2bc6579caf28635134e308c610818d031e4c340cd910d1bc126a61e595d90dda57b4ae289a91b5957be4c68011001e05244cf81391b16056469c49a9a6ea18ac31881d50f0226a423695eb2bc6579caf2863515d603dc5f549a98f0618acaf095eb2bc6579caf28635135226941b855eb8c56369c6db95eb1b6557b61e5862b0c5a18c4376806700ca016c91f81d52bc257a46d38db71b661a54af5cdc50c6a1c7c61155e99b5a17fc3098e68abcf184c72555e58c2639b2af1c6131bad5786315862f0845577e6db860d1b75577646f87eeab8b574cae255db8c22184c73055d99b5a1aec61987cb0f6e30eaaebc6ed0f4557566ef830d1c39574e02d805d032d5746315862d00b2015c34a55cf82ba05646a941b1836204bc02d8196ab9b1fc499555cb9cda1c9470655c99b8a571e0ac8d58a6c704cc037822d26c557160d895c3a6ce1e129b1c229051127f60a0813d255d274635d86c30e8618b401e803b008227f42a384e913da4d8c4e84cd7845207524efc7ab190a335a4bac97501ee277aae0c62b0c5a4f626d6c3cb08f32ba4176c0f717d108e66d6830d1b4d077e72e8e730a56361a0d8d23f2a4d067611c81df03620bb40ce440d8db6103423c84aaa50f133494355bf84620ddaadec15d1cf956ee315862d00d601a434a523f80ca037406c923eab73236497a838aa6c717949b14ba58e1e1efa5cec5e10bae2e725cdcb9b0bb62e92a4bc37707020c943b8949702011fce3f98556ab6f11842fa84cb085e22c427f55b58fde21c492a55b38d621ae416255b188ae0fe428e84330ab256be44a88caab5b069c18355ab8dd2481aad4c12d0a760442ad3c3fd0845569624684e4ab4714f43a455a18446080aacfc65b0f0156760cf81d0ab37036c91d43a5860609341d253f98cca4fe432f55998c9208ac9034a9d89f213d454e55978dce106c32455958dde0a32ac9cf0b21b60964896559181b61302ac7c03d00760622ac4c14325765622ac6d5870755562e24385c10b2156260a1958707594aee3a392baab0f1b2c126824f23b5513606e936683b308a40ec537d878e1e922d3d37d0b4e51328f5c62523d5561638f84d685c31c3c17052bb8b2a124c95d55838a1e14faac0d2d302861b2c1d652598c5a4962abfc48723d155f60a194e0aaf7043c2a2557981e21462abbc2fd074955d60c985630c3d55ce3ba8520aae323f4423556f832a187aab6c5610f021e141188541241a4ddc1bb556ba82a107c1fe853eaad34d2c46a55678c6e1294451c8a311d94806213846f2401559611581d8aac711bc2135561915a135aaafc7952abb0bd43a4555b835a1922aacc2370711555e0cf81feaaab073c3748286aaa70a3c14581c3048a00aaaa8c36d24d9512e374944aa8bb1e64a2e53f78d164fdc332554f87e20442aa6c62f08a218ac72e842308a63942aa5c44d0892498ca5455498222551e07680eb0e91551624187132a39550e21795419132) (ReplayFast.packedGroup 6 0x7c00c8011004a009c6fc8dfb0602525c864820b042e438c89796370cb64e4cb1d5637a92e432410b912f0602007c00c8011004a37e46fd96372c974e4cb185637a24a58dc8945649809e0fe4217841309da449ab1bc0e12c4a3ef4192804b0a56040440a88891016525c86483012c6e448c1fc9529809e012ca9e851d2a5158de6fc8dfb0e9203c4b1b900aac8f44ac25b81511dc55916891964388de108ab20d4f3224558ee235844cac6b1dd42ac54979bf637e418094970e9244bc19296251f7a012c10480e1004a144c078900b01fa206444b9635225258ecb1f836d0ada052c0aa90690c2a44aab1fc1d12b560752b1dc133009e011c013846d0ade107c2f78497224e140e38f8502ac6b012cb128fbd01c203f440a880b003e58ec184953d2c6a448ab1ed633225558ee104802503a207543749637240d58e63079126ac670544b198ee2ac6f007cb1ac14b02a205548348ee3225658ce06c962f896e025aa4bd62f292d58c6099877f2c6158be6fc8dfb064a009c18495ff06da0dac28994f3224658bc894963188e215cab17d6251f7a012c070953d1012204c080962d8a5244b2a4bcdf91bf60c04104802503aa18fc3a491230a2603c48059497025e58a2a4bd6251f7a013c025820901c2009c1c086850efe1a34894844d0a3a44942959496ac57036404b5629829641a2b13c20b219158966fc8dfb2a8d5856b0a8f64ac47036491d56218a3a107c891561f87fa119c20f48dd88da15ba2f5c0c5099e17c42bd80a311ba17aab0ec2250691586e22a842eac3321c440d44e98d6e13a2b0bc073017e028ab0ac2b92241584e03c80d3012d5846297842e866f0cdc3a4560f84564932b06d20529a1582e2978bd2ac1308c41c0560780f647caa88c0392a215816008801900dd580e0d18306ac03003c00b806eabff0c543a455fd88aa132c27f55fb80c6019419b831306ed57e61ff8420abef24444778654abeb12dc20f53f380720fe49f955f3862a0752af8c2310d2d57be385866080fb01f403f86ccabdb133c05154f388de53caaf5c29f0141567610f959cabd3133405155e7852e0282af2c06500da0264011841eabc70fe43268430abbf09ec16e55db80e6127c04755d981a648eaaebc02d01b201ba62ec3cb2a11315620084249897312c62e8c550b5e16cc6244c4b98963172627cc4f0b7a16ac2df8c48abab136c26e86cc85530aa415a86cc89cf1144033888709ce125c04b55d38a5603fa133c259011d097e12f86a304cd57360338065084600a40ea55c7823600d423294a0a447019c911556d8416066c0dd554d846208a432154df819a57329b1c075014103d637680f50f494c2e143828d01b6025a6c4c52b1b114a2631c88b3916623ba721cc150cd2305a70bc36d19ad37ce5b98ddd87b22ce26b7cd6f1b960c3c7084ddb8182359a6eac11501c603f26e7c74502ea05c41a84da78cde30826a3cd471ca6116c7364d95861e52f26c7c02f005a0a326c3c62b0c62537a6bbc13916f535be185830d1b9d35961fc8e16960b14745824d4788c6117c7254d1383364c2a656c15b0296365263ac0c7019e353a638c4b70849311e0ad81591a8d182600b8053012d08e6736860f1ce906ce03c80ba8363206407f40f5847206c409981b3079603d435d86c30e861b14316862f0dda1e8c9fe85c30c120de427889db070215cc02b805f26c6025c03c84e508964a22585c14b1b492c066d9814b1b2d1a0e6c78db68c13335c315862f084a1aec361862d0ad215843bf844d09be18246d38dc51b6637046db8b011b69182608e862f0c5a15842b4844d0efe18ac2128cd70bde1a0c7298dd31ca2392c7248217019e1c7c30446838d761b0c317862d0ac215a422684df0efe335c31586831bbe37746eb8dd50e3e132c6368c988d071aec361862f0c5a15842b4844d09be1dfc3b886831616311c73687211c0609e40ac8d4e988f1c7cae58e5f04f2132c6ac849f17752c2e73f871f1cd11a0e08e86bb0d86137c5858c471cfe553472e8e69042e18d43418039019e5772623c62b188e18d47368c6d0996397a636cc43082231d2623ccf90bbe3262580c63509961c7c64c41b1836606c257ec8e110f60e3a4edc06500c60e02278c06b00da0e020d9c6ed01ea36ac1e58239025e335c2f786bb0d8618ac31787a327fa170c21287b7160213c44ed84df036639a47258e570a3a149c6548cb70bc631b24edc62d0c5e113403693ed070113c63a1956d241a0de20d9c62b0c5e109435d87b70d861d0c26f853f15fa13c45828dd5024206cc2948d7f02e605c47218d650f66133c63c41b393b606ca582c4cb0a4e31b2278c62b1cba37740908039036614ac6c381711ade13345e841b388c2311c5828cad18da06cc27887f295fb31c457e851d1ca12bf6265852715f931c628e8e4895fb03dc57e4b018c5618bc2128e4f1a261e04315862f084a393c7398e610d761b0c31693d908d6137c72c84cb16022eec2088bd096032c0407b8c709a27335c6ed8e610e8618ac316862f06f257641c0920d1cea01b4111871f0c6a11346f98d12847303d437682391aee36ae30a87a29aef36ac07a83cb27fa571c315862f084a393c3c28aeb25060c344d48d771bb5571e3c28779250532fe65f8139172d56de07f93330aad385e29395b6847308e46d5c0f50796)))) (q (q (ReplayFast.packedGroup 6 0x484235912508a20384923835489cf02c400f80e9201605447718171012e3d9424b80c527e5026604c835dac4a3ef204cc4e72246026422d912681330d7489284e7224611ac08a803501620064012809924fe018c05e87e10fe2204c3fd930d0ab241a4aeb80d51dc6449c7b295db04a6224c0e8530d803e006400880251bf237ec3bf95052c620c948c895ff06f949fe08a803501620044926927f1032591496e527f826241a4099855981c203ec9d780fd0a460c94928938e81330d7489284e7224611ac01291290a3a5854319809903a24c3488996270c7a18cc28e846b022a00d405880e1003e009c6fc8dfb24fe10644438889111e204c46387ed102254f4a18826f012e552c291810106b21562a18d4311dc549fe00f8497012e49fab13c51d022a00d405880e1003202f43f0805125ba204c466888f101e1064a9e964720d2449c07e860f06b21572986c63308d6045401a80b100324c34028888f0832125cb1396472c9741a4b20c14b2c8203bc805564780c6575c93f56419bf237ecb235627803e00449268097025e3b8c0ac906881335854319835d224a139c891851d022a00d4058801f00220c2417d81cf2a7a0c74407888b25ba106405e8497249a02640978ee3018e41a2b0ac35d224a139c8918115006a02c401281d506120beca9e880f25ba0c74986c011017a4934097962686bb009c986835d22522024b2054318196449a404c11501c200941fc851d101254f418481d50c66105c92388869013038440492479026574a1aed30d06ba00946fc8dfb08e2139c89196152862075417d92470639585619280fb0032004401280bd00de04cc0989113271e41a419481ff01825852a18c3f9064a045401a80fb016200943f088912c9659341019431271d5936238864b0d0a10cc2918572ac970c9407d813322264e3c194820303fe448432582b908623d942669126a61b114c273912286bb04541ae912909ce448c98696498a5e44b2986d6492a0a444c1fc8471006a02c4070801900220094080930d103620643258871112a4b7421780bd099201bc0989069018e03047718f6503662cd41af836507de0c2460281d50f8248b49b5564988e200d405880e100320044291810110324b7405e806f2c8b04c4b13d0692b63033c893550588e200d405880e102665814b1880bd0a464ef2986c101106320c4219524785f6007c00c8011004a592a273c02729e50d7601280272c82541440a880b022a4c34a9e8633061207521aac115006a02c400f846f224e448ca9784e71dc502c60128209009e58947de80b12226085410e90c9225e0d74235847108de44948949123248e0c241aa81d50c664c329c9c4cb225949fe771849f224d0d760589113041e438c10480251bf237ec1ae820304020c043a48291064a02c4889820f21c658947de804b008e03846fc8dfb01e249fc80582b91eca4d8c90280fca61b14741fc9505261a105a1aec0270162444c10a90c9043a44bca799123041e438cb128fbd0096192c32d9125272644a4923852b06ba56c29c9c0270162444c10a90c9043a44bca799123041e438c32d912507f20094104939303aa1a143258df91bf6589c2b9813120d25914b23c74901e258e2b22c0ef2c73052c8055627ac4a3ef4027804b01c2148c2198899103a03faa94c1312bad4e4e058889385f60c720eec26f2a6e025a058d3932c4a3ef41048027016244940ee830905f6224c19094f32246491c894813328631dfc1bf52478a56013c025953d0a3a202440788111122222c46696490aad224e0589393004a491a0eec0b12726082401280271bf237ec0ee912f042e084486490e303a20754b1f820303fe4a043749403047e0df414586cd00d612c420f41dd816244949c996251f7a013c1048025004e49a4894852b112618cca18820321c6082c86494f322460fe428e8417110e2244409843303ba5412a18d39328060de2449d6251f7a0824012802703aa432410590e30406192c4499644a4d304cc3bf837c91270fe4027852b0866224c40588892a51491e104912f0422438c101880da502197a058c20927260094923912f0422438c0ff8217219249a405881d103aa58fc374823f08ce587c14580932c0902c6a18820927260094923912f0422438c0ff8217219249a43b8804f008e009c6fc8dfb061257fc28980f12016203489484690ade581422485ef099202c48938f650e3e53448f68500901b58947de804f009620342339123224e1474a9e8811119a15742fa912c901b58947de804b008e082407080272c0a112426480b11eca5344400880d2a7a03e4891851b2c8e5882923d26928621dc49c996251f7a013c025820900220094013846b0efe594489490e304164324a7991230a3a589c92383092a7a2044466964d0ab1589eb12801f003200440128027298a1132934d43127260824012806b025e0dd483492692ca2438cb1c9626aca3196c1015639804e007c00c8011004a37e46fd81d50d0a11340a5919129f6402a934d43106ea4e4c10480251bf644bc10b82112192438c0e881d52c7e080c0ff86e9047e49a4b0f5431a7260824a18963920d15936b12962d1f7949a614584b124d158e6b2691290096011cb1c8191104a204cb128fbd01c244b429493aeac9f07fc871564da7260824b1bc13306fd525e66e8190a727) (ReplayFast.packedGroup 6 0x58ce2f18580ac5b4bdc1c75629a4361ed2b13c4710aed4bfe11692feac4b089c13a82e4ac43118406887e0820314ac0738100ab5f149c2fa961b2b5e155ab0dc527099610bab0ac03502361fc2af6c06d00ce0b92af4c19b0371578e00380a4abbb092c15d8082abb71adc27255b18ac215120eac63f03a9552e2fa84cf09fd049e10e81270fe154c606d90e2aa5f47b427f5511803a107aa82c6b10d820a1a1ffc3ff083d217642e882aa9f721ac1b354e3810e02143665431892e587aa14c2f90055508e32b86cca83f1e64a0f464f8d5a1a9c45688f309ae1c7c32753f385f20bec96753938b72508a252c47709494e3e9fa82e928854cae2a288610a7d0b1e060932a857f0b1c36082be85471bec151530d8c4a1bd447e527f8d0a542a3d4c6e50f51498e93792478d721ea2465c8cb097948d6a1484c2a38f0bf49e6512587660e2a891c0d921c701ec91d47f38b3e1fca65cccb90b7a33d27b2c0911bf709140444df99f2e473426691c691971bbc91d84be901305bc2c847f38b561694663451b88b60fe4265961086bb4b74465855a83bb138494f961f24c61c2c27240b1883e587c1ff84de80030d7408a87f322260774291800100da01a428d91290ae61dc407d80b101c22024112822b271e432418688cd86c620dea988868901f5774340480983ba1fcc291800100da01a428d91290f0615ca3f9c1dd0a4600040368027044608c4343964922491a1e22495ef0899146eb1681dc89cf01a4032819683bb449c08a81dc88e7107c21186e70c8509be13786cc886b002c0dc41e987f2586a0eed64120d20004032806d0162038401381dd086a032c0628ee31eca06cc0b68175052203fc805912d2242206c40c884310e2225423990e3065e07a40f1864b0016112c89284dd8996586a239c0010fe607cc239443583ba00d448f88190162106496e9123000201b4013846308aa44bc892844b0d0e590a0eec035000202c4013851b106e077420c92dd2246118c8978225045608c487190c92226066c18681bb0c66590a0eed64120d203147b281dd02da402a0eec0c51eca032c77180490a3620dc44a84c92c8241a4000806501c2007c07f881b103a21c44418175225a4484407912b2c5e448c0ee90e3044610d43f941dd8002019400f923b04a613246fc8dfb09ce432411581dd225e1374af1912489cf000403280b1003e066c40481b9222618d4273480f8be215ec2f34809861a52f4129923a8fe7000403680b10446087c1129113219244bc18683632a0605543b891290ff644aa28dc819123d139e118912e88e70c94034806500da48d415c84728833116c96e441388d201ba04cc0752bd1000600f841301d2402c40480012252026428e91230a3658f204cc8090fe6104c074900b013244bc000912908ca491c05880e1003e0094273815102aa019c771912b2c5605c4b1784971eca448c01992dd0fda203c444841901f1202620980e90ab11fce2099127019e031483481711ec911ce89084358652444a209cfbd006a026489780012252119492380b101c2009446691250a56104c83487f3224611cc05e80d901aa54443f08ee31eca449c400889110261334a71843502020a4432683252c9d1fce00091290a5602648978465248e14741fc8809219218d420b8889118e58d2239d127013244bc0009129248e00d423280b1003e49fc28d912b2c5e3b8c3f9952e882744bc8948465003e05640ae84131dc644ac23980672c5d23367de8099225e00048948465248e2334233912722461474b16927e8833106418486330c6a0754864527fa25a17d42ab88c50fe7204c48f44138162009c0ac815d1dc644ac89395b10826183c3f948cd9f7a49fc01a8099225e00048948465248e02c400c80111032207496e88cd017a01bc8968529224e119406785f520d2156c097877b222549fe7de80012252491c070962d01fd00069238099225e02c40708025004e0004834927f224a11a489380cf08c6139c7de80350fc21ff440980ff01fa148c1928449089a1324385866103fe0a4405380b91ec949fe893800120d249fc7de80e92c7149fe01c8099225e116492380b1000241a406787e11026592448f4001a25a4c34892927f1f7a0264897912708c604c4923852f09960004236912307f210bc44c881d123d0006265852f006a02c400c80112bae01bc77180bd01aa54bc0008f650ffa57a2986d27f1f7a00d404c912f224e118c09892470162006400884692bae01bc77180bd01aa54bc7b287fd00e657b4896527f82620064008927f224a11a429d806f032a15ba93fc099225e449c92380e9201602c49c981711eca0314a88880129a1491e08a835ca2830c341b34893826658223fdc615026215da04ccdf91bf60264b2588931dc605443fd4893803e006406c8097111644a428e851b224612dc895488b88e254a2209c51d2c4212dc89140998132592a1aac523275d02661aa8099219237e46fd84130ff7402c147c0f129f50a1614286b9051d104e2738fbd022a02c400f801902a20554771912b2bae036491d80972c6604c40978253092e449c891912922264504186953d101e20dc44581b70016104a273c01901d2402c0a5815120d23b8c09495d686ab019c228846b08e211bc89291272252448c09083551f7a03a42738559ac52402a1aac4712252)) (q (ReplayFast.packedGroup 6 0xa22bb4c6250dfe11fc470410d821a144c079546d8c4a51b2bb3c2fd07c659bc09f936902764ababb2c0412322568c0795763a57a5d863618748ae770bbc3a9973aaebf11941ae575d8286562ab6ed6dd071d4af617c92bcaeb704e42c14cfd958607f467e465f8e16197abacd4290e915bd63a9878b0a0e5bd2babc6ab0e6e0e22b9dc5072e755d562b094daaea7177c8f143a9875a0ea417b83d2aea318d420a574f8b465182b44c5a32d115d3623187f0ae970544762574988221292ba3c71309c95d160a1966eae8709241f383a8ae830bdcb36567587ce59d2b9fc47711c14b0636f870725815cf638388e0ae771dbc914573982725bb2b9bc03f00821992b9ac6cb051121060f188411031535e3b194d6ae6701b410056ed8a125bb2b98c19f04011d7e37a866f0ebe1942322c6e90c8920b6441882cadeb1894b7a565f85fe597ab97c48d0b214d56013802926a95cb627784a4ae571234467572983ee54329ebc2f510ee4b4418c81fd27ae1a42b93c3ed291d5c9605680de8fbb1f7440c571991465c62b91c521117a1ceab90c6250dfe2382b8fc1392e165c7697b838cae37143c3a457198b42526209ac56302695c5e014841b2ce55c56180802aae271fe4047544f8a0e513ab88c713091a1b32b87c07b02915c3621184beae1704e4b5e508b82b2422ab84c71309bd3bde77d849d1ded5c1e1478148ae0b58b4b5e57038296408ab80c8792dff160c3548912adfb16ec77656fb8a125be609c96f7ade25af2b7ac76b1225215615088550ca12496ac59379028204f4492565985f25962b6bc5090df608ec3c886d52d7a5b5c39787372de15bce3848660ade31e4446988d912264bd43558390addf11b420f56bd8b425af2b76c47f0b055b5e2d0847b2dad59661209658add7091c0fc81aaadd300bc0168284adc71924b718642adcf1004b7156e5a85e512cb71c46f083d318636a86d118c15b8624184c2adbf120c04f84e4adbb1cdc47056db811a1b8c13156d9899e44eab6bd2972d795b5680681511dc95b4e784815921215b46267914aad9f1b8c47056cd82c6059484856cb83920c8ab64c1531fd55b1e12182f7078a0eaaa0ec3c528395b1623f8584ad870194031837e9a5b561c95d83aa9a4b34b468d866b1a495b0633a8d26ad7f0eb436087be8973405c0a88eec896312c425c86ccad7b1424b5dc47b0b055ae603e8096ad6f08bc171569b8b425a6ab5ac483119d5ace06d809cad631ac435f84bcad5f08b41bf56ad88da108ab55c6eb25c15a6e3ab86d10cea1424208847b0c6e55a42c15247a48e0eaab4cd69902ba5a6ab54c6850cc147fe373920723fe190ab53c1c70055471e0e381aa87c30f848e356a5ace659f420f566387ce598ab51c051116a13fab50c5bb011a3bb2b4fc68528065a76321864708ce0ff4373841ead3705547f45699a0ea052c80b480f88c6203ab4bd02302a23bf2b4ac041088a00aab49c22304015a4635f8594ad1f4a5c2c1568d845e0b92b45c6bf058934663378d18ad1314242c15687807a00ec0c35685ac3e481cb41c46b2b31101e2038518963b03dc58e56818a121b5c2d2808d09de492ab3fc41f2b33566434c9206acfb59cc036846f2cf94b1e9638200acfb0744321567b8dae098ab0ec0230a314f5e321864908de47bc9eb961cacf3088c18f567781ae0b92b3ac0b9030947fe0e391feace71924acc81d0ace323cc32a566f85fa0f8c1d648cf8e26233ab36c24907ce0eb2357c47b0d5e238497a88d5242159ae03d809aacd30bdc90581d304520c72b33c23b05de59960f083310542215c433541b8482506ab31c24924dd598605784e0ab1b050cac6565f848e07dc0d546398db21d4431c565d890e164295ec74705f64af42ca458f8b1e164428b84930055596e28a84910b1959660e181aaa95b043c223928f0a8e52b428992ceacaf08ec3808afd8f222bf25cacb95027232f2b2ac2352709594e36d8623036a08d41de88fd108e47d2b1ed4890d8258f2b28c66b10c955de1219576ac9f4764a85964d88d61122b25c50f26f157de3c6870504760f6c470887b11aa0e4439c8582aae30b3c11a957104c53b3e04683bd1d9d4a26368866925125562af3c851125d4bce3b681e125e65566334886487630bac1d89558aa971894afb54938f32524a466c11911994e563cc93949f3701047cd48ff8daa23fa925c47b2495545e230954a824f119409353938ea64e4a2f5c0750bd52e7603a95e697372e745cd530f8462545a918c5ab246147563ab930ea2f745ec8ea5227843e489ab20c2ef2c81040608d8100ac37115cb0d4099818a0262133c0c904cd574e08d95d29b2b082c6ca419d8c460672a95c2312a5554f608d953ca96b1f2ca5a54ed88de53b2b12c0db2c49075611581d4a4c70f1c9314f6589123d92af9c2292be549a61189268abeb11b4afa54bd841652f2a86c36d2a1947ae37f91eaa93f16f4a4f54bb844e52eaa69c0c529a5533e06894ce92831d944a0491f822a247a48cc2211231241e3c8890691cf08b44734d0781860b4c6838858abb301e4aec5557843e555aad3c4672b4d06ce06981b2ac930fc45d2564788da5782a00c467280149f6233927ca4cb00bc93256458e2602e41645641846e0f641c4563d87ca55daa14c2fb285158e60e7942f096e5652b1ac1390b01) (q (ReplayFast.packedGroup 6 0x26c24991e8920b11dc48254a7846e0edca53581389da1292c08c3d713ed601611b9704afeb0d6453557858cde53fa475c2ef11d52c3e6148675186d297e52f97a9161d5cfe60c85d718195c065ea85d717ad10861fe8420a8eb47dc4689474ad9f02bc06f4a538daa294aadbc7032d9d494e3cb862d0e1a494aab9c11b2b6d13de27b84d6a8fb584c272512582724492a3ad4750b094f1636f973ea437188c36d8cf98f221c1411d88e0997b51f48fa4c4d8f2208dc36b88e093ef04e44fb4af789f22bda510c7932fe927de3c8874d0a125c020d7c1af2f091ebeb0981808ee70fd40c2467ba78a1ed2285d7fd0bc6486a0d7c1af0f8e10361db83b314825ea45774277876e0ecc51041af8ee648b43e387c90f4a1e9c36786ed0dd6165c60c8a410b861f1cb20887d0fd206bc65e87af189906be3a6964110fa1fa443c876305de1e44c02874d2c8221e445c887b11424d2c3e387c918ae33e44fb84110fca09dc04692fd2ae606bc20684ab095a19ec28558098e266022c07d2f5127a21f43f4850d0bc21ed43528584b01b04e4608580b8cde47aa0f2c19b03ca06eac04c0b90585601e2e18be8b0074fbc61147738f8e1dcc5f747af8b5204e423d87af0e6a160a3d7c139046e1e4423d86e30d5e1ebc2c057cbade2160ab5dc1390b525aea3b9c7732f0b1f04b7dc7c7186920be4178775281d1dce3b9874d07b21d8c17787c90f8e5f4460693fd2df62f223b9d785075e0f643b182ef0e9a1e443e487c72fa24e942e1972f0a0a4fbc09b93a90d3e308c1c58bc908221dcabc2d7cb0e9a0ebc1ec876305de1f1c5ee8c0d0a125e12be5c3af30060f2cbe585c30f8e4ea49f78bdd184629045e487030c465904bee887ab007600c37697cb0b861e8ac02c5092dff04e4b7f580387060f32c00c4470a8d5ffe2f28bf6af971f244b65785af0a1c0c2f197caae731694b9c57fd8e06178c3da53b5a76a1642bfdc7030bca1ed213bc23704ee5fc2bfcc23f05852086410887cafd71c3433042778fd65b6a134c26904ee1b32a7fc62529fe2192befc8f310c95c8e31184112e455a2e365968a85e318a417887f6a897143c3cb88af289614fabe8d7d112da2ce2bd3c3bd2dbb08d416796da92db5f7c4b683eb2db92b1ebd387b692db25b41d796dd16e60bbcbef83d507e62a3ca09823b182e0e2443d88f30ebe30624b6cac716e60bbc3c887632fbe0f543a6922d182a188cbf58c070a1216944b657eb958e48b460a96dd2fbe0fcc9c68a8f28262f0c4598c16a9af08ec1db808d059e0e243f5967a958f5b745b997df07aa1d3460e85bd0776535cb9d850917f2301c9d88ac6afc353ac60f57018b4a5bc4b8097e0958f0bbcbf39413026e2b1c483887b10f223cc98e97eb1a161f3468657f784765fcabfac71328cd22be316971a8a17142c068847708fa1f644578500aca30ebc91653c984760bbc3b1874d0a0e244c43c890702a60e22459d65111664f22ab9c74d2ae55fce1c492f1a5e21e7abf6c6670cc52b1ebf68ac6af57110420456e58dee1c0c649544b85f24af4222921ea3df50bcb72944b039e47bc0118065045e5eaabf8c3b72c815fbe0f08879263a0cc2bf6c7cd158959c6b3888c0afcf143c2ca97e724e15fae3b197ea90ff21fc1c857eb83c221943bb8330afd319bc483931510c95f9e24385d0afcb16f41dd973aafc704ac08857bf84765efa4b6c13912265bc443c896cafc304e44b6c96d07215f7e3dd96dcafbb1e4411b96ceafb7121c2e29306ad9f11dcb6753c98e9a4f22becc22504091d7e0f0875eafaf050c95d9580a4df0f1c93786b926f951761e3945cafab244c3f486a90b055f0ea718148adbb5f0c60f5385876e08dc36b96dc91d31b44167947711d24e12be9c07b2c555f4660c978b0f8e307abe7d1910a855f361d983b7143d5f2e49a87b4af93234c2be57c781721c4cbe2c8cf0d960b12be1c7c7183155ce208957325f95f0612582c8af7b5ef460e53ada52e5bb29c9c41125fa4eb49c957bf8e0e11dc47e57bd8f9a3062b9ec47f2e795eee05c8186af731b0414557b78e8e5c542488594af6b1bf432a57b384760e3abcfd79f063d56d610c95b4af63121c98357af8da22382b2bc6252cad2bfe57f8af8af5b143c906571585fe5c52bd5c09705095ea637683cb0f49363e36584910926363c01557a78d7e47a257fcb1309de2bfabd2c14324e15a9ebb796a6af470c5c3a45359a6b24c1abb1d76323d15e860178320a7f3111c38593f8a587189438081e125855e7e0e681c7040148661f692188ee7188c43d88792696244c3b98636a71b17149c6579d828659b2bcdc1e10ca95e662f1933eaf0b1e448fb978491af04e42d288d6af2f0fb4936521ba4364ca2bcac073017e023abc9c46d0aed5e462358544af1f06cc0c0414784420b6a0a2c147028a4abaa87c0672a1d5e363ca871124a55e2e1f887baaf131bac9be5277827249dabc3d1f72ead5afe1f581432d7d5e16bab8910af07120c260578187e21efabbfc4af0d9955de1e49576aefb538cb83577b82c63a9abbcd6c32a4d5ddeb4a93f8aeeb4d9c09880670aed14ce07d8532aedb1664bb654678dda03d4a33577388da109a482c90509491f763ee80feaee31b94324576f806200bc32456a7ad4e5b8abb6c5d5267d475628491d4a7b713c49ed576b833e) (ReplayFast.packedGroup 6 0x6bc5a845558aaa5f42c34c6dd2555619e22084deb0cb4ac43da581388ee486a666c7c71999228e451981284ab1ab412a586381b653c2c30c23506f5617e0468f1689b71b2c26d82c8920b1044482573d84765cf28f1d1e30b464f0ac2ed37929e216528bed17d21b151ce3c6870308ee238443d893928e60e22b38c0fb03b659c429a52258f1a0bbc912929083d307a445895fcb0b710448de58598f8630cac2bc7690a154b062df92c0b0ab4b345ef53438b724bf49a1879eb0a71f4460d5851890e1652c27c4410a8d346e3e38d1aac531784b148914b09b1be437d8aacb0972fbc5f5867517e161265f985ab17cd606e2de981a8cdf19bc3348d1e84ab0954255584789da11dc9ff547f92062354450847b08221b6ca3f91d4b08b240cab4863ab0871c3c26f584189be60fe234844cb07b0374172582f8b5260bac1dc48d2e1160be371808d24955f162d5982ca71f199c9c7491185d21d6c48852a7821e1c4c05c83ed2432061cbe292a703ee07c4c1794c52af61504042843b0e8e0b1448b834ab05f04c4037846909c14a9e1f692a725a25914220824b2e295f1605c871301ba5f12c10c43b09c15c6601080250291344e28793a4907f082c6894009902e20fc004538d80e602828eec749051e16240a4491d8a721d22476c2792a6122f6b3596b3295e5a62431c0db05c91ea60b28eba8efb4bf420897188ec720bc61e8bf530761d8cc108af505d21d343d286ed0dca2c3c523886318511d8e5fa983d105e30f4c118b7f30761ea42e18c1f0aaa4e345e785bb05ee1d8c90581ad305e1d34208863b11da4d2c45e891d0a42141c602831d115e0d4c3be8c308f532fd49c68bcf0b7627044de87a923ba3174614966b2cd2291c2088029011a109478b583db0762fd44178c3d30462dfc07b8af505ee0c840d6922d185260fc31d983cb07f23943de8c1317ea5e245e796bd026e528ac1ed789179d60ee5fa882f187a608c5bf83c7307303dc57a529ba5362192c1bc09b2cd6093c1d5583583c230c2c19c5f522b9218e1de8862b063023452355af88ae56bac17d22d185160b628685df265160aea4f8bf4b05301ac0cb58238f9e06bc5fa54998b525262bfdc47b11c15ed6954959d0cc1079610581e4aecf0facac457518f265572b8bc45f2ea15b360ac96ccae231b9cb8b55f38f2e5c42a8bc0c52a2d2e760618b9caa7f1d9cbfd48af8f2e22baa95c62b283d18ee3ab863aa9ff1d94bda54678f26519aa3bc6c52ecd4bf63ab92fc98c31b4c630538f8dba51da978c03b2a5547be0d195f2a34749340378c63807613824fbc0372a7d25b63aa938e9167019434d48638dba51dc0da88628f9f1d34206896d116616f41dd93b128260bbc3e786df0f3e24a4491921d11d62a2cb7a8a92916725b44fb840d0e9a1eec3db85bd07aa1afc8f481370f9e1b7c1dd92f128711f3e4b687bb07aa10349d894130f9a1f3c6318aa1077622ca4b6d4ff081920be3e68c368ebf468c85d81651d8d1036417875f12da1f4c61a840d12d922ce3b188b2881b1f4c20687632762504c54a8c2b07ae22ce47597ef10f61ddcbef475f93ee20bcc089413186a30bc459982311d64c543af48b393ee20bcc089413185e1f3c5e68771075e0ecc1db8af3148a47bc61388b330474ec454c57ef85de5fbc47558118b86601694a87a2af0b1044614546d87660edc57a8c3d287f5ea4523482f93ee1f3c0d7876305de1e4461e8bcf303a16ecbe885c327de30a441785070f461adc9838c0493ef50fc4fb87cd181950fe1778763035e1d343e789f730222f3c1dd943ea52b1ac43db49f7a8da27dcc0287cf0f225e1439a8c0d17821b5496693b10f6e2f5454686f308ee08ec94a88eaaf0b27dc60689f7300a1d343b182ef0f22504c9d88c0b2f0a2a32a36c9f707660edc6088ae72f5228e24fbc2ef0ec627dc1eb874d28da50fcc0287cf27622a12a36c509300a1d343b182ef0f22608c07b89f72e160edc1ea88d30f7251b4c13caed185e5ea451f58238f9e03dc1db8a310f9e2f34bd48adea87f14243c881392e1650fcb825805b0461f3c0d782ef182630f45e780f715ea5ea409c9805148d608e3e781af0ec60bbc3c883af182630f45e785090b4248b44178c28b0430d6457a482f8e9a188cb9184110db620bac0ec7d3186d4f263908df68f9f03dcc1093c90f9e5f443e6981ca7934f24c11896d304b1f4c5775823a7fa2bcac10d3c9035e2bd29e4d3c90f9e1f34be894ff303b4ec4c088c0d152a592c2de83bb07ae5cec5ff5811a7621f343b182ef30222a52beac8d311b2244c97a86ab071d53fe3e681af186d4f26a7f93c912da1f4c61a896d0fa64ea4bd486eb0f4a0ebc60687d30ec60bbc284874d0f2229044fb8139046e0f541c787b910f251b461554ffa79206bca7f8c3d2752304aa7fc96d0b3214243a681af0ec60bbc3c88c3d2f521bac3d28139148e0ebc11b88e310f25f5443e53c9b0424ec49fe94ff28261d343c88c112c964de4282981d0f760f5454c93c9185d53fea09857929fd60869fe81af187953fe3a68763186a30bc33782ef0f22304454c8c2f0a1253fa9e4c6252791607e2d285bb178160763b182ef0f2233b455d978519dd606e2d28c10b03316bc5e658178b7a16ec5e6576f8dca5dbac09c41130254a3e246928ea857019ca155815acd6))))) (q (q (q (ReplayFast.packedGroup 6 0x34a268cc62b0c5a3462690c7832705346668c8d20b1a332dc63c85df198562ae3e998aab19f18ac3188273044e074ac64cc3b0f9a30f2c60c34902e60d32c3dc4c3084961666d98d49029a365ac1cc78508e24d1a9efc62b0c5a1a4411293deafc311c434a53dfa7be1a52664ccc918352c7658e8cce91d308d447457cfaf9e184c30891caaf9f42dc30690b0adf760e45fa5383987a30dc3e68c3aa52719a46144cd18f826162666cccd19a10f8623d9652849b0f8c3dd894127064a4c111810f07c20e0412695752df53326be88cc8adf74a0cbe7981d183d4a0e94194eb8f926122a72d4e52fc2306a1f0c94107c20f8c3dd82fd26d25174417c82f1872616461d482fa9d61f0441754ebadf630f2a72d4e518721f1461d54e5a9d65392c24d7d117d155be127813f2cdd09361f082fd07c64da49499383021e04cc126813f027655bac0dc47b08fe2eea9d6c6250dfe4eb2be7cc3b070213c4170813326fd09361f1929302660f849c1822305fa4da408783ad049a0434127956e998316dc3f985b119815606be88c1aaadf07ecb4a97ce92830f8c1f082fd020a4a4c9c182232ade0f8c4a09577021e5544c3d958131960f8cc3d89412aee52d2ac0cbf30f8a2fa2a49d81b309125061f083e325260bf4082938304465604ab789411b5b214c6d68be890a716c42d28c06909321244294941a92663041f1929305fa56049b4938303b6088c1f0947730f6043caa8959d020a55bca4093952cde144409f8513005607dc0fd8137075e2502b9fca8d059e28e24a0d8c92552199cc668c2b128223bc4688c0d17de5cfca3058cd8f9611e2c65c0f715d16326c6387cb182e2a3c60a8ae9147608d433488e8b18f2bbcc62c0f717dd630e5ee8c2311462f22c60d49307c6043caa883d2b17f30643e18c1ca9270f8417e83e326d2524ac3dd87b17ea03dc1f1810f2aa261ec57a424dacda093410058bd805207ec22555db8d62576aab7c10f2b6215843c0956f24990f86c5e93b107c226f44ccc7c313590f86c5e83e127060f8c9498223133201741c083c7137162f61f1801327064a4c11182010f72017417e899907025e841e389b3137a1f044dc46e98dd21a14321499993320f8c0879551317162ee4cc98b981ee25aac58d7150e9161869d388f123d547260468a2a89d31ac42744f99a39e3e6426691c8ac1f143c21554ff8d0a2dda9dfc7092e6d3a0638681fd2c9a519a2c7d65b243e163a505c6e130c128265bc8b7d0f9a2dea500c02f2c1d26be7478e932b523a02166d8b116f20b344d78c37186a27545ff85db183127562e18143276926be28789af141628240a196be935f26bc24692d2935f143c4d7814317ba17744ff8a012d7d26be61a85c32f4910ae01e80410a8d0bce4eb89d500550b36c588c3716f20b340a187c50f8230cc4d882f307c60f9c4d68a95183230ac1d192bb1a5a5d7421597a52e5e2ffc2f28bdc88572f2436f83af17de16e43a9879f125621343cd842b078a11f607b8aee885718b45e483af0f2e29041e9808d046a507c132971b0b0e06b45ff969f0bca1bc4a548bdc85e726c417942cd8f8a1f043d98c3313620b34179c9ad2b110b360a189b10dfa1d94312878b07c60f9c59e89ad152a26bc60c8d2d03c25d741d78bc90dbe62e496985910b2a2ffc2cb850517de17944b6875315de1e7cb63892b1252248c520884d10ae23ccb7a82f1046a5b6ca7f82f311fa0a94166842b08fa4efc05158b9891a2f742f28bff2eaa15840b9861eb16f16ec208985eb16b576427058b385fe1d22c58c7bb07d62de2c57c5470abe112ab5fd2bb2ec1561e0a196bf0e8e561ac56c999133601ba209c041082562ae3e58c3ab15318348d34821876e02344109424b14f176427691ccb14b47a435f87bea24b0bac8925425876e5092c51c9db2a4d4cb6996929cabc701443f888991002578c21842a18e020a82c07c767301d628637083c30f3d627e1ec973ab13b16ec046809b1e61626e1a4817906994e8623f982d27421362c4cc1591e0151d62f0850d301e51d41c88935312f1a9c3da56c58a1a5b12ba3c4832e8d625678787b31e515fbe0468f04af6f61c445791e909265eda94ec76b25395d663cb86c309265d62bb0c7972ec21652bb1c7970a1e5d8a90dc477243624e2bd7c7650f69509e3b697eea8231424a0852298272509a350c6232f5d12b639a87290e5e1cdc91444a7895a1a8425358938c5a18ac34b564d8cca1984201964c85430f5c47581e126a60a82c48c22b03a50936181824d075941f677a815920f94a7637f929cb11f1ca43cf588d89221022b19c47f2c65622e2df86df27e962261e282f728bd621e03d802aae371e5cb8d48a98dfe10b431287f506f64a8c4549585ab0a47aac42c1830102061ac41c02f063d337e6428cdeb1031d8c5a1587db0fa2ceac3fc3c7245961f63e78b76b0f70f943dd58798cea19ac6155877967a1f3c5bc587596fa1f3c5a0483f806e20fab48d2cd17b9561eb4887be87470e8cac3586988d6112abdfc62330d1228e36d92fd0b5a228a128c7912f7d06860d08250b0e7121c2e084bca7e34d0c5e753ad88fe4eb25dcc76127e110365dc840d16cd051e06b82ad028d422e2a486169e07422c7815871af5a4a2c23491d6b0df0f6c1ee8b20b0db06bc5ac586b8172111c2704b51971e) (ReplayFast.packedGroup 6 0x34dc01f86bb0d8a0f9c9828d36833b06743a284fb06ae25fc6998af49a6f1d14704497fb10625fa699c4fb0a4a1d14699831e9a431f746904d338d8a1aec9c487430e8a18b4318862f24720b0c16080b302fa05eca604d2189f634821abc3090d8a1aec0ce833506ae13ec292862d1a660b0491c8dd09a670f9c1e74cd5872e0f3a0cec19d15350cd61ab852501ea5bec1e3833507ea4d0c16e8dfc866b34cc66a83572df60f1c07a83af09f618ac3168c311852291c5bf8c370eda08dc177838910f623cc95981db065634f427d86bb0d8a0b0416195d902f605f40ba8d37066a05346ba4d3d98c21e0a699c525193933561ab96fb09f6384c69e83c70a4a0fd427d852519aa1f746994cd589f6387466a8c369a6703d435d86c50c5618b431898910d224f849a38d329a7b03d45234d339a8657641614d1982fa03ca66ac7831a313186c6b968c937f03d41e6492f82b234f23eec62d0c6214b6112820286af0d5c2968e208b272bd49ef8c288a5b13ec3a2831d15ea13ec292862d0a5a379c91c8d6e8a5b13ec708832b1af605e40b98cad1b610d5e1ab852d01ea2bd41de8a468a5b2bd41e08c3c86af13ec3a2831c866b36346b9832b1b210676292862d0c620a44103819d07ea31846f4419d8a4a0a44362874506ae0eb419a83ab0c5a18c410398351b1a14b46d481751abe01d40ce82dc8a5b053469f83fb84f20b721abc9c1137a34ba19ac2910a4a18b46308cd4833b18b4618876d0e0226fc3158c290c62149414882071b1a34cc27d8de301ea5b1c2c98c3d15ea24ac494892f0ea20ba40ce835711e64c7419a94470caa039c29683fb0fb9335631685250c620a441038de919aa0e5c2928c9d0c5a30c43188291040e378427d87830cce219447787e32686164e3158c290d861d0c07a96c7187a2bd436c93f50b2e16ac2c98c1299ab1b143a286310c5e0eac09f813b138226f4015440d881a3352a66c76d0e020f5cb334cd399aa333c3e68cd280d701ac036837ea7e301ac0368376a687634c61b4d098c5618bc9fe842489f73424af08d090a4a13ec035806d08da1e041bf464d8c9a395a949d2931b6937be6f7846508c639826f7d4cd1ce91936736864d1bdd4a4e6d4864d1b8938fe22f84651c9d38c631686312b413826697966c9a1313ec31586311a12335c18c822903a603d49c18dd70f022fd47048e531c7e147c73e861502b63712704c62d186230dc31592929baf30dcc6d8c1e9a13375c68484fb0d8618ac359862d185230c461b86691ca638fc4738bf5098210445e74dd789f618ac3168c29186230dc33495ca9a1313ec29286c50e8a1acc1d7832106f24dd411682871a1230da697c13b027e4aba64ed88118753186c1a8a9a8d2f2dfc1dd8c3c89f71a5c27d82310a4a56ecae898d723c21dfc3a2924117ea18ac3188c9d18c23824a5d86c30d6613043158c29179e10440b18d4898c3318461b4c9d9c6214747124c618e4a327227dc2310a4a56ec1bb83090c5618b49ec84512ba2635c8f086970efe18c410186670d861acc1d7831931ba0b94473825301ea13045fa8d2f18c213ec9f88dd718d534be68e8d2f18ca348e3ab934289f718ac63093f11a4631ac2088e4f09f6392a9f8c75327e230a227dc62b1a4631ac27d84111bd6048441f58ddaba2635c11895bb23c21a5c3bf8c37193a1c947048bf4993b398464e8e4a9c13637470458e98e4a34bac1ad8351685639e06e9526b1cb39a43068e72b1c72dfc1eb8b42b1c314945a146978c5a18ac11885250d2e01ac1bf58df9696314463487cf170d635606d960124756326238985ca6cb05649b2585d845e624a6ebcdd71a7a127c6e953438db24d0a9c9c1d306320a2a6a1cdf51b9609646a14dd19ba20c3470951d58432033416a4e298c5a18bc29d844c993b14745fa49a98456280423884c68c431bd437c8c9c8a4b47544d48c370c561acc61498d50da214941b698c901ea291c9fe87a3179e170c5fa808d0efa304a292c9a9186e342407a98c906de63544e089bd23aa1b0c31586b30a4a1e042a48c590ac2591c9c995912b95149661b89a91a1203d4c64862b18521b448ea862d27b21dfcc6b846b0c4203d461e8af516fe0ed43c58cd70d861d0c36286b3079e0a347188e290a4a61744918c130b564fd2310c9bd28ed14963158c290eb218b461889bd0e8618849069477180a2dfc3b5852505d61fda684caf519ae63543158c29148e06d46ef823131ae0b946848dd6b1bb14746ff51d5935230dc3158c29183e63548ea98ab0fa20db470b8c3d15ea377c07a93df836a291a8eacc1f0c5618b4348877f31ae549c4d349a98e8a18ac31689a90d2256ec3c293df08e20d348ea810f0add636e3e88c3ca3ab18b431586910f0a152435d86c30d6618bc2b0963b31b61e8c9fe85c309be304c6148bf5180a2f3c5f185df23a9636e316862f0c561a443c285612c76590c2a486670d761b0cc6d84df186230149c98be30b8210b460985df1cb9636e2a486c30c561acc25e9393985230f45fa8c05179e1d449c958d98e861d1439e817302de4e5ac6bc62b0c5a61a603380650d295e16316862f30d126a661b862b1a421e0c68c98ab1876307c4d493fd2c8e2fd45e797851ca534663168d18b1ab18ac3168c290cd230c2c69ca9b059e291a694c5d31825346668c86750cd2)) (q (ReplayFast.packedGroup 6 0x5d8436186bb013e138c69f862b0c5e591c6388e731cf218046a38807116a13fc24b8c409a8f0314a684c419cf239a473986010c2e310269fc62d099249f468d4d379a7e34da6a1c19d0e8618b493e8547190a277e99389de9a7f027c0f186bb0d8618b4272927d1a7e346e68d8e69099a397269fc1e32c8e18b493e87430a7e05ac5e981df83be34fc29385291afd34fe72c852f1b0534de04f81e30d761b0c3a1862d1b8213946db927d099e36d4b238dbb134e14fc293861f18f92e7601e80e91739347e6de81651a75321e315862f2c8531866e28dbb18c236da620cc410b52321a68dc4cf09aa395a68cc4691c5131863c08b018eea1c7c61949f78e8600f4020854292ff52d4c5f49198d661e8a334c7fd104a064216dc5570aaa156a0f1c6bb05b6385408f8d1903c637fc3348d49005a318448c8db31602033403d8e4b12fe39442fe89f71c821efc0ce819113a220a4957886d01d20d7c1948d7c92ff17bc4bf89f783c637fc48c8db3019a0b6c70a8b01023e05e40c88d7d1ca220940718d7510264eba48cc1e31bfe0b6c70a811f12fe05bc0b981751b2e35f46b18e5101ca35d40618e4b01fe133cb06466982a205646cb8db302de0b6c0f181511b2e05646d986691bd637fc70a86bb0d8a1d1472082c106920a541938a6e8cd31aec36287450c5a18c40b7816d02d60b141a5820683c70b6c70a862d0c62078c6a4815913ee36ca0f1c2db1c2a1aec31686311a36078c6f589190cd1346e6d98b0102b623b47124d1985b6385410c82151bfe34f46e94c6185b63854315863106120c341858dd31c4a09f40eb4b9d8c6218bc016988693ef078c6f5891912fd1f7614483cc8b271b6cab342db8b2620cc3a187450c6218bc72587dd1a6e37ac01b8d1f05b637fc10689f71b6604745ce8e4118c20a5c6b1803b1a3634fc01680791a3200aa69fcd1b13ee616268dc2db1bfe34dc6f580370b2620cc68f820d13ee36cc08e8e4b0fba2e747208c61052e05ec6b14c619c961c943ee93ca973b083401b87f110b60a5416949f792fe34dc6f582db1bfe08342c988331a3e00dc3ee816f1b2e05cc0ba8d7d1ac60454a208b9c85b70b6c6a489f71b6625fc0a8816f1b2d27de69f82db93ee358c1168593106634dc6f58d1f006e1f7435d86c50c5618c4a5d80db1ba6082c630827911da0b6c6cb8291059201d468d8db3023a1fc440080a09a3704bc0cb94af07ce4ff41e84c618c6218aca5d8dd31a6e37ac2c988331c4a3654129959b00f6054c6cb49f79a3627dc6d98d4318c2056c7124d439a3627dc6d98d3f82b2352268dc62b0c62335ca5d83191a3527de1168593106634dc6f58d1f0fba374c1058d3f296e39040b681711b2e35f40728115065e27da69fcdeb1ba6082c0cd812f045a094c0db83091b9e0dda68fce4b0c5618c406880c5019637fc6b18d4918c252ec68f8e251ba6094c6ca4d378fba392c11192c51a6e03440628dff055a358a69bcd3f1c620d046be811504464b141488d370fe24b7442d88191ae60b4c6ff4d3f84464b14148862b0c6234fc40c88031a8637fc1568d63271a029c6a484c9099a52ec7248dd32f0a085c7294d439c6218ac31682130436374c7298e170d21164e40a85931a7f35bc71845939bd600dc6af85931afa04546bd87dd0fda392c0658d490e8a18ac31880d1018a033c6ff8d631b6608b4a5d8c61025e49023eec4510c5618b46a38e4a8b271f747208d3f1a92164c6a14d3f9a7e37fc116812b1abe1d1431586312976239c92045938ffe164c6c6c0bf271934fe3ee8e411a7e03346c64d3f9bd608343ee8e41006e34fc6c887ec9a7f18ac31684511a7e4f647294d91823a36360b98db29a8f11846a38e4f0efe57c22c9c7dd1c82357c2c9817916010b4e068872505a51f761ea87dc9abf1aec6af833f0cd319a47204d7b8c5618c4105820d1ba637fcc6794bb1a37346c6a44d5f864a20546af4d758a4618b431785290a5e393cc1f8e489ae708b43168631040635be1a083251abf37546be4d37806e00d46f583411af9346e0b18e2483c7078c68d83250656164c6be4d1b9a3634da2c9c17302e239042c98d629a6f0d4c0ed87451a6e1e0cc608b3e9a6f34dc1a9862b0c5a11c43c286909a6f18ac316934683c70d4c69e81e3065635f469b84511a7e394cc2e87851c52392c22a8e489a6f0d4c69e81e3065635f41938e411a6e36cc6af8dd3061a047c107803725ba21bc68d83669abf03046a1c17d1ac534fe2288e3f08b238a47244d3786a634f469b81e29a7b1d14c67831d1b0d078e08f820f1ba6066c18681e3107621a41af4d1b9a361dc4c2e84710ef2393a69bc32b064e35f40b98e409a4309f4aec4d1f80f2566a68dc7771ca5318603c809492ff39043eec6bb0cd339443df87b30339164e316863105220a7c1038dea8a4b30240da8a3889f7334468d8d1e866b19ac3348c32833b0cd4c70819d07aa1b143a283d716fe27044de8d2f07590cd654d8335033a0f5429286bb0d8a13ec69082c089f725fc19ad8e1033a0f5427d85250d761b1407a833516fe0f5c64e8a9b0f061f7463082c0866b18c407a862b033a0f5493781d731c213ec2928c9d0b261e0c3338dcb1bbe0c9c3ee8dc6833b14945a1819d066a25fa699c6c30d6656442609601012925fe27d93830c5618b4c1c878286af) (q (ReplayFast.packedGroup 6 0x126e007805d141e60444fc8c3313ce169402f80612ede1a6c4cb805b005e00c416f8951059e126c4e585c712ea450c31a90ce893700b40188d08801f335c02e89bd27fa003c2088992801f016c24d97a9132e017c16f80612ede1a6c4cb805b001e004c018805f259a02eca098201133244148a282971f11126ebb7897708221b6c4cb805b005a003c009803100be018434d92cd0176504c100899925fa395478d8f8923764414472897b12f2126c14d930c933319d43358a0492ef1edc4c986bf0d6200b401885c709891abe3c786ae92eb00b4778816522a9017602e89ac92e70f6c11d927692971694bcc405d932e254c4cc805d1371250e772815920d501763e587c712860174bd489b3134225149fe8ce926a2264c4c6898530de0bbca6b4943932e016c02f82e280bb1f2c02e805b005a00bc02f806112e2250c37696e9256a0a241d789a1131a08cc9fe87a307b662b44c985c32e3e267a4a1c94301ee252a4b8c2cf12ea5dbc016803127fa270c4bb81b512e634244b8497792ee03dc4f149c3805a00bc765808d1a86270a6bfc4f9219935f6250913e9af7162c0a44d758ea6178c8f14d73932e254a6b8c2e91aa1357e2d187530dbe4f0c481497981ee25e26a1c0f712e125ee07b897a933b1424285499799ae35c44cb89452f5262e24cbcd711a86265c4c993fd13421f2c4d649979abe265c4ce89849abf35c4bb789a519ae0ebc91783b712d64d844c6499d99ae35c4bb789a51abe4d446b949979aea263411b8cd71ae25dbc4d28411012a1d5c3118d5f1a861e3402e805b005a00c43b49641244a21ec28285070a124d2cadb899d133e4bf48f889970cce25ac9d2971b0f06065c1898f029aeb335c6b8976f134a33a46b9d22f12d535c66a18999137135be37192e29ad71da49124d67aede26926afcd5f1365358e1629281057d357e4d687c71a85169e2f085a69ab300d49de4d518c464c6a6a7c1b51d9d096e12d90d09a973b0c0a88ff29a874ec44de457fab7215fa69fd74b1fe934f62de973a9a6f1bbc1444d09882202347734ce9878e4d8266bc05d00b6017c03098ac998310b49464cb985ea620a0c7c757031d32d62258546995f043c2a0937f0e8e5c9a643c2f52e3531d601f803d0e8e0d42631c04118c531c61fc8051113253dc21744358c6a10d4b8b4c41844a11ac32d86949603350c0c8442188ce1082497c06d087a0802182c13b060a59b246fc29705a122d69669413089d21062e898510b9520c641891b9099a46ca418c4d5099e46c2403c58d189d1fce66087f319710126418891e808f066c0248047108620e446f81e72ada0d64340466d8ed20bbca3a460187f210ba281c84101f9138e2978cb483c7115496e418d88b24b7204ac1e32c8e078c315862f2c86078c04a862b0c5e31c4271818d1602085c33682090436140c62398cf125d140e362862b0d6618c46e4939319ad06360c681e3012a18ac3178425096e18046a8418d89c6062c4d381e30c5618bc0c68497084906360f1809509c6310404a81e31bde19b4580818d100e138c092862b0c5e014445a860118e2140c6a748079a7e201c8864c41817a342463a80792c5d06360c681e296032c043008d589603078c62080948cdb078c04a862b0c5e18043368c711ab119b60f18095160218042718d371bde18ac31784252b4e125c25b8d4b1aa2353c01c860f019e19b2580cb010436087410b8df51a7a372a580ce1d043208547068d3d1bbd19b602888b50a0518060ac84e2831b18acad341618462478204ac1e30c5618bc35980950d8661ea04ac4e3031a033c0668d091cca380c03c809502c238b20c6c1e32bc2019c31595a7190e138cade818d02ba150e0a58da0831b352408e87431bde0634315862d173a438c2a1910d01ea18046578b010b7a33a4676866d0cd60d72300c15d0c0135260ae8e70995f32bc3c08cb2990f321c0f14d4788c213fc98485569a8721741684d3f807200dc6f646018c02396a69bc1250246386a684c0cf1bb5341e73a8d891cbd15ee073957289f701540cb44e389c6078c2bd81e32c8e13ec683846f1a6d341eb238d070d761e0436187430e8a18acad3817502e205b43df854703be5d8426f94ef1a866394ac044fb83c6591c35d86c30e8618ac3178d090f6e06746438781084a569c9bc853f09be13ea693c71f2b952c063c08e651cfa2c0473844fb8c5618b427d8cd1190639cc73f8775066a349a69bd5c52b821e12683cd710f0235ac5808d6698f701cc6834c618d761b0c272480590862012403c3411c611806738852b1b0915eeb238c8718c1138e69b857b03c6027c3008c7b1a8e1b0c35d84e31a7e078cb2381511aa2353c6ab84cd100d351e30096470e8614fa69fc1511a95180635d86c30c5a180263dcd9b013e36642668d990d86078c35d84e32c8e367c3a1853f1b4a201e2938bd28af7027c0f186bb0d8618b42bd860189ca49f22bdcd370af517c6902891e8af7078c69f862b0c5e1804b238c711a9215ec24b81e30c5618bc212457b8e8614fc3a297610d861aec04f84e30af6395c72c8d4723da545a2bdc5f11cc23994293857b18f517c60628099100e22d4a8b95fd0be239c26a4c7430a7e1b0c35d809f09c6367c6cc8d9b1b42149c2f8861718f93106315862f18e118066d28e5d1cd2115406287450e86) (ReplayFast.packedGroup 6 0x3c0e0c9819500dd3b9e37e842d0bca48f2767c3530f11373e1ee8dce9d871d9c2854ea982320ca407e961924a939fe102820700da00a422543578ed610b437f85df08fe143445584d6801f003c1ab4d2f801e34ba73ac00f31b139ce00797629ce3003cbac4413801e104a734c00f3161398600796be9cbf003cbdb458f801e163a1d1c00f0745397600792a69cb3003c8d14e57801e5dda72ac00f289534b60078d2c9ca7003cb8a4e51801e487a727c00f2fad392e007945c9c93003cbb34e41801e5d9271fc00f28ed38c600796949c5b003c8ff4925801e2492714c00f2b11389600792bc9c3b003ca564e1b801e563270bc00f27e5385600794289c27003c97f49fd801e27f2708c00f2aa5383600792ba9c13003ca624dff801e46426fec00f272937d600793969bdf003c9c84ded801e4ada1b8c00f06e131660078c589bd7003c99a4de9801e4c4248bc00f122d379e00792ce9bc7003c95c4de1801e4aba6efc00f23b5376e00792569ba7003c92d4dd1801e4932015c00f005501be007806e9afb1c146d2449d893a35f48a5849f228535f62518d7c893b3bb4775849d1dcd373e0f08dc69b97083410c90f098e3114c6384495810e12526e4c75125d9371e94e92b12a7d37161029435044a1e226dbc5610c2d36d60c993729b671c44384820081fb046407e4d098df634220d8c0390361278e23089e2885f084c2174435842e10d24a7c2eb129d33366688ccc9b53177c9d04a0b8f16282a66fc76728e91b6e36d97488d4717bc66f42558d4609526d2c7672c51367e3c7973c8b331664a3f4d9b8ea6478a6ccc3bb28d9261627789849b2f1afcb264d958c6262ca6c8c74d289d1816241860489b71c4c26d477d8db61df26c7c3d7284d1f263e4981c8c03114c30040b7891e02da02ec46900b9362606c95269b070facac34d7f8a225eaa6b9c5c72d550c0637b984c821b0c040864d678eae5c8a6a1c7912709342636b957092db1e2c4b64ce9843e59e227bc6f909ed335e3c593c499731adc6c74caf8daa5cb2507c00f08e208bc9884a058432537a4ffc63f13f31004b2149e78cb63e6a0f1c2752a6106c606781e2800f0454071852f000e06c24f1c5f51289272e1e183c11435270e1b68aee92831da459e876717fe1d744a08c328d571ab4355878f0a125044be448df841a4f3c46f452b8a5637e24decfdb099a3f824dcd3792b16121cb25940125f611a492f84bf0c321bbc89149b3920655a497e49ad87a20f4c1cd831e935726ac79284571e3926ae22a84611e3d2256007971525a110be12c8267000a06e2003c803112a028c003842e934b038cae9490981961fba424c235059e242442496da91e323c426b49a1801e1e043c282312831267e05c871307ce4f9a4ccc1230bfe06424cbd58b2c25264e22d84632369051600781452e35263693f9402930b11dc37c84d692fb083c19583652c32040a130c6d7046a0b3c130497b801e15849a692a7021e5e4465749798046009c0a442458dde0914048828892ef003c3a3842b2f5600aa07fc11b01fd02de12580b7011125d627c84ef171525c6007806f25fe08bc3c1495f8e1a49fcb54959d2d3d254e12697450a312516090852905b64ccc48f469b801e00f49a04647818a1334053405d8a7656a4013844c80630ca46ea402f8ea6168c9e19688805b1ac4360828c801f003c01698bb00ba265c9a88031135a26f44a9898505de0f5c017835325e61a6a017c031132e254cc5d9351130a01744de89ad005a00bc19183af11d621ec47995590d3500c64b8898c805b25c44c698bb006200b4a1789a4805b2514016800f801e26ca016c02d077262ec9a88971005e00c44d286470d0a257c4d6497180ba4b544de496b846a0edcb6d87eb11d525a67b7913d053e43ba007c9ad001e1f344dc494f8eaa253a4b0c5df2461256e1da9471054221ec39097de929f0ed4bfb48318d961302030c2cf2ca9017e3e8945680b70c34829402d801e26e2009c5071aa1003e007896b2f5225146b980132f4220c43d286b10f7e0f5437582e7005e482c4d6899329ae2632007c309001e016c00987a50dd6265c02f86ed05be5dbc0178953134a26b44a28993036a0b3c6bf400f80b6004c4cb805f0f4a1bb416f800f12c227fc4b8894e8027004c01683c71319004e1d78831132e004c333806112a62614475887b11e6219434dd41313550186016976f00be01849a8869a802726b4016895b26a220c41e58013078e0ebc4afc99712a62514167895e92cf05640a58ea88027265c009805f0f725bcc0ff833d197100b6016895b92b626b24b1c7a30dda0f324afc99712a626ac4c68985054308ec150495b801e26cc3e989a0805b0ebc418976f00be00b4a48895b0e1252249ba8667132e254c4d2896b128a23a44d6495b805a20c4bb7805f00c2256c1f2869526e9256e3dd8830805b20c44cb805b005a00bc02f895b07e21efc17186b10d821f724adc05f26ea5dbc0308695282620c602e89bc802b078494e401190623e147c384cb1f05003e02e89bd001e5dbc008801500be0184c0894130d2a4d3428c87830f261edc3dd86b10d761e944abc3370e9225461899374801f359c4cb800f12ce25449fe895692a3265c4b1805d12d260444af895b093719d4368969b02a21df2007c00f13ce126cbd480f712f9)))) (q (q (ReplayFast.packedGroup 6 0x1e4c3db87bb28261ac436086bb02e61e9414483e506261d249b6816f2dce192434a84511f0a15748df8f251f1e47347ee8fd989aa4d427c2d13f236200447ec8f852372030c003455d824214742ae88c7101654f407c80e51f450f961bb83e507994f0ea35948707994f0696693b1025e548423692f70f764d9c3db94132f1605d40b9806500a6036435886c10d7e49f41bb94350f4a02242a3831306324ef60d58dfea74b037406c92cd0f0605cc1f587b728261ac4360986924fa1e9431f93a4a7774bdc8f485c8a7434e8490353a58a8e0a243a3831f07994e86097864906324e5ebc595be91c71d043a287472bfe0c5c91688e2a52b4a543d253958d2211ac93e9598a7271e0c346868f00dd05fe088817ea7230524c46802aa71b14349e8982ca713158430f538596fa241c5a053738c5a557292ecde324b9168e2d1974f250a4f029b0c70d28cd4d4605f8006a68311b48f788350e914cd622a96108af7039c230857b0aaa03fa999c26b04f65752993c4cd01325504218531b806a537a988c4b729e14c3631f91ef13f21d22982c19f24f600fc237863f24ca09a46f195f8a5ff038c9d752f7826215ba50bca1714593abe277982e8d571d9c17585e10d560e3a66fc13919bd299e1ed94d6831f16ec0c74a298b864ed250bca171452363c533438f82720e3c97b891492073fbc0ac8eae84bf14342f0859911aa2284426825e91cb193c454425f811a1b5c2f0924b29321c94205955b04bd1fde2f0890284ab1044472884711364bf425382550e4659ea188c7f70621427684e814b2065350e0108d428407069c10152fb827215fa979cff70c264112976c5fb0bfe3fc2971cf5920c20a5c83850dfa1be0c348b952cf83c22122487c23b121d2d5619588cc8ecb1da43b2876716a93fce82086131fe5295627c8a5496970f5c1ed8b4aa58b0b3c15052bd9746174c5d452bbacc2396295cc0d700dd4a9e14792a69e634ae479881551d694ae60a8816520990cce1778769066650e295bd58f0312060c06a806e9a87007c1834719811a1b5c11b847b2e1604e4254c8d511b2228442692f509525b6c38c8d42940b00fc112806e8247048c50252b58e0a594a45bc757116e5af2958c1a303ad4abe1478749254f502c0a4528d94ca1e9a555c9310f69097637d86f90dea2aaa12dc44708764f7212bd59304b6095c12e8eee84b7096c76a5257859e25aa844d2571d7e058c844525782b66262919c6130c224732562cac509de2aa2471c2f931221e0a3f5c7eb11c529562778a549e173c2c0ac9092a333462c28e9198a08f18d451e4b818a5203fa4bac975170613d45c0501ba0361c943909046a037404c38f901a992f1c848a64bad876e495a5afcb4f07b2325a592d7910f0129f653e8bad16be0f5c5644a7da46629f41ee8b24a4670f6c1ec8a729d9f3b3c8ca85ff21193b3e2fd86132125321691981aa949f1a14bda4a4b8cce3b3a524ca49149e47ac52546a3990a1a8a93bc1391281426e84d925b8c22184c8d2509ba136183484c4cf7ac0258140a449df80da01a42b746a393be1a8c67b5257846e1b8c357524d9ae2234a923c2f7078e491a922d28b021e31041a75241aa1a49949a7523d83521b32918c50f248948961b68782a43f08ec1ed838ca41f12447385205885a558446a51ff80c60dda8f8c7012f3547b65b18b4b09f22d7a8f1c1631d75476e0ff8223044a1e0a8dac78f2d1d46ce35791a38e6e5c12665c22b04620c7a58ac8cf07da1b2c6f381f72c8929461ea8a5095970bac6a842c983fa0b223a5c74b162a1d6c66548598dfa1bdc56548358802108a002c0c310b6216441a87fd25f200140504101806a040422b93ba81ff046c2ad933301fd46462cf9634a287189421688fe8937450c8c89811151a4644319849b27fa2a128c8c7d3151d126e548849b1511450e3e38a9aa27b61bc53783d914f144365e482cf150944163158748a1a309343b3876517f925061c885d7281121f646a88d90a074bd46a1400985ea0c6a001c20d001220040508003000a140a053c4cf014d213e246947c8e67060ca6e818085931c2c332844301720fb4164824b048e394c01581092e4d1a9e1ed94a48b3311ec2d4857c872352d449d85d70e661ed435387cb0722213c43e87a30f4e1bb4375980314822f247ed83af0b3206d48fa47338f960e4443e8733296a1e9c868894116f143be3428782a1a30ebc09c838a9fb704e4a12439187221f2c5f743919fb624ec1c887cb16f2175c52887cb185643bc54a894129491666a428b78872304e42f785790b9616641c890d10f960f1c23e50ef84921e6428485970f9617bc2bc85cb0f4243bc92c85c8a1df2f744a0850aa1a31f2c5bc4fdb8af23f6a2ccc7cb0bae16642f794649fb717bc2e585ef14cb483c3d24a518dfa5eba1c8c5d70b2e142449d887d1fb60ebc1c886f70bde25fc2eb8599a45a1e943758c230b322f221c8c5970a12175c49d887d1fb60ebc2f785790f6a1ccc1c882370b9648b43e585d70f4a1bb43758a650b3229427edc57f071a1cccc4b442188423154bb9853e9f135c74b7649d9843e5cc2222d8851ca502ce2ea85d70bde32144ec8aad07da043c8ec81fd0e1a523c2228e5301665f0265ec08d1142213465e84a6921f243c09c962c9f0f1e3cbfd4f8384520dda78dc6e32931) (q (ReplayFast.packedGroup 6 0xd3493286852f3d28365088a0d0f8e284a6f8cdf10f9a614a508ccd10f9a2842731c2f905f638547188408994f329c4d14e4da21a28c2722ca43059e2a5a70cd38319a21f1c61c495592aa0b3c4a34ac58432047c562497f92fe375a703c70d2e6d37c660e87d3187137669cc87d11645020e1258083058536e62778bd6958b51541684a9d953a2b1454f4d9d81863d626c0cd81146213bc5194d81859e44346b4c4ef150d33f634c93bf00dd33ae020846700dd339606f806e994f1f444dd4c8d84b228f25adc0331e712cb69d880ba831b00e40c64b2394760b3c5474ab581d2044253dc7251e5529c60738ea8925f0ff401548dd87aa0c9c15f8a6e8e7f44f454d46c98dda58ac14440b3816636e231ac13111b902ce05986350bde370a31ac6071d2d167639f812902621502059c5ef1cd6167405985db0bae1b2408786348d9339ac3cb87950d8e1af43cc86a31736233c2728ab502ea4d2231ace6b016616743cb873f0d8e1af43c985ef0a8e150431a84e5191918d623481310e8205d406a88771bb64b42059c59d1cd61e5c3ca87410d8e1af43cc80b3257a2ea42ea8b91021e137c272863508760d2c1a880d50d9102ce0598e4502de367409c8ca68c6b1b1c35e817509c902ce2ce87950e821b1c35e86b507aa02cc26f84e501aa233c0b8834b06a204bc1118ddb0826374449784670876398c737819f1c9a481ca658dd90c6a33aa364c12f1bb502ce73585ef19ca16743a083d526d21e5c3ca873f0d921af443b810f25a204bc2a38541044611a42098de9317a035470382c5040235a414c864b016633f22cece6b0b3a399c0b68d9d02e205d47228e6b0f2e1e5436388cf14e229ec591813916b52c8e3ca83d7153529ee7358a711b021e5c3ca873f0f322cb495e832f065260046f894351c3129c63cb87990bae29c459183dd14f529c61ec83db14e13a862ea85dd1825399e73586c70d7a13942cec59d0baa1774653c7950f2e304a2cece6b0bde1e5c3c9859d191b1f14646459d8f2e1e543c985ef194e323c2ce8e671b871e4c3cb85ca9b7336e43098dc29b7339ac2ff8db89b17362c0a98db09d3f1acc36184c09d2f17ec73d4e93842a08648674e8f833e49ca746c33f2fc5359601984cd08aa578a63ec12d08252c1610e974c942f08548a049ab95ea0f6456c497d8dca5a0c9f14003852e000a4a2c783069a61a40cf8648800f1354003493fa5da4bca45ac11912f91576911936687cb0f949fe93b10f6e1c24966939d075e54843dd978b02ea0fac0b9893f142e1e1445a83531b12549c05e89ab128a15747498ea11e5e4e8478f455d8c1a157474684cf099a3c8a4a2ce9f1e4a3ca42fb8944942f0f949fe87b70d7e1bac9b38a17286d24fe3dd83e50f6e022c49f8a172a7124fe49f87bb02e605d4a9091b902a24104822903b1e9a3e8c22b8fd8927f022c1f293fd0f7605cc1f592cd276205d4bc587b70e124e741d795212a7249f450b878506a62c142fd8e8d099e132c49f4b0581162c1463e860d1aca3a366488b8b1552363c5a74d65899a054481f4c7d82a2412a582c55d1f2d285e1f293fd26ce488c9e093a4927f05447a5455d8a9218342a28f510aba3d2c79c85290af5157629384cb18f90f963c9855d07ca47bc3c28781236204bc11892cd0f6e1eeca0988b50d621aec3d281730a8a05d4bc5816f06ee0c4c7c2893f142e05447a44a178a8a127c50b8f3d1f163e5c2978bbe942f127c0658f511aca3ce42948bbe927f3a347478e97160a3a4a480cf6b02ca3a1a3eace8702a23d0a1f2d80507ca4f14a9087d527c24d423eac3e5278a4f2a1f2c7850f0208c409791b11fba2404129855d0ee21eac3cd879327621edc3dd94130d621aec45a87a502e646fc1f283131f0a05bc7c786490bde4f6422887d5201e4db23eac0c5013e1c9488687d5127e225c2808011099e133424f8f22920315743c98901272e4f143c287811fba46c41a9812f04624ec43db87bb28261ac435d88b50f4a0ebcbc592d502de0ddcbd48313142e3e14392900ea78b1854c025397a7621edc35887090f4a54549e28d892a4e4f2c3c0939730d14f2e3db86b10f46549c03386bf2a424eea9e2c7b70d621e8c35f95210f0a4f849dd500f818a403c7748eef278711549d0c4cb000d403e0a8900f2032404422d8fd89dc33b840a8900892032404c0293a12a4e570a9d0c55d0c2a4ec43db87bb28261e143c08fdd23621ac41a9812f02de08c43d2978b25aa05cc1d783772f52285c392936c9203601406e80d900c6019c0ca95210f6e5e2c35886bf0f4a4eec3c289011f1d4e5e9d0863f1f1d4db674d81511f394d463db86bf27754a5674881511e9915762ae91ef8262601430a95210f6e1afc0cb8067277515762ae91b98f0246e434288b58f0211ac96687bb116a05cc9bf51b98f0211ac3c2941327b115768d8855d252a1e143c08231025e0c641bb91b923de49e49a8890b0f754d461f88350a3731e143c091b90f4218fc9d051bf8f0a0c64097878104620f943dd51b98f464fbc3d386ed063255928d8c785025e1e04a57978b2f5256fa2aec55d1fbb03749d895248abb3e3c2ae83090f0a04bc9cb87809f1f1e1409787810f2654843db86b10d821c243d28289032e4f0cc3495bf27420c4c35d8f85adce1d222aec5ef0f0a1e04118812f0ee2) (ReplayFast.packedGroup 6 0x5740aa8feca98b12fc37593ef09861214211535f8dde09c436650d3a1a61c7c866496792ce4d7aa5dc5cb2975530660e8bd7180e366c5f454bb8fe64552786d5d1218d3ab60b281671d593ade786815302c63adaa5bc6ef051541e6377824105113a5e74b9078a1cf2df43e88b729e7b452c79e80c31f213d767ae84cd21cd191613a86449ebf3cec7b8832b1ebd36e66dc8bc2a95b1e0c19b9374a94b0d0c18381a905854a6606d929912e3015c4b8548992e2015c171547f8e4a055a7efd6990e4a35a66b4947e9e7b3f7c8a54ef1804660fa0a7c7251e7905360a6814f1e4d29ee778872114f53f8e3908fe28aeb016402a8574a8eb1c94a3a51d1989634fa8aad15523a135a6a448d68a93309e4b5951558e4a45524a8c74912a21e0aa47c62d0c565f84693548982ba51faa43cf690e423e52a3ad4751539455638f9154a3a3452c39091d08b372c8cb9f859b1c99295606b897094932954524547d87a60f44a95941f05ee18b4a3e548586e2394c3c18a05069934fe4998d3ea8ff410c0a590b0a8fb349c6658694a8ef406c0a58e6aa8eb1c7c4b4547180de581434a801b060e4412701c68b00dd349eae58d270e42380aa36c3a907a15176809814b20e149267938151208539ae9248e6a862f0c5ca0250698cb60d32776c1591e1d3ae6a2e906902c63ae20abceed2256055c80b5467a1c648ec00f895aa2e32b645718ad30f9e2bc27efcfdf22e244247c89465823250a2a2ec15902b63b8aa22d647288948d625f8023091248d28c7c5d11d7920c616295b31061022624480889ef73dec266918ea89f0bdcc1b495b8302256c0c253cfa472080c18f4f3382ba056479952dba5b60574a274ec9a79e3b22a2bc14b02b23ada786d02d02a23c32a2ac14b02b23ac2127c24f0175513e0ac8eeca8971acc36184bca8830e5c1e85287807a43d40a08e52a19361d45f94b039606464a863c7450e864a1a6c5c1531fe932b66568d8a9ad305547f84d15b0fa2fb24adc12d2a9d16e668a895b1ad10c3e864830f0616431a2d9cf75232a46340038fce8b5b16b45e19819177916b62d68c1d0b722fa22d6c5ad0b662fcaa1ec05900aa15baa1ac31d06461d1413754298656000aa13c2ab05c5506638882e31d89237614f88dc96b700d45ad43ff88da0ffa9f3c06d27cd502e6c1858f28160f3ca08c2f9063d502e6c1858f03860f3aa04c06700c615ca9f9c4710d324f9e0348572a7bf543ca4e8572a7bb11b420084729df7056477d53d982b23baa774d2dd1032056477450f5825a2ad26d9c19f1b65435e87a820b21ad4d7613d935ca3df47bc858437d82660df29adc1631d81249e493935b02a65dea9e8c1591d554f3e0ad81591e194d9635886c10d765e8c1444d39a6ca34ec0ac814b1a714f2e1178f8aa7833b040b290b096072c0c9d2c3b307822df2581cb0307762b6296dd2db20e94e86048809311954e5e8a68f691dd6451c7ec8fc2a6db08841015059851e0e5cbe14ed3a0b2056476953699196025a9aac14b204d4d4635b943c9d8b1ac4bdc4ebda6a23b1475e535182b60574b694ec582ce5b347624ebdad9a3af29a4c3eb030d3b2684a81631d91113e76481511ff109fe234844e84db09b413f52f382a23b02976c0df2c014b6e0b28eb8a57b05947644afd846e2bf224dc49b15214ae62778bca8c431bdc31050c9a1920c348894f239e463f0a140c1d72c064412137c28104dd48ce35b9734a2372b8427a8ae8a0131b4c3688c268bd744748048f630bd6446a8dcd36b17c145d60508297053243fa870c347034e081a68bd175061a438202dc05b20cd2c668598f5909aa42aa588d119061a4332529c6d30dae294a337c66f2d82345a586d081061a4162581cb0316322c441ab8b0c9b0f361c1138273280a1d2233bc27305b9031e06391b88ce319c433b91c508a646ea7ead081042a41625adc03916b52bfe19295ad1fa92bde57f84f515ed369e9198da71849031e06680c6a373031c06880c91d810d0e0d38343060d459627084692371256e68a84ef16622f6c5f08ae112b62daa68aca85179a2cbc5b48adf12b62f1a4c9c4f509f22eea33bc455132519c633b867d0ce234527ead2b922ca3f5419590fea5734ae47e583271f6d4ae6194832f21e14ac6939844aa50f03cc6f052738c5e4d52919c675250d4886b248b2d81a601e459651efa0ea1c8c85e4f35806a3cd28dfc6990d2208acbb851b98e1e46c6272914189c2122c2264fb5806a3ed2867c0cd019e453a74bc0cd1d2d41e66ce8e96a0ab084c10c90549b3b03446ce4687ac7e00a40cf86869ed741e47b541d7a562075c3188748a0f3116c23191449f6b00e401b8fb49e6b00dc0198f34a08320cc0dd503f807e08840374fdd8bfe48ca7d1c11f023a04547d44f8f88b6105a7c5c03b25713dbe01f806e9ed7453c22f913e9ea34b6c1b34f4b86560d8a7a4c0bf01963da279ec71f1f913ce6113822d06453c967b4871f1edd3bc6778871f1dd53ba674d8eef1dd214bc97f40c79e4a031c0678eea9e4b3ae406590709d23379c9104e839d223c9406580c51d053c9676080bf1eb13a4606380cf01823a420e0c1c1063d3c8e88c8329226906368a7818d228d3c7e3c18df09d5300ec069806e9d2f534ca678f689cd741c438f90789ccf089c116831e942726ec3e189c09423))) (q (ReplayFast.packedGroup 6 0x99cab68edc837b2c649718a86811f0c7c1738fb50f760facbc593b105ba0f54966808f026e05ec0ab81bd09ea13cc5918ee91eba05641058eca837b504c0de85fd17aa2f445b585090afd06f65918b8b155232441508b4e82af1c9483784551ea5023e16e918c80174b343db87bb0d76027c25380eb2a7211b431a849706121b043589413276209fc3b8879504a60f141c58677293a4d3c2b792370bde3adcb2c815700a602f406b828f124a05244bc80712d5a11cc319877f1f46002c769886f1eb23f5458c8ec12c2e4c040df400b9f4612942d681910016209c41587f91066225c04781bd1daa57f476844a78f2a04b425340eb813e0c243db86bb259a504c9d8827f0f761dc43ca80eb0cee543ca4e82dd269e15bc27e82532f5248dc2f78eb72cb2019402980bd032a035c52981570b9e1624728874912ae0fdcafd93470c6612947d185ad1da621be77d8215037e20cca7d45ad832220944138829112220cc43687d710de23e4a5e90f30b5a3eca47cc1591d9921be0ac8ef88faf0d9c10a820f218a43047d885ad89964cd2252c4a5163242cc855960b1f5512967d18fb50b5a129410a820f20a1129625283668b5b3d5422a907e894b21ac437883325ba06fc22a905681d7027c3db86bb0d821ac43dd94130f2a4b5407585ef0ad215ac1c583d10f360f94c0884fd094a25e40bd828f2dde037c28c81490e92580418982091f46031c04f830928264b3413f87710f5616b43eb87251df63d440c847d79f462d6c850805111f21f5a2d6cfa3018e4f642d681b1832220a4415886d03620d9c88b45ada1423d4a252c7b7013e03ac96a94130d621b042b4838b094a0f4227ec795094f551caa744a587ca47421c5c289063207240e786950f0503ae96a83af013e1edc35d86b128264b3413f87bb0f2a277c911936701d604dc0bc817b16b616b43d197a92756165c2c489570e92557cbd1866708e21dfc34a82e71f4618cc324840b24464d9c96680c7013e0c243dd83d52762504c27e93d926a639341c586d510f6228425284a7011a28ca27ec25d12ea2a749738d81071621ec42b88f325422924105956d29ae20cc54f84fd0fd916b64ef92d5013e1edc36086b128260f442e885ad051211c49ea40eba4464d9c8e8409f81d61eec3db809f2a721b0435893b105ba256caca822705c657341f88f8492b703ac3dd809f0f6e54e423693b1293a15bc9fe895a939753cc3c140eb813e1edc0758b450c6a1eec0bd892681d74b5404f87b72a3e54e431a8fa90b821eec07587b70d761e54bc5818112f25ab495389ca9f53027c3db8b45273a18d49d886c10d620a2caa94b458f6e027ca9c8b450f760fac7d4922327fa0f3a7d4c7bb259a4ec41f587b70d6202ecbc580232d5a3e1412283cc9f0b18fc9c34b458f7603ac04f87b72a3e3ea47c240eb8f2a04b4aa7802701da03ac5a24fa98f6e1aec3dd8795072e0f3c9d4918912f2272cb564f858f6e027c0c086358d7e1ac47c2863509813e1630a951e874311b4a0a92732ddd027ea44809f07424ec4a87949d1f0a15ba7aad08520fe3d547d48fd91d753e16a09978b0f764ec4a4e93d305ba0fac3db86bb0d821ac43ca947f0f4a1e0cc08945523123e12a3fccd50b9e0a342c4813d2c061d22529d50f293a18742b743a18f76027c3db86bb0d821ac4a098795297e11c4147948907421e941cb83cd051208ac34a81c513960fc418349cb851e44148ee85892c390e86a44947f0f76027c3db86bb0d821ac496693b10f2a165c1ea8cd50b9e0a2c2c48a530e920e8475c93991396537c6c097ef1c9952263db86b10f4652227a9d07720de3d4c0038fa6a97f51fc89754898f76027c66a8ebd28ff548404f4f9189aa3e420abc56b2762522204fc09f02ae18542b593b128fe522675b80d729114f460a593d0a9131edc35d87952f1655240c0547f813e055c30a91d0a8ab15ac9e982731d6e1e0c3249868a3a34bcc8c6c72512cd055e04f81570c392bdea3f924882af2bdc3db86b10f461afc2c88c4f013e4ec40ca81569d6f15ac2b4948882af492438f87251d6e5adc0ab4af78f6e1ac43d187bb12b70fac1e7409f8f6e1afc3589223013e1e942e885912ad1027e96687b723a217441f287950d7646343a485c90a2e0ebca0993b104ba1eec1ea83eb12b6027c57b92f3a5e651547f852f3a8aa4bca9a9cb7716d62da45b7986116e52bde4ba8af7153a1c944909353297d474691187b70d7e1ac42c887a326ce47428c6d2230f6e1afc35887470b2a17243d1918d2ad34d9cab4518d8f6e1ac435f87470b2a17243d187bb07260f3a8c4c3a10f2a0fc495345b3a31a16cc2299188a5cf25d454e92e710f621344798a49076e09829ecd3d920e155a62e68ebcaacf17ec6dc440f881e01baab2c3b707762912aadce1506414b16a499154a25f44bc7354fe39fc63f0a897c15914f5316e38f8725225d2d1688296ac953f2a7c5c18c5b258a2d12aa9cdd91d7152b63c195ff295954d6a78827d285a61a2a98c72525b554ae5e185bb17d153de3098db8a9df0c3457553658d821ac414493652c05537e50a8a451456253c50d4e87819603440628e86a9a704fc181802aa99f4cc42b754cb81ea0a3a4abc9570f0516b62d691549fdb1e0c3a481332a693bb60328376961b3bb484c405b80b61c94586416782ce) (q (ReplayFast.packedGroup 6 0x138463093569a7f167c2da85b11891166e5aa859b239d3396a658148992f1e64a2c4c918f320e6c697874896b73a845a24aa796b617742eb8aa696b72b0c2ea8aac969f2d3c48f4b5596464d0c2eb973e969f205440c87f910065e541678d8c968b5c045f14b03852e3b6a57bc793051e01ec87183c902912a7e924872509712a769af923a9197120c4654a53a2ae325c8e94a49a7de11b4a62977293271f1c64e4975a2a61c948e74963a0aa414c10a906689630fb4ad942b78816025415e82b709612176317862d0d861aecc2044a390ba0642250cef70942128c8b54723a17e41dc39190b292b705740a58da2881f037c207495585b20b5c0374345830a06041a283f482cf25540b3815b1b1525560b39091029640aa499d12d233a1c8c8ca48f9800a0b42437c86f02ba05547fb486fa09a052c85d44bd890613a425e486b932636e2415d3631b1a3ac23ebcd3f126605540b28ea68da31f5c9e04459a5b6116439186d10faf05640ae8f268da34b6c22c872323de059476041cb839654ca31ad533039609f467245eb8da21b5c51e45b39d2a05447a745ad82aa3ab2253c021034a47ca252cbcd0f9a2f2a1dcd3b12f1d09fe7c891c0837f0ee4150400b801604b43ca87bb0f6e553c35d9546815351740a59019099e3d0a005d3b1015206fc9ef800a837f04cc054978b27ce0dfa005c0a9094e06fca0993f3001618d4a3b400b894e02a40df84a50016504c9f993b104fe06cc2d684b71d2e16cc73545ad8fae18746f844a5894e002c25281bf015216b42f58609278e15b23ebd2030ad918d65d2870f090605ec272460987a20f3c13e831e8bd71d1ca8093790ad912969d883eb094a4d222d6c4a7037e4ec40058795030200ec0d98079218e1c3c241935f2bb102a69d8800b0152543ca4e92988153002c25393b1259a06cc0c0807b0f6e1aec35f86b1282609fc3dd83eb037e1e542f58471051e02a425b91dd02921d1cc398409287a277c9118e510d2a519c0e2864881531edc35d84a72762002c96681b303021e542f5828f0efe1b0435887bb07d606fcb5887a30c3a01ec0a4965b0b5a50f4a7980a92c0d17ae00584a727624b340d9818100f61edc35d87bb07d606fc3ca85eb27525c1a2f5c7b7037e002c2f584a727624b340d9818100f61aec3dd83eb0f2a18242e097068c131e540df87b70d76129c9d8800b259a06cc0c085eb096e39ac74b941304fe5e2c4ef85cb0b1225442d945eb894e1edc0df96b10c3a11b42b781330f05129e00584fd026206fc253857308da5ac43db44a7801603649d8855d1d6e1dc40df800b0f761edcb58846d0d7e20240b783eb07ca129c06c81312f161e543d586090efe281431a822b0d1e27e4b5685eb24e518d63ca800b2f16129c1f287bb07d605bca0987b70d7e20240df96b10aba182409880d908da28143bf87710f563164b028695003a18fc28c94710bd70c24a498f3d0e4a17ac74986348c131eec3db86bf10120f9496244738e4a455c79291491f9203149e141bf8016584c30484732f164ec400594130f2a4d240c0807b29e20194a04922301b645943db85ef291e09fc0df98112e0d06fe36086b1030253c403280db291e081405e966b030e173c09e858910561dfcc348749037e5414aaa9602837f18cc7d1877104a609f41e796e306120fdc3eb81bd0322209c414883310da21ac6e581bf06ce4352435d0e9219a5354af447d79f461c940ab819103622094414804f112221b43eb8f631f76445c003911c9057523c4a894ad2a0916ce0ad8c5b0b6518260059613001611cc2bf85ad8c3a488a239c00b09fa002c06c93b1282616b49f993df29e211ca2d6c7b70d7e1eec0b785910d760fac1f287710016129c06c978b2762504c3ca87ab0c12025ca898c4f0046008400f8c59040e146410485ad0efe08bc3a48d4306123cf431ac7250bd63f1487585b981c62d522d6d78b2762504c00580d90c12544c62c83e50f6e1afc3dd816f0b22313c96683eb07aa15248aa94991e7216e4581457fa9e2060227ec6152a25129e9d88175094b2e940d94473a2aa055480d44599e664af485e441ba29e4e5c22c9146819303247a4400ba8264ec400593f327be44bc9d8800b27be504c9f9856d0c2a0a3653d816522a9068e8a28725237502a6a058e4907a1027e4b183ce8017027c05483730efe04cc3db800b0d761b049d887bb0f2a0fac0d186352a7211b42b7828d05ba1aeca8f85c11cd6052c80d817b051e4bb40a4428dab2a073c9a041a381520a343bf93b103460b74897428d81524ec40d182dd0efe1eec0b7826794f6082e0a8901a83471eec3db86bb013e129c00593b101520dcc09986b10f4a1b043ca828b051a5064a878f8b2bfe488c06e861d030216242e740a9a59a002c3db86b1013e1e94191831d03460bec3c1941308e208ac34a863f2a721afc13f874708121eec9d881cf05ba082c8c7856b04ce01bc01580a901bd099e16e89551d71082e16e92f702de18542ca8c4f15ed03ae3bf837306324f744a8408faf4610044e5400ba762002c16e92cd0f6e1eec35d809f094e03aca9c846d0c6a125c1d78309282609fcbc583eb07a24ea49fe93b7287a277c2b78597040a031c08981330f061a54319841b0c7e0c7c70a8071011e4bcc0bd81bd0ee24f647698efb1b960d9c43587f91066) (ReplayFast.packedGroup 6 0x2043dd897f0f265f6c147814919ca09341ce87af2a7234bc7268fa720ce41dc83583290f662d0a3eec0f1019211c42b3877f057a209c0c380df072e1f72430cefb06ce21b4414899902b23ca2413c0f1019211c42b3877f057a18040bd80810f7625fc3c997db051e0524672839d24de1ebca9c8d2f1c9a4f64309880385da446a3eec6790f261e84bed828f2efa0524a9c89f92c0119e607885cb0282583c33c47af807632441ce817b0f7612bc6e589ff288a1a146dc88608cf303c4064877f08e2172c3cb850f090e050ca3e83cf0dde023c2604459ad9e25dc2208459140206a43ee460189065b3c72c822b13f213043d086ef13590af68e887af019211c407891d10ace55fc25b84bb09660af42e544d3980e2fa45b9850925f512d60a5900488e708ac13e8316857b1e4c0c181810076034caec8079051a0f2415e81b3259a35fca4294dc88bf047c0f444358ee21c947d59081116a418220dc14b127d0ce60c68dcb0f421302105c7972e365e8ca02418dafce172a064c18d14a6032410595131cd5082e2ff8ef8831b0324a159367225d0326078818d0ace159429180c90b921e5c28787830e92544c0cb83132bf629ec0328053017a035421389511fda053c69f818906723944b1f8035022a247c15f8d7f1032200ca3a948700e636348ba89691ed6528486940c9831a0324a898a7b02d6082a064c18d2a2603240c68435092e148c53d814f096a106c38f847281930634064951314f5032629180f1031a10d40a78a53022a00d424b83af0192117c25a8f251ed6247c40a88190ff2200cbca96171b1a1b5c11a86f9099e134c7008e05229e23f4a50884704c112d63928b4f290d117e29b8041092e148c6e583fd096a1e0cb4e954d06324dd46bd824d1cd2247c1e68071102a094cb89443581aa4d9a0c6c18d1cd5109e3c194f512a107a601c8c70831b03c40c68a530a7614e42b385650a4644bc21381e90b921e5c3c194f512a20194a78947683d3294c2ff8497096e10d48a790cf229207a40d14435892e294c2ff871f228e44fc01c83f9086a3a5c0bb9476886b047421a8190884f17fc08e80cd0e421c940c88e6f238a2094414889108be068c25b97732c26174488287830f420c4c213445f8072180422984d50fe23e541048ea883d3132c0f4418d831a39aa21ac45f104e20a444487f10cf210520c6c0f1029e045c01a94770a46247c40d88151032204c41c88891eba44bc03d818d017a033c86790e329e24e7cb178434831b20940c6914f0c2606420c6c71f1ec6013c7b58f5503193d8e38f87e12942084410e90d321d2446418c827d2b393d760a78523123e204c4128117019a06442ff8a529eab12dcb0f4435892e094c89f843521a5053e0a78fe29e3b40ec0a88f1c9ea7039c9d74f518906610a7a4d33d09c13cf633187149e734cf415f928b2b593cce29b92b09e435ef460d4ef9b092306a73ac1751ce935be2dd8d6e93271dc44c94ef78276534a6e1c221284d35ee30a8dc2942f1e3cbb448e3af52238a45bc11f142d16862d088b6810f021c6bd40a7818a029a4dcc5c113713ba608a953a91271dfc4494d9d819a367276ec5612b0539ceb078e7283971a3c0e54db3843e36ca6bfc48b1afd39060128e409db70fb49eb48df806e237a76ac497313936fe3c793ac92b7256c6df40039ee23f2c00190f0953b13846c584e50082385a22cc06f1c2a332a146c07d153903c622c80f1051a0354a9344599db637c40788edb026615dc03696370f464bbc4ba428d81e21164146942b2a4d0a3607884591b120a3222cc4591db603c4099857708da589ca158ed500f653c49b48487276e52ea76ac0f1026615dc0368ed503093b6e078877f22aa0574735445981e204cc76d962708b13b6e078828d8efe0a3276ad4c703013b460c3968701d200aa766d2cd12fd3ade60f8a9f97ae178c60340f1953e544c0788fde9d630334067914a8b370f2caec44278f26498421387490c86166caf294049d5b0e4ca5283449c93065c3eb4c4b8fae03540cb4a9f9c9203c49388ead18962a7a756ce492a3e3a9e3db897e9c9303c49388a9f149212fc4d44cc99c9240f24fcc7830d1e27e46644e9589c214ec0c44e93aea2385c46783f49ce30a2491986c109c939369a187cb164539260a88f209b975ab4ad385110a8d34fea0a961f0a8d18d692484cf0b6502c623680b08b374f8ca88863481e303c40bd87bb0b36576414187a312fd166e078816d0b3534beb928a0505810e2e3dd897e811f023c18f874729ce3852078c0f10f761edc9ac83970d620e2ca8087a30c110e2e07887b70d620e2c3d18df0871703c43db86c10d621eeca0985650f4633541c5944081e303c498386b72cb65e94287960f0f4639c41e74cc9ab4e151a078c0f112eb62ac480cc1b29d63322430c799027e0e741cd8d2f277a1d22078c0f112fe576c3d140f181e200f40b580e910c2166c03d8c910291166ea9886d081e31594078816f2a2625fc3d194c514921bb4ad989010e4a166a480c901093a2eec4d496d112e926a669f952a81e3061c1cb89a92a0201ec304814901e2372a4d4c187072e159c2b280df12fe1e0c9f787a3140a1ac435c82c313520fd49a7809e9b971e4c3d186b30e9128461f682f514224d3a672c793079233926dcc2bb0e291b2636483cc9b17)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x200c18bc7cb09ea2f8a181cf2316222b4a176c16f02d6035403287470736151c0a48979010e5f0c0de8657062e0bb41e682bf069e1ebc18483030457445486590e51f7e0cac10a88cc837b1bbc12294f3286d06c60d880c9000604c40788471031a1e840cb9869037a17249dd850f23ae61c4b8d83ff0a8e1924085822a860729f43e5841a85db080c8f28458838b0c0c17c83cc837b000c07880c90262589c0c6819701aa06f474a81b130d20194a8983e50f421e4c3bf8471256e14e4085810f0e92080c11582bf0c921c5425786cd073206a421b82bf1c9a0bb43ea8ee111ba29f487485fb21d906f60788003031a032409896270362065cc3495130f4206f406a805300ca0f943c984710a6e1d240e28395286e120c9c54395a4fa18fc73841c587260c5c1e686491d2649f20dec00302e606c406480f10262589c0c6819730d20354029951307ca1e843c985470a2606f47b28dff038a41e20dec74708e204c40cb8065257605ccc3480d500a6544cb13877f037a1b2c35f84af1bc619244a2923905860fda0dec747286e27fc18f83cd07ce0e5438a94448363032400181312c4e1dfc078847121de1a2c0d3819700a606c42e493bb0a1e22bc365920f09263984a7c86c8836306c400180c90262589c0d383e50f261a2c3bf90ef08e206f495b4459a4da0f3219cc455009106f607880030262065c06a80532a260324b13868b08e20ce46e586bf090a12240de85371bfe131c0cf81f924660fde72687d507ee3e74807901287ef11640a8900f1d3506f63a485471cd20e4c70a865b07ea493c1e641b1834e032400181312c4e03c40cb80d5017a544c1f287a10f261dfc87787710a7214ec085810f02e61d2411581b12d5a12bc011802907ee10dc0de445f88aa4c9a21bd4912f520c1a0dec64b0a4606f43668e5707320a441e6830908be1c9494a882b100221b44428f1d086610dc027804d09aa0d9c8b9445f8faa3b8422f90111ff6404c08f82151ac9117e9b1880110da22dc0a88eca88b3054477542edadaa1c9481881511e1d06f638686591c9a1f5477096d511ba3b5c0a88ffe836354e441893f6834f063407841579cc622ba06fc39720b2195c386865908b101a635a86c70981016e3a48d430135000e064800308e2589c0348699282625d2001c0f1000600f429c853b0216043c06f805b02ee05e464b84e10f7620b404387972e36055cb3585d104a65ea41d08f39060e069c0d8886b037906c674b81b110d604741768435a27a106ec71873e85db43fc7bf919f2342114c46f41b190d644d47b490e9053e1cfa0abcc97105a12dcbed84090b71016e064847101e2037c001810f021614ec29c803d0efe159c0c687930e9211cc0d884b702ae258c0f4817d2bb2166c3dd9491086a1c9402d909913562b4a0f4ce9703d21c9484090ab1632117c85141e9a0ce41dc837906d20e2047c26581e88363584c2e4818523d22b1c71286bf1d59055e238810f0a761dfc2b3957f02ae3aa4aec82090d16089412981b1019a1c9408e841b096a4ce458041b1823a1dc4a2e841b019e0bb40d84157821e14ec0788597075e061427083d5072602a4173872502ae4ec4a0990e108364cec25a415788362f5c6038c1f0bc6134a054c4e1083602a45eb40df8006043c085853b01e214e401e80c90efe159c23891d102ee05e464b87bb010e12cc2e485d10f2e0504b8d87a101be13840ab806f27260afc34595630e2a48f49c848279d422d54b848b448b73172c1e7971b05f23942259c0f123a2000c08580c90a72325c043877f02f21eec0bb803d0ace25fc3d097db01be13044bc93932d5910d683b906b20e217ec99b42d187f2114c219422b8f2608ac15e9491062d0af6bd1960282af28140d3972523b5000e064847101e20af40ab80030b921744b358d3f0f2e143c2c587a104e254d4a1185468007055c07884bb096e0af4064877f0ee2148c0018827030e0e5c416850f2e36151c23989630c92310421a805b1f4e419c2dc905e800703c40ab84b3096e125c15e807b01921dfc7d185670ee211c41d78523104e061c74b8397105a143c9d4971b2c1e151ca3e8cd504a6024c1848c871cc628146e882091e6a25fc9d8800305a2217c30990e7116b2a3c60b82a11671217e88c88b521d10b4674b8fc31e6e3f1c267897680073e8c3928999123e206c42f887105a20d9c4b4800293333f2c79d8fb7052e2b12416c07b0b9654043c991dc8bcf17fc0c8882d0bcd25de7e18fc71f8217ec22d96a292d31c947af82971f6e43c4885899919ba4bfa413c157057a05ec06987bb104e25fa466c0e31199209ebed8af68f5f0d3c15f93651c9918063fe8d8c88b3151c1fa87473135055e064877f01e20af47d1856708e2148c06381570b921744287813d028605042c5971b2c1e1e842a38d3f08b218043d7843520be4f647d3906720da083c071832b08b635623d7ca05034e310432d9725258d1806238877f0c0205ec06f806f140208243d780c71f461dc43928efb1da61f7618688608c0318043d7d4f727b118060638fa30ee21c9477d821910c20c2457f836510d221b44098829020626647f04157818e03243bf85670ee211c429187dd0c02037c502843520be4f647d39067041e055c19580e31402016c46646018fba03c406484710ace1dfc15e860102f6) (ReplayFast.packedGroup 6 0x27ec20889c6816303ac17680b087370254315834597de308c2088bc885db1b0c4fe91e881630d1400182ed01d61aec3db819d068a03d400183cd07364894058439b8d761edc0ce87450c5618b42b2877f0d2a089498980b0868b000c60c80eb0d761edca5a819c862f0f9c16e430382723e2215ec3d9167909ee222834a81d703ac0018c1881d709ec96a80ea84f709ec0018bee84f703ac13d856500060c0c3dd92cd158e1e5414793590f42504cb8d93a90a1e5e2c0bc82bd0a8e34fc225864924e60c4c3c18667318509ee0018bef01d6000c181960f0a1e4ec43ca83af16f230d454a85af0ea608ec1e78c871ce65e8c907971b167a050413d82e707ae3854bf995970db2308a181c0eb00060ebc9d88b79152a3034181976d2d210c0e46c92f511d65e2c59e427b8a1e17442c6426b830e0e5c0c0419b86e601ba075c00301d6143cb8d819b192e26c4706419b81d6583c0cd971b2752143c1358003075e2fbc5bc8c19179216c413d97a9190e483c1898e2514822cf49838783026e5fc411b83d90f42199c43d882126964bf46118613197903ae135819b000603ac176c3c7318d03ae001827b2f5203ac058cbef16f2303460c8853167a0f64058427b8006631a135c003186d082e34295aa81d7043c075419b8006066a0d8cb7907b62a520cdd47b1bad03ae1b692251422554206fc29918f502c62849276811f47e435340038006023c0588df101ea09ea058c08f0d761edc001808f0aca159c058819d0c5618b42b293470ace0aac63087cb10d6390c73640b1812a102c36186b32b2225c4699408f81be4b344ba80eb011e159c2b280df0f26000c0cd8713016235fc15587131b16138454e84e50e8e0104223848f1cd225549b683cd0726136a0cdc003011e06c40cd40eb81d606c6001808f0f26037c3d081b105ba0f2c17641b18e2606c42e4848d055256920d8c48305525d1a0d3c23b0d5d066eaef87a281bf037c001944d01d6082a078c70d2ef903ae9db808e81bf000c06f80eb2762037c4ba40eba93a543c2bb40df811e1e4c00180df0f06239c11680eb27621edc3dd867712ae143c9ee95390b9103ae001808f01be1e0c11685670aca0aac3c9944d01d61724287842712ae061a075c003289a159c2b2808f0556037c3c188e7045a4ea43c187a10f2603c41e3922506262544075891d0a261304043818081e3159c13583771216255c19e83ed030214dc79e905881bf159404787a10f26000c06f85c92e3603c49d894130f7619dc16e934707260f2c324961f25160e82078c08f01be1724b8d960f0a1e000ca4c877f045e159c2b282ab0f261dc43d0944d01e20c241e397a91c4a321c90797a305f20bec16e8141052202a499e93912ee618cc87793cf1d0621ac76983031eb23f54760906103364c0a078c0df0b92583c28780032932199c2b38565011e0aac3c9944d1b0e03c40c38e4f021e0f341d08955285a21ac5868a7d0f962f3c5fa8be3114630a2078d71b0a1e0e4c1e68955068a0fd42c5828f02823654945935d1c621c5206fc08f0006069cbd482dd2762159c2b2822f31aa0f1c18493a90efe0aac3c987710f42165ca26854901be061c0c2933d01f614e4085810f026e5df4bd1870d03620c5c5eb80f1073337cc60f41b19d062c3476981b106062c645af8b8a8607047477d821510c106c63e58b7f17ea291c5f18c13186208dc36b8dbe81bf0acc05480df20b212bc9a381810c9214e4bd141a78006159404781a728264ec41fd944d0ace0aac16e83c90cee1dfc16583af2f1606c418184f5072b22d45b94303a8261edca9c927d1d061dc458c811d1da63bec10a87dc834f023c9d480030ace15941558793289a069c135c187030a5a1c29c810f19224aba0d3c08f27521dfc00185670aca0aac3d0944d0f26037c9a381a707ce02a41e684af04e650b20d3c67705ba1c54324826b2efd037e06f85390a76043c3a481a707260fd206fc0df030106f60de84c2855700ec52a408f9d9a023a153c661196909ee349942b25d615da047c1e9011e17440019515041752643af95670da107a69d8897e83632cc45ed8b6b05422a1a047c0030362000c2e5818d090e050496988ed079e0f4413d84c10716321c3cb800302f202a4a4e97932c1e03ac04741bd890a5c320d8c97f0f6e4ec41fd951e834f0acc1558664828b1afc35885cb098503c684b8f57099e132c0ac89ae81530a9c15986cc8007000c69380030e861d14add95d131ae11c403780f101ea02a46658c91079902a600180a90e86151cbc298d72b76065c7868d3900f23182054c00301e203d423895bb31ae574403782092c8e18b450286bb261e1b1468c87b7032e34e4aec82c303d2393405440f181e2000c23895bb31ae57440378745034e332c2e58145079d03265538aa8800703c40018131019211c40d881971af605ac0b787bb051e06f42e885c91a7e1e8428781410a8e082cbd482edb19a5bea105d71b0a1e019410581c50c9238c4c3441bd81e2000c06481312c4e06c40b595130cf25f6c3d081971af60a3c0b787bb01aa1dfc3b882ed0e92362c43b85110a6e0c0c1e48ce5010e06f2181c16f01aa0c0c726968b286e27fc18f84790e4a1f2c41390df15e90c0e0b7816b01aa0c0c4ff9437010e49bc1ca8f23228e45347b484d516610c0e18f8303072b)) (q (ReplayFast.packedGroup 6 0xedc11b808d10f6487442691f52db609543928c1507631b9465e4001800225fc1d883992f521bb407a823f2be65b943b3879114f61e8ca4187b5300e0ebc49a850723ee5d5c59c891115d10ec64bf8b5f08f1000677c8bf912fe4ea400083f5135603bc1d882dd11da44dc5f4913b0a4e44ccb0f851d22610ec64bf97a9119900064bf80ef00022a3c3b38a6313561ed45c188ed28d608ec49a91f712722134be683b112425b6c50f48cd8dda2d52000cb8511da0b742f289ab01de2f5ca3580ef079a5f348909129000214a47de817902fa3a344664b8592fe2e0e3768b5f16ab2d543d14b5f8796522a5aad8cb300d2d3e98a929c9697143448a8b498f225f525a2c1392d892c8e28696ba9623027c3d34b0385d616f4915494f97d22ba454785bd129d2c061f587b895ef4f4457b4aff99ea177c64a4af9980e177c5eb4adb85ea0d42077c0ef0ad92b2e0a9815b1ff12b16816814b212905360a68ec08a87150c6de408f87b6023c4904a638dee52524ffc3bb0da61d4c3cf48ed964630622aec47b25690ad660e83bb16e50aa6531953e81df03bc0058c1881df0aa4077855d11da488c4ef89ff0f260b9417180f5047e2b14aa286a308b221bca9b82b3056a0612562c5c90fae52640b349ff93be488c4768793055203bc2ae82e501ea1bb4562812d02f22ad40bb80e90ade55dc4ff846d2efa052435186bf00f613045654ac5a44603bc4ef82e505c608fc47680f50f260aa42ae8ac52a121724aa286a3143a54dc15982b5030d2b16476922301de277c17282e3055215741e486ed01ea1e4c672977d056662124fccdc102b2355a4e8c39707e923b6154855d11da172c57f48ed855203bc2ae85cb0fe64c943af90bb11da056c8cd4903920605440a58ebe92e30f3c1e882f903860c7a154c0ef0aba274491189df05c60b94904812d18fa15bc4fc983b08e20aa457c948304f21164979886b12e10aa69048797108217443a185170f06161c3778e8d055206124e8c0ef0aba274491189df05c60b944bf86ed0f4605040a187970b12162c8ee80a90552061c09694cf250d27e69748ac481df2b6c077855d160215744bf939d13f211c42b7812d03060f540c083af264a1164aec8bf9183e301c5f4949111ae2dca4fcd32513f12c062e48affa64a21ba57cc5c52cb927ee3a189fa95ef3aec0a88fea95b725fc07793a918321574a3b84710ade04b40c0961323a12b163eb89570b2129ee5fc8c1f0bca2f5a077c97f14f62b1460c855d24462b2c9ce93b70b2e04dc2a48bf9183e301c5f487670dee51846d288d307aa22fc96c80fb310a03bc3bf8a5281df03ec1ea83af15b6052452680ef06952b6e1e398ca95971724a78875e958b4c9453dc97f2446157453d93a929e22aa460c87250b5e41da554cf2902b242ca50eca1d1e1529ee4bf92230aba4ea4a788a7b25b653f43684a7ba75227440a185890f262fe460f8c1917862fa45b985e517ae1d24b9582e7151e299c51d80f72f522ba2531d1f9243d27fe4ef89fe94ab1c949254a4d97f2307c6038b7307325142516c337030d2546912878306e625424e8c19d13a227f250ec16302b63b1a508d5d9124d27fe911841309c109eeb43827a93f71d144fe976093f3294c60c49e1818651924e3c299053e43b24d7c1f52bdd26b680c81511ddd26ae5b98c1f07b62a3a4ccd281015525de4358c1892eb1af436384e48223552408886310d86007c6ef49719a2233842f28c9291bf237c89049699de6054480e496399c2343c5d58b5d2e76331225ec4bd1de2232a4abc7970d6e1afc24396b881d737c4075494590d625065ee84ed1791247604a840b1d3d242e6d38c2330f230ca222d1211e02456490a844521b122d64858fdd1169242e7ee90b90bf642ba46fd17d21b2323478048b398ea0dc2308c6111165022612580888c07180cc5448dd88de281220dd8ab083502ce0599536919b5694a7084e10e161454b1d8786916b18342fb90b2916718347f8460b8c1630142ec8be281fb0ca407e48af9c4a0c72451c689087a501a13bc277145a0ef456d486180ce22ca0d0c6cd00fa068242fc1f9058506be5c28c67035e2d22418c50d128120b62ed8d28905728d4413ca3d082228c2401c79115951f76a5c83b714351f563e58aee8f930ecc5704013977a004c5e247af8a0e359a2a9c5530a962fc239fcc1d078628ea364cc1d07822ba22f9c5f32f9d066e1ba819a8cf3559451583c316f9182e2ee85db17a517ce2f9860a8cef070c190460b8c06182c85c466da62e19b45a046598ed22cd2325cf9b25750ed660e8b73076a2ba20abc50f02ad18ce81a81511e2916e6aec809b00fe139221bc437186501a603495392ef9070617c81c08b5f0564777459b9f2645348b9910b28523f8229bcb790272303226dcc33167a0d6457744d3993a2dc459b81af181d128e8ea80cd0945130e81981511e2512d662f808d14c5116622c8ec702a23fda1d8caf9149a0ec45c144b39e5205448224493892612cc14a82991d0912ce5818e8a89270544247c48f052a0a647a0448f9e8e0a5c801447395462d2c5c3445982b2052c75a4445861a096450e4437b0ee2fba213c10f07da0d3a20dc7c91865103609992e487ff2de4c118b3c87f72cc41ac8ae087ef103469840eb80be30d2058c0eb0e8610ac05843a193c2) (q (ReplayFast.packedGroup 6 0x4e4bf444d9a826300c6088c2f011e2f8211ec23d16f912b68648c38847b300c61a87bb0f6e1bcc35f978b28264ec4005823d0b821e446178be115322d045e686250476078436a84770fea4a8c94e40a1800201dc05084ad16de4ec4a09978b17fe0eec3698bf717fa2f4c5458b35027211fc1779656895b2dbc3db93b10f761afc5ff83d50776002c11e85970b8212b45e98be5177e2a2c3a992c08143000403b80a109b24ec4bc5941316ee2c845b58a790dd2078499644d996f2504c5bb876b0c4a1eec3db86f30d7e5e2c9d8878b00161b4c11e85970b822c845b58a7916da2da421681e10ea6141c23b84ef253a25b4aa588ef15b20b9c44e87e314161b6c3cf8a2b16ea0ebca2f40a18002028403b4251af1610da050c7bb2f160f5412880a117ba2cf41778961181902863dd83d52826028426c808f166e5f945f342518f6e1afc3dd83d52f164ec41dd825117ba2fbc3a985bd2fca12b453a92c1168e1704404941684a31edc37986bf0f760f54bc593b10776002c36980a1047a165c2e084ad09e627fcbf2892314de094459744f395122ccc5de823b11d6335c43d44d997da5f9459d423d9012186a050cbd12fca2cc203bc077180a01dc60180770415023e21686ff0ed6189428685df08fe0d4446a88d3115a23cc45f84d909ae13dc8f585310a6a1c6c27986732c2a367c50b8801047a028203bc077011e30f20fec79706da5574912946b05ea1454a37934f19960f444e5942f2fc1023e0fe8077186e2dfc04793828d931e2c3a985bd288627fa047cbe318622fd42de89ff125624a447996f523d60bac177866715ea48945a14077811e30d400081fd011e38645be862100ee320c3b08c2f23722f8460888d508fe22b447995848b270f6466f40778c422f842f28c2f085a01dc1d783b314265594579948b262e54fc6e3893903b622b4b2c8985124a2f3203bcc2f085a17942c98b4117e6141c327836d00ee246c528464f97e603dc5794593885a17943b383d92a7e24e449a864f23ee4a42047ccd10e7e07f4047454d98161534573408f8f86023c23ecb3d17de0f64bf2408f877630ac5ee8bef0dfa10b42f28507011e0fb403b847c811f1794216876703622a54a9f808f1386246a2a6c42d00ed07f60fe8c051806082e3e18bfe83fb00040fe8c3d16fe4e0c34b8c3717c61b4c1058c130bbe366c5fa420b8da62f8c5fa87530b7a27fc4958923114248742a68bcf255a13bc6578a470db6102c1058c288a9b2704492958b137204dc1bd8a9b11d65ecc9d18b4305d60f540fd950d15e907f600086c903fa0e1e70c8c3483fb07f45be437b8e1a07e433241fd86f653643b38be1301a524c60887610cda142c46983d507b62a6493f81fd184e5434401437b8ece1e345f98c3517c226ec28386f70b2654fc4a78937126a0ebcab283b315e615348048c270c461d5c48982e7070e19dc1bd892508ee2f322c9cbe1262e0f6c54c91d924fe542c4dc8c270cce2f34c0b8757082211dc2778592929f1794a9f8939126a228445691f7129e5d5c5e6981708ee1b54277898519f21b6c2148a99131a309a4a7d58b026e487ca128a9924a62912401c80315e51d865f0835118211b26364873f8f862de2374cb6b2f8a2dc2364ccd1077600041f487c327f62fbc5ee89b10b7a141cc4f8b3d06da51ac91290ef0a9215ac333868b184601bc0c786d9032a2f246ba941718191a1e93f8bea8a9b073c37443e98f86631a1dac7530eaa2b8a1a8c5df16890ad649187bd12521e2c28685ab2dfd0a6e1d9808e81df500c342969f21de4feca0082290d0d01de3b5950d2ce25542000c00100ee03bc6c183eb07d24b34a4887b90f7e1ac43d18597180e1e3c60c8bd7182e2a3c51d829b08fe1b5c11a972111a903be77c800106a20ad407793b10f021e143338b7306a61eec1ea8b39151e305c177944886a35e2c00042b5a826000214dcbf9305a2f5a07dc50d0ec2177c2169329271a2354479877523d501de00082b51b060fac170807719c2343c6798cc51926141c2ef975311aa234c3f488f3117e24b4a4f87b914c2342ca0e876b085a5bd494e8b130a6a0b9c17481db01f60d445ae407780020ad46c187f305c20ed43648ce319ea331ca6c8a7b192a343437c933f08fe1dac21688d511a64e346d488ad11e622fc2a684d709ee4a748f585350e360844b0a8a17100201dc14d80a08d930ad40008d8305c20fac36986c9283a1cfca6082e11b06298a364c6d30002360c17086c914c653021dacb0100010ad67908001076a0ad44a78c1d16e64ec43dd83d52826258c5398ab71a7a2ac24b1cb3912c60bbc43c8aab17f1258e4758b38929f0fc417a950d06da5e046d9831e876b00041da978b27621eec1ea8c1d12c6253c5b94963998a16f44b1494f8da6253a555cbe92dea305a53dcaff19c5298e57c8bf8949b1dbc4b640018002307a50fcaab12450006000847912fe0f1cb318a631222528c93787a717f2301c09b83d50b2e36924d5c0c52a5e5342488c14329452336b49835090a7050cac78e2880032dcc60f88cd000203bc4d58be917f228ec4298911076e51ac52649ab97f225fc00097a912231d9c5f48c0715d2214c09c83b305d61d6c5a54001983e2fe400088cda9d6306a000c97f275225fc077800117d211e4a358c1916722f0c51d97f10b76) (ReplayFast.packedGroup 6 0x142c49c8bc13026302223ecae12f5228ca14dc4d90aa20f6c3b385e52a7e514414d893523ee5d5c1ed953f12721c1462b97dd14bd08f69d48301047a2b3c11e85c32cb64fbc2128a8715122a142dd8a8b15221794c2d423d860230dc23e85c3276a04dc5ee823d17fd0c069fe830089d71f1c607436faf4e4afc956430186de0c042758d990b262ab455e8aa315862acc27794c90bbe60bc50c97a901ee29b22c9c23b179e1b54281cc1317ea04e48d944eb89d62a345428a87151214242f184ef305e285407b97a914d513ae18083db09d60ebc1db9483146228d451c8111146d13ae1ed823b09b215443b385e52a7e13ac49a86d52f0e51ca26cc4d917a50dbe9d4836f0b860c049f78b110f464ed462e86cf05ba4d0cb35850315462864b508ab28a071e4411d84e3979e2f8c5fa8c290b7613bc25ec62312090dbe9d4836e88fb0ebc8f343718f8e2f7a1b7c5c316221e9c9da8c5d075e04dc0a0836f150a2a1c5458a151512179476a436fa43e21ec426836f047a28dcb6e8bbe86df2eecb6e8a3284db235446c8503148d08ae3e38a9684471ca430d407784da01dc5be41118ece178433d407782224b3403b411184da01dc00081110456088a1a7c24710bd07ce389973703e5088eb95863b2d6a02e4270972b0b9e233c2458c630c3a088c0f9c713114607cc781422b800201dc08882c92d6a02e4467972b09c2122c2e78223b07e185a088c11104da0e1a0fed63b09c107b63378d2483831ecc22c4111800201dc1368223022207f40ca932103da0fd41a786171b8a165c23e82ef0b26549411581e121fe43940e098e8869f4c840ca86150ad21b241b780b502e205b4465929f182204e481990351f4240bc2d284e283db0d3c0f68616869f07f40c9819518c6088c30a856906e21b241b7817502e20d3c502878286df077425e422b99da34ac66f8cfa80bb138402e818083fb18740f6c597187a0706990980d18062a646be8c10822301dc0008c6304da088c3cb848d038206540c9932103da0fd40fe86171b8a17043c0952504560dbca7085150f0a0444adf81892cb202d43b0436f82da53c4ad295db09c21b04500828884574e641e89565224107f630a972f2cb605b4c1f84e083db4c840c98195091a318c0f686172a4a17040fe946b079e08ac6e8836f0f0908ae26f84e10d621b040ba816d2c260a2c9cc96d483fb318c3c081ed832a123430a856918b247f440488b303d907063cb80770002318c13682230ee24c840fe83f50cda27f409e81411b6a505c30e861f10062ad42c480af2c2631648448b0d07a20f3c0e581c906120dcc0e09773040e4e44999822b0e4a30d2336c185132e240a0fec2230c3e21740fe864e83db5cbc8fe858f0e8e07b4c4d4223887a1c2cb9b866d0d16088c781465f8e165cdc38d8f03087b10f4344865e8d1719b40ca870b2e6e3164345871b0fd6476caf7466d8c3e1cfc3fa980d187a300c3368c109007061c55a81848feb1c2cb9b871b18b218149a242238d1657bc11187888e7f123438597372b4a137c05a8443087a1d843f58f030e165694057848d09be5cdc05a84430ec21cfc3f5c68b03de57ba3b0ce511bbd1cfe62c861e8e371a2c4d7463b87ee18ec38d466183360c7a2b5c3ed01725a1c0c2856b030d07ce0f9868b0cc11c6e681986d1a09164e1778ad11576164c560447d96ae2d9c53b8b5907b611f2364d80d187a300c54c8c11179a0f6c2d48d7c88fb04e46be426d80ee4b3413642b58dbe16fc3cf426d88fa30dc23e8b7f08fa09b403b8b43180a2fd4177876f0ea616f44ff97e5056a0f5c609972b153519560cd87848ca308dc3f596da8b4f04acaa4447d84da1f0c39f847d17fd09b6136873f16fd09b61368cd1270515ae0748b1484db01dc136800086931c2cb9b922528d64fec345856b00de3c0c30280af0c3a56942e7426d84da0d2432896b5179e30dc60285bf0b4e2fd460989ff250a5c2a328c26d06920eec61b8a9b18623014369823b0df618943b585a7182616ac28681390d5e1d845e783d517ea27fc364892b05d623cc3288af48b4f30c43b58625186e06740fe8bf515ea141c17586c886930eec3e183492d6a2f245ff8bef0ea6169cb958c0c86931f0c5ff89b10e3619544fd81fc84db09b41058c0484db0b243859737077609b438d8c371536304c36985ab02721d841ea8bf5005e27fc23d8923179e487430293b32f6636d421e82e706e201bc0fa83488ec34e8c3a98bf48e370eec3e18a950a6e30340d8980f243d09b6164870b0c5a1e5c246826d2df619561dd87c317de06c45818aee8593381c164465193825544a86810903b6195432892b30852199c61484e1016a38b2374c7670ed630c2136d48b269e09b41e8467383c22d3c475463b980604e4336461b8e6a1cbc39b8b490b0515465fb8a8b17ca11fc2f1850912e513ae5e09213150913663b38bd5160e2a1a255cb51194506de3a986df0f3e24a445c892b11424d2c28384770822348c36d863b0a4212ac2758217036e154441c89088553329463c87cf16a508f61ed82a881431f045ef4077800201dc050823d09b22e845c78bb1174e002c30d93b11505186ea09978b16ee2cac0f0929d0a6b23bc468982d09ef165c30b44d9847a136464f8cef19fe0d4446c92f509ee4ec456644f78272241cbc58b6089e7)))) (q (q (ReplayFast.packedGroup 6 0x1cdc45c88fd121a51ac91285490cce148424c87268a0751ac30a856a89e725e4abc44e3859e2a2a24dc49b152d11f62e1972f0f461ac430e816d2b490ffe11e84d901ee2b9a131d22f1811097605c861503e645049f584e0847b09749fe97a917ce170cb9781372e562fd411e8a89243e2ef451a887b109a5b7212ecb110b862f9a11ec3b71469063e60787c71825023e03b8001011e063c9d894132f162ddc11e825d171a2e7c53f8b27085a177c3b5850d03c24a7447788f511a2230cc1685310b2e422a12ed81116e108f6a098b772f164ec4c08800b038e2dc411e85a516d62dbc3b5842d0bbe60b49c688d50a9e23cc5408015165108f65c98b89172e14d4c05418f811e2de40478077000208f412e8b91176e2e8c5cc8507031e2ea42ef85a5265203dc46a8add11424ff4bd48b870cf628ba0c7cba3031e2e6212ec08f000201dc11e87c716f508f69fe823d17222e1c5d18b9909de16ec1318ba90bbe4cfc46a88a1115a32bc36d8985081609745d7426397324ff45c385bb0b86596c9da93ef0f4610940a08baf0dda026c208985f145d08f69fe8b6b16de2da45b685e509de16ec11e8b710fee235445088ad195e1b6c4c2840b16ea097621694ff27c508f65b693fd16d2170cb2d93ef084a616c5ba41b18dae0b3c11a8262811f01dc00081b127625e2c047823d17de0974b9c88d925ea04e43dd87b707aa1ac43d283af060650e411d8a7484bb6044606423d97ba023ebc5941327626044005825d038e08f404783ff02725ce423f88d910fa4bd423e87cf120e2a5a23ed73911aa23cc59f80f708fa5ea4513980b144911f659d980b15a90ffe59b826d8f9e303a047cbe702722ccc5f6826d2fd2023c557426d811e32ca11ec1c72f16504c9d89811047a2cc43e78bde847b2a946378c77169a13cc63941c787ca187a0d8c077000206c40e3850327fa30dc6cc97a9047a1be41ff8c1302725ce423f826c87ff63446618cb714b6314414dc50d1d5d08f66478c79188a29642d287188363071c281829b07fe06c45f28bd30e065ea49fe8bf70272169423f8a37180214cc5df41b18362140c0e3829b07fe1e4c3b38bdd0e06179423e85072f524ff427185a52e7211fc28588d307b222fc11e85a5027230cc52085338e9a0edc30d8bac847b2f2c5978bb9047a4cba271d3fd2f5217943c98791181e2f042698a3908ee08f411b86e3181610b4b9088c1177111f638197a927fa0e3e5f38bbd146a16a41db8237175a1cdc1c743ff97ba2fbc5ff87032f524ff43b385e50a0e303409c85a52e72369446a88d307aa0f6445f8bc90602288c1db823723465f72180d46b2aa21524299429b838e140c0d8829b2f5219bc9fe87c709c6607c5e5863b181d0a6e3c993fd2f520c04c0f829a86030a6c18083ff076e11f45fb8719177d11f611b83b708fa153438c92ad166e226c90e96408a9b2f0459782ef071d11f628385e5076e1bdc18483ed28d6489411e85490cce15347738719178d0ffe37b8a39146e04e46d2808f07b228fc11e8a2286032f54519863b17750a6e37b8bd117ca2f9cc0d8a3502720c020e3c47d038e2fd46028c3b031f141c0c741c78a06170c23e81b10f260a6c5f78c3313622f741ff8bff0b1e08f4283854f2cbe30ac77381c712150a6e23e85030cde0a6c2e18c5d09c64ea462e83710bca1f1c9da8bcb02823b5233dc5bb2559138e3e38a4288fb140c2e18c5d2cb606c49fe93ef0f464ed421286cf2cd611f42718a691a3a333cc5b8c6489c7596c2128bf50cf61be43c88a47046e138a33dcc4514b262dc64d447da76a05043d383af2cb610943d18c5d08fa19ec6738c53196262dc52e467b8d6e1634282965b084a31745f786871932295c6218c6d097b02342dd8f1688fb1e8c3678c5d0dee11f45f28bd30f222efc51b8bfb09de16ec11b84bc88fb1e8c35b858d0a0a4ed40a087a7075e596c2128c5d0cf611f4343c5e50d1616ec5e28a31132a188c3ab82370b1e35ac3438b2e8d1739dc8de8827046e3b545e289950b1e1a1c3ab8d6b165d11f6184847c8d0f0fb4b94447d88fa2eecc5b8bd88cf72f442f28791133628d45de8beb0b1e08dc311914311fe2fb4214837a8cdb0ecc175875b1691140ec6385032df5063e2a785c327524fbc5878bcf031e30a2281c1b109b2140c336829b0a061bdc33784eb02725ce423f85a510fa36941ec87c714862cfc0478e81185919be3e38bf08cdb06c426c850306e118ee1db87188a074ff458885970a06164e5f2855181ee2b92281c5030b261f742a88ae314362b9c2e0c71915bd164e281879b04a6520c1d7859315c62b9c46b808f07b2609c7408ad28b27520c1d7855181ee0bac3b38be7027251445a5808f07b21d645f686871665140e3e48bd115c22f543558bd289b3170c588435197a22b845198bbb245e2f62180c87d06a10a6e3e38c00847b4764b27840526e506c6180823d05362a6c54493fd151a2a1c3818aa10362044455c429b847a0a6c9fe8bf504762f8c3838d99179e304c09c97050a060bac371943f15e90a6e9fe829a86071694181429b847a0c0414d859727de13642a885a50b76315a2a8c5510b522ef22a8c3db189232a465d921b2a7d13665e885a50b7630fa14dc301047a0a6c1d783b3076e48b423e8bef09b22b94bd48a3689b30f6c3b385072a7e) (q (ReplayFast.packedGroup 6 0x60b446983d307522bcc1c393cd05ce35441da8bcd186a284c77b9711184d0ed6579982d11aa22b446987670a1a1e3c1da43ff885a2392007c7670a1a15e46418305001e1e3c3cc8be108fe1c0cc1688d511a62bcc1c388ad11e630d44dd83b5179a0efc386951d24ba07e46cb43bf985e4dacac243b5986a2614214936b23b226345a08d71184d072e050801303960ed461e430187c60c021dac3b50af2524a1dac5791906300c286876717c260b428588d3117e0f543b380ef06020e1a178d41d2d8e0f5409b8da4856b16945f941cb8142193a077ca9907ba2d02050c013031e028407781cb180a2f8c2ef966305ee59b409b83e7283a0ebc52385a317e9072e0c782f72cda04dcb3183af07ce50740e58bd30bc628dc2d18be48397063c17b966d0b5604dc48a87e9125a1f0c1f3941d036d03be00983e905e10286009818f0396028415a8c0515362f8cbe287e9125a177c0778a46856b063c5f1941d078a6224b6383e30276301454d97c511aa23cc9a5819d0af230a45a180151862507c9058519035a555c20297ed0c7102862d580a117a6178c15a8a8b146e0ed4077c47f0b561e3c37098a101de1cac46a9328876b178c23f878f1256248c3de857d0e6a0ed451b42b5848650741e296c70ae20f5409b96330fd224ec32c97fc814316ac3c7850d0ece17843e087c3014211fcbe2850b11aa234c3f483d5117e24b4a0e83bf152e0ad452143bf87aa1d9c1808a9507ba0ad451140a18bc214342d58a8701420efc51983ff293e2f421ffc7050ece24a449188bf12621ed41ea83dd06022cc21dfd41d2d8e0f5409b848a8397004c0e582f1980a2bd42d58be32f8a1fa449693f50da62c720e5c013031e082c2d5878f0af214343b384992f8a142c3f483d50f8633444968aef152a26c4c4583bf27ea0bc41ee8bc914821b3c36c82e7167a090c61183ad284238fc08281cb0c8204ec64b806f080e14640499462876b1b8495542f1925a1d549fa869d0e750ad637080efb1421ca49554013831e00040098c110c9e30f40a1885307aa5d74b638c0317c22fcc5e68a452a7e24e4450867b1869004e0c78001002603bc609975d17c6050cb638bcf17ea291ca4f892b114219ec61b40ef8026063c00080ef0f863032077c2f702865d74429979d2d8e0f543e180ef09321c0c15a953f17fd0ad649a87e3056a605c3a9949f0f3e1b7c51842b5926a1f8c49c8a35177a2a2437082350b7e623c66b41b797de527c52040ef875e0f0c4a38e1a8027063c00080131826050cbae885307ce0f8c1ff8c0517c61e2c0778a6d15f62c244c1898115ae16fc36f87630ea6141c696876f036e1e7a077c7550f162f3c5fa8b43193a622c283876f05d224a46a89447185203bc61841b79256248c58f82f107a623cc12981b7162e03bc00a8b1a8027063c00083ff0f8630343e187c12eba214c1ea83e707c612645ff83b52a7e24dc49a87e300260ad456f40138ece1e2cc458a8517962cbc6e782e9178e03bc00944998f862f72245cbd31afa2a1a1ffc3af078225bc573826d828634b20bfd5e72db9018e04d809d2bb2007cab7806302fd063e04792cd00ef063c5bf818f16de01dc047818f04da0ffc05c96b514562da45b6972b16e2178423d87f711aa234c45088bf119e13846b7848b0852587c5ba8bb927c62dec342963a87ff000403b808f031e09b49fe8b6d145629e411a870516d21b8c3c68b7905ba0b3c1ff8b710bc211ec3fb8e0b252d0ffe2e1972f2cd60ffa23ecd55252d0ffe16e8b6d145629e45bc8b69059e4724b7e426daf522db407b8ad8831f023c966818e84bb2cdc1368be6831f09740c78c04871f08dcb6d88470f7a4874908418f84ba000403b808f031e36641ff838f1b32063cbd48af508fa4ff45e7447d85d6143409c970b2e0a19b411d876f0dd22a6c1648b4287ff09745fa438fa7fa30dc5238bcf0dae08dc09c8b230b5211ec04684a884bb0e3c0008077011e063c12e847d27fa0ffa23ec25d031e169409c891511aa234c9fe884d117211f46c887c708160d145208bc90dca529c324447d831e09743b385090272169448a866d27fa11f42f087e912761a9c46c92f509322a545208bc90e2608dc371808d1fb611ec2dc8d550f6246d224cc767031e178409c85a5122a1fa449d86a711a622fc9fe86f71b4a0f541ec8499075e0edc3d38a151486140c51144998b4a142424c830114861c645e544998b4a288c38c8b2e88fb16943ee8a1b0b822bba12ec25d2f52154212ec6ed031e169428481390ece178448a87e90cda24ec35397a914d6288457787c72d6a2bc45778adf0f461bdc088825d07b215ac569438f871e10963e38bee87ff04e45ff8bbf146e1bdc2d483b188f62eb41db8222871f000403b808f031e0ec45f293fd17de15e437b838e87630ec43378c3287632f9437687a5075e1e8c2cb818f0ece1784a28921307b22ccc5448a2104ba15aa11ec5a50c75063e0c7823d181a170cb97965b27524fbc3d18141084a1bb404d8bc9068a12f4520423d97de063e23e818f047a0ffc23e8bf70a0e304cbd493fd0f26607c5e08a39076e08dc24c80b907625fc459b946b05ea0b242b48f9b09c10ec6046887b243a2134b6d91f50e4a09541d88c08893328e411b83b70daa1bdc3c8973f151a5b6c4b58a671096211c4288b370e5a) (ReplayFast.packedGroup 6 0x7c1a4851928ee635c3a44387848611621a4cbff181a2f74a1d8ec2836b2f8c57a8c05148e0d249f78c29036a304c2ef93fd179e61145fa43498b8e170c5e78c132992177c7578c3686233bfc0b29178860b40940aa91788487090c2f185e117a50bc6c0d85810b0a16a42868bbe85470a8c0ae970285473fac0aa9082853b0a7484181591df90a760ae87a8849310945f84243affe2f52082c1ad031e08ac08242338f8e3912115d26f29464df40bd95da820b00040d68105031d07060e0890280bb16e4385805c83e71e14adf878083af3bcc0ac907a820b0414a4881f3045655bc04d8e3f07c6075ca40850518ea090c95282c904662a6c50a8a9515162a1436b808d0bc20bc2119c78f05462164149847b04662ffc6158a410bc20922149cadf01ee2ef2119d0d10f1e11ec18286d5147e28dc31285e10b3223543f488e1127608cc3da966f05260a742d78f6d02da41da164cc13181a28e45e0973f011a3bbc3d98ee484570414a4881f303ae0ed416e805d04560b2454d8a15152a2a2c54286d7011a178428682f18b52295477742c98f1e0b741518859059211ec0888bff185629042f0850d0493189411a86e304910b263b28b2f14622efc5e3826d221a078411a85e124cd04461828a23146e0f740888a34845708ac546405da95e5764b35805d0c3d0a8e3c78c3115ea2f3c5238c370c4a0ef4130422b95ce304c6068a39166e302c5e083bd07ba4b3a0f9c6eb0b8e35ccb70929f31690416082870b03ae1e64a4882a30b7207cc16482fd05e22a6c1158a9485e31e3c16e82f10e0a0c445ff8a4117921784286823508f60234371847d0b310c463e38a43060a2f2a17ec1b7182507ce1da81f3152a264c54b41f385ba0de464e85b905fa07cc26d8bff14822f242f0808d1dfd07ce64e81f31326290a17ecc0d1326303a178c78f15ea2f3c5238c3726860ef417842a38e161bac2e3937124b25764a9641f386f20c141678b2f15be2efc5e583590bc244720ebc5c302865cba082c70b0f324ff4a488a4f087a07cc2dc82dd2e6e27540eb83e305fa041438d865f2d9e01ba0ebc1d7153628545358a9515162a345378a910f1a1da436b831083af0b740eb878f054630dc5778a411792157461142a38df60a8c1a48a23060a2cba1a4c5eb0f1e1da4180830515be2efc5e2831185d20ef428686230eb20c42182c2cf0f1e02346a08eef04c217841de8ae486031da43c78a1b146e28c451e82e90bc21434311875927ca1662151c78f15ea2f3c52383e11851075e16e8ae71826303451c8b371782302417485252f4e1e343b4973f011a188c3ac8ecb1096244c28281d684db2f3c1ee8b2e835b03bc007817f85c2063a077c001001e063c180817f035a03ba124d2970b3106b60d6838684870b74182899f03ee0922077c18f001e0c040bf8243076a0b749cc834901de063c0078001060205fc12183b506920a8c1ea87652732300c4dd8c35168230bc54c8a4503c208d493385e118225d741368bcd075e2122151c243076a4e6416e82a301df214c60180ef1822178489d42a384860ed454c83b527320b7438283d50c5a507c3859737180630d452287670dae08d41d18c110bc21ed4705893910ae3e1c15196df17990e8e5228c3507aa0bdc3cc8143091a5d7428a826d07462f342dc83af26f61b3442487610de2076c8e3434982fe30f2178c08d1a820986046847b1a11090ea0e98892d8e090c1ea83e70286304461e88590eca300c13085e130c9098661a8b41184e30bcaac8a9882ff0c04000800f031e05fc13081ad19a10986000818f001e0c040bf81ad270509266f388ce835b0f8c17b8799020a5434912946b06920894238864a82ff05fc66881ac836f13ac60641ad993a05fe180817f001e063c1df800f031e06b40db820b8f862a520dbc70504921f0c1058b3d0ece17841ee87b5126a1f8c0db42498e0a0e0c12487c304162cf46068bef059a1d9c1d442498f8629020d6d6c70486050c42c87c3041630342d582f082ff0c04007818f077e063c00083e926860bdc61b8a9b148e0f0c0bf8c130b5609240d6884d125660aa0d6c2352cf60984b6e808b035a2f3c3738db52d3e5e0c321929f083a1a3c95d4249846a1bec36989c11852188c6e4892b109a23cc7c3826104922f3c0d6870b087a1814330417f87865d745fa8bcf02fe527a1f4c18f078a62241218b43186e2a6c6148c310ea24a240d6920a876b0f9c05c92a5076a267a121d41d07ce18b412143bf87ce02e4952899f283a0ed63498221307a200a124cb431862556461442438e165cdca0e96c7259204ec09f817b04861994b2c824884870f1412195572bb64c2a180c3010c9d0ea61ee8a1f293d0cb65738b3706b2303a180c3e92df507ce385973703e50926221802a83f303dc5fa41f3860a0f9c05c899f03e607e41248184856b1dbc6b84249827e3b442218e9083974b540c740a1846a22a2007c18f25aa003a009cc0d0f9a303a007c0a1187a072c0c780130142003c60182f72cda04dc1f3941d0af2320c3c7850d0ece2f8423f87030b0a235446987e9269622b447988bf127654fc1c38301148a30d41df86d716821c34a0686850cce309c3118bf30eae18dc489832d0a3a4b62007c0a11806028400982b50ece004c28680a10af2320c0c781cb07ce09243c7800f17c2))) (q (ReplayFast.packedGroup 6 0x1decbaf45af82b23a92285c1531fd111f623e850a8b5748cc377824520f224bc26042a985522e42239c47314fa47b427c8bb307ae2b3a2d1cb6b17be608c598424981ee09222ccc0db05665ae22c9c59312650c2e1bc84db15de0c2c1c944ff990a0a221b7c46109fe4c241b744fb89f644a22c9c15b0e4516161fa82dd21123ae489e93428b032b8457a85e315cd15f61f697ba8ae32ce460f8c0730ae2f5a2b6c5670aca01ba2b5c685240d03c631680f08abb2d6c75b45538d12380a2a8d54d2b4d153e0d987728a9b043ca6188768a6b0d5c2738105025e043c95b4533a05205447834525821e0fb4bc7450da7a63e0c8f9450ba6aa4232281c15b26b5122e8ae8fcf224e122c7ba44fba2be3f447bb89e121f5135e7cf8f4513c24002185c15b06165b2225ecf731f9a278487b44a9a04e0544782429b8536291a24cd27d123a01a2245c9e121f111f60ad81531fe10d661ac8b3880c73de40318fd2888745840ae907a883b2b2c56243ff86f20a8c1fdc0f703810fa684281591dfd0f8e5bd835916410f064a2897687470fec5ef4393a03a052c83d438783022cb4493436f88c2156a1abc06730510bae8b0815520390ad603291fe852704a4aa441f99dc6054480541b5a2c660cc8af4105aa4e04bc77640a180a613ea030c76b1981003e2c98061036a17640fc80a1001e2b9c23f83ff11aa234c456931d020a4ec4535870715de13d400584d70f0a10a4216835315da1c243dc97810cca0f541f58ad303b62b643b782ef06610416c128af0801f02840fc81b500c2003c571854b27522b7c577800b314d02860fc8061036a1764007810506de0f049d88293273a0ebc15a83eb29221ee41c3878f08fe03dc5448bef146a2fb436b80a0856b4ec41c383ff11b24bd407b8a8907462db2149c5d90bde0ad41f594910f7e1ee44a286f30526143423f83ff240a0e4a15ad3b10bb217bc4a283e30f1e14341ff88d511a6236447992f506ae15243c0866723d60bac38487b90d0a5e041ea912516420ad45ba435786ae504c175cb77178e2a4c1d982eb121d0f8e5b88c0d17822a343c883b30df2002c23b823b0f02450c60586850f7230241ea86a110f624821e0c061247e03dc3e98bee87272f1c51f84ed305d0dbe0fc8061036a003c082836f07ca22d400598c486df17642f7856d0aa64ea44a291cc85e31f5457a41f983f22bd43ea806085272f0451c9187181507e6030839303f106d60828ae101ee2f42030c1cb06de0f042ef850d001e01840009203031e27540829491036a003c91687a70f4a165c35c857105e20a4c75798c68783003c030922d0002480c0c789d5292204ea1b7c00f00c248b40009203031e0414a488350801f0dbc5798105001e0dbc3e88aee86df0dbc6018105001e1f445ff43a3847648a21b7c105001e10741b783c107464e945be978b2762504c5a08a990ce630ba1d1c5d907d6360c3dc83a318224dac617876b07c50f0620e836f020a003c2db87d107d20f3c2db87d107d217641e0875517de5e2c3dd8e390a0e2cf41ea8b79149a1dbc174869e87d30fac6c187b90bb21efc6068c2b0de61dac1f4441d820a2f84082800f0fa22f721f1c6ff07c50ffe2cf982c87d310b41f1c47f305a4e3446a860d2ac10dbe082836f001d0416966810484bf097c51a43e1876e08dc04686e3103d0f0e5de808d14690efea5c87dd15b10ed6b9f8c0c875316c42da8c50834f1bec0d343a38b6e167c608439da74a2b641dd8af2820b5bec08287d507271f2cc62436f8bde25fa1a4c68d27d1018e89589e121f901860d68061020a063c00089d52922018c0da43018f8e2f2a178c78d15be2efc5e28b2f0ece1434926982c85270c04511406393aa090c031813727de4ff41a898c702760bc446a88a1052616a41b7413b82762f02164ca430f8e2902131c47f0f1a097c4a588d5109a098c61197bf1529098e0d8849a84bf612c5f78ae3151223a45f541f386e22f72031d3ef0f1a27549fe87a306a21ae4b378063177a2b7c5df8bc1178a2cbc4a585090ece4932031c243027616a479894af117a018c1ea83e71ad236041a44061820a06b40c78061000107065718bf106b22cca09dca3915ce098c5f340618f42171c2cb89d5292206d41218061318e04ec09b839305e2235445087c717be290c9568bca8277090cc63813b295e12cc3e392b906e104ee09d809b013a5264011802128ee5a94430413b8b2e04ec1f381c08277090c16487c706e219bc5219681179501862e389d5292206d40f9813702760e5c1ce966b13aa0ebc2e398c70f4206d4030859704861e341c9981b05e22354469934b114222b445f825f177628c45de8adf177e1b5c284876707fe2f1c4af870d281a4e3c5e2425f87464ab45e9825f06a10e8e5198a3706de26144af842d147d0e4e573838781ee2f9a088cbd509de2f02030d8c70f42171c2cb89d5036a090c1d782c905e22354450884d022238fca408953080200a4b39835106de2a145188adf00c22f121b7d2ad105632ba088c5c702210b265ea8a3915ce2f041b78a8c8537288c1ee8a14822306d437b82dd04860b241498111142a2a2c14d8a8683e7090c1c381930c2a52bc2598393293607ca1c9c24305ba26b439298c6870f090c1c383e700c611621c3c7990b2e0b741c38063013602741ea83930046) (q (ReplayFast.packedGroup 6 0x1e1428793a9028604f437686e501620a04b3583bf1d9e1a221f1c359031a003c299844307c6504c3db87bb25aa1aec0bc87a30f2614cc14784a929b615142e4970f09310f8e9418c9c86b3063400783e3001e122c34e800f06b20d5c0f494130f7605cc253d77526fd110e2d6818c86b30634007835907c74b348fd83e286b3063400784430fae2bdc49384590f420e1c1ac4443801e129c22180b10c8a0f3496a81e88c8b110c0c69491001e129c05884a9800610da221c443001e129c083818d0952197c17585ad8f4a14ce35884fb8f6e07a2254d22d0dda0e1cb13841d03d2504c48544a7831a003c24584a7079a197c96a83e2894f003c0c686ed070e22d477c448b831a1b3c00743938ce60e4a221c18d001e110c57b892708b21a741acc6e9158e0d62221c1810772584cabf83e385d607a203fc1952f16043c3c985450a9a15049fe83ed0e8e1d0c04b94af262601fca4181f50e2a0a0a1d9c9d5079a479a1d2d3fd295d0e5e9e3966a872b0e5c1e6438ba2e20e8c0e085df07660f8a1c3c69d0f490d6619683590baa0e8a175c78501624a320f4c41b12010636007818d03d200f417583870ac24cac3c4822f08d63c0c9c44387871a0bac00781e9020e00f40c6838701ba0e2c2b095230dcd0e2e0f4838b070f0bac0079389001e06340f4810b05d60f3c1ce810f105e4ec4a0987b7259a1eec16e950f25ae1afc0bc817d23d20e4c49381670746173c30f847d096e56a4322890b1ef50bae37f818d001e07a40839275072907a600782eb079e4b5422181e885d70e1c0c6800f05d64b541d284438d3e20ba1d2d515289a0f9c1d2974285d706341c3800f073a07a434f882f2762504c3db92cd0f765e2ca8786bf02de05d49bf91e90ff60bac1d181c1065a16948cd9193099e3de20f4c18d070e07a4a8a4387801e122c34f8443001e122c34f838d001e122c34f818d073a20bc9d8950f259a1a7ca0992d70f6e1aec3ca8387094e3b2436d871f0dbe30ca253d8632c960a3cb87448b801e0e541e7869d07190e56378818d05960e744bf93b128265e2c7678394861705948b3418d801e063434f844306150d7664e832d074626740e0430b86160d741c5c17307150d761c6830b073a0d7424584a90b5a1812245c30b0952003c0c6830b06ba0e740ca927105d620bc9d894130f6e4b34bc58b2d065a07042d280631b66129a1aec39d0616003c0c68523091612a40fcc96903f2047c1ae448b891612a60b7838a891718542a28041032a19842e784b70952122c25dd78b105d122e24581750715122e0ca86150a8a0104330848a8953444c80e915f22ba456c392851d1729122e30a81c10b9e12ec25b91990916124e966882e891715141de93b128264e5473f84fb09161de462d8c32874b04fc1d2861a86bb08642f786150a6612a43bc846101a226d41ae430b801e06349c4830b08870e341e742a3801e49c4151886e8617003c0c6938906160e3696a882e8617003c0c69389031a18742cb830b07171eec417430b861604dc1ea8a09105e4ec4bc58437095a45c43e686d30eaa4e8c54b430b873a003c1c98a09105e4ec4966978b0f762b1c2ef83a306160cb41ea823b0272402c6c9838d0e3a367c43d418d801e03ac34e86f107160d5c27380a1001e03ac1ce897f2762504c3dd978b040a4ee40b9816f02ea575c0c6849305d50e2e37f86f10e32110c0bc838a88870e2c075800f0f0a0e7438c817b12fe4ec4a0992cd2f161c8c9ac84430fe65c6410380628e4725fc3ca85650b96143c79985468e33003c0c681670dff0f3c378d2d512fd1ba61ac8c9d0bae177419691fb074503ae6f880eb18310ece1d9830384760c0a373c56d265637443c443e987d21ecc83e46e1a796113a36fc77703ad1b6e782815921191b660c681668d9f4e743d287a70b921adc8f4414f923e053a364c7cd0f8e0fda227d457089d1aae58686130bf6427a328c3b70ca11a7e2b087848d3b02c43c244d7a5e618343098d4a819318cc06496d4894f129c103449383f2135c0a88e9d1d12278476c40c989260322345c4d529a11a265e18ae91476353c60a468782c6054c75541a5834a5daa0b2c1651de903260648aa7157e178c56440df8432037a31cc39d079e5c3c289863882bf3b940af906a8bcb1794811435998360d64574467b86f228741de81d68cdb1d743b48b3e83af075c0ad866c8ce7056cb64466da3c641ea286c2b50a19199657b83bd08b1095e8ce90db2316095c82344bda2b212f48904661a3d20bb44ab465faafe605232cc1591e5511ce0ac8f18868756b415f848b227a11ca0d4c50f02f2151c0a1813d06861e5c939830707ea06a4c0497eb0895193e1e0848a8c97417485494ef210d0a0e13882830d9919067228c328c7741a43c346399c6e38d49574637805637fcc27461b8a8a010470446059e12054481544bf897e378c9d045eba39614748db41f5808210fc0fa8f028bcb3e947a7901713c2401a2efca6f2fea2a5a2dfcf31077a164eb4b815502ca3aaa2c0d56b2cfa1082151c2a3077b177c1964377821e041c1bb430f82aa3fba131c03525bd06de64e81f3061e164c16481b715de0ef4131430f993a07cc2c085e3076a0c3a13fc5bf04fd177e1d185e31939170619685a5038116fe26584cf1f1916de7d79077210a41944f08f5a8b63) (ReplayFast.packedGroup 6 0x5e2c34f957b241a010421d961f088e11043a3806f237e59fc98982211216631c0d18aeb01ee19bc5fa4135821e1bb49e38183030200ec05780b52c2618dc17f93131b86069203fc55f0a8901760c686ed00b60a04007807f00ba0634007805b0502187c2af81350a1e170c94581410856596c2c78e53317a4c4a09ac05d001e016c087824d12f209ec0bd83ed07aa063414093fd0c3e157c69f81352f161a7c09b80f50dda1e4ca41828f2efa3394b8786c1002e04ec088c111318d04eead5864904e6103a088c49b02221f1c3a78b7f179e304cb6b8bf482232dec5e58c0f17e21d2cb6b405d801e0634140805b0dda1a7c02e807f9b5601fa063c267318d01fe0ca86ed021e1534906807f0a8a0fb43a393131b8607d40d2973326fd0176129810f0bde148c0c181811f46149457b81350c3e157c97980c718661ddc22793cb00b9031e392871f0dc2259a02ec967018e086425182d51d32216c40b891e80b70174088816f031a003c140869f00b64b34689813702da4ff409d94912fa632740e0816506221ecc18541658c2a576c270843b2c3e111c220967f02ca242c8df87b322d104460c6828100b6003c02e81b7074a1a7c96681110382164a088c00f031a0a0434f805b259a3274689805d036e0e940e281110c2a0704343826312d21ecc3d0824902e60f9c18b85451dc210ecb0f84472b32242c8df8233068a45ba088c437079a0efc09d8993022225a20e2c5c70dd65b820dbc00f031a0a0434f805b1a264b34a48843713264ff409d8d7709a504466bb832c80bb016c140818d278e071402e81b70222003c34f92cd193a07041f481d707ce27420e0c1c109b6264c07b8af0838b0444a48818c836f0444007818d0502016c9e3869f292259d402e82dd15ee259c979872509b50446007818d0502016c9e3869f1a264b3409d8137022104ee21b8993193a45c426982eb167e2fc45bd8bcb0eb60ba428483d92ded04461ac800f00b64b34399810b2b520a040c693c709c2584c007805b259a0634140869f086e264c9e38d1315ee116464e81c1065a1ecc3d6850922e22cfc5bd8bcb0eb60ba4b7c405b831a0a0402d89d509b1016e007818d05021a7c02d813b02de1eec9fe82a30221059677f917722da14741e14111801e0634140805b027606dc9fe816f0f761a7c21b89930222165c2e081650c2e292418887b3094231a20dbc05b0276063414093fd2fa504ee140805b001e063434f81b725aa52441d285bf0c2a171c64e81f303a25d0cb3687a1038a1604b39813b04da0b2413181c109b614244c98eaf1795074664e81f30b7e165c17e81d10bc6098a136c3510bc604ea131ceff02a240920e8c2eb077a0d7464e85df05360f741368b3f011a1de479741b7801e0a0402d869f03a206dc9d894130f7605cc0ba82630c2a164c79883a30b8218d2131c00f05021a7c9bf85452a1e11ac133843684933bd40a8901e836f06dc2df41d180b6063414081d1278a016c00781d10f7605cc3db86b128264ec40c682810d3e4dfc2a2950f27fa1e942359685295e09f48b8890b086e345c39283fb223d0746007828100b61a7c0e88615193a168c8b884d30bc603dc0e0830483a3003c140869f0c2e06de2cb8111886e264c64e85a322e2134c1758b3f17e22dec3ad85e3267e0ba428483d902725bc202dc18d00b61edc35887a3031a0a042e3800f00b61eec0c682810d3e4ec4a0992d507aa06dc0e887b70d6205e44bc861f0abe112c3d283952dde46fcb3f817b1d065c641038fa30bde10dc8b88da7225e19c41398d170c9604442d781910716435c13141d195ee0e2c19641b7801e016c96a87bb28260a040db817912f25c6403d970f0c36144cc5741b7801e016c14092d528261a7c1dc81b707fe45c20dbc281031a171c007869f0f26187c2af8539036e526493995f5237e51dc21b41b7a45a11f4348841d0e3e30cc3bb839280b7003c0c682810d3e016c1ac855f0ac6092433d829d0b8e06dc16b83c903a10b5e21b8979079a5bbc24a9361237e44bc16c82d719ed09260c6805b0502003c34f824929220e5a14ec29d077a1d7a0dbc67b13a206dc151d49103a30bf464e98c70cde0dc44c985090bc62f2c7578a42836f3274269843507160fa202dc00f031a0a0434f83590abe0a8c33285c70116584c0c08185021614e4ad4805b29220f9c04d809d2d66008c0108065083e07fc0e883070d621b943d084c7036d0c1e04d8021013a01940e896b3001e0634140869f0f261924430866328ee1c5403e83450129016e0078281031a1a7c15185c72c26060408581850f26153c21b837b060e1bb402d437b937e32b2183c7930b3251dc3c992730e92107c183837b237d092664e824922e10d6630f828085d719b464e4281831a1e4c0078281021e09341ac93e10f060bacb0783870d3a397c28793a925161bb4372813d028236546209245077e38c431b817b268e193a1acc2812f1607a2140c18d001e0d64140844302da0f8caed83868887003c14092cd031a0f8c17583870f0a143c9d4957d0d621bb4058884f2e5616121f1c28106874b340f4428186b206343c9800f0886139c1ab80a102d605bc0b687bb07c61e0c17583871bd61e1434e888b0a1e4ea40a1813d05da5c6c37686e524020a041df83430889110e1ac818d0f26003c1f182eb070e))))) (q (q (q (ReplayFast.packedGroup 6 0x182a0f1c25f000e0004316862f034a60fc03481b70e8a18c43c1922506e656841278c2b291e239c0f18320849f093c326425f834a001c000862d0c5e60fc3418cad000e01a40db862d0c621e0c91288e72b4251dc615824f8c264a4a126cb0b1b8106de0d280070e8a18ac316806919965f820d2c785034a06dc03395c10f0106de0039526834b001c04a86c30e860934127858d034a097c5ce81b70a8203d43f98e791b7a361428e85f90a5232aa127c24f000e025420586c30c561acc4d384c10b920e844fd424f849a001c3a18b9d134e1504000424d800e1d0c3a28d392ec209342e589a701ea57643c08c6104865e1468d8bd681f3147407c424d800e4ba46d685428487356c0a58d5c800f093c04a840b0d861d0c359862d0c5e090c2c684c5034a098c2b0983f0f46313c126816d1aa639e47328e5b02d635b4065800684c7185c121c24f0d7609bc2b086150f6e21740ce89f904c6170c121426384de1aec3db856104c509be3a185ef0d66187c3c08785046204bc1378027032a4df46e8853f031d09be04a840b049e1b0c35984c10f0a1e042e7826d1dba4fb4ae0426d8d761edc131c5ef01dd095e18c8288849f093c1318256800f116c0038d8484c715842f786bb0d661edc3d180ee849f095c2b085ef0d761edc13182570ac2093c35d87b70bde59ac07a80ee849f095c35d87b70ac217bc1278263a7fa03ba127c2570c2a32b43a287432ec2025431585cf2932093c032948f0689097e6a48dba84af17bc35d87430f6e1e043c282310c3e0364097824f1ba214fc077424fa7fa03d404e424d8d861d0c2ca8c4f1b4205446a94249876e0e3a0d0c26f034108ce73388628453016402b989283f3555ca0881fe83eb0f44a3682f72cda093a0f8cbdf0f9e2daa0eccb3109ea2cf20ebca4718262dfc1f08bce83a352ac77441c585ea55220afc15f227107067968151209106de04a840b289659aa0d7cc471a76058c6d841a9919a0d2a0d2d5cf1a3d068e22a8431116214020c6c6111fe504ee0d78c6a820b15640ad850a80bb18b43cb848d2951016e001800a804f003c02d805d025e009c09d8069804e063402e83e50f26003c02d9527020a639c05080d9021e093458881a301621e841e685450a821e04bd680f50a2617242d5930d00d25e0c0d481a50e4a157425941a5801e016c02e952701b2009c0c68105049a068c1e680f501625eb458885c90f421e043c9810f0a82144c05098e70a8a16ac98680690a6a0f5406a9219286e11d4bc18505075e0f940d2855d152a2de44b98c0c8353003c02d805d2a4e0364013818d020a09340d183cd01ea02c4bd68b110b921e843c08793021e150428980a131ce15142d5930d00d25e0c1f2855d1359068e0c68027001e016c02e8105049a2c44087952701aa03641ab98e707ca1e94916939d29061b3caed85c91a7e0efc0ec816f2f5a224c12b88df0782465c89387210f662c720c6c00f004e016c02e812f031a04ee2b081950275063602d805d020a0596bc5897e827703dc08795bf269903de2a28041164a2682063c16b0a81027e6fe83ac804f016c0078379049a009c04f818d0f4e009e007805d00b6628c097960909e24b941bc89db1bb6009c30a920d0e8e4b440b780c6804f003c02e80d900b604bc1c0805731460de497284f11bb608a401386612f160934b0498c7203604ec07b8af50f8e2bc209dccbf084a2fd2013c24d01b205bc03d94f121c604ec013889480bb003c0b281a300ba06a42b080b10f4d06a602e81a900b6003c1bc824d013e3af20d4c1a300ba016c0b2800f0c3a06da0d2cd0119422ecc6678303159d0176007805b02ca01742b083790346224c20685c713b6043c0d2912f318d01760b281a30f26016c00781b70352043c12681c10162249ca41805d273a0efc287813d0282583c6ca863707821b6a0e0c05b27b605920d4c00f00b605940d181b7112604cc1bc93f127a63e0c05892a9050a1e9475c8927143a3b2402e939d0d621acc39081432e360b34bb987b704ee52c40d488df1d9e37720dbd3db01621b3ca41939d2cd50696b09857e83470594007818d0ac202c436c81a31d7a25fc00792d52f164d643f986388347003c0b2818d0aca016c2b081330b961e5c287960f05da068c11682ab27a60ddc51641a3801e06340b2856101621b642e58143073a016c3bf81a31d723b243908ecf1831068e007818d02ca158405886d90b96016c0a0813312fe1edcbc586c10a19063602d84bb06f1059630f88b508f104eeb258245029104d6087824d2f5a5c6430d411187b20cca086d0730c1a41c202eca651d79016e007818d0502016c126805d079a0434088816f0a9a18543d34111801e016c126818d050201749fe810d076625e409b810f2f161a7c13d83d507da0f349168110821b003c02d824d00ba0f34087810d14220602086c00f00b6043c1408193021a109c1f681f10a9a157c95b410d801e0634140805b049a01741e683bf27fa52bc91683b30d3e148c16e81f90c0a607c12f405d80b60a040c6800f0dda043402e816f1b56153202ec281031a003c02e8d1300b609340868979278e187cb77810f04f605ec1ea857d026e5e2c34f8c631c3a13844be8110821b0a04007818d00b6017408681350dda4ff46d58281001e063402d805d021a04d40ca81930dda) (ReplayFast.packedGroup 6 0x109202ac053014206042158747004e015c01e80412b620154213837f063a005c18f924327620b8c02c8cfd2c1e006496a898f0292099c619898b0f9e27920c0c0a1076600f402095b1007613840138053007e005c00e805700b2060430a840d088a1e8c9db8c5d0d621ae404b841f08860b94161849d0b764d0c13f81f28303028401e80412b62009c00c8017003600ec0c0840d2f5218742e1814904d60d2a050c41d089e028401d803d2691113e0508019002e00ec01e960f2645112ead8882e883b10744d8440393e6100c4eb444593ca27ac3e389e8888727244e787c7139910f61f5808e881b10344dd4427807e00f41f88ada884b329c4d8441d93821f2c4d1440f931225740f089f0881b27043e089b6880710b450343ff8a56470a1fdc76d23e109fe13f8f98844b0fec385973728f211c4965822507fe6004096966100dd0ffea3c870b0806589c3bf87b707fd100e29c870b251e4dbc26f94530d6e1edc9d594e487ff137c35b81ed12fd0feea3c8471259608942b192ba83c7078c61c41bf837e305a1fcc7d31df10fb670a828087d31bbc120828883df4fe49658447087a07bc7b7810726dd02de03e80b687c750cc3d1433781620cda13dc5a904f50f86a1580b124450f76aa194d087a714a42fa857a879f008c2019368879b0a3cb8743c9846237421c8c9bd1e7d003e09c800f07221cc439c87e923221ab4352887e877b1db41de4011802214746fc43c3a472067c40641cb83960e4a1dec70103c221521dcc561001507460e8891e876700f49c043b187d6009c7258000875b48b4a418a3c874b06140c0810f07e90e4e1c980ee87471f1c5e443a1878e598a1cdc16f2d8d0d8608c883706c10e5eaa88434872b0d4433c4077804e01dc17a93128727009c923807684172a641058acf0f862a6a05dc18103060fcc05d438fab4a1384385983e8717379cc33802a870f0dd43c2438184ba2dc20e2d2c30e4207121bdc3db15190b366ff82cc86f348b418c977086ef1b543718a4086bb567c161435996d613bc5bc4351875e1e921a7c6750ef90d2e9169668866f1e1418982ec866b60c45e7433388e6429a0e2c62504764a6a003c00703890cb600393568507001c1414293800e0a4a190c0070b4d0c5e00389508167001c0594311800e5d42185c0072ab9068600381a08153001c054428d800e0a32183c0072ef90c1600397a28107001c0414303800e48c217fc007260909a6003826885fb001c64342ed800e5c6a175c0071c810ba600394e285af001cbc642d5800e5772166c007283d01f6003807c851f001c14742c9800e5752155c0072bfd0a9e00383368547001cad1429d800e547214dc0072abd0a2600386cc8503001c3a441f183e22cc204fc2f7013d09f61fc843284f704e41d84277811a3c6a137c023005212446ef426d912e1402131cc2b152a49fc611424f8bde06b211cc09d2d66019411c424d87762de2121c4e3146d08e6b09809b013a0afc010899880bb1234a7084e52bb61454360805c83fb383471283ce80bb01740fe423397ea2fcc3e18bee84531a7c34e41ed8d3e0e1a0efc5bd13fd06be087979680d30464034419d8aca2c9208dc70d069d040608b931a81eb046c080409588d6279a034c20f1e95003e2cf9276800f001c00781ae800f003c48c800f000e1b0c3a18806800f003c35d87b712320674003862d0c561a4400781ed1cf9003e0038743001e016407a80690c2a10aca8d406980d203d4050800e80d3025400789f7008200f42e38068812b003c00386bb0f6e283404a40f5801e03d40038229008200fc01e87430c5618b4215857503be27d44f689ef13e219ac11c929281eb003c3a1842b00aa016400385730c3d02564fb80070452010401e862b0c5a27cc5018a07066a341a007c00f0d761edc00381e8801f0254007823301e907b666881ec8467001cc648615000e18ac316890b2b9103d604a80070c5a18ac3488d27123a0e6a04ac0950d761edc00386b30f4a20ba04ac00f0e8a0254a4c82790b8e08cc1e940958d761edc003862d0c561a446938615012a57646308bdd01ea0e5c41740958d761edc04a40f58d0609342678242812b001c07a882e801f093c2e3861f0d661e9435d87b70bde1d0c007816b1922150403b400f81ea17bc00794af0d8a1d1473a8171075a37bc085818e801f03d4a5787430e8a1cf42a08df501ea52bc04a8263001d025600380950c5618b434882670689098e3a2825f9cce59da127c24f123a27ec2e7424f8d8a098c3a2824f173a0eac3a186c30c3e16542e7825f0d761edc0ce867902e638ec3d98e2084bf1aec3db85ef04bd098e30f86bb0f6e17bc36187430d8a093c5ce85950b9e097c0b9946c84bf02446f0810b01dd093e3a1854104d9078e1dd8b7a80d3077c03441af812a102ca2541a593be0b92058c561016101a604a862b138a277420889ee800f1acc03487a5000e1aec7534069834a001c0d780690f06635c9b34069835e1acc0d28007289a02c403480950816078c36184c10c5a18bcc1f86310efe0db4ad08d2726ce30ac06a864d18c20f020f1c1af034a001ca8941b7816215ba0d7c1b7034a001c35d87430e8a1cf431686310c5e01a40f180b1085615940d78cad063a522c0cd8b9d2b42034c54e82a683c7078c4fc81a510ba001c00086bb0f6e)) (q (ReplayFast.packedGroup 6 0x388c0f382090422083471e8df7014209a606e80db1b5e07ae0ac8d4483cf0b8471781e708c238aa0f3c3250c52189401c8de503ce188c0cf884511f6210c0ea8e23025600dc1708e2f00861fbc05e81611c7a1dd434041d585c238bc22e819f067e387c09580391bca0c9431486270c4a01344468887108622440f381eb04220834148829f1c7a37dc6b093cb08d605dc7138d930862054426481b31a89067e01c8de505c238bc19286290c4a383c10781e7107a22240cf8e2303771174026419f864a383c01c8de5041e18a431281e7107a0b84717884511f6025471e946f1066067c6e6846f0c7e07540148422833f18a4311830d037503b611780a0812b1894311877b043a119434040398682383c1708e2f064a010c3128623007238f43bd821d08ca1a0447d887306c901363138623033d00e61a38d3505020d1c69a827f012a03b46fb804d0682383c1708e2f064a010c01c84571c5603441348e23080253cc6e6830d2b6909fe0768df7009a0b8471780430c4e1894291853d1c4e00e422b84331122588471540ed821e0d1c69a8281068e34d407682ff04fe025604a8e2685ff38ac06780c5009636ba13fc2e11c5e115c01c804d0682383c0218d350c52188c1348e2305fe37343f6830d208109a61708e2f08ae00e402186270c460144447819f8a3a105a026c3411c1e0d1c69a804d042a08640768dcd1bee067c17f927b1c4609fc134922684ff0b8471780431a6a189c1518e391c4e38ac28e95ae84d309a413f840685c334d409682e1067637941a08e0f28de013410e8215043203b429c8e3d1b9a37dc2388a0524f256740cf82ff0ae60b6431e856b258d0cee1708d35041e0efc707853906760a021dfc20f04220dde70796311c790b860968325008618a431282e11bca00dc0f3883b06ee36bc1df847b1ac203043f084510ae638ac22d845508c6388c71394ed1c7911ee1bb8daf083f05dc1edc14b1b250efe19286290c4a0b846f281e7108a226431385230a7638e471384dd1c550dde19286290c4a0b846f281e7107a00dc313816b1b2603941bb87da8763088402b437d819e38aa170c34128de009a026cd35041e37941a38280808b189c3118f8f1c55010e021811d1b5d010e021816b0761010e1708d93008618a43138121022a03947178d79008a013447b87d906ef01d4025c1711ac1011608a8d7901ca0ddc0228043009618a43138623061205cc0b88e1f1ac201d43ed87df0ffe20e49b195eb03760a446f295571b9901361bb92691c7a013402586250c461a0433f877106fa08b49e4437786ee0ec608a8d7886ef0c94022804b0c5218940b5817302e2364c70f8d6100ea0ddc6f281e7100a57aa1bbc34105c3047c70742a19cce0b9211acc1927622a3c01382a116e60ec41f582e11b063074a0e809f0f722f5c60387f30da62fa451d8137182e08d46df42a1a8265e2c96687bb0f6e0f54358837704761e4460b8b3917ae0a840f0876d11d61c743f34377875e0eec3d28c1c853704e42d4837708f60efc1db8a1505364d0cafb83db0e6a1ca439787372f950a6e1df83b7148228541c18679075e0ddc14d83ac877f069c13d83bf0df61bdc37c8a9b259a2a1a1dfc1a704f62a5438287072d224d0a0d3c5a908f604e411183771482069c50a429b84761bec23d85a902721e441c186230d421abc8da887b077e1414483829b14450a1e20f823f0dde52dc1438093039200ea063d2710162143c06344a380b622d2250c16b02e6629224ec16b1ce5126e223986b2cc207ba24cc5090b4a5d6a180c301179d0e7e5f780272f520e7a24ac3e50772187a1d0c3eb24dd0e7e1cf92d517e90e7e3e58be90cde009c9fe86f717ce0f1c1d0926f0f4e528ca2782dd07aa05bc2cb81370c3e36942b082431d7101be1cf806e8917439c5bc40b384e254b2048c091016511e632b8288861f42740ae830e88eb5ea401343ed86d2072400441c78ac2071a0e6c68f039a190a112c44704490a76020829c802f005c1f643b1802e0ec21c5c01707150b3600b82cc83fb005c0fe426f802e09ba239c017115d027e00b809e889f005c32a4445802e154a221c0170ad910ae00b84be884f005c3b04425802e3c0a0abc01702ad066e00b819a883f005c4aa441d802e556a207c0172721058600b8160881b005c4d04403802e25ea1ffc0172a510ece00b8a0e8723005c907434b802e163a181c0171cb90bce00b8e5485bf005cb53427f802e32e2135c0171c2d07ce00b8e14835b005c7094181802e575a059c0171c21028600b91e0811f005c6ff406f802e37f202cc0171bd9015e00b8de880ab005c48b4053802e379a020c0171bc500f600b8dde8057005c015403b802e01ba00ec0b30be5006e18185ca8033139c1ab8698802f06049df8059007601042708019002e006c00e803d05e6274c013842727624b54bd4898712b226444a482cf007f0edc150403d80aa00f40478000807b060402a803f0bb20284005803c807f06049df805900aa014c01f805713e6009c21393b109ea5ea416f895d081e253416790e883031074047c02700b25ea401d804109c2015400d85ef011e0f1c1a5405980aa01640d6403d808200ec01e84f507fe0e42050c03b008213844eb803d0722009c02a803f277e109c2018a071316441c19781e1212e0fcc4b240598bde) (q (ReplayFast.packedGroup 6 0x200440b804b123e0704291936700ab17bc0e5405181163cc42d986352c2d012e0a8832b200e02fc01983250116205c093891f134a012a027d6170c6a4132025c04b209d013604587d7249203740328593023e00142d98073017e00cc19281511e62009c0b986351f4a179405193c3279e20046648b050cb6413a002c08b0b661f5c0a884c3000a164c02683291f4a04a4027808b1c91001604584c3064a058c30287d702a204bc0029527004e17bc18483191ffa014480b96af00aa08b43b885690f7611440e083930242148c2ad82e3118a0a443004051817e0a64109825911f1001604587d701ba0ad425c924906120c6414c8ffd0426096400282d2809b022c26185b30fae164c026804f81ba12e4924872501bd013604587d702a2164c1948fa502520c9c803811f0bde02fc0198325004e0c240269017207e088422881f905225d046c6818f1002148c2af93190fe207041ad855a809b02fc01980df04320a646c6880110da1fc41b384510cfa2814827404b9992148c92840498fae086410985932a323ff2023c5292099011653285ca808704940678d472fa20dba01cc2fb063500c68878f971fca45444f09176801b00e46d781eb007236bc006815d1c65003671580311c4600346bc84b72c3e389c023852f1c7100e60218d93007205446a24039807238bc27e8e33008605546c940438062388c01c8e2f08da00346bc80430a4638e42978e27280205b40ee4043801a35e407180350c52189c48f881510321f6c02480431a8a01cc02240438062388c01c8e2f08da38ac0068d79006a010c1ff816d0412358406292dc809300c4711800d1af238ac01c8e2f008e389cb0f849707fa247c40a87f9103620e43148623009e118c71e83b329e637dc6e681b9085e094c8918d44808f189c3128338808b05b46b04039807236bc7158e39001a35e407184610062388c31386250a5217d448f80ff00922064713961f112e125ca8b8d610ef21dd470792f11c7900e6715818b0a92187c30780cf08c200346bc80431c7214a446482da806300c401c81bb1c5d00e671580310c4e188c22d8f8f082a147c24f8e331a8a00e470784fd1b5e184c31386230062116c20a849f1a8a125c0068d79006a048c6fb986307b500e631386230062116c20a849f1a8a3e3c28f8e33007213f46d740398266189c311803108b6105424f8d45001a35e406780391c7a11c4118877f2c6215dc01d8ea91c72148c2f780db1ac2133c97f8df710321c941364039819e189c311803108b6105424f8d45001a35e401a80430c4a00e43b8880f0436085c6fb96251b9900e624b803929e20f6a01cc00d1af2036ca158df70bde086c0804031808a223c01c8daf008e38bc4438813112200346bc8035008618a4313862501c61f6448f852300ae0144026804b1ac237dc0398d4501b600c470781ad1c5611a471384cd086100c60068d791baa0c9410a820f006237346f28e8f1c3d015e01c837d1b5d01360068d79123e148c01a804300a2012c6fb804d1c3e05ec1ed404d81ae00346bc8dd5064a038c07e832f1c1e37941568dd32aae38f410b8dcc8097086410d8376808f223c408800d1af2010c071803701f100e601c80470a3a38ba023c887001a35e401a86290c4e011c06a80d91ac2351403980e30fb1011e7158131008a221c448800d1af2011c713851b1c71011e447888d001a35e401a80430c4a188c23484130412014406280d11ac237dc9e5903f035a089c71e8de51c1e011c6e6404588b638aa01cc88f102200346bc8ee9006f0c24013400d807205ac6c980371c4618a431380e502e2358401980750fb21f6c44387ff037638bc022851f1c66185400692f708d238ac04c8e26801b00dc7118627007205ac6c980e502e23584019862900ea1f6444381bb1c5e003444c86250a4614ec1688e26807338e401c85ff1b5d00e601b8e23007238bc22e80430a3a013444488c70aae148c30f8000807304b401c804b156a015a050cba50869012e6d780371c461894291853b1c72389c229827d110a200446d804b1b2602846b0817d1c3e029c3d985ec814f389c2658e2a81430304345404b806e388c229862504fa22146d7804302ee0b1c6b04037806e37dc71580d10086012c050816b02ee05e46d78d611c3e38e484782990cd2029a050ce391b2638ac0258e2f08c217d40508e2700ae05c46b084cf286226aa02bc0571b250286715804b1c5e17d423080371bee034402186272c36132c293889107ba23146b082db012b05c430f404b812a012c6c940959c5600dc6fb80390c4e03a40bc90f502ee38e4ad48e1f0a463584713829909ba5504323404b8096015e0a58dae809738ac01b8df7007218a4313862502d605cc0b88d931c3e38e46b0845f053200cc03a8e27014e56a43ff80e10fb500de01b8daf02b2052c0ae8d451b2638cc06d9310806f028470786250c4600dc717846d00ae0ec41138de51b9a05cc0b88e1f1ac20c3414f81e4806f037409480a11c1e38ac0218461025640fc01d8de5041208bc01b8e3d012a23ec02880c5009504ae313846f08ce38f4713809511ee2244b0d8e38814338ac3138625025608b413481610d3633ac71e846d1c4e02846d7816b1b26117c02540a19c5e38ac30780cf0c4e189420f8d61099a1c7c0d14039807237940cf812b03aa) (ReplayFast.packedGroup 6 0x18342fd91ac80eb145420440438c1e010a039c77107f101ae1218bfe80bb47ec02e406987064c7a02bc17f0879015617480b6801f175c0074051843e0f0a027c6a90445013611a8000800f1d040034047848213fa01cc7710d9100d63c7826080670a0ca1a401d803e0baa004cccd19a50016019817112b6001401995d9006a009c004941d1a42034c00e804700720c84910934f083500e6aec817118ba1824003812d0be5007600295d9006a009c019817100120134a0e8c5d04e2348403c9613021e041c02880390e8e023c18f9659009e0dcc02a93b10576007430c839880ab034c0d981ef040900e60028035004e00cc083807900a2034c29f8039002d01460b8961300f214e40588017090a4cc430e8576809b00cc0b88009061d00ce00280350012034c0c1803320663f5c8d7804d008e17bc028404d9a424374aec807901a60132028c051234d013613c91391fae391c013830904a601540268280809f5964674837f0c110136291808f0332247ca7492f88067013405c800903060014b09965d2bb200d4013941d18ba0c2413c827100f2034c01985ef0326011c02a805700d2376c2af861b03ee064c0274069acb20b0404786bd0501015e00280d300f2009c0048183006a576413c830918ba5074b09965d009a02e401985ef008e0154690831e80ab1d1c0f980390a8d00cea89952712e24ec430d86a300664132026c00903060014aec8027283a584c37780d30366013402a952724da028202ac183004e17bc0c992e1008e2e9421a82f524da4b441b48ddb19d611b42a2404d8012060c00295d9006a009c62e82712c261bbc06990331c8e3f5c8d782c9234e3d440268051aa260f4c8d5403380663f9a025c1f3002e19dc047403987fa0f3a01ac035000a576400494b302ce012c02880390f2a10d47234051800a059c02581b32bb200d400494b30e1e10d48198153230501362f7844b008d00e6b0981b30906576401394b30dde01e406983e9034201342f7819325c24ecc0238ceb0716154401c404daa4e50d2025c051000a584cb2e95d9004e317400494b301a605c402586c70f2a368c7238e371cf601341c28697032616745cd404b82e25764b0986ef004e012c62e80d3053a009c17d831d01e6549c289824e80a30014aec802718ba0024b0980d30d7e1c440b38171009a064c4bf404d804e1bbc0cb82870bde497c03f80468097506c1569658806b00d40b88166806b0014aec800900f2034c0c18027006a549ca374035804e0fb417a85ef084a011c2af86770c35002600295d900f2034c004802702ea05f4b63804d00a200d40d983f5009642ec7d6816701ce0c94b0984832bb21bbc0698d2104e209e4146905b059241d4b5890b1042642b4068852f01ea115485b8d5908da044c08c8ea906d2420a025c14b001100d60ba8167000a00240ba961302fa014415b82b1057257641298d21006a012c0a58fac8097009c184814b20ea4294858905b08b6034408a883e806b430c8758fb920c6440c88891090426033401a8117083217f440c804b0a463d4a028c17512b50026002807901a605d40be8009009b4b3405d4009801200146d181751fea05f47d28117006a4134aec80272d8e584c1fa920905720adc80b8eb1200e596481b842b2086083407085fd0832012c40c8354801300146d1817d1f4a584cb2e904d02ea3fd401395d900f248840049023054e0cf4b2c808f009617f46b44009864a0c241a9804d202e09d413c8008809b045c066821906be21a443688131052040c416819080970134025404f9bb601ac2af80f6809b05fc1c9404b887a0e4a024c56101ed00ce8a98a7122f1001600287d701aa05c401983250092039c0ba84c306520cbc2c9812f2a4e17bc02385230096376c228855f00d607043b880fe8097054476f4047804e011c1d3818e809305447514047804e063c1c992632d8e05fc0fa40338fae00cc0ba84c2806700143eb80e502a200cc094812f02623a8c2c981c10ef200dc1b04033800a05443eb80d5032e17bc0b881cb1e623a8c29187b31baa206c40e8881110617a409c83de800b1f5c06a8eb31b46001402380490bde05d4013817109863cc47d28035022a00cc6ea81c11032207444181cb24921ecc291855f019617b401d84c9099608246648419065a21d417c82fb1a7e49f491a8e308093312c023ceb30fae04a40988fa5038200ce090808b0fae035400281630c0a05440138dd51e620c2440d852910e20744019812f0326164c2aa925506c601a480b8215200e3ff413981468067022c18480051baa2054405953d10ea206c4388819006a04840b186050fae05440cb85ef0066164c18c81611ffa413cae380cb208500ce92a901701da413c10e95030b61001604587d702a20c9400280d5008e130c01981c100923e940718329065e164c803812f2a4e376c2f7845100d63cc43b88b808093022c00281710fad00ce3eb803302e23e92019c047098600cc1948592808f05d43eb40338fae0354098952702ea17bc26181cb065e157c6ed9006800b022c3eb81510b6600140b98fa5009e04540a8808b00960c942d980bf0066200440b891f0a46012402381c08093022c3eb81630c0a0544924804d01ba5b0c25c877f00925d34827404d80aa549a025c08b0fae00142d981510b2601340b98fa500a2)))) (q (q (ReplayFast.packedGroup 6 0x2fc460786d709de023428485e3249500fe00480a12762009cbd48a970c82009cbd48a432f164b5459f803f16f5004e004809730aa07a4607801318761bdc01397a927fa290c5e5827b04562dea04bd8550012025c0f4401386e23292004c38d105e5e2c04c87cd16f61b4c3c5882f0012300400993b1152d004e9668bdf00260286a098c2c80272cfc0f08b7b04760f5c3b787e703c623aa004c0990f9a2cfc369878b01d620bc3db92cd0f764ec400486f30e122f7c1ea8a97002630b423f823b03890266075882f01321edc9d88709010e4b54bc58c39185e2a645048b41301a5fa204cc82f2f1620bc06692cd187230bc04c882f1b0612b204ccbe1180620bc00580eb002613dc07d408780720bf4013402d8e22516c01640138026304201cc009010e00e496a8436807300e430e85c3014100e601c80978b86026201cc09700720286043882e812f021c0b584a1145220ba043c0a1020500e6a6d861526b1002604386b7260e002435887b70b8600e2043c00929b6021c00497550c2a4d6404c8e18810f021c30f855f00125d54b2585ef0c3a162c083961330c659ac03d80971d2e009c29196c302323e8c08a814f292e39aa083c1070211046669f942e822b5dcc0ab86908213002404381430c3a170cbaa964b0a1e3864a098547094a5a149ca8da7021213bc0f88bd08213196485a41078c3a170c00497550925021e93885c3158e002401cd7551c31002600493070a1e0e4401340098216592c28787970b2e170c08181370282050c043816b02ee05e4050861f0f764cf47a48027002e1024205810707ee637c1548caf007200244508bb71256077a083ccd1095604ec2778b19195e00e444d8b65176a48741ec815b2871040e7398026820346c427092232b3d00ee270897506da0bd47cd92f70c75001e094817102e613844ba80f9000e0a4c084950d1f3607ec32e803a81f31384220853d020e0a8c0b58017030209ac07c40ff9e2a3c3c2fa8f1081eb560c22080f481fb0cdc2e440f989ca1b049bd40f58a1e47ec079c141002d037e8c2816f212501fe06f807e81d35b647b340e7a7362cf2072c6c10d62095c145405386260a0201dc71b00a600ec06a84e480d70ed49a1883100d5038ea51816f24dd03862478fff053e3d0a02ac71300a9037e4e38f61052a3db206bc82d17ee175c60240d181a20d32069c61f116a0002068c36906d600ea067c507274e10b42a588aa819b504c70c40cb899e132c7be40838496020c16a82c4818f1bbc0de40bf817e2f72062c48f201903068bd8a53186502fe5f087c317c502ee76287b6817302e464485d318fd02e62ec85d519b102b6087926d004d02a622382250a890256223822509c202542a240a7885a23c400a40a1aeaa05ac9c4409b81520b7204cc027000b026400285ef0f461adc3d383c7276e31745e480a101363032050cb79148217bc124827b05364ec461b86fd0e0630ac5ee818f044a185a04cc7a30d621e9c1d783c7276e31749f780a1014e02b404c8a2b16ea2dc45bf8623276200d453c409998ba4edc3d186b10142029c056809917ce28d45fa824927620a6a04ccc5d276e1e9c1d787a30d62028405380ad016e304cbc08c5d276e1e9c1d787a30d62028405380ad016e026412e40b7847a291c9d881a6815b1edc5e740a7a76e1eac04c830127de31743d383c7014202640538b6d16ea47245b8834f16f5029e37b80a118ba029c5f3827b1469029e9f78c5d0142026437b84eb04f604e451e969b1485028600285ef0f461adc3d383c701374c1c0c74099800a17bc3d383c71b6e063a002c0050f461e9c1e393b727de1e4c04c8ef9300a00040588229066e51ac189828118aa2fa460c8dad0136537412d84e8813721ac2f540998f461ac427d87a30d621edc00283d50f4e0ebc1e393b718ba4fbc04c80a105ea0db4912934f1996074c9328021069a626c04d81730fad02860508b790f2202b459e8bc917fe308c5f782ef0ed216d405340ad8f222d8c6328d1d19e2333c1d482ef0ede029e2a587ae81430f543e58bcf1686291c6148b7f180a0bbc11b838910f222e48ef8bf481330cdc04c87cb03ad02666068b79001e30da002c7a30d6231749f7800524821efc0f440058f461ac43df81e90f4e02640588001276e029c056800529320282056cbc917fe30dc2da85db235d029e3d383c7276e317421a823901422de415e8c36814307a43d380990162000405083c7276e317400287cb05962d0c5238b7f179e194427c808d0299026604c81e90f4e4edc62e93ef000208a43c0837318320014c1e949905ca1b44c34849b078102662f985ef07c631749f78099014331743d184e7307a0d5c1f186b90d621e9c1e381e9014e4bdc05040a78162028622780d5058a10d430191a50c0e46aa04cd24103d1001600287a30dda4edcb3580990f962f3c52384f90b6a023479340998f461bb49db87a7078e1ae435b86b101320b140bb8001015a08a40ce819a813359ac53e8e4d02be3b940b684b5000244ec27280c7153d00163d383c70f461bb435c86b1276e001404c8a7d1c9a0c3ca5796d481331e8c37686b90d624edc11c82c50fae035427383570002110c22740058f962f3c5bf8a47168616d492b8005058a2a6a047c7930f2a25fa03fd10122760a5c7c0407980f246a42fb91a480f3) (q (ReplayFast.packedGroup 6 0x98ca0140bd80ba2f7405ac0610f960032053c0610f5601da006c06d018a2dcc036800d08ea28ea006c06d076e009c00082fd00c23774bed850f0a46031402e85792dca3be473982ed026e050409e82f903e650941a592f50b2e24f405387690f6a0cdc471922d001a1084207843906460d4c0cd8111017a2f0ca12887b10425f7408b85e6814f01b459c406180da0184026806d00c2307a04bd22303490236189878480c34ea40138061011a01b402e83c127620f94a09978b0f6e22d435886f30f4a016c19b8bc917ba2cf45ff8a95185611dc2ec80a6811b5e2c6c1803480c32f3c02e8be309da11dc0138bf5186e025c36a80611ce60bb409b814305ce2dfcbd48a47066a60541db8d4d15f901865f1860b180a50fcc238c290dca152c90b808d113e226c4528009117e229c428835100c226140d88c310852263454d40af8f965ea452040a18b0e0e4202ed2cd091a01b43c98027018a02dc05a805d019603d400080a100ce019405788cf2cc2139421a83f50e16496c84d844d000e036413780ff02c6037c7e6918113c645fa050c0a100da1e4c01380b7019603d4000805d016a0314966848d119e10d41fa909b06ae139c003951500da426ca9384e70b8a07e423994f102da03fc0b184bc8197123402e87a50d6202842e280272f5216e405a80c5259a01b446795db086a0fd405793672111017605080b700da1714013879301fa02d406292cd01961e143c08053064216243998357081a035402e40cb814201b405b85c5004e03f400083cb016a031496683e12e5602740369367086a0fd435540b5816e028401385c500da1e4c17e830b05ea0db428b85150196522c3d0946b27c215bc1c7934f26ee02d41a682df24c9032e05080270f2602dc185858906da0f2c23940c59222009a05bc06d068502869668037000a01b41788ae881332dac54383d71661025684b80cb1efe13548d0408381c2031203cd2f700f1017ea0987d10106017c14892cd17ba1c1c59e83d705de08ec3c58c2b01ce1db404a86670f060d4c1988d8f10ce1e7442b88f32e420a9426883fa812b219447791f7077623aa041c5ef0f36059203bc06d03d101ce49f8c1880db01cc03b806d0bde09440e3818e80ef01b41d0802680e7002424a806d804e01dc03985ef2f524ff404a861f295e06540c980e3031e01b49a6869f0092199c22283c902e605c42708083147a291c5198a31146a178c4d94083b036020c5e78bbd16d22f2437b813910fa1262041c08d0106188413d8b7f06b26252041cbef0efa308a036c0950c3e038c01a85ef000a025430f80e3031e5ea49fe94af0316165c03b857900e61e4c17a810f061602842a284210a0a01b4235843f085210ecc0d983d1216026409b971902da05bc09a8583035212c415f808311aa23641ca81db0de623cc411865302d228fc0468bc68133099c29b8345207102562a4809527fa5ea403b8073179e30a45fa8411016d025600286152f5217bc04a80cd031e4e2406884592bb2002404c843681a3001430a85ef2f520254066818f27124ff403997732cd60ccc0048344819b001430a93fd078e513c50e4095800a18549fe97a900ee17842f180d1019a02545df938907462f2a04ac07327fa5ea4413807708222fec5ec809518421bf413d822b16e903462f185e10af22ef451a839f17ca2f445b6809504f61bf45f640cd800a18542a4859727fa5ea403b80730a1203345188bc5177e2eec3ab86dd271202542908bcb178e22ec335940e819b01dc28480050c2a15242cb97a900e602dc51e8bfb04ee4e2444f8c2511721d3429040b78a1200142cb87570b42148409b81391176528c51588a104ed02860ca842519d2034203bc0770142170c00296fa8143304c03bc077004e2754bd493fd24de0f1ca51944f07ce05bc16e83b51d7101de0398027000a5ea49fe85970b862f9c6048bc114722dc41db87e5011a08dc36e86230bde063c3c68c0d0dee095490e88fd2c8211dc59b8bd506060ed403b407381f648b401386e526fa5ea41d793ef0b86171c03980a1179e304c05b8b7e814330dc039c02700e6040c372937d0142033421b4073804e040c08480272f52041c372937d27de171c5e4807316f10336372937d039a17bc066818e821348b401397a9020e1b949be83af27de170c2e383b5181a01de2f7800916e22a345e0837b12d6212459b81db06da01da050c6e526fa48b42f7818f080606bc76d80a0820f009cbd48a41004e040e372937d0bde063c00481cd019903ee01397a9146a1b94013937d16da4fbc2e18be70b8e2ef413d8bf50dee2fba075d389001103369c4934d0d1a1092050c3192551026690c83a4812f1be437b8be2804b009400f828f007900fe60987c3182100e65bf87c316f900d6004843680270bf401c400980261f4c77c8027007e004c3e38009000a5ea42e18035148e2fd4609808d047a0d3c5bf987f185100d600285c32f520e8404b8035146a28ac09c80b72d360ebc1d64097af160e0201ad4132f520e8404b93b123922db45bb8a79069e18945ba96510069025e04b8d150dea09ea04bc3ef00e70a6c124403f802600240398027000a5ea49fe85970b860c045e08a31177a504c1d086d7178e2da411b8139259a36fc5dd4013807e07a400980091876009c00297a927fa165c2e18a431796) (ReplayFast.packedGroup 6 0x140658026800b009cbc48007001a01b402192cd07ca00140b983572826129a006c06d03d2001c044800f00da010c002800702e605d41ab800d00324dfcaed974727550066003804300da00140b985410a221e4c0b7854529860074007817509ce11d4c1e811b0e1a00ac125835c801f009c0038043000a05cc1fa82f5269e0db4a4593130162276431d8544800b001c291806d0086139c23a983d004e00343c98019000a1eec03b9551001e05b4891971912f20a3c0158071010a358c21a913501d23efc7b38e870be2028a007c06d0086139c1ab8007003201dc0138189256e03542b3844e800b0064003806d0086139c23a983d004e003400292cd2f8e02a44769343076a175c01881892e32080403f8a79001e10d417a92d08063001c036804301aa013ca9380ad08690016036804306ae009c00280d526ce1eec22781e8800b00640c480190062009c002800d2e32001c036804306ae1e4c04485410f02186c946854526fe016404287a108f1006600c80318f7601da00cc0070032018429c850500860f9403684e706ae04a40c0810f0f2605c401380f902d600142cb80310966015430680968063009c003806d0086139c3c983e506ae05c407c800d0ab9006600c806d008604a40cb8007021e042c2738475307a009c17c81ff04064a040558e31011249aa00cc04307ca01b4273835702520604003810f0f2605c401380f902d611d4c1e800d057e10d4064400780da010c2738357000e0064094816b030201aa00cc03100a6010c00c83e500da139c23a983d004e554421a804502da00ec15f4045800e00c423a81892bb201aa01dc06d0062014c021801907ca10d42738475307a00343c9816d2e3256cc9408306800f00c4029804300320f9403684e708ea60f41ab8027000e5f1c1cb4031808600641f2806d09ce11d4c1e8357004e05cc0ba8031007613841fa8713119e1b2c161810124a2549c9b38786806301b402184e706ae05bc035818102260364a9384752c46007c0108023008a00641f2800d0d4605d40b9983d004e14641889281006245347c980c30b3500c6036804309ce11d4c1e817302ea00641f2800d0d4605bc035951301b2549cb118021008a009c011801f0a320c4494080310c1a0002035c06d008600641f2800d0d4600041ab84b325ee183402ad04b02a23cba029c04300da00041ab8078809f11d4aec816d0c65011606c807c803302dc036804306ae546c00084e708ea60f4006807728265e2c00c97790182029c3e980b88087010c00680270f26013c022828f0292020423a806d27620b741e692cd009a5c643dd87b7116a504cbc581790d620224052800b040e1e9402980b9019a16da022c027000a0114021847500da022c02a90e3244622d202ac08b00aa01140398a1c80ab022c04e80430f42165c0278027014a0c44035879300aa0c5a052c00d09e5015602190f5009e00343c9877f051e0c1c02a814880d70114021813708ea003416e843507ea01ac4a1405580860204022800d2e3201b43c980a500aa14b4351818715520acc30985b6814b010c006879301e1022e045809d916a0112045c089009d0116027802700da0034021800101121e141ba8781046251ac0028793051e052404083cd0b92011437580530a0a0274bc184e1011633aa04ec027000a165c04bc00d00da0e642b8408b8dd611d43c9805505ba5b3a044c027000a003403680b10089013e036804f03d101ce00680d6809f5e2c01a4043819e009c0028043009e02d4062847500da1a4c0db80970f4211d403682dd004e00343c9808d0542097c000822900c21e0418c85c90a261444044802b2dd6091cc3481ab06f20abc2578288809f010c23a806d05ba013c9d881e8809f11d40368043018a1a4c0db809709ad010e04e80730086013c04580a502960432052c06d00b60412027c09d00861f2c039800d18262dfc09c808a8087009c0028597013a01cc23a800d00da28ec5b98c070dae08dc12483b70272013c7f4900b17d214240528c1f0dee46d4000847f0a46000c80a804320250296036804c813b01cc006806d0a6e3064045cfe90c26404a039c07308ea009c002800d00da02940458a3b145602bc09c8a47031a016c022408b88ea034403980a50e3a1c9438b95d91b3a0b3c045809c814b11d4006806d076a301c3e593b11825022e1db823700121dc423a8027000a165caec808b0272013c80d8ff11e9a036c43d884d189a0994240847f014a047440087fd10da209445b90210efe06340c840db827211d4aec942507aa0612068d1d100e70034036853700e5033e0138005001a01b4022409d94f201b45bc8b730f964ec45bf407d88ea1e4c04e923b0dd601f204bc4752d66036cb4686eb273a239c3c481ed012d03363098aa8814f029c64585d31901032e036800d0b920012062c4752bd9025e23a806d012d02f61ba98e7030251a205ac06d1df1029e2ec85d519b501863c9828080975b1c09f82cc805300a4010804a80bb4d1c34a81c92a0900de17c8676801b018400687cb014e003403087ab00ba01b40f4803717fe2f741768aef2fb60cdc2ee82f7015e25048ca83b716f1029e9d48475018a02f405a80a700c21d9c00685db00ba25045208b79179211dc90b8bef27fe227c44d85070a96033c61188bf126214c461586a70852))) (q (ReplayFast.packedGroup 6 0x3ac0c740038002003430f800300bd003696a80010bde009c0568085007e027c96a80010bde02140b5800b80920022003c0010c2e0024001c5610115000600480070002002c96a8003002a0034030809700a5003600a800306ae4b54005806b00b6009c000800d0042007c00b8747006a1bbc0208f650982035441a95272919005e96a806b0f2a0a041828097006209149d89514801b005c006851500a5005e1ab806b0f2a009c02581f3002e00d4377801b0982014c41a82d70f02109c34281cf008d006e0508052802b000c1ab92d5001601ac02d8795004e005437780b300360a24242848903e6018400e923331ce0c7a00ec1cf018d006ea8f8093089d0056966804d0016016c00087b70d7e02d44d4886b00a2473a001c00b09460132000c00b0002000c0038235002a17cc0b5816f06ae019200ac001000e002c013800300dd0006003800125aa04dc02592cd27620164039887b11e60054a09804e80031f44000400b8036009c0128023004e00dc0058025003a0d5c273802b032e49d40c080d51d8a01149a88028805700ac0134025804e002c012802b82620e1a012c027003600740a1800b010200dc2738357028200942c5927503023b14014c039000d0096b2d834b083a070c040400b803a009400580351d7a59ac03180268017002c069800b004e007401281430052010c2c4801b0a7e0bcc01684390a06121c3cb8081012601740cd80328017009400e8141004e00a42c484870f2e006c00b9331001600ac25b803b007a576401f8186807b024c0cd96cb088500ae02185028053007424393070002002c2f94025803a010c23e401d80520074047805300d9008e01f83a70101007600e80d92a4e544c3c2401d803a1eec003401d807e008c003801d1d89008e3db800680370154029805500ce001c00d803d0046009423e807b0db5009601380a1004a00b49d880b52a2a00aa01ec00700aa009c0508067006e00f402680070f7605bc767405580ce009c02a8063806e0d2a02ac0070f2a4b549d892cd009a009c025806d09ce545402a86ef283607fc031952d296d018e273835701b206cca8981812a4e04a40da8dad00c501b60b383cd1d79019e003803f0f75012e013804b0bde5e2c042805f0ac251aa030cd8900f9012ebc58006807714ec01d802c8087006c003402d8f2e1624079401b8026018403397b1004e08d400d84f500861274a61805b005a009c02587ba8087004c96a8235259a22d402d8ecf16d60eec021406780264b54966804d27625e2c27a809917a22f4c0218b6b2fca0762030d2cd0781015e043808a80ab26a40334045a6a237ea01fc03f016e002401f8007010a158430f8173009100fe1f992d507e2002401f87d10f6e1c24022807900ae01dc51d81bf167100fe1f883f307aa01c43db83f300da00241f883d50e1200fa022d2d50162063a01fd2d500b2011402a8061009e08ec17783b9007d01c603692d50bde0184046805904761edc384804f299a0ef41a9866700e1019e018886b2325017e004801280af019c547403f877a292c01f40258f2e009201dc49100e9004e5f780570076004c03f8c372762017a03fc07f002502362f780a280af004c2f780a3002617bc014d2d5000d004e60c8013186e1eecbc583eb00ae02c421b4013804e3064046803b0ea61eac0428013181a14240488bdd129611fc2f187e90f8224b461998a10ac22904014824d16f225cc6af8dc901362f2461183490171024660c87ab010a009c01d8cd1001f4e242b08195001e113a046c5bd007501fe3e2803a80df023400d405d8d8258e43c0846b00b9017e02f8a9480cf1f4402c40658f722e949bf40518bee472a016c06500ce014401685610149019e02880650ac21eec05240658116014600387bb00a2549a005c00b000d014600380d901ba0144026816f07d60fc43db82b501ca01ac0328e732445019603f89a90062466c2fd919280a3549c04883af0262019c0b7805105ee0eac037856e80a3027406c80dd01220ebc0ba8081050a3b149a881cf09ca541c028836d2ee9014604883af01ba03640408285062a3b14032806702ea5b0c1fa80bd2ff21ad402882ab080a0cb4224409d81b203741d792d501760202048c3af2a4e0ad404e963d000d004e2f7802700260212025c16f08e500a6014804a80571bbca0d8091005502e63c28375047e113c16c8093050e0c6469b40b18f76158405840b78bde001a05ac0350b2102c6016861e80531e641e28028815f0374a9240ad87365072055c0ed11ba0afa054c02d0f7501260ca8048807f1c043b6966480731efc0b7803c802b010c02c8061002a00fa002c0050071029e00280be814b001441740a3800a122a00dc00500350276002839c813700141054097800a07f2045c005049d02260028232810b00140774069800a01a2040c0050cf101fe002814480fb00143044079800a376203bc00521cd01ce002938480e3001478f406d800a4e62035c00507a101860028b4080b3001454c4055800a3072029c0050b95013e0028c2e808b00145be4043800a2f8201fc005180500ee0028c34806b00142e84031800a1732016c02d2f1605cc1f5819501ee00d2016c5612f160fac01a401d8d7e1ac43ca809b01ba00b200cc005007d003e2af843b304205c42a2400d800a2102003c97f000b) (q (ReplayFast.packedGroup 2 0x9c00085ef031e00340ca80070c2a113c9a6846b2aea01240b880150156003c05480570096006400280a7011204e404a80110bc611fc0348d990da600ba00ac001000617bc0c7800d015206540038615004e015c02580090032001404d8049089e4d34057813902d605c49fd97d90105003600080030bde) (ReplayFast.packedGroup 0 0x4c00085ef0006063c006800502e6002a002c0090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37291 : (runProg 6 (evenMask 217) (s37291,get4 s37291 0) p37291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6005 := (m.poolC false [5, 39] [48] 0 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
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
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h10 h14 h32 h64 h78 h79 h96 h104 h106 h111 h120 h122 h123
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u74 := (R u10 Z440 10)
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have good : Claims4 f s37291 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3385,Z7322,(R u1 Z8 1)⟩,⟨Z966,(R Z4660 u120 120),Z966,Z966⟩,⟨(R u65 Z1694 65),(R (R Z5622 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2465,(R Z6469 u104 104),Z2465,Z2465⟩⟩,⟨⟨(R u65 Z212 65),Z3611,(R Z7438 u104 104),(R u65 Z212 65)⟩,⟨Z1121,Z5232,Z1121,Z1121⟩,⟨(R u53 Z1891 53),Z5722,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2690,Z6714,Z2690,Z2690⟩⟩,⟨⟨Z517,Z3805,(R Z7602 u111 111),Z517⟩,⟨(R u121 Z1277 121),Z5367,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2055,(R Z5834 u120 120),Z2055,Z2055⟩,⟨(R u53 Z2819 53),Z6839,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4311,Z7736,(R (R u79 Z753 79) u111 111)⟩,⟨(R Z1446 u96 96),Z5521,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2319,(R Z6212 u104 104),Z2319,Z2319⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z7006 u111 111),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3456,(R Z7347 u104 104),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R Z5084 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1761,(R (R Z5638 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2507,Z6534,Z2507,Z2507⟩⟩,⟨⟨(R Z302 u15 15),Z3675,Z7461,(R Z302 u15 15)⟩,⟨Z1151,(R Z5254 u120 120),Z1151,Z1151⟩,⟨Z1939,(R Z5749 u120 120),Z1939,Z1939⟩,⟨(R u53 Z2724 53),Z6759,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u10 (R u4 Z561 4) 10),Z3868,Z7643,(R u10 (R u4 Z561 4) 10)⟩,⟨(R (R Z1339 u74 74) u122 122),(R (R Z5418 u32 32) u96 96),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z2157,Z5861,Z2157,Z2157⟩,⟨(R u64 Z2877 64),Z6865,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4442 u32 32) u96 96),(R Z7776 u104 104),(R u65 Z843 65)⟩,⟨Z1485,Z5557,Z1485,Z1485⟩,⟨Z2353,Z6278,Z2353,Z2353⟩,⟨Z3204,Z7179,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3503,(R Z7383 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1802,Z5656,Z1802,Z1802⟩,⟨(R Z2607 u122 122),Z6570,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u4 Z339 4),Z3721,Z7494,(R u4 Z339 4)⟩,⟨Z1177,Z5290,Z1177,Z1177⟩,⟨(R Z1973 u104 104),(R Z5766 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2745 117),(R Z6787 u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u79 Z640 79),Z3892,Z7662,(R u79 Z640 79)⟩,⟨Z1375,(R (R Z5441 u32 32) u96 96),Z1375,Z1375⟩,⟨(R (R Z2238 u111 111) u123 123),Z5981,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u121 Z2941 121),Z6919,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z892,(R (R Z4468 u32 32) u96 96),(R Z7819 u104 104),Z892⟩,⟨(R u14 Z1519 14),(R (R Z5590 u32 32) u96 96),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2376,(R Z6338 u111 111),Z2376,Z2376⟩,⟨(R u64 Z3265 64),Z7230,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3563,(R Z7417 u104 104),(R u68 Z167 68)⟩,⟨Z1098,(R Z5174 u120 120),Z1098,Z1098⟩,⟨(R u4 Z1836 4),Z5696,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2661 u123 123),(R Z6654 u104 104),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z387,Z3757,(R Z7555 u104 104),Z387⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5341 u32 32) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5798 u120 120),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u53 Z2762 53),Z6818,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u14 Z668 14),Z4226,Z7693,(R u14 Z668 14)⟩,⟨(R Z1417 u32 32),(R Z5504 u120 120),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2274,Z6061,Z2274,Z2274⟩,⟨(R u57 Z3002 57),(R Z6968 u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z935,(R Z4564 u106 106),Z935,Z935⟩,⟨Z1590,(R (R Z5606 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2413,Z6402,Z2413,Z2413⟩,⟨Z3327,(R (R Z7280 u104 104) u111 111),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3412,Z7332,(R u1 Z15 1)⟩,⟨Z970,(R Z4718 u120 120),Z970,Z970⟩,⟨Z1706,(R (R Z5626 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2469,Z6474,Z2469,Z2469⟩⟩,⟨⟨Z225,Z3633,Z7444,Z225⟩,⟨Z1125,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1125,Z1125⟩,⟨(R u117 Z1907 117),(R Z5728 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2700,Z6721,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z531 79),Z3823,(R Z7619 u104 104),(R u79 Z531 79)⟩,⟨Z1288,(R Z5381 u106 106),Z1288,Z1288⟩,⟨(R u57 Z2089 57),(R Z5839 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2843 117),Z6844,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4336,(R Z7742 u104 104),(R (R u79 Z757 79) u111 111)⟩,⟨Z1469,(R Z5532 u106 106),Z1469,Z1469⟩,⟨Z2328,Z6226,Z2328,Z2328⟩,⟨(R (R Z3103 u123 123) u128 128),Z7014,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3471,Z7357,(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R Z5098 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1765,(R (R Z5642 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6542,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u79 Z309 79),Z3682,Z7466,(R u79 Z309 79)⟩,⟨Z1158,Z5261,Z1158,Z1158⟩,⟨Z1948,(R Z5753 u106 106),Z1948,Z1948⟩,⟨(R u53 Z2731 53),Z6767,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3876,Z7647,(R u68 Z577 68)⟩,⟨Z1347,Z5428,Z1347,Z1347⟩,⟨Z2196,Z5867,Z2196,Z2196⟩,⟨(R u57 Z2916 57),(R (R Z6871 u104 104) u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4448 u32 32) u96 96),(R (R Z7784 u104 104) u111 111),(R u65 Z854 65)⟩,⟨Z1497,Z5565,Z1497,Z1497⟩,⟨(R u14 Z2357 14),Z6298,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R Z3208 u128 128),Z7191,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3528,Z7388,(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),Z5127,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1813,(R Z5664 u106 106),Z1813,Z1813⟩,⟨(R Z2611 u122 122),Z6602,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u4 Z346 4),Z3727,Z7502,(R u4 Z346 4)⟩,⟨Z1181,Z5297,Z1181,Z1181⟩,⟨Z1977,(R Z5773 u106 106),Z1977,Z1977⟩,⟨(R u117 Z2750 117),Z6791,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z650 u78 78),Z4148,Z7671,(R Z650 u78 78)⟩,⟨(R Z1389 u123 123),Z5452,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2242,Z5998,Z2242,Z2242⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z6924,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z901,(R Z4500 u120 120),(R Z7827 u111 111),Z901⟩,⟨Z1535,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1535,Z1535⟩,⟨(R (R Z2396 u78 78) u106 106),Z6354,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u64 Z3270 64),Z7236,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3581,Z7424,(R u68 Z171 68)⟩,⟨Z1103,(R Z5189 u120 120),Z1103,Z1103⟩,⟨(R u68 Z1853 68),Z5706,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2667,(R (R Z6662 u104 104) u111 111),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z424 65),Z3778,(R Z7572 u104 104),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R (R Z5345 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2029 u111 111),Z5805,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2786 117),Z6822,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u14 Z676 14),Z4250,Z7703,(R u14 Z676 14)⟩,⟨Z1422,(R (R Z5509 u32 32) u96 96),Z1422,Z1422⟩,⟨Z2285,(R Z6080 u104 104),Z2285,Z2285⟩,⟨(R u57 Z3012 57),(R Z6976 u104 104),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z942,(R Z4580 u106 106),Z942,Z942⟩,⟨Z1594,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1594,Z1594⟩,⟨(R Z2424 u15 15),Z6414,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3337,Z7295,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3420,Z7336,(R u65 Z21 65)⟩,⟨(R u4 Z980 4),Z4728,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1729,(R (R Z5630 u32 32) u96 96),Z1729,Z1729⟩,⟨(R u64 Z2473 64),Z6494,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨Z264,Z3642,Z7449,Z264⟩,⟨Z1129,(R (R Z5241 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u117 Z1914 117),Z5733,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2713 u120 120),(R Z6725 u104 104),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z543,Z3835,(R Z7627 u111 111),Z543⟩,⟨Z1310,Z5395,Z1310,Z1310⟩,⟨(R u121 Z2123 121),(R Z5849 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2847 117),Z6851,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4380,(R Z7754 u104 104),(R (R Z783 u15 15) u32 32)⟩,⟨Z1473,Z5541,Z1473,Z1473⟩,⟨(R Z2345 u111 111),Z6250,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7023 u104 104),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3488,(R Z7364 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5115 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1788,(R (R Z5646 u32 32) u96 96),Z1788,Z1788⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6550,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z317,Z3691,(R Z7475 u104 104),Z317⟩,⟨Z1163,(R Z5270 u106 106),Z1163,Z1163⟩,⟨Z1957,(R (R Z5757 u106 106) u120 120),Z1957,Z1957⟩,⟨(R u117 Z2737 117),(R Z6773 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3880,Z7652,(R u68 Z590 68)⟩,⟨Z1363,(R (R Z5432 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2210,Z5872,Z2210,Z2210⟩,⟨(R u57 Z2921 57),(R Z6878 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z873,(R (R (R Z4456 u32 32) u96 96) u120 120),(R Z7797 u104 104),Z873⟩,⟨Z1505,(R Z5582 u120 120),Z1505,Z1505⟩,⟨(R u14 Z2361 14),Z6310,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R u64 Z3220 64),Z7202,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u4 (R Z158 u2 2) 4),Z3534,Z7398,(R u4 (R Z158 u2 2) 4)⟩,⟨Z1070,(R Z5134 u120 120),Z1070,Z1070⟩,⟨Z1818,(R Z5671 u106 106),Z1818,Z1818⟩,⟨Z2635,(R Z6618 u111 111),Z2635,Z2635⟩⟩,⟨⟨(R u4 Z353 4),Z3735,(R Z7509 u111 111),(R u4 Z353 4)⟩,⟨(R Z1203 u32 32),Z5312,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1990,(R Z5786 u106 106),Z1990,Z1990⟩,⟨(R u53 Z2754 53),Z6799,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u14 (R u10 Z657 10) 14),Z4178,(R Z7679 u111 111),(R u14 (R u10 Z657 10) 14)⟩,⟨(R Z1393 u123 123),Z5462,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2246,Z6010,Z2246,Z2246⟩,⟨(R u57 Z2951 57),(R Z6929 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z911,Z4528,(R Z7838 u104 104),Z911⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5598 u32 32) u96 96) u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6366,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u64 Z3278 64),Z7252,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨Z175,Z3586,(R Z7428 u104 104),Z175⟩,⟨Z1110,Z5214,Z1110,Z1110⟩,⟨(R u68 Z1864 68),(R Z5711 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2672,Z6674,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z431 65),Z3787,(R Z7582 u104 104),(R u65 Z431 65)⟩,⟨(R u57 Z1250 57),(R (R Z5349 u32 32) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2034,(R Z5813 u120 120),Z2034,Z2034⟩,⟨(R Z2805 u120 120),Z6827,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u79 Z736 79),Z4266,(R Z7719 u104 104),(R u79 Z736 79)⟩,⟨Z1430,(R (R Z5513 u32 32) u96 96),Z1430,Z1430⟩,⟨(R Z2291 u106 106),Z6094,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3052,(R Z6986 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z948,Z4604,Z948,Z948⟩,⟨(R u79 Z1598 79),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2456,(R Z6428 u104 104),Z2456,Z2456⟩,⟨Z3353,(R Z7301 u104 104),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,(R Z7340 u111 111),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),Z5072,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1738 u2 2),(R (R (R Z5634 u32 32) u96 96) u120 120),(R Z1738 u2 2),(R Z1738 u2 2)⟩,⟨(R (R Z2502 u104 104) u111 111),(R Z6512 u104 104),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩⟩,⟨⟨Z277,Z3651,(R Z7455 u104 104),Z277⟩,⟨Z1137,(R (R Z5245 u32 32) u96 96),Z1137,Z1137⟩,⟨Z1925,(R Z5739 u120 120),Z1925,Z1925⟩,⟨(R Z2717 u120 120),Z6749,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u4 Z554 4),Z3854,(R Z7637 u104 104),(R u4 Z554 4)⟩,⟨Z1325,Z5410,Z1325,Z1325⟩,⟨(R Z2131 u106 106),Z5856,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2869,(R Z6860 u111 111),Z2869,Z2869⟩⟩,⟨⟨Z811,(R (R (R Z4430 u32 32) u96 96) u106 106),(R Z7760 u111 111),Z811⟩,⟨Z1478,(R Z5550 u106 106),Z1478,Z1478⟩,⟨Z2349,Z6266,Z2349,Z2349⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7031 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3495,Z7375,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1036 53),(R (R Z5119 u32 32) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1793,(R (R Z5650 u32 32) u96 96),Z1793,Z1793⟩,⟨Z2582,(R Z6557 u111 111),Z2582,Z2582⟩⟩,⟨⟨(R u79 Z327 79),Z3710,(R Z7480 u111 111),(R u79 Z327 79)⟩,⟨Z1172,(R Z5281 u120 120),Z1172,Z1172⟩,⟨Z1969,(R Z5761 u106 106),Z1969,Z1969⟩,⟨(R u117 Z2741 117),Z6781,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u14 Z609 14),Z3884,Z7656,(R u14 Z609 14)⟩,⟨Z1369,(R (R Z5436 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2219,Z5966,Z2219,Z2219⟩,⟨(R u57 Z2928 57),Z6910,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z887 u2 2),(R (R Z4462 u32 32) u96 96),(R (R Z7805 u104 104) u111 111),(R Z887 u2 2)⟩,⟨Z1509,Z5586,Z1509,Z1509⟩,⟨Z2365,(R Z6328 u104 104),Z2365,Z2365⟩,⟨(R (R Z3259 u123 123) u128 128),Z7223,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3545,(R Z7405 u104 104),(R u68 Z163 68)⟩,⟨Z1088,Z5147,Z1088,Z1088⟩,⟨(R u4 Z1828 4),Z5685,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2646,Z6634,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z371 68),Z3741,Z7522,(R u68 Z371 68)⟩,⟨Z1211,(R (R Z5327 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2003,(R Z5792 u120 120),Z2003,Z2003⟩,⟨(R u53 Z2758 53),Z6808,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u14 (R u10 Z663 10) 14),Z4212,Z7688,(R u14 (R u10 Z663 10) 14)⟩,⟨Z1398,Z5486,Z1398,Z1398⟩,⟨Z2266,Z6022,Z2266,Z2266⟩,⟨(R u57 Z2955 57),(R Z6940 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z916,Z4552,Z916,Z916⟩,⟨Z1566,(R (R Z5602 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2406,(R Z6380 u104 104),Z2406,Z2406⟩,⟨Z3317,(R Z7266 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3593,Z7432,(R u65 Z202 65)⟩,⟨Z1116,(R (R Z5222 u32 32) u96 96),Z1116,Z1116⟩,⟨(R u53 Z1877 53),(R Z5716 u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2679,(R Z6690 u111 111),Z2679,Z2679⟩⟩,⟨⟨(R u10 (R Z464 u2 2) 10),Z3799,(R Z7591 u104 104),(R u10 (R Z464 u2 2) 10)⟩,⟨(R u121 Z1270 121),Z5356,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2044,(R Z5824 u120 120),Z2044,Z2044⟩,⟨(R u53 Z2809 53),Z6832,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u79 Z743 79),Z4294,(R Z7727 u111 111),(R u79 Z743 79)⟩,⟨(R Z1442 u96 96),(R (R (R Z5517 u32 32) u96 96) u120 120),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2295,Z6193,Z2295,Z2295⟩,⟨(R u64 Z3071 64),Z6997,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z956,Z4638,Z956,Z956⟩,⟨(R u1 Z1663 1),(R (R Z5618 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,Z6454,Z2461,Z2461⟩,⟨Z3373,Z7305,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3386,Z7323,(R u1 Z12 1)⟩,⟨Z967,(R Z4680 u120 120),Z967,Z967⟩,⟨(R u65 Z1698 65),(R (R Z5623 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2466 64),(R Z6470 u104 104),(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u65 Z214 65),Z3613,Z7440,(R u65 Z214 65)⟩,⟨Z1122,Z5233,Z1122,Z1122⟩,⟨(R u117 Z1900 117),Z5723,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2692,Z6716,Z2692,Z2692⟩⟩,⟨⟨(R Z518 u15 15),Z3806,Z7608,(R Z518 u15 15)⟩,⟨(R u121 Z1279 121),Z5371,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2056,Z5835,Z2056,Z2056⟩,⟨(R u53 Z2820 53),Z6840,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z4312,Z7737,(R (R u79 Z754 79) u111 111)⟩,⟨Z1447,Z5525,Z1447,Z1447⟩,⟨Z2320,Z6214,Z2320,Z2320⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),Z7009,(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3458,Z7349,(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R (R Z5089 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1762 u106 106),(R (R (R Z5639 u32 32) u96 96) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6537,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z303 u15 15),Z3677,(R Z7462 u104 104),(R Z303 u15 15)⟩,⟨Z1153,Z5257,Z1153,Z1153⟩,⟨Z1942,Z5750,Z1942,Z1942⟩,⟨(R u53 Z2725 53),Z6760,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3873,Z7644,(R u4 Z563 4)⟩,⟨(R (R Z1340 u74 74) u122 122),Z5423,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2189,Z5862,Z2189,Z2189⟩,⟨Z2878,(R Z6866 u111 111),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4444 u32 32) u96 96),(R Z7779 u111 111),(R u65 Z845 65)⟩,⟨Z1487,Z5558,Z1487,Z1487⟩,⟨Z2354,Z6280,Z2354,Z2354⟩,⟨(R (R Z3205 u122 122) u128 128),(R Z7182 u104 104),(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3505,(R Z7384 u104 104),(R u4 Z145 4)⟩,⟨(R u117 Z1058 117),(R (R Z5124 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1803,(R Z5659 u120 120),Z1803,Z1803⟩,⟨(R Z2608 u122 122),Z6574,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u4 Z340 4),Z3722,Z7497,(R u4 Z340 4)⟩,⟨Z1178,Z5291,Z1178,Z1178⟩,⟨(R Z1974 u104 104),(R Z5767 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2747 117),Z6788,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u79 Z641 79),Z4126,Z7663,(R u79 Z641 79)⟩,⟨Z1378,(R (R Z5442 u32 32) u96 96),Z1378,Z1378⟩,⟨(R Z2239 u123 123),Z5986,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 Z2942 121),Z6920,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z895,(R Z4474 u106 106),(R (R Z7820 u104 104) u111 111),Z895⟩,⟨(R u14 Z1520 14),(R (R Z5591 u32 32) u96 96),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2377,(R Z6340 u111 111),Z2377,Z2377⟩,⟨(R u64 Z3266 64),(R Z7232 u104 104),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3568,Z7419,(R u68 Z168 68)⟩,⟨Z1100,Z5177,Z1100,Z1100⟩,⟨(R u4 Z1837 4),(R Z5698 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2663 u123 123),(R Z6656 u104 104),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z3763,Z7568,(R u10 (R u1 Z389 1) 10)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z5342 u32 32) u96 96) u106 106),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2026 u104 104),Z5800,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u53 Z2763 53),Z6819,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u14 (R u10 Z669 10) 14),(R Z4238 u120 120),(R Z7694 u111 111),(R u14 (R u10 Z669 10) 14)⟩,⟨Z1418,(R Z5505 u120 120),Z1418,Z1418⟩,⟨Z2275,Z6070,Z2275,Z2275⟩,⟨(R u57 Z3003 57),Z6971,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z938,(R Z4566 u106 106),Z938,Z938⟩,⟨(R u79 Z1591 79),(R (R Z5607 u32 32) u96 96),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2415,Z6406,Z2415,Z2415⟩,⟨Z3331,(R Z7281 u104 104),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3413,Z7333,(R u1 Z17 1)⟩,⟨(R u4 Z973 4),(R Z4720 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1712,(R (R Z5627 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u64 Z2470 64),(R Z6481 u111 111),(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨Z228,Z3637,Z7445,Z228⟩,⟨Z1126,(R (R Z5238 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u117 Z1909 117),Z5729,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2701,Z6722,Z2701,Z2701⟩⟩,⟨⟨(R u79 Z532 79),Z3830,(R (R Z7620 u104 104) u111 111),(R u79 Z532 79)⟩,⟨(R u10 Z1300 10),(R Z5386 u120 120),(R u10 Z1300 10),(R u10 Z1300 10)⟩,⟨(R u57 Z2093 57),(R Z5843 u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2844 117),(R Z6845 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z758,(R Z4356 u120 120),(R Z7745 u111 111),Z758⟩,⟨Z1470,Z5535,Z1470,Z1470⟩,⟨Z2330,Z6234,Z2330,Z2330⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7017,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3472,Z7358,(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R (R Z5102 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1779,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1779,Z1779⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6545 u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z310,Z3683,(R Z7468 u104 104),Z310⟩,⟨Z1160,Z5263,Z1160,Z1160⟩,⟨Z1949,(R Z5754 u106 106),Z1949,Z1949⟩,⟨(R u53 Z2732 53),Z6768,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3877,Z7648,(R u68 Z580 68)⟩,⟨Z1349,Z5429,Z1349,Z1349⟩,⟨Z2198,Z5868,Z2198,Z2198⟩,⟨(R u57 Z2917 57),(R Z6872 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z859,(R (R Z4450 u32 32) u96 96),Z7787,Z859⟩,⟨Z1498,(R Z5568 u120 120),Z1498,Z1498⟩,⟨(R u14 Z2358 14),Z6302,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3211,(R Z7196 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3530,(R Z7389 u111 111),(R u4 Z155 4)⟩,⟨(R u117 Z1065 117),Z5129,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1814,(R Z5665 u106 106),Z1814,Z1814⟩,⟨Z2613,(R Z6606 u104 104),Z2613,Z2613⟩⟩,⟨⟨(R u4 Z347 4),Z3729,Z7503,(R u4 Z347 4)⟩,⟨Z1182,(R Z5303 u120 120),Z1182,Z1182⟩,⟨Z1982,(R Z5776 u106 106),Z1982,Z1982⟩,⟨(R u117 Z2751 117),Z6794,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u14 (R u10 Z653 10) 14),(R Z4150 u106 106),(R Z7674 u104 104),(R u14 (R u10 Z653 10) 14)⟩,⟨(R Z1390 u123 123),Z5453,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2243,Z6002,Z2243,Z2243⟩,⟨(R u57 Z2948 57),Z6925,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z903,Z4502,(R Z7833 u104 104),Z903⟩,⟨Z1544,(R (R Z5595 u32 32) u96 96),Z1544,Z1544⟩,⟨(R (R Z2397 u78 78) u106 106),Z6358,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u64 Z3272 64),(R Z7242 u104 104),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3582,Z7425,(R u68 Z172 68)⟩,⟨Z1104,(R (R Z5195 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u68 Z1854 68),Z5707,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2668,(R (R Z6664 u104 104) u111 111),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z427 65),Z3780,Z7574,(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R Z5346 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2031,Z5806,Z2031,Z2031⟩,⟨(R u117 Z2787 117),(R Z6823 u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4262 u32 32) u96 96),(R Z7706 u104 104),(R u79 Z732 79)⟩,⟨Z1423,(R (R Z5510 u32 32) u96 96),Z1423,Z1423⟩,⟨Z2287,Z6082,Z2287,Z2287⟩,⟨(R u57 Z3013 57),Z6978,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z943,(R Z4588 u106 106),Z943,Z943⟩,⟨(R u79 Z1595 79),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2425 u15 15),Z6418,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3341,Z7296,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3422,(R Z7337 u104 104),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),Z4732,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1734 u2 2),(R (R Z5631 u32 32) u96 96),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u64 Z2474 64),Z6498,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z270,Z3644,(R Z7450 u111 111),Z270⟩,⟨Z1131,(R (R Z5242 u32 32) u96 96),Z1131,Z1131⟩,⟨(R u117 Z1917 117),(R Z5734 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2714 u120 120),Z6726,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨Z546,Z3837,Z7633,Z546⟩,⟨Z1315,(R Z5399 u120 120),Z1315,Z1315⟩,⟨(R u121 Z2125 121),(R Z5853 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2848 117),Z6852,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4422 u32 32) u96 96),(R Z7755 u104 104),(R u79 Z791 79)⟩,⟨Z1474,(R Z5542 u106 106),Z1474,Z1474⟩,⟨Z2346,Z6253,Z2346,Z2346⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7024 u104 104) u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3489,Z7366,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,(R (R Z5116 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1789,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1789,Z1789⟩,⟨Z2560,Z6553,Z2560,Z2560⟩⟩,⟨⟨(R u79 Z321 79),Z3692,(R (R Z7476 u104 104) u111 111),(R u79 Z321 79)⟩,⟨Z1164,(R Z5276 u106 106),Z1164,Z1164⟩,⟨Z1959,(R Z5758 u106 106),Z1959,Z1959⟩,⟨(R u117 Z2738 117),Z6775,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3881,Z7653,(R u68 Z592 68)⟩,⟨Z1364,(R (R (R Z5433 u32 32) u96 96) u106 106),Z1364,Z1364⟩,⟨Z2212,Z5903,Z2212,Z2212⟩,⟨(R u57 Z2922 57),Z6879,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z879,(R (R Z4458 u32 32) u96 96),(R Z7800 u111 111),Z879⟩,⟨(R u14 Z1506 14),(R Z5583 u120 120),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2362,Z6318,Z2362,Z2362⟩,⟨(R u64 Z3221 64),Z7216,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3538,Z7399,(R u68 Z160 68)⟩,⟨Z1076,Z5136,Z1076,Z1076⟩,⟨(R u4 Z1822 4),(R Z5676 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2636,Z6622,Z2636,Z2636⟩⟩,⟨⟨(R u68 Z361 68),Z3737,Z7510,(R u68 Z361 68)⟩,⟨(R Z1207 u32 32),(R (R Z5314 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1992,(R Z5787 u106 106),Z1992,Z1992⟩,⟨(R u53 Z2755 53),(R Z6800 u104 104),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u14 (R u10 Z658 10) 14),(R (R Z4202 u32 32) u96 96),(R Z7682 u111 111),(R u14 (R u10 Z658 10) 14)⟩,⟨Z1394,Z5463,Z1394,Z1394⟩,⟨Z2248,Z6014,Z2248,Z2248⟩,⟨(R u57 Z2952 57),Z6934,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z913,Z4536,(R (R Z7840 u104 104) u111 111),Z913⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5599 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2402,Z6370,Z2402,Z2402⟩,⟨(R u64 Z3281 64),Z7253,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3587,Z7429,(R u1 Z176 1)⟩,⟨Z1113,Z5215,Z1113,Z1113⟩,⟨(R Z1865 u104 104),(R Z5712 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2673,(R Z6678 u111 111),Z2673,Z2673⟩⟩,⟨⟨(R Z436 u74 74),Z3789,(R Z7585 u111 111),(R Z436 u74 74)⟩,⟨(R u57 Z1251 57),(R (R Z5350 u32 32) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2036,(R Z5819 u120 120),Z2036,Z2036⟩,⟨Z2806,Z6829,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z737 79),(R Z4274 u106 106),(R (R Z7720 u104 104) u111 111),(R u79 Z737 79)⟩,⟨Z1435,(R (R Z5514 u32 32) u96 96),Z1435,Z1435⟩,⟨(R Z2292 u106 106),Z6170,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u64 Z3057 64),Z6992,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z950,(R Z4608 u120 120),Z950,Z950⟩,⟨(R u79 Z1599 79),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u64 Z2457 64),Z6430,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3355,Z7302,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3428,Z7341,(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R (R Z5075 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1744,(R (R Z5635 u32 32) u96 96),Z1744,Z1744⟩,⟨(R (R Z2503 u111 111) u128 128),Z6514,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R Z279 u78 78),Z3671,Z7456,(R Z279 u78 78)⟩,⟨Z1141,(R (R Z5246 u32 32) u96 96),Z1141,Z1141⟩,⟨Z1928,Z5742,Z1928,Z1928⟩,⟨(R Z2718 u120 120),Z6752,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u4 Z555 4),Z3861,Z7639,(R u4 Z555 4)⟩,⟨(R Z1336 u122 122),Z5411,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u10 Z2149 10),(R Z5858 u120 120),(R u10 Z2149 10),(R u10 Z2149 10)⟩,⟨Z2871,Z6861,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4432 u32 32) u96 96) u106 106),(R Z7763 u111 111),(R u1 Z814 1)⟩,⟨Z1479,Z5551,Z1479,Z1479⟩,⟨Z2350,(R Z6270 u104 104),Z2350,Z2350⟩,⟨Z3158,Z7173,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3498,(R Z7377 u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5120 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1796,(R (R Z5651 u32 32) u96 96),Z1796,Z1796⟩,⟨Z2585,(R Z6558 u111 111),Z2585,Z2585⟩⟩,⟨⟨Z330,Z3712,(R Z7483 u111 111),Z330⟩,⟨Z1174,Z5283,Z1174,Z1174⟩,⟨Z1970,(R Z5762 u106 106),Z1970,Z1970⟩,⟨(R u117 Z2742 117),Z6782,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u79 Z637 79),Z3885,(R Z7657 u111 111),(R u79 Z637 79)⟩,⟨Z1370,(R (R Z5438 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2224,Z5970,Z2224,Z2224⟩,⟨(R u57 Z2929 57),(R Z6911 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z888 u2 2),(R (R Z4464 u32 32) u96 96),(R Z7806 u104 104),(R Z888 u2 2)⟩,⟨(R u14 Z1510 14),(R (R Z5587 u32 32) u96 96),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u14 Z2366 14),Z6330,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),Z7227,(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3547,Z7407,(R u68 Z164 68)⟩,⟨Z1090,(R Z5156 u106 106),Z1090,Z1090⟩,⟨(R u4 Z1831 4),Z5688,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2649,Z6638,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z372 68),Z3753,(R Z7528 u111 111),(R u68 Z372 68)⟩,⟨(R Z1229 u96 96),(R Z5336 u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2016,Z5793,Z2016,Z2016⟩,⟨(R u53 Z2759 53),Z6809,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u14 (R u10 Z664 10) 14),(R Z4214 u106 106),Z7689,(R u14 (R u10 Z664 10) 14)⟩,⟨Z1403,Z5487,Z1403,Z1403⟩,⟨Z2267,Z6038,Z2267,Z2267⟩,⟨(R u57 Z2956 57),(R Z6943 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z917,(R Z4555 u106 106),Z917,Z917⟩,⟨Z1568,(R (R Z5603 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2407,Z6382,Z2407,Z2407⟩,⟨Z3319,(R Z7275 u111 111),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3594,Z7434,(R u65 Z206 65)⟩,⟨Z1117,Z5227,Z1117,Z1117⟩,⟨(R u53 Z1879 53),Z5717,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2680,(R Z6692 u111 111),Z2680,Z2680⟩⟩,⟨⟨Z493,Z3800,Z7592,Z493⟩,⟨(R u121 Z1271 121),Z5362,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2046,Z5830,Z2046,Z2046⟩,⟨(R u53 Z2810 53),(R Z6833 u104 104),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4298 u120 120),(R Z7730 u111 111),(R u79 Z745 79)⟩,⟨(R Z1443 u96 96),(R (R Z5518 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2299,Z6194,Z2299,Z2299⟩,⟨Z3072,Z6999,Z3072,Z3072⟩⟩,⟨⟨Z958,Z4652,Z958,Z958⟩,⟨(R u1 Z1674 1),(R (R Z5619 u32 32) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u64 Z2462 64),Z6456,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3375,Z7308,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3388,(R Z7326 u104 104),(R u1 Z13 1)⟩,⟨Z968,(R Z4694 u120 120),Z968,Z968⟩,⟨(R u65 Z1700 65),(R (R Z5624 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2467,(R Z6471 u104 104),Z2467,Z2467⟩⟩,⟨⟨(R u65 Z218 65),Z3620,(R Z7441 u111 111),(R u65 Z218 65)⟩,⟨Z1123,(R (R Z5235 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u117 Z1903 117),Z5724,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2694,Z6718,Z2694,Z2694⟩⟩,⟨⟨(R u79 Z525 79),Z3808,Z7610,(R u79 Z525 79)⟩,⟨(R u121 Z1280 121),(R Z5373 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,Z5837,Z2083,Z2083⟩,⟨(R u53 Z2821 53),(R Z6842 u104 104),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R (R Z4318 u32 32) u96 96),(R Z7738 u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1450,Z5530,Z1450,Z1450⟩,⟨Z2321,Z6218,Z2321,Z2321⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z7010 u104 104),(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3469,(R Z7350 u111 111),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),Z5093,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1763 u106 106),(R (R Z5640 u32 32) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6538,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z304,Z3679,Z7464,Z304⟩,⟨Z1155,(R Z5258 u106 106),Z1155,Z1155⟩,⟨Z1945,Z5751,Z1945,Z1945⟩,⟨(R u53 Z2728 53),Z6762,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3874,Z7645,(R u4 Z564 4)⟩,⟨Z1341,Z5424,Z1341,Z1341⟩,⟨Z2191,(R Z5864 u120 120),Z2191,Z2191⟩,⟨(R u64 Z2879 64),(R Z6869 u104 104),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4446 u32 32) u96 96),(R Z7782 u104 104),(R u65 Z849 65)⟩,⟨Z1495,Z5559,Z1495,Z1495⟩,⟨(R u14 Z2355 14),(R Z6282 u111 111),(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R (R Z3206 u122 122) u128 128),Z7184,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3506,(R (R Z7385 u104 104) u111 111),(R u4 Z152 4)⟩,⟨(R u117 Z1059 117),(R (R Z5125 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1805,Z5662,Z1805,Z1805⟩,⟨Z2609,(R Z6580 u104 104),Z2609,Z2609⟩⟩,⟨⟨(R u4 Z341 4),Z3725,(R Z7498 u111 111),(R u4 Z341 4)⟩,⟨Z1179,(R Z5294 u120 120),Z1179,Z1179⟩,⟨Z1975,(R (R Z5770 u106 106) u120 120),Z1975,Z1975⟩,⟨(R u117 Z2748 117),Z6789,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z644,(R (R Z4138 u32 32) u96 96),Z7665,Z644⟩,⟨Z1379,Z5447,Z1379,Z1379⟩,⟨(R (R Z2240 u111 111) u123 123),Z5989,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u121 Z2943 121),Z6922,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z897,Z4480,(R Z7821 u104 104),Z897⟩,⟨Z1531,(R (R Z5592 u32 32) u96 96),Z1531,Z1531⟩,⟨Z2382,Z6342,Z2382,Z2382⟩,⟨(R u64 Z3267 64),Z7234,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3575,(R Z7420 u111 111),(R u68 Z169 68)⟩,⟨Z1101,(R Z5179 u120 120),Z1101,Z1101⟩,⟨(R u4 Z1838 4),(R Z5704 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2665 u123 123),(R Z6658 u104 104),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u10 (R u1 Z392 1) 10),Z3775,Z7569,(R u10 (R u1 Z392 1) 10)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5343 u32 32) u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5801,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u117 Z2784 117),Z6820,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u14 (R u10 Z670 10) 14),(R Z4240 u120 120),(R Z7699 u104 104),(R u14 (R u10 Z670 10) 14)⟩,⟨(R Z1419 u32 32),Z5506,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2276,Z6074,Z2276,Z2276⟩,⟨(R u57 Z3010 57),Z6972,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z940,(R (R Z4576 u106 106) u120 120),Z940,Z940⟩,⟨Z1592,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1592,Z1592⟩,⟨Z2418,Z6409,Z2418,Z2418⟩,⟨Z3333,(R Z7284 u111 111),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3415,Z7334,(R (R u1 Z18 1) u2 2)⟩,⟨(R u4 Z976 4),Z4724,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1718,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1718,Z1718⟩,⟨(R u64 Z2471 64),Z6486,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u14 Z248 14),Z3639,(R Z7447 u104 104),(R u14 Z248 14)⟩,⟨Z1127,(R (R Z5239 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u117 Z1911 117),Z5730,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2706,Z6723,Z2706,Z2706⟩⟩,⟨⟨Z535,Z3832,(R Z7621 u104 104),Z535⟩,⟨(R u10 Z1302 10),Z5388,(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨(R u57 Z2095 57),Z5845,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2845 117),Z6846,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z4370 u32 32) u96 96),(R Z7748 u104 104),(R u14 Z771 14)⟩,⟨Z1471,(R Z5538 u120 120),Z1471,Z1471⟩,⟨(R Z2342 u111 111),Z6242,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7018,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3475,Z7360,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5111 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1782,(R (R Z5644 u32 32) u96 96),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6546 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u79 Z315 79),Z3684,Z7470,(R u79 Z315 79)⟩,⟨Z1161,Z5267,Z1161,Z1161⟩,⟨Z1950,(R Z5755 u106 106),Z1950,Z1950⟩,⟨(R u53 Z2735 53),Z6769,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3878,(R Z7649 u111 111),(R u68 Z581 68)⟩,⟨Z1353,Z5430,Z1353,Z1353⟩,⟨Z2204,(R Z5869 u120 120),Z2204,Z2204⟩,⟨(R u57 Z2918 57),Z6874,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z864,(R (R (R Z4454 u32 32) u96 96) u120 120),(R Z7788 u111 111),Z864⟩,⟨Z1499,Z5571,Z1499,Z1499⟩,⟨Z2359,Z6306,Z2359,Z2359⟩,⟨(R u64 Z3217 64),Z7198,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3531,(R Z7392 u111 111),(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),Z5131,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1815,(R (R Z5668 u106 106) u120 120),Z1815,Z1815⟩,⟨Z2623,(R Z6608 u104 104),Z2623,Z2623⟩⟩,⟨⟨(R u4 Z351 4),Z3732,(R Z7506 u104 104),(R u4 Z351 4)⟩,⟨Z1185,(R Z5308 u120 120),Z1185,Z1185⟩,⟨Z1984,(R (R Z5784 u106 106) u120 120),Z1984,Z1984⟩,⟨(R u117 Z2752 117),Z6795,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u14 Z654 14),Z4156,(R (R Z7675 u104 104) u111 111),(R u14 Z654 14)⟩,⟨(R Z1391 u123 123),(R Z5454 u106 106),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2244,(R Z6005 u104 104),Z2244,Z2244⟩,⟨(R u57 Z2949 57),(R Z6926 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z905,Z4504,(R (R Z7834 u104 104) u111 111),Z905⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5596 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2398 u78 78),Z6361,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u64 Z3275 64),Z7248,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3583,Z7426,(R u68 Z173 68)⟩,⟨Z1107,Z5207,Z1107,Z1107⟩,⟨(R u68 Z1859 68),(R Z5708 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2670,(R Z6666 u104 104),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z428 65),Z3782,(R Z7575 u111 111),(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),(R (R Z5347 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2032,Z5809,Z2032,Z2032⟩,⟨(R u117 Z2788 117),Z6825,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4263 u32 32) u96 96),(R Z7709 u111 111),(R u79 Z733 79)⟩,⟨Z1424,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1424,Z1424⟩,⟨(R Z2289 u106 106),Z6086,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3014 57),(R Z6979 u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z945,Z4596,Z945,Z945⟩,⟨(R u79 Z1596 79),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R Z2426 u15 15),Z6422,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3351,Z7297,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3424,Z7338,(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R (R Z5060 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1735 u2 2),(R (R Z5632 u32 32) u96 96),(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2493,Z6502,Z2493,Z2493⟩⟩,⟨⟨(R Z275 u78 78),Z3645,Z7451,(R Z275 u78 78)⟩,⟨Z1134,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1134,Z1134⟩,⟨Z1919,Z5736,Z1919,Z1919⟩,⟨(R Z2715 u120 120),Z6727,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u10 (R u4 Z548 4) 10),Z3839,Z7634,(R u10 (R u4 Z548 4) 10)⟩,⟨Z1316,Z5405,Z1316,Z1316⟩,⟨(R u121 Z2126 121),Z5854,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2857 u120 120),(R Z6853 u111 111),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4424 u32 32) u96 96),(R (R Z7756 u104 104) u111 111),(R u79 Z793 79)⟩,⟨Z1475,(R (R Z5547 u106 106) u120 120),Z1475,Z1475⟩,⟨(R Z2347 u111 111),Z6254,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7025 u104 104),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3491,(R Z7367 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1790,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1790,Z1790⟩,⟨Z2576,Z6554,Z2576,Z2576⟩⟩,⟨⟨(R u79 Z322 79),Z3696,(R Z7477 u104 104),(R u79 Z322 79)⟩,⟨Z1165,Z5277,Z1165,Z1165⟩,⟨Z1967,(R Z5759 u106 106),Z1967,Z1967⟩,⟨(R u117 Z2739 117),(R Z6776 u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z595 u74 74),Z3882,(R Z7654 u104 104),(R Z595 u74 74)⟩,⟨Z1367,(R (R Z5434 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2215,Z5914,Z2215,Z2215⟩,⟨(R u57 Z2926 57),Z6904,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z882,(R (R Z4459 u32 32) u96 96),Z7801,Z882⟩,⟨Z1507,Z5584,Z1507,Z1507⟩,⟨(R u14 Z2363 14),Z6322,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3237,Z7220,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3539,Z7400,(R u68 Z161 68)⟩,⟨Z1082,Z5141,Z1082,Z1082⟩,⟨(R u4 Z1825 4),Z5680,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2639,Z6623,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z365 68),Z3738,(R Z7516 u104 104),(R u68 Z365 68)⟩,⟨(R Z1208 u32 32),Z5318,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1995,(R Z5788 u106 106),Z1995,Z1995⟩,⟨(R u53 Z2756 53),(R Z6803 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u14 (R u10 Z659 10) 14),(R (R Z4204 u32 32) u96 96),Z7683,(R u14 (R u10 Z659 10) 14)⟩,⟨Z1396,Z5476,Z1396,Z1396⟩,⟨Z2254,(R Z6017 u111 111),Z2254,Z2254⟩,⟨(R u57 Z2953 57),Z6935,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z914,(R Z4538 u120 120),(R Z7846 u111 111),Z914⟩,⟨Z1553,(R (R Z5600 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2403,Z6374,Z2403,Z2403⟩,⟨(R u64 Z3285 64),(R Z7259 u104 104),(R u64 Z3285 64),(R u64 Z3285 64)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3589,Z7430,(R u1 Z186 1)⟩,⟨Z1114,(R Z5218 u120 120),Z1114,Z1114⟩,⟨Z1871,(R (R Z5713 u106 106) u120 120),Z1871,Z1871⟩,⟨Z2677,Z6682,Z2677,Z2677⟩⟩,⟨⟨(R u14 (R u10 Z453 10) 14),Z3791,Z7586,(R u14 (R u10 Z453 10) 14)⟩,⟨(R u121 Z1265 121),(R (R Z5351 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2038,Z5821,Z2038,Z2038⟩,⟨(R u53 Z2807 53),Z6830,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u79 Z739 79),Z4286,(R Z7721 u104 104),(R u79 Z739 79)⟩,⟨Z1436,(R (R Z5515 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2293,Z6174,Z2293,Z2293⟩,⟨(R u64 Z3069 64),(R Z6995 u104 104),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z952,Z4612,Z952,Z952⟩,⟨(R Z1601 u96 96),(R (R (R Z5616 u32 32) u96 96) u106 106),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2459,Z6450,Z2459,Z2459⟩,⟨Z3357,Z7303,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3430,Z7343,(R u65 Z27 65)⟩,⟨(R u4 Z990 4),Z5076,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1750,(R (R Z5636 u32 32) u96 96),Z1750,Z1750⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6526,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩⟩,⟨⟨(R Z280 u78 78),Z3672,Z7457,(R Z280 u78 78)⟩,⟨Z1143,Z5247,Z1143,Z1143⟩,⟨Z1935,Z5746,Z1935,Z1935⟩,⟨(R u53 Z2722 53),Z6754,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u10 (R u4 Z557 4) 10),Z3862,(R Z7640 u111 111),(R u10 (R u4 Z557 4) 10)⟩,⟨(R (R Z1337 u74 74) u122 122),(R Z5414 u120 120),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u10 Z2151 10),(R Z5859 u120 120),(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨(R u64 Z2874 64),(R Z6863 u104 104),(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z833,(R (R Z4434 u32 32) u96 96),(R Z7766 u111 111),Z833⟩,⟨Z1481,Z5552,Z1481,Z1481⟩,⟨Z2351,(R Z6272 u104 104),Z2351,Z2351⟩,⟨(R u64 Z3173 64),Z7176,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3500,Z7379,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z5121 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1797,(R (R Z5652 u32 32) u96 96),Z1797,Z1797⟩,⟨Z2599,Z6561,Z2599,Z2599⟩⟩,⟨⟨Z334,Z3713,Z7484,Z334⟩,⟨Z1175,Z5284,Z1175,Z1175⟩,⟨(R Z1971 u104 104),(R (R Z5764 u106 106) u120 120),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2743 117),Z6783,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u79 Z638 79),Z3886,Z7658,(R u79 Z638 79)⟩,⟨Z1372,(R (R (R Z5439 u32 32) u96 96) u120 120),Z1372,Z1372⟩,⟨Z2230,Z5974,Z2230,Z2230⟩,⟨(R u121 Z2939 121),Z6912,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z889 u2 2),(R (R Z4466 u32 32) u96 96),(R Z7812 u111 111),(R Z889 u2 2)⟩,⟨(R u14 Z1517 14),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u14 Z2367 14),Z6334,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R (R Z3261 u111 111) u128 128),Z7228,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3548,Z7409,(R u68 Z165 68)⟩,⟨Z1093,(R Z5161 u120 120),Z1093,Z1093⟩,⟨(R u4 Z1833 4),Z5691,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2658,(R Z6642 u111 111),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z377 68),Z3754,Z7535,(R u68 Z377 68)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5339,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2022,Z5794,Z2022,Z2022⟩,⟨(R u53 Z2760 53),(R Z6812 u104 104),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u14 (R u10 Z665 10) 14),Z4220,(R Z7691 u104 104),(R u14 (R u10 Z665 10) 14)⟩,⟨Z1409,(R Z5490 u120 120),Z1409,Z1409⟩,⟨Z2268,Z6042,Z2268,Z2268⟩,⟨(R u57 Z3000 57),Z6959,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z926,(R Z4556 u106 106),Z926,Z926⟩,⟨Z1571,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1571,Z1571⟩,⟨Z2409,(R Z6390 u111 111),Z2409,Z2409⟩,⟨Z3323,(R Z7278 u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3595,Z7435,(R u65 Z207 65)⟩,⟨Z1119,Z5228,Z1119,Z1119⟩,⟨(R u53 Z1881 53),Z5718,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2683,Z6694,Z2683,Z2683⟩⟩,⟨⟨(R Z514 u15 15),Z3801,Z7593,(R Z514 u15 15)⟩,⟨(R u121 Z1274 121),Z5364,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2047,Z5831,Z2047,Z2047⟩,⟨(R u53 Z2817 53),Z6835,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z748 79),Z4302,Z7733,(R u79 Z748 79)⟩,⟨Z1444,(R (R Z5519 u32 32) u96 96),Z1444,Z1444⟩,⟨Z2316,Z6202,Z2316,Z2316⟩,⟨Z3076,Z7002,Z3076,Z3076⟩⟩,⟨⟨Z961,Z4656,Z961,Z961⟩,⟨(R u65 Z1689 65),(R (R Z5620 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,Z6458,Z2463,Z2463⟩,⟨Z3382,Z7316,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3390,Z7328,(R u1 Z14 1)⟩,⟨Z969,(R Z4696 u120 120),Z969,Z969⟩,⟨(R u65 Z1703 65),(R (R Z5625 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 Z2468 64),(R Z6472 u104 104),(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨(R u65 Z219 65),Z3632,Z7442,(R u65 Z219 65)⟩,⟨Z1124,(R (R Z5236 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u117 Z1905 117),Z5725,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2696,Z6719,Z2696,Z2696⟩⟩,⟨⟨(R u79 Z526 79),Z3809,(R Z7615 u111 111),(R u79 Z526 79)⟩,⟨Z1282,(R Z5379 u106 106),Z1282,Z1282⟩,⟨(R u57 Z2086 57),Z5838,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2822 53),Z6843,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z4328,Z7739,(R (R u79 Z756 79) u111 111)⟩,⟨Z1452,Z5531,Z1452,Z1452⟩,⟨Z2326,(R Z6222 u111 111),Z2326,Z2326⟩,⟨(R (R Z3102 u122 122) u123 123),(R Z7013 u111 111),(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3470,(R Z7356 u104 104),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),Z5097,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1764 u106 106),(R (R Z5641 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6541,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z306 u15 15),Z3680,(R Z7465 u111 111),(R Z306 u15 15)⟩,⟨Z1157,Z5260,Z1157,Z1157⟩,⟨Z1946,Z5752,Z1946,Z1946⟩,⟨(R u53 Z2729 53),Z6764,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3875,(R Z7646 u104 104),(R u4 Z566 4)⟩,⟨Z1346,(R Z5427 u120 120),Z1346,Z1346⟩,⟨Z2194,Z5866,Z2194,Z2194⟩,⟨Z2882,(R Z6870 u104 104),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4447 u32 32) u96 96),(R Z7783 u104 104),(R u65 Z851 65)⟩,⟨Z1496,Z5564,Z1496,Z1496⟩,⟨Z2356,Z6294,Z2356,Z2356⟩,⟨(R (R Z3207 u122 122) u128 128),Z7190,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3527,(R Z7386 u104 104),(R u4 Z153 4)⟩,⟨(R u117 Z1062 117),(R (R Z5126 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1808,(R Z5663 u106 106),Z1808,Z1808⟩,⟨(R Z2610 u122 122),Z6588,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u4 Z345 4),Z3726,Z7501,(R u4 Z345 4)⟩,⟨Z1180,Z5296,Z1180,Z1180⟩,⟨(R Z1976 u104 104),(R Z5772 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2749 117),(R Z6790 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z645,(R (R Z4140 u32 32) u96 96),(R Z7667 u104 104),Z645⟩,⟨Z1381,(R Z5450 u120 120),Z1381,Z1381⟩,⟨(R (R Z2241 u111 111) u123 123),Z5990,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u121 Z2944 121),Z6923,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z899,Z4488,(R Z7824 u111 111),Z899⟩,⟨Z1533,(R (R Z5593 u32 32) u96 96),Z1533,Z1533⟩,⟨Z2388,Z6350,Z2388,Z2388⟩,⟨(R u64 Z3269 64),(R Z7235 u111 111),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3577,Z7423,(R u68 Z170 68)⟩,⟨Z1102,(R Z5183 u120 120),Z1102,Z1102⟩,⟨(R u68 Z1848 68),Z5705,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,(R Z6660 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z398 1),Z3776,Z7571,(R u1 Z398 1)⟩,⟨Z1235,(R (R Z5344 u32 32) u96 96),Z1235,Z1235⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5803 u120 120),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u117 Z2785 117),Z6821,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u14 (R u10 Z671 10) 14),Z4242,Z7701,(R u14 (R u10 Z671 10) 14)⟩,⟨(R Z1420 u32 32),Z5508,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2278,(R Z6078 u104 104),Z2278,Z2278⟩,⟨(R u57 Z3011 57),Z6973,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z941,(R Z4578 u106 106),Z941,Z941⟩,⟨(R u79 Z1593 79),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R Z2423 u15 15),Z6410,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3335,(R Z7287 u111 111),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,Z7335,(R u65 Z20 65)⟩,⟨(R u4 Z978 4),Z4726,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1726,(R (R Z5629 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2472,Z6493,Z2472,Z2472⟩⟩,⟨⟨(R Z251 u2 2),Z3641,Z7448,(R Z251 u2 2)⟩,⟨Z1128,(R (R Z5240 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u117 Z1913 117),Z5731,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2707,Z6724,Z2707,Z2707⟩⟩,⟨⟨(R u79 Z538 79),Z3833,(R Z7624 u111 111),(R u79 Z538 79)⟩,⟨(R u10 Z1305 10),(R Z5393 u120 120),(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨(R u121 Z2121 121),(R Z5848 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2846 117),(R Z6850 u104 104),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u14 Z773 14),(R (R Z4372 u32 32) u96 96),Z7752,(R u14 Z773 14)⟩,⟨Z1472,Z5540,Z1472,Z1472⟩,⟨(R Z2344 u111 111),Z6246,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7022 u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3486,Z7363,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),Z5114,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1787,(R (R Z5645 u32 32) u96 96),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6549,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u79 Z316 79),Z3689,(R Z7474 u104 104),(R u79 Z316 79)⟩,⟨Z1162,(R Z5268 u106 106),Z1162,Z1162⟩,⟨Z1955,(R Z5756 u106 106),Z1955,Z1955⟩,⟨(R u53 Z2736 53),Z6770,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3879,Z7650,(R u68 Z589 68)⟩,⟨Z1358,(R (R Z5431 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2207,(R Z5871 u120 120),Z2207,Z2207⟩,⟨(R u57 Z2920 57),(R Z6875 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z871,(R (R (R Z4455 u32 32) u96 96) u120 120),(R Z7791 u111 111),Z871⟩,⟨Z1500,Z5576,Z1500,Z1500⟩,⟨Z2360,Z6309,Z2360,Z2360⟩,⟨(R u64 Z3219 64),(R Z7199 u111 111),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3533,Z7393,(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),Z5133,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1816,(R Z5670 u106 106),Z1816,Z1816⟩,⟨Z2634,Z6610,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z352 4),Z3733,Z7508,(R u4 Z352 4)⟩,⟨Z1186,(R Z5309 u120 120),Z1186,Z1186⟩,⟨Z1986,(R (R Z5785 u106 106) u120 120),Z1986,Z1986⟩,⟨Z2753,Z6796,Z2753,Z2753⟩⟩,⟨⟨(R u14 Z656 14),Z4162,(R Z7676 u104 104),(R u14 Z656 14)⟩,⟨(R Z1392 u123 123),Z5457,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2245,(R Z6006 u104 104),Z2245,Z2245⟩,⟨(R u57 Z2950 57),Z6928,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z908,Z4512,(R (R Z7837 u104 104) u111 111),Z908⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5597 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6362,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u64 Z3276 64),(R Z7251 u104 104),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3585,Z7427,(R u68 Z174 68)⟩,⟨Z1108,(R (R Z5209 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u68 Z1860 68),(R Z5709 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2671,(R Z6668 u104 104),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z430 65),Z3786,Z7576,(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5348 u32 32) u96 96) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2033,(R Z5812 u120 120),Z2033,Z2033⟩,⟨(R u117 Z2789 117),(R Z6826 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4264 u32 32) u96 96),Z7710,(R u79 Z734 79)⟩,⟨Z1429,(R (R Z5512 u32 32) u96 96),Z1429,Z1429⟩,⟨(R Z2290 u106 106),(R Z6090 u111 111),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3015 57),Z6980,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z947,Z4600,Z947,Z947⟩,⟨Z1597,(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),Z1597,Z1597⟩,⟨Z2454,(R Z6426 u104 104),Z2454,Z2454⟩,⟨Z3352,Z7298,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3425,Z7339,(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R Z5069 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1736 u2 2),(R (R Z5633 u32 32) u96 96),(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z6510 u104 104),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩⟩,⟨⟨(R Z276 u78 78),Z3647,Z7454,(R Z276 u78 78)⟩,⟨Z1135,(R (R Z5244 u32 32) u96 96),Z1135,Z1135⟩,⟨Z1924,Z5737,Z1924,Z1924⟩,⟨Z2716,(R Z6728 u111 111),Z2716,Z2716⟩⟩,⟨⟨(R u4 Z551 4),Z3840,Z7636,(R u4 Z551 4)⟩,⟨Z1319,Z5407,Z1319,Z1319⟩,⟨(R u121 Z2128 121),Z5855,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z2868 64),Z6859,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4426 u32 32) u96 96),(R Z7757 u104 104),(R (R Z810 u78 78) u96 96)⟩,⟨Z1476,(R Z5548 u106 106),Z1476,Z1476⟩,⟨Z2348,Z6262,Z2348,Z2348⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7028 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3493,Z7373,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5118 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1791,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1791,Z1791⟩,⟨Z2581,Z6556,Z2581,Z2581⟩⟩,⟨⟨Z323,Z3707,Z7479,Z323⟩,⟨Z1169,Z5278,Z1169,Z1169⟩,⟨Z1968,(R Z5760 u106 106),Z1968,Z1968⟩,⟨(R u117 Z2740 117),Z6777,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z599,Z3883,Z7655,Z599⟩,⟨Z1368,(R (R Z5435 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2217,Z5962,Z2217,Z2217⟩,⟨(R u57 Z2927 57),Z6905,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z885 u2 2),(R (R Z4460 u32 32) u96 96),(R Z7804 u104 104),(R Z885 u2 2)⟩,⟨(R u14 Z1508 14),Z5585,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u14 Z2364 14),(R Z6326 u104 104),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),(R Z7221 u104 104),(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3540,Z7404,(R u68 Z162 68)⟩,⟨Z1087,(R Z5144 u120 120),Z1087,Z1087⟩,⟨(R u4 Z1827 4),(R Z5683 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2645,(R Z6630 u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u68 Z366 68),Z3739,Z7520,(R u68 Z366 68)⟩,⟨Z1209,Z5326,Z1209,Z1209⟩,⟨Z1998,Z5789,Z1998,Z1998⟩,⟨(R u53 Z2757 53),Z6806,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u14 Z660 14),Z4206,(R Z7685 u111 111),(R u14 Z660 14)⟩,⟨Z1397,Z5479,Z1397,Z1397⟩,⟨Z2264,(R Z6018 u111 111),Z2264,Z2264⟩,⟨(R u57 Z2954 57),Z6937,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z915,(R Z4540 u120 120),Z915,Z915⟩,⟨Z1564,(R (R Z5601 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2404,(R Z6378 u104 104),Z2404,Z2404⟩,⟨(R u64 (R Z3287 u32 32) 64),Z7261,(R u64 (R Z3287 u32 32) 64),(R u64 (R Z3287 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z187 1),Z3591,(R Z7431 u111 111),(R u1 Z187 1)⟩,⟨Z1115,Z5220,Z1115,Z1115⟩,⟨(R u53 Z1874 53),(R Z5714 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2678,(R Z6689 u111 111),Z2678,Z2678⟩⟩,⟨⟨(R u14 (R u10 Z459 10) 14),Z3793,Z7588,(R u14 (R u10 Z459 10) 14)⟩,⟨(R u121 Z1268 121),Z5352,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2040,Z5822,Z2040,Z2040⟩,⟨(R u53 Z2808 53),Z6831,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u79 Z742 79),Z4290,(R Z7724 u111 111),(R u79 Z742 79)⟩,⟨(R Z1441 u96 96),(R (R Z5516 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2294 u106 106),Z6190,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u64 Z3070 64),Z6996,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z954,(R Z4635 u120 120),Z954,Z954⟩,⟨Z1659,(R (R Z5617 u32 32) u96 96),Z1659,Z1659⟩,⟨(R u64 Z2460 64),Z6453,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3359,(R Z7304 u111 111),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3451,Z7344,(R u65 Z28 65)⟩,⟨(R u68 Z999 68),Z5081,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1760 u106 106),(R (R Z5637 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z6533,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩⟩,⟨⟨Z281,Z3674,(R Z7458 u111 111),Z281⟩,⟨Z1146,Z5251,Z1146,Z1146⟩,⟨Z1937,(R Z5748 u120 120),Z1937,Z1937⟩,⟨(R u53 Z2723 53),(R Z6758 u104 104),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u10 (R u4 Z560 4) 10),Z3866,Z7641,(R u10 (R u4 Z560 4) 10)⟩,⟨(R (R Z1338 u74 74) u122 122),Z5416,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u10 Z2154 10),Z5860,(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨(R u64 Z2876 64),Z6864,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4438 u32 32) u96 96),(R Z7770 u104 104),(R u65 Z840 65)⟩,⟨Z1484,(R Z5555 u120 120),Z1484,Z1484⟩,⟨(R u14 Z2352 14),Z6274,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨Z3183,Z7178,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3501,(R Z7380 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z5122 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1799,Z5655,Z1799,Z1799⟩,⟨Z2602,Z6562,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z335 4),Z3719,(R Z7486 u111 111),(R u4 Z335 4)⟩,⟨Z1176,Z5285,Z1176,Z1176⟩,⟨(R Z1972 u104 104),(R Z5765 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2744 117),Z6784,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 Z639 79),Z3890,(R Z7661 u104 104),(R u79 Z639 79)⟩,⟨Z1373,(R (R Z5440 u32 32) u96 96),Z1373,Z1373⟩,⟨(R (R Z2236 u111 111) u123 123),Z5978,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u121 Z2940 121),(R Z6914 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z890 u2 2),(R (R Z4467 u32 32) u96 96),(R Z7818 u104 104),(R Z890 u2 2)⟩,⟨Z1518,(R (R Z5589 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u14 Z2368 14),Z6336,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R (R Z3263 u111 111) u123 123),Z7229,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3550,Z7411,(R u68 Z166 68)⟩,⟨Z1097,(R Z5168 u120 120),Z1097,Z1097⟩,⟨(R u4 Z1834 4),Z5692,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2660 u123 123),Z6646,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R Z384 u104 104),Z3756,(R (R Z7554 u104 104) u111 111),(R Z384 u104 104)⟩,⟨(R Z1231 u120 120),(R (R Z5340 u32 32) u96 96),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5795,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u53 Z2761 53),Z6814,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u14 Z667 14),Z4222,Z7692,(R u14 Z667 14)⟩,⟨(R Z1415 u32 32),Z5493,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2273,Z6050,Z2273,Z2273⟩,⟨(R u57 Z3001 57),(R Z6965 u104 104),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z930,(R Z4562 u106 106),Z930,Z930⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z5605 u32 32) u96 96),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2412,Z6394,Z2412,Z2412⟩,⟨Z3325,(R Z7279 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3596,Z7437,(R u65 Z208 65)⟩,⟨Z1120,(R Z5231 u120 120),Z1120,Z1120⟩,⟨(R u53 Z1885 53),(R Z5721 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2689,(R Z6702 u111 111),Z2689,Z2689⟩⟩,⟨⟨(R Z515 u15 15),Z3803,(R Z7599 u104 104),(R Z515 u15 15)⟩,⟨(R u121 Z1276 121),Z5366,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2052,(R Z5833 u120 120),Z2052,Z2052⟩,⟨(R u53 Z2818 53),(R Z6836 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 Z752 79),Z4310,(R Z7735 u104 104),(R u79 Z752 79)⟩,⟨(R Z1445 u96 96),(R (R Z5520 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2318,Z6206,Z2318,Z2318⟩,⟨Z3098,(R Z7003 u104 104),Z3098,Z3098⟩⟩,⟨⟨Z964,(R Z4658 u120 120),Z964,Z964⟩,⟨(R u65 Z1692 65),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2464 64),Z6462,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3384,Z7320,Z3384,Z3384⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37291 ok37291)
